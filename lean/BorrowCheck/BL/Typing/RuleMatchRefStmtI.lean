module

public import BorrowCheck.BL.Typing.RuleMatchRefI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L6: the rule of case 4 of `Eval-Match-Adt` (`readnode-r10.md` §5.3, B7): the place focused at its first shared
    loan, the tag read below the shared reference and the owner's loan put back at BC's written type, over the
    resource-level step `MatchRefCoreI` at the owner's loan. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS stateInterp)
open Iris Iris.BI

section MatchRef

variable (GF : BundledGFunctors) [PLHeapGS GF] [WpGS GF] (D : DeclCtx) [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI]
  [IslandsFin GF CI interpI]

open Timed in
/-- Case 4 at the owner's loan: from the loan's resource, a tag that every PL evaluation of `P₁`, `deref`, `P₂`
    from the owner's cell agrees with, and the loan's resource at every content BC's write gives. -/
def MatchRefCoreI : Prop :=
  ∀ (S : PL.State) (ι : Interp CAtom) (Γ : LftCtx) {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {τs : List Ty} {a : Option LftVar} {τ_l τ_r : Ty} {α : Lifetime} {P₁ P₂ : List Proj} {Pi₁ Pi₂ : PathElems}
    {ss : List SStepG} {ns : List NStep} (ℓc : PLoc) (g : Option ℚ) (Δ : TyVarCtx) (σ : Subst) (F : Iface),
    AgreeI D Δ ι σ F → D.HasTypeDecl T T_d → T_d.constructors ≠ [] →
    (∀ C ∈ T_d.constructors, C.exists = []) → τs.length = T_d.typeVars.length →
    (Ty.shrLoan a τ_l).allLifetimes (LftValidV Γ) → (Ty.shrLoan a τ_l).Formed D → (Ty.shrLoan a τ_l).WellFormed D Δ →
    LoanPathP Γ τ_l P₁ Pi₁ (.shrBorrow (some (LftVar.free α)) τ_r) ss →
    InnerPath Γ τ_r P₂ Pi₂ (.adt T (αs.map LftVar.ofOpt) τs) ns →
    iprop(Timed.liftI (stateInterp D S) ∗ RdI ∗
      (□ (∀ b, ⌜liveIn ι Γ b⌝ → Timed.openable b) ∗ □ (∀ b, ⌜∃ β, LftDead Γ β ∧ (ι.lft β).atom = b⌝ → †b)) ∗
      RawI.ownO g (shareIn ι (.shrLoan a τ_l)) ℓc) ⊢@{tProp GF CI}
    upd (interp := interpI) iprop(∃ k : {k : Nat // k < T_d.constructors.length ∧
        (∃ u, PL.Logic.StateReadC S ℓc.path ℓc.kind.tags u) ∧
        ∀ u w π', PL.Logic.StateReadC S ℓc.path ℓc.kind.tags u →
          PL.PlaceEval D S ℓc.path u (P₁ ++ Proj.deref :: P₂) w π' → ∃ T' τs' vs, w = .adt T' k τs' vs},
      Timed.liftI (stateInterp D S) ∗ RdI ∗
      ∀ τ_l' : Ty, ⌜Ty.Write τ_l (Pi₁ ++ PathElem.deref :: Pi₂) (ctorTy T_d T αs τs k.1) τ_l'⌝ →
        RawI.ownO g (shareIn ι (.shrLoan a τ_l')) ℓc)

end MatchRef

section MatchRefRule

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI]
  [IslandsFin GF CI interpI]
  {hD : D.WellFormed}

open Timed in
/-- THE RULE of case 4 (`stmtI_matchRef`): the statement of the open field `matchAdtShr` at a place satisfying
    `MatchRefOk⁺`. -/
theorem stmtI_matchRef (O : PlaceOracle GF D) (hE : ClExists GF CI interpI) (hcore : MatchRefCoreI GF D)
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
    (hmr : MatchRefOkP O.ok Γ Ω p π (.adt T (αs.map LftVar.ofOpt) τs))
    (hwf : ∀ k (hk : k ∈ branches), Env.WellFormed D Δ (Ωs k hk)) :
    SemSI GF D hD Δ Γ Ω s Out := by
  by_cases hne' : T_d.constructors = []
  · exact stmtI_matchAdtVoid O hE h₁ hp hT hne'
  subst h₁ hσ
  obtain ⟨π₁, a, τ_l, α, τ_r, P₁, P₂, Pi₁, Pi₂, ss, ns, hπ, ht, hp₁, hPd, hLP, hin⟩ := hmr
  set Pt := p.projs.take (p.projs.length - projCount (Env.shrTail Ω π))
  set Pd := p.projs.drop (p.projs.length - projCount (Env.shrTail Ω π))
  have hpq : p.projs = Pt ++ Pd := (List.take_append_drop _ _).symm
  intro E σ' ι F J hA hAdm hok
  have hlen : τs.length = T_d.typeVars.length :=
    (((Ty.Formed.adt_iff ..).1 (Inv.placeProj_formed hok.2.1 (O.toBC hp))).1 T_d hT).2.symm
  have hvl : (Ty.shrLoan a τ_l).allLifetimes (LftValidV Γ) := Inv.envAll_placeProj hok.1 (O.toBC hp₁)
  have hFl : (Ty.shrLoan a τ_l).Formed D := Inv.placeProj_formed hok.2.1 (O.toBC hp₁)
  have hWl : (Ty.shrLoan a τ_l).WellFormed D Δ := Inv.placeProj_wf hok.wf (O.toBC hp₁)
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
  imod (env_lookI O hE hp hok.ok hn (envSolid_of_agree hA Ω) S (by
      rw [shareIn_adt']; exact seen_look_nom (GF := GF) (D := D) S
        (by rw [unfoldEx_shareIn_adt hT, declAltsEx_allZero_iff]; exact hz))) $$ [HS HCl] with ⟨%hr, HS, HCl⟩
  · iframe
  icases +keep PL.Logic.curEnv_agree (D := D) $$ HS Hc with %hEnv
  obtain ⟨ℓ', hR', T'', n, τs'', vs'', hrd⟩ := hr
  have hpl := hR' _ hrd hEnv
  imod (env_focusI_with O hp₁ hok.ok hn (envSolid_of_agree hA Ω) (envShapes_of_agree hA hok.wf)) $$ HCl with HCl
  ihave HCl := clG_lives $$ HCl
  ihave HCl := clG_mono (sep_mono_left lives_openDead) $$ HCl
  ihave HCl := clG_open.mp $$ HCl
  ihave HCl := (clGo_embed (R := stateInterp D S)).mpr $$ [HS HCl]
  · iframe
  have hA1 : iprop(Timed.liftI (stateInterp D S) ∗ (RdI ∗
      ((□ (∀ b, ⌜liveIn ι Γ b⌝ → Timed.openable b) ∗ □ (∀ b, ⌜∃ β, LftDead Γ β ∧ (ι.lft β).atom = b⌝ → †b)) ∗
      ((∃ (ℓc : PLoc) (X : IProp GF) (g : Option ℚ),
      ⌜LeadsTo D E ⟨p.var, Pt⟩ ℓc X⌝ ∧ (Timed.liftI X ∗
        RawI.ownO g (shareIn ι (.shrLoan a τ_l)) ℓc ∗
        ∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π₁ τn Ω' ∧
          ι.layoutOf τn = ι.layoutOf (.shrLoan a τ_l) ∧
          τn.shape = (Ty.shrLoan a τ_l).shape⌝ →
          Timed.liftI X -∗ RawI.ownO g (shareIn ι τn) ℓc -∗ upd (envOwnI GF D (envLoc E) ι Ω'))) ∗ J)))) ⊢
      ∃ z : {z : PLoc × IProp GF × Option ℚ // LeadsTo D E ⟨p.var, Pt⟩ z.1 z.2.1}, upd (interp := interpI) iprop(
        ∃ k : {k : Nat // k < T_d.constructors.length ∧
            (∃ u, PL.Logic.StateReadC S z.1.1.path z.1.1.kind.tags u) ∧
            ∀ u w π', PL.Logic.StateReadC S z.1.1.path z.1.1.kind.tags u →
              PL.PlaceEval D S z.1.1.path u (P₁ ++ Proj.deref :: P₂) w π' → ∃ T' τs' vs, w = .adt T' k τs' vs},
          Timed.liftI (stateInterp D S) ∗ RdI ∗ Timed.liftI z.1.2.1 ∗
          (∀ τ_l' : Ty, ⌜Ty.Write τ_l (Pi₁ ++ PathElem.deref :: Pi₂) (ctorTy T_d T αs τs k.1) τ_l'⌝ →
            RawI.ownO z.1.2.2 (shareIn ι (.shrLoan a τ_l')) z.1.1) ∗
          ((∀ (τn : Ty) (Ω' : Env), ⌜Env.Write Ω π₁ τn Ω' ∧
            ι.layoutOf τn = ι.layoutOf (.shrLoan a τ_l) ∧
            τn.shape = (Ty.shrLoan a τ_l).shape⌝ →
            Timed.liftI z.1.2.1 -∗ RawI.ownO z.1.2.2 (shareIn ι τn) z.1.1 -∗ upd (envOwnI GF D (envLoc E) ι Ω')) ∗ J)) := by
    iintro ⟨HSI, HRd, HL, ⟨%ℓc, %X, %g, %hX, HX, HO, HW⟩, HJ⟩
    iexists ⟨(ℓc, X, g), hX⟩
    imod (hcore S ι Γ ℓc g Δ σ' F hA hT hne' hz hlen hvl hFl hWl hLP hin) $$ [HSI HRd HL HO] with ⟨%k, HSI, HRd, HO⟩
    · iframe
    imodintro
    iexists k
    iframe
  ihave HCl := clGo_mono hA1 $$ HCl
  icases clGo_existsU hE $$ HCl with ⟨%z, HCl⟩
  imod clGo_run $$ HCl with HCl
  icases clGo_exists hE $$ HCl with ⟨%k, HCl⟩
  obtain ⟨⟨ℓc, X, g⟩, hX⟩ := z
  obtain ⟨k, hk, ⟨u, hu⟩, hag⟩ := k
  icases clGo_embed.1 $$ HCl with ⟨HS, HCl⟩
  ihave HCl := clG_open.mpr $$ HCl
  icases clG_embed.1 $$ HCl with ⟨HX, HCl⟩
  have hY : ⊢@{IProp GF} stateInterp D S -∗ iprop(emp) -∗
      ⌜∃ v, PL.Logic.StateReadC S ℓc.path ℓc.kind.tags v ∧ PL.Logic.StateReadC S ℓc.path ℓc.kind.tags v⌝ := by
    iintro - -; ipureintro; exact ⟨u, hu, hu⟩
  icases +keep (hX S iprop(emp) _ hY) $$ HS Hc HX [] with %hplace
  · iempintro
  obtain ⟨v₀, hpt, hv₀⟩ := hplace
  have hkn : k = n := by
    obtain ⟨e, hx, hr0, he⟩ := hpl
    obtain ⟨e', hx', hr', he'⟩ := hpt
    have hxv := congrArg Place.var e
    have hPv := congrArg Place.projs e
    simp only at hxv hPv
    simp only [Place.mk.injEq] at e'
    obtain ⟨e1, rfl⟩ := e'
    rw [← e1, hxv, hx, Option.some.injEq] at hx'
    subst hx'
    rw [← hPv, hpq] at he
    obtain ⟨v₁, π₁', h₁, h₂⟩ := placeEval_split he
    obtain rfl := PL.StateRead.deterministic hr0 hr'
    obtain ⟨rfl, rfl⟩ := PL.PlaceEval.deterministic he' _ _ h₁
    rw [hPd] at h₂
    obtain ⟨_, _, _, hw'⟩ := hag _ _ _ hv₀ h₂
    simp only [PL.Value.adt.injEq] at hw'
    exact hw'.2.1.symm
  subst hkn
  have hc : k ∈ branches := hcov k hk
  have hpv := hpl
  have hwn := hw k hc
  rw [hπ] at hwn
  obtain ⟨υ', hυ, hW₁⟩ := envPlaceProj_write_split (O.toBC hp₁) hwn
  obtain ⟨τ₁, rfl, hW₂⟩ := write_shrLoan_inv hυ
  rw [ht] at hW₂
  obtain ⟨υ'', hυ'', hW₃⟩ := placeProj_write_split hLP.placeProj (Q := PathElem.deref :: Pi₂) hW₂
  obtain ⟨τ_r', rfl, hW₄⟩ := write_shrBorrow_inv hυ''
  have hsr := innerPath_write_shape hin hW₄ (by simp [Ty.shape])
  have hsb : (Ty.shrBorrow (some (LftVar.free α)) τ_r').shape = (Ty.shrBorrow (some (LftVar.free α)) τ_r).shape := by
    simp [Ty.shape, hsr]
  have hsh₁ : τ₁.shape = τ_l.shape := hLP.write_shape hW₃ hsb
  have hsh : (Ty.shrLoan a τ₁).shape = (Ty.shrLoan a τ_l).shape := by
    simp only [Ty.shape, hsh₁]
  have hlay : ι.layoutOf (.shrLoan a τ₁) = ι.layoutOf (.shrLoan a τ_l) := by
    simp only [Interp.layoutOf, Interp.shapeOf, hsh]
  ihave HCl := clG_embed.2 $$ [HX HCl]
  · isplitl [HX]
    · iexact HX
    · iexact HCl
  ihave HCl := clG_mono (Q := upd (interp := interpI) iprop(envOwnI GF D (envLoc E) ι (Ωs k hc) ∗ J)) (by
    iintro ⟨HX, HO, HW, HJ⟩
    ihave HO := HO $$ %τ₁ %hW₂
    ihave HE := HW $$ %_ %(Ωs k hc) %⟨hW₁, hlay, hsh⟩ HX HO
    imod HE
    imodintro
    iframe) $$ HCl
  imod clG_run $$ HCl with HCl
  imodintro
  iexists k
  isplitr
  · ipureintro
    exact ⟨⟨T'', τs'', vs'', _, hpv⟩, _, substCtorBranches_get?' hc⟩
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

end MatchRefRule

end BorrowCheck.BL.RulesI
