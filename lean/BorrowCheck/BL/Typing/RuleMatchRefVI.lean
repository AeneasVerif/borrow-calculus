module

public import BorrowCheck.BL.Typing.RuleMatchRefCoreI
public import BorrowCheck.BL.Sem.MatchRefWalkVLoc

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L6: case 4 with no residual: `MatchRefCoreI` by `matchRef_rootLV`, and THE RULE `stmtI_matchRefV`. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI BorrowCheck.BL.ResCore
open BorrowCheck.PL.Logic (PLHeapGS WpGS stateInterp)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
variable [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI]
  [IslandsFin GF CI interpI]

/-- `MatchRefCoreI` with no residual: `matchRef_rootLV`. -/
theorem matchRefCore_ofV
    [RdrSwitch GF PLoc PL.Value BCK BC.Shape interpI]
    [IslandsIdxDead GF CI interpI]
    (hD : D.WellFormed) : MatchRefCoreI GF D := by
  intro S ι Γ T T_d αs τs a τ_l τ_r α P₁ P₂ Pi₁ Pi₂ ss ns ℓc g Δ σ F hA hT hne hz hlen hvl hFl hWl hLP hin
  have hF : τ_l.Formed D := (Ty.Formed.shrLoan_iff ..).1 hFl
  have hV : τ_l.ValidLifetimes Γ := (Ty.ValidLifetimes_shrLoan.1 hvl).2
  have hvb : (Ty.shrBorrow (some (LftVar.free α)) τ_r).allLifetimes (LftValidV Γ) :=
    Inv.placeProj_all hLP.placeProj (Ty.allValidLifetimes_iff.1 hV)
  simp only [Ty.allLifetimes] at hvb
  have hα : LftLive Γ α := LftValidV_free.1 hvb.1
  have hFb : (Ty.shrBorrow (some (LftVar.free α)) τ_r).Formed D := Inv.tyPlaceProj_formed hLP.placeProj hF
  have hFr : τ_r.Formed D := (Ty.Formed.shrBorrow_iff ..).1 hFb
  have hG := loanPathP_getAtG (ι := ι) hLP hF
  rw [shareIn_shrBorrowF] at hG
  have hPA := loanPathP_pathAts (ι := ι) hLP hF hV
  have hnp : (shareIn ι τ_r).NarrowPathL ns := innerPath_narrowPathL hT hne hz hin hFr
  rw [shareIn_shrLoan]
  iintro ⟨HS, HR, ⟨#Hl, #Hd⟩, HO⟩
  ihave ⟨%n, HRn, Hback⟩ := (rdI_index (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (Val := PL.Value)) $$ HR
  ihave ⟨HDd, HAl⟩ := (lives_facts_open (GF := GF) (Loc := PLoc) (ι := ι) (Γ := Γ)) $$ [Hl Hd]
  · isplitl []; iexact Hl; iexact Hd
  have hroot := matchRef_rootLV (GF := GF) (Val := PL.Value) (n := n) (S := S) (g := g) (ℓ := ℓc) (A := ι.lft (LftVar.toFree? a)) hG hPA ⟨some α, hα, rfl⟩ rfl
    (loanPathP_keyAfterRef hLP) hnp
    (fun e he => by obtain ⟨β, hβ, rfl⟩ := innerPath_readAtom hin hvb.2 hFr he; exact ⟨some β, hβ, rfl⟩)
    (fun e he => by obtain ⟨β, hβ, rfl⟩ := innerPath_loanAtom hin hFr he; exact ⟨β, hβ, rfl⟩)
  unfold RefOut at hroot
  imod hroot $$ [HRn HDd HAl HS HO]
    with ⟨HRn, HS, %v, %ℓz, %ℓ_y, %Ly, %U', %k, %ℓk, %vk, %bk, %vs, %⟨h1, h2, h3, h4, h5, h6, h7⟩, HO⟩
  · isplitl [HRn]; iexact HRn; isplitl [HDd]; iexact HDd; isplitl [HAl]; iexact HAl; isplitl [HS]; iexact HS
    iexact HO
  have hk : k < T_d.constructors.length := narrowAt_ctor_lt hD hT hlen hz hin hFr h4
  obtain ⟨u, hu⟩ := readsPLG_head h1
  imodintro
  iexists ⟨k, hk, ⟨u, hu⟩, fun u' w' π' hu' he => matchRef_tag_agree hLP hF hin.proj h1 hu' h3 h5 h6 h7 he⟩
  isplitl [HS]; iexact HS
  isplitl [Hback HRn]; iapply Hback; iexact HRn
  iintro %τ_l' %hW
  obtain ⟨υ'', hυ'', hW₃⟩ := placeProj_write_split hLP.placeProj (Q := PathElem.deref :: Pi₂) hW
  obtain ⟨τ_r', rfl, hW₄⟩ := write_shrBorrow_inv hυ''
  have hsr := innerPath_write_shape hin hW₄ (by simp [Ty.shape])
  have hsb : (Ty.shrBorrow (some (LftVar.free α)) τ_r').shape = (Ty.shrBorrow (some (LftVar.free α)) τ_r).shape := by
    simp [Ty.shape, hsr]
  have hSet := loanPathP_write (ι := ι) hLP hF hW₃ hsb
  have eU : U' = shareIn ι τ_r' := narrowAt_write hD hT hlen hz hin hFr h4 hW₄
  have hsh : ι.shapeOf τ_r' = ι.shapeOf τ_r := by simp only [Interp.shapeOf, hsr]
  have hly : ι.layoutOf τ_r' = ι.layoutOf τ_r := by simp only [Interp.layoutOf, Interp.shapeOf, hsr]
  rw [shareIn_shrBorrowF, shareIn_shrBorrowF, hsh, hly, ← eU] at hSet
  rw [shareIn_shrLoan]
  iapply HO
  ipureintro
  exact hSet

/-- The loaned type of `x : &'β mut &'α T` lent shared: `match **x`. -/
abbrev tyMutRef (β α : Lifetime) (τ_p τ_r : Ty) : Ty :=
  .mutBorrow (some (LftVar.free β)) τ_p (.shrBorrow (some (LftVar.free α)) τ_r)

/-- The loaned type of a reserved loan whose current content is `&'α T` lent shared: `match *x`. -/
abbrev tyResRef (γ δ : Option Lifetime) (α : Lifetime) (τ_p τ_r τ_f : Ty) : Ty :=
  .resLoan (LftVar.ofOpt γ) τ_p (.shrBorrow (some (LftVar.free α)) τ_r) (LftVar.ofOpt δ) τ_f

theorem loanPathP_mutRef {Γ : LftCtx} {β α : Lifetime} {τ_p τ_r : Ty} :
    LoanPathP Γ (tyMutRef β α τ_p τ_r) [.deref] [.deref] (.shrBorrow (some (LftVar.free α)) τ_r) [.ref, .key] :=
  .mutBorrow .base

theorem loanPathP_resRef {Γ : LftCtx} {γ δ : Option Lifetime} {α : Lifetime} {τ_p τ_r τ_f : Ty}
    (hγ : LftLiveOpt Γ γ) :
    LoanPathP Γ (tyResRef γ δ α τ_p τ_r τ_f) [] [.loan] (.shrBorrow (some (LftVar.free α)) τ_r) [.own] :=
  .resLoan hγ .base

theorem placeProj_mutRef {Γ : LftCtx} {x : String} {a : Option Lifetime} {β α : Lifetime} {τ_p τ_r : Ty} :
    Env.PlaceProj Γ ⟨[(x, .shrLoan (LftVar.ofOpt a) (tyMutRef β α τ_p τ_r))]⟩ ⟨x, [.deref, .deref]⟩ .immut τ_r
      ⟨0, [.loan, .deref, .deref]⟩ :=
  .base rfl rfl (by simp [Env.pos]) rfl (.enterShrLoan (α := a) (by rw [liftOpt_eq_ofOpt]) rfl (by decide)
    (.derefMutBorrow rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.base rfl rfl) (.inl rfl)) (.inl (by decide))))

theorem placeProj_resRef {Γ : LftCtx} {x : String} {a : Option Lifetime} {γ δ : Option Lifetime} {α : Lifetime}
    {τ_p τ_r τ_f : Ty} (hγ : LftLiveOpt Γ γ) :
    Env.PlaceProj Γ ⟨[(x, .shrLoan (LftVar.ofOpt a) (tyResRef γ δ α τ_p τ_r τ_f))]⟩ ⟨x, [.deref]⟩ .immut τ_r
      ⟨0, [.loan, .loan, .deref]⟩ :=
  .base rfl rfl (by simp [Env.pos]) rfl (.enterShrLoan (α := a) (by rw [liftOpt_eq_ofOpt]) rfl (by decide)
    (.enterResLoan (α := γ) (β := δ) (by rw [liftOpt_eq_ofOpt, liftOpt_eq_ofOpt]) rfl hγ (.inl (by decide)) (.derefShrBorrow rfl rfl rfl (.base rfl rfl) (.inl rfl))))

/-- BC types `match **x` at `x : shr-loan(&'β mut &'α T)` by case 4. -/
theorem matchRefOkP_mutRef {Γ : LftCtx} {x : String} {a : Option LftVar} {β α : Lifetime} {τ_p τ_r : Ty} :
    MatchRefOkP Env.PlaceProj Γ ⟨[(x, .shrLoan a (tyMutRef β α τ_p τ_r))]⟩ ⟨x, [.deref, .deref]⟩
      ⟨0, [.loan, .deref, .deref]⟩ τ_r :=
  matchRefOkP_of_loanRef ⟨[], [.deref], [], ⟨0, []⟩, [.deref], [], a, _, α, τ_r, _, [], rfl, rfl,
    .base rfl rfl (by simp [Env.pos]) rfl (.base rfl rfl), loanPathP_mutRef, .base⟩

/-- BC types `match *x` at `x : shr-loan(resLoan γ τ_p (&'α T) δ τ_f)` by case 4. -/
theorem matchRefOkP_resRef {Γ : LftCtx} {x : String} {a : Option LftVar} {γ δ : Option Lifetime} {α : Lifetime}
    {τ_p τ_r τ_f : Ty} (hγ : LftLiveOpt Γ γ) :
    MatchRefOkP Env.PlaceProj Γ ⟨[(x, .shrLoan a (tyResRef γ δ α τ_p τ_r τ_f))]⟩ ⟨x, [.deref]⟩
      ⟨0, [.loan, .loan, .deref]⟩ τ_r :=
  matchRefOkP_of_loanRef ⟨[], [], [], ⟨0, []⟩, [.loan], [], a, _, α, τ_r, _, [], rfl, rfl,
    .base rfl rfl (by simp [Env.pos]) rfl (.base rfl rfl), loanPathP_resRef hγ, .base⟩

open Timed in
/-- THE RULE of case 4 with no residual. -/
theorem stmtI_matchRefV
    [RdrSwitch GF PLoc PL.Value BCK BC.Shape interpI]
    [IslandsIdxDead GF CI interpI]
    {hD : D.WellFormed} (O : PlaceOracle GF D) (hE : ClExists GF CI interpI)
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
    SemSI GF D hD Δ Γ Ω s Out :=
  stmtI_matchRef O hE (matchRefCore_ofV hD) h₁ hp hT hz hcov hσ hw hsub hb hmr hwf

open Timed in
/-- THE RULE at `match **x`, `x : shr-loan(&'β mut &'α T)`, BC's own place judgement. -/
theorem stmtI_matchRefV_mutRef
    [RdrSwitch GF PLoc PL.Value BCK BC.Shape interpI]
    [IslandsIdxDead GF CI interpI]
    {hD : D.WellFormed} (L : PlaceLawsI GF D) (hE : ClExists GF CI interpI)
    {x : String} {a : Option Lifetime} {α : Lifetime} {β : Lifetime} {τ_p : Ty}
    {Δ : TyVarCtx} {Γ : LftCtx} {s : Statement} {Out : Set Outcome}
    {T : String} {τs : List Ty} {T_d : TypeDecl} {branches : PartialMap Nat Block}
    {αs : List (Option Lifetime)} {σ : Subst} {Ωs : (k : Nat) → k ∈ branches → Env}
    {Outs : (k : Nat) → k ∈ branches → Set Outcome}
    (h₁ : s = .match ⟨x, [.deref, .deref]⟩ branches)
    (hT : D.HasTypeDecl T T_d) (hz : ∀ C ∈ T_d.constructors, C.exists = [])
    (hcov : ∀ n < T_d.constructors.length, n ∈ branches) (hσ : σ = T_d.substParams αs τs)
    (hw : ∀ k (hk : k ∈ branches), Env.Write ⟨[(x, .shrLoan (LftVar.ofOpt a) (tyMutRef β α τ_p (.adt T (αs.map LftVar.ofOpt) τs)))]⟩ ⟨0, [.loan, .deref, .deref]⟩ (.cons T k τs ((T_d.ctor k).types.map (Ty.subst σ))) (Ωs k hk))
    (hsub : ∀ k (hk : k ∈ branches), Outs k hk ⊆ Out)
    (hb : ∀ k (hk : k ∈ branches), SemBI GF D hD Δ Γ (Ωs k hk) branches[k] (Outs k hk))
    (hwf : ∀ k (hk : k ∈ branches), Env.WellFormed D Δ (Ωs k hk)) :
    SemSI GF D hD Δ Γ ⟨[(x, .shrLoan (LftVar.ofOpt a) (tyMutRef β α τ_p (.adt T (αs.map LftVar.ofOpt) τs)))]⟩ s Out :=
  stmtI_matchRefV (PlaceOracle.ofLaws L) hE h₁ placeProj_mutRef hT hz hcov hσ hw hsub hb matchRefOkP_mutRef hwf

open Timed in
/-- THE RULE at `match *x` through a reserved loan whose content is `&'α T`, BC's own place judgement. -/
theorem stmtI_matchRefV_resRef
    [RdrSwitch GF PLoc PL.Value BCK BC.Shape interpI]
    [IslandsIdxDead GF CI interpI]
    {hD : D.WellFormed} (L : PlaceLawsI GF D) (hE : ClExists GF CI interpI)
    {x : String} {a : Option Lifetime} {α : Lifetime} {Γ : LftCtx} {γ δ : Option Lifetime} {τ_p τ_f : Ty} (hγ : LftLiveOpt Γ γ)
    {Δ : TyVarCtx} {s : Statement} {Out : Set Outcome}
    {T : String} {τs : List Ty} {T_d : TypeDecl} {branches : PartialMap Nat Block}
    {αs : List (Option Lifetime)} {σ : Subst} {Ωs : (k : Nat) → k ∈ branches → Env}
    {Outs : (k : Nat) → k ∈ branches → Set Outcome}
    (h₁ : s = .match ⟨x, [.deref]⟩ branches)
    (hT : D.HasTypeDecl T T_d) (hz : ∀ C ∈ T_d.constructors, C.exists = [])
    (hcov : ∀ n < T_d.constructors.length, n ∈ branches) (hσ : σ = T_d.substParams αs τs)
    (hw : ∀ k (hk : k ∈ branches), Env.Write ⟨[(x, .shrLoan (LftVar.ofOpt a) (tyResRef γ δ α τ_p (.adt T (αs.map LftVar.ofOpt) τs) τ_f))]⟩ ⟨0, [.loan, .loan, .deref]⟩ (.cons T k τs ((T_d.ctor k).types.map (Ty.subst σ))) (Ωs k hk))
    (hsub : ∀ k (hk : k ∈ branches), Outs k hk ⊆ Out)
    (hb : ∀ k (hk : k ∈ branches), SemBI GF D hD Δ Γ (Ωs k hk) branches[k] (Outs k hk))
    (hwf : ∀ k (hk : k ∈ branches), Env.WellFormed D Δ (Ωs k hk)) :
    SemSI GF D hD Δ Γ ⟨[(x, .shrLoan (LftVar.ofOpt a) (tyResRef γ δ α τ_p (.adt T (αs.map LftVar.ofOpt) τs) τ_f))]⟩ s Out :=
  stmtI_matchRefV (PlaceOracle.ofLaws L) hE h₁ (placeProj_resRef hγ) hT hz hcov hσ hw hsub hb (matchRefOkP_resRef hγ) hwf

/--
info: 'BorrowCheck.BL.RulesI.stmtI_matchRefV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stmtI_matchRefV

/--
info: 'BorrowCheck.BL.RulesI.stmtI_matchRefV_mutRef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stmtI_matchRefV_mutRef

/--
info: 'BorrowCheck.BL.RulesI.stmtI_matchRefV_resRef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stmtI_matchRefV_resRef

end BorrowCheck.BL.RulesI
