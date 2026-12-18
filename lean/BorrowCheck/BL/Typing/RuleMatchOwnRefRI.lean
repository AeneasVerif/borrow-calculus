module

public import BorrowCheck.BL.Typing.RuleMatchOwnMidI
public import BorrowCheck.BL.Typing.RuleAllI
public import BorrowCheck.BL.Sem.MatchOwnMidLoc
public import BorrowCheck.BL.Sem.MatchOwnMidRLoc

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L6: case 3 of the owner's `match` (`MatchOwnOk⁺`) with NO residual: the middle `OwnRefMiddle` is proved
    (`ownRefMiddleR`, by the walk in hand on the resource), and the dispatch's field `matchAdtShr` is closed on
    `MatchOwnOk⁺`. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI BorrowCheck.BL.ResCore
open BorrowCheck.PL.Logic (PLHeapGS WpGS stateInterp)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
variable [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI]
  [IslandsO GF CI interpI] [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI]
  [IslandsFin GF CI interpI]

/-- THE MIDDLE OF CASE 3, proved. -/
theorem ownRefMiddleR
    [RdrSwitch GF PLoc PL.Value BCK BC.Shape interpI]
    [IslandsIdxDead GF CI interpI] : OwnRefMiddle GF D := by
  intro Γ ι T T_d αs τs τ_l P Pi ss a S ℓ g hD hT hlen hne hz hLP hF hV
  rw [shareIn_shrLoan]
  iintro ⟨#HL, HR, HS, HO⟩
  ihave ⟨%n, HRn, Hback⟩ := (rdI_index (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (Val := PL.Value)) $$ HR
  ihave Hd := (lives_deadAll (GF := GF) (ι := ι) (Γ := Γ)) $$ HL
  ihave Hl := (lives_openableAll (GF := GF) (ι := ι) (Γ := Γ)) $$ HL
  imod (matchOwn_midR (Val := PL.Value) (n := n) (S := S) (g := g) (ι := ι) (A := ι.lft (LftVar.toFree? a)) (ℓ := ℓ) hD hT hlen (loanPathP_getAtG hLP hF) hne hz
    (loanPathP_pathAts hLP hF hV) (loanPathP_keyAfterRef hLP)) $$ [HRn Hd Hl HS HO]
    with ⟨HRn, HS, %k, %vs, %v, %⟨hk, hr, hc⟩, %U', %hU', HO⟩
  · isplitl [HRn]; iexact HRn; isplitl [Hd]; iexact Hd; isplitl [Hl]; iexact Hl; isplitl [HS]; iexact HS; iexact HO
  imodintro
  iexists k
  isplit
  · ipureintro; exact ⟨hk, v, vs, hr, hc⟩
  · isplitl [HS]; iexact HS
    isplitl [Hback HRn]; iapply Hback; iexact HRn
    iexists U'
    isplit
    · ipureintro; exact hU'
    · iapply (ownOR_ownO (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (Val := PL.Value)); iexact HO

open Timed in
/-- THE OWNER'S `match` THROUGH ITS OWN SHARED LOAN (case 3, `MatchOwnOk⁺`): no residual. -/
theorem stmtI_matchOwnRef
    [RdrSwitch GF PLoc PL.Value BCK BC.Shape interpI]
    [IslandsIdxDead GF CI interpI] {hD : D.WellFormed} (O : PlaceOracle GF D) (ts : TypeSound D)
    (hE : ClExists GF CI interpI)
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
    SemSI GF D hD Δ Γ Ω s Out :=
  stmtI_matchOwnRefMid O ts hE ownRefMiddleR h₁ hp hT hz hcov hσ hw hsub hb hml hwf

/--
info: 'BorrowCheck.BL.RulesI.stmtI_matchOwnRef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stmtI_matchOwnRef

end BorrowCheck.BL.RulesI
