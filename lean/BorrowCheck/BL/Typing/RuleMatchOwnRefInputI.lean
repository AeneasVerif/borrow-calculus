module

public import BorrowCheck.BL.Typing.RuleMatchOwnRefRI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L6: `stmtI_matchOwnRef` at real inputs: `match *x` where the owner `x` has lent itself shared, `x` a mutable
    reference `&'α mut T` (`LoanPathP.mutBorrow .base`) or a box `Box<T>`
    (`LoanPathP.box .base`); BC's premises of the place are discharged, the branches' meanings are the rule's. -/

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

/-- One live lifetime. -/
def lftOne (α : Lifetime) : LftCtx where
  live := {α}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

/-- `x ↦ shrLoan τ_l`. -/
def envLent (τ_l : Ty) : Env := ⟨[("x", .shrLoan none τ_l)]⟩

theorem matchOwnOkP_deref {Γ : LftCtx} {τ_l τ : Ty} {ss : List SStepG}
    (hτ : Ty.PlaceProj Γ τ_l [.deref] .immut τ [.deref]) (hLP : LoanPathP Γ τ_l [.deref] [.deref] τ ss)
    (hS : afterShr (.shrLoan none τ_l) [.loan, .deref] = some [.deref]) :
    Env.PlaceProj Γ (envLent τ_l) ⟨"x", [.deref]⟩ .immut τ ⟨0, [.loan, .deref]⟩ ∧
    MatchOwnOkP Env.PlaceProj Γ (envLent τ_l) ⟨"x", [.deref]⟩ ⟨0, [.loan, .deref]⟩ τ := by
  have hT : Env.shrTail (envLent τ_l) ⟨0, [.loan, .deref]⟩ = [.deref] := by
    simp [Env.shrTail, envLent, Env.lookup, hS]
  refine ⟨.base rfl rfl rfl rfl (.enterShrLoan (α := none) rfl rfl (by decide) hτ), ⟨0, []⟩, none, τ_l, ss, ?_, ?_, ?_⟩
  · rw [hT]; rfl
  · rw [hT]; exact .base rfl rfl rfl rfl (.base rfl rfl)
  · rw [hT]; exact hLP

/-- `match *x` with `x : &'α mut T` lent shared: case 3 with no residual, at `&'α mut T`. -/
theorem stmtI_matchOwnRef_mutBorrow
    [RdrSwitch GF PLoc PL.Value BCK BC.Shape interpI] [IslandsIdxDead GF CI interpI] {hD : D.WellFormed}
    (L : PlaceLawsI GF D) (ts : TypeSound D) {T : String} {T_d : TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hz : ∀ C ∈ T_d.constructors, C.exists = []) (α : Lifetime)
    {Δ : TyVarCtx} {Out : Set Outcome} {branches : PartialMap Nat Block} {Ωs : (k : Nat) → k ∈ branches → Env}
    {Outs : (k : Nat) → k ∈ branches → Set Outcome}
    (hcov : ∀ n < T_d.constructors.length, n ∈ branches)
    (hw : ∀ k (hk : k ∈ branches), Env.Write (envLent (.mutBorrow (some (LftVar.free α)) (.adt T [] []) (.adt T [] [])))
      ⟨0, [.loan, .deref]⟩ (.cons T k [] ((T_d.ctor k).types.map (Ty.subst (T_d.substParams [] [])))) (Ωs k hk))
    (hsub : ∀ k (hk : k ∈ branches), Outs k hk ⊆ Out)
    (hb : ∀ k (hk : k ∈ branches), SemBI GF D hD Δ (lftOne α) (Ωs k hk) branches[k] (Outs k hk))
    (hwf : ∀ k (hk : k ∈ branches), Env.WellFormed D Δ (Ωs k hk)) :
    SemSI GF D hD Δ (lftOne α) (envLent (.mutBorrow (some (LftVar.free α)) (.adt T [] []) (.adt T [] [])))
      (.match ⟨"x", [.deref]⟩ branches) Out := by
  obtain ⟨hp, hml⟩ := matchOwnOkP_deref (Γ := lftOne α) (ss := [.ref, .key])
    (.derefMutBorrow (α := α) rfl rfl rfl (.base rfl rfl) (.inl (by simp))) (LoanPathP.mutBorrow .base) rfl
  exact stmtI_matchOwnRef (αs := []) (τs := []) (PlaceOracle.ofLaws L) ts clExists rfl hp hT hz hcov rfl hw hsub hb
    hml hwf

/-- `match *x` with `x : Box<T>` lent shared: case 3 with no residual. -/
theorem stmtI_matchOwnRef_box
    [RdrSwitch GF PLoc PL.Value BCK BC.Shape interpI] [IslandsIdxDead GF CI interpI] {hD : D.WellFormed}
    (L : PlaceLawsI GF D) (ts : TypeSound D) {T : String} {T_d : TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hz : ∀ C ∈ T_d.constructors, C.exists = [])
    {Δ : TyVarCtx} {Γ : LftCtx} {Out : Set Outcome} {branches : PartialMap Nat Block}
    {Ωs : (k : Nat) → k ∈ branches → Env} {Outs : (k : Nat) → k ∈ branches → Set Outcome}
    (hcov : ∀ n < T_d.constructors.length, n ∈ branches)
    (hw : ∀ k (hk : k ∈ branches), Env.Write (envLent (.box (.adt T [] [])))
      ⟨0, [.loan, .deref]⟩ (.cons T k [] ((T_d.ctor k).types.map (Ty.subst (T_d.substParams [] [])))) (Ωs k hk))
    (hsub : ∀ k (hk : k ∈ branches), Outs k hk ⊆ Out)
    (hb : ∀ k (hk : k ∈ branches), SemBI GF D hD Δ Γ (Ωs k hk) branches[k] (Outs k hk))
    (hwf : ∀ k (hk : k ∈ branches), Env.WellFormed D Δ (Ωs k hk)) :
    SemSI GF D hD Δ Γ (envLent (.box (.adt T [] []))) (.match ⟨"x", [.deref]⟩ branches) Out := by
  obtain ⟨hp, hml⟩ := matchOwnOkP_deref (Γ := Γ) (ss := [.box])
    (.derefBox rfl rfl rfl (.base rfl rfl)) (LoanPathP.box .base) rfl
  exact stmtI_matchOwnRef (αs := []) (τs := []) (PlaceOracle.ofLaws L) ts clExists rfl hp hT hz hcov rfl hw hsub hb
    hml hwf

/--
info: 'BorrowCheck.BL.RulesI.stmtI_matchOwnRef_mutBorrow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stmtI_matchOwnRef_mutBorrow

/--
info: 'BorrowCheck.BL.RulesI.stmtI_matchOwnRef_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stmtI_matchOwnRef_box

end BorrowCheck.BL.RulesI
