module

public import BorrowCheck.BL.Typing.RuleOpI
public import BorrowCheck.BL.Typing.FnLeafI
public import BorrowCheck.BL.Sem.FnReadI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: the function pointers of PL at the witness codes. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI BorrowCheck.BL.Timed
open BorrowCheck.PL.Logic (PLHeapGS)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] {D : DeclCtx} [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [LeafFnI GF D]

theorem fnCodeVal_iff {k : BCK} {v : PL.Value} : FnCodeVal D k v ↔
    ∃ g τs, k = .item g (τs.map BC.Ty.shape) ∧ v = .fnPtr g τs ∧ ∀ τ ∈ τs, τ.WellFormed D .empty := by
  rcases k with _ | _ | ⟨g, shs⟩ | _ <;> simp only [FnCodeVal, reduceCtorEq, false_and, exists_false]
  constructor
  · rintro ⟨τs, rfl, rfl, h⟩; exact ⟨g, τs, rfl, rfl, h⟩
  · rintro ⟨g', τs, e, rfl, h⟩; cases e; exact ⟨τs, rfl, rfl, h⟩

/-- **Reading a function pointer.** A value below a pointer type is PL's pointer to an item `g` at closed type
    arguments, and `g` at their shapes serves the type from now on. -/
theorem ownVI_fnPtr_read {k : BCK} {ats : List CAtom} {b : BC.Shape} {v : PL.Value} :
    RawI.ownVI (GF := GF) (Loc := PLoc) (.fn (.ty k) ats b) v ⊢@{tProp GF CI}
      ∃ g τs, ⌜v = .fnPtr g τs ∧ ∀ τ ∈ τs, τ.WellFormed D .empty⌝ ∧
        Timed.fact fun w => servesBC w (.item g (τs.map BC.Ty.shape)) [] k ats := by
  refine RawI.ownVI_fnTy.trans (exists_elim fun kw => exists_elim fun asw => ?_)
  iintro ⟨Hf, Hs⟩
  ihave %hc := (Timed.liftI_mono (LeafFnI.read (GF := GF) (D := D) kw b v)).trans (RawI.liftI_pure (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)) $$ Hf
  obtain ⟨g, τs, rfl, rfl, hw⟩ := fnCodeVal_iff.1 hc
  iexists g, τs
  iapply (and_intro (pure_intro ⟨rfl, hw⟩) .rfl)
  · have hm : Timed.fact (fun w => servesBC w (.item g (τs.map BC.Ty.shape)) asw k ats) ⊢@{tProp GF CI}
        Timed.fact fun w => servesBC w (.item g (τs.map BC.Ty.shape)) [] k ats := Timed.fact_mono fun w h => by
      obtain ⟨-, -, -, -, -, -, rfl, -⟩ := servesBC_iff.1 h
      exact h
    iapply hm
    iexact Hs

end BorrowCheck.BL.RulesI
