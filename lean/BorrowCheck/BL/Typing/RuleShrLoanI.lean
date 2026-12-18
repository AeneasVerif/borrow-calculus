module

public import BorrowCheck.BL.Typing.RuleShrI
public import BorrowCheck.BL.Typing.RuleAddrI
public import BorrowCheck.BL.Typing.ClockI
public import BorrowCheck.BL.Typing.RuleCopyI
public import BorrowCheck.BL.Spec.FirmTy
public import BorrowCheck.BL.Sem.PlainCodeLoc
public import BorrowCheck.BL.Sem.ReadOrderLoc
public import BorrowCheck.BL.Sem.CodeLoc

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: facts for `Rv-SharedBorrow-Loan` (firm types are plain, the clock crossing a live owner) and the copy of a
    shared loan read through the lender. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS wp stateInterp curEnv pointsTo)
open Iris Iris.BI

theorem tyPlaceProj_write_self {Γ : LftCtx} {τ τ' : Ty} {P : List Proj} {k : Capa} {Pi : PathElems}
    (h : Ty.PlaceProj Γ τ P k τ' Pi) : Ty.Write τ Pi τ' τ := by
  induction h using Ty.PlaceProj.rec with
  | base => subst_vars; exact .empty rfl
  | derefBox => subst_vars; exact .derefBox rfl rfl rfl ‹_›
  | derefMutBorrow => subst_vars; exact .mutBorrow (α := some _) rfl rfl rfl ‹_›
  | derefShrBorrow => subst_vars; exact .shrBorrow (α := some _) rfl rfl rfl ‹_›
  | enterMutLoan => subst_vars; exact .mutLoan rfl rfl rfl ‹_›
  | enterShrLoan => subst_vars; exact .shrLoan rfl rfl rfl ‹_›
  | enterResLoan => subst_vars; exact .resLoan rfl rfl rfl ‹_›
  | fieldTuple _ _ _ hi _ ih => subst_vars; exact .fieldTuple rfl rfl (by rw [List.set_getElem_self]) hi ih
  | fieldCons _ _ _ hf _ ih => subst_vars; exact .fieldCons rfl rfl (by rw [List.set_getElem_self]) hf ih

/-- Writing back the type a place holds changes nothing. -/
theorem envWrite_self {Γ : LftCtx} {Ω : Env} {p : Place} {k : Capa} {τ : Ty} {π : Path}
    (h : Env.PlaceProj Γ Ω p k τ π) : Env.Write Ω π τ Ω := by
  obtain ⟨-, hπ, -, hl, hp⟩ := h
  refine .base hπ ?_ hl (tyPlaceProj_write_self hp)
  obtain ⟨⟨x, t⟩, hb, rfl⟩ := Option.map_eq_some_iff.1 hl
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.1 hb
  obtain ⟨bs⟩ := Ω
  simp only [Env.update, hb]
  rw [← he, List.set_getElem_self]

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI] [IslandsFin GF CI interpI]

local notation "T" => tProp GF CI

section ShrBorrowLoan

/-- Crossing a live owner under a shared reference, at the clock. -/
theorem clG_shrOwner {ι : Interp CAtom} {F : Iface} {Γ : LftCtx} {a m : CAtom} {ℓ : PLoc} {R : T}
    {C P τ : Share CAtom BCK BC.Shape} :
    ClG ι F Γ iprop(Timed.alive m.atom ∗ Timed.alive a.atom ∗ Timed.incl a.atom m.atom ∗
      (shrI (.life (.edit C P) m τ) a.atom ℓ ∗ R)) ⊢ |==> ClG ι F Γ iprop(shrI C a.atom ℓ ∗ R) := by
  refine (clGo_mono ?_).trans clGo_run
  iintro ⟨HR, Hm, Ha, Hi, HS, HQ⟩
  imod (shrI_owner (GF := GF) (Loc := PLoc) (a := a) (m := m) (C := C) (P := P) (τ := τ) (ℓ := ℓ)) $$
    [Hi Ha Hm HR HS] with ⟨HR, HS⟩
  · iframe Hi Ha Hm HR HS
  imodintro
  iframe

end ShrBorrowLoan

end BorrowCheck.BL.RulesI
