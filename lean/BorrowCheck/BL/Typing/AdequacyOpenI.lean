module

public import BorrowCheck.BL.Typing.AdequacyI
public import BorrowCheck.BL.Typing.RuleAllI
public import BorrowCheck.BL.Typing.SoundType
public import BorrowCheck.BL.Spec.SoundMove

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

/-! L7: `bc_sound_model` with what is open as its hypotheses: the type-level open records, the rule-level open
    records at every registry, the side hypotheses of the proved rules. -/

set_option linter.concreteInstances false

namespace BorrowCheck.BL.AdequacyI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI BorrowCheck.BL.RulesI
open BorrowCheck.PL.Logic (PLHeapGS WpGS)
open Iris Iris.BI Timed
open Islands2 (Codes IReq RegG NMap Pin)

/-- The type-level side of the proved rules, from the type level's open records. -/
theorem sideT_of_open {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed)
    (LF : ∀ Δ, Sound.ForgettableLawsOpen World CAtom D Δ) : SideT D :=
  ⟨TypeSound.of_open hD (fun _ => ⟨⟩) LF, fun h => Sound.moveable_sound_wf hD h⟩

/-- BC is sound on the new stack, given: the declarations well formed and borrow-checked; the open fields of the
    type-level records; the open fields of the rule-level records at every registry. -/
theorem bc_sound_open {GF : BundledGFunctors} {D : DeclCtx} [AdtsDecls D] [InvGpreS GF]
    [GhostMapG GF (List Nat) (PL.Logic.CellKind × PL.Logic.Cell) PL.Logic.CellMapF] [GhostVarG GF PL.Env]
    [GhostMapG GF Nat BC.Ty PL.Logic.BlockMapF] [GhostMapG GF Nat (Pin World CI) NMap] [GhostMapG GF Nat CI NMap]
    [GhostMapG GF Nat (Finset Slot × List Slot) NMap] [GhostMapG GF Nat (ℚ × CI) NMap] [GhostMapG GF Nat (BorrowCheck.BL.Islands2.Seat.Cert CI) NMap] [GhostMapG GF Nat (Slot × CI × Finset (BorrowCheck.BL.Islands2.End CI)) NMap] [GhostMapG GF Nat (Islands2.Lodger.Ct CI) NMap] [GhostMapG GF Nat (Nat × List Slot) NMap]
    [GhostMapG GF Atom Bool NMap] [GhostVarG GF (Finset Atom)] [GhostMapG GF Nat (Islands2.ExEntry CI) NMap]
    (hD : D.WellFormed) (hB : D.BorrowChecks)
    (LF : ∀ Δ, Sound.ForgettableLawsOpen World CAtom D Δ)
    (O : ∀ [PLHeapGS GF] [WpGS GF] [PLDecls D] (R : Registry GF D), LawsOpenR R hD)
    {f : String} {v : UInt32} {S_e : PL.State} {b : Block} (hinit : PL.ProgramInit D f v S_e b) :
    PL.Safe D (PL.Cfg.init b, S_e) ∧
      ∀ res S', PL.Steps D (PL.Cfg.init b, S_e) (⟨.fin (.res res), []⟩, S') →
        res = .return ∧ ∃ v' : UInt32, PL.EvalOp D S' (.move outPlace) (.lit (.int .u32 v'.toBitVec)) :=
  have T := sideT_of_open hD LF
  bc_sound_model hD T.typeSound (fun R => lawsR_of_open T R (O R)) hB hinit

end BorrowCheck.BL.AdequacyI
