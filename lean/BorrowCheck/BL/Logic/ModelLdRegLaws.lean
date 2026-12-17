module

public import BorrowCheck.BL.Logic.ModelLdReg

@[expose] public section

/-! The laws of the indexed reader that keep the epoch, on the lodger's registry, each by one step of the model and
    THEOREM N (`complete-proof-final.md` §1.8): I-2 `fz_show`, I-3 `fz_key`, I-4 `fz_claimS`, I-7 `fz_agree`, I-8
    `fz_fin_agree`, I-10 `fin_in` / `fin_fz` (parent current, target dead). The capability is the writer's token
    `WrN n S` (the judgement's `RdI n` is `WrN n []`), returned unchanged. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le)
open Seat (LiveD)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  [RegLG GF C] [Liens W C] [Laws W C] [LienLaws W C] (interp : C → W → LPropI GF C)

omit [IWorld W] [Codes W C] [RegG GF W C] [RegX GF W C] [Liens W C] [Laws W C] [LienLaws W C] in
theorem ct_issueN {Z : NMap (Ct C)} (n : Nat) (t : Slot) (d : Finset Atom) (c : C) (f : Finset (End C)) (fl : Flag) :
    ⊢ (ghost_map_auth (RegLG.γI GF) (DFrac.own 1) Z : IProp GF) ==∗ ∃ Z' : NMap (Ct C),
      ⌜IssI Z' = Insert.insert (⟨n, t, d, c, f, fl⟩ : Ct C) (IssI Z)⌝ ∗ ghost_map_auth (RegLG.γI GF) (DFrac.own 1) Z' ∗
        FzRN (GF := GF) n t d c f := by
  iintro HZ
  imod (ct_issue (GF := GF) ⟨n, t, d, c, f, fl⟩) $$ HZ with ⟨%Z', %h, HZ, %k, Hk⟩
  imodintro
  iexists Z'
  iframe HZ
  isplitl []
  · ipureintro; exact h
  · unfold FzRN; iexists fl, k; iexact Hk

end Lodger

end BorrowCheck.BL.Islands2
