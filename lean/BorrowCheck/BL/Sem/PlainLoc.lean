module

public import BorrowCheck.BL.Sem.CodeLoc
public import BorrowCheck.BL.Sem.World
public import BorrowCheck.BL.Spec.FromBC

@[expose] public noncomputable section

/-! `leS` from every world and on tuples; a value leaf is complete. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B]
  {GF : BundledGFunctors} {σ τ : Share CAtom K B} {w : World}

local notation "T" => tProp GF (LCode Loc K B)

theorem leS_of_all (h : ∀ v : World, v ⊩ σ ≤ₕ τ) : emp ⊢@{T} leS σ τ :=
  (now_intro fun w => h w).trans (fact_of_stable fun _ _ hv h' => leHf_mono h' hv)

theorem val_completeN (k : K) : emp ⊢@{T} completeN (Share.val k : Share CAtom K B) :=
  now_intro fun _ g => by cases g

theorem dead_or_alive {a : Atom} : emp ⊢@{T} †a ∨ alive a :=
  (now_intro (ν := fun w => a ∈ w.dead ∨ a ∉ w.dead) fun _ => em _).trans now_or.mp

end BorrowCheck.BL.RawI
