module

public import BorrowCheck.BL.Sem.NarrowHgPureLoc

@[expose] public noncomputable section

/-! The narrowing under (DEAD-SELF) along the walk only: `narrowHgS_gen` uses (DEAD-SELF) at the dead wrappers the
    walk crosses (`cont`), nowhere else. `WalkDS` asks it there; `DeadSelfW` implies it. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL

open BorrowCheck.BC FromBC
open Worlds (dead dead_mono)

section Order

variable {W A K B : Type} [Worlds W A] [Leaf K B] [LeafLe W K]

/-- The nodes of `x` crossed by a walk along the path `P`. -/
inductive Crossed : Share A K B → List SStepG → Share A K B → Prop
  | here {x : Share A K B} {P : List SStepG} : Crossed x P x
  | pin {y : Nat} {σ z : Share A K B} {P : List SStepG} : Crossed σ P z → Crossed (.pin y σ) P z
  | lend {a : A} {σ z : Share A K B} {P : List SStepG} : Crossed σ P z → Crossed (.life .show a σ) P z
  | cont {C P₁ σ z : Share A K B} {e : A} {P : List SStepG} :
      Crossed σ P z → Crossed (.life (.edit C P₁) e σ) P z
  | tup {ys : List (Share A K B)} {i : Nat} {z : Share A K B} {P : List SStepG} (hi : i < ys.length) :
      Crossed ys[i] P z → Crossed (.tuple ys) (.tup i :: P) z
  | con {b : B} {n j : Nat} {ys : List (Share A K B)} {z : Share A K B} {P : List SStepG} (hj : j < ys.length) :
      Crossed ys[j] P z → Crossed (.variant b [(n, ys)]) (.con n j :: P) z
  | box {b : B} {y z : Share A K B} {P : List SStepG} : Crossed y P z → Crossed (.ptr b y) (.box :: P) z
  | ref {b : B} {y z : Share A K B} {P : List SStepG} : Crossed y P z → Crossed (.ptr b y) (.ref :: P) z
  | loan {x z : Share A K B} {P : List SStepG} : Crossed x P z → Crossed x (.loan :: P) z
  | shr {x z : Share A K B} {P : List SStepG} : Crossed x P z → Crossed x (.shr :: P) z
  | key {C P₁ κ z : Share A K B} {a : A} {P : List SStepG} :
      Crossed C P z → Crossed (.life (.edit C P₁) a κ) (.key :: P) z
  | own {C P₁ κ z : Share A K B} {a : A} {P : List SStepG} :
      Crossed C P z → Crossed (.life (.edit C P₁) a κ) (.own :: P) z

/-- (DEAD-SELF) at the dead wrappers crossed by the walk. -/
def WalkDS (w : W) (N : A → Prop) (x : Share A K B) (P : List SStepG) : Prop :=
  ∀ C P₁ e σ, Crossed x P (.life (.edit C P₁) e σ) → N e → ∀ v, w ≤ v → v ⊩ C ≤ₕ P₁ ∧ C.FundedH v

theorem Crossed.dueP {x z : Share A K B} {P : List SStepG} (h : Crossed x P z) {d : A → Bool}
    {π : List PStep} {k : DKind} {o : Share A K B × Share A K B} (hz : z.DueP d (π, k, o)) :
    ∃ π₀, x.DueP d (π₀, k, o) := by
  induction h generalizing π with
  | here => exact ⟨π, hz⟩
  | pin _ ih => obtain ⟨π₀, h⟩ := ih hz; exact ⟨π₀, .pin h⟩
  | lend _ ih => obtain ⟨π₀, h⟩ := ih hz; exact ⟨π₀, .cont h⟩
  | cont _ ih => obtain ⟨π₀, h⟩ := ih hz; exact ⟨π₀, .cont h⟩
  | tup hi _ ih => obtain ⟨π₀, h⟩ := ih hz; exact ⟨_, .tuple (List.getElem?_eq_getElem hi) h⟩
  | con hj _ ih =>
    obtain ⟨π₀, h⟩ := ih hz; exact ⟨_, .variant (List.mem_singleton_self _) (List.getElem?_eq_getElem hj) h⟩
  | box _ ih => obtain ⟨π₀, h⟩ := ih hz; exact ⟨_, .ptr h⟩
  | ref _ ih => obtain ⟨π₀, h⟩ := ih hz; exact ⟨_, .ptr h⟩
  | loan _ ih => exact ih hz
  | shr _ ih => exact ih hz
  | key _ ih => obtain ⟨π₀, h⟩ := ih hz; exact ⟨_, .content h⟩
  | own _ ih => obtain ⟨π₀, h⟩ := ih hz; exact ⟨_, .content h⟩

variable {w : W} {N : A → Prop}

end Order

end BorrowCheck.BL
