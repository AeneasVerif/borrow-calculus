module

public import BorrowCheck.BL.Sem.MatchOwnDnfLoc

@[expose] public noncomputable section

/-! L4, located: DEAD-SELF at the log in hand. `AllLive d σ`: every edit node and every claim of `σ`, deeply (contents,
    continuations, lenders' contents, readers' continuations), sits on an atom `d` says live, and no nominal node has
    a due. Then the unfolding `Res` through any log whose dead atoms are dead at `w` crosses no claim and no dead edit
    node, keeps `AllLive`, and the result pays its dues vacuously. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI
open Islands2 (Codes)
open Worlds (dead dead_mono)

section Cong

variable {W A K B : Type} [Worlds W A] [Leaf K B] [LeafLe W K]

theorem forall₂_set_self {w : W} : ∀ {σs : List (Share A K B)} {i : Nat} {σ σ' : Share A K B},
    σs[i]? = some σ → w ⊩ σ' ≤ₕ σ → List.Forall₂ (LeHf w) (σs.set i σ') σs
  | [], _, _, _, h, _ => by simp at h
  | τ :: σs, 0, σ, σ', h, hle => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    exact .cons hle (List.forall₂_same.2 fun x _ => leHf_refl _ _)
  | τ :: σs, i + 1, σ, σ', h, hle => by
    simp only [List.getElem?_cons_succ] at h
    exact .cons (leHf_refl _ _) (forall₂_set_self h hle)

end Cong

end BorrowCheck.BL.ResCore
