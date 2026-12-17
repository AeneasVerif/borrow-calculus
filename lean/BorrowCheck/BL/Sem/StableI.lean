module

public import BorrowCheck.BL.Sem.RawI

@[expose] public noncomputable section

/-! L4: a place's ownership does not depend on the time; a tick passes over it. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [LeafI GF K]

mutual
theorem rawI_stable : ∀ (σ : Share CAtom K B) (ℓ : Loc), Stable (rawI (GF := GF) σ ℓ)
  | .val k, ℓ => by rw [rawI]; exact stable_liftI
  | .empty L, ℓ => by rw [rawI]; exact stable_liftI
  | .tuple σs, ℓ => by rw [rawI]; exact stable_sep stable_liftI (rawsI_stable σs _ 0)
  | .variant b alts, ℓ => by rw [rawI]; exact rawAltsI_stable alts b ℓ
  | .ptr b σ, ℓ => by
    rw [rawI]; exact stable_exists fun ℓ' => stable_sep stable_liftI (stable_sep (by unfold boxTok; split; exact stable_emp; exact stable_liftI) (stable_and stable_pure (rawI_stable σ ℓ')))
  | .none _, _ => by rw [rawI]; exact stable_emp
  | .life .none a P, ℓ => by
    rw [rawI]; exact stable_sep stable_liftI stable_lift
  | .life (.edit C P) a σ, ℓ => by
    cases σ with
    | none => rw [rawI]; exact stable_sep stable_liftI stable_lift
    | _ =>
      rw [rawI]
      exact stable_sep stable_liftI
        (stable_sep stable_lift (stable_or
          (stable_sep stable_dead (rawI_stable _ ℓ)) (stable_exists fun _ => stable_exists fun _ =>
            stable_exists fun _ => stable_exists fun _ => stable_and stable_pure
              (stable_sep stable_incl (stable_sep stable_liftI (stable_sep stable_lift
                (stable_sep stable_liftI stable_liftI)))))))
      all_goals intro _ e; cases e
  | .pin x σ, ℓ => by rw [rawI]; exact stable_and stable_pure (rawI_stable σ ℓ)
  | .life .show _ _, _ => by rw [rawI]; exact stable_exists fun _ => stable_lift

  | .life (.read U) a σ, ℓ => by
    cases σ with
    | none => rw [rawI]; exact stable_or stable_dead stable_certAt
    | _ => rw [rawI]; exact stable_pure; intro _ e; cases e
  | .fn (.decl _) _ _, ℓ => by rw [rawI]; exact stable_liftI
  | .nom _ _ _ _, _ | .fn (.ty _) _ _, _ => by rw [rawI]; exact stable_pure
termination_by σ => 3 * σ.size
decreasing_by all_goals simp only [Share.size, Access.size]; omega

theorem rawsI_stable : ∀ (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat), Stable (rawsI (GF := GF) σs f k)
  | [], _, _ => by rw [rawsI]; exact stable_emp
  | σ :: σs, f, k => by rw [rawsI]; exact stable_sep (rawI_stable σ (f k)) (rawsI_stable σs f (k + 1))
termination_by σs => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem rawAltsI_stable : ∀ (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc),
    Stable (rawAltsI (GF := GF) alts b ℓ)
  | [], _, _ => by rw [rawAltsI]; exact stable_pure
  | [(n, σs)], b, ℓ => by
    rw [rawAltsI]
    exact stable_sep stable_liftI (rawsI_stable σs _ 0)
  | _ :: _ :: _, _, _ => by rw [rawAltsI]; exact stable_pure
termination_by alts => 3 * Share.altsSize alts + 2
decreasing_by all_goals simp only [Share.altsSize]; omega
end

theorem ownI_stable (τ : Share CAtom K B) (ℓ : Loc) : Stable (ownI (GF := GF) τ ℓ) := by
  unfold ownI; exact stable_exists fun _ => stable_sep satF_stable (rawI_stable _ ℓ)

end BorrowCheck.BL.RawI
