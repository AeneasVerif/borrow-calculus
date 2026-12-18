module

public import BorrowCheck.BL.Sem.RawI

@[expose] public noncomputable section

/-! L4: a place's ownership does not depend on the time; a tick passes over it. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [LeafI GF K]

mutual
theorem rawI_at_stable : ∀ (B₀ : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc),
    Stable (rawI_at (GF := GF) B₀ σ ℓ)
  | _, .val _, _ => by rw [rawI_at]; exact stable_liftI
  | _, .empty _, _ => by rw [rawI_at]; exact stable_liftI
  | B₀, .tuple σs, ℓ => by rw [rawI_at]; exact stable_sep stable_liftI (rawsI_at_stable B₀ σs _ 0)
  | B₀, .variant b alts, ℓ => by rw [rawI_at]; exact rawAltsI_at_stable B₀ alts b ℓ
  | B₀, .ptr b σ, ℓ => by
    rw [rawI_at]
    exact stable_exists fun ℓ' => stable_sep stable_liftI
      (stable_sep (by unfold boxTok; split; exact stable_emp; exact stable_liftI)
        (stable_and stable_pure (rawI_at_stable B₀ σ ℓ')))
  | _, .none _, _ => by rw [rawI_at]; exact stable_emp
  | _, .life .none _ _, _ => by rw [rawI_at]; exact stable_sep stable_liftI stable_rawClaimIn
  | B₀, .life (.edit _ _) _ σ, ℓ => by
    cases σ with
    | none => rw [rawI_at]; exact stable_sep stable_liftI stable_rawKeyIn
    | _ =>
      rw [rawI_at]
      exact stable_sep stable_liftI
        (stable_sep stable_rawKeyOIn (stable_or
          (stable_sep stable_dead (rawI_at_stable B₀ _ ℓ)) (stable_exists fun _ => stable_exists fun _ =>
            stable_exists fun _ => stable_exists fun _ => stable_and stable_pure
              (stable_sep stable_incl (stable_sep stable_liftI (stable_sep stable_rawClaimIn
                (stable_sep stable_liftI stable_liftI)))))))
      intro _ e; cases e
  | B₀, .pin _ σ, ℓ => by rw [rawI_at]; exact stable_and stable_pure (rawI_at_stable B₀ σ ℓ)
  | B₀, .ex xs σ, ℓ => by
    cases σ with
    | variant b alts =>
      rw [rawI_at]
      exact stable_sep (stable_bigSepL (fun _ => stable_liftI) xs)
        (rawAltsI_at_stable (B₀ ∪ (xs.map (·.atom)).toFinset) alts b ℓ)
    | _ => rw [rawI_at_ex_other (by intro _ _ e; cases e)]; exact stable_pure
  | _, .life .show _ _, _ => by rw [rawI_at]; exact stable_exists fun _ => stable_rawKeyIn
  | _, .life (.read _) _ σ, ℓ => by
    cases σ with
    | none => rw [rawI_at]; exact stable_or stable_dead stable_certAt
    | _ => rw [rawI_at]; exact stable_pure; intro _ e; cases e
  | _, .fn (.decl _) _ _, _ => by rw [rawI_at]; exact stable_liftI
  | _, .nom _ _ _ _, _ | _, .fn (.ty _) _ _, _ => by rw [rawI_at]; exact stable_pure
termination_by _ σ _ => 3 * σ.size
decreasing_by all_goals simp only [Share.size, Access.size]; omega

theorem rawsI_at_stable : ∀ (B₀ : Finset Atom) (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat),
    Stable (rawsI_at (GF := GF) B₀ σs f k)
  | _, [], _, _ => by rw [rawsI_at]; exact stable_emp
  | B₀, σ :: σs, f, k => by rw [rawsI_at]; exact stable_sep (rawI_at_stable B₀ σ (f k)) (rawsI_at_stable B₀ σs f (k + 1))
termination_by _ σs _ _ => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem rawAltsI_at_stable : ∀ (B₀ : Finset Atom) (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc),
    Stable (rawAltsI_at (GF := GF) B₀ alts b ℓ)
  | _, [], _, _ => by rw [rawAltsI_at]; exact stable_pure
  | B₀, [(n, σs)], b, ℓ => by
    rw [rawAltsI_at]
    exact stable_sep stable_liftI (rawsI_at_stable B₀ σs _ 0)
  | _, _ :: _ :: _, _, _ => by rw [rawAltsI_at]; exact stable_pure
termination_by _ alts _ _ => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

theorem rawI_stable (σ : Share CAtom K B) (ℓ : Loc) : Stable (rawI (GF := GF) σ ℓ) := by
  rw [← rawI_at_empty]; exact rawI_at_stable ∅ σ ℓ

theorem rawsI_stable (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat) :
    Stable (rawsI (GF := GF) σs f k) := by
  rw [← rawsI_at_empty]; exact rawsI_at_stable ∅ σs f k

theorem rawAltsI_stable (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc) :
    Stable (rawAltsI (GF := GF) alts b ℓ) := by
  rw [← rawAltsI_at_empty]; exact rawAltsI_at_stable ∅ alts b ℓ

theorem ownI_stable (τ : Share CAtom K B) (ℓ : Loc) : Stable (ownI (GF := GF) τ ℓ) := by
  unfold ownI; exact stable_exists fun _ => stable_sep satF_stable (rawI_stable _ ℓ)

end BorrowCheck.BL.RawI
