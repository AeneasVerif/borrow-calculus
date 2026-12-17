module

public import BorrowCheck.BL.Sem.OwnLiveLoc

@[expose] public noncomputable section

/-! L4, located: a content holds no busy end (`rawI_noBusy`) — holes exist only between a `take` and its `put`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

/-- `P` holds no busy end. -/
def NoBusy (P : T) : Prop := P ⊢ only (fun _ e => ∀ t, e ≠ Islands2.End.busy t) P

theorem noBusy_affine {P : T} [Affine P] : NoBusy P := only_affine

theorem noBusy_liftI {A : IProp GF} : NoBusy (GF := GF) (Loc := Loc) (K := K) (B := B) (liftI A) := only_liftI

theorem noBusy_sep {P Q : T} (hP : NoBusy P) (hQ : NoBusy Q) : NoBusy iprop(P ∗ Q) :=
  (sep_mono hP hQ).trans only_sep.2

theorem noBusy_exists {α : Sort _} {Φ : α → T} (h : ∀ a, NoBusy (Φ a)) : NoBusy iprop(∃ a, Φ a) :=
  exists_elim fun a => (h a).trans (only_mono (exists_intro a))

theorem noBusy_pure_and {φ : Prop} {P : T} (h : φ → NoBusy P) : NoBusy iprop(⌜φ⌝ ∧ P) :=
  pure_elim_left fun hφ => (h hφ).trans (only_mono (and_intro (pure_intro hφ) .rfl))

theorem only_peel {B W : T} :
    only (fun _ e => ∀ t, e ≠ Islands2.End.busy t) iprop(B ∗ W) ⊢
      iprop(B ∗ only (fun _ e => ∀ t, e ≠ Islands2.End.busy t) W) :=
  only_sep.1.trans (sep_mono_left only_elim)

/-- What a part with no busy end entails splits off a closure with no busy end. -/
theorem noBusy_split {A B W : T} (hA : NoBusy A) (h : A ⊢ iprop(B ∗ W)) :
    A ⊢ iprop(B ∗ only (fun _ e => ∀ t, e ≠ Islands2.End.busy t) W) :=
  hA.trans ((only_mono h).trans only_peel)

theorem noBusy_or {P Q : T} (hP : NoBusy P) (hQ : NoBusy Q) : NoBusy iprop(P ∨ Q) :=
  (or_mono hP hQ).trans only_or.2

theorem noBusy_false : NoBusy (GF := GF) (Loc := Loc) (K := K) (B := B) iprop(False) := false_elim

theorem noBusy_key {s : Slot} {m : KMode} {c p : LCode Loc K B} : NoBusy (IslandsI.Key (GF := GF) s m c p) := by
  unfold IslandsI.Key
  exact tokT_nobusy (by cases m <;> exact fun _ => nofun)

theorem noBusy_keyO {s : Slot} {c p : LCode Loc K B} : NoBusy (IslandsI.KeyO (GF := GF) s c p) := by
  unfold IslandsI.KeyO
  exact tokT_nobusy (fun _ => nofun)

theorem noBusy_claim {s : Slot} {p : LCode Loc K B} : NoBusy (IslandsI.Claim (GF := GF) s p) := by
  unfold IslandsI.Claim
  exact tokT_nobusy fun _ => nofun

mutual
theorem rawI_noBusy : ∀ (σ : Share CAtom K B) (ℓ : Loc), NoBusy (rawI (GF := GF) σ ℓ)
  | .val k, ℓ => by rw [rawI]; exact noBusy_liftI
  | .empty L, ℓ => by rw [rawI]; exact noBusy_liftI
  | .tuple σs, ℓ => by rw [rawI]; exact noBusy_sep noBusy_liftI (rawsI_noBusy σs _ 0)
  | .variant b alts, ℓ => by rw [rawI]; exact rawAltsI_noBusy alts b ℓ
  | .ptr b σ, ℓ => by
    rw [rawI]
    exact noBusy_exists fun ℓ' => noBusy_sep noBusy_liftI (noBusy_sep noBusy_affine
      (noBusy_pure_and fun _ => rawI_noBusy σ ℓ'))
  | .none _, _ => by rw [rawI]; exact noBusy_affine
  | .life .none a P, ℓ => by
    rw [rawI]
    exact noBusy_sep noBusy_liftI noBusy_claim
  | .life (.edit C P) a σ, ℓ => by
    by_cases h : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := h
      rw [rawI_edit]
      exact noBusy_sep noBusy_liftI noBusy_key
    · rw [rawI_owner fun L e => h ⟨L, e⟩]
      exact noBusy_sep noBusy_liftI
        (noBusy_sep noBusy_keyO (noBusy_or
          (noBusy_sep noBusy_affine (rawI_noBusy σ ℓ)) (noBusy_exists fun _ => noBusy_exists fun _ =>
            noBusy_exists fun _ => noBusy_exists fun _ => noBusy_pure_and fun _ =>
              noBusy_sep noBusy_affine (noBusy_sep noBusy_liftI (noBusy_sep noBusy_claim
                (noBusy_sep noBusy_liftI noBusy_liftI))))))
  | .life (.read ρ) a σ, ℓ => by
    by_cases h : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := h
      rw [rawI_read]; exact noBusy_affine
    · cases σ with
      | none L => exact absurd ⟨L, rfl⟩ h
      | _ =>
        have h' : ∀ L, _ ≠ Share.none L := fun L e => h ⟨L, e⟩
        rw [rawI] <;> first | exact noBusy_false | exact h'
  | .life .show a σ, ℓ => by
    rw [rawI_show]
    exact noBusy_exists fun _ => noBusy_key
  | .pin x σ, ℓ => by rw [rawI]; exact noBusy_pure_and fun _ => rawI_noBusy σ ℓ
  | .fn (.decl k) _ b, ℓ => by rw [rawI]; exact noBusy_liftI
  | .fn (.ty _) _ _, _ => by rw [rawI]; exact noBusy_false
  | .nom _ _ _ _, _ => by rw [rawI]; exact noBusy_false
termination_by σ => 3 * σ.size
decreasing_by all_goals simp only [Share.size, Access.size]; omega

theorem rawsI_noBusy : ∀ (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat), NoBusy (rawsI (GF := GF) σs f k)
  | [], _, _ => by rw [rawsI]; exact noBusy_affine
  | σ :: σs, f, k => by rw [rawsI]; exact noBusy_sep (rawI_noBusy σ (f k)) (rawsI_noBusy σs f (k + 1))
termination_by σs => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem rawAltsI_noBusy : ∀ (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc),
    NoBusy (rawAltsI (GF := GF) alts b ℓ)
  | [], _, _ => by rw [rawAltsI]; exact noBusy_false
  | [(n, σs)], b, ℓ => by rw [rawAltsI]; exact noBusy_sep noBusy_liftI (rawsI_noBusy σs _ 0)
  | _ :: _ :: _, _, _ => by rw [rawAltsI]; exact noBusy_false
termination_by alts => 3 * Share.altsSize alts + 2
decreasing_by all_goals simp only [Share.altsSize]; omega
end

theorem ownerK_noBusy {a : Atom} {s : Slot} {P σ : Share CAtom K B} {ℓ : Loc} :
    NoBusy (ownerK (GF := GF) a s P σ ℓ) := by
  unfold ownerK
  exact noBusy_or (noBusy_sep noBusy_affine (rawI_noBusy σ ℓ)) (noBusy_exists fun _ => noBusy_exists fun _ =>
    noBusy_exists fun _ => noBusy_exists fun _ => noBusy_pure_and fun _ =>
      noBusy_sep noBusy_affine (noBusy_sep noBusy_liftI (noBusy_sep noBusy_claim (noBusy_sep noBusy_liftI noBusy_liftI))))

theorem ownI_noBusy {τ : Share CAtom K B} {ℓ : Loc} : NoBusy (ownI (GF := GF) τ ℓ) := by
  exact noBusy_exists fun σ => noBusy_sep noBusy_affine (rawI_noBusy σ ℓ)

end BorrowCheck.BL.RawI
