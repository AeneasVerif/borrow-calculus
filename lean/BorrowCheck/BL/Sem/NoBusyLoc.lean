module

public import BorrowCheck.BL.Sem.OwnLiveLoc

@[expose] public noncomputable section

/-! L4, located: a content holds no busy end (`rawI_noBusy`) — holes exist only between a `take` and its `put`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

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

theorem noBusy_rawKeyIn {B₀ : Finset Atom} {s : Slot} {m : KMode} {c p : LCode Loc K B} :
    NoBusy (rawKeyIn (GF := GF) B₀ s m c p) := by
  unfold rawKeyIn
  split_ifs
  · exact noBusy_key
  · unfold IslandsI.KeyIn; exact tokT_nobusy (by cases m <;> exact fun _ => nofun)

theorem noBusy_rawKeyOIn {B₀ : Finset Atom} {s : Slot} {c p : LCode Loc K B} :
    NoBusy (rawKeyOIn (GF := GF) B₀ s c p) := by
  unfold rawKeyOIn
  split_ifs
  · exact noBusy_keyO
  · unfold IslandsI.KeyOIn; exact tokT_nobusy (fun _ => nofun)

theorem noBusy_rawClaimIn {B₀ : Finset Atom} {s : Slot} {p : LCode Loc K B} :
    NoBusy (rawClaimIn (GF := GF) B₀ s p) := by
  unfold rawClaimIn
  split_ifs
  · exact noBusy_claim
  · unfold IslandsI.ClaimIn; exact tokT_nobusy (fun _ => nofun)

mutual
theorem rawI_at_noBusy : ∀ (B₀ : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc),
    NoBusy (rawI_at (GF := GF) B₀ σ ℓ)
  | _, .val _, _ => by rw [rawI_at]; exact noBusy_liftI
  | _, .empty _, _ => by rw [rawI_at]; exact noBusy_liftI
  | B₀, .tuple σs, ℓ => by rw [rawI_at]; exact noBusy_sep noBusy_liftI (rawsI_at_noBusy B₀ σs _ 0)
  | B₀, .variant b alts, ℓ => by rw [rawI_at]; exact rawAltsI_at_noBusy B₀ alts b ℓ
  | B₀, .ex xs σ, ℓ => by
    cases σ with
    | variant b alts =>
      rw [rawI_at_ex_variant]
      exact noBusy_sep noBusy_affine (rawAltsI_at_noBusy (B₀ ∪ (xs.map (·.atom)).toFinset) alts b ℓ)
    | _ => rw [rawI_at_ex_other (by intro _ _ e; cases e)]; exact noBusy_affine
  | B₀, .ptr b σ, ℓ => by
    rw [rawI_at]
    exact noBusy_exists fun ℓ' => noBusy_sep noBusy_liftI (noBusy_sep noBusy_affine
      (noBusy_pure_and fun _ => rawI_at_noBusy B₀ σ ℓ'))
  | _, .none _, _ => by rw [rawI_at]; exact noBusy_affine
  | _, .life .none _ _, _ => by rw [rawI_at]; exact noBusy_sep noBusy_liftI noBusy_rawClaimIn
  | B₀, .life (.edit C P) a σ, ℓ => by
    by_cases h : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := h
      rw [rawI_at_edit]
      exact noBusy_sep noBusy_liftI noBusy_rawKeyIn
    · rw [rawI_at_owner fun L e => h ⟨L, e⟩]
      exact noBusy_sep noBusy_liftI
        (noBusy_sep noBusy_rawKeyOIn (noBusy_or
          (noBusy_sep noBusy_affine (rawI_at_noBusy B₀ σ ℓ)) (noBusy_exists fun _ => noBusy_exists fun _ =>
            noBusy_exists fun _ => noBusy_exists fun _ => noBusy_pure_and fun _ =>
              noBusy_sep noBusy_affine (noBusy_sep noBusy_liftI (noBusy_sep noBusy_rawClaimIn
                (noBusy_sep noBusy_liftI noBusy_liftI))))))
  | B₀, .life (.read ρ) a σ, ℓ => by
    by_cases h : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := h
      rw [rawI_at_read]; exact noBusy_affine
    · cases σ with
      | none L => exact absurd ⟨L, rfl⟩ h
      | _ =>
        have h' : ∀ L, _ ≠ Share.none L := fun L e => h ⟨L, e⟩
        rw [rawI_at] <;> first | exact noBusy_false | exact h'
  | _, .life .show _ _, _ => by rw [rawI_at_show]; exact noBusy_exists fun _ => noBusy_rawKeyIn
  | B₀, .pin _ σ, ℓ => by rw [rawI_at]; exact noBusy_pure_and fun _ => rawI_at_noBusy B₀ σ ℓ
  | _, .fn (.decl _) _ _, _ => by rw [rawI_at]; exact noBusy_liftI
  | _, .fn (.ty _) _ _, _ => by rw [rawI_at]; exact noBusy_false
  | _, .nom _ _ _ _, _ => by rw [rawI_at]; exact noBusy_false
termination_by _ σ _ => 3 * σ.size
decreasing_by all_goals simp only [Share.size, Access.size]; omega

theorem rawsI_at_noBusy : ∀ (B₀ : Finset Atom) (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat),
    NoBusy (rawsI_at (GF := GF) B₀ σs f k)
  | _, [], _, _ => by rw [rawsI_at]; exact noBusy_affine
  | B₀, σ :: σs, f, k => by rw [rawsI_at]; exact noBusy_sep (rawI_at_noBusy B₀ σ (f k)) (rawsI_at_noBusy B₀ σs f (k + 1))
termination_by _ σs _ _ => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem rawAltsI_at_noBusy : ∀ (B₀ : Finset Atom) (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc),
    NoBusy (rawAltsI_at (GF := GF) B₀ alts b ℓ)
  | _, [], _, _ => by rw [rawAltsI_at]; exact noBusy_false
  | B₀, [(n, σs)], b, ℓ => by rw [rawAltsI_at]; exact noBusy_sep noBusy_liftI (rawsI_at_noBusy B₀ σs _ 0)
  | _, _ :: _ :: _, _, _ => by rw [rawAltsI_at]; exact noBusy_false
termination_by _ alts _ _ => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

theorem rawI_noBusy (σ : Share CAtom K B) (ℓ : Loc) : NoBusy (rawI (GF := GF) σ ℓ) := by
  rw [← rawI_at_empty]; exact rawI_at_noBusy ∅ σ ℓ

theorem rawsI_noBusy (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat) :
    NoBusy (rawsI (GF := GF) σs f k) := by
  rw [← rawsI_at_empty]; exact rawsI_at_noBusy ∅ σs f k

theorem rawAltsI_noBusy (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc) :
    NoBusy (rawAltsI (GF := GF) alts b ℓ) := by
  rw [← rawAltsI_at_empty]; exact rawAltsI_at_noBusy ∅ alts b ℓ

theorem ownerK_noBusy {a : Atom} {s : Slot} {P σ : Share CAtom K B} {ℓ : Loc} :
    NoBusy (ownerK (GF := GF) a s P σ ℓ) := by
  unfold ownerK
  exact noBusy_or (noBusy_sep noBusy_affine (rawI_noBusy σ ℓ)) (noBusy_exists fun _ => noBusy_exists fun _ =>
    noBusy_exists fun _ => noBusy_exists fun _ => noBusy_pure_and fun _ =>
      noBusy_sep noBusy_affine (noBusy_sep noBusy_liftI (noBusy_sep noBusy_claim (noBusy_sep noBusy_liftI noBusy_liftI))))

theorem ownI_noBusy {τ : Share CAtom K B} {ℓ : Loc} : NoBusy (ownI (GF := GF) τ ℓ) := by
  exact noBusy_exists fun σ => noBusy_sep noBusy_affine (rawI_noBusy σ ℓ)

end BorrowCheck.BL.RawI
