module

public import BorrowCheck.BL.Sem.ResCoreUpLoc
public import BorrowCheck.BL.Sem.CodeLoc

@[expose] public noncomputable section

/-! L4, located: the code laws the lodger's realisation assumes, at the real codes. `ResF` / `ResC` are finitely
    supported in the dead set; `same` keeps the location; `same` does NOT keep cell-ness (`same_celled_fails`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]

theorem fin_collect {D : Atom → Prop} {Q : Nat → (Atom → Prop) → Prop}
    (hQ : ∀ i {E E' : Atom → Prop}, (∀ a, E a → E' a) → Q i E → Q i E') :
    ∀ n, (∀ i, i < n → ∃ Ds : List Atom, (∀ a ∈ Ds, D a) ∧ Q i (· ∈ Ds)) →
      ∃ Ds : List Atom, (∀ a ∈ Ds, D a) ∧ ∀ i, i < n → Q i (· ∈ Ds)
  | 0, _ => ⟨[], by simp, fun i h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, h => by
    obtain ⟨Ds, hD, hQs⟩ := fin_collect hQ n fun i hi => h i (Nat.lt_succ_of_lt hi)
    obtain ⟨Ds', hD', hQ'⟩ := h n (Nat.lt_succ_self n)
    refine ⟨Ds ++ Ds', fun a ha => ?_, fun i hi => ?_⟩
    · rcases List.mem_append.1 ha with h | h
      exacts [hD a h, hD' a h]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hQ i (fun a h => List.mem_append_left _ h) (hQs i hi)
      · exact hQ i (fun a h => List.mem_append_right _ h) hQ'

theorem allD_cons {D : Atom → Prop} {a : Atom} {D₁ D₂ : List Atom} (ha : D a) (h₁ : ∀ x ∈ D₁, D x)
    (h₂ : ∀ x ∈ D₂, D x) : ∀ x ∈ a :: (D₁ ++ D₂), D x := by
  intro x hx
  simp only [List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hx | hx
  exacts [ha, h₁ x hx, h₂ x hx]

theorem sub_l {a : Atom} {D₁ D₂ : List Atom} : ∀ x, x ∈ D₁ → x ∈ a :: (D₁ ++ D₂) := fun x h => by simp [h]
theorem sub_r {a : Atom} {D₁ D₂ : List Atom} : ∀ x, x ∈ D₂ → x ∈ a :: (D₁ ++ D₂) := fun x h => by simp [h]

theorem ResF.fin {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
    {c : Share CAtom K B × Loc} {R : Share CAtom K B} (h : ResF f L D c R) :
    ∃ Ds : List Atom, (∀ a ∈ Ds, D a) ∧ ResF f L (· ∈ Ds) c R := by
  induction h with
  | keep => exact ⟨[], by simp, .keep⟩
  | @tuple σs ρs ℓ hl _ ih =>
    obtain ⟨Ds, hD, hQ⟩ := fin_collect (D := D)
      (Q := fun i E => ∀ (h : i < σs.length) (h' : i < ρs.length), ResF f L E (σs[i], LocGeom.field ℓ i) ρs[i])
      (fun _ _ _ hE hq h h' => (hq h h').mono (fun _ _ x => x) hE) σs.length
      (fun i hi => by obtain ⟨Ds, hD, hq⟩ := ih i hi (hl ▸ hi); exact ⟨Ds, hD, fun _ _ => hq⟩)
    exact ⟨Ds, hD, .tuple hl fun i h h' => hQ i h h h'⟩
  | @con σs ρs b n ℓ hl _ ih =>
    obtain ⟨Ds, hD, hQ⟩ := fin_collect (D := D)
      (Q := fun i E => ∀ (h : i < σs.length) (h' : i < ρs.length),
        ResF f L E (σs[i], LocGeom.cfield ℓ n i) ρs[i])
      (fun _ _ _ hE hq h h' => (hq h h').mono (fun _ _ x => x) hE) σs.length
      (fun i hi => by obtain ⟨Ds, hD, hq⟩ := ih i hi (hl ▸ hi); exact ⟨Ds, hD, fun _ _ => hq⟩)
    exact ⟨Ds, hD, .con hl fun i h h' => hQ i h h h'⟩
  | ptr hy _ ih => obtain ⟨Ds, hD, h⟩ := ih; exact ⟨Ds, hD, .ptr hy h⟩
  | pin _ ih => obtain ⟨Ds, hD, h⟩ := ih; exact ⟨Ds, hD, .pin h⟩
  | @ex ats σs ρs b n ℓ hl _ ih =>
    obtain ⟨Ds, hD, hQ⟩ := fin_collect (D := D)
      (Q := fun i E => ∀ (h : i < σs.length) (h' : i < ρs.length),
        ResF f L E (σs[i], LocGeom.cfield ℓ n i) ρs[i])
      (fun _ _ _ hE hq h h' => (hq h h').mono (fun _ _ x => x) hE) σs.length
      (fun i hi => by obtain ⟨Ds, hD, hq⟩ := ih i hi (hl ▸ hi); exact ⟨Ds, hD, fun _ _ => hq⟩)
    exact ⟨Ds, hD, .ex hl fun i h h' => hQ i h h h'⟩
  | edit _ ih => obtain ⟨Ds, hD, h⟩ := ih; exact ⟨Ds, hD, .edit h⟩
  | editD hd _ _ ih ih' =>
    obtain ⟨D₁, h₁, r₁⟩ := ih
    obtain ⟨D₂, h₂, r₂⟩ := ih'
    exact ⟨_, allD_cons hd h₁ h₂, .editD (by simp) (r₁.mono (fun _ _ x => x) sub_l)
      (r₂.mono (fun _ _ x => x) sub_r)⟩
  | claim hd hc hl hL hn _ ih =>
    obtain ⟨D₁, h₁, r₁⟩ := ih
    exact ⟨_, allD_cons (D₂ := []) hd h₁ (by simp), .claim (by simp) hc hl hL hn
      (r₁.mono (fun _ _ x => x) sub_l)⟩
  | lend _ ih => obtain ⟨Ds, hD, h⟩ := ih; exact ⟨Ds, hD, .lend h⟩
  | rd hf _ ih => obtain ⟨Ds, hD, h⟩ := ih; exact ⟨Ds, hD, .rd hf h⟩

theorem ResC.fin {w : World} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
    {c : Share CAtom K B × Loc} {R : Share CAtom K B} (h : ResC w L D c R) :
    ∃ Ds : List Atom, (∀ a ∈ Ds, D a) ∧ ResC w L (· ∈ Ds) c R := by
  induction h with
  | keep => exact ⟨[], by simp, .keep⟩
  | @tuple σs ρs ℓ hl _ ih =>
    obtain ⟨Ds, hD, hQ⟩ := fin_collect (D := D)
      (Q := fun i E => ∀ (h : i < σs.length) (h' : i < ρs.length), ResC w L E (σs[i], LocGeom.field ℓ i) ρs[i])
      (fun _ _ _ hE hq h h' => (hq h h').mono le_rfl (fun _ _ x => x) hE) σs.length
      (fun i hi => by obtain ⟨Ds, hD, hq⟩ := ih i hi (hl ▸ hi); exact ⟨Ds, hD, fun _ _ => hq⟩)
    exact ⟨Ds, hD, .tuple hl fun i h h' => hQ i h h h'⟩
  | @con σs ρs b n ℓ hl _ ih =>
    obtain ⟨Ds, hD, hQ⟩ := fin_collect (D := D)
      (Q := fun i E => ∀ (h : i < σs.length) (h' : i < ρs.length),
        ResC w L E (σs[i], LocGeom.cfield ℓ n i) ρs[i])
      (fun _ _ _ hE hq h h' => (hq h h').mono le_rfl (fun _ _ x => x) hE) σs.length
      (fun i hi => by obtain ⟨Ds, hD, hq⟩ := ih i hi (hl ▸ hi); exact ⟨Ds, hD, fun _ _ => hq⟩)
    exact ⟨Ds, hD, .con hl fun i h h' => hQ i h h h'⟩
  | ptr hy _ ih => obtain ⟨Ds, hD, h⟩ := ih; exact ⟨Ds, hD, .ptr hy h⟩
  | pin _ ih => obtain ⟨Ds, hD, h⟩ := ih; exact ⟨Ds, hD, .pin h⟩
  | @ex ats σs ρs b n ℓ hl _ ih =>
    obtain ⟨Ds, hD, hQ⟩ := fin_collect (D := D)
      (Q := fun i E => ∀ (h : i < σs.length) (h' : i < ρs.length),
        ResC w L E (σs[i], LocGeom.cfield ℓ n i) ρs[i])
      (fun _ _ _ hE hq h h' => (hq h h').mono le_rfl (fun _ _ x => x) hE) σs.length
      (fun i hi => by obtain ⟨Ds, hD, hq⟩ := ih i hi (hl ▸ hi); exact ⟨Ds, hD, fun _ _ => hq⟩)
    exact ⟨Ds, hD, .ex hl fun i h h' => hQ i h h h'⟩
  | edit _ ih => obtain ⟨Ds, hD, h⟩ := ih; exact ⟨Ds, hD, .edit h⟩
  | editD hd _ _ ih ih' =>
    obtain ⟨D₁, h₁, r₁⟩ := ih
    obtain ⟨D₂, h₂, r₂⟩ := ih'
    exact ⟨_, allD_cons hd h₁ h₂, .editD (by simp) (r₁.mono le_rfl (fun _ _ x => x) sub_l)
      (r₂.mono le_rfl (fun _ _ x => x) sub_r)⟩
  | claim hd hc hl hL hn _ hcons ih =>
    obtain ⟨D₁, h₁, r₁⟩ := ih
    obtain ⟨R₀, h₀, hle⟩ := hcons
    obtain ⟨D₂, h₂, r₂⟩ := ResF.fin h₀
    exact ⟨_, allD_cons hd h₁ h₂, .claim (by simp) hc hl hL hn (r₁.mono le_rfl (fun _ _ x => x) sub_l)
      ⟨R₀, r₂.mono (fun _ _ x => x) sub_r, hle⟩⟩
  | lend _ ih => obtain ⟨Ds, hD, h⟩ := ih; exact ⟨Ds, hD, .lend h⟩
  | rd _ ih => obtain ⟨Ds, hD, h⟩ := ih; exact ⟨Ds, hD, .rd h⟩

/-- `same` does not keep cell-ness: erasure forgets a lender's show wrapper. -/
theorem same_celled_fails (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop) (s : Slot) (L₀ : Layout B)
    (ℓ : Loc) :
    same L D ((.life .show s (.none L₀) : Share CAtom K B), ℓ) (.none L₀, ℓ) ∧
      RawI.celledL (Loc := Loc) ((.life .show s (.none L₀) : Share CAtom K B), ℓ) ∧
      ¬ RawI.celledL (Loc := Loc) ((.none L₀ : Share CAtom K B), ℓ) :=
  ⟨⟨_, _, unfF_refl, unfF_refl, ⟨rfl, by simp [Share.er]⟩⟩,
    (show (∀ L', (Share.life .show s (.none L₀) : Share CAtom K B) ≠ .none L') ∧
      ∀ ρ a L', (Share.life .show s (.none L₀) : Share CAtom K B) ≠ .life (.read ρ) a (.none L') from
      ⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩),
    fun h => (show (∀ L', (Share.none L₀ : Share CAtom K B) ≠ .none L') ∧ _ from h).1 L₀ rfl⟩

end BorrowCheck.BL.ResCore
