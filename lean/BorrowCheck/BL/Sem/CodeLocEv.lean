module

public import BorrowCheck.BL.Sem.CodeLoc
public import BorrowCheck.BL.Spec.InvertLeEv
public import BorrowCheck.BL.Sem.World

@[expose] public noncomputable section

/-! Located codes: solidity at some future, and the inversion below a pointer that asks only that. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open Islands2 (Codes Laws)

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B]
  {GF : BundledGFunctors} {σ τ : Share CAtom K B} {ℓ : Loc}

local notation "T" => tProp GF (LCode Loc K B)

/-- Below a live two-phase owner, a head-normal share is a live owner (its content below, a
    weaker promise, its atom dying no later) or made as nobody. -/
theorem leF_owner_whnf {C P U : Share CAtom K B} {a b : CAtom} :
    alive a.atom ∗ leF (σ, ℓ) (.life (.edit C P) a (.life .none b U), ℓ) ∗ whnfN σ ⊢@{T}
      ⌜σ.Void⌝ ∨ ∃ C' P' a' σ₁, ⌜σ = .life (.edit C' P') a' σ₁⌝ ∧
        (alive a'.atom ∗ leF (C', ℓ) (C, ℓ) ∗
          fact (fun v => (a'.atom ∈ v.dead → a.atom ∈ v.dead) ∧ Codes.le v ((P, ℓ) : LCode Loc K B) (P', ℓ)) ∗
          ∀ C'', leF (.life (.edit C'' P') a' σ₁, ℓ) (.life (.edit C'' P) a (.life .none b U), ℓ)) := by
  have key : ∀ w : World, (a.atom ∉ w.dead ∧ (Codes.le w ((σ, ℓ) : LCode Loc K B)
      (.life (.edit C P) a (.life .none b U), ℓ) ∧ σ.Whnf (Worlds.dead w))) → _ := fun w h =>
    whnf_leHf_owner (W := World) (w := w) h.2.1.2 (alive_iff.1 h.1) h.2.2
  refine (sep_mono_right ((sep_mono_left fact_elim).trans now_sep_now)).trans now_sep_now |>.trans ?_
  refine pure_elim (σ.Void ∨ ∃ C' P' a' σ₁, σ = .life (.edit C' P') a' σ₁)
    (now_elim fun w h => (key w h).imp id fun ⟨C', P', a', σ₁, e, _⟩ => ⟨C', P', a', σ₁, e⟩) fun hc => ?_
  iintro #HN
  rcases hc with hv | ⟨C', P', a', σ₁, rfl⟩
  · ileft; ipureintro; exact hv
  have ext : ∀ w : World, (a.atom ∉ w.dead ∧ (Codes.le w ((Share.life (.edit C' P') a' σ₁, ℓ) : LCode Loc K B)
      (.life (.edit C P) a (.life .none b U), ℓ) ∧ (Share.life (.edit C' P') a' σ₁).Whnf (Worlds.dead w))) →
      Worlds.dead w a' = false ∧ w ⊩ C' ≤ₕ C ∧ w ⊩ P ≤ₕ P' ∧ w ⊩ σ₁ ≤ₕ .life .none b U ∧
        ∀ u, w ≤ u → Worlds.dead u a' → Worlds.dead u a :=
    fun w h => match key w h with
      | .inl hv => absurd hv (by simp [Share.Void])
      | .inr ⟨_, _, _, _, e, r⟩ => by cases e; exact r
  iright; iexists C', P', a', σ₁
  isplit
  · ipureintro; rfl
  isplitl []
  · have hA : (now fun w => a.atom ∉ w.dead ∧ (Codes.le w ((Share.life (.edit C' P') a' σ₁, ℓ) : LCode Loc K B)
        (.life (.edit C P) a (.life .none b U), ℓ) ∧ (Share.life (.edit C' P') a' σ₁).Whnf (Worlds.dead w))) ⊢@{T}
        alive a'.atom := by unfold alive; exact now_mono fun w h => alive_iff.2 (ext w h).1
    iapply hA; iexact HN
  isplitl []
  · iapply ((now_mono (μ := fun w => Codes.le w ((C', ℓ) : LCode Loc K B) (C, ℓ)) fun w h => ⟨rfl, (ext w h).2.1⟩).trans
      (fact_of_stable fun _ _ hv h => Laws.le_mono hv h) : _ ⊢@{T} leF (C', ℓ) (C, ℓ))
    iexact HN
  isplitl []
  · iapply ((now_mono (μ := fun w => ∀ v, w ≤ v → (a'.atom ∈ v.dead → a.atom ∈ v.dead) ∧
        Codes.le v ((P, ℓ) : LCode Loc K B) (P', ℓ)) fun w h v hv =>
        ⟨fun hd => IslandsReal.dead_iff.1 ((ext w h).2.2.2.2 v hv (IslandsReal.dead_iff.2 hd)),
          ⟨rfl, leHf_mono (ext w h).2.2.1 hv⟩⟩).trans
      ((fact_of_stable fun _ _ hwv h u hu => h u (hwv.trans hu)).trans (fact_mono fun w h => h w le_rfl)) :
        _ ⊢@{T} fact (fun v => (a'.atom ∈ v.dead → a.atom ∈ v.dead) ∧ Codes.le v ((P, ℓ) : LCode Loc K B) (P', ℓ)))
    iexact HN
  · iintro %C''
    iapply ((now_mono (μ := fun w => ∀ v, w ≤ v → Codes.le v ((Share.life (.edit C'' P') a' σ₁, ℓ) : LCode Loc K B)
        (.life (.edit C'' P) a (.life .none b U), ℓ)) fun w h v hv =>
        ⟨rfl, leHf_edit_of (leHf_refl _ _) (leHf_mono (ext w h).2.2.1 hv) (leHf_mono (ext w h).2.2.2.1 hv)
          (fun u hu => (ext w h).2.2.2.2 u (hv.trans hu)) fun h => absurd h (by simp)⟩).trans
      ((fact_of_stable fun _ _ hwv h u hu => h u (hwv.trans hu)).trans (fact_mono fun w h => h w le_rfl)) :
        _ ⊢@{T} leF (.life (.edit C'' P') a' σ₁, ℓ) (.life (.edit C'' P) a (.life .none b U), ℓ))
    iexact HN

/-- Below an openable two-phase owner, a head-normal share is an openable owner (using `World.hid_down`)
    or made as nobody. -/
theorem leF_owner_whnf_open {C P U : Share CAtom K B} {a b : CAtom} :
    openable a.atom ∗ leF (σ, ℓ) (.life (.edit C P) a (.life .none b U), ℓ) ∗ whnfN σ ⊢@{T}
      ⌜σ.Void⌝ ∨ ∃ C' P' a' σ₁, ⌜σ = .life (.edit C' P') a' σ₁⌝ ∧
        (openable a'.atom ∗ leF (C', ℓ) (C, ℓ) ∗
          fact (fun v => (a'.atom ∈ v.dead → a.atom ∈ v.dead) ∧ Codes.le v ((P, ℓ) : LCode Loc K B) (P', ℓ)) ∗
          ∀ C'', leF (.life (.edit C'' P') a' σ₁, ℓ) (.life (.edit C'' P) a (.life .none b U), ℓ)) := by
  have key : ∀ w : World, ((a.atom ∉ w.dead ∧ a.atom ∉ w.hid) ∧ (Codes.le w ((σ, ℓ) : LCode Loc K B)
      (.life (.edit C P) a (.life .none b U), ℓ) ∧ σ.Whnf (Worlds.dead w))) → _ := fun w h =>
    whnf_leHf_owner (W := World) (w := w) h.2.1.2 (alive_iff.1 h.1.1) h.2.2
  refine (sep_mono_right ((sep_mono_left fact_elim).trans now_sep_now)).trans now_sep_now |>.trans ?_
  refine pure_elim (σ.Void ∨ ∃ C' P' a' σ₁, σ = .life (.edit C' P') a' σ₁)
    (now_elim fun w h => (key w h).imp id fun ⟨C', P', a', σ₁, e, _⟩ => ⟨C', P', a', σ₁, e⟩) fun hc => ?_
  iintro #HN
  rcases hc with hv | ⟨C', P', a', σ₁, rfl⟩
  · ileft; ipureintro; exact hv
  have ext : ∀ w : World, ((a.atom ∉ w.dead ∧ a.atom ∉ w.hid) ∧
      (Codes.le w ((Share.life (.edit C' P') a' σ₁, ℓ) : LCode Loc K B)
        (.life (.edit C P) a (.life .none b U), ℓ) ∧ (Share.life (.edit C' P') a' σ₁).Whnf (Worlds.dead w))) →
      Worlds.dead w a' = false ∧ w ⊩ C' ≤ₕ C ∧ w ⊩ P ≤ₕ P' ∧ w ⊩ σ₁ ≤ₕ .life .none b U ∧
        ∀ u, w ≤ u → Worlds.dead u a' → Worlds.dead u a :=
    fun w h => match key w h with
      | .inl hv => absurd hv (by simp [Share.Void])
      | .inr ⟨_, _, _, _, e, r⟩ => by cases e; exact r
  iright; iexists C', P', a', σ₁
  isplit
  · ipureintro; rfl
  isplitl []
  · have hA : (now fun w => (a.atom ∉ w.dead ∧ a.atom ∉ w.hid) ∧
        (Codes.le w ((Share.life (.edit C' P') a' σ₁, ℓ) : LCode Loc K B)
          (.life (.edit C P) a (.life .none b U), ℓ) ∧ (Share.life (.edit C' P') a' σ₁).Whnf (Worlds.dead w))) ⊢@{T}
        openable a'.atom := by
      unfold openable
      refine now_mono fun w h => ?_
      have he := ext w h
      refine ⟨alive_iff.2 he.1, fun ha'h => ?_⟩
      have hda : a.atom ∈ (w.kill {a'.atom}).dead :=
        IslandsReal.dead_iff.1 (he.2.2.2.2 (w.kill {a'.atom}) (w.le_kill {a'.atom})
          (IslandsReal.dead_iff.2 ⟨a'.atom, .inr rfl, w.le_refl _⟩))
      obtain ⟨c, hc | hc, hac⟩ := hda
      · exact h.1.1 (w.dead_down hac hc)
      · exact h.1.2 (w.hid_down hac (hc ▸ ha'h))
    iapply hA; iexact HN
  isplitl []
  · iapply ((now_mono (μ := fun w => Codes.le w ((C', ℓ) : LCode Loc K B) (C, ℓ)) fun w h => ⟨rfl, (ext w h).2.1⟩).trans
      (fact_of_stable fun _ _ hv h => Laws.le_mono hv h) : _ ⊢@{T} leF (C', ℓ) (C, ℓ))
    iexact HN
  isplitl []
  · iapply ((now_mono (μ := fun w => ∀ v, w ≤ v → (a'.atom ∈ v.dead → a.atom ∈ v.dead) ∧
        Codes.le v ((P, ℓ) : LCode Loc K B) (P', ℓ)) fun w h v hv =>
        ⟨fun hd => IslandsReal.dead_iff.1 ((ext w h).2.2.2.2 v hv (IslandsReal.dead_iff.2 hd)),
          ⟨rfl, leHf_mono (ext w h).2.2.1 hv⟩⟩).trans
      ((fact_of_stable fun _ _ hwv h u hu => h u (hwv.trans hu)).trans (fact_mono fun w h => h w le_rfl)) :
        _ ⊢@{T} fact (fun v => (a'.atom ∈ v.dead → a.atom ∈ v.dead) ∧ Codes.le v ((P, ℓ) : LCode Loc K B) (P', ℓ)))
    iexact HN
  · iintro %C''
    iapply ((now_mono (μ := fun w => ∀ v, w ≤ v → Codes.le v ((Share.life (.edit C'' P') a' σ₁, ℓ) : LCode Loc K B)
        (.life (.edit C'' P) a (.life .none b U), ℓ)) fun w h v hv =>
        ⟨rfl, leHf_edit_of (leHf_refl _ _) (leHf_mono (ext w h).2.2.1 hv) (leHf_mono (ext w h).2.2.2.1 hv)
          (fun u hu => (ext w h).2.2.2.2 u (hv.trans hu)) fun h => absurd h (by simp)⟩).trans
      ((fact_of_stable fun _ _ hwv h u hu => h u (hwv.trans hu)).trans (fact_mono fun w h => h w le_rfl)) :
        _ ⊢@{T} leF (.life (.edit C'' P') a' σ₁, ℓ) (.life (.edit C'' P) a (.life .none b U), ℓ))
    iexact HN

end BorrowCheck.BL.RawI
