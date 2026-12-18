module

public import BorrowCheck.BL.Sem.LookTwoPureLoc
public import BorrowCheck.BL.Sem.RevealPureLoc
public import BorrowCheck.BL.Sem.NarrowWalkDSPureLoc

@[expose] public noncomputable section

/-! L4, located: case 4's read cell under pins — the pointee stored at the cell is the read node under a stack of
    pins (`nest_step` returns `Y.unpin = .life (.read ρ) a₀ _`); block B's leaf, OWN-SIDE and its REVEAL-fed form with
    the cell `.ptr b (.pin y (pinsR ys (.life (.read ρ) a₀ (.none L₀))))`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Worlds (dead dead_mono)

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]

def pinsR (ys : List Nat) (σ : Share CAtom K B) : Share CAtom K B := ys.foldr .pin σ

section Pins

variable {w : World} {ys : List Nat} {σ τ : Share CAtom K B}

@[simp] theorem pinsR_nil : pinsR [] σ = σ := rfl
@[simp] theorem pinsR_cons {y : Nat} : pinsR (y :: ys) σ = .pin y (pinsR ys σ) := rfl

@[simp] theorem hdR_pinsR {d : CAtom → Bool} : (pinsR ys σ).hdR d = σ.hdR d := by
  induction ys <;> simp_all

@[simp] theorem layout_pinsR : (pinsR ys σ).layout = σ.layout := by
  induction ys <;> simp_all

theorem pinsR_leR_iff : w ⊩ pinsR ys σ ≤ʳ τ ↔ w ⊩ σ ≤ʳ τ := by
  induction ys with
  | nil => rfl
  | cons y ys ih => exact pin_leR_iff.trans ih

theorem leHf_pinsR : w ⊩ σ ≤ₕ pinsR ys σ := by
  induction ys with
  | nil => exact leHf_refl w σ
  | cons y ys ih => exact leHf_trans ih leHf_pin

theorem pinsR_leHf : w ⊩ pinsR ys σ ≤ₕ σ := by
  induction ys with
  | nil => exact leHf_refl w σ
  | cons y ys ih => exact leHf_trans pin_leHf ih

theorem unpin_pinsR : ∀ {Y : Share CAtom K B}, ∃ ys, Y = pinsR ys Y.unpin
  | .pin y σ => let ⟨ys, e⟩ := unpin_pinsR (Y := σ); ⟨y :: ys, by simp [Share.unpin]; exact e⟩
  | .val _ | .empty _ | .tuple _ | .variant _ _ | .ptr _ _ | .none _ | .life _ _ _ | .nom _ _ _ _ | .fn _ _ _ | .ex _ _ =>
    ⟨[], rfl⟩

theorem ResF.inv_pinsR {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop} {ℓ : Loc}
    {R : Share CAtom K B} (h : ResF f L D (pinsR ys σ, ℓ) R) : ∃ R', R = pinsR ys R' ∧ ResF f L D (σ, ℓ) R' := by
  induction ys generalizing R with
  | nil => exact ⟨R, rfl, h⟩
  | cons y ys ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResF.inv_pin h
    obtain ⟨R', rfl, h''⟩ := ih h'
    exact ⟨R', rfl, h''⟩

theorem ResC.pinsR {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResC w L D (σ, ℓ) R) : ResC w L D (pinsR ys σ, ℓ) (pinsR ys R) := by
  induction ys with
  | nil => exact h
  | cons y ys ih => exact .pin ih

theorem LookInv.of_pinsR {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop} {ℓ : Loc} {U : Share CAtom K B}
    (h : LookInv L D w (pinsR ys σ, ℓ) U) : LookInv L D w (σ, ℓ) U := by
  induction ys with
  | nil => exact h
  | cons y ys ih => exact ih h.pin

end Pins

section Leaf

variable {w : World} {b b' : B} {y : Nat} {ys : List Nat} {ρ T T' : Share CAtom K B} {a β : CAtom}
  {L₀ L : Layout B}

private theorem leF_read_swapP {X : Rel World CAtom K B} {v : World} (hF : ∀ t, v ≤ t → t ⊩ ρ ≤ʳ T')
    (h : LeF X v (.pin y (pinsR ys (.life (.read ρ) a (.none L₀)))) (.life (.read T) β (.none L))) :
    LeF X v (.pin y (pinsR ys (.life (.read ρ) a (.none L₀)))) (.life (.read T') β (.none L)) :=
  leF_iff.2 fun t ht => by
  have m := leF_iff.1 h t ht
  cases hβ : dead t β
  · cases ha : dead t a
    · simp only [hdR_pinsR, Share.hdR, ha, hβ, Bool.false_eq_true, ↓reduceIte, Access.headR,
        Access.head, Head.MatchRfQ, Head.MatchSfQ, Head.hollow, false_and, false_or] at m ⊢
      exact ⟨m.1, hF t ht⟩
    · simp [Share.hdR, ha, hβ, Head.MatchRfQ, Head.MatchSfQ, Head.hollow] at m
  · simpa [Share.hdR, hβ] using m

theorem nfz_readP (hF : ∀ t, w ≤ t → t ⊩ ρ ≤ʳ T') :
    NFz w (.ptr b (.pin y (pinsR ys (.life (.read ρ) a (.none L₀))))) (.ptr b' (.life (.read T) β (.none L)))
      (.ptr b' (.life (.read T') β (.none L))) := fun v hv h' => leF_iff.2 fun t ht => by
  have m := leF_iff.1 h' t ht
  simp only [Share.hdR] at m ⊢
  rcases m with ⟨hh, hL⟩ | m
  · left
    simp only [Head.hollow, Head.layout, Share.hollow, Share.layout] at hh hL ⊢
    exact ⟨hh, hL⟩
  · right
    simp only [Head.MatchSfQ] at m ⊢
    obtain ⟨e, -, m⟩ := m
    refine ⟨e, .inl rfl, ?_⟩
    rcases m with m | ⟨hk, hho, hL⟩
    · exact .inl (leF_read_swapP (fun u hu => hF u (hv.trans (ht.trans hu))) m)
    · exact .inr ⟨hk, by simpa [Share.hollow] using hho, by simpa [Share.layout] using hL⟩

private theorem dueP_pinsR_read {d : CAtom → Bool} {q} :
    ¬ Share.DueP d (pinsR ys (.life (.read ρ) a (.none L₀)) : Share CAtom K B) q := by
  induction ys generalizing q with
  | nil => intro h; cases h with | cont h => cases h
  | cons y ys ih => intro h; cases h with | pin h => exact ih h

theorem npayH_readP :
    NPayH w (.ptr b (.pin y (pinsR ys (.life (.read ρ) a (.none L₀))))) (.ptr b' (.life (.read T) β (.none L)))
      (.ptr b' (.life (.read T') β (.none L))) := fun _ _ _ _ _ _ hm => by
  change Share.DueP _ _ _ at hm
  cases hm with
  | ptr h => cases h with
    | pin h => exact (dueP_pinsR_read h).elim

theorem nhdH_readP (hF : ∀ t, w ≤ t → t ⊩ ρ ≤ʳ T') :
    NHdH w (.ptr b (.pin y (pinsR ys (.life (.read ρ) a (.none L₀))))) (.ptr b' (.life (.read T) β (.none L)))
      (.ptr b' (.life (.read T') β (.none L))) := fun v hv h => by
  have m := ((leHf_iff.1 h).1 v le_rfl).1
  simp only [Share.hd, Head.Match] at m ⊢
  obtain ⟨e, -, m⟩ := m
  refine ⟨e, .inl rfl, ?_⟩
  rcases m with m | ⟨hk, hs, hL⟩
  · left
    have hR : v ⊩ .life (.read ρ) a (.none L₀) ≤ₕ .life (.read T) β (.none L) :=
      leHf_trans (leHf_pinsR (ys := y :: ys)) m
    have hLL : L₀ = L := by simpa [Share.layout] using layout_eq_of_leR (leHf_leR hR)
    subst hLL
    have hlink : ∀ u, v ≤ u → dead u a = true → dead u β = true := fun u hu ha => by
      by_contra hb
      have mu := ((leHf_iff.1 hR).1 u hu).1
      simp [Share.hd, ha, hb, Head.Match] at mu
    exact leHf_trans (pinsR_leHf (ys := y :: ys)) (leHf_read (hF v hv) hlink)
  · exact .inr ⟨hk, by simpa [Share.silent] using hs, by simpa [Share.layout] using hL⟩

theorem ptr_read_leRP (ha : dead w a = false) (hβ : dead w β = false)
    (h : w ⊩ .ptr b (.pin y (pinsR ys (.life (.read ρ) a (.none L₀)))) ≤ʳ .ptr b' (.life (.read T) β (.none L))) :
    w ⊩ ρ ≤ʳ T := by
  rcases leR_ptr_ptr h with hh | ⟨-, -, h' | ⟨-, hh⟩⟩
  · simp [Share.hollow, hβ] at hh
  · have m := leR_iff.1 (pinsR_leR_iff.1 (pin_leR_iff.1 h')) w le_rfl
    rw [Share.hdR_life (by simp), Share.hdR_life (by simp)] at m
    simp only [ha, hβ, Bool.false_eq_true, ↓reduceIte, Access.headR, Access.head] at m
    simp only [Head.MatchR, Head.MatchS, Head.hollow, Bool.false_eq_true, false_and, false_or] at m
    exact m.2
  · simp [Share.hollow, hβ] at hh

end Leaf

section Own

variable {w : World} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

theorem cell_lookInvP {b b' : B} {y : Nat} {ys : List Nat} {ρ ρ_c U : Share CAtom K B} {a₀ β : Slot}
    {L₀ L₁ : Layout B} {ℓz ℓ_y : Loc} (hy : LocGeom.addr ℓ_y = y) (hβ : dead w β = false)
    (hz : LookInv L D w (.ptr b (.pin y (pinsR ys (.life (.read ρ) a₀ (.none L₀)))), ℓz)
      (.ptr b' (.life (.read U) β (.none L₁))))
    (hst : Res L D (ρ_c, ℓ_y) ρ) :
    b = b' ∧ dead w a₀ = false ∧ LookInv L D w (ρ_c, ℓ_y) U := by
  obtain ⟨e, h⟩ := LookInv.ptr_live hy (by simp [Share.hollow, hβ]) hz
  obtain ⟨ha, h'⟩ := LookInv.rd hβ h.of_pinsR
  exact ⟨e, ha, LookInv.of_res hst h'⟩

end Own

end BorrowCheck.BL.ResCore
