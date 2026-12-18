module

public import BorrowCheck.BL.Sem.LdWalkBrLoc
public import BorrowCheck.BL.Sem.DnfXLLoc
public import BorrowCheck.BL.Sem.LdTyCLSLoc
public import BorrowCheck.BL.Spec.LdEvLe

@[expose] public noncomputable section

/-! L4, located: pure helpers of the walk's certificate and of its order: the log in hand, spine ends, hollow
    heads below a type. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open ResCore
open Worlds (dead)

section Pure

variable {K B : Type} [Leaf K B]

theorem hdR_hollow (d : CAtom → Bool) : ∀ σ : Share CAtom K B, (σ.hdR d).hollow d = σ.hollow d
  | .val _ | .empty _ | .tuple _ | .ptr _ _ | .none _ | .fn _ _ _ => rfl
  | .variant _ [] | .variant _ (_ :: _) => rfl
  | .nom b kc ats σs => by
    simp only [Share.hdR, Share.hollow]
    cases Leaf.unfoldEx b kc ats σs with
    | nil => rfl
    | cons _ _ => simp only [Head.ofNomAlts]; split_ifs <;> rfl
  | .ex _ σ => by
    simp only [Share.hdR, Share.hollow]
    cases σ.hdR d <;> rfl
  | .pin _ σ => by simpa [Share.hdR, Share.hollow] using hdR_hollow d σ
  | .life .show _ σ => by simpa [Share.hdR, Share.hollow] using hdR_hollow d σ
  | .life .none a σ => by
    cases h : d a
    · simp [Share.hdR, Share.hollow, h, Head.hollow, Access.head]
    · simpa [Share.hdR, Share.hollow, h] using hdR_hollow d σ
  | .life (.read _) a σ => by
    cases h : d a
    · simp [Share.hdR, Share.hollow, h, Head.hollow, Access.head]
    · simpa [Share.hdR, Share.hollow, h] using hdR_hollow d σ
  | .life (.edit _ _) a σ => by
    cases h : d a
    · simp only [Share.hdR, Share.hollow, h, Access.headR, Bool.false_eq_true, ite_false, Bool.false_and]
      split <;> rfl
    · simpa [Share.hdR, Share.hollow, h] using hdR_hollow d σ

theorem hdR_ptr_size {d : CAtom → Bool} {b : B} {x : Share CAtom K B} :
    ∀ σ : Share CAtom K B, σ.hdR d = .ptr b x → sizeOf x < sizeOf σ
  | .ptr _ _, h => by simp only [Share.hdR, Head.ptr.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | .pin _ σ, h => by have := hdR_ptr_size σ (by simpa [Share.hdR] using h); simp; omega
  | .life .show _ σ, h => by have := hdR_ptr_size σ (by simpa [Share.hdR] using h); simp; omega
  | .life .none a σ, h => by
    cases ha : d a
    · simp [Share.hdR, ha] at h
    · have := hdR_ptr_size σ (by simpa [Share.hdR, ha] using h); simp; omega
  | .life (.read _) a σ, h => by
    cases ha : d a
    · simp [Share.hdR, ha] at h
    · have := hdR_ptr_size σ (by simpa [Share.hdR, ha] using h); simp; omega
  | .life (.edit _ _) a σ, h => by
    cases ha : d a
    · simp only [Share.hdR, ha, Bool.false_eq_true, ite_false, Access.headR] at h; split at h <;> cases h
    · have := hdR_ptr_size σ (by simpa [Share.hdR, ha] using h); simp; omega
  | .nom b kc ats σs, h => by
    simp only [Share.hdR] at h
    cases e : Leaf.unfoldEx b kc ats σs with
    | nil => rw [e] at h; simp [Head.ofNomAlts] at h
    | cons _ _ => rw [e] at h; simp only [Head.ofNomAlts] at h; split_ifs at h
  | .ex _ σ, h => by
    simp only [Share.hdR] at h
    cases eh : σ.hdR d <;> rw [eh] at h <;> simp [Head.ofEx] at h
  | .val _, h | .empty _, h | .tuple _, h | .none _, h | .fn _ _ _, h => by simp [Share.hdR] at h
  | .variant _ [], h | .variant _ (_ :: _), h => by simp [Share.hdR] at h

variable {W : Type*} [Worlds W CAtom] [LeafLe W K] {X : Rel W CAtom K B} {w : W}

/-- A hollow code is below hollow types only. -/
theorem hollow_of_leF : ∀ (σ τ : Share CAtom K B), LeF X w σ τ → σ.hollow (dead w) = true → τ.hollow (dead w) = true
  | σ, τ, hF, hσ => by
    have m := leF_iff.1 hF w le_rfl
    rw [← hdR_hollow] at hσ ⊢
    rcases m with ⟨hτ, -⟩ | m
    · exact hτ
    · generalize hc : σ.hdR (dead w) = h at m hσ
      generalize hd : τ.hdR (dead w) = h' at m ⊢
      cases h with
      | empty L | none L => cases h' <;> simp [Head.MatchSfQ, Head.isAbsurd] at m
      | ptr b x =>
        cases h' with
        | ptr b' y =>
          simp only [Head.hollow, Bool.and_eq_true] at hσ ⊢
          obtain ⟨⟨hr, hp⟩, hx⟩ := hσ
          obtain ⟨rfl, hpo, hy⟩ := m
          refine ⟨⟨hr, ?_⟩, ?_⟩
          · rcases hpo with hpo | hpo
            · simp [hpo]
            · rw [← hpo]; exact hp
          · rcases hy with hy | ⟨-, hy, -⟩
            · have := hdR_ptr_size σ hc
              exact hollow_of_leF x y hy hx
            · exact hy
        | _ => simp [Head.MatchSfQ, Head.isAbsurd] at m
      | _ => simp [Head.hollow] at hσ
termination_by σ => sizeOf σ

theorem not_leF_hollow {σ τ : Share CAtom K B} (hF : LeF X w σ τ) (hσ : σ.hollow (dead w) = true)
    (hτ : τ.hollow (dead w) = false) : False := by
  simp [hollow_of_leF σ τ hF hσ] at hτ

end Pure

section Cert

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K]
  [DecidableEq B]

inductive EndCell : Share CAtom K B → Prop
  | val (k : K) : EndCell (.val k)
  | tuple (σs : List (Share CAtom K B)) : EndCell (.tuple σs)
  | variant (b : B) (n : Nat) (σs : List (Share CAtom K B)) : EndCell (.variant b [(n, σs)])
  | ptr (b : B) (x : Share CAtom K B) : EndCell (.ptr b x)
  | fn (k : K) (ats : List CAtom) (b : B) : EndCell (.fn (.decl k) ats b)
  | ex (ats : List CAtom) (b : B) (n : Nat) (σs : List (Share CAtom K B)) : EndCell (.ex ats (.variant b [(n, σs)]))

variable {w : World}

theorem not_leF_read {X : Rel World CAtom K B} {U : Share CAtom K B} {a : CAtom} {L : Layout B} {τ : Share CAtom K B}
    (ha : dead w a = false) (hF : LeF X w (.life (.read U) a (.none L)) τ) (hτ : τ.hollow (dead w) = false)
    (hR : ∀ T L, τ.hdR (dead w) ≠ .read T L) : False := by
  have m := leF_iff.1 hF w le_rfl
  simp only [Share.hdR, ha, Bool.false_eq_true, ite_false, Access.headR, Access.head, Head.MatchRfQ] at m
  rcases m with ⟨h, -⟩ | m
  · rw [hdR_hollow] at h; simp [h] at hτ
  · generalize τ.hdR (dead w) = h' at m hR
    cases h' with
    | read T L' => exact hR T L' rfl
    | _ => simp [Head.MatchSfQ, Head.isAbsurd] at m

theorem leF_edit_match {X : Rel World CAtom K B} {C P κ τ : Share CAtom K B} {e : CAtom} (he : dead w e = false)
    (hκ : κ.hollow (dead w) = true) (hF : LeF X w (.life (.edit C P) e κ) τ) (hτ : τ.hollow (dead w) = false) :
    ∃ Cτ Pτ a' κτ L, τ.hdR (dead w) = .edit Cτ Pτ a' κτ L ∧ LeF X w C Cτ := by
  have m := leF_iff.1 hF w le_rfl
  simp only [Share.hdR, he, Bool.false_eq_true, ite_false, Access.headR, hκ, ite_true, Head.MatchRfQ] at m
  rcases m with ⟨h, -⟩ | m
  · rw [hdR_hollow] at h; simp [h] at hτ
  · generalize τ.hdR (dead w) = h' at m ⊢
    cases h' with
    | edit Cτ Pτ a' κτ L => exact ⟨Cτ, Pτ, a', κτ, L, rfl, m.2.1⟩
    | _ => simp [Head.MatchSfQ, Head.isAbsurd] at m

variable {Q : Share CAtom K B → Prop} {ix : List Nat} {p : List WStep} {τ : Share CAtom K B}

theorem edit_hdR_cases {Cτ Pτ κτ : Share CAtom K B} {a' : CAtom} (ha' : dead w a' = false) {h : Head CAtom K B}
    (e : (Share.life (.edit Cτ Pτ) a' κτ).hdR (dead w) = h) :
    h = .edit Cτ Pτ a' κτ κτ.layout ∨ h = .absurd κτ.layout := by
  simp only [Share.hdR, ha', Bool.false_eq_true, ite_false, Access.headR] at e
  split at e <;> subst e <;> simp

theorem edit_hdR_hollow {Cτ Pτ κτ C₁ P₁ κ₁ : Share CAtom K B} {a' a₁ : CAtom} {L₁ : Layout B}
    (ha' : dead w a' = false) (e : (Share.life (.edit Cτ Pτ) a' κτ).hdR (dead w) = .edit C₁ P₁ a₁ κ₁ L₁) :
    κτ.hollow (dead w) = true := by
  simp only [Share.hdR, ha', Bool.false_eq_true, ite_false, Access.headR] at e
  split at e
  · assumption
  · cases e

theorem leF_cell_edit {X : Rel World CAtom K B} {c Cτ Pτ κτ : Share CAtom K B} {a' : CAtom} (ha' : dead w a' = false)
    (hc : EndCell c) (hF : LeF X w c (.life (.edit Cτ Pτ) a' κτ)) : False := by
  have m := leF_iff.1 hF w le_rfl
  generalize e : (Share.life (.edit Cτ Pτ) a' κτ).hdR (dead w) = h at m
  rcases edit_hdR_cases ha' e with rfl | rfl <;>
    cases hc <;> simp [Share.hdR, Head.ofEx, Head.MatchRfQ, Head.MatchSfQ, Head.hollow, Head.isAbsurd] at m

theorem leF_edit_edit {X : Rel World CAtom K B} {C P κ Cτ Pτ κτ : Share CAtom K B} {e a' : CAtom}
    (ha' : dead w a' = false) (he : dead w e = false) (hκ : κ.hollow (dead w) = true)
    (hF : LeF X w (.life (.edit C P) e κ) (.life (.edit Cτ Pτ) a' κτ)) : LeF X w C Cτ := by
  obtain ⟨Cτ₁, _, _, _, _, h, hC⟩ := leF_edit_match he hκ hF (by simp [Share.hollow, ha'])
  rcases edit_hdR_cases ha' h with h | h <;> cases h
  exact hC

end Cert

end BorrowCheck.BL.RawI
