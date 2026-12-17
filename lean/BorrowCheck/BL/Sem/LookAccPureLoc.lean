module

public import BorrowCheck.BL.Sem.LookRunPureLoc
public import BorrowCheck.BL.Sem.CertRLoc
public import BorrowCheck.BL.Spec.PlainCode

@[expose] public noncomputable section

/-! L4, located: the pure side of the look at the resource level (XC). `LookSub` is a structural move of the look on
    the witness. `Sub.res'` / `Reads.res` (the plain claim law), `LookDom.mono`, `LiveP.hollow`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris
open Worlds (dead dead_mono)

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B]

/-- A structural move of the look on the witness (no claim). -/
inductive LookSub : (Share CAtom K B × Loc) → (Share CAtom K B × Loc) → Prop
  | pin {σ : Share CAtom K B} {y : Nat} {ℓ : Loc} : LookSub (σ, ℓ) (.pin y σ, ℓ)
  | lend {X : Share CAtom K B} {s : Slot} {ℓ : Loc} : LookSub (X, ℓ) (.life .show s X, ℓ)
  | cont {C P σ : Share CAtom K B} {e : Slot} {ℓ : Loc} : LookSub (σ, ℓ) (.life (.edit C P) e σ, ℓ)
  | content {C P σ : Share CAtom K B} {e : Slot} {ℓ : Loc} : LookSub (C, ℓ) (.life (.edit C P) e σ, ℓ)
  | tup {σs : List (Share CAtom K B)} {i : Nat} {ℓ : Loc} (h : i < σs.length) :
      LookSub (σs[i], LocGeom.field ℓ i) (.tuple σs, ℓ)
  | con {σs : List (Share CAtom K B)} {b : B} {n i : Nat} {ℓ : Loc} (h : i < σs.length) :
      LookSub (σs[i], LocGeom.cfield ℓ n i) (.variant b [(n, σs)], ℓ)
  | ptr {σ : Share CAtom K B} {b : B} {y : Nat} {ℓ ℓ' : Loc} :
      LocGeom.addr ℓ' = y → LookSub (σ, ℓ') (.ptr b (.pin y σ), ℓ)

section Plain

variable {f : Bool} {L L₀ : Slot → (Share CAtom K B × Loc) → Prop} {D D₀ : Atom → Prop}

/-- (P1′) for the plain path. -/
theorem Sub.res' {c c₀ : (Share CAtom K B × Loc)} {π : List SubStep} {d : Finset Atom}
    (h : Sub D c π d c₀) {W₀ : Share CAtom K B} (hW : ResF f L D c₀ W₀) :
    ∃ W, ResF f L D c W ∧ Sub D (W, c.2) π d (W₀, c₀.2) := by
  induction h with
  | here => exact ⟨W₀, hW, .here⟩
  | @fld σs ℓ i π d c₀ hi _ ih =>
    obtain ⟨W, h₁, h₂⟩ := ih hW
    refine ⟨.tuple (σs.set i W), .tuple (by simp) fun j hj hj' => ?_, .fld (by simpa using hi) ?_⟩
    · by_cases e : i = j
      · subst e; simpa using h₁
      · rw [List.getElem_set_ne e]; exact .keep
    · simpa using h₂
  | pin _ ih =>
    obtain ⟨W, h₁, h₂⟩ := ih hW
    exact ⟨_, .pin h₁, .pin h₂⟩
  | @cfld σs b n ℓ i π d c₀ hi _ ih =>
    obtain ⟨W, h₁, h₂⟩ := ih hW
    refine ⟨.variant b [(n, σs.set i W)], .con (by simp) fun j hj hj' => ?_, .cfld (by simpa using hi) ?_⟩
    · by_cases e : i = j
      · subst e; simpa using h₁
      · rw [List.getElem_set_ne e]; exact .keep
    · simpa using h₂
  | deref hy _ ih =>
    obtain ⟨W, h₁, h₂⟩ := ih hW
    exact ⟨_, .ptr hy h₁, .deref hy h₂⟩
  | shw _ ih =>
    obtain ⟨W, h₁, h₂⟩ := ih hW
    exact ⟨_, .lend h₁, .shw h₂⟩
  | content he _ ih =>
    obtain ⟨W, h₁, h₂⟩ := ih hW
    exact ⟨_, .edit h₁, .content he h₂⟩
  | cont he _ ih =>
    obtain ⟨W, h₁, h₂⟩ := ih hW
    exact ⟨_, .editD he .keep h₁, .cont he h₂⟩

/-- The plain `cert_res`, pure: a `Reads` to `r` is one to every unfolding of `r`. -/
theorem Reads.res {q : (Share CAtom K B × Loc)} {d₀ : Finset Atom} {r r' : Share CAtom K B} {ℓ : Loc}
    (hR : Res L D (r, ℓ) r') (hd : ∀ a ∈ d₀, ¬ (D₀ a ∨ D a)) (h : Reads L₀ D₀ q d₀ (r, ℓ)) :
    Reads (fun t c => L₀ t c ∨ L t c) (fun a => D₀ a ∨ D a) q d₀ (r', ℓ) := by
  obtain ⟨W, π, hW, hs⟩ := h.mono (fun _ _ h => Or.inl h) (fun _ h => Or.inl h) hd
  obtain ⟨W', h₁, h₂⟩ := hs.res' (hR.mono (fun _ _ h => Or.inr h) (fun _ h => Or.inr h))
  exact ⟨W', π, hW.trans h₁, h₂⟩

end Plain

variable [LeafLe World K]

section Dom

variable {w : World} {L L' : Slot → (Share CAtom K B × Loc) → Prop} {D D' : Atom → Prop}
  {E : Share CAtom K B × Loc → Prop}

theorem LookDom.mono (hL : ∀ t c, L t c → L' t c) (hD' : ∀ a, D a → D' a) {c : Share CAtom K B × Loc}
    {U : Share CAtom K B} {ss : List SStepG} (h : LookDom w L D E c U ss) : LookDom w L' D' E c U ss := by
  induction h with
  | stop he => exact .stop he
  | pin _ ih => exact .pin ih
  | lend _ ih => exact .lend ih
  | claim hd hc hl hs _ ih =>
    obtain ⟨R, hR, hle⟩ := hs
    exact .claim (hD' _ hd) (hL _ _ hc) hl ⟨R, hR.mono hL hD', hle⟩ ih
  | cont hd _ ih => exact .cont (hD' _ hd) ih
  | loan hm _ ih => exact .loan hm ih
  | shr _ ih => exact .shr ih
  | tup hi hu _ ih => exact .tup hi hu ih
  | con hj hu _ ih => exact .con hj hu ih
  | box hk hy _ ih => exact .box hk hy ih
  | ref hk hy _ ih => exact .ref hk hy ih
  | key he ha _ ih => exact .key he ha ih
  | own he ha hκ _ ih => exact .own he ha hκ ih

theorem LookInv.mono (hL : ∀ t c, L t c → L' t c) (hD' : ∀ a, D a → D' a) {c : Share CAtom K B × Loc}
    {U : Share CAtom K B} (h : LookInv L D w c U) : LookInv L' D' w c U :=
  let ⟨R, hR, hle⟩ := h
  ⟨R, hR.mono hL hD', hle⟩

end Dom

/-- Along `LiveP` the bound is not hollow when its part at the end is not. -/
theorem LiveP.hollow {w : World} {U old : Share CAtom K B} {ss : List SStepG} (hl : LiveP w U ss)
    (hG : GetAtG old U ss) (ho : old.hollow (dead w) = false) : U.hollow (dead w) = false := by
  induction hl generalizing old with
  | nil => cases hG; exact ho
  | tup | con => rfl
  | box _ ih =>
    cases hG with
    | box hk _ _ => simp [Share.hollow, hk]
  | ref _ ih =>
    cases hG with
    | ref _ _ hG' => simp [Share.hollow, ih hG' ho]
  | loan hm _ ih =>
    cases hG with
    | loan hG' => simp [Share.hollow, World.dead_iff.2 hm, ih hG' ho]
  | shr _ ih =>
    cases hG with
    | shr hG' => simp [Share.hollow, ih hG' ho]
  | key ha _ ih =>
    have : dead w _ = false := Bool.eq_false_iff.2 fun h => ha (World.dead_iff.1 h)
    simp [Share.hollow, this]
  | own ha _ ih =>
    have : dead w _ = false := Bool.eq_false_iff.2 fun h => ha (World.dead_iff.1 h)
    simp [Share.hollow, this]

end BorrowCheck.BL.ResCore
