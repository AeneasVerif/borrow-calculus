module

public import BorrowCheck.BL.Sem.Mem
public import BorrowCheck.BL.Logic.World
public import BorrowCheck.BL.Spec.Order

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL

section Er

variable {A : Type} {K : Type} {B : Type}

mutual
def Share.er : Share A K B → Share A K B
  | .life .show _ σ => Share.er σ
  | .life (.edit C P) a σ => .life (.edit (Share.er C) P) a (Share.er σ)
  | .tuple σs => .tuple (Share.ers σs)
  | .variant b alts => .variant b (Share.erAlts alts)
  | .pin x σ => .pin x (Share.er σ)
  | .ptr b (.pin x σ) => .ptr b (.pin x (Share.er σ))
  | σ => σ

def Share.ers : List (Share A K B) → List (Share A K B)
  | [] => []
  | σ :: σs => Share.er σ :: Share.ers σs

def Share.erAlts : List (Nat × List (Share A K B)) → List (Nat × List (Share A K B))
  | [] => []
  | (n, σs) :: alts => (n, Share.ers σs) :: Share.erAlts alts
end

theorem Share.ers_eq : ∀ σs : List (Share A K B), Share.ers σs = σs.map Share.er
  | [] => by simp [Share.ers]
  | σ :: σs => by simp [Share.ers, Share.ers_eq σs]

theorem Share.erAlts_eq : ∀ alts : List (Nat × List (Share A K B)),
    Share.erAlts alts = alts.map fun p => (p.1, p.2.map Share.er)
  | [] => by simp [Share.erAlts]
  | (n, σs) :: alts => by simp [Share.erAlts, Share.ers_eq, Share.erAlts_eq alts]

@[simp] theorem Share.er_show {s : A} {σ : Share A K B} : (Share.life .show s σ).er = σ.er := by
  simp [Share.er]
@[simp] theorem Share.er_edit {C P σ : Share A K B} {a : A} :
    (Share.life (.edit C P) a σ).er = .life (.edit C.er P) a σ.er := by simp [Share.er]
@[simp] theorem Share.er_none {t : A} {P : Share A K B} : (Share.life .none t P).er = .life .none t P := by
  simp [Share.er]
@[simp] theorem Share.er_read {T σ : Share A K B} {a : A} : (Share.life (.read T) a σ).er = .life (.read T) a σ := by
  simp [Share.er]
@[simp] theorem Share.er_tuple {σs : List (Share A K B)} : (Share.tuple σs).er = .tuple (σs.map Share.er) := by
  simp [Share.er, Share.ers_eq]
@[simp] theorem Share.er_variant {b : B} {alts : List (Nat × List (Share A K B))} :
    (Share.variant b alts).er = .variant b (alts.map fun p => (p.1, p.2.map Share.er)) := by
  simp [Share.er, Share.erAlts_eq]
@[simp] theorem Share.er_pin {x : Nat} {σ : Share A K B} : (Share.pin x σ).er = .pin x σ.er := by simp [Share.er]
@[simp] theorem Share.er_ptr_pin {b : B} {x : Nat} {σ : Share A K B} :
    (Share.ptr b (.pin x σ)).er = .ptr b (.pin x σ.er) := by simp [Share.er]
theorem Share.er_ptr {b : B} {σ : Share A K B} (h : ∀ x τ, σ ≠ .pin x τ) : (Share.ptr b σ).er = .ptr b σ := by
  cases σ <;> simp_all [Share.er]
@[simp] theorem Share.er_val {k : K} : (Share.val k : Share A K B).er = .val k := by simp [Share.er]
@[simp] theorem Share.er_empty {L : Layout B} : (Share.empty L : Share A K B).er = .empty L := by simp [Share.er]
@[simp] theorem Share.er_noneLeaf {L : Layout B} : (Share.none L : Share A K B).er = .none L := by simp [Share.er]
@[simp] theorem Share.er_nom {b : B} {k : K} {ats : List A} {σs : List (Share A K B)} :
    (Share.nom b k ats σs).er = .nom b k ats σs := by simp [Share.er]
@[simp] theorem Share.er_fn {n : FnNode K} {ats : List A} {b : B} : (Share.fn n ats b : Share A K B).er = .fn n ats b := by
  simp [Share.er]

theorem Share.er_er : ∀ σ : Share A K B, σ.er.er = σ.er
  | .life .show _ σ => by simpa using Share.er_er σ
  | .life (.edit C P) a σ => by simp [Share.er_er C, Share.er_er σ]
  | .life .none _ _ => by simp
  | .life (.read _) _ _ => by simp
  | .tuple σs => by
    simp only [Share.er_tuple, List.map_map, Share.tuple.injEq]
    exact List.map_congr_left fun x hx => Share.er_er x
  | .variant b alts => by
    simp only [Share.er_variant, List.map_map, Share.variant.injEq, true_and]
    exact List.map_congr_left fun p hp => by
      simp only [Function.comp, List.map_map, Prod.mk.injEq, true_and]
      exact List.map_congr_left fun x hx => Share.er_er x
  | .pin x σ => by simp [Share.er_er σ]
  | .ptr b σ => by
    by_cases h : ∃ x τ, σ = .pin x τ
    · obtain ⟨x, τ, rfl⟩ := h; simp [Share.er_er τ]
    · have h' : ∀ x τ, σ ≠ .pin x τ := fun x τ e => h ⟨x, τ, e⟩
      rw [Share.er_ptr h', Share.er_ptr h']
  | .val _ => by simp
  | .empty _ => by simp
  | .none _ => by simp
  | .nom .. => by simp
  | .fn .. => by simp
termination_by σ => σ
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem hx; omega)
    | (rcases p with ⟨n, xs⟩
       have h₁ := List.sizeOf_lt_of_mem hp
       have h₂ := List.sizeOf_lt_of_mem hx
       simp at h₁ h₂; omega)
    | (subst_vars; simp; omega)

end Er

namespace ResCore

open Iris

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B]

/-- The core's unfolding; `ResF true` is `Res`, `ResF false` is `Res⁻` (no `rd`). -/
inductive ResF (f : Bool) (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop) :
    (Share CAtom K B × Loc) → Share CAtom K B → Prop
  | keep {q : (Share CAtom K B × Loc)} : ResF f L D q q.1
  | tuple {σs ρs : List (Share CAtom K B)} {ℓ : Loc} : ρs.length = σs.length →
      (∀ i (h : i < σs.length) (h' : i < ρs.length), ResF f L D (σs[i], LocGeom.field ℓ i) ρs[i]) →
      ResF f L D (.tuple σs, ℓ) (.tuple ρs)
  | con {σs ρs : List (Share CAtom K B)} {b : B} {n : Nat} {ℓ : Loc} : ρs.length = σs.length →
      (∀ i (h : i < σs.length) (h' : i < ρs.length), ResF f L D (σs[i], LocGeom.cfield ℓ n i) ρs[i]) →
      ResF f L D (.variant b [(n, σs)], ℓ) (.variant b [(n, ρs)])
  | ptr {σ R : Share CAtom K B} {b : B} {y : Nat} {ℓ ℓ' : Loc} :
      LocGeom.addr ℓ' = y → ResF f L D (σ, ℓ') R → ResF f L D (.ptr b (.pin y σ), ℓ) (.ptr b (.pin y R))
  | pin {σ R : Share CAtom K B} {y : Nat} {ℓ : Loc} : ResF f L D (σ, ℓ) R → ResF f L D (.pin y σ, ℓ) (.pin y R)
  | edit {C P σ R_C : Share CAtom K B} {e : Slot} {ℓ : Loc} :
      ResF f L D (C, ℓ) R_C → ResF f L D (.life (.edit C P) e σ, ℓ) (.life (.edit R_C P) e σ)
  | editD {C P σ R_C R : Share CAtom K B} {e : Slot} {ℓ : Loc} : D e.atom →
      ResF f L D (C, ℓ) R_C → ResF f L D (σ, ℓ) R → ResF f L D (.life (.edit C P) e σ, ℓ) (.life (.edit R_C P) e R)
  | claim {t : Slot} {P R₁ : Share CAtom K B} {c' : (Share CAtom K B × Loc)} {ℓ : Loc} : D t.atom → L t c' → c'.2 = ℓ →
      R₁.layout = P.layout → R₁.isNone = false → ResF f L D c' R₁ → ResF f L D (.life .none t P, ℓ) R₁
  | lend {s : Slot} {X R : Share CAtom K B} {ℓ : Loc} :
      ResF f L D (X, ℓ) R → ResF f L D (.life .show s X, ℓ) (.life .show s R)
  | rd {ρ ρ' : Share CAtom K B} {a : Slot} {L₀ : Layout B} {ℓ : Loc} : f = true →
      ResF f L D (ρ, ℓ) ρ' → ResF f L D (.life (.read ρ) a (.none L₀), ℓ) (.life (.read ρ') a (.none L₀))

abbrev Res (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop) := ResF true L D
abbrev ResS (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop) := ResF false L D

section Laws

variable {f : Bool} {L L' : Slot → (Share CAtom K B × Loc) → Prop} {D D' : Atom → Prop}

private theorem layouts_of_getElem {σs ρs : List (Share CAtom K B)} (hl : ρs.length = σs.length)
    (h : ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length), σs[i].layout = ρs[i].layout) :
    σs.map Share.layout = ρs.map Share.layout :=
  List.ext_getElem (by simp [hl]) fun i h₁ h₂ => by
    simp only [List.getElem_map]; exact h i (by simpa using h₁) (by simpa using h₂)

theorem ResF.refl {q : (Share CAtom K B × Loc)} : ResF f L D q q.1 := .keep

theorem ResF.mono (hL : ∀ t c, L t c → L' t c) (hD : ∀ a, D a → D' a) {q : (Share CAtom K B × Loc)}
    {R : Share CAtom K B} (h : ResF f L D q R) : ResF f L' D' q R := by
  induction h with
  | keep => exact .keep
  | tuple hl _ ih => exact .tuple hl ih
  | con hl _ ih => exact .con hl ih
  | ptr hy _ ih => exact .ptr hy ih
  | pin _ ih => exact .pin ih
  | edit _ ih => exact .edit ih
  | editD hd _ _ ih ih' => exact .editD (hD _ hd) ih ih'
  | claim hd hc hl hL₁ hn _ ih => exact .claim (hD _ hd) (hL _ _ hc) hl hL₁ hn ih
  | lend _ ih => exact .lend ih
  | rd hf _ ih => exact .rd hf ih

theorem ResF.layout {q : (Share CAtom K B × Loc)} {R : Share CAtom K B} (h : ResF f L D q R) :
    q.1.layout = R.layout := by
  induction h with
  | keep => rfl
  | tuple hl _ ih => simp only [Share.layout, Share.layouts_eq, layouts_of_getElem hl ih]
  | con => rfl
  | ptr _ _ ih => simp only [Share.layout] at ih ⊢; rw [ih]
  | pin _ ih => simpa [Share.layout] using ih
  | edit => rfl
  | editD _ _ _ _ ih => simpa [Share.layout] using ih
  | claim _ _ _ hL => simp [Share.layout, hL]
  | lend _ ih => simp only [Share.layout] at ih ⊢; rw [ih]
  | rd => rfl

theorem ResF.none_inv {q : (Share CAtom K B × Loc)} {R : Share CAtom K B} (h : ResF f L D q R)
    (hR : R.isNone = true) : q.1.isNone = true := by
  cases h <;> first | exact hR | simp_all [Share.isNone]

theorem ResF.inv_tuple {σs : List (Share CAtom K B)} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResF f L D (.tuple σs, ℓ) R) :
    ∃ ρs, R = .tuple ρs ∧ ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length), ResF f L D (σs[i], LocGeom.field ℓ i) ρs[i] := by
  cases h with
  | keep => exact ⟨σs, rfl, rfl, fun _ _ _ => .keep⟩
  | tuple hl hs => exact ⟨_, rfl, hl, hs⟩

theorem ResF.inv_variant {alts : List (Nat × List (Share CAtom K B))} {b : B} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResF f L D (.variant b alts, ℓ) R) :
    R = .variant b alts ∨ ∃ n σs ρs, alts = [(n, σs)] ∧ R = .variant b [(n, ρs)] ∧ ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length), ResF f L D (σs[i], LocGeom.cfield ℓ n i) ρs[i] := by
  cases h with
  | keep => exact .inl rfl
  | con hl hs => exact .inr ⟨_, _, _, rfl, rfl, hl, hs⟩

theorem ResF.inv_con {σs : List (Share CAtom K B)} {b : B} {n : Nat} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResF f L D (.variant b [(n, σs)], ℓ) R) :
    ∃ ρs, R = .variant b [(n, ρs)] ∧ ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length), ResF f L D (σs[i], LocGeom.cfield ℓ n i) ρs[i] := by
  cases h with
  | keep => exact ⟨σs, rfl, rfl, fun _ _ _ => .keep⟩
  | con hl hs => exact ⟨_, rfl, hl, hs⟩

theorem ResF.inv_ptr {σ : Share CAtom K B} {b : B} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResF f L D (.ptr b σ, ℓ) R) :
    R = .ptr b σ ∨ ∃ y X ℓ' ρ, σ = .pin y X ∧ LocGeom.addr ℓ' = y ∧ R = .ptr b (.pin y ρ) ∧
      ResF f L D (X, ℓ') ρ := by
  cases h with
  | keep => exact .inl rfl
  | ptr hy h' => exact .inr ⟨_, _, _, _, rfl, hy, rfl, h'⟩

theorem ResF.inv_ptrAt {σ : Share CAtom K B} {b : B} {y : Nat} {ℓ ℓ' : Loc} {R : Share CAtom K B}
    (hy : LocGeom.addr ℓ' = y) (h : ResF f L D (.ptr b (.pin y σ), ℓ) R) :
    ∃ ρ, R = .ptr b (.pin y ρ) ∧ ResF f L D (σ, ℓ') ρ := by
  cases h with
  | keep => exact ⟨σ, rfl, .keep⟩
  | ptr hy' h' =>
    have e := LocGeom.addr_inj (hy'.trans hy.symm)
    subst e
    exact ⟨_, rfl, h'⟩

theorem ResF.inv_pin {σ : Share CAtom K B} {y : Nat} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResF f L D (.pin y σ, ℓ) R) : ∃ ρ, R = .pin y ρ ∧ ResF f L D (σ, ℓ) ρ := by
  cases h with
  | keep => exact ⟨σ, rfl, .keep⟩
  | pin h' => exact ⟨_, rfl, h'⟩

theorem ResF.inv_none {t : Slot} {P : Share CAtom K B} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResF f L D (.life .none t P, ℓ) R) :
    R = .life .none t P ∨ ∃ c', D t.atom ∧ L t c' ∧ c'.2 = ℓ ∧ R.layout = P.layout ∧ R.isNone = false ∧
      ResF f L D c' R := by
  cases h with
  | keep => exact .inl rfl
  | claim hd hc hl hL hn h' => exact .inr ⟨_, hd, hc, hl, hL, hn, h'⟩

theorem ResF.inv_show {t : Slot} {X : Share CAtom K B} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResF f L D (.life .show t X, ℓ) R) :
    ∃ ρ, R = .life .show t ρ ∧ ResF f L D (X, ℓ) ρ := by
  cases h with
  | keep => exact ⟨X, rfl, .keep⟩
  | lend h' => exact ⟨_, rfl, h'⟩

theorem ResF.inv_edit {C P σ : Share CAtom K B} {e : Slot} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResF f L D (.life (.edit C P) e σ, ℓ) R) :
    R = .life (.edit C P) e σ ∨ (∃ R_C, R = .life (.edit R_C P) e σ ∧ ResF f L D (C, ℓ) R_C) ∨
      ∃ R_C R_σ, R = .life (.edit R_C P) e R_σ ∧ D e.atom ∧ ResF f L D (C, ℓ) R_C ∧
        ResF f L D (σ, ℓ) R_σ := by
  cases h with
  | keep => exact .inl rfl
  | edit h' => exact .inr (.inl ⟨_, rfl, h'⟩)
  | editD hd h' h'' => exact .inr (.inr ⟨_, _, rfl, hd, h', h''⟩)

theorem ResF.inv_read {ρ σ : Share CAtom K B} {a : Slot} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResF f L D (.life (.read ρ) a σ, ℓ) R) :
    R = .life (.read ρ) a σ ∨ ∃ ρ' L₀, f = true ∧ σ = .none L₀ ∧ R = .life (.read ρ') a (.none L₀) ∧
      ResF f L D (ρ, ℓ) ρ' := by
  cases h with
  | keep => exact .inl rfl
  | rd hf h' => exact .inr ⟨_, _, hf, rfl, rfl, h'⟩

theorem ResF.inv_noneLeaf {L₀ : Layout B} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResF f L D (.none L₀, ℓ) R) : R = .none L₀ := by
  cases h; rfl

/-- RES-KINDS: a live continuation is never entered. -/
theorem ResF.kinds_live {C P σ : Share CAtom K B} {e : Slot} {ℓ : Loc} {R : Share CAtom K B} (he : ¬ D e.atom)
    (h : ResF f L D (.life (.edit C P) e σ, ℓ) R) :
    ∃ R_C, R = .life (.edit R_C P) e σ ∧ ResF f L D (C, ℓ) R_C := by
  rcases ResF.inv_edit h with rfl | h' | ⟨_, _, _, hd, _⟩
  · exact ⟨C, rfl, .keep⟩
  · exact h'
  · exact absurd hd he

theorem ResF.trans {c : (Share CAtom K B × Loc)} {R₁ R : Share CAtom K B} (h₁ : ResF f L D c R₁)
    (h₂ : ResF f L D (R₁, c.2) R) : ResF f L D c R := by
  induction h₁ generalizing R with
  | keep => exact h₂
  | tuple hl _ ih =>
    obtain ⟨ρs, rfl, hl', hs⟩ := ResF.inv_tuple h₂
    exact .tuple (hl'.trans hl) fun i h h' => ih i h (by omega) (hs i (by omega) h')
  | con hl _ ih =>
    obtain ⟨ρs, rfl, hl', hs⟩ := ResF.inv_con h₂
    exact .con (hl'.trans hl) fun i h h' => ih i h (by omega) (hs i (by omega) h')
  | ptr hy _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResF.inv_ptrAt hy h₂
    exact .ptr hy (ih h')
  | pin _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResF.inv_pin h₂
    exact .pin (ih h')
  | edit h ih =>
    rcases ResF.inv_edit h₂ with rfl | ⟨R', rfl, h'⟩ | ⟨R', Rσ, rfl, hd, h', hσ⟩
    · exact .edit h
    · exact .edit (ih h')
    · exact .editD hd (ih h') hσ
  | editD hd h hσ ih ihσ =>
    rcases ResF.inv_edit h₂ with rfl | ⟨R', rfl, h'⟩ | ⟨R', Rσ, rfl, _, h', hσ'⟩
    · exact .editD hd h hσ
    · exact .editD hd (ih h') hσ
    · exact .editD hd (ih h') (ihσ hσ')
  | claim hd hc hl hL hn h ih =>
    subst hl
    have h' := ih h₂
    refine .claim hd hc rfl ((ResF.layout h₂).symm.trans hL) ?_ h'
    cases e : Share.isNone R
    · rfl
    · simp [ResF.none_inv h₂ e] at hn
  | lend _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResF.inv_show h₂
    exact .lend (ih h')
  | rd hf h ih =>
    rcases ResF.inv_read h₂ with rfl | ⟨ρ', L₀, _, e, rfl, h'⟩
    · exact .rd hf h
    · cases e; exact .rd hf (ih h')

end Laws

section Dia

variable {f : Bool} {L L' : Slot → (Share CAtom K B × Loc) → Prop} {D D' : Atom → Prop}

theorem exists_list {α : Type} : ∀ {n : Nat} {P : Nat → α → Prop}, (∀ i, i < n → ∃ x, P i x) →
    ∃ xs : List α, xs.length = n ∧ ∀ i (hi : i < xs.length), P i xs[i]
  | 0, _, _ => ⟨[], rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | n + 1, P, h => by
    obtain ⟨x, hx⟩ := h 0 (Nat.succ_pos _)
    obtain ⟨xs, hl, hs⟩ := exists_list (n := n) (P := fun i => P (i + 1)) fun i hi => h (i + 1) (by omega)
    refine ⟨x :: xs, by simp [hl], fun i hi => ?_⟩
    cases i with
    | zero => simpa using hx
    | succ i => simpa using hs i (by simp at hi; omega)

theorem ResF.dia (hfun : ∀ t c₁ c₂, L t c₁ → L t c₂ → c₁ = c₂) {c : (Share CAtom K B × Loc)}
    {R₁ R₂ : Share CAtom K B} (h₁ : ResF f L D c R₁) (h₂ : ResF f L D c R₂) :
    ∃ R, ResF f L D (R₁, c.2) R ∧ ResF f L D (R₂, c.2) R := by
  induction h₁ generalizing R₂ with
  | keep => exact ⟨R₂, h₂, .keep⟩
  | @tuple σs ρs ℓ hl _ ih =>
    obtain ⟨ρs₂, rfl, hl₂, hs₂⟩ := ResF.inv_tuple h₂
    obtain ⟨Rs, hR, hRs⟩ := exists_list (n := σs.length)
      (P := fun i R => ∀ (h₁ : i < ρs.length) (h₂ : i < ρs₂.length),
        ResF f L D (ρs[i], LocGeom.field ℓ i) R ∧ ResF f L D (ρs₂[i], LocGeom.field ℓ i) R)
      fun i hi => by
        obtain ⟨R, a, b⟩ := ih i hi (by omega) (hs₂ i hi (by omega))
        exact ⟨R, fun _ _ => ⟨a, b⟩⟩
    exact ⟨.tuple Rs, .tuple (by omega) fun i h h' => (hRs i h' h (by omega)).1,
      .tuple (by omega) fun i h h' => (hRs i h' (by omega) h).2⟩
  | @con σs ρs b n ℓ hl _ ih =>
    obtain ⟨ρs₂, rfl, hl₂, hs₂⟩ := ResF.inv_con h₂
    obtain ⟨Rs, hR, hRs⟩ := exists_list (n := σs.length)
      (P := fun i R => ∀ (h₁ : i < ρs.length) (h₂ : i < ρs₂.length),
        ResF f L D (ρs[i], LocGeom.cfield ℓ n i) R ∧
          ResF f L D (ρs₂[i], LocGeom.cfield ℓ n i) R)
      fun i hi => by
        obtain ⟨R, a, b⟩ := ih i hi (by omega) (hs₂ i hi (by omega))
        exact ⟨R, fun _ _ => ⟨a, b⟩⟩
    exact ⟨.variant b [(n, Rs)], .con (by omega) fun i h h' => (hRs i h' h (by omega)).1,
      .con (by omega) fun i h h' => (hRs i h' (by omega) h).2⟩
  | ptr hy _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResF.inv_ptrAt hy h₂
    obtain ⟨R, a, b⟩ := ih h'
    exact ⟨_, .ptr hy a, .ptr hy b⟩
  | pin _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResF.inv_pin h₂
    obtain ⟨R, a, b⟩ := ih h'
    exact ⟨_, .pin a, .pin b⟩
  | edit h ih =>
    rcases ResF.inv_edit h₂ with rfl | ⟨R', rfl, h'⟩ | ⟨R', Rσ, rfl, hd, h', hσ⟩
    · exact ⟨_, .keep, .edit h⟩
    · obtain ⟨R, a, b⟩ := ih h'; exact ⟨_, .edit a, .edit b⟩
    · obtain ⟨R, a, b⟩ := ih h'; exact ⟨_, .editD hd a hσ, .edit b⟩
  | editD hd h hσ ih ihσ =>
    rcases ResF.inv_edit h₂ with rfl | ⟨R', rfl, h'⟩ | ⟨R', Rσ, rfl, _, h', hσ'⟩
    · exact ⟨_, .keep, .editD hd h hσ⟩
    · obtain ⟨R, a, b⟩ := ih h'; exact ⟨_, .edit a, .editD hd b hσ⟩
    · obtain ⟨R, a, b⟩ := ih h'
      obtain ⟨Rσ', a', b'⟩ := ihσ hσ'
      exact ⟨_, .editD hd a a', .editD hd b b'⟩
  | claim hd hc hl hL hn h ih =>
    rcases ResF.inv_none h₂ with rfl | ⟨c'', _, hc', _, _, _, h''⟩
    · exact ⟨_, .keep, .claim hd hc hl hL hn h⟩
    · obtain rfl := hfun _ _ _ hc hc'
      obtain ⟨R, a, b⟩ := ih h''
      subst hl
      exact ⟨R, a, b⟩
  | lend _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResF.inv_show h₂
    obtain ⟨R, a, b⟩ := ih h'
    exact ⟨_, .lend a, .lend b⟩
  | rd hf h ih =>
    rcases ResF.inv_read h₂ with rfl | ⟨ρ', L₀, _, e, rfl, h'⟩
    · exact ⟨_, .keep, .rd hf h⟩
    · cases e
      obtain ⟨R, a, b⟩ := ih h'
      exact ⟨_, .rd hf a, .rd hf b⟩

end Dia

section Comm

variable {f : Bool} {L L' : Slot → (Share CAtom K B × Loc) → Prop} {D D' : Atom → Prop}

theorem ResF.er_down {c : (Share CAtom K B × Loc)} {ρ : Share CAtom K B} (h : ResF f L D c ρ) :
    ∃ ρ', ResF f L D (c.1.er, c.2) ρ' ∧ ρ.er = ρ'.er := by
  induction h with
  | keep => exact ⟨_, .keep, (Share.er_er _).symm⟩
  | @tuple σs ρs ℓ hl _ ih =>
    obtain ⟨Rs, hR, hRs⟩ := exists_list (n := σs.length)
      (P := fun i R => ∀ (h₁ : i < σs.length) (h₂ : i < ρs.length),
        ResF f L D (σs[i].er, LocGeom.field ℓ i) R ∧ ρs[i].er = R.er)
      fun i hi => by
        obtain ⟨R, a, b⟩ := ih i hi (by omega)
        exact ⟨R, fun _ _ => ⟨a, b⟩⟩
    refine ⟨.tuple Rs, ?_, ?_⟩
    · dsimp only; rw [Share.er_tuple]
      exact .tuple (by simp; omega) fun i h h' => by
        simpa using (hRs i h' (by simpa using h) (by simp at h; omega)).1
    · simp only [Share.er_tuple, Share.tuple.injEq]
      exact List.ext_getElem (by simp; omega) fun i h₁ h₂ => by
        simpa using (hRs i (by simpa using h₂) (by simp at h₁; omega) (by simpa using h₁)).2
  | @con σs ρs b n ℓ hl _ ih =>
    obtain ⟨Rs, hR, hRs⟩ := exists_list (n := σs.length)
      (P := fun i R => ∀ (h₁ : i < σs.length) (h₂ : i < ρs.length),
        ResF f L D (σs[i].er, LocGeom.cfield ℓ n i) R ∧ ρs[i].er = R.er)
      fun i hi => by
        obtain ⟨R, a, b⟩ := ih i hi (by omega)
        exact ⟨R, fun _ _ => ⟨a, b⟩⟩
    refine ⟨.variant b [(n, Rs)], ?_, ?_⟩
    · dsimp only; rw [Share.er_variant]
      simp only [List.map_cons, List.map_nil]
      exact .con (by simp; omega) fun i h h' => by
        simpa using (hRs i h' (by simpa using h) (by simp at h; omega)).1
    · simp only [Share.er_variant, List.map_cons, List.map_nil, Share.variant.injEq, List.cons.injEq,
        Prod.mk.injEq, true_and, and_true]
      exact List.ext_getElem (by simp; omega) fun i h₁ h₂ => by
        simpa using (hRs i (by simpa using h₂) (by simp at h₁; omega) (by simpa using h₁)).2
  | ptr hy _ ih =>
    obtain ⟨ρ', a, b⟩ := ih
    exact ⟨_, by dsimp only; rw [Share.er_ptr_pin]; exact .ptr hy a, by simp [b]⟩
  | pin _ ih =>
    obtain ⟨ρ', a, b⟩ := ih
    exact ⟨_, by dsimp only; rw [Share.er_pin]; exact .pin a, by simp [b]⟩
  | edit _ ih =>
    obtain ⟨ρ', a, b⟩ := ih
    exact ⟨_, by dsimp only; rw [Share.er_edit]; exact .edit a, by simp [b, Share.er_er]⟩
  | editD hd _ _ ih ih' =>
    obtain ⟨ρ', a, b⟩ := ih
    obtain ⟨ρσ, a', b'⟩ := ih'
    exact ⟨_, by dsimp only; rw [Share.er_edit]; exact .editD hd a a', by simp [b, b']⟩
  | claim hd hc hl hL hn h _ =>
    exact ⟨_, by dsimp only; rw [Share.er_none]; exact .claim hd hc hl hL hn h, rfl⟩
  | lend _ ih =>
    obtain ⟨ρ', a, b⟩ := ih
    exact ⟨ρ', by dsimp only; rw [Share.er_show]; exact a, by simpa using b⟩
  | rd hf h _ =>
    exact ⟨_, by dsimp only; rw [Share.er_read]; exact .rd hf h, rfl⟩

theorem ResF.er_up : ∀ (σ : Share CAtom K B) {ℓ : Loc} {ρ : Share CAtom K B},
    ResF f L D (σ.er, ℓ) ρ → ∃ ρ', ResF f L D (σ, ℓ) ρ' ∧ ρ.er = ρ'.er
  | .life .show s X, ℓ, ρ, h => by
    rw [Share.er_show] at h
    obtain ⟨ρ', h', e⟩ := ResF.er_up X h
    exact ⟨_, .lend h', by simpa using e⟩
  | .life (.edit C P) a κ, ℓ, ρ, h => by
    rw [Share.er_edit] at h
    rcases ResF.inv_edit h with rfl | ⟨R_C, rfl, hC⟩ | ⟨R_C, Rκ, rfl, hd, hC, hκ⟩
    · exact ⟨_, .keep, by simp [Share.er_er]⟩
    · obtain ⟨R', h', e⟩ := ResF.er_up C hC
      exact ⟨.life (.edit R' P) a κ, .edit h', by simp [e, Share.er_er]⟩
    · obtain ⟨R', h', e⟩ := ResF.er_up C hC
      obtain ⟨Rκ', hκ', eκ⟩ := ResF.er_up κ hκ
      exact ⟨.life (.edit R' P) a Rκ', .editD hd h' hκ', by simp [e, eκ]⟩
  | .life .none t P, ℓ, ρ, h => ⟨ρ, by simpa using h, rfl⟩
  | .life (.read T) a κ, ℓ, ρ, h => ⟨ρ, by simpa using h, rfl⟩
  | .tuple σs, ℓ, ρ, h => by
    rw [Share.er_tuple] at h
    obtain ⟨ρs, rfl, hl, hs⟩ := ResF.inv_tuple h
    simp only [List.length_map] at hl
    obtain ⟨Rs, hR, hRs⟩ := exists_list (n := σs.length)
      (P := fun i R => ∀ (h₁ : i < σs.length) (h₂ : i < ρs.length),
        ResF f L D (σs[i], LocGeom.field ℓ i) R ∧ ρs[i].er = R.er)
      fun i hi => by
        have hi' : i < ρs.length := by omega
        have hsi := hs i (by simpa using hi) hi'
        rw [List.getElem_map] at hsi
        obtain ⟨R, a, b⟩ := ResF.er_up σs[i] hsi
        exact ⟨R, fun _ _ => ⟨a, b⟩⟩
    refine ⟨.tuple Rs, .tuple (by omega) fun i h h' => (hRs i h' h (by omega)).1, ?_⟩
    simp only [Share.er_tuple, Share.tuple.injEq]
    exact List.ext_getElem (by simp; omega) fun i h₁ h₂ => by
      simpa using (hRs i (by simpa using h₂) (by simp at h₁; omega) (by simpa using h₁)).2
  | .variant b alts, ℓ, ρ, h => by
    rw [Share.er_variant] at h
    rcases ResF.inv_variant h with rfl | ⟨n, xs, ρs, ha, rfl, hl, hs⟩
    · exact ⟨_, .keep, by rw [← Share.er_variant, Share.er_er]⟩
    · obtain ⟨σs, rfl, rfl⟩ : ∃ σs, alts = [(n, σs)] ∧ xs = σs.map Share.er := by
        rcases alts with _ | ⟨⟨n', σs⟩, _ | ⟨_, _⟩⟩ <;> simp at ha
        obtain ⟨rfl, rfl⟩ := ha
        exact ⟨σs, rfl, rfl⟩
      simp only [List.length_map] at hl
      obtain ⟨Rs, hR, hRs⟩ := exists_list (n := σs.length)
        (P := fun i R => ∀ (h₁ : i < σs.length) (h₂ : i < ρs.length),
          ResF f L D (σs[i], LocGeom.cfield ℓ n i) R ∧ ρs[i].er = R.er)
        fun i hi => by
          have hi' : i < ρs.length := by omega
          have hsi := hs i (by simpa using hi) hi'
          rw [List.getElem_map] at hsi
          obtain ⟨R, a, b⟩ := ResF.er_up σs[i] hsi
          exact ⟨R, fun _ _ => ⟨a, b⟩⟩
      refine ⟨.variant b [(n, Rs)], .con (by omega) fun i h h' => (hRs i h' h (by omega)).1, ?_⟩
      simp only [Share.er_variant, List.map_cons, List.map_nil, Share.variant.injEq, List.cons.injEq,
        Prod.mk.injEq, true_and, and_true]
      exact List.ext_getElem (by simp; omega) fun i h₁ h₂ => by
        simpa using (hRs i (by simpa using h₂) (by simp at h₁; omega) (by simpa using h₁)).2
  | .pin x X, ℓ, ρ, h => by
    rw [Share.er_pin] at h
    obtain ⟨ρ₀, rfl, h₀⟩ := ResF.inv_pin h
    obtain ⟨ρ', h', e⟩ := ResF.er_up X h₀
    exact ⟨_, .pin h', by simp [e]⟩
  | .ptr b σ, ℓ, ρ, h => by
    by_cases hp : ∃ y X, σ = .pin y X
    · obtain ⟨y, X, rfl⟩ := hp
      rw [Share.er_ptr_pin] at h
      rcases ResF.inv_ptr h with rfl | ⟨y', X', ℓ', ρ₀, e, hy, rfl, h₀⟩
      · exact ⟨_, .keep, by simp [Share.er_er]⟩
      · cases e
        obtain ⟨ρ', h', e'⟩ := ResF.er_up X h₀
        exact ⟨_, .ptr hy h', by simp [e']⟩
    · have hp' : ∀ y X, σ ≠ .pin y X := fun y X e => hp ⟨y, X, e⟩
      rw [Share.er_ptr hp'] at h
      exact ⟨ρ, h, rfl⟩
  | .val _, ℓ, ρ, h => ⟨ρ, by simpa using h, rfl⟩
  | .empty _, ℓ, ρ, h => ⟨ρ, by simpa using h, rfl⟩
  | .none _, ℓ, ρ, h => ⟨ρ, by simpa using h, rfl⟩
  | .nom .., ℓ, ρ, h => ⟨ρ, by simpa using h, rfl⟩
  | .fn .., ℓ, ρ, h => ⟨ρ, by simpa using h, rfl⟩
termination_by σ => σ
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (subst_vars; simp; omega)
    | (have := List.sizeOf_lt_of_mem (List.getElem_mem (l := σs) (by assumption)); simp; omega)
    | (subst_vars; have := List.sizeOf_lt_of_mem (List.getElem_mem (l := σs) (by assumption)); simp; omega)

/-- (COMM). -/
theorem ResF.comm {σ σ' ρ : Share CAtom K B} {ℓ : Loc} (he : σ.er = σ'.er)
    (h : ResF f L D (σ, ℓ) ρ) : ∃ ρ', ResF f L D (σ', ℓ) ρ' ∧ ρ.er = ρ'.er := by
  obtain ⟨ρ₁, h₁, e₁⟩ := ResF.er_down h
  have h₁' : ResF f L D (σ.er, ℓ) ρ₁ := h₁
  rw [he] at h₁'
  obtain ⟨ρ', h', e'⟩ := ResF.er_up σ' h₁'
  exact ⟨ρ', h', e₁.trans e'⟩

end Comm

section Same

variable {f : Bool} {L L' : Slot → (Share CAtom K B × Loc) → Prop} {D D' : Atom → Prop}

def req (c c' : (Share CAtom K B × Loc)) : Prop := c.2 = c'.2 ∧ c.1.er = c'.1.er

def unfF (f : Bool) (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop) (c R : (Share CAtom K B × Loc)) : Prop :=
  R.2 = c.2 ∧ ResF f L D c R.1

abbrev unfS (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop) := unfF false L D

def same (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop) (c c' : (Share CAtom K B × Loc)) : Prop :=
  ∃ R R', unfS L D c R ∧ unfS L D c' R' ∧ req R R'

theorem req_refl {c : (Share CAtom K B × Loc)} : req c c := ⟨rfl, rfl⟩
theorem req_symm {c c' : (Share CAtom K B × Loc)} (h : req c c') : req c' c := ⟨h.1.symm, h.2.symm⟩
theorem req_trans {c c' c'' : (Share CAtom K B × Loc)} (h : req c c') (h' : req c' c'') : req c c'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem unfF_refl {c : (Share CAtom K B × Loc)} : unfF f L D c c := ⟨rfl, .keep⟩

theorem unfF_mono (hL : ∀ t c, L t c → L' t c) (hD : ∀ a, D a → D' a) {c R : (Share CAtom K B × Loc)}
    (h : unfF f L D c R) : unfF f L' D' c R := ⟨h.1, h.2.mono hL hD⟩

theorem unfF_trans {c R₁ R₂ : (Share CAtom K B × Loc)} (h₁ : unfF f L D c R₁)
    (h₂ : unfF f L D R₁ R₂) : unfF f L D c R₂ := by
  obtain ⟨R₁, ℓ₁⟩ := R₁
  obtain ⟨e₁, h₁⟩ := h₁
  obtain ⟨e₂, h₂⟩ := h₂
  dsimp only at e₁ e₂ h₁ h₂
  subst e₁
  exact ⟨e₂, ResF.trans h₁ h₂⟩

theorem unfF_dia (hfun : ∀ t c₁ c₂, L t c₁ → L t c₂ → c₁ = c₂) {c R₁ R₂ : (Share CAtom K B × Loc)}
    (h₁ : unfF f L D c R₁) (h₂ : unfF f L D c R₂) :
    ∃ R, unfF f L D R₁ R ∧ unfF f L D R₂ R := by
  obtain ⟨R₁, ℓ₁⟩ := R₁
  obtain ⟨R₂, ℓ₂⟩ := R₂
  obtain ⟨e₁, h₁⟩ := h₁
  obtain ⟨e₂, h₂⟩ := h₂
  dsimp only at e₁ e₂ h₁ h₂
  subst e₁ e₂
  obtain ⟨R, a, b⟩ := ResF.dia hfun h₁ h₂
  exact ⟨(R, c.2), ⟨rfl, a⟩, ⟨rfl, b⟩⟩

/-- (COMM) on located codes. -/
theorem unfF_comm {R R' R₁ : (Share CAtom K B × Loc)} (hr : req R R') (hu : unfF f L D R R₁) :
    ∃ R₁', unfF f L D R' R₁' ∧ req R₁ R₁' := by
  obtain ⟨σ, ℓ⟩ := R
  obtain ⟨σ', ℓ'⟩ := R'
  obtain ⟨ρ, ℓ₁⟩ := R₁
  obtain ⟨el, ee⟩ := hr
  obtain ⟨e₁, h⟩ := hu
  dsimp only at el ee e₁ h
  subst el e₁
  obtain ⟨ρ', h', e'⟩ := ResF.comm ee h
  exact ⟨(ρ', _), ⟨rfl, h'⟩, ⟨rfl, e'⟩⟩

/-- (S1) -/
theorem same_refl {c : (Share CAtom K B × Loc)} : same L D c c := ⟨c, c, unfF_refl, unfF_refl, req_refl⟩

theorem same_symm {c c' : (Share CAtom K B × Loc)} (h : same L D c c') : same L D c' c :=
  let ⟨R, R', h₁, h₂, r⟩ := h
  ⟨R', R, h₂, h₁, req_symm r⟩

theorem same_trans (hfun : ∀ t c₁ c₂, L t c₁ → L t c₂ → c₁ = c₂) {c c' c'' : (Share CAtom K B × Loc)}
    (h : same L D c c') (h' : same L D c' c'') : same L D c c'' := by
  obtain ⟨R₁, R₁', h₁, h₁', r₁⟩ := h
  obtain ⟨R₂', R₂'', h₂', h₂'', r₂⟩ := h'
  obtain ⟨J, hJ₁, hJ₂⟩ := unfF_dia hfun h₁' h₂'
  obtain ⟨J₁, hJ₁', rJ₁⟩ := unfF_comm (req_symm r₁) hJ₁
  obtain ⟨J₂, hJ₂', rJ₂⟩ := unfF_comm r₂ hJ₂
  exact ⟨J₁, J₂, unfF_trans h₁ hJ₁', unfF_trans h₂'' hJ₂', req_trans (req_symm rJ₁) rJ₂⟩

/-- (S2) -/
theorem same_mono (hL : ∀ t c, L t c → L' t c) (hD : ∀ a, D a → D' a) {c c' : (Share CAtom K B × Loc)}
    (h : same L D c c') : same L' D' c c' :=
  let ⟨R, R', h₁, h₂, r⟩ := h
  ⟨R, R', unfF_mono hL hD h₁, unfF_mono hL hD h₂, r⟩

end Same

section Reads

inductive SubStep | fld (i : Nat) | pin | cfld (i : Nat) | deref | shw | content | cont

/-- `Sub D c π d c₀` (lodger (D3)). -/
inductive Sub (D : Atom → Prop) : (Share CAtom K B × Loc) → List SubStep → Finset Atom → (Share CAtom K B × Loc) → Prop
  | here {c : (Share CAtom K B × Loc)} : Sub D c [] ∅ c
  | fld {σs : List (Share CAtom K B)} {ℓ : Loc} {i : Nat} {π d c₀} (h : i < σs.length) :
      Sub D (σs[i], LocGeom.field ℓ i) π d c₀ → Sub D (.tuple σs, ℓ) (.fld i :: π) d c₀
  | pin {σ : Share CAtom K B} {y : Nat} {ℓ : Loc} {π d c₀} :
      Sub D (σ, ℓ) π d c₀ → Sub D (.pin y σ, ℓ) (.pin :: π) d c₀
  | cfld {σs : List (Share CAtom K B)} {b : B} {n : Nat} {ℓ : Loc} {i : Nat} {π d c₀} (h : i < σs.length) :
      Sub D (σs[i], LocGeom.cfield ℓ n i) π d c₀ → Sub D (.variant b [(n, σs)], ℓ) (.cfld i :: π) d c₀
  | deref {σ : Share CAtom K B} {b : B} {y : Nat} {ℓ ℓ' : Loc} {π d c₀} : LocGeom.addr ℓ' = y →
      Sub D (σ, ℓ') π d c₀ → Sub D (.ptr b (.pin y σ), ℓ) (.deref :: π) d c₀
  | shw {s : Slot} {X : Share CAtom K B} {ℓ : Loc} {π d c₀} :
      Sub D (X, ℓ) π d c₀ → Sub D (.life .show s X, ℓ) (.shw :: π) d c₀
  | content {C P κ : Share CAtom K B} {e : Slot} {ℓ : Loc} {π d c₀} : ¬ D e.atom →
      Sub D (C, ℓ) π d c₀ → Sub D (.life (.edit C P) e κ, ℓ) (.content :: π) (insert e.atom d) c₀
  | cont {C P κ : Share CAtom K B} {e : Slot} {ℓ : Loc} {π d c₀} : D e.atom →
      Sub D (κ, ℓ) π d c₀ → Sub D (.life (.edit C P) e κ, ℓ) (.cont :: π) d c₀

def Reads (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop) (q : (Share CAtom K B × Loc)) (d₀ : Finset Atom)
    (r : (Share CAtom K B × Loc)) : Prop :=
  ∃ W π, ResF true L D q W ∧ Sub D (W, q.2) π d₀ r

variable {L L' : Slot → (Share CAtom K B × Loc) → Prop} {D D' : Atom → Prop}

theorem Sub.mono (hD : ∀ a, D a → D' a) {c c₀ : (Share CAtom K B × Loc)} {π : List SubStep} {d : Finset Atom}
    (h : Sub D c π d c₀) (hd : ∀ a ∈ d, ¬ D' a) : Sub D' c π d c₀ := by
  induction h with
  | here => exact .here
  | fld hi _ ih => exact .fld hi (ih hd)
  | pin _ ih => exact .pin (ih hd)
  | cfld hi _ ih => exact .cfld hi (ih hd)
  | deref hy _ ih => exact .deref hy (ih hd)
  | shw _ ih => exact .shw (ih hd)
  | content _ _ ih =>
    exact .content (hd _ (Finset.mem_insert_self _ _)) (ih fun a ha => hd a (Finset.mem_insert_of_mem ha))
  | cont he _ ih => exact .cont (hD _ he) (ih hd)

/-- (S2), second half. -/
theorem Reads.mono (hL : ∀ t c, L t c → L' t c) (hD : ∀ a, D a → D' a) {q r : (Share CAtom K B × Loc)}
    {d₀ : Finset Atom} (hd : ∀ a ∈ d₀, ¬ D' a) (h : Reads L D q d₀ r) :
    Reads L' D' q d₀ r :=
  let ⟨W, π, hW, hs⟩ := h
  ⟨W, π, hW.mono hL hD, hs.mono hD hd⟩

end Reads

section Fin

variable {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

theorem fin_list {n : Nat} {Q : Nat → List Atom → Prop}
    (hQ : ∀ i Ds Ds', (∀ a, a ∈ Ds → a ∈ Ds') → Q i Ds → Q i Ds')
    (h : ∀ i, i < n → ∃ Ds, (∀ a ∈ Ds, D a) ∧ Q i Ds) : ∃ Ds, (∀ a ∈ Ds, D a) ∧ ∀ i, i < n → Q i Ds := by
  induction n with
  | zero => exact ⟨[], by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨Ds, hD, hq⟩ := ih fun i hi => h i (by omega)
    obtain ⟨Ds', hD', hq'⟩ := h n (by omega)
    refine ⟨Ds ++ Ds', fun a ha => ?_, fun i hi => ?_⟩
    · rcases List.mem_append.1 ha with ha | ha
      · exact hD a ha
      · exact hD' a ha
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hQ i Ds _ (fun a ha => List.mem_append_left _ ha) (hq i hi)
      · exact hQ i Ds' _ (fun a ha => List.mem_append_right _ ha) hq'

theorem resF_fin {f : Bool} {c : Share CAtom K B × Loc} {R : Share CAtom K B} (h : ResF f L D c R) :
    ∃ Ds : List Atom, (∀ a ∈ Ds, D a) ∧ ResF f L (· ∈ Ds) c R := by
  induction h with
  | keep => exact ⟨[], by simp, .keep⟩
  | @tuple σs ρs ℓ hl _ ih =>
    obtain ⟨Ds, hD, hq⟩ := fin_list (n := σs.length)
      (Q := fun i Ds => ∀ (h : i < σs.length) (h' : i < ρs.length),
        ResF f L (· ∈ Ds) (σs[i], LocGeom.field ℓ i) ρs[i])
      (fun i Ds Ds' hs hq h h' => (hq h h').mono (fun _ _ x => x) hs)
      (fun i hi => by
        obtain ⟨Ds, hD, hr⟩ := ih i hi (by omega)
        exact ⟨Ds, hD, fun _ _ => hr⟩)
    exact ⟨Ds, hD, .tuple hl fun i h h' => hq i h h h'⟩
  | @con σs ρs b n ℓ hl _ ih =>
    obtain ⟨Ds, hD, hq⟩ := fin_list (n := σs.length)
      (Q := fun i Ds => ∀ (h : i < σs.length) (h' : i < ρs.length),
        ResF f L (· ∈ Ds) (σs[i], LocGeom.cfield ℓ n i) ρs[i])
      (fun i Ds Ds' hs hq h h' => (hq h h').mono (fun _ _ x => x) hs)
      (fun i hi => by
        obtain ⟨Ds, hD, hr⟩ := ih i hi (by omega)
        exact ⟨Ds, hD, fun _ _ => hr⟩)
    exact ⟨Ds, hD, .con hl fun i h h' => hq i h h h'⟩
  | ptr hy _ ih => obtain ⟨Ds, hD, h⟩ := ih; exact ⟨Ds, hD, .ptr hy h⟩
  | pin _ ih => obtain ⟨Ds, hD, h⟩ := ih; exact ⟨Ds, hD, .pin h⟩
  | edit _ ih => obtain ⟨Ds, hD, h⟩ := ih; exact ⟨Ds, hD, .edit h⟩
  | @editD C P σ R_C R e ℓ hd _ _ ih ih' =>
    obtain ⟨Ds, hD, h⟩ := ih
    obtain ⟨Ds', hD', h'⟩ := ih'
    refine ⟨e.atom :: (Ds ++ Ds'), fun a ha => ?_, .editD (by simp)
      (h.mono (fun _ _ x => x) fun a ha => by simp [ha]) (h'.mono (fun _ _ x => x) fun a ha => by simp [ha])⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hd
    · rcases List.mem_append.1 ha with ha | ha
      · exact hD a ha
      · exact hD' a ha
  | @claim t P R₁ c' ℓ hd hc hl hL₁ hn _ ih =>
    obtain ⟨Ds, hD, h⟩ := ih
    refine ⟨t.atom :: Ds, fun a ha => ?_, .claim (by simp) hc hl hL₁ hn (h.mono (fun _ _ x => x) fun a ha => by
      simp [ha])⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hd
    · exact hD a ha
  | lend _ ih => obtain ⟨Ds, hD, h⟩ := ih; exact ⟨Ds, hD, .lend h⟩
  | rd hf _ ih => obtain ⟨Ds, hD, h⟩ := ih; exact ⟨Ds, hD, .rd hf h⟩

end Fin

end ResCore

end BorrowCheck.BL
