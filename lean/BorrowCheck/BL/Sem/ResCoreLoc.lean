module

public import BorrowCheck.BL.Sem.Mem
public import BorrowCheck.BL.Logic.World
public import BorrowCheck.BL.Spec.Order
public import BorrowCheck.BL.Sem.IslandsReal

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
  | .ex ats (.variant b alts) => .ex ats (.variant b (Share.erAlts alts))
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
@[simp] theorem Share.er_ex_variant {ats : List A} {b : B} {alts : List (Nat × List (Share A K B))} :
    (Share.ex ats (.variant b alts)).er = .ex ats (.variant b (alts.map fun p => (p.1, p.2.map Share.er))) := by
  simp [Share.er, Share.erAlts_eq]
theorem Share.er_ex_other {ats : List A} {σ : Share A K B} (h : ∀ b alts, σ ≠ .variant b alts) :
    (Share.ex ats σ).er = .ex ats σ := by
  cases σ <;> simp_all [Share.er]

theorem Share.er_inv_exVariant {X : Share A K B} {ats : List A} {b : B} {alts : List (Nat × List (Share A K B))}
    (hn : ∀ s Y, X ≠ .life .show s Y) (h : X.er = .ex ats (.variant b alts)) :
    ∃ alts', X = .ex ats (.variant b alts') ∧ alts'.map (fun p => (p.1, p.2.map Share.er)) = alts := by
  cases X with
  | ex bs Y =>
    cases Y with
    | variant b' alts' =>
      simp only [Share.er_ex_variant, Share.ex.injEq, Share.variant.injEq] at h
      exact ⟨alts', by rw [h.1, h.2.1], h.2.2⟩
    | _ => rw [Share.er_ex_other (by intro _ _ e; cases e)] at h; cases h
  | life π s Y =>
    cases π with
    | «show» => exact absurd rfl (hn s Y)
    | _ => simp at h
  | ptr b' σ =>
    cases σ with
    | pin x σ' => simp at h
    | _ => rw [Share.er_ptr (by intro x τ' e; cases e)] at h; cases h
  | _ => simp at h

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
  | .ex ats σ => by
    by_cases h : ∃ b alts, σ = .variant b alts
    · obtain ⟨b, alts, rfl⟩ := h
      simp only [Share.er_ex_variant, List.map_map, Share.ex.injEq, Share.variant.injEq, true_and]
      exact List.map_congr_left fun p hp => by
        simp only [Function.comp, List.map_map, Prod.mk.injEq, true_and]
        exact List.map_congr_left fun x hx => Share.er_er x
    · have h' : ∀ b alts, σ ≠ .variant b alts := fun b alts e => h ⟨b, alts, e⟩
      rw [Share.er_ex_other h', Share.er_ex_other h']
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
    | (rcases p with ⟨n, xs⟩
       have h₁ := List.sizeOf_lt_of_mem hp
       have h₂ := List.sizeOf_lt_of_mem hx
       subst_vars; simp at h₁ h₂ ⊢; omega)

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
  | ex {ats : List CAtom} {σs ρs : List (Share CAtom K B)} {b : B} {n : Nat} {ℓ : Loc} : ρs.length = σs.length →
      (∀ i (h : i < σs.length) (h' : i < ρs.length), ResF f L D (σs[i], LocGeom.cfield ℓ n i) ρs[i]) →
      ResF f L D (.ex ats (.variant b [(n, σs)]), ℓ) (.ex ats (.variant b [(n, ρs)]))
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
  | ex hl _ ih => exact .ex hl ih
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
  | ex => rfl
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

theorem ResF.inv_ex {ats : List CAtom} {σ : Share CAtom K B} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResF f L D (.ex ats σ, ℓ) R) :
    R = .ex ats σ ∨ ∃ b n σs ρs, σ = .variant b [(n, σs)] ∧ R = .ex ats (.variant b [(n, ρs)]) ∧
      ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length), ResF f L D (σs[i], LocGeom.cfield ℓ n i) ρs[i] := by
  cases h with
  | keep => exact .inl rfl
  | ex hl hs => exact .inr ⟨_, _, _, _, rfl, rfl, hl, hs⟩

theorem ResF.inv_exCon {ats : List CAtom} {σs : List (Share CAtom K B)} {b : B} {n : Nat} {ℓ : Loc}
    {R : Share CAtom K B} (h : ResF f L D (.ex ats (.variant b [(n, σs)]), ℓ) R) :
    ∃ ρs, R = .ex ats (.variant b [(n, ρs)]) ∧ ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length), ResF f L D (σs[i], LocGeom.cfield ℓ n i) ρs[i] := by
  cases h with
  | keep => exact ⟨σs, rfl, rfl, fun _ _ _ => .keep⟩
  | ex hl hs => exact ⟨_, rfl, hl, hs⟩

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

theorem ResF.isNone_true {σ : Share CAtom K B} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResF f L D (σ, ℓ) R) (hσ : σ.isNone = true) : R.isNone = true := by
  cases σ with
  | none L₀ => rw [ResF.inv_noneLeaf h]; rfl
  | _ => simp [Share.isNone] at hσ

theorem ResF.isNone_false {σ : Share CAtom K B} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResF f L D (σ, ℓ) R) (hR : R.isNone = false) : σ.isNone = false := by
  cases hσ : σ.isNone
  · rfl
  · rw [ResF.isNone_true h hσ] at hR; cases hR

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
  | ex hl _ ih =>
    obtain ⟨ρs, rfl, hl', hs⟩ := ResF.inv_exCon h₂
    exact .ex (hl'.trans hl) fun i h h' => ih i h (by omega) (hs i (by omega) h')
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
  | @ex ats σs ρs b n ℓ hl _ ih =>
    obtain ⟨ρs₂, rfl, hl₂, hs₂⟩ := ResF.inv_exCon h₂
    obtain ⟨Rs, hR, hRs⟩ := exists_list (n := σs.length)
      (P := fun i R => ∀ (h₁ : i < ρs.length) (h₂ : i < ρs₂.length),
        ResF f L D (ρs[i], LocGeom.cfield ℓ n i) R ∧
          ResF f L D (ρs₂[i], LocGeom.cfield ℓ n i) R)
      fun i hi => by
        obtain ⟨R, a, b⟩ := ih i hi (by omega) (hs₂ i hi (by omega))
        exact ⟨R, fun _ _ => ⟨a, b⟩⟩
    exact ⟨.ex ats (.variant b [(n, Rs)]), .ex (by omega) fun i h h' => (hRs i h' h (by omega)).1,
      .ex (by omega) fun i h h' => (hRs i h' (by omega) h).2⟩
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
  | @ex ats σs ρs b n ℓ hl _ ih =>
    obtain ⟨Rs, hR, hRs⟩ := exists_list (n := σs.length)
      (P := fun i R => ∀ (h₁ : i < σs.length) (h₂ : i < ρs.length),
        ResF f L D (σs[i].er, LocGeom.cfield ℓ n i) R ∧ ρs[i].er = R.er)
      fun i hi => by
        obtain ⟨R, a, b⟩ := ih i hi (by omega)
        exact ⟨R, fun _ _ => ⟨a, b⟩⟩
    refine ⟨.ex ats (.variant b [(n, Rs)]), ?_, ?_⟩
    · dsimp only; rw [Share.er_ex_variant]
      simp only [List.map_cons, List.map_nil]
      exact .ex (by simp; omega) fun i h h' => by
        simpa using (hRs i h' (by simpa using h) (by simp at h; omega)).1
    · simp only [Share.er_ex_variant, List.map_cons, List.map_nil, Share.ex.injEq, Share.variant.injEq,
        List.cons.injEq, Prod.mk.injEq, true_and, and_true]
      exact List.ext_getElem (by simp; omega) fun i h₁ h₂ => by
        simpa using (hRs i (by simpa using h₂) (by simp at h₁; omega) (by simpa using h₁)).2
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
  | .ex ats X, ℓ, ρ, h => by
    by_cases hv : ∃ b alts, X = .variant b alts
    · obtain ⟨b, alts, rfl⟩ := hv
      rw [Share.er_ex_variant] at h
      rcases ResF.inv_ex h with rfl | ⟨b', n, xs, ρs, ha, rfl, hl, hs⟩
      · exact ⟨_, .keep, by rw [← Share.er_ex_variant, Share.er_er]⟩
      · simp only [Share.variant.injEq] at ha
        obtain ⟨rfl, ha⟩ := ha
        obtain ⟨σs, rfl, rfl⟩ : ∃ σs, alts = [(n, σs)] ∧ xs = σs.map Share.er := by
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
        refine ⟨.ex ats (.variant b [(n, Rs)]), .ex (by omega) fun i h h' => (hRs i h' h (by omega)).1, ?_⟩
        simp only [Share.er_ex_variant, List.map_cons, List.map_nil, Share.ex.injEq, Share.variant.injEq,
          List.cons.injEq, Prod.mk.injEq, true_and, and_true]
        exact List.ext_getElem (by simp; omega) fun i h₁ h₂ => by
          simpa using (hRs i (by simpa using h₂) (by simp at h₁; omega) (by simpa using h₁)).2
    · have hv' : ∀ b alts, X ≠ .variant b alts := fun b alts e => hv ⟨b, alts, e⟩
      rw [Share.er_ex_other hv'] at h
      exact ⟨ρ, h, rfl⟩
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
  | @ex ats σs ρs b n ℓ hl _ ih =>
    obtain ⟨Ds, hD, hq⟩ := fin_list (n := σs.length)
      (Q := fun i Ds => ∀ (h : i < σs.length) (h' : i < ρs.length),
        ResF f L (· ∈ Ds) (σs[i], LocGeom.cfield ℓ n i) ρs[i])
      (fun i Ds Ds' hs hq h h' => (hq h h').mono (fun _ _ x => x) hs)
      (fun i hi => by
        obtain ⟨Ds, hD, hr⟩ := ih i hi (by omega)
        exact ⟨Ds, hD, fun _ _ => hr⟩)
    exact ⟨Ds, hD, .ex hl fun i h h' => hq i h h h'⟩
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

section Atoms

variable {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

/-- Every atom appearing in an unfolded share comes either from the original share or from a dead logged entry. -/
theorem ResF.atomsL_sub {P : CAtom → Prop} {c : Share CAtom K B × Loc} {R : Share CAtom K B}
    (h : ResF f L D c R)
    (hc : ∀ s ∈ c.1.atomsL, P s)
    (hL : ∀ t c', D t.atom → L t c' → ∀ s ∈ c'.1.atomsL, P s) :
    ∀ s ∈ R.atomsL, P s := by
  revert hc
  induction h with
  | keep => intro hc; exact hc
  | @tuple σs ρs ℓ hl _ ih =>
    intro hc s hs
    simp only [Share.atomsL, Share.atomsLs_eq, List.mem_flatMap] at hs
    obtain ⟨ρ, hρ, hs⟩ := hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hρ
    exact ih i (by omega) hi
      (fun x hx => hc x (by simp only [Share.atomsL, Share.atomsLs_eq, List.mem_flatMap]; exact ⟨_, List.getElem_mem _, hx⟩))
      s hs
  | @con σs ρs b n ℓ hl _ ih =>
    intro hc s hs
    simp only [Share.atomsL, Share.atomsLAlts_eq, List.mem_flatMap, List.mem_singleton] at hs
    obtain ⟨p, hp, ρ, hρ, hs⟩ := hs
    subst hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hρ
    have hi' : i < σs.length := by simpa [hl] using hi
    exact ih i hi' hi
      (fun x hx => hc x (by
        simp only [Share.atomsL, Share.atomsLAlts_eq, List.mem_flatMap, List.mem_singleton]
        exact ⟨(n, σs), rfl, _, List.getElem_mem _, hx⟩))
      s hs
  | ptr _ _ ih =>
    intro hc; exact ih (by simpa [Share.atomsL] using hc)
  | pin _ ih =>
    intro hc; exact ih (by simpa [Share.atomsL] using hc)
  | @ex ats σs ρs b n ℓ hl _ ih =>
    intro hc s hs
    simp only [Share.atomsL, Share.atomsLAlts_eq, List.mem_append, List.mem_flatMap, List.mem_singleton] at hs
    rcases hs with hs | ⟨p, hp, ρ, hρ, hs⟩
    · exact hc s (by simp only [Share.atomsL, List.mem_append]; exact .inl hs)
    · subst hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hρ
      have hi' : i < σs.length := by simpa [hl] using hi
      exact ih i hi' hi
        (fun x hx => hc x (by
          simp only [Share.atomsL, Share.atomsLAlts_eq, List.mem_append, List.mem_flatMap, List.mem_singleton]
          exact .inr ⟨(n, σs), rfl, _, List.getElem_mem _, hx⟩))
        s hs
  | edit _ ih =>
    intro hc s hs
    simp only [Share.atomsL, Access.atomsL, List.mem_cons, List.mem_append] at hc hs
    rcases hs with rfl | (hs | hs) | hs
    · exact hc _ (.inl rfl)
    · exact ih (fun x hx => hc x (.inr (.inl (.inl hx)))) s hs
    · exact hc _ (.inr (.inl (.inr hs)))
    · exact hc _ (.inr (.inr hs))
  | editD _ _ _ ihC ihσ =>
    intro hc s hs
    simp only [Share.atomsL, Access.atomsL, List.mem_cons, List.mem_append] at hc hs
    rcases hs with rfl | (hs | hs) | hs
    · exact hc _ (.inl rfl)
    · exact ihC (fun x hx => hc x (.inr (.inl (.inl hx)))) s hs
    · exact hc _ (.inr (.inl (.inr hs)))
    · exact ihσ (fun x hx => hc x (.inr (.inr hx))) s hs
  | claim hd hlt _ _ _ _ ih =>
    intro _
    exact ih (hL _ _ hd hlt)
  | lend _ ih =>
    intro hc s hs
    simp only [Share.atomsL, Access.atomsL, List.nil_append, List.mem_cons] at hc hs
    rcases hs with rfl | hs
    · exact hc _ (.inl rfl)
    · exact ih (fun x hx => hc x (.inr hx)) s hs
  | rd _ _ ih =>
    intro hc s hs
    simp only [Share.atomsL, Access.atomsL, List.append_nil, List.mem_cons] at hc hs
    rcases hs with rfl | hs
    · exact hc _ (.inl rfl)
    · exact ih (fun x hx => hc x (.inr hx)) s hs

end Atoms

section UnfMax

open Classical in
mutual
/-- Finite-fuel maximal unfolding of `(σ, ℓ)` through a functional log `lookup` and dead predicate `D`. -/
def unfMax (f : Bool) (lookup : Slot → Option (Share CAtom K B × Loc)) (D : Atom → Bool) :
    Nat → Share CAtom K B → Loc → Share CAtom K B
  | _, .val k, _ => .val k
  | _, .empty L₀, _ => .empty L₀
  | _, .none L₀, _ => .none L₀
  | _, .nom b k ats σs, _ => .nom b k ats σs
  | _, .fn n ats b, _ => .fn n ats b
  | fuel, .tuple σs, ℓ => .tuple (unfMaxs f lookup D fuel σs (LocGeom.field ℓ) 0)
  | fuel, .variant b alts, ℓ =>
    match alts with
    | [(n, σs)] => .variant b [(n, unfMaxs f lookup D fuel σs (LocGeom.cfield ℓ n) 0)]
    | _ => .variant b alts
  | fuel, .ptr b σ, _ =>
    match σ with
    | .pin y X =>
      if h : ∃ ℓ' : Loc, LocGeom.addr ℓ' = y then
        .ptr b (.pin y (unfMax f lookup D fuel X (Classical.choose h)))
      else .ptr b (.pin y X)
    | _ => .ptr b σ
  | fuel, .pin y σ, ℓ => .pin y (unfMax f lookup D fuel σ ℓ)
  | fuel, .ex ats σ, ℓ =>
    match σ with
    | .variant b [(n, σs)] => .ex ats (.variant b [(n, unfMaxs f lookup D fuel σs (LocGeom.cfield ℓ n) 0)])
    | _ => .ex ats σ
  | fuel, .life π e σ, ℓ =>
    match π with
    | .edit C P =>
      if D e.atom then .life (.edit (unfMax f lookup D fuel C ℓ) P) e (unfMax f lookup D fuel σ ℓ)
      else .life (.edit (unfMax f lookup D fuel C ℓ) P) e σ
    | .show => .life .show e (unfMax f lookup D fuel σ ℓ)
    | .read ρ =>
      match σ with
      | .none L₀ =>
        if f then .life (.read (unfMax f lookup D fuel ρ ℓ)) e (.none L₀)
        else .life (.read ρ) e (.none L₀)
      | _ => .life (.read ρ) e σ
    | .none =>
      match fuel with
      | 0 => .life .none e σ
      | fuel' + 1 =>
        match lookup e with
        | some c' =>
          if D e.atom = true ∧ c'.2 = ℓ ∧ c'.1.layout = σ.layout ∧ c'.1.isNone = false then
            unfMax f lookup D fuel' c'.1 c'.2
          else .life .none e σ
        | none => .life .none e σ
termination_by fuel σ _ => (fuel, 2 * σ.size)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp only [Share.size, Access.size, Share.altsSize]; omega)

def unfMaxs (f : Bool) (lookup : Slot → Option (Share CAtom K B × Loc)) (D : Atom → Bool) :
    Nat → List (Share CAtom K B) → (Nat → Loc) → Nat → List (Share CAtom K B)
  | _, [], _, _ => []
  | fuel, σ :: σs, g, k => unfMax f lookup D fuel σ (g k) :: unfMaxs f lookup D fuel σs g (k + 1)
termination_by fuel σs _ _ => (fuel, 2 * Share.sizes σs + 1)
decreasing_by
  all_goals apply Prod.Lex.right
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega
end

theorem unfMaxs_length {f : Bool} {lookup : Slot → Option (Share CAtom K B × Loc)} {D : Atom → Bool}
    {fuel : Nat} : ∀ (σs : List (Share CAtom K B)) (g : Nat → Loc) (k : Nat),
      (unfMaxs f lookup D fuel σs g k).length = σs.length
  | [], _, _ => by rw [unfMaxs]
  | σ :: σs, g, k => by
    rw [unfMaxs, List.length_cons, List.length_cons, unfMaxs_length σs g (k + 1)]

theorem unfMaxs_getElem {f : Bool} {lookup : Slot → Option (Share CAtom K B × Loc)} {D : Atom → Bool}
    {fuel : Nat} : ∀ (σs : List (Share CAtom K B)) (g : Nat → Loc) (k i : Nat) (hi : i < σs.length),
      (unfMaxs f lookup D fuel σs g k)[i]'(by rw [unfMaxs_length]; exact hi) =
        unfMax f lookup D fuel σs[i] (g (k + i))
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | σ :: σs, g, k, 0, _ => by simp [unfMaxs]
  | σ :: σs, g, k, i + 1, hi => by
    have hi' : i < σs.length := by simpa using hi
    simp only [unfMaxs, List.getElem_cons_succ]
    rw [unfMaxs_getElem σs g (k + 1) i hi', show k + 1 + i = k + (i + 1) by omega]

theorem resF_unfMax {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
    {lookup : Slot → Option (Share CAtom K B × Loc)} {D_b : Atom → Bool}
    (hL : ∀ t c', lookup t = some c' → L t c')
    (hD : ∀ a, D_b a = true → D a) :
    ∀ (fuel : Nat) (σ : Share CAtom K B) (ℓ : Loc),
      ResF f L D (σ, ℓ) (unfMax f lookup D_b fuel σ ℓ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro σ
    induction hn : σ.size using Nat.strong_induction_on generalizing σ with
    | _ m ih =>
    subst hn
    intro ℓ
    cases σ with
    | tuple σs =>
      rw [unfMax]
      refine .tuple (unfMaxs_length σs _ 0) fun i h _ => ?_
      rw [unfMaxs_getElem σs _ 0 i h, Nat.zero_add]
      exact ih _ (Share.size_lt_of_mem (List.getElem_mem h)) _ rfl _
    | variant b alts =>
      rw [unfMax.eq_def]
      cases alts with
      | nil => exact .keep
      | cons p rest =>
        cases rest with
        | nil =>
          rcases p with ⟨n, σs⟩
          refine .con (unfMaxs_length σs _ 0) fun i h _ => ?_
          rw [unfMaxs_getElem σs _ 0 i h, Nat.zero_add]
          exact ih _ (Share.size_lt_of_mem_variant (List.mem_singleton_self _) (List.getElem_mem h)) _ rfl _
        | cons _ _ => exact .keep
    | ptr b σ' =>
      rw [unfMax.eq_def]
      cases σ' with
      | pin y X =>
        dsimp only
        split_ifs with h
        · exact .ptr (Classical.choose_spec h)
            (ih X.size (by simp only [Share.size]; omega) X rfl _)
        · exact .keep
      | _ => exact .keep
    | pin y σ' =>
      rw [unfMax]
      exact .pin (ih σ'.size (by simp only [Share.size]; omega) σ' rfl ℓ)
    | ex ats σ' =>
      rw [unfMax.eq_def]
      cases σ' with
      | variant b alts =>
        cases alts with
        | nil => exact .keep
        | cons p rest =>
          cases rest with
          | nil =>
            rcases p with ⟨n, σs⟩
            refine .ex (unfMaxs_length σs _ 0) fun i h _ => ?_
            rw [unfMaxs_getElem σs _ 0 i h, Nat.zero_add]
            have hlt : σs[i].size < (Share.variant b [(n, σs)]).size :=
              Share.size_lt_of_mem_variant (List.mem_singleton_self _) (List.getElem_mem h)
            exact ih _ (by simp only [Share.size] at hlt ⊢; omega) _ rfl _
          | cons _ _ => exact .keep
      | _ => exact .keep
    | life π e σ' =>
      rw [unfMax.eq_def]
      cases π with
      | edit C P =>
        dsimp only
        have hC := ih C.size (by simp only [Share.size, Access.size]; omega) C rfl ℓ
        have hσ := ih σ'.size (by simp only [Share.size, Access.size]; omega) σ' rfl ℓ
        split_ifs with hd
        · exact .editD (hD _ hd) hC hσ
        · exact .edit hC
      | «show» =>
        exact .lend (ih σ'.size (by simp only [Share.size, Access.size]; omega) σ' rfl ℓ)
      | read ρ =>
        dsimp only
        cases σ' with
        | none L₀ =>
          dsimp only
          split_ifs with hf
          · exact .rd hf (ih ρ.size (by simp only [Share.size, Access.size]; omega) ρ rfl ℓ)
          · exact .keep
        | _ => exact .keep
      | none => exact .keep
    | val _ | empty _ | none _ | nom _ _ _ _ | fn _ _ _ => rw [unfMax]; exact .keep
  | succ fuel' ihFuel =>
    intro σ
    induction hn : σ.size using Nat.strong_induction_on generalizing σ with
    | _ m ih =>
    subst hn
    intro ℓ
    cases σ with
    | tuple σs =>
      rw [unfMax]
      refine .tuple (unfMaxs_length σs _ 0) fun i h _ => ?_
      rw [unfMaxs_getElem σs _ 0 i h, Nat.zero_add]
      exact ih _ (Share.size_lt_of_mem (List.getElem_mem h)) _ rfl _
    | variant b alts =>
      rw [unfMax.eq_def]
      cases alts with
      | nil => exact .keep
      | cons p rest =>
        cases rest with
        | nil =>
          rcases p with ⟨n, σs⟩
          refine .con (unfMaxs_length σs _ 0) fun i h _ => ?_
          rw [unfMaxs_getElem σs _ 0 i h, Nat.zero_add]
          exact ih _ (Share.size_lt_of_mem_variant (List.mem_singleton_self _) (List.getElem_mem h)) _ rfl _
        | cons _ _ => exact .keep
    | ptr b σ' =>
      rw [unfMax.eq_def]
      cases σ' with
      | pin y X =>
        dsimp only
        split_ifs with h
        · exact .ptr (Classical.choose_spec h)
            (ih X.size (by simp only [Share.size]; omega) X rfl _)
        · exact .keep
      | _ => exact .keep
    | pin y σ' =>
      rw [unfMax]
      exact .pin (ih σ'.size (by simp only [Share.size]; omega) σ' rfl ℓ)
    | ex ats σ' =>
      rw [unfMax.eq_def]
      cases σ' with
      | variant b alts =>
        cases alts with
        | nil => exact .keep
        | cons p rest =>
          cases rest with
          | nil =>
            rcases p with ⟨n, σs⟩
            refine .ex (unfMaxs_length σs _ 0) fun i h _ => ?_
            rw [unfMaxs_getElem σs _ 0 i h, Nat.zero_add]
            have hlt : σs[i].size < (Share.variant b [(n, σs)]).size :=
              Share.size_lt_of_mem_variant (List.mem_singleton_self _) (List.getElem_mem h)
            exact ih _ (by simp only [Share.size] at hlt ⊢; omega) _ rfl _
          | cons _ _ => exact .keep
      | _ => exact .keep
    | life π e σ' =>
      rw [unfMax.eq_def]
      cases π with
      | edit C P =>
        dsimp only
        have hC := ih C.size (by simp only [Share.size, Access.size]; omega) C rfl ℓ
        have hσ := ih σ'.size (by simp only [Share.size, Access.size]; omega) σ' rfl ℓ
        split_ifs with hd
        · exact .editD (hD _ hd) hC hσ
        · exact .edit hC
      | «show» =>
        exact .lend (ih σ'.size (by simp only [Share.size, Access.size]; omega) σ' rfl ℓ)
      | read ρ =>
        dsimp only
        cases σ' with
        | none L₀ =>
          dsimp only
          split_ifs with hf
          · exact .rd hf (ih ρ.size (by simp only [Share.size, Access.size]; omega) ρ rfl ℓ)
          · exact .keep
        | _ => exact .keep
      | none =>
        dsimp only
        cases hlook : lookup e with
        | none => exact .keep
        | some c' =>
          dsimp only
          split_ifs with hc
          · obtain ⟨hd, hl, hlay, hnn⟩ := hc
            have h1 := ihFuel c'.1 c'.2
            have hlay' : (unfMax f lookup D_b fuel' c'.1 c'.2).layout = σ'.layout :=
              (ResF.layout h1).symm.trans hlay
            have hnn' : (unfMax f lookup D_b fuel' c'.1 c'.2).isNone = false := by
              cases h0 : (unfMax f lookup D_b fuel' c'.1 c'.2).isNone
              · rfl
              · rw [ResF.none_inv h1 h0] at hnn; cases hnn
            exact .claim (hD _ hd) (hL _ _ hlook) hl hlay' hnn' h1
          · exact .keep
    | val _ | empty _ | none _ | nom _ _ _ _ | fn _ _ _ => rw [unfMax]; exact .keep

private theorem exists_fuel_list {n : Nat} {P : Nat → Nat → Prop}
    (h : ∀ i, i < n → ∃ k, ∀ fuel ≥ k, P i fuel) :
    ∃ K, ∀ fuel ≥ K, ∀ i, i < n → P i fuel := by
  induction n with
  | zero => exact ⟨0, fun _ _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨K₁, hK₁⟩ := ih fun i hi => h i (by omega)
    obtain ⟨K₂, hK₂⟩ := h n (by omega)
    refine ⟨max K₁ K₂, fun fuel hf i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact hK₁ fuel (by omega) i hi
    · exact hK₂ fuel (by omega)

/-- Every `ResF` unfolding is dominated by `unfMax` once the fuel exceeds its claim depth. -/
theorem ResF.exists_fuel_to_unfMax {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
    {lookup : Slot → Option (Share CAtom K B × Loc)} {D_b : Atom → Bool}
    (hL : ∀ t c', L t c' ↔ lookup t = some c')
    (hD : ∀ a, D a ↔ D_b a = true)
    {c : Share CAtom K B × Loc} {R : Share CAtom K B}
    (h : ResF f L D c R) :
    ∃ n : Nat, ∀ fuel ≥ n, ResF f L D (R, c.2) (unfMax f lookup D_b fuel c.1 c.2) := by
  induction h with
  | keep =>
    exact ⟨0, fun fuel _ => resF_unfMax (f := f) (fun t c' h => (hL t c').2 h) (fun a h => (hD a).2 h) fuel _ _⟩
  | @tuple σs ρs ℓ hl _ ih =>
    obtain ⟨K, hK⟩ := exists_fuel_list (n := σs.length)
      (P := fun i fuel => ∀ (h₁ : i < σs.length) (h₂ : i < ρs.length),
        ResF f L D (ρs[i], LocGeom.field ℓ i) (unfMax f lookup D_b fuel σs[i] (LocGeom.field ℓ i)))
      (fun i hi => by
        obtain ⟨k, hk⟩ := ih i hi (by omega)
        exact ⟨k, fun fuel hf _ _ => hk fuel hf⟩)
    refine ⟨K, fun fuel hf => ?_⟩
    rw [unfMax]
    refine .tuple (by rw [unfMaxs_length, hl]) fun i h₁ _ => ?_
    rw [unfMaxs_getElem σs _ 0 i (by omega), Nat.zero_add]
    exact hK fuel hf i (by omega) (by omega) h₁
  | @con σs ρs b n ℓ hl _ ih =>
    obtain ⟨K, hK⟩ := exists_fuel_list (n := σs.length)
      (P := fun i fuel => ∀ (h₁ : i < σs.length) (h₂ : i < ρs.length),
        ResF f L D (ρs[i], LocGeom.cfield ℓ n i) (unfMax f lookup D_b fuel σs[i] (LocGeom.cfield ℓ n i)))
      (fun i hi => by
        obtain ⟨k, hk⟩ := ih i hi (by omega)
        exact ⟨k, fun fuel hf _ _ => hk fuel hf⟩)
    refine ⟨K, fun fuel hf => ?_⟩
    rw [unfMax]
    refine .con (by rw [unfMaxs_length, hl]) fun i h₁ _ => ?_
    rw [unfMaxs_getElem σs _ 0 i (by omega), Nat.zero_add]
    exact hK fuel hf i (by omega) (by omega) h₁
  | @ptr σ R b y ℓ ℓ' hy _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n, fun fuel hf => ?_⟩
    rw [unfMax]
    dsimp only
    have hex : ∃ ℓ₀ : Loc, LocGeom.addr ℓ₀ = y := ⟨ℓ', hy⟩
    rw [dite_eq_left hex]
    have heq : Classical.choose hex = ℓ' := LocGeom.addr_inj ((Classical.choose_spec hex).trans hy.symm)
    rw [heq]
    exact .ptr hy (hn fuel hf)
  | pin _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, fun fuel hf => by rw [unfMax]; exact .pin (hn fuel hf)⟩
  | @ex ats σs ρs b n ℓ hl _ ih =>
    obtain ⟨K, hK⟩ := exists_fuel_list (n := σs.length)
      (P := fun i fuel => ∀ (h₁ : i < σs.length) (h₂ : i < ρs.length),
        ResF f L D (ρs[i], LocGeom.cfield ℓ n i) (unfMax f lookup D_b fuel σs[i] (LocGeom.cfield ℓ n i)))
      (fun i hi => by
        obtain ⟨k, hk⟩ := ih i hi (by omega)
        exact ⟨k, fun fuel hf _ _ => hk fuel hf⟩)
    refine ⟨K, fun fuel hf => ?_⟩
    rw [unfMax]
    refine .ex (by rw [unfMaxs_length, hl]) fun i h₁ _ => ?_
    rw [unfMaxs_getElem σs _ 0 i (by omega), Nat.zero_add]
    exact hK fuel hf i (by omega) (by omega) h₁
  | @edit C P σ R_C e ℓ _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n, fun fuel hf => ?_⟩
    rw [unfMax]
    dsimp only
    split_ifs with hd
    · exact .editD ((hD _).2 hd) (hn fuel hf)
        (resF_unfMax (f := f) (fun t c' h => (hL t c').2 h) (fun a h => (hD a).2 h) fuel σ ℓ)
    · exact .edit (hn fuel hf)
  | @editD C P σ R_C R e ℓ hd _ _ ihC ihσ =>
    obtain ⟨n₁, h₁⟩ := ihC
    obtain ⟨n₂, h₂⟩ := ihσ
    refine ⟨max n₁ n₂, fun fuel hf => ?_⟩
    rw [unfMax]
    dsimp only
    rw [ite_eq_left ((hD _).1 hd)]
    exact .editD hd (h₁ fuel (by omega)) (h₂ fuel (by omega))
  | @claim t P R₁ c' ℓ hd hc hl hL₁ hn h' ih =>
    obtain ⟨n, hnf⟩ := ih
    refine ⟨n + 1, fun fuel hf => ?_⟩
    cases fuel with
    | zero => omega
    | succ fuel' =>
      rw [unfMax]
      dsimp only
      rw [(hL _ _).1 hc]
      dsimp only
      have hcond : D_b t.atom = true ∧ c'.2 = ℓ ∧ c'.1.layout = P.layout ∧ c'.1.isNone = false :=
        ⟨(hD _).1 hd, hl, (ResF.layout h').trans hL₁, ResF.isNone_false h' hn⟩
      rw [ite_eq_left hcond]
      have hres := hnf fuel' (by omega)
      simpa [hl] using hres
  | lend _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, fun fuel hf => by rw [unfMax]; exact .lend (hn fuel hf)⟩
  | rd hf' _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n, fun fuel hf => ?_⟩
    subst hf'
    rw [unfMax]
    dsimp only
    rw [ite_eq_left rfl]
    exact .rd rfl (hn fuel hf)

end UnfMax

section ReadyAssembly

variable [LeafLe World K]

/-- Structural shape of concrete shares produced by `rawI` at dead set `D`:
    single-alternative variants, pinned pointers (at a valid location address),
    readers only over `none`, and live owner-edits only over `none` or a loan. -/
inductive ResShape (D : Atom → Prop) : Share CAtom K B → Prop
  | val (k : K) : ResShape D (.val k)
  | empty (L : Layout B) : ResShape D (.empty L)
  | none (L : Layout B) : ResShape D (.none L)
  | fn (n : FnNode K) (ats : List CAtom) (b : B) : ResShape D (.fn n ats b)
  | nom (b : B) (k : K) (ats : List CAtom) (σs : List (Share CAtom K B)) : ResShape D (.nom b k ats σs)
  | tuple {σs : List (Share CAtom K B)} : (∀ σ ∈ σs, ResShape D σ) → ResShape D (.tuple σs)
  | variant0 (b : B) : ResShape D (.variant b [])
  | con {b : B} {n : Nat} {σs : List (Share CAtom K B)} :
      (∀ σ ∈ σs, ResShape D σ) → ResShape D (.variant b [(n, σs)])
  | ptr {b : B} {y : Nat} {σ : Share CAtom K B} {ℓ' : Loc} :
      LocGeom.addr ℓ' = y → ResShape D σ → ResShape D (.ptr b (.pin y σ))
  | pin {y : Nat} {σ : Share CAtom K B} : ResShape D σ → ResShape D (.pin y σ)
  | ex {ats : List CAtom} {b : B} {n : Nat} {σs : List (Share CAtom K B)} :
      (∀ σ ∈ σs, ResShape D σ) → ResShape D (.ex ats (.variant b [(n, σs)]))
  | claim (t : Slot) (P : Share CAtom K B) : ResShape D (.life .none t P)
  | «show» (s : Slot) (X : Share CAtom K B) : ResShape D (.life .show s X)
  | read (T : Share CAtom K B) (a : Slot) (L₀ : Layout B) : ResShape D (.life (.read T) a (.none L₀))
  | editNone (C P : Share CAtom K B) (e : Slot) (L₀ : Layout B) : ResShape D (.life (.edit C P) e (.none L₀))
  | editLoan (C P : Share CAtom K B) (e t : Slot) (U : Share CAtom K B) :
      ResShape D (.life (.edit C P) e (.life .none t U))
  | editDead {C P κ : Share CAtom K B} {e : Slot} :
      D e.atom → ResShape D κ → ResShape D (.life (.edit C P) e κ)

theorem ResShape.mono {D D' : Atom → Prop} (hD : ∀ a, D a → D' a) {σ : Share CAtom K B}
    (h : ResShape (Loc := Loc) D σ) : ResShape (Loc := Loc) D' σ := by
  induction h with
  | val k => exact .val k
  | empty L => exact .empty L
  | none L => exact .none L
  | fn n ats b => exact .fn n ats b
  | nom b k ats σs => exact .nom b k ats σs
  | tuple _ ih => exact .tuple fun τ hτ => ih τ hτ
  | variant0 b => exact .variant0 b
  | con _ ih => exact .con fun τ hτ => ih τ hτ
  | ptr hy _ ih => exact .ptr hy ih
  | pin _ ih => exact .pin ih
  | ex _ ih => exact .ex fun τ hτ => ih τ hτ
  | claim t P => exact .claim t P
  | «show» s X => exact .show s X
  | read T a L₀ => exact .read T a L₀
  | editNone C P e L₀ => exact .editNone C P e L₀
  | editLoan C P e t U => exact .editLoan C P e t U
  | editDead hd _ ih => exact .editDead (hD _ hd) ih

/-- `ResF` preserves `ResShape D` when every dead logged entry has `ResShape D`. -/
theorem ResShape.resF {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
    {c : Share CAtom K B × Loc} {R : Share CAtom K B}
    (h : ResF f L D c R)
    (hc : ResShape (Loc := Loc) D c.1)
    (hL : ∀ t c', D t.atom → L t c' → ResShape (Loc := Loc) D c'.1) :
    ResShape (Loc := Loc) D R := by
  revert hc
  induction h with
  | keep => intro hc; exact hc
  | @tuple σs ρs ℓ hl _ ih =>
    intro hc
    cases hc with
    | tuple hσs =>
      refine .tuple fun ρ hρ => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hρ
      exact ih i (by omega) hi (hσs _ (List.getElem_mem _))
  | @con σs ρs b n ℓ hl _ ih =>
    intro hc
    cases hc with
    | con hσs =>
      refine .con fun ρ hρ => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hρ
      have hi' : i < σs.length := by simpa [hl] using hi
      exact ih i hi' hi (hσs _ (List.getElem_mem hi'))
  | ptr hy _ ih =>
    intro hc
    cases hc with
    | ptr _ hσ => exact .ptr hy (ih hσ)
  | pin _ ih =>
    intro hc
    cases hc with
    | pin hσ => exact .pin (ih hσ)
  | @ex ats σs ρs b n ℓ hl _ ih =>
    intro hc
    cases hc with
    | ex hσs =>
      refine .ex fun ρ hρ => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hρ
      have hi' : i < σs.length := by simpa [hl] using hi
      exact ih i hi' hi (hσs _ (List.getElem_mem hi'))
  | edit _ _ =>
    intro hc
    cases hc with
    | editNone => exact .editNone _ _ _ _
    | editLoan => exact .editLoan _ _ _ _ _
    | editDead hd hκ => exact .editDead hd hκ
  | editD hd _ _ _ ihσ =>
    intro hc
    cases hc with
    | editNone => exact .editDead hd (ihσ (.none _))
    | editLoan => exact .editDead hd (ihσ (.claim _ _))
    | editDead _ hκ => exact .editDead hd (ihσ hκ)
  | claim hd hlt _ _ _ _ ih =>
    intro _
    exact ih (hL _ _ hd hlt)
  | lend _ _ => intro _; exact .show _ _
  | rd _ _ _ => intro _; exact .read _ _ _

/-- Ends at the top of a located share, matching `ResF` positions (including `.ex`). -/
inductive TopLoc : Share CAtom K B → Loc → Islands2.End (Share CAtom K B × Loc) → Prop
  | tuple {σs : List (Share CAtom K B)} {ℓ : Loc} {e} (i : Nat) (h : i < σs.length) :
      TopLoc σs[i] (LocGeom.field ℓ i) e → TopLoc (.tuple σs) ℓ e
  | con {b : B} {n : Nat} {σs : List (Share CAtom K B)} {ℓ : Loc} {e} (i : Nat) (h : i < σs.length) :
      TopLoc σs[i] (LocGeom.cfield ℓ n i) e → TopLoc (.variant b [(n, σs)]) ℓ e
  | ptr {b : B} {y : Nat} {σ : Share CAtom K B} {ℓ ℓ' : Loc} {e} :
      LocGeom.addr ℓ' = y → TopLoc σ ℓ' e → TopLoc (.ptr b (.pin y σ)) ℓ e
  | pin {x : Nat} {σ : Share CAtom K B} {ℓ : Loc} {e} : TopLoc σ ℓ e → TopLoc (.pin x σ) ℓ e
  | ex {ats : List CAtom} {b : B} {n : Nat} {σs : List (Share CAtom K B)} {ℓ : Loc} {e} (i : Nat) (h : i < σs.length) :
      TopLoc σs[i] (LocGeom.cfield ℓ n i) e → TopLoc (.ex ats (.variant b [(n, σs)])) ℓ e
  | cont {C P σ : Share CAtom K B} {a : CAtom} {ℓ : Loc} {e} :
      TopLoc σ ℓ e → TopLoc (.life (.edit C P) a σ) ℓ e
  | key {C P σ : Share CAtom K B} {a : CAtom} {ℓ : Loc} (m : Islands2.Mode) (hm : m = .own → σ.isNone = false) :
      TopLoc (.life (.edit C P) a σ) ℓ (.key a m (C, ℓ) (P, ℓ))
  | claim {a : CAtom} {T : Share CAtom K B} {ℓ : Loc} : TopLoc (.life .none a T) ℓ (.claim a (T, ℓ))
  | «show» {a : CAtom} {R : Share CAtom K B} {ℓ : Loc} : TopLoc (.life .show a R) ℓ (.show a (R, ℓ))

/-- `ReadyNewX`-equivalent readiness of a located end over `ResF f L D`. -/
def ReadyEnd (f : Bool) (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop)
    (v : World) (N : Atom → Prop) : Islands2.End (Share CAtom K B × Loc) → Prop
  | .key s .edit c p => ∃ R, ResF f L D c R ∧
      R.SettlesOnKH v (fun a => by classical exact decide (N a.atom)) ∧ (N s.atom → v ⊩ R ≤ₕ p.1)
  | .key s .own c p => ∃ R, ResF f L D c R ∧
      R.SettlesOnKH v (fun a => by classical exact decide (N a.atom)) ∧
      (N s.atom → v ⊩ R ≤ₕ p.1 ∧ ∀ v', v ≤ v' → R.SettlesH v')
  | .show _ c => ∃ R, ResF f L D c R ∧ R.SettlesOnKH v (fun a => by classical exact decide (N a.atom))
  | .busy s => ¬ N s.atom
  | _ => True

/-- Mode-faithful end matching for `TopLoc`: `.own` covers `.edit`, non-`.inert` keys preserve readiness. -/
def SameTop : Islands2.End (Share CAtom K B × Loc) → Islands2.End (Share CAtom K B × Loc) → Prop
  | .key s .own c p, .key s' .own c' p' => s = s' ∧ c = c' ∧ p = p'
  | .key s .own c p, .key s' .edit c' p' => s = s' ∧ c = c' ∧ p = p'
  | .key s .edit c p, .key s' .edit c' p' => s = s' ∧ c = c' ∧ p = p'
  | .key s _ c p, .key s' .inert c' p' => s = s' ∧ c = c' ∧ p = p'
  | .show s c, .show s' c' => s = s' ∧ c = c'
  | .claim s p, .claim s' p' => s = s' ∧ p = p'
  | .busy s, .busy s' => s = s'
  | _, _ => False

theorem SameTop.readyEnd {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
    {v : World} {N : Atom → Prop} {e' e : Islands2.End (Share CAtom K B × Loc)}
    (hs : SameTop e' e) (hr : ReadyEnd f L D v N e') : ReadyEnd f L D v N e := by
  cases e' with
  | key s m c p =>
    cases e with
    | key s' m' c' p' =>
      cases m <;> cases m' <;> simp only [SameTop] at hs
      · obtain ⟨rfl, rfl, rfl⟩ := hs; exact hr
      · trivial
      · trivial
      · obtain ⟨rfl, rfl, rfl⟩ := hs
        obtain ⟨R, hR, hset, hle⟩ := hr
        exact ⟨R, hR, hset, fun ha => (hle ha).1⟩
      · trivial
      · obtain ⟨rfl, rfl, rfl⟩ := hs; exact hr
    | _ => simp [SameTop] at hs
  | «show» s c =>
    cases e with
    | «show» s' c' => obtain ⟨rfl, rfl⟩ := hs; exact hr
    | _ => simp [SameTop] at hs
  | claim s p =>
    cases e with
    | claim s' p' => trivial
    | _ => simp [SameTop] at hs
  | busy s =>
    cases e with
    | busy s' => subst hs; exact hr
    | _ => simp [SameTop] at hs

open Classical in
/-- Forward direction: `SettlesOnKH` on an unfolding `ResF f L D (σ, ℓ) R` yields `ReadyEnd` for every `TopLoc` end. -/
theorem topLoc_readyEnd {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
    {v : World} {N : Atom → Prop} {σ : Share CAtom K B} {ℓ : Loc}
    {e : Islands2.End (Share CAtom K B × Loc)} (ht : TopLoc σ ℓ e) {R : Share CAtom K B}
    (hR : ResF f L D (σ, ℓ) R) (hs : R.SettlesOnKH v fun s => decide (N s.atom)) :
    ReadyEnd f L D v N e := by
  induction ht generalizing R with
  | tuple i hi _ ih =>
    obtain ⟨ρs, rfl, hl, hρ⟩ := ResF.inv_tuple hR
    exact ih (hρ i hi (by omega)) fun o ho => hs o (.tuple (List.getElem_mem _) ho)
  | @con b n σs ℓ e i hi _ ih =>
    obtain ⟨ρs, rfl, hl, hρ⟩ := ResF.inv_con hR
    exact ih (hρ i hi (by omega)) fun o ho =>
      hs o (.variant (a := (n, ρs)) (List.mem_singleton_self _) (List.getElem_mem _) ho)
  | ptr hy _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResF.inv_ptrAt hy hR
    exact ih h' fun o ho => hs o (.ptr (.pin ho))
  | pin _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResF.inv_pin hR
    exact ih h' fun o ho => hs o (.pin ho)
  | @ex ats b n σs ℓ e i hi _ ih =>
    obtain ⟨ρs, rfl, hl, hρ⟩ := ResF.inv_exCon hR
    exact ih (hρ i hi (by omega)) fun o ho =>
      hs o (.ex (.variant (a := (n, ρs)) (List.mem_singleton_self _) (List.getElem_mem _) ho))
  | cont _ ih =>
    rcases ResF.inv_edit hR with rfl | ⟨R_C, rfl, -⟩ | ⟨R_C, R_σ, rfl, -, -, hσ⟩
    · exact ih .keep fun o ho => hs o (.cont (by simp) ho)
    · exact ih .keep fun o ho => hs o (.cont (by simp) ho)
    · exact ih hσ fun o ho => hs o (.cont (by simp) ho)
  | @key C P σ a ℓ m hm =>
    obtain ⟨R_C, κ, rfl, hC, hκ⟩ : ∃ R_C κ, R = .life (.edit R_C P) a κ ∧ ResF f L D (C, ℓ) R_C ∧
        (σ.isNone = false → κ.isNone = false) := by
      rcases ResF.inv_edit hR with rfl | ⟨R_C, rfl, hC⟩ | ⟨R_C, R_σ, rfl, -, hC, hσ⟩
      · exact ⟨C, σ, rfl, .keep, id⟩
      · exact ⟨R_C, σ, rfl, hC, id⟩
      · refine ⟨R_C, R_σ, rfl, hC, fun h => ?_⟩
        cases hr : R_σ.isNone
        · rfl
        · rw [ResF.none_inv hσ hr] at h; exact absurd h (by simp)
    cases m
    · exact ⟨R_C, hC, fun o ho => hs o (.content ho), fun ha => hs _ (.here (by simpa using ha))⟩
    · trivial
    · exact ⟨R_C, hC, fun o ho => hs o (.content ho), fun ha =>
        ⟨hs _ (.here (by simpa using ha)),
          (leHf_none_iff.1 (hs _ (.hereTop (by simpa using ha) (hκ (hm rfl))))).2⟩⟩
  | claim => trivial
  | «show» =>
    obtain ⟨ρ, rfl, h'⟩ := ResF.inv_show hR
    exact ⟨ρ, h', fun o ho => hs o (.cont (by simp) ho)⟩

open Classical in
/-- Compositional `ReadyNewX` assembly over `ResF`: if `σ` has concrete `ResShape D` and every `TopLoc` end
    satisfies `ReadyEnd f L D v N`, then there exists an unfolding `R` settling on `N`. -/
theorem resF_settlesOn_of_topLoc {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
    {v : World} {N : Atom → Prop} {σ : Share CAtom K B} {ℓ : Loc}
    (hsh : ResShape (Loc := Loc) D σ)
    (hready : ∀ e, TopLoc σ ℓ e → ReadyEnd f L D v N e) :
    ∃ R, ResF f L D (σ, ℓ) R ∧ R.SettlesOnKH v fun s => decide (N s.atom) := by
  induction hsh generalizing ℓ with
  | val _ | empty _ | none _ | fn _ _ _ | nom _ _ _ _ =>
    exact ⟨_, .keep, fun _ ho => by cases ho⟩
  | variant0 _ =>
    exact ⟨_, .keep, fun _ ho => by cases ho with | variant ha _ _ => cases ha⟩
  | claim _ _ =>
    exact ⟨_, .keep, fun _ ho => by cases ho with | cont hne _ => exact absurd rfl hne⟩
  | read _ _ _ =>
    exact ⟨_, .keep, fun _ ho => by cases ho with | cont _ ho' => cases ho'⟩
  | @tuple σs _ ih =>
    obtain ⟨ρs, hl, hρs⟩ := exists_list (n := σs.length)
      (P := fun i R => ∀ (hi : i < σs.length),
        ResF f L D (σs[i], LocGeom.field ℓ i) R ∧ R.SettlesOnKH v fun s => decide (N s.atom))
      fun i hi => by
        obtain ⟨R, hR, hs⟩ := ih σs[i] (List.getElem_mem hi) fun e ht => hready e (.tuple i hi ht)
        exact ⟨R, fun _ => ⟨hR, hs⟩⟩
    refine ⟨.tuple ρs, .tuple hl fun i h₁ h₂ => (hρs i h₂ h₁).1, fun o ho => ?_⟩
    cases ho with
    | tuple hm ho' =>
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
      exact (hρs i hi (by omega)).2 o ho'
  | @con b n σs _ ih =>
    obtain ⟨ρs, hl, hρs⟩ := exists_list (n := σs.length)
      (P := fun i R => ∀ (hi : i < σs.length),
        ResF f L D (σs[i], LocGeom.cfield ℓ n i) R ∧ R.SettlesOnKH v fun s => decide (N s.atom))
      fun i hi => by
        obtain ⟨R, hR, hs⟩ := ih σs[i] (List.getElem_mem hi) fun e ht => hready e (.con i hi ht)
        exact ⟨R, fun _ => ⟨hR, hs⟩⟩
    refine ⟨.variant b [(n, ρs)], .con hl fun i h₁ h₂ => (hρs i h₂ h₁).1, fun o ho => ?_⟩
    cases ho with
    | variant ha hm ho' =>
      rw [List.mem_singleton] at ha; subst ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
      have hi' : i < σs.length := by simpa [hl] using hi
      exact (hρs i hi hi').2 o ho'
  | ptr hy _ ih =>
    obtain ⟨R, hR, hs⟩ := ih fun e ht => hready e (.ptr hy ht)
    refine ⟨_, .ptr hy hR, fun o ho => ?_⟩
    cases ho with
    | ptr ho' => cases ho' with | pin ho'' => exact hs o ho''
  | pin _ ih =>
    obtain ⟨R, hR, hs⟩ := ih fun e ht => hready e (.pin ht)
    refine ⟨_, .pin hR, fun o ho => ?_⟩
    cases ho with
    | pin ho' => exact hs o ho'
  | @ex ats b n σs _ ih =>
    obtain ⟨ρs, hl, hρs⟩ := exists_list (n := σs.length)
      (P := fun i R => ∀ (hi : i < σs.length),
        ResF f L D (σs[i], LocGeom.cfield ℓ n i) R ∧ R.SettlesOnKH v fun s => decide (N s.atom))
      fun i hi => by
        obtain ⟨R, hR, hs⟩ := ih σs[i] (List.getElem_mem hi) fun e ht => hready e (.ex i hi ht)
        exact ⟨R, fun _ => ⟨hR, hs⟩⟩
    refine ⟨.ex ats (.variant b [(n, ρs)]), .ex hl fun i h₁ h₂ => (hρs i h₂ h₁).1, fun o ho => ?_⟩
    cases ho with
    | ex ho' =>
      cases ho' with
      | variant ha hm ho'' =>
        rw [List.mem_singleton] at ha; subst ha
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
        have hi' : i < σs.length := by simpa [hl] using hi
        exact (hρs i hi hi').2 o ho''
  | «show» s X =>
    obtain ⟨R_X, hRX, hsX⟩ := hready (.show s (X, ℓ)) .show
    refine ⟨.life .show s R_X, .lend hRX, fun o ho => ?_⟩
    cases ho with
    | cont _ ho' => exact hsX o ho'
  | editNone C P e L₀ =>
    obtain ⟨R_C, hRC, hsC, hle⟩ := hready (.key e .edit (C, ℓ) (P, ℓ)) (.key .edit (by simp))
    refine ⟨.life (.edit R_C P) e (.none L₀), .edit hRC, fun o ho => ?_⟩
    cases ho with
    | cont _ ho' => cases ho'
    | here hd => exact hle (of_decide_eq_true hd)
    | hereTop _ hn => simp [Share.isNone] at hn
    | content ho' => exact hsC o ho'
  | editLoan C P e t U =>
    obtain ⟨R_C, hRC, hsC, hle⟩ := hready (.key e .own (C, ℓ) (P, ℓ)) (.key .own (by simp))
    refine ⟨.life (.edit R_C P) e (.life .none t U), .edit hRC, fun o ho => ?_⟩
    cases ho with
    | cont _ ho' => cases ho' with | cont hne _ => exact absurd rfl hne
    | here hd => exact (hle (of_decide_eq_true hd)).1
    | hereTop hd _ => exact leHf_none_iff.2 ⟨rfl, (hle (of_decide_eq_true hd)).2⟩
    | content ho' => exact hsC o ho'
  | @editDead C P κ e hd _ ih =>
    obtain ⟨R_κ, hRκ, hsκ⟩ := ih fun e' ht => hready e' (.cont ht)
    cases hκ : κ.isNone
    · obtain ⟨R_C, hRC, hsC, hle⟩ := hready (.key e .own (C, ℓ) (P, ℓ)) (.key .own fun _ => hκ)
      refine ⟨.life (.edit R_C P) e R_κ, .editD hd hRC hRκ, fun o ho => ?_⟩
      cases ho with
      | cont _ ho' => exact hsκ o ho'
      | here hd' => exact (hle (of_decide_eq_true hd')).1
      | hereTop hd' _ => exact leHf_none_iff.2 ⟨rfl, (hle (of_decide_eq_true hd')).2⟩
      | content ho' => exact hsC o ho'
    · have hRκNone : R_κ.isNone = true := ResF.isNone_true hRκ hκ
      obtain ⟨R_C, hRC, hsC, hle⟩ := hready (.key e .edit (C, ℓ) (P, ℓ)) (.key .edit (by simp))
      refine ⟨.life (.edit R_C P) e R_κ, .editD hd hRC hRκ, fun o ho => ?_⟩
      cases ho with
      | cont _ ho' => exact hsκ o ho'
      | here hd' => exact hle (of_decide_eq_true hd')
      | hereTop _ hn => rw [hRκNone] at hn; cases hn
      | content ho' => exact hsC o ho'

open Classical in
/-- Compositional `ReadyNewX` assembly from a finite end footprint matching `TopLoc` via `SameTop`. -/
theorem resF_settlesOn_of_sameTop {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
    {v : World} {N : Atom → Prop} {σ : Share CAtom K B} {ℓ : Loc}
    {fs : Finset (Islands2.End (Share CAtom K B × Loc))}
    (hsh : ResShape (Loc := Loc) D σ)
    (hcov : ∀ e, TopLoc σ ℓ e → ∃ e' ∈ fs, SameTop e' e)
    (hready : ∀ e' ∈ fs, ReadyEnd f L D v N e') :
    ∃ R, ResF f L D (σ, ℓ) R ∧ R.SettlesOnKH v fun s => decide (N s.atom) :=
  resF_settlesOn_of_topLoc hsh fun e ht =>
    let ⟨e', he', hs⟩ := hcov e ht
    hs.readyEnd (hready e' he')

end ReadyAssembly

end ResCore

end BorrowCheck.BL
