module

public import BorrowCheck.BL.Sem.ResCoreLoc
public import BorrowCheck.BL.Sem.Mem
public import BorrowCheck.BL.Sem.CodeLoc
public import BorrowCheck.BL.Spec.RefPointee
public import BorrowCheck.BL.Spec.HerInvert
public import BorrowCheck.BL.Spec.HerBudgetLaws

@[expose] public noncomputable section

/-! L4, located: the consistent form `ResC` of the core's unfolding, UP at `LeHf`, RES-HEAD, (DIA-C), (COMM-C),
    (TRANS-C), and the embedding of the built `Res`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]

/-- `ResC w`: the core's `Res`, where a claim also knows that what the ended island left is, after some unfolding,
    below the claim's promise. -/
inductive ResC (w : World) (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop) :
    (Share CAtom K B × Loc) → Share CAtom K B → Prop
  | keep {q : Share CAtom K B × Loc} : ResC w L D q q.1
  | tuple {σs ρs : List (Share CAtom K B)} {ℓ : Loc} : ρs.length = σs.length →
      (∀ i (h : i < σs.length) (h' : i < ρs.length), ResC w L D (σs[i], LocGeom.field ℓ i) ρs[i]) →
      ResC w L D (.tuple σs, ℓ) (.tuple ρs)
  | con {σs ρs : List (Share CAtom K B)} {b : B} {n : Nat} {ℓ : Loc} : ρs.length = σs.length →
      (∀ i (h : i < σs.length) (h' : i < ρs.length), ResC w L D (σs[i], LocGeom.cfield ℓ n i) ρs[i]) →
      ResC w L D (.variant b [(n, σs)], ℓ) (.variant b [(n, ρs)])
  | ptr {σ R : Share CAtom K B} {b : B} {y : Nat} {ℓ ℓ' : Loc} :
      LocGeom.addr ℓ' = y → ResC w L D (σ, ℓ') R → ResC w L D (.ptr b (.pin y σ), ℓ) (.ptr b (.pin y R))
  | pin {σ R : Share CAtom K B} {y : Nat} {ℓ : Loc} : ResC w L D (σ, ℓ) R → ResC w L D (.pin y σ, ℓ) (.pin y R)
  | ex {ats : List CAtom} {σs ρs : List (Share CAtom K B)} {b : B} {n : Nat} {ℓ : Loc} : ρs.length = σs.length →
      (∀ i (h : i < σs.length) (h' : i < ρs.length), ResC w L D (σs[i], LocGeom.cfield ℓ n i) ρs[i]) →
      ResC w L D (.ex ats (.variant b [(n, σs)]), ℓ) (.ex ats (.variant b [(n, ρs)]))
  | edit {C P σ R_C : Share CAtom K B} {e : Slot} {ℓ : Loc} :
      ResC w L D (C, ℓ) R_C → ResC w L D (.life (.edit C P) e σ, ℓ) (.life (.edit R_C P) e σ)
  | editD {C P σ R_C R : Share CAtom K B} {e : Slot} {ℓ : Loc} : D e.atom →
      ResC w L D (C, ℓ) R_C → ResC w L D (σ, ℓ) R → ResC w L D (.life (.edit C P) e σ, ℓ) (.life (.edit R_C P) e R)
  | claim {t : Slot} {P R₁ : Share CAtom K B} {c' : Share CAtom K B × Loc} {ℓ : Loc} : D t.atom → L t c' → c'.2 = ℓ →
      R₁.layout = P.layout → R₁.isNone = false → ResC w L D c' R₁ →
      (∃ R₀, Res L D c' R₀ ∧ w ⊩ R₀ ≤ₕ P) → ResC w L D (.life .none t P, ℓ) R₁
  | lend {s : Slot} {X R : Share CAtom K B} {ℓ : Loc} :
      ResC w L D (X, ℓ) R → ResC w L D (.life .show s X, ℓ) (.life .show s R)
  | rd {ρ ρ' : Share CAtom K B} {a : Slot} {L₀ : Layout B} {ℓ : Loc} :
      ResC w L D (ρ, ℓ) ρ' → ResC w L D (.life (.read ρ) a (.none L₀), ℓ) (.life (.read ρ') a (.none L₀))

section ResCLaws

variable {w : World} {L L' : Slot → (Share CAtom K B × Loc) → Prop} {D D' : Atom → Prop}

theorem ResC.res {c : Share CAtom K B × Loc} {c₁ : Share CAtom K B} (h : ResC w L D c c₁) : Res L D c c₁ := by
  induction h with
  | keep => exact .keep
  | tuple hl _ ih => exact .tuple hl ih
  | con hl _ ih => exact .con hl ih
  | ptr hy _ ih => exact .ptr hy ih
  | pin _ ih => exact .pin ih
  | ex hl _ ih => exact .ex hl ih
  | edit _ ih => exact .edit ih
  | editD hd _ _ ih ih' => exact .editD hd ih ih'
  | claim hd hc hl hL hn _ _ ih => exact .claim hd hc hl hL hn ih
  | lend _ ih => exact .lend ih
  | rd _ ih => exact .rd rfl ih

theorem ResC.mono {v : World} (hw : w ≤ v) (hL : ∀ t c, L t c → L' t c) (hD : ∀ a, D a → D' a)
    {c : Share CAtom K B × Loc} {c₁ : Share CAtom K B} (h : ResC w L D c c₁) : ResC v L' D' c c₁ := by
  induction h with
  | keep => exact .keep
  | tuple hl _ ih => exact .tuple hl ih
  | con hl _ ih => exact .con hl ih
  | ptr hy _ ih => exact .ptr hy ih
  | pin _ ih => exact .pin ih
  | ex hl _ ih => exact .ex hl ih
  | edit _ ih => exact .edit ih
  | editD hd _ _ ih ih' => exact .editD (hD _ hd) ih ih'
  | claim hd hc hl hL₁ hn _ hcons ih =>
    obtain ⟨R₀, h₀, hle⟩ := hcons
    exact .claim (hD _ hd) (hL _ _ hc) hl hL₁ hn ih ⟨R₀, h₀.mono hL hD, leHf_mono hle hw⟩
  | lend _ ih => exact .lend ih
  | rd _ ih => exact .rd ih

theorem ResC.inv_tuple {σs : List (Share CAtom K B)} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResC w L D (.tuple σs, ℓ) R) :
    ∃ ρs, R = .tuple ρs ∧ ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length), ResC w L D (σs[i], LocGeom.field ℓ i) ρs[i] := by
  cases h with
  | keep => exact ⟨σs, rfl, rfl, fun _ _ _ => .keep⟩
  | tuple hl hs => exact ⟨_, rfl, hl, hs⟩

theorem ResC.inv_variant {alts : List (Nat × List (Share CAtom K B))} {b : B} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResC w L D (.variant b alts, ℓ) R) :
    R = .variant b alts ∨ ∃ n σs ρs, alts = [(n, σs)] ∧ R = .variant b [(n, ρs)] ∧ ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length), ResC w L D (σs[i], LocGeom.cfield ℓ n i) ρs[i] := by
  cases h with
  | keep => exact .inl rfl
  | con hl hs => exact .inr ⟨_, _, _, rfl, rfl, hl, hs⟩

theorem ResC.inv_con {σs : List (Share CAtom K B)} {b : B} {n : Nat} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResC w L D (.variant b [(n, σs)], ℓ) R) :
    ∃ ρs, R = .variant b [(n, ρs)] ∧ ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length), ResC w L D (σs[i], LocGeom.cfield ℓ n i) ρs[i] := by
  cases h with
  | keep => exact ⟨σs, rfl, rfl, fun _ _ _ => .keep⟩
  | con hl hs => exact ⟨_, rfl, hl, hs⟩

theorem ResC.inv_ptr {σ : Share CAtom K B} {b : B} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResC w L D (.ptr b σ, ℓ) R) :
    R = .ptr b σ ∨ ∃ y X ℓ' ρ, σ = .pin y X ∧ LocGeom.addr ℓ' = y ∧ R = .ptr b (.pin y ρ) ∧
      ResC w L D (X, ℓ') ρ := by
  cases h with
  | keep => exact .inl rfl
  | ptr hy h' => exact .inr ⟨_, _, _, _, rfl, hy, rfl, h'⟩

theorem ResC.inv_ptrAt {σ : Share CAtom K B} {b : B} {y : Nat} {ℓ ℓ' : Loc} {R : Share CAtom K B}
    (hy : LocGeom.addr ℓ' = y) (h : ResC w L D (.ptr b (.pin y σ), ℓ) R) :
    ∃ ρ, R = .ptr b (.pin y ρ) ∧ ResC w L D (σ, ℓ') ρ := by
  cases h with
  | keep => exact ⟨σ, rfl, .keep⟩
  | ptr hy' h' =>
    have e := LocGeom.addr_inj (hy'.trans hy.symm)
    subst e
    exact ⟨_, rfl, h'⟩

theorem ResC.inv_pin {σ : Share CAtom K B} {y : Nat} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResC w L D (.pin y σ, ℓ) R) : ∃ ρ, R = .pin y ρ ∧ ResC w L D (σ, ℓ) ρ := by
  cases h with
  | keep => exact ⟨σ, rfl, .keep⟩
  | pin h' => exact ⟨_, rfl, h'⟩

theorem ResC.inv_ex {ats : List CAtom} {σ : Share CAtom K B} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResC w L D (.ex ats σ, ℓ) R) :
    R = .ex ats σ ∨ ∃ b n σs ρs, σ = .variant b [(n, σs)] ∧ R = .ex ats (.variant b [(n, ρs)]) ∧
      ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length), ResC w L D (σs[i], LocGeom.cfield ℓ n i) ρs[i] := by
  cases h with
  | keep => exact .inl rfl
  | ex hl hs => exact .inr ⟨_, _, _, _, rfl, rfl, hl, hs⟩

theorem ResC.inv_exCon {ats : List CAtom} {σs : List (Share CAtom K B)} {b : B} {n : Nat} {ℓ : Loc}
    {R : Share CAtom K B} (h : ResC w L D (.ex ats (.variant b [(n, σs)]), ℓ) R) :
    ∃ ρs, R = .ex ats (.variant b [(n, ρs)]) ∧ ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length), ResC w L D (σs[i], LocGeom.cfield ℓ n i) ρs[i] := by
  cases h with
  | keep => exact ⟨σs, rfl, rfl, fun _ _ _ => .keep⟩
  | ex hl hs => exact ⟨_, rfl, hl, hs⟩

theorem ResC.inv_show {t : Slot} {X : Share CAtom K B} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResC w L D (.life .show t X, ℓ) R) :
    ∃ ρ, R = .life .show t ρ ∧ ResC w L D (X, ℓ) ρ := by
  cases h with
  | keep => exact ⟨X, rfl, .keep⟩
  | lend h' => exact ⟨_, rfl, h'⟩

theorem ResC.inv_edit {C P σ : Share CAtom K B} {e : Slot} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResC w L D (.life (.edit C P) e σ, ℓ) R) :
    R = .life (.edit C P) e σ ∨ (∃ R_C, R = .life (.edit R_C P) e σ ∧ ResC w L D (C, ℓ) R_C) ∨
      ∃ R_C R_σ, R = .life (.edit R_C P) e R_σ ∧ D e.atom ∧ ResC w L D (C, ℓ) R_C ∧
        ResC w L D (σ, ℓ) R_σ := by
  cases h with
  | keep => exact .inl rfl
  | edit h' => exact .inr (.inl ⟨_, rfl, h'⟩)
  | editD hd h' h'' => exact .inr (.inr ⟨_, _, rfl, hd, h', h''⟩)

theorem ResC.inv_read {ρ σ : Share CAtom K B} {a : Slot} {ℓ : Loc} {R : Share CAtom K B}
    (h : ResC w L D (.life (.read ρ) a σ, ℓ) R) :
    R = .life (.read ρ) a σ ∨ ∃ ρ' L₀, σ = .none L₀ ∧ R = .life (.read ρ') a (.none L₀) ∧
      ResC w L D (ρ, ℓ) ρ' := by
  cases h with
  | keep => exact .inl rfl
  | rd h' => exact .inr ⟨_, _, rfl, rfl, h'⟩

theorem ResC.trans {c : (Share CAtom K B × Loc)} {R₁ R : Share CAtom K B} (h₁ : ResC w L D c R₁)
    (h₂ : ResC w L D (R₁, c.2) R) : ResC w L D c R := by
  induction h₁ generalizing R with
  | keep => exact h₂
  | tuple hl _ ih =>
    obtain ⟨ρs, rfl, hl', hs⟩ := ResC.inv_tuple h₂
    exact .tuple (hl'.trans hl) fun i h h' => ih i h (by omega) (hs i (by omega) h')
  | con hl _ ih =>
    obtain ⟨ρs, rfl, hl', hs⟩ := ResC.inv_con h₂
    exact .con (hl'.trans hl) fun i h h' => ih i h (by omega) (hs i (by omega) h')
  | ptr hy _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResC.inv_ptrAt hy h₂
    exact .ptr hy (ih h')
  | pin _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResC.inv_pin h₂
    exact .pin (ih h')
  | ex hl _ ih =>
    obtain ⟨ρs, rfl, hl', hs⟩ := ResC.inv_exCon h₂
    exact .ex (hl'.trans hl) fun i h h' => ih i h (by omega) (hs i (by omega) h')
  | edit h ih =>
    rcases ResC.inv_edit h₂ with rfl | ⟨R', rfl, h'⟩ | ⟨R', Rσ, rfl, hd, h', hσ⟩
    · exact .edit h
    · exact .edit (ih h')
    · exact .editD hd (ih h') hσ
  | editD hd h hσ ih ihσ =>
    rcases ResC.inv_edit h₂ with rfl | ⟨R', rfl, h'⟩ | ⟨R', Rσ, rfl, _, h', hσ'⟩
    · exact .editD hd h hσ
    · exact .editD hd (ih h') hσ
    · exact .editD hd (ih h') (ihσ hσ')
  | claim hd hc hl hL hn h hw ih =>
    subst hl
    have h' := ih h₂
    refine .claim hd hc rfl ((ResF.layout (ResC.res h₂)).symm.trans hL) ?_ h' hw
    cases e : Share.isNone R
    · rfl
    · simp [ResF.none_inv (ResC.res h₂) e] at hn
  | lend _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResC.inv_show h₂
    exact .lend (ih h')
  | rd h ih =>
    rcases ResC.inv_read h₂ with rfl | ⟨ρ', L₀, e, rfl, h'⟩
    · exact .rd h
    · cases e; exact .rd (ih h')

theorem ResC.er_down {c : (Share CAtom K B × Loc)} {ρ : Share CAtom K B} (h : ResC w L D c ρ) :
    ∃ ρ', ResC w L D (c.1.er, c.2) ρ' ∧ ρ.er = ρ'.er := by
  induction h with
  | keep => exact ⟨_, .keep, (Share.er_er _).symm⟩
  | @tuple σs ρs ℓ hl _ ih =>
    obtain ⟨Rs, hR, hRs⟩ := exists_list (n := σs.length)
      (P := fun i R => ∀ (h₁ : i < σs.length) (h₂ : i < ρs.length),
        ResC w L D (σs[i].er, LocGeom.field ℓ i) R ∧ ρs[i].er = R.er)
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
        ResC w L D (σs[i].er, LocGeom.cfield ℓ n i) R ∧ ρs[i].er = R.er)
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
        ResC w L D (σs[i].er, LocGeom.cfield ℓ n i) R ∧ ρs[i].er = R.er)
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
  | claim hd hc hl hL hn h hw _ =>
    exact ⟨_, by dsimp only; rw [Share.er_none]; exact .claim hd hc hl hL hn h hw, rfl⟩
  | lend _ ih =>
    obtain ⟨ρ', a, b⟩ := ih
    exact ⟨ρ', by dsimp only; rw [Share.er_show]; exact a, by simpa using b⟩
  | rd h _ =>
    exact ⟨_, by dsimp only; rw [Share.er_read]; exact .rd h, rfl⟩

theorem ResC.er_up : ∀ (σ : Share CAtom K B) {ℓ : Loc} {ρ : Share CAtom K B},
    ResC w L D (σ.er, ℓ) ρ → ∃ ρ', ResC w L D (σ, ℓ) ρ' ∧ ρ.er = ρ'.er
  | .life .show s X, ℓ, ρ, h => by
    rw [Share.er_show] at h
    obtain ⟨ρ', h', e⟩ := ResC.er_up X h
    exact ⟨_, .lend h', by simpa using e⟩
  | .life (.edit C P) a κ, ℓ, ρ, h => by
    rw [Share.er_edit] at h
    rcases ResC.inv_edit h with rfl | ⟨R_C, rfl, hC⟩ | ⟨R_C, Rκ, rfl, hd, hC, hκ⟩
    · exact ⟨_, .keep, by simp [Share.er_er]⟩
    · obtain ⟨R', h', e⟩ := ResC.er_up C hC
      exact ⟨.life (.edit R' P) a κ, .edit h', by simp [e, Share.er_er]⟩
    · obtain ⟨R', h', e⟩ := ResC.er_up C hC
      obtain ⟨Rκ', hκ', eκ⟩ := ResC.er_up κ hκ
      exact ⟨.life (.edit R' P) a Rκ', .editD hd h' hκ', by simp [e, eκ]⟩
  | .life .none t P, ℓ, ρ, h => ⟨ρ, by simpa using h, rfl⟩
  | .life (.read T) a κ, ℓ, ρ, h => ⟨ρ, by simpa using h, rfl⟩
  | .tuple σs, ℓ, ρ, h => by
    rw [Share.er_tuple] at h
    obtain ⟨ρs, rfl, hl, hs⟩ := ResC.inv_tuple h
    simp only [List.length_map] at hl
    obtain ⟨Rs, hR, hRs⟩ := exists_list (n := σs.length)
      (P := fun i R => ∀ (h₁ : i < σs.length) (h₂ : i < ρs.length),
        ResC w L D (σs[i], LocGeom.field ℓ i) R ∧ ρs[i].er = R.er)
      fun i hi => by
        have hi' : i < ρs.length := by omega
        have hsi := hs i (by simpa using hi) hi'
        rw [List.getElem_map] at hsi
        obtain ⟨R, a, b⟩ := ResC.er_up σs[i] hsi
        exact ⟨R, fun _ _ => ⟨a, b⟩⟩
    refine ⟨.tuple Rs, .tuple (by omega) fun i h h' => (hRs i h' h (by omega)).1, ?_⟩
    simp only [Share.er_tuple, Share.tuple.injEq]
    exact List.ext_getElem (by simp; omega) fun i h₁ h₂ => by
      simpa using (hRs i (by simpa using h₂) (by simp at h₁; omega) (by simpa using h₁)).2
  | .variant b alts, ℓ, ρ, h => by
    rw [Share.er_variant] at h
    rcases ResC.inv_variant h with rfl | ⟨n, xs, ρs, ha, rfl, hl, hs⟩
    · exact ⟨_, .keep, by rw [← Share.er_variant, Share.er_er]⟩
    · obtain ⟨σs, rfl, rfl⟩ : ∃ σs, alts = [(n, σs)] ∧ xs = σs.map Share.er := by
        rcases alts with _ | ⟨⟨n', σs⟩, _ | ⟨_, _⟩⟩ <;> simp at ha
        obtain ⟨rfl, rfl⟩ := ha
        exact ⟨σs, rfl, rfl⟩
      simp only [List.length_map] at hl
      obtain ⟨Rs, hR, hRs⟩ := exists_list (n := σs.length)
        (P := fun i R => ∀ (h₁ : i < σs.length) (h₂ : i < ρs.length),
          ResC w L D (σs[i], LocGeom.cfield ℓ n i) R ∧ ρs[i].er = R.er)
        fun i hi => by
          have hi' : i < ρs.length := by omega
          have hsi := hs i (by simpa using hi) hi'
          rw [List.getElem_map] at hsi
          obtain ⟨R, a, b⟩ := ResC.er_up σs[i] hsi
          exact ⟨R, fun _ _ => ⟨a, b⟩⟩
      refine ⟨.variant b [(n, Rs)], .con (by omega) fun i h h' => (hRs i h' h (by omega)).1, ?_⟩
      simp only [Share.er_variant, List.map_cons, List.map_nil, Share.variant.injEq, List.cons.injEq,
        Prod.mk.injEq, true_and, and_true]
      exact List.ext_getElem (by simp; omega) fun i h₁ h₂ => by
        simpa using (hRs i (by simpa using h₂) (by simp at h₁; omega) (by simpa using h₁)).2
  | .pin x X, ℓ, ρ, h => by
    rw [Share.er_pin] at h
    obtain ⟨ρ₀, rfl, h₀⟩ := ResC.inv_pin h
    obtain ⟨ρ', h', e⟩ := ResC.er_up X h₀
    exact ⟨_, .pin h', by simp [e]⟩
  | .ptr b σ, ℓ, ρ, h => by
    by_cases hp : ∃ y X, σ = .pin y X
    · obtain ⟨y, X, rfl⟩ := hp
      rw [Share.er_ptr_pin] at h
      rcases ResC.inv_ptr h with rfl | ⟨y', X', ℓ', ρ₀, e, hy, rfl, h₀⟩
      · exact ⟨_, .keep, by simp [Share.er_er]⟩
      · cases e
        obtain ⟨ρ', h', e'⟩ := ResC.er_up X h₀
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
      rcases ResC.inv_ex h with rfl | ⟨b', n, xs, ρs, ha, rfl, hl, hs⟩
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
            ResC w L D (σs[i], LocGeom.cfield ℓ n i) R ∧ ρs[i].er = R.er)
          fun i hi => by
            have hi' : i < ρs.length := by omega
            have hsi := hs i (by simpa using hi) hi'
            rw [List.getElem_map] at hsi
            obtain ⟨R, a, b⟩ := ResC.er_up σs[i] hsi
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

/-- (COMM-C). -/
theorem ResC.comm {σ σ' ρ : Share CAtom K B} {ℓ : Loc} (he : σ.er = σ'.er)
    (h : ResC w L D (σ, ℓ) ρ) : ∃ ρ', ResC w L D (σ', ℓ) ρ' ∧ ρ.er = ρ'.er := by
  obtain ⟨ρ₁, h₁, e₁⟩ := ResC.er_down h
  have h₁' : ResC w L D (σ.er, ℓ) ρ₁ := h₁
  rw [he] at h₁'
  obtain ⟨ρ', h', e'⟩ := ResC.er_up σ' h₁'
  exact ⟨ρ', h', e₁.trans e'⟩

end ResCLaws

section Up

variable {w : World} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

private theorem fields_up {σs ρ₁s ρs : List (Share CAtom K B)} {g : Nat → Loc}
    (hl₁ : ρ₁s.length = σs.length) (hl : ρs.length = σs.length)
    (ih : ∀ i (h : i < σs.length) (h' : i < ρ₁s.length) {R : Share CAtom K B},
      Res L D (σs[i], g i) R → ∃ R', Res L D (ρ₁s[i], g i) R' ∧ w ⊩ R' ≤ₕ R)
    (hs : ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length), Res L D (σs[i], g i) ρs[i]) :
    ∃ ys : List (Share CAtom K B), ys.length = ρ₁s.length ∧
      (∀ i (h₁ : i < ρ₁s.length) (h₂ : i < ys.length), Res L D (ρ₁s[i], g i) ys[i]) ∧
      List.Forall₂ (LeHf w) ys ρs := by
  obtain ⟨ys, hyl, hy⟩ := exists_list (n := ρ₁s.length)
    (P := fun i y => ∃ (h₁ : i < ρ₁s.length) (h₂ : i < ρs.length), Res L D (ρ₁s[i], g i) y ∧ w ⊩ y ≤ₕ ρs[i])
    fun i hi => by
      obtain ⟨R', h1, h2⟩ := ih i (by omega) hi (hs i (by omega) (by omega))
      exact ⟨R', hi, by omega, h1, h2⟩
  refine ⟨ys, hyl, fun i h₁ h₂ => (hy i h₂).2.2.1, List.forall₂_iff_get.2 ⟨by omega, fun i h₁ h₂ => ?_⟩⟩
  exact (hy i h₁).2.2.2

/-- UP: an unfolding of `c` is matched, below it, by an unfolding of any consistent unfolding of `c`. -/
theorem ResC.up (hD : ∀ a, D a → a ∈ w.dead) (hfun : ∀ t c₁ c₂, L t c₁ → L t c₂ → c₁ = c₂)
    {c : Share CAtom K B × Loc} {c₁ R : Share CAtom K B} (h₁ : ResC w L D c c₁)
    (h₂ : Res L D c R) : ∃ R', Res L D (c₁, c.2) R' ∧ w ⊩ R' ≤ₕ R := by
  induction h₁ generalizing R with
  | keep => exact ⟨R, h₂, leHf_refl _ _⟩
  | tuple hl₁ _ ih =>
    obtain ⟨ρs, rfl, hl, hs⟩ := ResF.inv_tuple h₂
    obtain ⟨ys, hyl, hy, hle⟩ := fields_up hl₁ hl (fun i h h' _ hR => ih i h h' hR) hs
    exact ⟨_, .tuple hyl hy, leHf_tuple hle⟩
  | con hl₁ _ ih =>
    obtain ⟨ρs, rfl, hl, hs⟩ := ResF.inv_con h₂
    obtain ⟨ys, hyl, hy, hle⟩ := fields_up hl₁ hl (fun i h h' _ hR => ih i h h' hR) hs
    exact ⟨_, .con hyl hy, leHf_con hle⟩
  | ptr hy _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResF.inv_ptrAt hy h₂
    obtain ⟨R', h1, h2⟩ := ih h'
    exact ⟨_, .ptr hy h1, leHf_ptr (leHf_trans pin_leHf (leHf_trans h2 leHf_pin))⟩
  | pin _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResF.inv_pin h₂
    obtain ⟨R', h1, h2⟩ := ih h'
    exact ⟨_, .pin h1, leHf_trans pin_leHf (leHf_trans h2 leHf_pin)⟩
  | ex hl₁ _ ih =>
    obtain ⟨ρs, rfl, hl, hs⟩ := ResF.inv_exCon h₂
    obtain ⟨ys, hyl, hy, hle⟩ := fields_up hl₁ hl (fun i h h' _ hR => ih i h h' hR) hs
    exact ⟨_, .ex hyl hy, RawI.leHf_ex_con hle⟩
  | @edit C P σ R_C e ℓ _ ih =>
    rcases ResF.inv_edit h₂ with rfl | ⟨R₂, rfl, h'⟩ | ⟨R₂, Rσ, rfl, hd, h', hσ⟩
    · obtain ⟨R', h1, h2⟩ := ih (R := C) .keep
      exact ⟨_, .edit h1, leHf_edit_of h2 (leHf_refl _ _) (leHf_refl _ _) (fun _ _ => id) id⟩
    · obtain ⟨R', h1, h2⟩ := ih h'
      exact ⟨_, .edit h1, leHf_edit_of h2 (leHf_refl _ _) (leHf_refl _ _) (fun _ _ => id) id⟩
    · obtain ⟨R', h1, h2⟩ := ih h'
      exact ⟨_, .editD hd h1 hσ, leHf_edit_of h2 (leHf_refl _ _) (leHf_refl _ _) (fun _ _ => id) id⟩
  | @editD C P σ R_C R_σ e ℓ hd _ hσ ihC ihσ =>
    have hn : ∀ {R' : Share CAtom K B}, Res L D (R_σ, ℓ) R' → σ.isNone = true → R'.isNone = true := by
      intro R' h1 hs
      obtain ⟨L₀, rfl⟩ : ∃ L₀, σ = Share.none L₀ := by revert hs; cases σ <;> simp [Share.isNone]
      rw [ResF.inv_noneLeaf hσ.res] at h1; rw [ResF.inv_noneLeaf h1]; rfl
    rcases ResF.inv_edit h₂ with rfl | ⟨R₂, rfl, h'⟩ | ⟨R₂, Rσ, rfl, _, h', hσ'⟩
    · obtain ⟨R', h1, h2⟩ := ihC (R := C) .keep
      obtain ⟨Rs, h1s, h2s⟩ := ihσ (R := σ) .keep
      exact ⟨_, .editD hd h1 h1s, leHf_edit_of h2 (leHf_refl _ _) h2s (fun _ _ => id) (hn h1s)⟩
    · obtain ⟨R', h1, h2⟩ := ihC h'
      obtain ⟨Rs, h1s, h2s⟩ := ihσ (R := σ) .keep
      exact ⟨_, .editD hd h1 h1s, leHf_edit_of h2 (leHf_refl _ _) h2s (fun _ _ => id) (hn h1s)⟩
    · obtain ⟨R', h1, h2⟩ := ihC h'
      obtain ⟨Rs, h1s, h2s⟩ := ihσ hσ'
      exact ⟨_, .editD hd h1 h1s, leHf_edit_of h2 (leHf_refl _ _) h2s (fun _ _ => id)
        fun hR => hn h1s (ResF.none_inv hσ' hR)⟩
  | claim hd hc hl _ _ _ hcons ih =>
    subst hl
    rcases ResF.inv_none h₂ with rfl | ⟨c'', _, hc'', _, _, _, h'⟩
    · obtain ⟨R₀, h₀, hle⟩ := hcons
      obtain ⟨R', h1, h2⟩ := ih h₀
      have hdead : Worlds.dead w _ = true := IslandsReal.dead_iff.2 (hD _ hd)
      exact ⟨R', h1, (leHf_loan_dead hdead).2 (leHf_trans h2 hle)⟩
    · obtain rfl := hfun _ _ _ hc'' hc
      exact ih h'
  | lend _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResF.inv_show h₂
    obtain ⟨R', h1, h2⟩ := ih h'
    exact ⟨_, .lend h1, leHf_show_same h2⟩
  | @rd ρ ρ₁ a L₀ ℓ _ ih =>
    rcases ResF.inv_read h₂ with rfl | ⟨ρ₂, L₁, _, e, rfl, h'⟩
    · obtain ⟨R', h1, h2⟩ := ih (R := ρ) .keep
      exact ⟨_, .rd rfl h1, leHf_read (leHf_leR h2) fun _ _ => id⟩
    · cases e
      obtain ⟨R', h1, h2⟩ := ih h'
      exact ⟨_, .rd rfl h1, leHf_read (leHf_leR h2) fun _ _ => id⟩

end Up

section DiaC

variable {w : World} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

/-- (DIA-C). -/
theorem ResC.dia (hfun : ∀ t c₁ c₂, L t c₁ → L t c₂ → c₁ = c₂) {c : Share CAtom K B × Loc}
    {R₁ R₂ : Share CAtom K B} (h₁ : ResC w L D c R₁) (h₂ : Res L D c R₂) :
    ∃ R, ResC w L D (R₂, c.2) R ∧ Res L D (R₁, c.2) R := by
  induction h₁ generalizing R₂ with
  | keep => exact ⟨R₂, .keep, h₂⟩
  | @tuple σs ρs ℓ hl _ ih =>
    obtain ⟨ρs₂, rfl, hl₂, hs₂⟩ := ResF.inv_tuple h₂
    obtain ⟨Rs, hR, hRs⟩ := exists_list (n := σs.length)
      (P := fun i R => ∀ (h₁ : i < ρs.length) (h₂ : i < ρs₂.length),
        ResC w L D (ρs₂[i], LocGeom.field ℓ i) R ∧ Res L D (ρs[i], LocGeom.field ℓ i) R)
      fun i hi => by
        obtain ⟨R, a, b⟩ := ih i hi (by omega) (hs₂ i hi (by omega))
        exact ⟨R, fun _ _ => ⟨a, b⟩⟩
    exact ⟨.tuple Rs, .tuple (by omega) fun i h h' => (hRs i h' (by omega) h).1,
      .tuple (by omega) fun i h h' => (hRs i h' h (by omega)).2⟩
  | @con σs ρs b n ℓ hl _ ih =>
    obtain ⟨ρs₂, rfl, hl₂, hs₂⟩ := ResF.inv_con h₂
    obtain ⟨Rs, hR, hRs⟩ := exists_list (n := σs.length)
      (P := fun i R => ∀ (h₁ : i < ρs.length) (h₂ : i < ρs₂.length),
        ResC w L D (ρs₂[i], LocGeom.cfield ℓ n i) R ∧ Res L D (ρs[i], LocGeom.cfield ℓ n i) R)
      fun i hi => by
        obtain ⟨R, a, b⟩ := ih i hi (by omega) (hs₂ i hi (by omega))
        exact ⟨R, fun _ _ => ⟨a, b⟩⟩
    exact ⟨.variant b [(n, Rs)], .con (by omega) fun i h h' => (hRs i h' (by omega) h).1,
      .con (by omega) fun i h h' => (hRs i h' h (by omega)).2⟩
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
        ResC w L D (ρs₂[i], LocGeom.cfield ℓ n i) R ∧ Res L D (ρs[i], LocGeom.cfield ℓ n i) R)
      fun i hi => by
        obtain ⟨R, a, b⟩ := ih i hi (by omega) (hs₂ i hi (by omega))
        exact ⟨R, fun _ _ => ⟨a, b⟩⟩
    exact ⟨.ex ats (.variant b [(n, Rs)]), .ex (by omega) fun i h h' => (hRs i h' (by omega) h).1,
      .ex (by omega) fun i h h' => (hRs i h' h (by omega)).2⟩
  | edit h ih =>
    rcases ResF.inv_edit h₂ with rfl | ⟨R', rfl, h'⟩ | ⟨R', Rσ, rfl, hd, h', hσ⟩
    · exact ⟨_, .edit h, .keep⟩
    · obtain ⟨J, a, b⟩ := ih h'; exact ⟨_, .edit a, .edit b⟩
    · obtain ⟨J, a, b⟩ := ih h'; exact ⟨_, .edit a, .editD hd b hσ⟩
  | editD hd h hσ ih ihσ =>
    rcases ResF.inv_edit h₂ with rfl | ⟨R', rfl, h'⟩ | ⟨R', Rσ, rfl, _, h', hσ'⟩
    · exact ⟨_, .editD hd h hσ, .keep⟩
    · obtain ⟨J, a, b⟩ := ih h'; exact ⟨_, .editD hd a hσ, .edit b⟩
    · obtain ⟨J, a, b⟩ := ih h'
      obtain ⟨Jσ, a', b'⟩ := ihσ hσ'
      exact ⟨_, .editD hd a a', .editD hd b b'⟩
  | claim hd hc hl hL hn h hw ih =>
    rcases ResF.inv_none h₂ with rfl | ⟨c'', _, hc', _, _, _, h''⟩
    · exact ⟨_, .claim hd hc hl hL hn h hw, .keep⟩
    · obtain rfl := hfun _ _ _ hc hc'
      obtain ⟨J, a, b⟩ := ih h''
      subst hl
      exact ⟨J, a, b⟩
  | lend _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResF.inv_show h₂
    obtain ⟨J, a, b⟩ := ih h'
    exact ⟨_, .lend a, .lend b⟩
  | rd h ih =>
    rcases ResF.inv_read h₂ with rfl | ⟨ρ', L₀, _, e, rfl, h'⟩
    · exact ⟨_, .rd h, .keep⟩
    · cases e
      obtain ⟨J, a, b⟩ := ih h'
      exact ⟨_, .rd a, .rd rfl b⟩

end DiaC

/-- `NoClaimTop r_c r`: if the stored head is a claim, the unfolding kept it. -/
def NoClaimTop (r_c r : Share CAtom K B) : Prop := ∀ t P, r_c = .life .none t P → r = .life .none t P

section ResHead

variable {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

/-- RES-HEAD (i). -/
theorem ResF.head_variant {r_c : Share CAtom K B} {ℓ : Loc} {b : B} {alts : List (Nat × List (Share CAtom K B))}
    (h : ResF f L D (r_c, ℓ) (.variant b alts)) (hn : NoClaimTop r_c (.variant b alts)) :
    ∃ alts_c, r_c = .variant b alts_c ∧ alts_c.map Prod.fst = alts.map Prod.fst := by
  cases h with
  | keep => exact ⟨alts, rfl, rfl⟩
  | con => exact ⟨_, rfl, rfl⟩
  | claim => cases hn _ _ rfl

/-- RES-HEAD (ii). -/
theorem ResF.head_edit {r_c C P κ : Share CAtom K B} {e : Slot} {ℓ : Loc}
    (h : ResF f L D (r_c, ℓ) (.life (.edit C P) e κ)) (hn : NoClaimTop r_c (.life (.edit C P) e κ))
    (he : ¬ D e.atom) : ∃ C_c, r_c = .life (.edit C_c P) e κ ∧ ResF f L D (C_c, ℓ) C := by
  cases h with
  | keep => exact ⟨C, rfl, .keep⟩
  | edit h' => exact ⟨_, rfl, h'⟩
  | editD hd => exact absurd hd he
  | claim => cases hn _ _ rfl

/-- RES-HEAD (iii). -/
theorem ResF.head_read {r_c ρ σ : Share CAtom K B} {a : Slot} {ℓ : Loc}
    (h : ResF f L D (r_c, ℓ) (.life (.read ρ) a σ)) (hn : NoClaimTop r_c (.life (.read ρ) a σ)) :
    ∃ ρ_c, r_c = .life (.read ρ_c) a σ ∧ (ρ_c = ρ ∨ ResF f L D (ρ_c, ℓ) ρ) := by
  cases h with
  | keep => exact ⟨ρ, rfl, .inl rfl⟩
  | rd _ h' => exact ⟨_, rfl, .inr h'⟩
  | claim => cases hn _ _ rfl

/-- RES-HEAD (iv). -/
theorem ResF.head_tuple {r_c : Share CAtom K B} {ℓ : Loc} {ρs : List (Share CAtom K B)}
    (h : ResF f L D (r_c, ℓ) (.tuple ρs)) (hn : NoClaimTop r_c (.tuple ρs)) :
    ∃ ρs_c, r_c = .tuple ρs_c ∧ ρs_c.length = ρs.length := by
  cases h with
  | keep => exact ⟨ρs, rfl, rfl⟩
  | tuple hl => exact ⟨_, rfl, hl.symm⟩
  | claim => cases hn _ _ rfl

/-- RES-HEAD (v). -/
theorem ResF.head_ptr {r_c X : Share CAtom K B} {ℓ : Loc} {b : B} {y : Nat}
    (h : ResF f L D (r_c, ℓ) (.ptr b (.pin y X))) (hn : NoClaimTop r_c (.ptr b (.pin y X))) :
    ∃ X_c, r_c = .ptr b (.pin y X_c) ∧ X_c.layout = X.layout := by
  cases h with
  | keep => exact ⟨X, rfl, rfl⟩
  | ptr _ h' => exact ⟨_, rfl, ResF.layout h'⟩
  | claim => cases hn _ _ rfl

/-- RES-HEAD (vi). -/
theorem ResF.head_ex {r_c σ : Share CAtom K B} {ℓ : Loc} {ats : List CAtom}
    (h : ResF f L D (r_c, ℓ) (.ex ats σ)) (hn : NoClaimTop r_c (.ex ats σ)) :
    ∃ σ_c, r_c = .ex ats σ_c := by
  cases h with
  | keep => exact ⟨σ, rfl⟩
  | ex => exact ⟨_, rfl⟩
  | claim => cases hn _ _ rfl

end ResHead

end ResCore

end BorrowCheck.BL
