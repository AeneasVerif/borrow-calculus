module

public import BorrowCheck.BL.Sem.ResCoreUpLoc
public import BorrowCheck.BL.Sem.ResCoreSrcLoc
public import BorrowCheck.BL.Sem.IslandsReal

@[expose] public section

/-! L4: `ResLaws unf`, the laws of an unfolding of located codes that the readers use; the real unfolding `unfR`
    (the core's `Res`, location kept) and its instance `resLawsR`, with `unfC := ResC`, which is the instance at
    `Codes.unf`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Islands2 (Codes Laws)

/-- An unfolding of located codes, with its log and dead set. -/
abbrev UnfR (Loc K B : Type) :=
  (Slot → (Share CAtom K B × Loc) → Prop) → (Atom → Prop) → (Share CAtom K B × Loc) → (Share CAtom K B × Loc) → Prop

/-- Heads an unfolding never enters. -/
def Share.Rigid {K B : Type} : Share CAtom K B → Prop
  | .val _ | .empty _ | .none _ | .nom .. | .fn .. => True
  | _ => False

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]

class ResLaws (unf : UnfR Loc K B) where
  loc : ∀ {L D c R}, unf L D c R → R.2 = c.2
  refl : ∀ {L D} c, unf L D c c
  mono : ∀ {L L' D D' c R}, (∀ t c, L t c → L' t c) → (∀ a, D a → D' a) → unf L D c R → unf L' D' c R
  layout : ∀ {L D c R}, unf L D c R → c.1.layout = R.1.layout
  inv_rigid : ∀ {L D σ ℓ R}, Share.Rigid σ → unf L D (σ, ℓ) R → R = (σ, ℓ)
  inv_tuple : ∀ {L D σs ℓ R}, unf L D (.tuple σs, ℓ) R →
    ∃ ρs, R = (.tuple ρs, ℓ) ∧ ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length), unf L D (σs[i], LocGeom.field ℓ i) (ρs[i], LocGeom.field ℓ i)
  inv_variant : ∀ {L D b alts ℓ R}, unf L D (.variant b alts, ℓ) R →
    R = (.variant b alts, ℓ) ∨ ∃ n σs ρs, alts = [(n, σs)] ∧ R = (.variant b [(n, ρs)], ℓ) ∧
      ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length), unf L D (σs[i], LocGeom.cfield ℓ n i) (ρs[i], LocGeom.cfield ℓ n i)
  inv_ptr : ∀ {L D b σ ℓ R}, unf L D (.ptr b σ, ℓ) R →
    R = (.ptr b σ, ℓ) ∨ ∃ y X ℓ' ρ, σ = .pin y X ∧ LocGeom.addr ℓ' = y ∧ R = (.ptr b (.pin y ρ), ℓ) ∧
      unf L D (X, ℓ') (ρ, ℓ')
  inv_pin : ∀ {L D y σ ℓ R}, unf L D (.pin y σ, ℓ) R → ∃ ρ, R = (.pin y ρ, ℓ) ∧ unf L D (σ, ℓ) (ρ, ℓ)
  inv_ex : ∀ {L D ats σ ℓ R}, unf L D (.ex ats σ, ℓ) R →
    R = (.ex ats σ, ℓ) ∨ ∃ b n σs ρs, σ = .variant b [(n, σs)] ∧ R = (.ex ats (.variant b [(n, ρs)]), ℓ) ∧
      ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length), unf L D (σs[i], LocGeom.cfield ℓ n i) (ρs[i], LocGeom.cfield ℓ n i)
  inv_none : ∀ {L D t P ℓ R}, unf L D (.life .none t P, ℓ) R →
    R = (.life .none t P, ℓ) ∨ ∃ c', D t.atom ∧ L t c' ∧ c'.2 = ℓ ∧ R.1.layout = P.layout ∧ R.1.isNone = false ∧
      unf L D c' R
  inv_show : ∀ {L D t X ℓ R}, unf L D (.life .show t X, ℓ) R → ∃ ρ, R = (.life .show t ρ, ℓ) ∧ unf L D (X, ℓ) (ρ, ℓ)
  inv_edit : ∀ {L D C P e σ ℓ R}, unf L D (.life (.edit C P) e σ, ℓ) R →
    R = (.life (.edit C P) e σ, ℓ) ∨ (∃ R_C, R = (.life (.edit R_C P) e σ, ℓ) ∧ unf L D (C, ℓ) (R_C, ℓ)) ∨
      ∃ R_C R_σ, R = (.life (.edit R_C P) e R_σ, ℓ) ∧ D e.atom ∧ unf L D (C, ℓ) (R_C, ℓ) ∧ unf L D (σ, ℓ) (R_σ, ℓ)
  inv_read : ∀ {L D ρ a σ ℓ R}, unf L D (.life (.read ρ) a σ, ℓ) R →
    R = (.life (.read ρ) a σ, ℓ) ∨ ∃ ρ' L₀, σ = .none L₀ ∧ R = (.life (.read ρ') a (.none L₀), ℓ) ∧
      unf L D (ρ, ℓ) (ρ', ℓ)
  head_edit : ∀ {L D r_c C P e κ ℓ}, unf L D (r_c, ℓ) (.life (.edit C P) e κ, ℓ) →
    NoClaimTop r_c (.life (.edit C P) e κ) → ¬ D e.atom →
    ∃ C_c, r_c = .life (.edit C_c P) e κ ∧ unf L D (C_c, ℓ) (C, ℓ)
  head_read : ∀ {L D r_c ρ a σ ℓ}, unf L D (r_c, ℓ) (.life (.read ρ) a σ, ℓ) → NoClaimTop r_c (.life (.read ρ) a σ) →
    ∃ ρ_c, r_c = .life (.read ρ_c) a σ ∧ unf L D (ρ_c, ℓ) (ρ, ℓ)
  unpin : ∀ {L D} {d : CAtom → Bool} {c R}, (∀ e : Slot, D e.atom → d e = true) → unf L D c R → ¬ c.1.LoanTop d →
    unf L D (c.1.unpin, c.2) (R.1.unpin, c.2)
  gap : ∀ {L D} {d : CAtom → Bool} {c R}, (∀ e : Slot, D e.atom → d e = true) → unf L D c R →
    c.1.dnf d = true → c.1.Gap d → R.1.Gap d
  con_edit : ∀ {L D C P e σ ℓ R_C}, unf L D (C, ℓ) (R_C, ℓ) →
    unf L D (.life (.edit C P) e σ, ℓ) (.life (.edit R_C P) e σ, ℓ)
  con_ptr : ∀ {L D b y X ρ ℓ'}, unf L D (X, ℓ') (ρ, ℓ') → LocGeom.addr ℓ' = y →
    ∀ ℓ, unf L D (.ptr b (.pin y X), ℓ) (.ptr b (.pin y ρ), ℓ)
  con_tuple : ∀ {L D σs ρs ℓ}, ρs.length = σs.length →
    (∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length), unf L D (σs[i], LocGeom.field ℓ i) (ρs[i], LocGeom.field ℓ i)) →
    unf L D (.tuple σs, ℓ) (.tuple ρs, ℓ)
  con_con : ∀ {L D b n σs ρs ℓ}, ρs.length = σs.length →
    (∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length),
      unf L D (σs[i], LocGeom.cfield ℓ n i) (ρs[i], LocGeom.cfield ℓ n i)) →
    unf L D (.variant b [(n, σs)], ℓ) (.variant b [(n, ρs)], ℓ)
  con_pin : ∀ {L D y σ ρ ℓ}, unf L D (σ, ℓ) (ρ, ℓ) → unf L D (.pin y σ, ℓ) (.pin y ρ, ℓ)
  con_ex : ∀ {L D ats b n σs ρs ℓ}, ρs.length = σs.length →
    (∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length),
      unf L D (σs[i], LocGeom.cfield ℓ n i) (ρs[i], LocGeom.cfield ℓ n i)) →
    unf L D (.ex ats (.variant b [(n, σs)]), ℓ) (.ex ats (.variant b [(n, ρs)]), ℓ)
  con_editD : ∀ {L D C P e σ R_C R ℓ}, D e.atom → unf L D (C, ℓ) (R_C, ℓ) → unf L D (σ, ℓ) (R, ℓ) →
    unf L D (.life (.edit C P) e σ, ℓ) (.life (.edit R_C P) e R, ℓ)
  con_lend : ∀ {L D s X R ℓ}, unf L D (X, ℓ) (R, ℓ) → unf L D (.life .show s X, ℓ) (.life .show s R, ℓ)
  isNone_false : ∀ {L D c R}, unf L D c R → c.1.isNone = false → R.1.isNone = false

namespace ResLaws

variable {unf : UnfR Loc K B} [ResLaws unf] {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

theorem inv_con {σs : List (Share CAtom K B)} {b : B} {n : Nat} {ℓ : Loc} {R : Share CAtom K B × Loc}
    (h : unf L D (.variant b [(n, σs)], ℓ) R) :
    ∃ ρs, R = (.variant b [(n, ρs)], ℓ) ∧ ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length),
        unf L D (σs[i], LocGeom.cfield ℓ n i) (ρs[i], LocGeom.cfield ℓ n i) := by
  rcases inv_variant h with rfl | ⟨n', σs', ρs, e, rfl, hl, hs⟩
  · exact ⟨σs, rfl, rfl, fun _ _ _ => refl _⟩
  · simp only [List.cons.injEq, Prod.mk.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨ρs, rfl, hl, hs⟩

theorem inv_exCon {ats : List CAtom} {σs : List (Share CAtom K B)} {b : B} {n : Nat} {ℓ : Loc}
    {R : Share CAtom K B × Loc} (h : unf L D (.ex ats (.variant b [(n, σs)]), ℓ) R) :
    ∃ ρs, R = (.ex ats (.variant b [(n, ρs)]), ℓ) ∧ ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length),
        unf L D (σs[i], LocGeom.cfield ℓ n i) (ρs[i], LocGeom.cfield ℓ n i) := by
  rcases inv_ex h with rfl | ⟨b', n', σs', ρs, e, rfl, hl, hs⟩
  · exact ⟨σs, rfl, rfl, fun _ _ _ => refl _⟩
  · simp only [Share.variant.injEq, List.cons.injEq, Prod.mk.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨ρs, rfl, hl, hs⟩

theorem inv_ptrAt {σ : Share CAtom K B} {b : B} {y : Nat} {ℓ ℓ' : Loc} {R : Share CAtom K B × Loc}
    (hy : LocGeom.addr ℓ' = y) (h : unf L D (.ptr b (.pin y σ), ℓ) R) :
    ∃ ρ, R = (.ptr b (.pin y ρ), ℓ) ∧ unf L D (σ, ℓ') (ρ, ℓ') := by
  rcases inv_ptr h with rfl | ⟨y', X, ℓ'', ρ, e, hy', rfl, h'⟩
  · exact ⟨σ, rfl, refl _⟩
  · cases e
    obtain rfl := LocGeom.addr_inj (hy'.trans hy.symm)
    exact ⟨ρ, rfl, h'⟩

theorem inv_noneLeaf {L₀ : Layout B} {ℓ : Loc} {R : Share CAtom K B × Loc} (h : unf L D (.none L₀, ℓ) R) :
    R = (.none L₀, ℓ) := inv_rigid trivial h

/-- RES-KINDS: a live continuation is never entered. -/
theorem kinds_live {C P σ : Share CAtom K B} {e : Slot} {ℓ : Loc} {R : Share CAtom K B × Loc} (he : ¬ D e.atom)
    (h : unf L D (.life (.edit C P) e σ, ℓ) R) :
    ∃ R_C, R = (.life (.edit R_C P) e σ, ℓ) ∧ unf L D (C, ℓ) (R_C, ℓ) := by
  rcases inv_edit h with rfl | h' | ⟨_, _, _, hd, _⟩
  · exact ⟨C, rfl, refl _⟩
  · exact h'
  · exact absurd hd he

/-- RES-KINDS: an unpinned pointee is never entered. -/
theorem kinds_unpinned {σ : Share CAtom K B} {b : B} {ℓ : Loc} {R : Share CAtom K B × Loc}
    (hp : ∀ y X, σ ≠ .pin y X) (h : unf L D (.ptr b σ, ℓ) R) : R = (.ptr b σ, ℓ) := by
  rcases inv_ptr h with e | ⟨y, X, _, _, e, _⟩
  · exact e
  · exact absurd e (hp y X)

end ResLaws

/-- The head of the unfolding at the source head `σ₀` of a normal code (`SrcHead` over `unf`). -/
def SrcHeadU (unf : UnfR Loc K B) (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop) (d : CAtom → Bool)
    (ℓ : Loc) : Share CAtom K B → Share CAtom K B → Prop
  | .tuple σs, R => ∃ ρs, R = .tuple ρs ∧ ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length), unf L D (σs[i], LocGeom.field ℓ i) (ρs[i], LocGeom.field ℓ i)
  | .variant b alts, R => R = .variant b alts ∨ ∃ n σs ρs, alts = [(n, σs)] ∧ R = .variant b [(n, ρs)] ∧
      ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length),
        unf L D (σs[i], LocGeom.cfield ℓ n i) (ρs[i], LocGeom.cfield ℓ n i)
  | .ptr b (.pin y X), R => ∀ ℓ', LocGeom.addr ℓ' = y → ∃ ρ, R = .ptr b (.pin y ρ) ∧ unf L D (X, ℓ') (ρ, ℓ')
  | .life .none t P, R => d t = false ∧ R = .life .none t P
  | .life .show s X, R => d s = false ∧ ∃ ρ, R = .life .show s ρ ∧ unf L D (X, ℓ) (ρ, ℓ)
  | .life (.edit C P) e κ, R =>
      (d e = false ∧ ∃ R_C, R = .life (.edit R_C P) e κ ∧ unf L D (C, ℓ) (R_C, ℓ)) ∨
      (d e = true ∧ κ.silent d = true ∧
        ∃ R_C R_κ, R = .life (.edit R_C P) e R_κ ∧ unf L D (C, ℓ) (R_C, ℓ) ∧ unf L D (κ, ℓ) (R_κ, ℓ))
  | .life (.read ρ) a κ, R => R = .life (.read ρ) a κ ∨
      ∃ ρ' L₀, κ = .none L₀ ∧ R = .life (.read ρ') a (.none L₀) ∧ unf L D (ρ, ℓ) (ρ', ℓ)
  | .pin _ _, _ => False
  | .ex ats σ, R => R = .ex ats σ ∨ ∃ b n σs ρs, σ = .variant b [(n, σs)] ∧
      R = .ex ats (.variant b [(n, ρs)]) ∧ ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length),
        unf L D (σs[i], LocGeom.cfield ℓ n i) (ρs[i], LocGeom.cfield ℓ n i)
  | σ, R => R = σ

namespace ResLaws

variable {unf : UnfR Loc K B} [ResLaws unf] {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

private theorem fst_of {σ : Share CAtom K B} {ℓ : Loc} {R : Share CAtom K B × Loc} (h : R = (σ, ℓ)) : R.1 = σ := by
  subst h; rfl

theorem srcHeadU_of {d : CAtom → Bool} (hD : ∀ e : Slot, D e.atom → d e = true) {σ₀ : Share CAtom K B}
    {R₀ : Share CAtom K B × Loc} {ℓ : Loc}
    (hp : ∀ x τ, σ₀ ≠ .pin x τ) (ha : ¬ σ₀.LoanTop d) (hs : RawI.stripD d σ₀ = σ₀)
    (h : unf L D (σ₀, ℓ) R₀) : SrcHeadU unf L D d ℓ σ₀ R₀.1 := by
  cases σ₀ with
  | val k => exact fst_of (inv_rigid trivial h)
  | empty L₀ => exact fst_of (inv_rigid trivial h)
  | none L₀ => exact fst_of (inv_rigid trivial h)
  | nom b k ats σs => exact fst_of (inv_rigid trivial h)
  | fn n ats b => exact fst_of (inv_rigid trivial h)
  | pin x τ => exact (hp x τ rfl).elim
  | ex ats σ' =>
    rcases inv_ex h with rfl | ⟨b, n, σs, ρs, e, rfl, hl, hs⟩
    · exact .inl rfl
    · exact .inr ⟨b, n, σs, ρs, e, rfl, hl, hs⟩
  | tuple σs =>
    obtain ⟨ρs, rfl, hl, hs⟩ := inv_tuple h
    exact ⟨ρs, rfl, hl, hs⟩
  | variant b alts =>
    rcases inv_variant h with rfl | ⟨n, σs, ρs, e, rfl, hl, hs⟩
    · exact .inl rfl
    · exact .inr ⟨n, σs, ρs, e, rfl, hl, hs⟩
  | ptr b X =>
    cases X with
    | pin y X =>
      intro ℓ' hy
      obtain ⟨ρ, rfl, h'⟩ := inv_ptrAt hy h
      exact ⟨ρ, rfl, h'⟩
    | val _ | empty _ | tuple _ | variant _ _ | ptr _ _ | none _ | life _ _ _ | nom _ _ _ _ | fn _ _ _ | ex _ _ =>
      exact fst_of (kinds_unpinned (fun _ _ e => by cases e) h)
  | life π a κ =>
    cases π with
    | none =>
      have hda : d a = false := by simpa [Share.LoanTop, Share.unpin] using ha
      refine ⟨hda, ?_⟩
      rcases inv_none h with e | ⟨_, hd, _⟩
      · exact fst_of e
      · simp [hD _ hd] at hda
    | «show» =>
      have hda : d a = false := by simpa [Share.LoanTop, Share.unpin] using ha
      obtain ⟨ρ, rfl, h'⟩ := inv_show h
      exact ⟨hda, ρ, rfl, h'⟩
    | edit C P =>
      cases hda : d a
      · obtain ⟨R_C, rfl, h'⟩ := kinds_live (fun hd => by simp [hD _ hd] at hda) h
        exact .inl ⟨hda, R_C, rfl, h'⟩
      · have hsil : κ.silent d = true := by
          cases hk : κ.silent d
          · simp only [RawI.stripD, hda, hk, and_self, ite_true] at hs
            exact (stripD_ne_edit hs).elim
          · rfl
        refine .inr ⟨hda, hsil, ?_⟩
        rcases inv_edit h with rfl | ⟨R_C, rfl, hC⟩ | ⟨R_C, Rκ, rfl, _, hC, hκ⟩
        · exact ⟨C, κ, rfl, refl _, refl _⟩
        · exact ⟨R_C, κ, rfl, hC, refl _⟩
        · exact ⟨R_C, Rκ, rfl, hC, hκ⟩
    | read ρ =>
      rcases inv_read h with rfl | ⟨ρ', L₀, hκ, rfl, h'⟩
      · exact .inl rfl
      · exact .inr ⟨ρ', L₀, hκ, rfl, h'⟩

end ResLaws

section Real

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]

/-- The real unfolding. -/
def unfR : UnfR Loc K B := fun L D c R => R.2 = c.2 ∧ Res L D c R.1

variable {L L' : Slot → (Share CAtom K B × Loc) → Prop} {D D' : Atom → Prop}

private theorem unfR_eta {σ : Share CAtom K B} {ℓ : Loc} {R : Share CAtom K B × Loc} (h : unfR L D (σ, ℓ) R) :
    R = (R.1, ℓ) := Prod.ext rfl h.1

theorem unfR_inv_rigid {σ : Share CAtom K B} {ℓ : Loc} {R : Share CAtom K B × Loc} (hr : Share.Rigid σ)
    (h : unfR L D (σ, ℓ) R) : R = (σ, ℓ) := by
  obtain ⟨R, ℓ'⟩ := R
  obtain ⟨e, h⟩ := h
  dsimp only at e h; subst e
  cases σ <;> (try exact hr.elim) <;> cases h <;> rfl

instance resLawsR : ResLaws (unfR (Loc := Loc) (K := K) (B := B)) where
  loc h := h.1
  refl _ := ⟨rfl, .keep⟩
  mono hL hD h := unfF_mono hL hD h
  layout h := h.2.layout
  inv_rigid hr h := unfR_inv_rigid hr h
  inv_tuple h := by
    rw [unfR_eta h]
    obtain ⟨ρs, e, hl, hs⟩ := ResF.inv_tuple h.2
    exact ⟨ρs, by rw [e], hl, fun i h₁ h₂ => ⟨rfl, hs i h₁ h₂⟩⟩
  inv_variant h := by
    rw [unfR_eta h]
    rcases ResF.inv_variant h.2 with e | ⟨n, σs, ρs, ea, e, hl, hs⟩
    · exact .inl (by rw [e])
    · exact .inr ⟨n, σs, ρs, ea, by rw [e], hl, fun i h₁ h₂ => ⟨rfl, hs i h₁ h₂⟩⟩
  inv_ptr h := by
    rw [unfR_eta h]
    rcases ResF.inv_ptr h.2 with e | ⟨y, X, ℓ', ρ, eσ, hy, e, h'⟩
    · exact .inl (by rw [e])
    · exact .inr ⟨y, X, ℓ', ρ, eσ, hy, by rw [e], ⟨rfl, h'⟩⟩
  inv_pin h := by
    rw [unfR_eta h]
    obtain ⟨ρ, e, h'⟩ := ResF.inv_pin h.2
    exact ⟨ρ, by rw [e], ⟨rfl, h'⟩⟩
  inv_ex h := by
    rw [unfR_eta h]
    rcases ResF.inv_ex h.2 with e | ⟨b, n, σs, ρs, eσ, e, hl, hs⟩
    · exact .inl (by rw [e])
    · exact .inr ⟨b, n, σs, ρs, eσ, by rw [e], hl, fun i h₁ h₂ => ⟨rfl, hs i h₁ h₂⟩⟩
  inv_none {L D t P ℓ R} h := by
    rcases ResF.inv_none h.2 with e | ⟨c', hd, hL, hl, hlay, hn, h'⟩
    · rw [unfR_eta h]; exact .inl (by rw [e])
    · exact .inr ⟨c', hd, hL, hl, hlay, hn, ⟨h.1.trans hl.symm, h'⟩⟩
  inv_show h := by
    rw [unfR_eta h]
    obtain ⟨ρ, e, h'⟩ := ResF.inv_show h.2
    exact ⟨ρ, by rw [e], ⟨rfl, h'⟩⟩
  inv_edit h := by
    rw [unfR_eta h]
    rcases ResF.inv_edit h.2 with e | ⟨R_C, e, hC⟩ | ⟨R_C, R_σ, e, hd, hC, hσ⟩
    · exact .inl (by rw [e])
    · exact .inr (.inl ⟨R_C, by rw [e], ⟨rfl, hC⟩⟩)
    · exact .inr (.inr ⟨R_C, R_σ, by rw [e], hd, ⟨rfl, hC⟩, ⟨rfl, hσ⟩⟩)
  inv_read h := by
    rw [unfR_eta h]
    rcases ResF.inv_read h.2 with e | ⟨ρ', L₀, -, eσ, e, h'⟩
    · exact .inl (by rw [e])
    · exact .inr ⟨ρ', L₀, eσ, by rw [e], ⟨rfl, h'⟩⟩
  head_edit h hn he := by
    obtain ⟨C_c, e, h'⟩ := ResF.head_edit h.2 hn he
    exact ⟨C_c, e, ⟨rfl, h'⟩⟩
  head_read h hn := by
    obtain ⟨ρ_c, e, h' | h'⟩ := ResF.head_read h.2 hn
    · exact ⟨ρ_c, e, by subst h'; exact ⟨rfl, .keep⟩⟩
    · exact ⟨ρ_c, e, ⟨rfl, h'⟩⟩
  unpin hD h ha := ⟨rfl, ResF.unpin hD h.2 ha⟩
  gap hD h hn hg := ResF.gap hD h.2 hn hg
  con_edit h := ⟨rfl, .edit h.2⟩
  con_ptr h hy _ := ⟨rfl, .ptr hy h.2⟩
  con_tuple hl hs := ⟨rfl, .tuple hl fun i h₁ h₂ => (hs i h₁ h₂).2⟩
  con_con hl hs := ⟨rfl, .con hl fun i h₁ h₂ => (hs i h₁ h₂).2⟩
  con_pin h := ⟨rfl, .pin h.2⟩
  con_ex hl hs := ⟨rfl, .ex hl fun i h₁ h₂ => (hs i h₁ h₂).2⟩
  con_editD hd h₁ h₂ := ⟨rfl, .editD hd h₁.2 h₂.2⟩
  con_lend h := ⟨rfl, .lend h.2⟩
  isNone_false {L D c R} h hn := by
    obtain ⟨R, ℓ⟩ := R
    obtain ⟨-, h⟩ := h
    cases hr : R.isNone
    · rfl
    · rw [ResF.none_inv h hr] at hn; cases hn

end Real

variable [DecidableEq Loc] [DecidableEq K] [DecidableEq B]

/-- The unfolding of the located codes is the real one. -/
instance : ResLaws (Codes.unf (W := World) (C := RawI.LCode Loc K B)) := resLawsR

end BorrowCheck.BL.ResCore
