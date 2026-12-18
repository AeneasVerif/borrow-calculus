module

public import BorrowCheck.BL.Sem.SatLawsLoc

@[expose] public noncomputable section

/-! L4, located: NLe-CONG — `NLe` is a congruence for the one-hole contexts of the splits, from the constructors and
    inversions of `ResLaws`; and the pulls of a dead claim and a dead lender in `NLe` form. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open Islands2 (Codes Laws)
open ResCore (ResLaws)

variable {GF : BundledGFunctors} {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)]
  [ResLaws (Codes.unf (W := World) (C := LCode Loc K B))]

local notation "T" => tProp GF (LCode Loc K B)

variable {L₀ : Slot → LCode Loc K B → Prop} {D₀ : Atom → Prop} {w : World}

private theorem eta {L : Slot → LCode Loc K B → Prop} {D : Atom → Prop} {c R : LCode Loc K B}
    (h : Codes.unf (W := World) L D c R) : R = (R.1, c.2) := by
  have e : R.2 = c.2 := ResLaws.loc h
  exact Prod.ext rfl e

private theorem unf_at {L : Slot → LCode Loc K B → Prop} {D : Atom → Prop} {c R : LCode Loc K B}
    (h : Codes.unf (W := World) L D c R) : ∃ r, R = (r, c.2) := ⟨R.1, eta h⟩

private theorem le_of {v : World} {R' R : LCode Loc K B} (e : R'.2 = R.2) (h : v ⊩ R'.1 ≤ₕ R.1) :
    Codes.le (W := World) v R' R := ⟨e, h⟩

/-- Under a pin. -/
theorem unfLe_pin {y : Nat} {σ' σ : Share CAtom K B} {ℓ : Loc}
    (h : UnfLe L₀ D₀ w ((σ', ℓ) : LCode Loc K B) (σ, ℓ)) :
    UnfLe L₀ D₀ w ((.pin y σ', ℓ) : LCode Loc K B) (.pin y σ, ℓ) := fun L D hL hF hD hd R hR => by
  obtain ⟨ρ, rfl, hρ⟩ := ResLaws.inv_pin hR
  obtain ⟨R'', h'', hle⟩ := h L D hL hF hD hd _ hρ
  obtain ⟨_, rfl⟩ := unf_at h''
  exact ⟨_, ResLaws.con_pin h'', fun v hv => le_of rfl
    (leHf_trans pin_leHf (leHf_trans (hle v hv).2 leHf_pin))⟩

/-- A pin added on the left. -/
theorem unfLe_pinL {y : Nat} {σ' σ : Share CAtom K B} {ℓ : Loc}
    (h : UnfLe L₀ D₀ w ((σ', ℓ) : LCode Loc K B) (σ, ℓ)) :
    UnfLe L₀ D₀ w ((.pin y σ', ℓ) : LCode Loc K B) (σ, ℓ) := fun L D hL hF hD hd R hR => by
  obtain ⟨R'', h'', hle⟩ := h L D hL hF hD hd _ hR
  obtain ⟨_, rfl⟩ := unf_at h''
  exact ⟨_, ResLaws.con_pin h'', fun v hv => le_of (hle v hv).1 (leHf_trans pin_leHf (hle v hv).2)⟩

/-- Out of a pin. -/
theorem unfLe_unpin {y : Nat} {σ' σ : Share CAtom K B} {ℓ : Loc}
    (h : UnfLe L₀ D₀ w ((.pin y σ', ℓ) : LCode Loc K B) (.pin y σ, ℓ)) :
    UnfLe L₀ D₀ w ((σ', ℓ) : LCode Loc K B) (σ, ℓ) := fun L D hL hF hD hd R hR => by
  obtain ⟨_, rfl⟩ := unf_at hR
  obtain ⟨R'', h'', hle⟩ := h L D hL hF hD hd _ (ResLaws.con_pin hR)
  obtain ⟨ρ, rfl, hρ⟩ := ResLaws.inv_pin h''
  exact ⟨_, hρ, fun v hv => le_of rfl (leHf_trans leHf_pin (leHf_trans (hle v hv).2 pin_leHf))⟩

/-- Under a pointer with a pinned pointee. -/
theorem unfLe_ptr {b : B} {y : Nat} {X' X : Share CAtom K B} {ℓ ℓ' : Loc} (hy : LocGeom.addr ℓ' = y)
    (h : UnfLe L₀ D₀ w ((X', ℓ') : LCode Loc K B) (X, ℓ')) :
    UnfLe L₀ D₀ w ((.ptr b (.pin y X'), ℓ) : LCode Loc K B) (.ptr b (.pin y X), ℓ) := fun L D hL hF hD hd R hR => by
  obtain ⟨ρ, rfl, hρ⟩ := ResLaws.inv_ptrAt hy hR
  obtain ⟨R'', h'', hle⟩ := h L D hL hF hD hd _ hρ
  obtain ⟨_, rfl⟩ := unf_at h''
  exact ⟨_, ResLaws.con_ptr h'' hy ℓ, fun v hv => le_of rfl
    (leHf_ptr (leHf_trans pin_leHf (leHf_trans (hle v hv).2 leHf_pin)) (.inr rfl))⟩

/-- The continuation of an edit node whose atom is dead. -/
theorem unfLe_editK {C P X' X : Share CAtom K B} {e : Slot} {ℓ : Loc} (he : D₀ e.atom) (hn : X.isNone = false)
    (h : UnfLe L₀ D₀ w ((X', ℓ) : LCode Loc K B) (X, ℓ)) :
    UnfLe L₀ D₀ w ((.life (.edit C P) e X', ℓ) : LCode Loc K B) (.life (.edit C P) e X, ℓ) :=
  fun L D hL hF hD hd R hR => by
  have key : ∀ R_C R_X, Codes.unf (W := World) L D ((C, ℓ) : LCode Loc K B) (R_C, ℓ) →
      Codes.unf (W := World) L D ((X, ℓ) : LCode Loc K B) (R_X, ℓ) →
      ∃ R', Codes.unf (W := World) L D ((.life (.edit C P) e X', ℓ) : LCode Loc K B) R' ∧
        ∀ v, w ≤ v → Codes.le (W := World) v R' ((.life (.edit R_C P) e R_X, ℓ) : LCode Loc K B) := by
    intro R_C R_X hC hX
    obtain ⟨R'', h'', hle⟩ := h L D hL hF hD hd _ hX
    obtain ⟨_, rfl⟩ := unf_at h''
    have hnX : R_X.isNone = false := ResLaws.isNone_false hX hn
    exact ⟨_, ResLaws.con_editD (hD _ he) hC h'', fun v hv => le_of rfl
      (leHf_edit_of (leHf_refl _ _) (leHf_refl _ _) (hle v hv).2 (fun _ _ h => h)
        fun h => absurd (h.symm.trans hnX) (by decide))⟩
  rcases ResLaws.inv_edit hR with rfl | ⟨R_C, rfl, hC⟩ | ⟨R_C, R_σ, rfl, -, hC, hσ⟩
  · exact key C X (ResLaws.refl _) (ResLaws.refl _)
  · exact key R_C X hC (ResLaws.refl _)
  · exact key R_C R_σ hC hσ

/-- An edit node whose atom is dead, dropped. -/
theorem unfLe_editDead {C P X : Share CAtom K B} {e : Slot} {ℓ : Loc} (he : D₀ e.atom) :
    UnfLe L₀ D₀ w ((X, ℓ) : LCode Loc K B) (.life (.edit C P) e X, ℓ) := fun L D _ _ hD hd R hR => by
  have hv' : ∀ {R_C R_σ : Share CAtom K B}, (∀ v, w ≤ v → v ⊩ R_σ ≤ₕ .life (.edit R_C P) e R_σ) :=
    fun {_ _} v hv => leHf_edit_dead (IslandsReal.dead_iff.2 (Islands.IWorld.dead_mono hv (hd _ (hD _ he))))
      (leHf_refl _ _)
  rcases ResLaws.inv_edit hR with rfl | ⟨R_C, rfl, -⟩ | ⟨R_C, R_σ, rfl, -, -, hσ⟩
  · exact ⟨_, ResLaws.refl _, fun v h => le_of rfl (hv' v h)⟩
  · exact ⟨_, ResLaws.refl _, fun v h => le_of rfl (hv' v h)⟩
  · exact ⟨_, hσ, fun v h => le_of rfl (hv' v h)⟩

/-- Under a lender. -/
theorem unfLe_lend {s : Slot} {X' X : Share CAtom K B} {ℓ : Loc}
    (h : UnfLe L₀ D₀ w ((X', ℓ) : LCode Loc K B) (X, ℓ)) :
    UnfLe L₀ D₀ w ((.life .show s X', ℓ) : LCode Loc K B) (.life .show s X, ℓ) := fun L D hL hF hD hd R hR => by
  obtain ⟨ρ, rfl, hρ⟩ := ResLaws.inv_show hR
  obtain ⟨R'', h'', hle⟩ := h L D hL hF hD hd _ hρ
  obtain ⟨_, rfl⟩ := unf_at h''
  exact ⟨_, ResLaws.con_lend h'', fun v hv => le_of rfl (leHf_show_same (hle v hv).2)⟩

/-- A dead lender gives way to what it lent. -/
theorem unfLe_lendDead {s : Slot} {X : Share CAtom K B} {ℓ : Loc} (hs : D₀ s.atom) :
    UnfLe L₀ D₀ w ((X, ℓ) : LCode Loc K B) (.life .show s X, ℓ) := fun L D _ _ hD hd R hR => by
  obtain ⟨ρ, rfl, hρ⟩ := ResLaws.inv_show hR
  exact ⟨_, hρ, fun v hv => le_of rfl
    ((leHf_show_dead (IslandsReal.dead_iff.2 (Islands.IWorld.dead_mono hv (hd _ (hD _ hs))))).2 (leHf_refl _ _))⟩

private theorem forall₂_set {w : World} : ∀ {ρs : List (Share CAtom K B)} {i : Nat} {r : Share CAtom K B},
    (∀ h : i < ρs.length, w ⊩ r ≤ₕ ρs[i]) → List.Forall₂ (LeHf w) (ρs.set i r) ρs
  | [], _, _, _ => .nil
  | ρ :: ρs, 0, _, h => .cons (h (by simp)) (List.forall₂_same.2 fun y _ => leHf_refl w y)
  | ρ :: ρs, i + 1, _, h => .cons (leHf_refl w ρ) (forall₂_set fun hi => h (by simpa using hi))

private theorem fields_set {L : Slot → LCode Loc K B → Prop} {D : Atom → Prop} {fl : Nat → Loc}
    {σs ρs : List (Share CAtom K B)} {i : Nat} {σ' r : Share CAtom K B}
    (hs : ∀ j (h₁ : j < σs.length) (h₂ : j < ρs.length),
      Codes.unf (W := World) L D ((σs[j], fl j) : LCode Loc K B) (ρs[j], fl j))
    (hr : Codes.unf (W := World) L D ((σ', fl i) : LCode Loc K B) (r, fl i)) :
    ∀ j (h₁ : j < (σs.set i σ').length) (h₂ : j < (ρs.set i r).length),
      Codes.unf (W := World) L D (((σs.set i σ')[j], fl j) : LCode Loc K B) ((ρs.set i r)[j], fl j) := by
  intro j h₁ h₂
  simp only [List.getElem_set]
  split_ifs with e
  · subst e; exact hr
  · exact hs j (by simpa using h₁) (by simpa using h₂)

/-- A field of a tuple. -/
theorem unfLe_tupleSet {σs : List (Share CAtom K B)} {i : Nat} {σ' : Share CAtom K B} {ℓ : Loc}
    (hi : i < σs.length)
    (h : UnfLe L₀ D₀ w ((σ', LocGeom.field ℓ i) : LCode Loc K B) (σs[i], LocGeom.field ℓ i)) :
    UnfLe L₀ D₀ w ((.tuple (σs.set i σ'), ℓ) : LCode Loc K B) (.tuple σs, ℓ) := fun L D hL hF hD hd R hR => by
  obtain ⟨ρs, rfl, hl, hs⟩ := ResLaws.inv_tuple hR
  obtain ⟨R'', h'', hle⟩ := h L D hL hF hD hd _ (hs i hi (hl ▸ hi))
  obtain ⟨_, rfl⟩ := unf_at h''
  refine ⟨_, ResLaws.con_tuple (by simp [hl]) (fields_set hs h''), fun v hv => le_of rfl
    (leHf_tuple (forall₂_set fun _ => (hle v hv).2))⟩

/-- A field of a constructor. -/
theorem unfLe_conSet {b : B} {n : Nat} {σs : List (Share CAtom K B)} {i : Nat} {σ' : Share CAtom K B} {ℓ : Loc}
    (hi : i < σs.length)
    (h : UnfLe L₀ D₀ w ((σ', LocGeom.cfield ℓ n i) : LCode Loc K B) (σs[i], LocGeom.cfield ℓ n i)) :
    UnfLe L₀ D₀ w ((.variant b [(n, σs.set i σ')], ℓ) : LCode Loc K B) (.variant b [(n, σs)], ℓ) :=
  fun L D hL hF hD hd R hR => by
  obtain ⟨ρs, rfl, hl, hs⟩ := ResLaws.inv_con hR
  obtain ⟨R'', h'', hle⟩ := h L D hL hF hD hd _ (hs i hi (hl ▸ hi))
  obtain ⟨_, rfl⟩ := unf_at h''
  refine ⟨_, ResLaws.con_con (by simp [hl]) (fields_set hs h''), fun v hv => le_of rfl
    (leHf_con (forall₂_set fun _ => (hle v hv).2))⟩

/-- A field of an existential constructor. -/
theorem unfLe_exConSet {ats : List CAtom} {b : B} {n : Nat} {σs : List (Share CAtom K B)} {i : Nat}
    {σ' : Share CAtom K B} {ℓ : Loc} (hi : i < σs.length)
    (h : UnfLe L₀ D₀ w ((σ', LocGeom.cfield ℓ n i) : LCode Loc K B) (σs[i], LocGeom.cfield ℓ n i)) :
    UnfLe L₀ D₀ w ((.ex ats (.variant b [(n, σs.set i σ')]), ℓ) : LCode Loc K B)
      (.ex ats (.variant b [(n, σs)]), ℓ) :=
  fun L D hL hF hD hd R hR => by
  obtain ⟨ρs, rfl, hl, hs⟩ := ResLaws.inv_exCon hR
  obtain ⟨R'', h'', hle⟩ := h L D hL hF hD hd _ (hs i hi (hl ▸ hi))
  obtain ⟨_, rfl⟩ := unf_at h''
  refine ⟨_, ResLaws.con_ex (by simp [hl]) (fields_set hs h''), fun v hv => le_of rfl
    (leHf_ex_con (forall₂_set fun _ => (hle v hv).2))⟩

/-- A dead claim gives way to the certified content it pulls, below its promise. -/
theorem unfLe_pull {t : Slot} {P : Share CAtom K B} {ℓ : Loc} {c₀ R₀ : LCode Loc K B}
    {L₁ : Slot → LCode Loc K B → Prop} {D₁ : Atom → Prop} (hL₁ : ∀ t c, L₁ t c → L₀ t c) (hD₁ : ∀ a, D₁ a → D₀ a)
    (hc : L₀ t c₀) (hR₀ : Codes.unf (W := World) L₁ D₁ c₀ R₀)
    (hle : ∀ v, w ≤ v → Codes.le (W := World) v R₀ (P, ℓ)) :
    UnfLe L₀ D₀ w c₀ ((.life .none t P, ℓ) : LCode Loc K B) := fun L D hL hF hD hd R hR => by
  rcases ResLaws.inv_none hR with rfl | ⟨c', -, hc', -, -, -, h'⟩
  · exact ⟨R₀, ResLaws.mono (fun t c h => hL _ _ (hL₁ _ _ h)) (fun a h => hD _ (hD₁ _ h)) hR₀,
      fun v hv => le_of (hle v hv).1 (leHf_loan_of_leHf (hle v hv).2)⟩
  · obtain rfl := hF _ _ _ hc' (hL _ _ hc)
    exact ⟨R, h', fun v _ => Laws.le_refl v R⟩

/-! ## The lifts to `NLe` -/

/-- A context map of `UnfLe` moves `NLe`. -/
theorem nle_ctx {c₁' c₁ c₂' c₂ : LCode Loc K B}
    (F : ∀ {L₀ : Slot → LCode Loc K B → Prop} {D₀ : Atom → Prop} {w : World}, UnfLe L₀ D₀ w c₁' c₁ → UnfLe L₀ D₀ w c₂' c₂) :
    NLe (GF := GF) c₁' c₁ ⊢@{T} NLe c₂' c₂ :=
  exists_mono fun _ => exists_mono fun _ => sep_mono_right (fact_mono fun _ h => F h)

/-- A context map of `UnfLe` that reads a death moves `NLe`. -/
theorem nle_ctxD {a : Atom} {c₁' c₁ c₂' c₂ : LCode Loc K B}
    (F : ∀ {L₀ : Slot → LCode Loc K B → Prop} {D₀ : Atom → Prop} {w : World}, D₀ a →
      UnfLe L₀ D₀ w c₁' c₁ → UnfLe L₀ D₀ w c₂' c₂) :
    dead a ∗ NLe (GF := GF) c₁' c₁ ⊢@{T} NLe c₂' c₂ := by
  unfold NLe evLog
  iintro ⟨#Ha, %Zs, %Ds, ⟨HF, HD⟩, #Hf⟩
  iexists Zs, a :: Ds
  isplitl [HF HD]
  · isplitl [HF]; iexact HF
    iapply (BigSepL.bigSepL_cons (Φ := fun _ (m : Atom) => (dead m : T))).2
    isplitl []; iexact Ha; iexact HD
  have hm : (fact fun w => UnfLe (finOf Zs) (· ∈ Ds) w c₁' c₁ : T) ⊢
      fact fun w => UnfLe (finOf Zs) (· ∈ a :: Ds) w c₂' c₂ := fact_mono fun _ h =>
    F (List.mem_cons_self) (h.mono (fun _ _ h => h) fun _ h => List.mem_cons_of_mem _ h)
  ihave H := hm $$ Hf
  iexact H

theorem nle_pin {y : Nat} {σ' σ : Share CAtom K B} {ℓ : Loc} :
    NLe (GF := GF) ((σ', ℓ) : LCode Loc K B) (σ, ℓ) ⊢@{T} NLe (.pin y σ', ℓ) (.pin y σ, ℓ) := nle_ctx unfLe_pin

theorem nle_pinL {y : Nat} {σ' σ : Share CAtom K B} {ℓ : Loc} :
    NLe (GF := GF) ((σ', ℓ) : LCode Loc K B) (σ, ℓ) ⊢@{T} NLe (.pin y σ', ℓ) (σ, ℓ) := nle_ctx unfLe_pinL

theorem nle_unpin {y : Nat} {σ' σ : Share CAtom K B} {ℓ : Loc} :
    NLe (GF := GF) ((.pin y σ', ℓ) : LCode Loc K B) (.pin y σ, ℓ) ⊢@{T} NLe (σ', ℓ) (σ, ℓ) := nle_ctx unfLe_unpin

theorem nle_ptr {b : B} {y : Nat} {X' X : Share CAtom K B} {ℓ ℓ' : Loc} (hy : LocGeom.addr ℓ' = y) :
    NLe (GF := GF) ((X', ℓ') : LCode Loc K B) (X, ℓ') ⊢@{T} NLe (.ptr b (.pin y X'), ℓ) (.ptr b (.pin y X), ℓ) :=
  nle_ctx (unfLe_ptr hy)

theorem nle_editK {C P X' X : Share CAtom K B} {e : Slot} {ℓ : Loc} (hn : X.isNone = false) :
    dead e.atom ∗ NLe (GF := GF) ((X', ℓ) : LCode Loc K B) (X, ℓ) ⊢@{T}
      NLe (.life (.edit C P) e X', ℓ) (.life (.edit C P) e X, ℓ) :=
  nle_ctxD fun he h => unfLe_editK he hn h

theorem nle_lend {s : Slot} {X' X : Share CAtom K B} {ℓ : Loc} :
    NLe (GF := GF) ((X', ℓ) : LCode Loc K B) (X, ℓ) ⊢@{T} NLe (.life .show s X', ℓ) (.life .show s X, ℓ) :=
  nle_ctx unfLe_lend

theorem nle_lendDead {s : Slot} {X : Share CAtom K B} {ℓ : Loc} :
    dead s.atom ⊢@{T} NLe ((X, ℓ) : LCode Loc K B) (.life .show s X, ℓ) :=
  (sep_emp.2.trans (sep_mono_right nle_refl)).trans (nle_ctxD (c₁' := ((X, ℓ) : LCode Loc K B)) (c₁ := (X, ℓ))
    fun hs _ => unfLe_lendDead hs)

theorem nle_tupleSet {σs : List (Share CAtom K B)} {i : Nat} {σ' : Share CAtom K B} {ℓ : Loc} (hi : i < σs.length) :
    NLe (GF := GF) ((σ', LocGeom.field ℓ i) : LCode Loc K B) (σs[i], LocGeom.field ℓ i) ⊢@{T}
      NLe (.tuple (σs.set i σ'), ℓ) (.tuple σs, ℓ) := nle_ctx (unfLe_tupleSet hi)

theorem nle_conSet {b : B} {n : Nat} {σs : List (Share CAtom K B)} {i : Nat} {σ' : Share CAtom K B} {ℓ : Loc}
    (hi : i < σs.length) :
    NLe (GF := GF) ((σ', LocGeom.cfield ℓ n i) : LCode Loc K B) (σs[i], LocGeom.cfield ℓ n i) ⊢@{T}
      NLe (.variant b [(n, σs.set i σ')], ℓ) (.variant b [(n, σs)], ℓ) := nle_ctx (unfLe_conSet hi)

theorem nle_exConSet {ats : List CAtom} {b : B} {n : Nat} {σs : List (Share CAtom K B)} {i : Nat}
    {σ' : Share CAtom K B} {ℓ : Loc} (hi : i < σs.length) :
    NLe (GF := GF) ((σ', LocGeom.cfield ℓ n i) : LCode Loc K B) (σs[i], LocGeom.cfield ℓ n i) ⊢@{T}
      NLe (.ex ats (.variant b [(n, σs.set i σ')]), ℓ) (.ex ats (.variant b [(n, σs)]), ℓ) :=
  nle_ctx (unfLe_exConSet hi)

/-- NORM-SAT, pull: a dead claim, the certificate of its island and the content below the promise after unfolding. -/
theorem nle_pull {t : Slot} {P : Share CAtom K B} {ℓ : Loc} {c₀ : LCode Loc K B} {f : Finset (Islands2.End (LCode Loc K B))} :
    dead t.atom ∗ liftI (IslandsTok.FinR t c₀ f) ∗ leU c₀ (P, ℓ) ⊢@{T} NLe c₀ (.life .none t P, ℓ) := by
  unfold leU NLe evLog evFin
  iintro ⟨#Ht, HF, %R₀, %Zs, %Ds, %hR, ⟨HZ, HD⟩, #Hle⟩
  iexists (t, c₀, f) :: Zs, t.atom :: Ds
  isplitl [HF HZ HD]
  · isplitl [HF HZ]
    · iapply (BigSepL.bigSepL_cons (Φ := fun _ (z : Slot × LCode Loc K B × Finset (Islands2.End (LCode Loc K B))) =>
        (liftI (IslandsTok.FinR (GF := GF) z.1 z.2.1 z.2.2) : T))).2
      isplitl [HF]; iexact HF; iexact HZ
    · iapply (BigSepL.bigSepL_cons (Φ := fun _ (m : Atom) => (dead m : T))).2
      isplitl []; iexact Ht; iexact HD
  unfold leF
  have hm : (fact fun w => Codes.le (W := World) w R₀ ((P, ℓ) : LCode Loc K B) : T) ⊢
      fact fun w => UnfLe (finOf ((t, c₀, f) :: Zs)) (· ∈ t.atom :: Ds) w c₀ ((.life .none t P, ℓ) : LCode Loc K B) :=
    fact_mono fun _ h => unfLe_pull (L₁ := fun t c => ∃ f, (t, c, f) ∈ Zs) (D₁ := (· ∈ Ds))
      (fun _ _ ⟨g, hg⟩ => ⟨g, List.mem_cons_of_mem _ hg⟩) (fun _ h => List.mem_cons_of_mem _ h)
      ⟨f, List.mem_cons_self⟩ hR fun _ hv => Laws.le_mono hv h
  ihave H := hm $$ Hle
  iexact H

theorem nle_editDead {C P X : Share CAtom K B} {e : Slot} {ℓ : Loc} :
    dead e.atom ⊢@{T} NLe ((X, ℓ) : LCode Loc K B) (.life (.edit C P) e X, ℓ) :=
  (sep_emp.2.trans (sep_mono_right nle_refl)).trans (nle_ctxD (c₁' := ((X, ℓ) : LCode Loc K B)) (c₁ := (X, ℓ))
    fun he _ => unfLe_editDead he)

end BorrowCheck.BL.RawI
