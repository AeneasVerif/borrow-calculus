module

public import BorrowCheck.BL.Sem.LdBracketNLoc
public import BorrowCheck.BL.Sem.LdWalkPLoc

@[expose] public noncomputable section

/-! L4, located: `same` through the walk's steps, and the log facts the bracketed walk reads. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open ResCore

section Pure

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B]

section Same

variable {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

theorem same_iff {c c' : Share CAtom K B × Loc} :
    ResCore.same L D c c' ↔ ∃ R R', ResS L D c R ∧ ResS L D c' R' ∧ c.2 = c'.2 ∧ R.er = R'.er := by
  constructor
  · rintro ⟨⟨R, l⟩, ⟨R', l'⟩, ⟨e₁, h₁⟩, ⟨e₂, h₂⟩, ⟨e₃, e₄⟩⟩
    exact ⟨R, R', h₁, h₂, e₁.symm.trans (e₃.trans e₂), e₄⟩
  · rintro ⟨R, R', h₁, h₂, e, r⟩
    exact ⟨(R, c.2), (R', c'.2), ⟨rfl, h₁⟩, ⟨rfl, h₂⟩, ⟨e, r⟩⟩

theorem same_base (σ : Share CAtom K B) (ℓ : Loc) (s : Slot) : ResCore.same L D (σ, ℓ) (.life .show s σ, ℓ) :=
  same_iff.2 ⟨_, _, .keep, .keep, rfl, by simp⟩

theorem same_lend {s : Slot} {X X' : Share CAtom K B} {ℓ : Loc} (h : ResCore.same L D (X, ℓ) (X', ℓ)) :
    ResCore.same L D (.life .show s X, ℓ) (.life .show s X', ℓ) :=
  let ⟨_, _, h₁, h₂, _, r⟩ := same_iff.1 h
  same_iff.2 ⟨_, _, .lend h₁, .lend h₂, rfl, by simpa using r⟩

theorem same_edit {C C' P κ : Share CAtom K B} {e : Slot} {ℓ : Loc} (h : ResCore.same L D (C, ℓ) (C', ℓ)) :
    ResCore.same L D (.life (.edit C P) e κ, ℓ) (.life (.edit C' P) e κ, ℓ) :=
  let ⟨_, _, h₁, h₂, _, r⟩ := same_iff.1 h
  same_iff.2 ⟨_, _, .edit h₁, .edit h₂, rfl, by simp [r]⟩

theorem same_editD {C P κ κ' : Share CAtom K B} {e : Slot} {ℓ : Loc} (hd : D e.atom)
    (h : ResCore.same L D (κ, ℓ) (κ', ℓ)) :
    ResCore.same L D (.life (.edit C P) e κ, ℓ) (.life (.edit C P) e κ', ℓ) :=
  let ⟨_, _, h₁, h₂, _, r⟩ := same_iff.1 h
  same_iff.2 ⟨_, _, .editD hd .keep h₁, .editD hd .keep h₂, rfl, by simp [r]⟩

theorem same_pin {y : Nat} {σ σ' : Share CAtom K B} {ℓ : Loc} (h : ResCore.same L D (σ, ℓ) (σ', ℓ)) :
    ResCore.same L D (.pin y σ, ℓ) (.pin y σ', ℓ) :=
  let ⟨_, _, h₁, h₂, _, r⟩ := same_iff.1 h
  same_iff.2 ⟨_, _, .pin h₁, .pin h₂, rfl, by simp [r]⟩

theorem same_ptr {b : B} {y : Nat} {σ σ' : Share CAtom K B} {ℓ ℓ' : Loc} (hy : LocGeom.addr ℓ' = y)
    (h : ResCore.same L D (σ, ℓ') (σ', ℓ')) :
    ResCore.same L D (.ptr b (.pin y σ), ℓ) (.ptr b (.pin y σ'), ℓ) :=
  let ⟨_, _, h₁, h₂, _, r⟩ := same_iff.1 h
  same_iff.2 ⟨_, _, .ptr hy h₁, .ptr hy h₂, rfl, by simp [r]⟩

theorem same_tuple_set {σs : List (Share CAtom K B)} {σ' : Share CAtom K B} {ℓ : Loc} {i : Nat} (hi : i < σs.length)
    (h : ResCore.same L D (σs[i], LocGeom.field ℓ i) (σ', LocGeom.field ℓ i)) :
    ResCore.same L D (.tuple σs, ℓ) (.tuple (σs.set i σ'), ℓ) := by
  obtain ⟨R, R', h₁, h₂, _, r⟩ := same_iff.1 h
  have hi' : i < (σs.set i σ').length := by simpa using hi
  refine same_iff.2 ⟨_, _, ResF.tuple_set hi h₁, ResF.tuple_set hi' (by simpa using h₂), rfl, ?_⟩
  simp [List.map_set, r]

theorem same_con_set {b : B} {n : Nat} {σs : List (Share CAtom K B)} {σ' : Share CAtom K B} {ℓ : Loc} {i : Nat}
    (hi : i < σs.length) (h : ResCore.same L D (σs[i], LocGeom.cfield ℓ n i) (σ', LocGeom.cfield ℓ n i)) :
    ResCore.same L D (.variant b [(n, σs)], ℓ) (.variant b [(n, σs.set i σ')], ℓ) := by
  obtain ⟨R, R', h₁, h₂, _, r⟩ := same_iff.1 h
  have hi' : i < (σs.set i σ').length := by simpa using hi
  refine same_iff.2 ⟨_, _, ResF.con_set hi h₁, ResF.con_set hi' (by simpa using h₂), rfl, ?_⟩
  simp [List.map_set, r]

theorem same_layout {σ σ' : Share CAtom K B} {ℓ : Loc} (h : ResCore.same L D (σ, ℓ) (σ', ℓ)) :
    σ'.layout = σ.layout := by
  obtain ⟨R, R', h₁, h₂, _, r⟩ := same_iff.1 h
  rw [ResF.layout h₂, ResF.layout h₁, ← Share.layout_er R', ← Share.layout_er R, r]

end Same

theorem finOf_sub {C : Type} {Zs Zs' : List (Slot × C × Finset (Islands2.End C))} (h : Zs ⊆ Zs') {t : Slot} {c : C}
    (hf : finOf Zs t c) : finOf Zs' t c :=
  let ⟨f, hf⟩ := hf; ⟨f, h hf⟩

end Pure

section Res

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [SeatReads GF (LCode Loc K B) Loc interpI] [IslandsFin GF (LCode Loc K B) interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsIdxW GF (LCode Loc K B) interpI] [RdrSwitch GF Loc Val K B interpI]
  [IslandsIdxA GF (LCode Loc K B) interpI] {Q : Share CAtom K B → Prop} {St : Mem.St GF}
  {N : (Share CAtom K B × Loc) → (Share CAtom K B × Loc) → Prop} {w : World}

local notation "T" => tProp GF (LCode Loc K B)

attribute [local instance] IslandsG.fin_persistent

theorem evLog_app_nil {Zs : SLog Loc K B} {Ds Ds' : List Atom} :
    evLog Zs Ds ∗ evLog [] Ds' ⊢@{T} evLog Zs (Ds ++ Ds') := by
  have h := ResCore.evLog_app (GF := GF) (C := LCode Loc K B) (Zs := Zs) (Zs' := []) (Ds := Ds) (Ds' := Ds')
  rwa [List.append_nil] at h

end Res

end BorrowCheck.BL.RawI
