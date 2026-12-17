module

public import BorrowCheck.BL.Sem.LookPureLoc
public import BorrowCheck.BL.Sem.ResCoreLoc
public import BorrowCheck.BL.Sem.World
public import BorrowCheck.BL.Sem.NarrowGPureLoc
public import BorrowCheck.BL.Sem.NarrowLPureLoc
public import BorrowCheck.BL.Sem.NarrowHgPureLoc

@[expose] public noncomputable section

/-! L4, located: C6's pure half. `LookDom` is the run of the look along the bound path `ss`, each case with the premise
    the registry supplies there (N1 at a dead claim, `†e` at a dead edit node, K2, FACE, the place of a pin); `LookDom.look`
    gives `ResC`, the walk `STKg` and the look's invariant at the end. `look_narrow_hyps` turns the output, UP against a
    `SatH` witness and (DEAD-SELF) of the unfoldings into the hypotheses of `narrowHgS`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris
open Worlds (dead dead_mono)

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]

/-- The look's run from the stored code against the bound along `ss`, ending where `E` holds. -/
inductive LookDom (w : World) (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop)
    (E : Share CAtom K B × Loc → Prop) : Share CAtom K B × Loc → Share CAtom K B → List SStepG → Prop
  | stop {c : Share CAtom K B × Loc} {U : Share CAtom K B} : E c → LookDom w L D E c U []
  | pin {σ U : Share CAtom K B} {ss : List SStepG} {y : Nat} {ℓ : Loc} :
      LookDom w L D E (σ, ℓ) U ss → LookDom w L D E (.pin y σ, ℓ) U ss
  | lend {X U : Share CAtom K B} {ss : List SStepG} {s : Slot} {ℓ : Loc} :
      LookDom w L D E (X, ℓ) U ss → LookDom w L D E (.life .show s X, ℓ) U ss
  | claim {t : Slot} {P U : Share CAtom K B} {ss : List SStepG} {c' : Share CAtom K B × Loc} {ℓ : Loc} :
      D t.atom → L t c' → c'.2 = ℓ → SatH L D w c' P → LookDom w L D E c' U ss →
      LookDom w L D E (.life .none t P, ℓ) U ss
  | cont {C P σ U : Share CAtom K B} {ss : List SStepG} {e : Slot} {ℓ : Loc} :
      D e.atom → LookDom w L D E (σ, ℓ) U ss → LookDom w L D E (.life (.edit C P) e σ, ℓ) U ss
  | loan {c : Share CAtom K B × Loc} {m : Slot} {u : Share CAtom K B} {ss : List SStepG} :
      dead w m = true → LookDom w L D E c u ss → LookDom w L D E c (.life .none m u) (.loan :: ss)
  | shr {c : Share CAtom K B × Loc} {m : Slot} {u : Share CAtom K B} {ss : List SStepG} :
      LookDom w L D E c u ss → LookDom w L D E c (.life .show m u) (.shr :: ss)
  | tup {σs Us : List (Share CAtom K B)} {i : Nat} {u : Share CAtom K B} {ss : List SStepG} {ℓ : Loc}
      (hi : i < σs.length) : Us[i]? = some u → LookDom w L D E (σs[i], LocGeom.field ℓ i) u ss →
      LookDom w L D E (.tuple σs, ℓ) (.tuple Us) (.tup i :: ss)
  | con {σs us : List (Share CAtom K B)} {b : B} {n j : Nat} {u : Share CAtom K B} {ss : List SStepG} {ℓ : Loc}
      (hj : j < σs.length) : us[j]? = some u → LookDom w L D E (σs[j], LocGeom.cfield ℓ n j) u ss →
      LookDom w L D E (.variant b [(n, σs)], ℓ) (.variant b [(n, us)]) (.con n j :: ss)
  | box {σ u : Share CAtom K B} {b : B} {y : Nat} {ss : List SStepG} {ℓ ℓ' : Loc} :
      Leaf.isRef (K := K) b = false → LocGeom.addr ℓ' = y → LookDom w L D E (σ, ℓ') u ss →
      LookDom w L D E (.ptr b (.pin y σ), ℓ) (.ptr b u) (.box :: ss)
  | ref {σ u : Share CAtom K B} {b : B} {y : Nat} {ss : List SStepG} {ℓ ℓ' : Loc} :
      Leaf.isRef (K := K) b = true → LocGeom.addr ℓ' = y → LookDom w L D E (σ, ℓ') u ss →
      LookDom w L D E (.ptr b (.pin y σ), ℓ) (.ptr b u) (.ref :: ss)
  | key {C P C_U P_U : Share CAtom K B} {e a' : Slot} {L₀ L₁ : Layout B} {ss : List SStepG} {ℓ : Loc} :
      dead w e = false → dead w a' = false → LookDom w L D E (C, ℓ) C_U ss →
      LookDom w L D E (.life (.edit C P) e (.none L₀), ℓ) (.life (.edit C_U P_U) a' (.none L₁)) (.key :: ss)
  | own {C P κ C_U P_U F : Share CAtom K B} {e a' m : Slot} {ss : List SStepG} {ℓ : Loc} :
      dead w e = false → dead w a' = false → κ.hollow (dead w) = true → LookDom w L D E (C, ℓ) C_U ss →
      LookDom w L D E (.life (.edit C P) e κ, ℓ) (.life (.edit C_U P_U) a' (.life .none m F)) (.own :: ss)

section Run

variable {w : World} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
  {E : Share CAtom K B × Loc → Prop}

/-- Along the run the bound is not hollow when its part at the end is not. -/
theorem LookDom.bound_hollow {c : Share CAtom K B × Loc} {U : Share CAtom K B} {ss : List SStepG}
    (h : LookDom w L D E c U ss) {old : Share CAtom K B} (hG : GetAtG old U ss)
    (ho : old.hollow (dead w) = false) : U.hollow (dead w) = false := by
  induction h generalizing old with
  | stop => cases hG; exact ho
  | pin _ ih | lend _ ih | claim _ _ _ _ _ ih | cont _ _ ih => exact ih hG ho
  | loan hm _ ih =>
    cases hG with
    | loan hG' => simp [Share.hollow, hm, ih hG' ho]
  | shr _ ih =>
    cases hG with
    | shr hG' => simp [Share.hollow, ih hG' ho]
  | tup | con => rfl
  | box hk => simp [Share.hollow, hk]
  | ref _ _ _ ih =>
    cases hG with
    | ref _ _ hG' => simp [Share.hollow, ih hG' ho]
  | key _ ha' => simp [Share.hollow, ha']
  | own _ ha' => simp [Share.hollow, ha']

private theorem set_getElem_self' {α : Type} {xs : List α} {i : Nat} {x : α} (h : i < (xs.set i x).length) :
    (xs.set i x)[i] = x := by simp

/-- LOOK (C6), the pure half: the run gives the consistent unfolding `R'` of the stored code, the walk of `R'` against
    the bound along `ss` (its dead edit nodes in `D`), and the look's invariant at the end, against the bound's part. -/
theorem LookDom.look (hD : ∀ a, D a → a ∈ w.dead) (hfun : ∀ t c₁ c₂, L t c₁ → L t c₂ → c₁ = c₂)
    (hE : ∀ c, E c → c.1.isNone = false) {c : Share CAtom K B × Loc} {U : Share CAtom K B} {ss : List SStepG}
    (h : LookDom w L D E c U ss) {old : Share CAtom K B} (hG : GetAtG old U ss)
    (ho : old.hollow (dead w) = false) (hl : LookInv L D w c U) :
    ∃ R' z ℓz, ResC w L D c R' ∧ STKg w (fun e : CAtom => D e.atom) R' U ss z ∧ LookInv L D w (z, ℓz) old ∧
      E (z, ℓz) := by
  induction h generalizing old with
  | stop he =>
    cases hG
    exact ⟨_, _, _, .keep, .nil, hl, he⟩
  | pin _ ih =>
    obtain ⟨R, z, ℓz, hR, hK, hz, he⟩ := ih hG ho hl.pin
    exact ⟨_, z, ℓz, .pin hR, .pin hK, hz, he⟩
  | lend _ ih =>
    obtain ⟨R, z, ℓz, hR, hK, hz, he⟩ := ih hG ho hl.lend
    exact ⟨_, z, ℓz, .lend hR, .lend hK, hz, he⟩
  | @claim t P U ss c' ℓ hdt hc hcl hsat _ ih =>
    obtain ⟨R, z, ℓz, hR, hK, hz, he⟩ :=
      ih hG ho (LookInv.claim hfun (dead_of_D hD hdt) hc hsat.lookInv hl)
    obtain ⟨R₀, h₀, hle₀⟩ := hsat
    have hlay : R.layout = P.layout :=
      (ResF.layout (ResC.res hR)).symm.trans ((ResF.layout h₀).trans (layout_eq_of_leHf hle₀))
    exact ⟨R, z, ℓz, .claim hdt hc hcl hlay (STKgQ.not_none hK (hE _ he)) hR ⟨R₀, h₀, hle₀⟩, hK, hz, he⟩
  | cont hde _ ih =>
    obtain ⟨R, z, ℓz, hR, hK, hz, he⟩ := ih hG ho (hl.cont (dead_of_D hD hde))
    exact ⟨_, z, ℓz, .editD hde .keep hR, .cont hde hK, hz, he⟩
  | loan hm _ ih =>
    cases hG with
    | loan hG' =>
      obtain ⟨R, z, ℓz, hR, hK, hz, he⟩ := ih hG' ho ((LookInv.dead_right_iff hm).1 hl)
      exact ⟨R, z, ℓz, hR, .loan hm hK, hz, he⟩
  | shr _ ih =>
    cases hG with
    | shr hG' =>
      obtain ⟨R, z, ℓz, hR, hK, hz, he⟩ := ih hG' ho (LookInv.show_right_iff.1 hl)
      exact ⟨R, z, ℓz, hR, .shr hK, hz, he⟩
  | @tup σs Us i u ss ℓ hi hu _ ih =>
    cases hG with
    | tup hu' hG' =>
      rw [hu] at hu'; cases hu'
      obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hu
      obtain ⟨-, hf⟩ := LookInv.tuple hl
      obtain ⟨R, z, ℓz, hR, hK, hz, he⟩ := ih hG' ho (hf i hi hi')
      refine ⟨.tuple (σs.set i R), z, ℓz, .tuple (by simp) fun j h₁ h₂ => ?_,
        .tup (by simpa using hi) hu (by rw [set_getElem_self']; exact hK), hz, he⟩
      by_cases e : j = i
      · subst e; rw [set_getElem_self']; exact hR
      · rw [List.getElem_set_ne (Ne.symm e)]; exact .keep
  | @con σs us b n j u ss ℓ hj hu _ ih =>
    cases hG with
    | con hu' hG' =>
      rw [hu] at hu'; cases hu'
      obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hu
      obtain ⟨-, -, -, hf⟩ := LookInv.con_one hl
      obtain ⟨R, z, ℓz, hR, hK, hz, he⟩ := ih hG' ho (hf j hj hj')
      refine ⟨.variant b [(n, σs.set j R)], z, ℓz, .con (by simp) fun i h₁ h₂ => ?_,
        .con (by simpa using hj) hu (by rw [set_getElem_self']; exact hK), hz, he⟩
      by_cases e : i = j
      · subst e; rw [set_getElem_self']; exact hR
      · rw [List.getElem_set_ne (Ne.symm e)]; exact .keep
  | box hk hy _ ih =>
    cases hG with
    | box _ _ hG' =>
      rcases LookInv.ptr hy hl with hh | ⟨-, r | ⟨hr, -⟩⟩
      · simp [Share.hollow, hk] at hh
      · obtain ⟨R, z, ℓz, hR, hK, hz, he⟩ := ih hG' ho r
        exact ⟨_, z, ℓz, .ptr hy hR, .box hk (.pin hK), hz, he⟩
      · rw [hk] at hr; cases hr
  | ref hk hy hd' ih =>
    cases hG with
    | ref _ _ hG' =>
      obtain ⟨-, r⟩ := LookInv.ptr_live hy (hd'.bound_hollow hG' ho) hl
      obtain ⟨R, z, ℓz, hR, hK, hz, he⟩ := ih hG' ho r
      exact ⟨_, z, ℓz, .ptr hy hR, .ref hk (.pin hK), hz, he⟩
  | key he' ha' _ ih =>
    cases hG with
    | key hG' =>
      obtain ⟨-, -, r⟩ := LookInv.key ha' hl
      obtain ⟨R, z, ℓz, hR, hK, hz, he⟩ := ih hG' ho r
      exact ⟨_, z, ℓz, .edit hR, .key ha' he' hK, hz, he⟩
  | own he' ha' hκ _ ih =>
    cases hG with
    | own hG' =>
      obtain ⟨-, r⟩ := LookInv.own hD he' hκ ha' hl
      obtain ⟨R, z, ℓz, hR, hK, hz, he⟩ := ih hG' ho r
      exact ⟨_, z, ℓz, .edit hR, .own ha' he' hκ trivial hK, hz, he⟩

end Run

end BorrowCheck.BL.ResCore
