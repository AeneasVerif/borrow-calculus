module

public import BorrowCheck.BL.Sem.RevealPureLoc
public import BorrowCheck.BL.Sem.LookTwoPureLoc

@[expose] public noncomputable section

/-! L4, located: REVEAL's NEST case, pure half — distinct tags at the cells a narrowing path ends at (`CellsNodupL`),
    `NarrowAt` through `GetAtG`, and the record `EndsAt` lifted through the pins of a pointee. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris
open Worlds (dead dead_mono)

section Nodup

variable {A K B : Type} [Leaf K B]

/-- The cells a path ends at, at every level, have distinct tags. -/
inductive _root_.BorrowCheck.BL.Share.CellsNodupL : Share A K B → List NStep → Prop
  | here {b : B} {alts : List (Nat × List (Share A K B))} :
      (alts.map Prod.fst).Nodup → Share.CellsNodupL (.variant b alts) []
  | nom {b : B} {kc : K} {ats : List A} {σs : List (Share A K B)} :
      ((Leaf.unfold b kc ats σs).map Prod.fst).Nodup → Share.CellsNodupL (.nom b kc ats σs) []
  | field {σs : List (Share A K B)} {i : Nat} {p : List NStep} (h : i < σs.length) :
      Share.CellsNodupL σs[i] p → Share.CellsNodupL (.tuple σs) (.field i :: p)
  | cfield {b : B} {n : Nat} {σs : List (Share A K B)} {i : Nat} {p : List NStep} (h : i < σs.length) :
      Share.CellsNodupL σs[i] p → Share.CellsNodupL (.variant b [(n, σs)]) (.cfield n i :: p)
  | box {b : B} {τ : Share A K B} {p : List NStep} :
      Share.CellsNodupL τ p → Share.CellsNodupL (.ptr b τ) (.box :: p)
  | rd {T : Share A K B} {a : A} {L : Layout B} {p : List NStep} :
      Share.CellsNodupL T p → Share.CellsNodupL (.life (.read T) a (.none L)) p
  | owner {C P κ : Share A K B} {a : A} {p : List NStep} :
      Share.CellsNodupL C p → Share.CellsNodupL (.life (.edit C P) a κ) p
  | ended {m : A} {σ : Share A K B} {p : List NStep} :
      Share.CellsNodupL σ p → Share.CellsNodupL (.life .none m σ) p
  | shown {m : A} {σ : Share A K B} {p : List NStep} :
      Share.CellsNodupL σ p → Share.CellsNodupL (.life .show m σ) p

namespace CellsNodupL

variable {p : List NStep}

theorem inv_field {σs : List (Share A K B)} {i : Nat} (h : Share.CellsNodupL (.tuple σs) (.field i :: p)) :
    ∃ hi : i < σs.length, Share.CellsNodupL σs[i] p := by
  cases h with | field hi h => exact ⟨hi, h⟩

theorem inv_cfield {b : B} {n m : Nat} {σs : List (Share A K B)} {i : Nat}
    (h : Share.CellsNodupL (.variant b [(n, σs)]) (.cfield m i :: p)) :
    ∃ hi : i < σs.length, Share.CellsNodupL σs[i] p := by
  cases h with | cfield hi h => exact ⟨hi, h⟩

theorem inv_box {b : B} {τ : Share A K B} (h : Share.CellsNodupL (.ptr b τ) (.box :: p)) :
    Share.CellsNodupL τ p := by
  cases h with | box h => exact h

theorem inv_owner {C P κ : Share A K B} {a : A} (h : Share.CellsNodupL (.life (.edit C P) a κ) p) :
    Share.CellsNodupL C p := by
  cases h with | owner h => exact h

theorem inv_ended {m : A} {σ : Share A K B} (h : Share.CellsNodupL (.life .none m σ) p) :
    Share.CellsNodupL σ p := by
  cases h with | ended h => exact h

theorem inv_shown {m : A} {σ : Share A K B} (h : Share.CellsNodupL (.life .show m σ) p) :
    Share.CellsNodupL σ p := by
  cases h with | shown h => exact h

theorem tagsNodup {old : Share CAtom K B} (hc : old.IsCell) (h : Share.CellsNodupL old []) : old.TagsNodup := by
  cases old with
  | variant b alts => cases h with | here h => exact h
  | nom b kc ats σs => cases h with | nom h => exact h
  | _ => exact hc.elim

end CellsNodupL

theorem _root_.BorrowCheck.BL.Share.NarrowPathL.cellsNodupL {U : Share A K B} {p : List NStep}
    (h : U.NarrowPathL p) : U.CellsNodupL p := by
  induction h with
  | here _ hd => exact .here hd
  | nom _ _ hd => exact .nom hd
  | field h _ ih => exact .field h ih
  | cfield h _ ih => exact .cfield h ih
  | box _ _ _ ih => exact .box ih
  | shr _ _ ih => exact .box (.rd ih)
  | edit _ _ ih => exact .box (.owner ih)
  | ended _ ih => exact .ended ih
  | shown _ ih => exact .shown ih
  | owner _ ih => exact .owner ih

theorem _root_.BorrowCheck.BL.GetAtG.cellsNodup {old U : Share A K B} {ss : List SStepG} (hG : GetAtG old U ss)
    {q : List NStep} (h : U.CellsNodupL (SStepG.flatL ss ++ q)) : old.CellsNodupL q := by
  induction hG with
  | nil => exact h
  | tup hu _ ih =>
    obtain ⟨hi, h'⟩ := CellsNodupL.inv_field (by simpa [SStepG.flatL_cons, SStepG.flat] using h)
    exact ih (by rw [(List.getElem?_eq_some_iff.1 hu).2] at h'; exact h')
  | con hu _ ih =>
    obtain ⟨hi, h'⟩ := CellsNodupL.inv_cfield (by simpa [SStepG.flatL_cons, SStepG.flat] using h)
    exact ih (by rw [(List.getElem?_eq_some_iff.1 hu).2] at h'; exact h')
  | box _ _ _ ih => exact ih (CellsNodupL.inv_box (by simpa [SStepG.flatL_cons, SStepG.flat] using h))
  | ref _ _ _ ih => exact ih (CellsNodupL.inv_box (by simpa [SStepG.flatL_cons, SStepG.flat] using h))
  | loan _ ih => exact ih (CellsNodupL.inv_ended (by simpa [SStepG.flatL_cons, SStepG.flat] using h))
  | shr _ ih => exact ih (CellsNodupL.inv_shown (by simpa [SStepG.flatL_cons, SStepG.flat] using h))
  | key _ ih => exact ih (CellsNodupL.inv_owner (by simpa [SStepG.flatL_cons, SStepG.flat] using h))
  | own _ ih => exact ih (CellsNodupL.inv_owner (by simpa [SStepG.flatL_cons, SStepG.flat] using h))

/-- `NarrowAt` of the part `GetAtG` reaches lifts to the bound along `⌊ss⌋`. -/
theorem _root_.BorrowCheck.BL.GetAtG.narrowAt_app {old U : Share A K B} {ss : List SStepG} (hG : GetAtG old U ss)
    {q : List NStep} {k : Nat} {O' : Share A K B} (h : old.NarrowAt q k O') :
    ∃ U', U.NarrowAt (SStepG.flatL ss ++ q) k U' := by
  induction hG with
  | nil => exact ⟨_, h⟩
  | @tup Us i u P hu _ ih =>
    obtain ⟨u', hu'⟩ := ih
    have hi : i < Us.length := (List.getElem?_eq_some_iff.1 hu).1
    have e : Us[i] = u := (List.getElem?_eq_some_iff.1 hu).2
    exact ⟨_, by rw [SStepG.flatL_cons, List.append_assoc]; exact .field hi (e ▸ hu')⟩
  | @con b n us j u P hu _ ih =>
    obtain ⟨u', hu'⟩ := ih
    have hi : j < us.length := (List.getElem?_eq_some_iff.1 hu).1
    have e : us[j] = u := (List.getElem?_eq_some_iff.1 hu).2
    exact ⟨_, by rw [SStepG.flatL_cons, List.append_assoc]; exact .cfield hi (e ▸ hu')⟩
  | box _ _ _ ih => obtain ⟨u', hu'⟩ := ih; exact ⟨_, by rw [SStepG.flatL_cons, List.append_assoc]; exact .box hu'⟩
  | ref _ _ _ ih => obtain ⟨u', hu'⟩ := ih; exact ⟨_, by rw [SStepG.flatL_cons, List.append_assoc]; exact .box hu'⟩
  | loan _ ih => obtain ⟨u', hu'⟩ := ih; exact ⟨_, by rw [SStepG.flatL_cons, List.append_assoc]; exact .ended hu'⟩
  | shr _ ih => obtain ⟨u', hu'⟩ := ih; exact ⟨_, by rw [SStepG.flatL_cons, List.append_assoc]; exact .shown hu'⟩
  | key _ ih => obtain ⟨u', hu'⟩ := ih; exact ⟨_, by rw [SStepG.flatL_cons, List.append_assoc]; exact .owner hu'⟩
  | own _ ih => obtain ⟨u', hu'⟩ := ih; exact ⟨_, by rw [SStepG.flatL_cons, List.append_assoc]; exact .owner hu'⟩

end Nodup

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]

section Pins

variable {w : World} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop} {N : CAtom → Prop}
  {Lk : CAtom → CAtom → Prop}

/-- The record through the pins above a pointee. -/
theorem pins_endsAt {X X' Tr : Share CAtom K B} {ℓ : Loc} {p : List NStep} {k : Nat}
    (hX : ResC w L D (X, ℓ) X') (hE : EndsAt N Lk X' Tr p k) :
    ∀ {Y : Share CAtom K B}, Y.unpin = X → ∃ Y', ResC w L D (Y, ℓ) Y' ∧ EndsAt N Lk Y' Tr p k
  | .pin y σ', h => by
    obtain ⟨Y', h1, h2⟩ := pins_endsAt hX hE (Y := σ') h
    exact ⟨.pin y Y', .pin h1, .pin h2⟩
  | .val _, h | .empty _, h | .tuple _, h | .variant _ _, h | .ptr _ _, h | .none _, h | .life _ _ _, h
  | .nom _ _ _ _, h | .fn _ _ _, h | .ex _ _, h => by dsimp only [Share.unpin] at h; subst h; exact ⟨X', hX, hE⟩

end Pins

end BorrowCheck.BL.ResCore
