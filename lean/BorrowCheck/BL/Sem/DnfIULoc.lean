module

public import BorrowCheck.BL.Sem.DnfI
public import BorrowCheck.BL.Sem.DnfXLoc
public import BorrowCheck.BL.Sem.ExhULoc
public import BorrowCheck.BL.Sem.ShowCollectDlLoc
public import BorrowCheck.BL.Logic.IslandsDerived
public import BorrowCheck.BL.Sem.NLeCongLoc
public import BorrowCheck.BL.Sem.NormSplitYLoc

@[expose] public noncomputable section

/-! L4: the deep normalisation of a real code as an unfolding (`own_dnfU`): the split of `Sem/DnfI.lean` with every
    answer `same` as the content it answers for, at the test with the escape (`dnfX`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

attribute [local instance] IslandsG.fin_persistent

variable {σ τ : Share CAtom K B} {ℓ : Loc}

/-- `σ` is not a show over `none`. -/
def NoShowNone (σ : Share CAtom K B) : Prop := ∀ s L, σ ≠ .life .show s (.none L)

/-- What a dead end inside the place `ℓ` made as `σ` yields back, `same` as `σ`. -/
abbrev AnsU (σ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop(∃ σ', ⌜(σ.pinOf = Option.none ∨ σ'.pinOf = σ.pinOf) ∧ σ'.layout = σ.layout ∧
      (σ.RefPointee = true → σ'.RefPointee = true) ∧ (σ.isNone = false → NoShowNone σ → σ'.isNone = false) ∧ (CellHead σ → CellHead σ')⌝ ∧
    (NLe ((σ', ℓ) : LCode Loc K B) (σ, ℓ) ∗ SameU ((σ, ℓ) : LCode Loc K B) (σ', ℓ) ∗ rawI σ' ℓ))

theorem sameU_claim {t : Slot} {P σ₀ : Share CAtom K B} {f₀ : Finset (EndC Loc K B)}
    (hy : σ₀.layout = P.layout) (hn : σ₀.isNone = false) :
    †t.atom ∗ liftI (IslandsTok.FinR (GF := GF) t ((σ₀, ℓ) : LCode Loc K B) f₀) ⊢@{T}
      SameU ((.life .none t P, ℓ) : LCode Loc K B) (σ₀, ℓ) := by
  unfold SameU
  iintro ⟨#Hd, HF⟩
  iexists [(t, (σ₀, ℓ), f₀)], [t.atom]
  isplit
  · ipureintro
    exact fun L D hL _ hD => ResCore.same_claim (hD _ (by simp)) (hL _ _ ⟨f₀, by simp⟩) hy hn
  have h1 : liftI (IslandsTok.FinR (GF := GF) t ((σ₀, ℓ) : LCode Loc K B) f₀) ∗ †t.atom ⊢@{T}
      evLog (GF := GF) [(t, ((σ₀, ℓ) : LCode Loc K B), f₀)] [t.atom] := by
    unfold evLog evFin
    exact sep_mono (BigSepL.bigSepL_singleton (Φ := fun (_ : Nat) (y : Slot × LCode Loc K B ×
      Finset (Islands2.End (LCode Loc K B))) => (liftI (IslandsTok.FinR (GF := GF) y.1 y.2.1 y.2.2) : T))
      (x := (t, ((σ₀, ℓ) : LCode Loc K B), f₀))).2 (BigSepL.bigSepL_singleton (Φ := fun _ m => (dead m : T))).2
  iapply h1; iframe HF Hd

instance leU_affineR {c q : LCode Loc K B} : Affine (leU (GF := GF) c q) := by
  unfold leU; infer_instance

theorem key_exhU {s : Slot} {R : Share CAtom K B} {pk : LCode Loc K B} {X : T} :
    †s.atom ∗ IslandsI.Key s KMode.show (R, ℓ) pk ∗ (rawI R ℓ -∗ X) ⊢@{T} ExhU interpI s (R, ℓ) X := by
  unfold ExhU
  iintro ⟨-, HK, HW⟩
  iright; iexists pk; iframe HK
  iintro %f HA
  ihave ⟨-, HA⟩ := (show Dl0X interpI s (R, ℓ) (R, ℓ) f ⊢@{T} iprop(leU (R, ℓ) (R, ℓ) ∗ atFp f (interpI (R, ℓ)))
    from .rfl) $$ HA
  ihave HA := atFp_only (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HA
  ihave HA := onlyE_elim (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HA
  iexists 0
  iapply (opens_intro (GF := GF) (C := LCode Loc K B) (Dl := Dl0X interpI) (n := 0) (P := X))
  iapply HW; iexact HA

variable [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdxW GF (LCode Loc K B) interpI]

end BorrowCheck.BL.RawI
