module

public import BorrowCheck.BL.Sem.ShrZLoc
public import BorrowCheck.BL.Sem.CertRLoc

@[expose] public noncomputable section

/-! L4, located: the switch of the reader. `CertAt` is the one certificate the share, the reading state and the read
    clause are built on; this file is the only place that unfolds it. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B]

local notation "T" => tProp GF (LCode Loc K B)

/-- While `u` lives, `ρ` is below `U` for readers. -/
def lerD (u : Finset Atom) (ρ U : Share CAtom K B) : T := fact fun w => (∀ b ∈ u, b ∉ w.dead) → w ⊩ ρ ≤ʳ U

variable [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]

open ResCore in
/-- `r` is certified at `ℓ` until `u`: the tolerant certificate `CertAt⁺`, its root's index forgotten (it keeps
    the memory's signature `Mem GF Loc Val B`, as the readers name `Val`). -/
@[irreducible] def CertAt {Val : Type} [Mem GF Loc Val B] (u : Finset Atom) (ℓ : Loc) (r : Share CAtom K B) : T := CertAtR0 u ℓ r

/-- A share at the reader bound `U` until `u`, at `ℓ`. -/
def shrD (U : Share CAtom K B) (u : Finset Atom) (ℓ : Loc) : T := iprop(∃ r, CertAt u ℓ r ∗ lerD u r U)

/-- The shared reference at the reader bound `U` for `a`, at `ℓ`. -/
def shrZ (U : Share CAtom K B) (a : Atom) (ℓ : Loc) : T := iprop(†a ∨ shrD U {a} ℓ)

variable {u : Finset Atom} {ℓ : Loc} {r U : Share CAtom K B} {a : Atom}

instance certAt_affine : Affine (CertAt (GF := GF) u ℓ r) := by unfold CertAt; exact ResCore.certAtG0_affine

instance lerD_affine {ρ : Share CAtom K B} : Affine (lerD (GF := GF) (Loc := Loc) u ρ U) := by
  unfold lerD; infer_instance

instance shrD_affine : Affine (shrD (GF := GF) U u ℓ) := by unfold shrD; infer_instance

instance shrZ_affine : Affine (shrZ (GF := GF) U a ℓ) := by unfold shrZ; infer_instance

theorem stable_certAt : Stable (CertAt (GF := GF) u ℓ r) := by
  unfold CertAt ResCore.CertAtR0 ResCore.CertAtG0 evLog evFin coversF
  exact stable_exists fun _ => stable_exists fun _ => stable_exists fun _ => stable_exists fun _ =>
    stable_exists fun _ => stable_exists fun _ => stable_exists fun _ => stable_and stable_pure
      (stable_sep stable_liftI (stable_sep stable_fact
        (stable_sep (stable_bigSepL (fun _ => stable_liftI) _) (stable_bigSepL (fun _ => stable_dead) _))))

section Pers

instance certAt_persistent {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp]
    : Persistent (CertAt (GF := GF) u ℓ r) := by unfold CertAt; exact ResCore.certAtG0_persistent (interp := interp)

instance lerD_persistent {ρ : Share CAtom K B} : Persistent (lerD (GF := GF) (Loc := Loc) u ρ U) := by
  unfold lerD; infer_instance

instance shrD_persistent {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp]
    : Persistent (shrD (GF := GF) U u ℓ) := by unfold shrD; infer_instance

instance shrZ_persistent {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp]
    : Persistent (shrZ (GF := GF) U a ℓ) := by unfold shrZ; infer_instance

end Pers

end BorrowCheck.BL.RawI
