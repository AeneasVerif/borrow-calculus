module

public import BorrowCheck.BL.Sem.DnfSeatLoc
public import BorrowCheck.BL.Sem.World
public import BorrowCheck.BL.Sem.ReadOrderLoc

@[expose] public noncomputable section

/-! Located-code level: a deeply normal content complete at some time is seated at SOME level — a cell at any
    level, a claim or a show key below its island's level, a live owner over a loan below the loan's; and the
    places of a loan of a complete content and of a reserved loan of a value are guarded at some level. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

variable {σ τ : Share CAtom K B} {ℓ : Loc}

theorem seat_loan {a : CAtom} {P : Share CAtom K B} :
    rawI (.life .none a P) ℓ ⊢@{T} upd iprop(∃ l, SeatR l (.life .none a P) ℓ) := by
  rw [rawI_loan]
  iintro ⟨#HL, HC⟩
  ihave HC := IslandsG.claim_lvl (interp := interpI) (s := a) (p := ((P, ℓ) : LCode Loc K B)) $$ HC
  imod HC with ⟨HC, %l, #Hl⟩
  imodintro
  iexists l - 1
  iapply (seatR_loan_mk (GF := GF) (l := l - 1) (l' := l) (a := a) (P := P) (p' := (P, ℓ)) (ℓ := ℓ)
    (by linarith))
  isplitl []; iexact HL; isplitl [HC]; iexact HC; iexact Hl

theorem seat_show {a : CAtom} {P : Share CAtom K B} :
    rawI (.life .show a P) ℓ ⊢@{T} upd iprop(∃ l, SeatR l (.life .show a P) ℓ) := by
  rw [rawI_show]
  iintro ⟨%pk, HK⟩
  ihave HL := IslandsG.show_lvl (interp := interpI) (s := a) (c := ((P, ℓ) : LCode Loc K B)) (p := pk) $$ HK
  imod HL with ⟨HK, %l, %p', #Hl⟩
  imodintro
  iexists l - 1
  iapply (seatR_of_ev (GF := GF) (σ := .life .show a P) (ℓ := ℓ) (l := l - 1) (l' := l)
    (e := .show a (P, ℓ)) (p' := p') ⟨.show .refl, rfl, by linarith⟩)
  isplitl [HK]
  · iapply (holdsE_mono (e := Islands2.End.show a ((P, ℓ) : LCode Loc K B))
      (P := IslandsI.Key a KMode.show (P, ℓ) pk) (Q := rawI (.life .show a P) ℓ) (by
        rw [rawI_show]; exact exists_intro (Ψ := fun p => IslandsI.Key (GF := GF) a KMode.show ((P, ℓ) : LCode Loc K B) p) pk))
    iapply (holdsE_keyS1 (GF := GF) (e := Islands2.End.show a ((P, ℓ) : LCode Loc K B)) (s := a) (c := (P, ℓ))
      (p := pk)); iexact HK
  · iapply (show (liftI (IslandsTok.LvlR a l p') : T) ⊢
      liftI (IslandsTok.LvlR (Islands2.End.show a ((P, ℓ) : LCode Loc K B)).slot l p') from .rfl)
    iexact Hl

theorem seat_cell (h : CellHead σ) : dnfN σ ∗ rawI σ ℓ ⊢@{T} upd iprop(∃ l, SeatR l σ ℓ) :=
  sep_elim_right.trans ((seatR_cell (GF := GF) (l := 0) h).trans
    ((exists_intro (Ψ := fun l => SeatR (GF := GF) l σ ℓ) 0).trans IslandsG.upd_intro))

theorem dnfN_owner_dead {C P ρ : Share CAtom K B} {a : CAtom} (hnn : ∀ L, ρ ≠ .none L) :
    dnfN (.life (.edit C P) a ρ) ∗ †a.atom ⊢@{T} iprop(False) := by
  refine (and_intro sep_elim_left sep_elim_right).trans (now_and.2.trans
    ((now_elim (φ := False) fun w h => ?_).trans (pure_elim' False.elim)))
  obtain ⟨h1, h2⟩ := h
  have hd : Worlds.dead w a = true := World.dead_iff.mpr h2
  cases ρ with
  | none L => exact hnn L rfl
  | _ => simp [Share.dnf, hd] at h1

end BorrowCheck.BL.RawI
