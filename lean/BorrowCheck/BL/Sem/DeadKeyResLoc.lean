module

public import BorrowCheck.BL.Sem.MatchRefLoc
public import BorrowCheck.BL.Logic.IslandsIdxDead

@[expose] public noncomputable section

/-! L4, located: DEAD-SELF at one node from the registry. A dead owner node `.life (.edit C P) t _` whose own key end
    `.key t .own (C, ℓ) (P, ℓ)` is named in a current certificate: `fz_keyInert` and `hU` give an unfolding `R` of
    `C` at a log in hand with `R ≤ₕ P` and `R` funded in every future (the shape `WalkDS` asks at a crossed node). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI (LCode LeafI interpI)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsIdxTok GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

theorem fact_hence {φ : World → Prop} : fact φ ⊢@{T} fact (fun v => ∀ v', v ≤ v' → φ v') := fun _ _ =>
  fact_at.mp.trans <| pure_elim_left fun ⟨hf, h⟩ =>
    (and_intro (pure_intro ⟨hf, fun _ hv v' hv' => h v' (_root_.le_trans hv hv')⟩) .rfl).trans fact_at.mpr

theorem inertX_resR [RdrSwitch GF Loc Val K B interpI] {t : Slot} {C P : Share CAtom K B} {ℓ : Loc} :
    inertX (GF := GF) t ((C, ℓ) : LCode Loc K B) (P, ℓ) ⊢@{T}
      ∃ (R : Share CAtom K B) (Zs : SLog Loc K B) (Ds : List Atom), ⌜Res (finOf Zs) (· ∈ Ds) (C, ℓ) R⌝ ∧
        (evLog (GF := GF) Zs Ds ∗
          fact fun v => Islands.IWorld.dead v t.atom → v ⊩ R ≤ₕ P ∧ R.FundedH v) := by
  unfold inertX
  refine exists_elim fun R' => exists_elim fun Zs => exists_elim fun Ds => pure_elim_left fun hu => ?_
  obtain ⟨-, hres⟩ := (RdrSwitch.hU (GF := GF) (Loc := Loc) (Val := Val) (K := K) (B := B)
    (interp := interpI) _ _ _ _).1 hu
  exact exists3_intro' R'.1 Zs Ds (and_intro (pure_intro hres) (sep_mono_right (fact_hence.trans
    (fact_mono fun v h hd => ⟨((h v _root_.le_rfl).2 hd).2, fun v' hv' => (h v' hv').1⟩))))

/-- DEAD-SELF at a dead owner node named by a current certificate, at the judgement's token. -/
theorem deadKey_resR [RdrSwitch GF Loc Val K B interpI] [IslandsIdxDead GF (LCode Loc K B) interpI]
    {n : Nat} {s t : Slot} {d : Finset Atom} {c : LCode Loc K B} {f : Finset (Islands2.End (LCode Loc K B))}
    {C P : Share CAtom K B} {ℓ : Loc}
    (he : Islands2.End.key t .own ((C, ℓ) : LCode Loc K B) (P, ℓ) ∈ f) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ dead t.atom ∗ aliveD d ∗
      liftI (IslandsIdxTok.FzRN (interp := interpI) n s d c f) ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
      ∃ (R : Share CAtom K B) (Zs : SLog Loc K B) (Ds : List Atom), ⌜Res (finOf Zs) (· ∈ Ds) (C, ℓ) R⌝ ∧
        (evLog (GF := GF) Zs Ds ∗
          fact fun v => Islands.IWorld.dead v t.atom → v ⊩ R ≤ₕ P ∧ R.FundedH v)) := by
  have hl := IslandsIdxDead.fz_keyInert (GF := GF) (interp := interpI) (n := n) (s := s) (d := d) (c := c)
    (K := .rdI n) he rfl
  simp only [Cap.tok] at hl
  refine hl.trans (IslandsG.upd_mono (sep_mono_right (inertX_resR (Val := Val))))

end BorrowCheck.BL.ResCore
