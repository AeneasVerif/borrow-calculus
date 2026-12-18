module

public import BorrowCheck.BL.Sem.DnfSeatLoc
public import BorrowCheck.BL.Sem.CellLoc
public import BorrowCheck.BL.Sem.ReadOrderLoc

@[expose] public noncomputable section

/-! L4, located: a live reference owned at a place, opened at the real unfolding: a reader node whose stored code
    unfolds through a held log (`read_src`, `own_refRes`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open Islands2 (Codes)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [IslandsTokBind GF (LCode Loc K B)] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI] [IslandsFin GF (LCode Loc K B) interpI]
  [IslandsEx GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

/-- RES-HEAD at a read node: a deeply normal source with no pin on top unfolding to a reader is a reader of the
    same atom and layout, its stored code unfolding to the target's. -/
theorem read_src {unf : ResCore.UnfR Loc K B} [ResCore.ResLaws unf]
    {Lg : Slot → (Share CAtom K B × Loc) → Prop} {Dg : Atom → Prop} {d : CAtom → Bool}
    (hD : ∀ e : Slot, Dg e.atom → d e = true) {σ ρ' : Share CAtom K B} {a' : CAtom}
    {L₀ : Layout B} {ℓ : Loc} (hp : ∀ x τ, σ ≠ .pin x τ) (hn : σ.dnf d = true)
    (h : unf Lg Dg (σ, ℓ) (.life (.read ρ') a' (.none L₀), ℓ)) :
    ∃ ρ, σ = .life (.read ρ) a' (.none L₀) ∧ unf Lg Dg (ρ, ℓ) (ρ', ℓ) := by
  have hnc : ResCore.NoClaimTop σ (.life (.read ρ') a' (.none L₀)) := by
    rintro t P rfl
    have hs := ResCore.ResLaws.srcHeadU_of hD hp (ResCore.ResLaws.dnf_not_loanTop hp hn)
      (ResCore.ResLaws.dnf_stripped hp hn) h
    simp [ResCore.SrcHeadU] at hs
  exact ResCore.ResLaws.head_read h hnc

/-- The place's witness is a reader node whose stored code `ρ` unfolds through a held log to `ρ'`, and the reader
    at `ρ'` is below the type. -/
theorem own_refRes {U : Share CAtom K B} {a : CAtom} {L : Layout B} {ℓ : Loc} :
    Timed.alive a.atom ∗ RawI.ownI (GF := GF) (.life (.read U) a (.none L)) ℓ ⊢@{T}
      upd iprop(∃ (ρ ρ' : Share CAtom K B) (a' : CAtom) (Zs : LogL Loc K B) (Ds : List Atom),
        ⌜Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((ρ, ℓ) : LCode Loc K B) (ρ', ℓ)⌝ ∧
        (evLog Zs Ds ∗ lerF ((.life (.read ρ') a' (.none L) : Share CAtom K B), ℓ)
          (.life (.read U) a (.none L), ℓ) ∗ RawI.rawI (.life (.read ρ) a' (.none L)) ℓ)) := by
  iintro ⟨#Ha, HO⟩
  have htag : Timed.alive a.atom ⊢@{T} ∃ w, ⌜a.atom ∉ w.dead⌝ ∧ Timed.now (· = w) := by
    unfold Timed.alive; exact RawI.now_tag
  ihave ⟨%w, %ha, #Hw⟩ := htag $$ Ha
  imod (own_dnfP (GF := GF) (τ := .life (.read U) a (.none L)) (ℓ := ℓ)) $$ HO with ⟨%σ, %hp, Hs, #HD, HR⟩
  by_cases hv : σ.Void
  · ihave %f := ((rawI_void (GF := GF) (ℓ := ℓ) hv).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ HR
    exact f.elim
  ihave #HW := (dnfN_whnfN_np (GF := GF) (Loc := Loc) (σ := σ) hp hv) $$ HD
  ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := (satF_whnf_dnf (GF := GF) (σ := σ)
    (τ := .life (.read U) a (.none L)) (ℓ := ℓ) hp) $$ [Hs]
  · isplitl [Hs]; iexact Hs; isplitl []; iexact HD; iexact HW
  ihave %hd := (deaths_dnf (GF := GF) (Loc := Loc) (σ := σ) (Ds := Ds)) $$ [HDs HD]
  · isplitl []; iexact HDs; iexact HD
  obtain ⟨d, hdD, hdn⟩ := hd
  ihave %hle := leF_atw (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) (c := (r, ℓ))
    (c' := (.life (.read U) a (.none L), ℓ)) $$ [Hw Hle]
  · isplitl []; iexact Hw; iexact Hle
  ihave %hwr := whnf_atw (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) (σ := r) $$ [Hw Hr]
  · isplitl []; iexact Hw; iexact Hr
  rcases read_inv (leHf_le hle.2) ha hwr with hvr | ⟨U', a', rfl, -, -⟩
  · exact (hv (ResCore.ResLaws.void_dnf (R := (r, ℓ)) hdD hp hdn hu hvr)).elim
  obtain ⟨ρ, rfl, hρ⟩ := read_src hdD hp hdn hu
  ihave #HL := leF_lerF (GF := GF) (c := ((.life (.read U') a' (.none L) : Share CAtom K B), ℓ))
    (c' := (.life (.read U) a (.none L), ℓ)) $$ Hle
  imodintro
  iexists ρ, U', a', Zs, Ds
  isplit; ipureintro; exact hρ
  isplitl [HE]; iexact HE
  isplitl []; iexact HL; iexact HR

end BorrowCheck.BL.RawI
