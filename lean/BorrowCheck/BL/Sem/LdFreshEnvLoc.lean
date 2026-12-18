module

public import BorrowCheck.BL.Sem.LdFreshAtLoc
public import BorrowCheck.BL.Spec.LdFreshWalk
public import BorrowCheck.BL.Sem.SeatLoc
public import BorrowCheck.BL.Sem.HeadCodesLoc

@[expose] public noncomputable section

/-! L4, located: an environment's meaning at locations `η`, and the access to one of its places. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.RawI

variable [Adts]

open Iris Iris.BI Timed IslandsI
open ResCore
open BorrowCheck.BC FromBC

variable {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val BC.Shape]
  [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK BC.Shape)] [IslandsIdxTok0 GF (LCode Loc BCK BC.Shape)] [IslandsExTok GF] [LeafI GF BCK]
  [IslandsG GF (LCode Loc BCK BC.Shape) interpI] [IslandsO GF (LCode Loc BCK BC.Shape) interpI]
  [IslandsFin GF (LCode Loc BCK BC.Shape) interpI]
  [IslandsIdxTok GF (LCode Loc BCK BC.Shape) interpI] [IslandsIdx GF (LCode Loc BCK BC.Shape) interpI]
  [IslandsIdxW GF (LCode Loc BCK BC.Shape) interpI] [RdrSwitch GF Loc Val BCK BC.Shape interpI]

local notation "T" => tProp GF (LCode Loc BCK BC.Shape)

/-- The places of an environment at locations `η`, read through `ι`. -/
def envOwnL (η : String → Loc) (ι : Interp CAtom) (Ω : Env) : T :=
  [∗list] p ∈ Ω.bindings, ownI (shareIn ι p.2) (η p.1)

theorem env_binding {Ω : Env} {x : String} {i : Nat} {τ : Ty} (hx : Ω.pos x = some i)
    (hl : Ω.lookup i = some τ) : Ω.bindings[i]? = some (x, τ) := by
  obtain ⟨hi, hn, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hx
  simp only [Env.lookup, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hl
  rw [List.getElem?_eq_getElem hi, Option.some.injEq]
  rcases h : Ω.bindings[i] with ⟨y, τ'⟩
  rw [h] at hn hl
  simp only [beq_iff_eq] at hn
  simp_all

theorem envOwnL_acc {η : String → Loc} {ι : Interp CAtom} {Ω : Env} {x : String} {i : Nat} {τx : Ty}
    (hx : Ω.pos x = some i) (hl : Ω.lookup i = some τx) :
    envOwnL η ι Ω ⊢@{T} ownI (shareIn ι τx) (η x) ∗
      ∀ τ' : Ty, ownI (shareIn ι τ') (η x) -∗ envOwnL η ι (Ω.update i τ') := by
  have hb := env_binding hx hl
  obtain ⟨l⟩ := Ω
  have hb' : l[i]? = some (x, τx) := hb
  have e : ∀ τ', Env.update ⟨l⟩ i τ' = ⟨l.set i (x, τ')⟩ := fun τ' => by
    unfold Env.update; simp only [hb']
  have hacc := BigSepL.bigSepL_insert_acc (PROP := T)
    (Φ := fun _ q => ownI (GF := GF) (shareIn ι q.2) (η q.1)) hb'
  unfold envOwnL
  iintro H
  icases hacc $$ H with ⟨H1, H2⟩
  iframe H1
  iintro %τ' H3
  rw [e τ']
  ispecialize H2 $$ %(x, τ') H3
  iexact H2

end BorrowCheck.BL.RawI
