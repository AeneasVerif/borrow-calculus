module

public import BorrowCheck.BL.Sem.MatchOwnHandELoc
public import BorrowCheck.BL.Sem.MatchOwnDnfLoc
public import BorrowCheck.BL.Sem.MatchOwnDSLoc

@[expose] public noncomputable section

/-! L4, located: THE WALK IN HAND WITH RE-NORMALISATION (item (d)): the content of a live key or owner opened in hand
    is normalised deeply (`own_dnfS`) before it is walked, and the hole is closed with the walked content. The code in
    hand changes along `Renorm` (contents of edit nodes lowered, continuations of dead owners re-walked); the order by
    the congruence at an edit node's content. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI
open Islands2 (Codes)
open Worlds (dead dead_mono)

section HandN

open BorrowCheck.BC FromBC

variable [Adts]
variable {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val Shape] [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK Shape)] [IslandsIdxTok0 GF (LCode Loc BCK Shape)] [IslandsExTok GF] [LeafI GF BCK] [IslandsG GF (LCode Loc BCK Shape) interpI]
  [IslandsO GF (LCode Loc BCK Shape) interpI] [SeatReads GF (LCode Loc BCK Shape) Loc interpI]
  [IslandsIdxTok GF (LCode Loc BCK Shape) interpI] [IslandsIdx GF (LCode Loc BCK Shape) interpI]
  [IslandsFin GF (LCode Loc BCK Shape) interpI] [IslandsIdxW GF (LCode Loc BCK Shape) interpI]
  [IslandsIdxHead GF (LCode Loc BCK Shape) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

local notation "TP" => tProp GF (LCode Loc BCK Shape)

theorem rawI_tuple_cellN {σs : List (Share CAtom BCK Shape)} {i : Nat} {ℓ : Loc} (hi : i < σs.length) :
    rawI (.tuple σs) ℓ ⊢@{TP} iprop(liftI (Mem.node ℓ σs.length) ∗ (rawI σs[i] (Mem.field GF ℓ i) ∗
      ∀ σ', rawI σ' (Mem.field GF ℓ i) -∗ liftI (Mem.node ℓ σs.length) -∗ rawI (.tuple (σs.set i σ')) ℓ)) := by
  have hs := rawsI_set (GF := GF) (f := Mem.field GF ℓ) (k := 0) hi
  simp only [Nat.zero_add] at hs
  rw [rawI_tuple]
  iintro ⟨Hn, HRs⟩
  ihave ⟨HY, HB⟩ := hs $$ HRs
  iframe Hn HY
  iintro %σ' HY Hn
  ihave H := HB $$ %σ' HY
  rw [rawI_tuple, List.length_set]
  iframe Hn H

theorem rawI_con_cellN {b : Shape} {σs : List (Share CAtom BCK Shape)} {n i : Nat} {ℓ : Loc} (hi : i < σs.length) :
    rawI (.variant b [(n, σs)]) ℓ ⊢@{TP} iprop(liftI (Mem.cnode ℓ b n σs.length) ∗ (rawI σs[i] (Mem.cfield GF ℓ n i) ∗
      ∀ σ', rawI σ' (Mem.cfield GF ℓ n i) -∗ liftI (Mem.cnode ℓ b n σs.length) -∗
        rawI (.variant b [(n, σs.set i σ')]) ℓ)) := by
  have hs := rawsI_set (GF := GF) (f := Mem.cfield GF ℓ n) (k := 0) hi
  simp only [Nat.zero_add] at hs
  rw [rawI, rawAltsI]
  iintro ⟨Hn, HRs⟩
  ihave ⟨HY, HB⟩ := hs $$ HRs
  iframe Hn HY
  iintro %σ' HY Hn
  ihave H := HB $$ %σ' HY
  rw [rawI, rawAltsI, List.length_set]
  iframe Hn H

theorem rawI_ptr_cellN {b : Shape} {x : Nat} {σ₂ : Share CAtom BCK Shape} {ℓ ℓ' : Loc} (hx : Mem.addr GF ℓ' = x) :
    rawI (.ptr b (.pin x σ₂)) ℓ ⊢@{TP} iprop(liftI (Mem.ptr ℓ b ℓ' σ₂.layout) ∗ (rawI σ₂ ℓ' ∗
      ∀ (σ' : Share CAtom BCK Shape) (_ : σ'.layout = σ₂.layout ∧ σ'.RefPointee = σ₂.RefPointee), rawI σ' ℓ' -∗
        liftI (Mem.ptr ℓ b ℓ' σ₂.layout) -∗ rawI (.ptr b (.pin x σ')) ℓ)) := by
  rw [rawI_ptr]
  simp only [rawI_pin, Share.layout_pin]
  iintro ⟨%ℓ'', Hp, Htk, %hq, %hx', HR⟩
  have e : ℓ'' = ℓ' := Mem.addr_inj (hx'.trans hx.symm)
  subst e
  iframe Hp HR
  iintro %σ' %hL HR Hp
  rw [rawI_ptr]
  simp only [rawI_pin, Share.layout_pin]
  iexists ℓ''
  rw [hL.1]
  iframe Hp Htk
  isplit
  · ipureintro; exact ⟨by simp only [Share.pinOf]; rw [hx'], fun h => hL.2.trans (hq.2 h)⟩
  · isplit; ipureintro; exact hx'; iexact HR

theorem rawI_pin_out {y : Nat} {σ : Share CAtom BCK Shape} {ℓ : Loc} :
    rawI (.pin y σ) ℓ ⊢@{TP} iprop(⌜Mem.addr GF ℓ = y⌝ ∧ rawI σ ℓ) := by rw [rawI_pin]

theorem rawI_pin_in {y : Nat} {σ : Share CAtom BCK Shape} {ℓ : Loc} :
    iprop(⌜Mem.addr GF ℓ = y⌝ ∧ rawI σ ℓ) ⊢@{TP} rawI (.pin y σ) ℓ := by rw [rawI_pin]

theorem dnfN_at {w : World} {σ : Share CAtom BCK Shape} :
    now (· = w) ∗ dnfN (GF := GF) (Loc := Loc) σ ⊢@{TP} ⌜σ.dnf (dead w) = true⌝ := by
  unfold dnfN; exact now_at

end HandN

end BorrowCheck.BL.ResCore
