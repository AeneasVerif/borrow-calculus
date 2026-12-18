module

public import BorrowCheck.BL.Sem.TypedI
public import BorrowCheck.BL.Sem.DnfLoc
public import BorrowCheck.BL.Sem.DnfYLoc

@[expose] public noncomputable section

/-! L4: a place of a type has a deeply normal witness. The split asked by `norm` is a structural recursion on
    the share: deeply normal, or a claim or a lender at a dead atom with the way to plug back what it yields. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

variable {σ τ : Share CAtom K B} {ℓ : Loc}

theorem rawI_pin_intro {x : Nat} : iprop(⌜Mem.addr GF ℓ = x⌝ ∧ rawI σ ℓ) ⊢@{T} rawI (.pin x σ) ℓ := by
  rw [rawI]

/-- A place of a type has a deeply normal witness: the registry opens every dead loan and lender in its
    owned structure (`normY`), then the keys of the dead borrowers over a continuation are dropped (`stripWY`);
    both steps stay below after unfolding (`NLe`), merged into `SatF` by NLe-SAT. -/
theorem own_dnf [IslandsTokBind GF (LCode Loc K B)] [IslandsEx GF (LCode Loc K B) interpI]
    [IslandsFin GF (LCode Loc K B) interpI] :
    ownI τ ℓ ⊢@{T} upd iprop(∃ σ, SatF (σ, ℓ) (τ, ℓ) ∗ dnfN σ ∗ rawI σ ℓ) := by
  unfold ownI
  iintro ⟨%σ, Hs, HR⟩
  ihave HN := (IslandsEx.normY_ex (interp := interpI) (fun B₀ c => rawI_at B₀ c.1 c.2) rebindable_rawI dnfT
    rawI_dnf_splitYEx (c := (σ, ℓ)) : _ ⊢@{T} upd _) $$ HR
  imod HN with ⟨%c', H1, #HD, HR⟩
  obtain ⟨σ', ℓ'⟩ := c'
  ihave HS := stripWY σ' ℓ' $$ [HR]
  · isplitl []; unfold dnfGN; unfold dnfT at *; iexact HD; iexact HR
  imod HS with ⟨%σ₀, -, H0, #HD', HR⟩
  ihave H1 := nleU_nle (GF := GF) (c' := ((σ', ℓ') : LCode Loc K B)) (c := (σ, ℓ)) $$ H1
  ihave H := (nle_trans (GF := GF) (c'' := ((σ₀, ℓ') : LCode Loc K B)) (c' := (σ', ℓ')) (c := (σ, ℓ))) $$ [H0 H1]
  · isplitl [H0]; iexact H0; iexact H1
  ihave HN := (nle_sat (interp := interpI) (c' := ((σ₀, ℓ') : LCode Loc K B)) (c := (σ, ℓ)) (p := (τ, ℓ))) $$ [H Hs]
  · isplitl [H]; iexact H; iexact Hs
  imod HN
  ihave ⟨%hl, HN⟩ := satF_locEq (GF := GF) (σ := σ₀) (τ := τ) (ℓ := ℓ) (ℓ' := ℓ') $$ HN
  subst hl
  imodintro
  iexists σ₀
  isplitl [HN]; iexact HN
  isplitl []; iexact HD'; iexact HR

theorem rawI_unpin_l : ∀ {σ : Share CAtom K B} {ℓ : Loc}, rawI (GF := GF) σ ℓ ⊢ rawI σ.unpin ℓ
  | .pin x σ, ℓ => by rw [rawI]; exact and_elim_r.trans rawI_unpin_l
  | .val _, _ | .empty _, _ | .tuple _, _ | .variant _ _, _ | .ptr _ _, _ | .none _, _ | .life _ _ _, _
  | .nom _ _ _ _, _ | .fn _ _ _, _ | .ex _ _, _ => .rfl

/-- A place of a type has a deeply normal witness with no pin on top, below the type after unfolding. -/
theorem own_dnfP [IslandsTokBind GF (LCode Loc K B)] [IslandsEx GF (LCode Loc K B) interpI]
    [IslandsFin GF (LCode Loc K B) interpI] : ownI τ ℓ ⊢@{T} upd iprop(∃ σ, ⌜∀ x υ, σ ≠ .pin x υ⌝ ∧
    (SatF (σ, ℓ) (τ, ℓ) ∗ dnfN σ ∗ rawI σ ℓ)) := by
  iintro HO
  imod own_dnf (GF := GF) (τ := τ) (ℓ := ℓ) $$ HO with ⟨%σ, Hs, #HD, HR⟩
  imodintro
  iexists σ.unpin
  isplit; ipureintro; exact ResCore.unpin_not_pin σ
  isplitl [Hs]
  · iapply (satF_unpin (GF := GF) (σ := σ) (τ := τ) (ℓ := ℓ)); isplitl [Hs]; iexact Hs; iexact HD
  isplitl []
  · iapply (dnfN_unpinU (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ)); iexact HD
  · iapply (rawI_unpin_l (GF := GF) (σ := σ) (ℓ := ℓ)); iexact HR

end BorrowCheck.BL.RawI
