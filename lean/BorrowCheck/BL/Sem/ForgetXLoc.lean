module

public import BorrowCheck.BL.Sem.ForgetI
public import BorrowCheck.BL.Sem.Mem
public import BorrowCheck.BL.Sem.CodeLoc
public import BorrowCheck.BL.Spec.RefPointee

@[expose] public noncomputable section

/-! L4, located: C27 FORGET-X. A place whose unfolding through the log held is funded is disposed of (DISPOSE-X):
    keys by `dropX` (the unfolded content made `inertX` through `ResUnf`), owners by `own_inertX` / `own_unmark`
    then `dropX`, claims by `drop_claim`; the lender's unfolded step is the hypothesis `ResLend`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [IslandsTokBind GF (LCode Loc K B)] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [IslandsEx GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

instance finR_persistent {t : Slot} {c : LCode Loc K B} {f : Finset (Islands2.End (LCode Loc K B))} :
    Persistent (liftI (IslandsTok.FinR (GF := GF) t c f) : T) := by
  have := IslandsG.fin_persistent (GF := GF) (C := LCode Loc K B) t c f; infer_instance

instance evLog_persistent {Zs : LogL Loc K B} {Ds : List Atom} : Persistent (evLog (GF := GF) Zs Ds : T) := by
  unfold evLog evFin; infer_instance

instance evLog_affine {Zs : LogL Loc K B} {Ds : List Atom} : Affine (evLog (GF := GF) Zs Ds : T) :=
  ⟨evLog_drop⟩

variable {Zs : LogL Loc K B} {Ds : List Atom}

theorem disposeKeep_at (B₀ : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc) :
    fundedF (σ, ℓ) ∗ evLog Zs Ds ∗ rawI_at B₀ σ ℓ ⊢@{T} upd emp :=
  (sep_mono_right ((sep_mono_left evLog_drop).trans emp_sep.1)).trans (dispose_at B₀ σ ℓ)

theorem disposeKeep (σ : Share CAtom K B) (ℓ : Loc) :
    fundedF (σ, ℓ) ∗ evLog Zs Ds ∗ rawI σ ℓ ⊢@{T} upd emp :=
  (sep_mono_right ((sep_mono_left evLog_drop).trans emp_sep.1)).trans (dispose σ ℓ)

theorem disposesL_at (B₀ : Finset Atom) :
    ∀ (σs ρs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat) (ℓ₀ : Loc), ρs.length = σs.length →
    (∀ i (h : i < σs.length) (h' : i < ρs.length),
      fundedF (ρs[i], f (k + i)) ∗ evLog Zs Ds ∗ rawI_at B₀ σs[i] (f (k + i)) ⊢@{T} upd emp) →
    fundedF (.tuple ρs, ℓ₀) ∗ evLog Zs Ds ∗ rawsI_at B₀ σs f k ⊢@{T} upd emp
  | [], _, _, _, _, _, _ => by rw [rawsI_at]; iintro ⟨-, -, -⟩; imodintro; iempintro
  | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | σ :: σs, ρ :: ρs, f, k, ℓ₀, hl, hf => by
    rw [rawsI_at]
    iintro ⟨#HF, #HL, HR, HRs⟩
    have h0 : fundedF (ρ, f k) ∗ evLog Zs Ds ∗ rawI_at B₀ σ (f k) ⊢@{T} upd emp := hf 0 (by simp) (by simp)
    ihave H₁ := h0 $$ [HR]
    · isplitl []
      · iapply (fundedF_tuple_head (GF := GF) (σ := ρ) (σs := ρs) (ℓ := ℓ₀) (ℓ' := f k)); iexact HF
      isplitl []; iexact HL; iexact HR
    ihave H₂ := disposesL_at B₀ σs ρs f (k + 1) ℓ₀ (by simpa using hl)
      (fun i h₁ h₂ => by
        have := hf (i + 1) (by simpa using h₁) (by simpa using h₂)
        rwa [show k + (i + 1) = k + 1 + i by omega] at this) $$ [HRs]
    · isplitl []
      · iapply (fundedF_tuple_tail (GF := GF) (σ := ρ) (σs := ρs) (ℓ := ℓ₀) (ℓ' := ℓ₀)); iexact HF
      isplitl []; iexact HL; iexact HRs
    imod H₁; imod H₂
    imodintro; iempintro

theorem disposesL (σs ρs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat) (ℓ₀ : Loc) (hl : ρs.length = σs.length)
    (hf : ∀ i (h : i < σs.length) (h' : i < ρs.length),
      fundedF (ρs[i], f (k + i)) ∗ evLog Zs Ds ∗ rawI σs[i] (f (k + i)) ⊢@{T} upd emp) :
    fundedF (.tuple ρs, ℓ₀) ∗ evLog Zs Ds ∗ rawsI σs f k ⊢@{T} upd emp := by
  rw [← rawsI_at_empty]
  exact disposesL_at ∅ σs ρs f k ℓ₀ hl fun i h₁ h₂ => by rw [rawI_at_empty]; exact hf i h₁ h₂

theorem deaths_mem : ∀ {Ds : List Atom} {m : Atom}, m ∈ Ds → ([∗list] m ∈ Ds, Timed.dead m) ⊢@{T} Timed.dead m
  | m' :: Ds, m, h => (BigSepL.bigSepL_cons (Φ := fun _ (m : Atom) => (Timed.dead m : T))).1.trans <| by
    rcases List.mem_cons.1 h with rfl | h
    · exact sep_elim_left
    · exact sep_elim_right.trans (deaths_mem h)

theorem evLog_dead {m : Atom} (h : m ∈ Ds) : evLog Zs Ds ⊢@{T} Timed.dead m := sep_elim_right.trans (deaths_mem h)

theorem forgetsL_at (B₀ : Finset Atom) :
    ∀ (σs ρs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat), ρs.length = σs.length →
    (∀ i (h : i < σs.length) (h' : i < ρs.length),
      dnfN σs[i] ∗ dropF ρs[i] ∗ evLog Zs Ds ∗ rawI_at B₀ σs[i] (f (k + i)) ⊢@{T}
        upd (liftI (Mem.cell (f (k + i)) σs[i].layout))) →
    dnfsN σs ∗ dropF (.tuple ρs) ∗ evLog Zs Ds ∗ rawsI_at B₀ σs f k ⊢@{T} upd (liftI (cellsI (σs.map Share.layout) f k))
  | [], _, _, _, _, _ => by rw [rawsI_at]; iintro ⟨-, -, -, -⟩; imodintro; iempintro
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | σ :: σs, ρ :: ρs, f, k, hl, hf => by
    rw [rawsI_at]
    iintro ⟨#IH, #HD, #HL, HR, HRs⟩
    have h0 : dnfN σ ∗ dropF ρ ∗ evLog Zs Ds ∗ rawI_at B₀ σ (f k) ⊢@{T} upd (liftI (Mem.cell (f k) σ.layout)) :=
      hf 0 (by simp) (by simp)
    ihave H₁ := h0 $$ [HR]
    · isplitl []; iapply (dnfsN_head (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact IH; isplitl []
      · iapply (dropF_tuple_head (GF := GF) (Loc := Loc) (σ := ρ) (σs := ρs)); iexact HD
      isplitl []; iexact HL; iexact HR
    ihave H₂ := forgetsL_at B₀ σs ρs f (k + 1) (by simpa using hl)
      (fun i h₁ h₂ => by
        have := hf (i + 1) (by simpa using h₁) (by simpa using h₂)
        rwa [show k + (i + 1) = k + 1 + i by omega] at this) $$ [HRs]
    · isplitl []; iapply (dnfsN_tail (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact IH; isplitl []
      · iapply (dropF_tuple_tail (GF := GF) (Loc := Loc) (σ := ρ) (σs := ρs)); iexact HD
      isplitl []; iexact HL; iexact HRs
    imod H₁; imod H₂
    imodintro
    simp only [List.map_cons, cellsI]
    iapply (liftT_sep (GF := GF) (Loc := Loc) (K := K) (B := B))
    isplitl [H₁]; iexact H₁; iexact H₂

theorem forgetsL (σs ρs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat) (hl : ρs.length = σs.length)
    (hf : ∀ i (h : i < σs.length) (h' : i < ρs.length),
      dnfN σs[i] ∗ dropF ρs[i] ∗ evLog Zs Ds ∗ rawI σs[i] (f (k + i)) ⊢@{T}
        upd (liftI (Mem.cell (f (k + i)) σs[i].layout))) :
    dnfsN σs ∗ dropF (.tuple ρs) ∗ evLog Zs Ds ∗ rawsI σs f k ⊢@{T} upd (liftI (cellsI (σs.map Share.layout) f k)) := by
  rw [← rawsI_at_empty]
  exact forgetsL_at ∅ σs ρs f k hl fun i h₁ h₂ => by rw [rawI_at_empty]; exact hf i h₁ h₂

end BorrowCheck.BL.RawI
