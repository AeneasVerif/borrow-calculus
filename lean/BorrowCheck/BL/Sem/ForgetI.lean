module

public import BorrowCheck.BL.Sem.DnfI

@[expose] public noncomputable section

/-! L4: forgetting a place. A funded share is DISPOSED of (claims dropped by `drop_claim`, keys by `drop` under
    the certificate of `fundedF_inert`, cells let go); a droppable place gives back its CELL (its witness made
    deeply normal first, `own_dnf`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

variable {σ τ : Share CAtom K B} {ℓ : Loc} {L : Layout B}

theorem liftT {X Y : IProp GF} (h : X ⊢ Y) : liftI X ⊢@{T} liftI Y := liftI_mono h

theorem liftT_sep {X Y : IProp GF} : liftI X ∗ liftI Y ⊢@{T} liftI iprop(X ∗ Y) := liftI_sep.2

theorem void_elim {X Y : T} [Affine X] (h : σ.Void) : X ∗ rawI σ ℓ ⊢@{T} Y :=
  sep_elim_right.trans ((rawI_void h).trans false_elim)

mutual
/-- A funded place is disposed of. -/
theorem dispose : ∀ (σ : Share CAtom K B) (ℓ : Loc), fundedF (σ, ℓ) ∗ rawI σ ℓ ⊢@{T} upd emp
  | .val _, ℓ => by rw [rawI]; iintro ⟨-, -⟩; imodintro; iempintro
  | .empty _, ℓ => by rw [rawI]; iintro ⟨-, -⟩; imodintro; iempintro
  | .none _, ℓ => by rw [rawI]; iintro ⟨-, -⟩; imodintro; iempintro
  | .tuple σs, ℓ => by
    rw [rawI]
    iintro ⟨#HF, -, HR⟩
    iapply (disposes σs (Mem.field GF ℓ) 0 ℓ)
    isplitl []; iexact HF; iexact HR
  | .variant b alts, ℓ => by rw [rawI]; exact disposeAlts alts b ℓ
  | .ptr b σ, ℓ => by
    rw [rawI]
    iintro ⟨#HF, %ℓ', -, -, HR⟩
    iapply (dispose σ ℓ')
    isplitl []
    · iapply (fundedF_ptr (GF := GF) (b := b) (σ := σ) (ℓ := ℓ) (ℓ' := ℓ')); iexact HF
    · iexact HR
  | .pin x σ, ℓ => by
    rw [rawI]
    iintro ⟨#HF, %_, HR⟩
    iapply (dispose σ ℓ)
    isplitl []
    · iapply (fundedF_pin (GF := GF) (x := x) (σ := σ) (ℓ := ℓ)); iexact HF
    · iexact HR
  | .life .none a P, ℓ => by
    rw [rawI]
    iintro ⟨#HF, -, HC⟩
    iapply (drop_claimF (interp := interpI) (s := a) (p := (P, ℓ)))
    isplitl []
    · iapply (fundedF_loan (GF := GF) (a := a) (τ := P) (ℓ := ℓ)); iexact HF
    · iexact HC
  | .life (.edit C P) a σ', ℓ => by
    by_cases h : ∃ L, σ' = .none L
    · obtain ⟨L, rfl⟩ := h
      rw [rawI]
      iintro ⟨#HF, -, HK⟩
      iapply (IslandsG.drop (interp := interpI) (s := a) (c := (C, ℓ)) (p := (P, ℓ)))
      isplitl []
      · iapply (fundedF_inert (GF := GF) (C := C) (P := P) (a := a) (L := L) (ℓ := ℓ) (s := a) rfl); iexact HF
      · iexact HK
    rw [rawI_owner (fun L e => h ⟨L, e⟩)]
    iintro ⟨#HF, -, HK, HO⟩
    ihave ⟨-, HR⟩ := ownerK_split (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HO
    ihave #HI := fundedF_owner_inert (GF := GF) (C := C) (P := P) (σ' := σ') (a := a) (ℓ := ℓ) (s := a) rfl $$ HF
    ihave Hal := (Timed.dead_or_alive (a := a.atom) : emp ⊢@{T} _) $$ []
    · iempintro
    ihave HX : upd (iprop(emp) : T) $$ [HK Hal]
    · icases Hal with (#Ha | #Ha)
      · iapply (owner_drop_dead (GF := GF) (s := a) (C := C) (P := P) (ℓ := ℓ)); isplitl []; iexact Ha; iexact HK
      · imod IslandsO.own_unmark (interp := interpI) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) $$ [HK] with HK
        · isplitl []; iexact Ha; iexact HK
        iapply (IslandsG.drop (interp := interpI) (s := a) (c := (C, ℓ)) (p := (P, ℓ))); isplitl []; iexact HI; iexact HK
    imod HX
    iapply (dispose σ' ℓ)
    isplitl []
    · iapply (fundedF_owner_cont (GF := GF) (C := C) (P := P) (a := a) (σ' := σ') (ℓ := ℓ)); iexact HF
    iexact HR
  | .life .show a σ', ℓ => by
    rw [rawI_show]
    iintro ⟨#HF, %pk, HK⟩
    iapply (drop_showX (interp := interpI) (s := a) (c := (σ', ℓ)) (p := pk))
    isplitl []
    · iapply (funded_fundedOnX (GF := GF) (c := ((σ', ℓ) : LCode Loc K B)))
      iapply (fundedF_on (GF := GF) (c := ((σ', ℓ) : LCode Loc K B)))
      iapply (fundedF_show (GF := GF) (a := a) (τ := σ') (ℓ := ℓ)); iexact HF
    · iexact HK
  | .life (.read _) _ σ', ℓ => by
    cases σ' with
    | none L => rw [rawI]; iintro ⟨-, -⟩; imodintro; iempintro
    | _ => exact void_elim (by simp [Share.Void])
  | .nom _ _ _ _, _ => void_elim trivial
  | .fn (.decl _) _ _, ℓ | .fn (.ty _) _ _, ℓ => by rw [rawI]; iintro ⟨-, -⟩; imodintro; iempintro
termination_by σ => 3 * σ.size
decreasing_by all_goals simp only [Share.size, Access.size]; omega

theorem disposes : ∀ (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat) (ℓ₀ : Loc),
    fundedF (.tuple σs, ℓ₀) ∗ rawsI σs f k ⊢@{T} upd emp
  | [], _, _, _ => by rw [rawsI]; iintro ⟨-, -⟩; imodintro; iempintro
  | σ :: σs, f, k, ℓ₀ => by
    rw [rawsI]
    iintro ⟨#HF, HR, HRs⟩
    ihave H₁ := dispose σ (f k) $$ [HR]
    · isplitl []
      · iapply (fundedF_tuple_head (GF := GF) (σ := σ) (σs := σs) (ℓ := ℓ₀) (ℓ' := f k)); iexact HF
      · iexact HR
    ihave H₂ := disposes σs f (k + 1) ℓ₀ $$ [HRs]
    · isplitl []
      · iapply (fundedF_tuple_tail (GF := GF) (σ := σ) (σs := σs) (ℓ := ℓ₀) (ℓ' := ℓ₀)); iexact HF
      · iexact HRs
    imod H₁; imod H₂
    imodintro; iempintro
termination_by σs => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem disposeAlts : ∀ (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc),
    fundedF (.variant b alts, ℓ) ∗ rawAltsI alts b ℓ ⊢@{T} upd emp
  | [], _, _ => by rw [rawAltsI]; exact sep_elim_right.trans false_elim
  | [(n, σs)], b, ℓ => by
    rw [rawAltsI]
    iintro ⟨#HF, ⟨-, HR⟩⟩
    iapply (disposes σs (Mem.cfield GF ℓ n) 0 ℓ)
    isplitl []
    · iapply (fundedF_alts_head (GF := GF) (b := b) (n := n) (σs := σs) (alts := []) (ℓ := ℓ) (ℓ' := ℓ))
      iexact HF
    · iexact HR
  | _ :: _ :: _, _, _ => by rw [rawAltsI]; exact sep_elim_right.trans false_elim
termination_by alts => 3 * Share.altsSize alts + 2
decreasing_by all_goals simp only [Share.altsSize]; omega
end

/-! ## Forgetting a place: its cell comes back -/

/-- Cells at `f k`, `f (k+1)`, … of the layouts `Ls`. -/
def cellsI : List (Layout B) → (Nat → Loc) → Nat → IProp GF
  | [], _, _ => iprop(emp)
  | L :: Ls, f, k => iprop(Mem.cell (f k) L ∗ cellsI Ls f (k + 1))

theorem cellsI_bigSepL : ∀ {Ls : List (Layout B)} {f : Nat → Loc} {k : Nat},
    cellsI Ls f k ⊢ [∗list] i ↦ L ∈ Ls, Mem.cell (GF := GF) (f (k + i)) L
  | [], _, _ => .rfl
  | L :: Ls, f, k =>
    sep_mono_right ((cellsI_bigSepL (Ls := Ls) (f := f) (k := k + 1)).trans
      (BigSepL.bigSepL_mono fun {i _} _ => by rw [show k + 1 + i = k + (i + 1) by omega]))

theorem cellsI_bigSepL₀ {Ls : List (Layout B)} {f : Nat → Loc} :
    cellsI Ls f 0 ⊢ [∗list] i ↦ L ∈ Ls, Mem.cell (GF := GF) (f i) L :=
  cellsI_bigSepL.trans (BigSepL.bigSepL_mono fun {i _} _ => by rw [Nat.zero_add])

theorem leafI_cell {k : K} : RawI.leafI (GF := GF) ℓ k ⊢ Mem.cell ℓ (Leaf.lay k) := by
  unfold RawI.leafI Mem.cell
  iintro ⟨%v, Hp, Hi⟩
  ihave %h := RawI.LeafI.interp_fits (GF := GF) (Loc := Loc) (B := B) $$ Hi
  iexists v
  isplitl [Hp]; iexact Hp; ipureintro; exact h

mutual
theorem forgetW : ∀ (σ : Share CAtom K B) (ℓ : Loc),
    dnfN σ ∗ dropF σ ∗ rawI σ ℓ ⊢@{T} upd (liftI (Mem.cell ℓ σ.layout))
  | .val k, ℓ => by
    rw [rawI, Share.layout_val]; iintro ⟨-, -, HR⟩; imodintro
    iapply (liftT (Loc := Loc) (K := K) (B := B) (leafI_cell (GF := GF) (ℓ := ℓ) (k := k))); iexact HR
  | .empty L, ℓ => by rw [rawI, Share.layout_empty]; iintro ⟨-, -, HR⟩; imodintro; iexact HR
  | .none _, ℓ => by
    rw [rawI]
    iintro ⟨-, #HD, -⟩
    ihave %h := ((dropF_none (GF := GF) (Loc := Loc)).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ HD
    exact h.elim
  | .tuple σs, ℓ => by
    rw [rawI, Share.layout_tuple]
    iintro ⟨#IH, #HD, Hn, HR⟩
    ihave HC := forgetsW σs (Mem.field GF ℓ) 0 $$ [HR]
    · isplitl []; iapply (dnfN_tuple (GF := GF) (Loc := Loc) (K := K) (B := B)).1; iexact IH
      isplitl []; iexact HD; iexact HR
    imod HC
    imodintro
    have := Mem.tuple_cell (GF := GF) (ℓ := ℓ) (Ls := σs.map Share.layout)
    rw [List.length_map] at this
    iapply (liftT (Loc := Loc) (K := K) (B := B) ((sep_mono_right cellsI_bigSepL₀).trans this))
    iapply (liftT_sep (GF := GF) (Loc := Loc) (K := K) (B := B))
    isplitl [Hn]; iexact Hn; iexact HC
  | .variant b alts, ℓ => by rw [rawI, Share.layout_variant]; exact forgetAlts alts b ℓ
  | .ptr b σ, ℓ => by
    rw [rawI, Share.layout_ptr]
    iintro ⟨-, #HD, %ℓ', Hp, -, HR⟩
    ihave H := dispose σ ℓ' $$ [HR]
    · isplitl []
      · iapply (dropF_ptr (GF := GF) (b := b) (σ := σ) (ℓ' := ℓ')); iexact HD
      · iexact HR
    imod H
    imodintro
    iapply (liftT (Loc := Loc) (K := K) (B := B) (Mem.ptr_cell (GF := GF))); iexact Hp
  | .pin x σ, ℓ => by
    rw [rawI, Share.layout_pin]
    iintro ⟨#IH, #HD, %_, HR⟩
    iapply (forgetW σ ℓ)
    isplitl []; iapply (dnfN_pin (GF := GF) (Loc := Loc) (K := K) (B := B) (x := x)).1; iexact IH
    isplitl []
    · iapply (dropF_pin (GF := GF) (Loc := Loc) (x := x) (σ := σ)); iexact HD
    · iexact HR
  | .life .none a P, ℓ => by
    iintro ⟨#IH, #HD, HR⟩
    ihave #Hd := dropF_loan_dead (GF := GF) (Loc := Loc) (τ := P) $$ HD
    ihave %h := ((dnfN_loan_dead (GF := GF) (Loc := Loc) (K := K) (B := B) (P := P)).trans false_elim :
      _ ⊢@{T} ⌜False⌝) $$ [IH Hd]
    · isplitl [] <;> iassumption
    exact h.elim
  | .life (.edit C P) a σ', ℓ => by
    by_cases h : ∃ L, σ' = .none L
    · obtain ⟨L, rfl⟩ := h
      iintro ⟨-, #HD, HR⟩
      ihave %h := ((dropF_edit_none (GF := GF) (Loc := Loc) (C := C) (P := P) (a := a) (L := L)).trans false_elim :
        _ ⊢@{T} ⌜False⌝) $$ HD
      exact h.elim
    rw [rawI_owner (fun L e => h ⟨L, e⟩), Share.layout_life]
    iintro ⟨#IH, #HD, -, HK, HO⟩
    ihave ⟨#HG, HR⟩ := ownerK_split (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HO
    ihave Hal := (Timed.dead_or_alive (a := a.atom) : emp ⊢@{T} _) $$ []

    · iempintro
    icases Hal with (#Ha | #Ha)
    rotate_left
    · ihave #Hs := dropF_edit_alive (GF := GF) (Loc := Loc) (σ := σ') (C := C) (P := P) (a := a) $$ [HD Ha]
      · isplitl [] <;> iassumption
      ihave #Hd := owner_dead (GF := GF) (Loc := Loc) (a := a.atom) (σ' := σ') $$ []
      · isplitl []; iexact Hs; iexact HG
      ihave %f := ((Timed.dead_alive (a := a.atom)).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ [Hd Ha]
      · isplitl []; iexact Hd; iexact Ha
      exact f.elim
    ihave %f := ((dnfN_edit_dead (GF := GF) (Loc := Loc) (C := C) (P := P) (a := a) (σ := σ')
      (fun L e => h ⟨L, e⟩)).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ [IH Ha]
    · isplitl []; iexact IH; iexact Ha
    exact f.elim
  | .life .show a σ', ℓ => by
    iintro ⟨#IH, #HD, HR⟩
    ihave #Ha := (dnfN_show (GF := GF) (Loc := Loc) (K := K) (B := B) (P := σ') (a := a)).1 $$ IH
    ihave %h := ((dropF_show_alive (GF := GF) (Loc := Loc) (τ := σ') (a := a)).trans false_elim :
      _ ⊢@{T} ⌜False⌝) $$ [HD Ha]
    · isplitl [] <;> iassumption
    exact h.elim
  | .life (.read U) a σ', ℓ => by
    cases σ' with
    | none L =>
      rw [rawI]
      iintro ⟨-, #HD, -⟩
      ihave %h := ((dropF_read_none (GF := GF) (Loc := Loc) (U := U) (a := a) (L := L)).trans false_elim :
        _ ⊢@{T} ⌜False⌝) $$ HD
      exact h.elim
    | _ => exact (sep_assoc.mpr).trans (void_elim (by simp [Share.Void]))
  | .nom _ _ _ _, _ => (sep_assoc.mpr).trans (void_elim trivial)
  | .fn (.decl k) ats b, ℓ => by
    rw [rawI, Share.layout_fn]; iintro ⟨-, -, HR⟩; imodintro
    iapply (liftT (Loc := Loc) (K := K) (B := B) (fnCellI_cell (GF := GF) (ℓ := ℓ) (k := k) (b := b))); iexact HR
  | .fn (.ty _) _ _, _ => (sep_assoc.mpr).trans (sep_elim_right.trans (rawI_fnTy.trans false_elim))
termination_by σ => 3 * σ.size
decreasing_by all_goals simp only [Share.size]; omega

theorem forgetsW : ∀ (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat),
    dnfsN σs ∗ dropF (.tuple σs) ∗ rawsI σs f k ⊢@{T} upd (liftI (cellsI (σs.map Share.layout) f k))
  | [], _, _ => by rw [rawsI]; iintro ⟨-, -, -⟩; imodintro; iempintro
  | σ :: σs, f, k => by
    rw [rawsI]
    iintro ⟨#IH, #HD, HR, HRs⟩
    ihave H₁ := forgetW σ (f k) $$ [HR]
    · isplitl []; iapply (dnfsN_head (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact IH; isplitl []
      · iapply (dropF_tuple_head (GF := GF) (Loc := Loc) (σ := σ) (σs := σs)); iexact HD
      · iexact HR
    ihave H₂ := forgetsW σs f (k + 1) $$ [HRs]
    · isplitl []; iapply (dnfsN_tail (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact IH; isplitl []
      · iapply (dropF_tuple_tail (GF := GF) (Loc := Loc) (σ := σ) (σs := σs)); iexact HD
      · iexact HRs
    imod H₁; imod H₂
    imodintro
    simp only [List.map_cons, cellsI]
    iapply (liftT_sep (GF := GF) (Loc := Loc) (K := K) (B := B))
    isplitl [H₁]; iexact H₁; iexact H₂
termination_by σs => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem forgetAlts : ∀ (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc),
    dnfN (.variant b alts) ∗ dropF (.variant b alts) ∗ rawAltsI alts b ℓ ⊢@{T} upd (liftI (Mem.cell ℓ (.base b)))
  | [], _, _ => by rw [rawAltsI]; exact sep_assoc.mpr.trans (sep_elim_right.trans false_elim)
  | [(n, σs)], b, ℓ => by
    rw [rawAltsI]
    iintro ⟨#IH, #HD, ⟨Hn, HR⟩⟩
    ihave HC := forgetsW σs (Mem.cfield GF ℓ n) 0 $$ [HR]
    · isplitl []; iapply (dnfN_variant1 (GF := GF) (Loc := Loc) (K := K) (B := B) (b := b) (n := n)).1; iexact IH
      isplitl []
      · iapply (dropF_alts_head (GF := GF) (Loc := Loc) (b := b) (n := n) (σs := σs) (alts := [])); iexact HD
      · iexact HR
    imod HC
    imodintro
    have := Mem.con_cell (GF := GF) (ℓ := ℓ) (b := b) (n := n) (Ls := σs.map Share.layout)
    rw [List.length_map] at this
    iapply (liftT (Loc := Loc) (K := K) (B := B) ((sep_mono_right cellsI_bigSepL₀).trans this))
    iapply (liftT_sep (GF := GF) (Loc := Loc) (K := K) (B := B))
    isplitl [Hn]; iexact Hn; iexact HC
  | _ :: _ :: _, _, _ => by rw [rawAltsI]; exact sep_assoc.mpr.trans (sep_elim_right.trans false_elim)
termination_by alts => 3 * Share.altsSize alts + 2
decreasing_by all_goals simp only [Share.altsSize]; omega
end

end BorrowCheck.BL.RawI
