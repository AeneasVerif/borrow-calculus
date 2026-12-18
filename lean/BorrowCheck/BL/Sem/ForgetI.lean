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
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [IslandsTokBind GF (LCode Loc K B)] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [IslandsEx GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

variable {σ τ : Share CAtom K B} {ℓ : Loc} {L : Layout B}

omit [IslandsTokBind GF (LCode Loc K B)] [IslandsEx GF (LCode Loc K B) interpI] in
theorem liftT {X Y : IProp GF} (h : X ⊢ Y) : liftI X ⊢@{T} liftI Y := liftI_mono h

omit [IslandsTokBind GF (LCode Loc K B)] [IslandsEx GF (LCode Loc K B) interpI] in
theorem liftT_sep {X Y : IProp GF} : liftI X ∗ liftI Y ⊢@{T} liftI iprop(X ∗ Y) := liftI_sep.2

omit [IslandsTokBind GF (LCode Loc K B)] [IslandsEx GF (LCode Loc K B) interpI] in
theorem void_at_elim {B₀ : Finset Atom} {X Y : T} [Affine X] (h : σ.Void) : X ∗ rawI_at B₀ σ ℓ ⊢@{T} Y :=
  sep_elim_right.trans ((rawI_at_void h).trans false_elim)

omit [IslandsTokBind GF (LCode Loc K B)] [IslandsEx GF (LCode Loc K B) interpI] in
theorem void_elim {X Y : T} [Affine X] (h : σ.Void) : X ∗ rawI σ ℓ ⊢@{T} Y :=
  sep_elim_right.trans ((rawI_void h).trans false_elim)

private theorem owner_drop_dead_in {B₀ : Finset Atom} {s : SlotL} {C P : Share CAtom K B} :
    †s.atom ∗ rawKeyOIn B₀ s (C, ℓ) (P, ℓ) ⊢@{T} upd emp := by
  rw [rawKeyOIn_eq]
  exact (IslandsEx.own_inertX_in (interp := interpI)).trans (upd_bind (IslandsEx.dropX_in (interp := interpI)))

mutual
/-- A funded place (at enclosing binding `B₀`) is disposed of. -/
theorem dispose_at : ∀ (B₀ : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc), fundedF (σ, ℓ) ∗ rawI_at B₀ σ ℓ ⊢@{T} upd emp
  | _, .val _, _ => by rw [rawI_at]; iintro ⟨-, -⟩; imodintro; iempintro
  | _, .empty _, _ => by rw [rawI_at]; iintro ⟨-, -⟩; imodintro; iempintro
  | _, .none _, _ => by rw [rawI_at]; iintro ⟨-, -⟩; imodintro; iempintro
  | B₀, .tuple σs, ℓ => by
    rw [rawI_at]
    iintro ⟨#HF, -, HR⟩
    iapply (disposes_at B₀ σs (Mem.field GF ℓ) 0 ℓ)
    isplitl []; iexact HF; iexact HR
  | B₀, .variant b alts, ℓ => by rw [rawI_at]; exact disposeAlts_at B₀ alts b ℓ
  | B₀, .ptr b σ, ℓ => by
    rw [rawI_at]
    iintro ⟨#HF, %ℓ', -, -, HR⟩
    iapply (dispose_at B₀ σ ℓ')
    isplitl []
    · iapply (fundedF_ptr (GF := GF) (b := b) (σ := σ) (ℓ := ℓ) (ℓ' := ℓ')); iexact HF
    · iexact HR
  | B₀, .pin x σ, ℓ => by
    rw [rawI_at]
    iintro ⟨#HF, %_, HR⟩
    iapply (dispose_at B₀ σ ℓ)
    isplitl []
    · iapply (fundedF_pin (GF := GF) (x := x) (σ := σ) (ℓ := ℓ)); iexact HF
    · iexact HR
  | B₀, .ex xs σ, ℓ => by
    cases σ with
    | variant b alts =>
      rw [rawI_at_ex_variant]
      iintro ⟨#HF, -, HR⟩
      iapply (disposeAlts_at (B₀ ∪ (xs.map (·.atom)).toFinset) alts b ℓ)
      isplitl []
      · iapply (fundedF_ex (GF := GF) (ats := xs) (σ := .variant b alts) (ℓ := ℓ)).1; iexact HF
      · iexact HR
    | _ => exact void_at_elim (by simp [Share.Void])
  | B₀, .life .none a P, ℓ => by
    rw [rawI_at_loan, rawClaimIn_eq]
    iintro ⟨-, -, HC⟩
    iapply (IslandsEx.drop_claim_in (interp := interpI) (B := B₀) (s := a) (p := (P, ℓ)) : _ ⊢@{T} upd _)
    iexact HC
  | B₀, .life (.edit C P) a σ', ℓ => by
    by_cases h : ∃ L, σ' = .none L
    · obtain ⟨L, rfl⟩ := h
      rw [rawI_at_edit, rawKeyIn_eq]
      iintro ⟨#HF, -, HK⟩
      iapply (IslandsEx.dropX_in (interp := interpI) (B := B₀) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) : _ ⊢@{T} upd _)
      isplitl []
      · iapply (inert_inertX (GF := GF) (s := a) (c := (C, ℓ)) (p := (P, ℓ)))
        iapply (fundedF_inert (GF := GF) (C := C) (P := P) (a := a) (L := L) (ℓ := ℓ) (s := a) rfl); iexact HF
      · iexact HK
    rw [rawI_at_owner (fun L e => h ⟨L, e⟩)]
    iintro ⟨#HF, -, HK, HO⟩
    ihave ⟨-, HR⟩ := ownerK_at_split (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HO
    ihave #HI := fundedF_owner_inert (GF := GF) (C := C) (P := P) (σ' := σ') (a := a) (ℓ := ℓ) (s := a) rfl $$ HF
    ihave Hal := (Timed.dead_or_alive (a := a.atom) : emp ⊢@{T} _) $$ []
    · iempintro
    ihave HX : upd (iprop(emp) : T) $$ [HK Hal]
    · icases Hal with (#Ha | #Ha)
      · iapply (owner_drop_dead_in (GF := GF) (B₀ := B₀) (s := a) (C := C) (P := P) (ℓ := ℓ))
        isplitl []; iexact Ha; iexact HK
      · rw [rawKeyOIn_eq]
        ihave HK := (IslandsEx.own_unmark_in (interp := interpI) (B := B₀) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) :
          _ ⊢@{T} upd _) $$ [HK]
        · isplitl []; iexact Ha; iexact HK
        imod HK
        iapply (IslandsEx.dropX_in (interp := interpI) (B := B₀) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) : _ ⊢@{T} upd _)
        isplitl []
        · iapply (inert_inertX (GF := GF) (s := a) (c := (C, ℓ)) (p := (P, ℓ))); iexact HI
        · iexact HK
    imod HX
    iapply (dispose_at B₀ σ' ℓ)
    isplitl []
    · iapply (fundedF_owner_cont (GF := GF) (C := C) (P := P) (a := a) (σ' := σ') (ℓ := ℓ)); iexact HF
    iexact HR
  | B₀, .life .show a σ', ℓ => by
    rw [rawI_at_show]
    iintro ⟨#HF, %pk, HK⟩
    rw [rawKeyIn_eq]
    iapply (IslandsEx.drop_showX_in (interp := interpI) (B := B₀) (s := a) (c := (σ', ℓ)) (p := pk) : _ ⊢@{T} upd _)
    isplitl []
    · iapply (funded_fundedOnX (GF := GF) (c := ((σ', ℓ) : LCode Loc K B)))
      iapply (fundedF_on (GF := GF) (c := ((σ', ℓ) : LCode Loc K B)))
      iapply (fundedF_show (GF := GF) (a := a) (τ := σ') (ℓ := ℓ)); iexact HF
    · iexact HK
  | _, .life (.read _) _ σ', _ => by
    cases σ' with
    | none L => rw [rawI_at]; iintro ⟨-, -⟩; imodintro; iempintro
    | _ => exact void_at_elim (by simp [Share.Void])
  | _, .nom _ _ _ _, _ => void_at_elim trivial
  | _, .fn (.decl _) _ _, _ | _, .fn (.ty _) _ _, _ => by rw [rawI_at]; iintro ⟨-, -⟩; imodintro; iempintro
termination_by _ σ _ => 3 * σ.size
decreasing_by all_goals simp only [Share.size, Access.size]; omega

theorem disposes_at : ∀ (B₀ : Finset Atom) (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat) (ℓ₀ : Loc),
    fundedF (.tuple σs, ℓ₀) ∗ rawsI_at B₀ σs f k ⊢@{T} upd emp
  | _, [], _, _, _ => by rw [rawsI_at]; iintro ⟨-, -⟩; imodintro; iempintro
  | B₀, σ :: σs, f, k, ℓ₀ => by
    rw [rawsI_at]
    iintro ⟨#HF, HR, HRs⟩
    ihave H₁ := dispose_at B₀ σ (f k) $$ [HR]
    · isplitl []
      · iapply (fundedF_tuple_head (GF := GF) (σ := σ) (σs := σs) (ℓ := ℓ₀) (ℓ' := f k)); iexact HF
      · iexact HR
    ihave H₂ := disposes_at B₀ σs f (k + 1) ℓ₀ $$ [HRs]
    · isplitl []
      · iapply (fundedF_tuple_tail (GF := GF) (σ := σ) (σs := σs) (ℓ := ℓ₀) (ℓ' := ℓ₀)); iexact HF
      · iexact HRs
    imod H₁; imod H₂
    imodintro; iempintro
termination_by _ σs _ _ _ => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem disposeAlts_at : ∀ (B₀ : Finset Atom) (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc),
    fundedF (.variant b alts, ℓ) ∗ rawAltsI_at B₀ alts b ℓ ⊢@{T} upd emp
  | _, [], _, _ => by rw [rawAltsI_at]; exact sep_elim_right.trans false_elim
  | B₀, [(n, σs)], b, ℓ => by
    rw [rawAltsI_at]
    iintro ⟨#HF, ⟨-, HR⟩⟩
    iapply (disposes_at B₀ σs (Mem.cfield GF ℓ n) 0 ℓ)
    isplitl []
    · iapply (fundedF_alts_head (GF := GF) (b := b) (n := n) (σs := σs) (alts := []) (ℓ := ℓ) (ℓ' := ℓ))
      iexact HF
    · iexact HR
  | _, _ :: _ :: _, _, _ => by rw [rawAltsI_at]; exact sep_elim_right.trans false_elim
termination_by _ alts _ _ => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

/-- A funded place is disposed of. -/
theorem dispose (σ : Share CAtom K B) (ℓ : Loc) : fundedF (σ, ℓ) ∗ rawI σ ℓ ⊢@{T} upd emp := by
  rw [← rawI_at_empty]; exact dispose_at ∅ σ ℓ

theorem disposes (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat) (ℓ₀ : Loc) :
    fundedF (.tuple σs, ℓ₀) ∗ rawsI σs f k ⊢@{T} upd emp := by
  rw [← rawsI_at_empty]; exact disposes_at ∅ σs f k ℓ₀

theorem disposeAlts (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc) :
    fundedF (.variant b alts, ℓ) ∗ rawAltsI alts b ℓ ⊢@{T} upd emp := by
  rw [← rawAltsI_at_empty]; exact disposeAlts_at ∅ alts b ℓ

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
theorem forgetW_at : ∀ (B₀ : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc),
    dnfN σ ∗ dropF σ ∗ rawI_at B₀ σ ℓ ⊢@{T} upd (liftI (Mem.cell ℓ σ.layout))
  | _, .val k, ℓ => by
    rw [rawI_at, Share.layout_val]; iintro ⟨-, -, HR⟩; imodintro
    iapply (liftT (Loc := Loc) (K := K) (B := B) (leafI_cell (GF := GF) (ℓ := ℓ) (k := k))); iexact HR
  | _, .empty L, _ => by rw [rawI_at, Share.layout_empty]; iintro ⟨-, -, HR⟩; imodintro; iexact HR
  | _, .none _, _ => by
    rw [rawI_at]
    iintro ⟨-, #HD, -⟩
    ihave %h := ((dropF_none (GF := GF) (Loc := Loc)).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ HD
    exact h.elim
  | B₀, .tuple σs, ℓ => by
    rw [rawI_at, Share.layout_tuple]
    iintro ⟨#IH, #HD, Hn, HR⟩
    ihave HC := forgetsW_at B₀ σs (Mem.field GF ℓ) 0 $$ [HR]
    · isplitl []; iapply (dnfN_tuple (GF := GF) (Loc := Loc) (K := K) (B := B)).1; iexact IH
      isplitl []; iexact HD; iexact HR
    imod HC
    imodintro
    have := Mem.tuple_cell (GF := GF) (ℓ := ℓ) (Ls := σs.map Share.layout)
    rw [List.length_map] at this
    iapply (liftT (Loc := Loc) (K := K) (B := B) ((sep_mono_right cellsI_bigSepL₀).trans this))
    iapply (liftT_sep (GF := GF) (Loc := Loc) (K := K) (B := B))
    isplitl [Hn]; iexact Hn; iexact HC
  | B₀, .variant b alts, ℓ => by rw [rawI_at, Share.layout_variant]; exact forgetAlts_at B₀ alts b ℓ
  | B₀, .ptr b σ, ℓ => by
    rw [rawI_at, Share.layout_ptr]
    iintro ⟨-, #HD, %ℓ', Hp, -, HR⟩
    ihave H := dispose_at B₀ σ ℓ' $$ [HR]
    · isplitl []
      · iapply (dropF_ptr (GF := GF) (b := b) (σ := σ) (ℓ' := ℓ')); iexact HD
      · iexact HR
    imod H
    imodintro
    iapply (liftT (Loc := Loc) (K := K) (B := B) (Mem.ptr_cell (GF := GF))); iexact Hp
  | B₀, .pin x σ, ℓ => by
    rw [rawI_at, Share.layout_pin]
    iintro ⟨#IH, #HD, %_, HR⟩
    iapply (forgetW_at B₀ σ ℓ)
    isplitl []; iapply (dnfN_pin (GF := GF) (Loc := Loc) (K := K) (B := B) (x := x)).1; iexact IH
    isplitl []
    · iapply (dropF_pin (GF := GF) (Loc := Loc) (x := x) (σ := σ)); iexact HD
    · iexact HR
  | B₀, .ex xs σ, ℓ => by
    cases σ with
    | variant b alts =>
      cases alts with
      | nil => exact (sep_assoc.mpr).trans (void_at_elim (by simp [Share.Void]))
      | cons a alts' =>
        rw [rawI_at_ex_variant, Share.layout_ex, Share.layout_variant]
        iintro ⟨#IH, #HD, -, HR⟩
        iapply (forgetAlts_at (B₀ ∪ (xs.map (·.atom)).toFinset) (a :: alts') b ℓ)
        isplitl []; iapply (dnfN_ex (GF := GF) (Loc := Loc) (K := K) (B := B)).1; iexact IH
        isplitl []
        · iapply (dropF_ex (GF := GF) (Loc := Loc) (ats := xs) (b := b) (a := a) (alts := alts')); iexact HD
        · iexact HR
    | _ => exact (sep_assoc.mpr).trans (void_at_elim (by simp [Share.Void]))
  | _, .life .none a P, _ => by
    iintro ⟨#IH, #HD, HR⟩
    ihave #Hd := dropF_loan_dead (GF := GF) (Loc := Loc) (τ := P) $$ HD
    ihave %h := ((dnfN_loan_dead (GF := GF) (Loc := Loc) (K := K) (B := B) (P := P)).trans false_elim :
      _ ⊢@{T} ⌜False⌝) $$ [IH Hd]
    · isplitl [] <;> iassumption
    exact h.elim
  | B₀, .life (.edit C P) a σ', ℓ => by
    by_cases h : ∃ L, σ' = .none L
    · obtain ⟨L, rfl⟩ := h
      iintro ⟨-, #HD, HR⟩
      ihave %h := ((dropF_edit_none (GF := GF) (Loc := Loc) (C := C) (P := P) (a := a) (L := L)).trans false_elim :
        _ ⊢@{T} ⌜False⌝) $$ HD
      exact h.elim
    rw [rawI_at_owner (fun L e => h ⟨L, e⟩), Share.layout_life]
    iintro ⟨#IH, #HD, -, HK, HO⟩
    ihave ⟨#HG, HR⟩ := ownerK_at_split (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HO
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
  | _, .life .show a σ', _ => by
    iintro ⟨#IH, #HD, HR⟩
    ihave #Ha := (dnfN_show (GF := GF) (Loc := Loc) (K := K) (B := B) (P := σ') (a := a)).1 $$ IH
    ihave %h := ((dropF_show_alive (GF := GF) (Loc := Loc) (τ := σ') (a := a)).trans false_elim :
      _ ⊢@{T} ⌜False⌝) $$ [HD Ha]
    · isplitl [] <;> iassumption
    exact h.elim
  | _, .life (.read U) a σ', _ => by
    cases σ' with
    | none L =>
      rw [rawI_at]
      iintro ⟨-, #HD, -⟩
      ihave %h := ((dropF_read_none (GF := GF) (Loc := Loc) (U := U) (a := a) (L := L)).trans false_elim :
        _ ⊢@{T} ⌜False⌝) $$ HD
      exact h.elim
    | _ => exact (sep_assoc.mpr).trans (void_at_elim (by simp [Share.Void]))
  | _, .nom _ _ _ _, _ => (sep_assoc.mpr).trans (void_at_elim trivial)
  | _, .fn (.decl k) ats b, ℓ => by
    rw [rawI_at, Share.layout_fn]; iintro ⟨-, -, HR⟩; imodintro
    iapply (liftT (Loc := Loc) (K := K) (B := B) (fnCellI_cell (GF := GF) (ℓ := ℓ) (k := k) (b := b))); iexact HR
  | _, .fn (.ty _) _ _, _ => (sep_assoc.mpr).trans (sep_elim_right.trans (rawI_at_fnTy.trans false_elim))
termination_by _ σ _ => 3 * σ.size
decreasing_by all_goals simp only [Share.size]; omega

theorem forgetsW_at : ∀ (B₀ : Finset Atom) (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat),
    dnfsN σs ∗ dropF (.tuple σs) ∗ rawsI_at B₀ σs f k ⊢@{T} upd (liftI (cellsI (σs.map Share.layout) f k))
  | _, [], _, _ => by rw [rawsI_at]; iintro ⟨-, -, -⟩; imodintro; iempintro
  | B₀, σ :: σs, f, k => by
    rw [rawsI_at]
    iintro ⟨#IH, #HD, HR, HRs⟩
    ihave H₁ := forgetW_at B₀ σ (f k) $$ [HR]
    · isplitl []; iapply (dnfsN_head (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact IH; isplitl []
      · iapply (dropF_tuple_head (GF := GF) (Loc := Loc) (σ := σ) (σs := σs)); iexact HD
      · iexact HR
    ihave H₂ := forgetsW_at B₀ σs f (k + 1) $$ [HRs]
    · isplitl []; iapply (dnfsN_tail (GF := GF) (Loc := Loc) (K := K) (B := B)); iexact IH; isplitl []
      · iapply (dropF_tuple_tail (GF := GF) (Loc := Loc) (σ := σ) (σs := σs)); iexact HD
      · iexact HRs
    imod H₁; imod H₂
    imodintro
    simp only [List.map_cons, cellsI]
    iapply (liftT_sep (GF := GF) (Loc := Loc) (K := K) (B := B))
    isplitl [H₁]; iexact H₁; iexact H₂
termination_by _ σs _ _ => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem forgetAlts_at : ∀ (B₀ : Finset Atom) (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc),
    dnfN (.variant b alts) ∗ dropF (.variant b alts) ∗ rawAltsI_at B₀ alts b ℓ ⊢@{T} upd (liftI (Mem.cell ℓ (.base b)))
  | _, [], _, _ => by rw [rawAltsI_at]; exact sep_assoc.mpr.trans (sep_elim_right.trans false_elim)
  | B₀, [(n, σs)], b, ℓ => by
    rw [rawAltsI_at]
    iintro ⟨#IH, #HD, ⟨Hn, HR⟩⟩
    ihave HC := forgetsW_at B₀ σs (Mem.cfield GF ℓ n) 0 $$ [HR]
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
  | _, _ :: _ :: _, _, _ => by rw [rawAltsI_at]; exact sep_assoc.mpr.trans (sep_elim_right.trans false_elim)
termination_by _ alts _ _ => 3 * Share.altsSize alts + 2
decreasing_by simp only [Share.altsSize]; omega
end

theorem forgetW (σ : Share CAtom K B) (ℓ : Loc) :
    dnfN σ ∗ dropF σ ∗ rawI σ ℓ ⊢@{T} upd (liftI (Mem.cell ℓ σ.layout)) := by
  rw [← rawI_at_empty]; exact forgetW_at ∅ σ ℓ

theorem forgetsW (σs : List (Share CAtom K B)) (f : Nat → Loc) (k : Nat) :
    dnfsN σs ∗ dropF (.tuple σs) ∗ rawsI σs f k ⊢@{T} upd (liftI (cellsI (σs.map Share.layout) f k)) := by
  rw [← rawsI_at_empty]; exact forgetsW_at ∅ σs f k

theorem forgetAlts (alts : List (Nat × List (Share CAtom K B))) (b : B) (ℓ : Loc) :
    dnfN (.variant b alts) ∗ dropF (.variant b alts) ∗ rawAltsI alts b ℓ ⊢@{T} upd (liftI (Mem.cell ℓ (.base b))) := by
  rw [← rawAltsI_at_empty]; exact forgetAlts_at ∅ alts b ℓ

end BorrowCheck.BL.RawI
