module

public import BorrowCheck.BL.Sem.ForgetXRLoc

@[expose] public noncomputable section

/-! L4, located: forgetting a place at the core's unfolding. The witness, deeply normal (`own_dnf`), unfolds to a
    droppable share (`ResCore.Res`); its cell comes back node by node, a pointee by DISPOSE-X (`disposeXR`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [IslandsTokBind GF (LCode Loc K B)] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [IslandsEx GF (LCode Loc K B) interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [ResCore.RdrSwitch GF Loc Val K B interpI]

local notation "T" => tProp GF (LCode Loc K B)

variable {Zs : LogL Loc K B} {Ds : List Atom}

/-- A deeply normal owner over a continuation is not droppable (at any enclosing binding `B₀`). -/
theorem owner_not_drop_at {B₀ : Finset Atom} {C C' P σ : Share CAtom K B} {a : CAtom} {ℓ : Loc}
    (hn : ∀ L, σ ≠ .none L) :
    dnfN (.life (.edit C P) a σ) ∗ dropF (.life (.edit C' P) a σ) ∗ rawI_at B₀ (.life (.edit C P) a σ) ℓ ⊢@{T}
      upd (liftI (Mem.cell ℓ (Share.life (.edit C P) a σ).layout)) := by
  rw [rawI_at_owner hn]
  iintro ⟨#IH, #HD, -, HK, HO⟩
  ihave ⟨#HG, HR⟩ := ownerK_at_split (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HO
  ihave Hal := (Timed.dead_or_alive (a := a.atom) : emp ⊢@{T} _) $$ []
  · iempintro
  icases Hal with (#Ha | #Ha)
  · ihave %f := ((dnfN_edit_dead (GF := GF) (Loc := Loc) (C := C) (P := P) (a := a) (σ := σ) hn).trans false_elim :
      _ ⊢@{T} ⌜False⌝) $$ [IH Ha]
    · isplitl []; iexact IH; iexact Ha
    exact f.elim
  · ihave #Hs := dropF_edit_alive (GF := GF) (Loc := Loc) (σ := σ) (C := C') (P := P) (a := a) $$ [HD Ha]
    · isplitl [] <;> iassumption
    ihave #Hd := owner_dead (GF := GF) (Loc := Loc) (a := a.atom) (σ' := σ) $$ []
    · isplitl []; iexact Hs; iexact HG
    ihave %f := ((Timed.dead_alive (a := a.atom)).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ [Hd Ha]
    · isplitl []; iexact Hd; iexact Ha
    exact f.elim

/-- `forgetW_at` through the core's unfolding: `ResCore.Res` inverted at each node; a pointee by `disposeXR_at`. -/
theorem forgetWXR_at {q : LCode Loc K B} {R : Share CAtom K B} (h : ResCore.Res (finOf Zs) (· ∈ Ds) q R) :
    ∀ B₀ : Finset Atom,
      dnfN q.1 ∗ dropF R ∗ evLog Zs Ds ∗ rawI_at B₀ q.1 q.2 ⊢@{T} upd (liftI (Mem.cell q.2 q.1.layout)) := by
  induction h with
  | keep => intro B₀; exact (sep_mono_right (sep_mono_right ((sep_mono_left evLog_drop).trans emp_sep.1))).trans (forgetW_at B₀ _ _)
  | @tuple σs ρs ℓ hl _ ih =>
    intro B₀; rw [rawI_at, Share.layout_tuple]
    iintro ⟨#IH, #HD, #HL, Hn, HR⟩
    ihave HC := forgetsL_at B₀ σs ρs (Mem.field GF ℓ) 0 hl (fun i h₁ h₂ => by rw [Nat.zero_add]; exact ih i h₁ h₂ B₀) $$ [HR]
    · isplitl []; iapply (dnfN_tuple (GF := GF) (Loc := Loc) (K := K) (B := B)).1; iexact IH
      isplitl []; iexact HD; isplitl []; iexact HL; iexact HR
    imod HC
    imodintro
    have := Mem.tuple_cell (GF := GF) (ℓ := ℓ) (Ls := σs.map Share.layout)
    rw [List.length_map] at this
    iapply (liftT (Loc := Loc) (K := K) (B := B) ((sep_mono_right cellsI_bigSepL₀).trans this))
    iapply (liftT_sep (GF := GF) (Loc := Loc) (K := K) (B := B))
    isplitl [Hn]; iexact Hn; iexact HC
  | @con σs ρs b n ℓ hl _ ih =>
    intro B₀; rw [rawI_at, Share.layout_variant, rawAltsI_at]
    iintro ⟨#IH, #HD, #HL, ⟨Hn, HR⟩⟩
    ihave HC := forgetsL_at B₀ σs ρs (Mem.cfield GF ℓ n) 0 hl (fun i h₁ h₂ => by rw [Nat.zero_add]; exact ih i h₁ h₂ B₀) $$ [HR]
    · isplitl []; iapply (dnfN_variant1 (GF := GF) (Loc := Loc) (K := K) (B := B) (b := b) (n := n)).1; iexact IH
      isplitl []
      · iapply (dropF_alts_head (GF := GF) (Loc := Loc) (b := b) (n := n) (σs := ρs) (alts := [])); iexact HD
      isplitl []; iexact HL; iexact HR
    imod HC
    imodintro
    have := Mem.con_cell (GF := GF) (ℓ := ℓ) (b := b) (n := n) (Ls := σs.map Share.layout)
    rw [List.length_map] at this
    iapply (liftT (Loc := Loc) (K := K) (B := B) ((sep_mono_right cellsI_bigSepL₀).trans this))
    iapply (liftT_sep (GF := GF) (Loc := Loc) (K := K) (B := B))
    isplitl [Hn]; iexact Hn; iexact HC
  | @ptr σ₁ R₁ b y ℓ ℓ' hy hr _ =>
    intro B₀; rw [rawI_at, Share.layout_ptr]
    iintro ⟨-, #HD, #HL, %ℓ'', Hp, -, %_, HR⟩
    rw [rawI_at]
    icases HR with ⟨%hy', HR⟩
    obtain rfl := Mem.addr_inj (GF := GF) (hy'.trans hy.symm)
    ihave H := disposeXR_at (GF := GF) (Val := Val) (q := (σ₁, ℓ'')) hr B₀ $$ [HR]
    · isplitl []
      · iapply (fundedF_pin (GF := GF) (x := y) (σ := R₁) (ℓ := ℓ''))
        iapply (dropF_ptr (GF := GF) (b := b) (σ := .pin y R₁) (ℓ' := ℓ'')); iexact HD
      isplitl []; iexact HL; iexact HR
    imod H
    imodintro
    iapply (liftT (Loc := Loc) (K := K) (B := B) (Mem.ptr_cell (GF := GF))); iexact Hp
  | @pin σ₁ R₁ y ℓ _ ih =>
    intro B₀; rw [rawI_at, Share.layout_pin]
    iintro ⟨#IH, #HD, #HL, %_, HR⟩
    iapply (ih B₀)
    isplitl []; iapply (dnfN_pin (GF := GF) (Loc := Loc) (K := K) (B := B) (x := y)).1; iexact IH
    isplitl []
    · iapply (dropF_pin (GF := GF) (Loc := Loc) (x := y) (σ := R₁)); iexact HD
    isplitl []; iexact HL; iexact HR
  | @ex ats σs ρs b n ℓ hl _ ih =>
    intro B₀
    set B₁ := B₀ ∪ (ats.map (·.atom)).toFinset
    have hstep : ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length),
        dnfN σs[i] ∗ dropF ρs[i] ∗ evLog Zs Ds ∗ rawI_at B₁ σs[i] (Mem.cfield GF ℓ n (0 + i)) ⊢@{T}
          upd (liftI (Mem.cell (Mem.cfield GF ℓ n (0 + i)) σs[i].layout)) := fun i h₁ h₂ => by
      rw [Nat.zero_add]; exact ih i h₁ h₂ B₁
    have hforg := forgetsL_at (GF := GF) (Val := Val) (Zs := Zs) (Ds := Ds) B₁ σs ρs (Mem.cfield GF ℓ n) 0 hl hstep
    rw [rawI_at_ex_variant, Share.layout_ex, Share.layout_variant, rawAltsI_at]
    iintro ⟨#IH, #HD, #HL, -, Hn, HR⟩
    ihave HC := hforg $$ [HR]
    · isplitl []
      · iapply (dnfN_variant1 (GF := GF) (Loc := Loc) (K := K) (B := B) (b := b) (n := n)).1
        iapply (dnfN_ex (GF := GF) (Loc := Loc) (K := K) (B := B)).1; iexact IH
      isplitl []
      · iapply (dropF_alts_head (GF := GF) (Loc := Loc) (b := b) (n := n) (σs := ρs) (alts := []))
        iapply (dropF_ex (GF := GF) (Loc := Loc) (ats := ats) (b := b) (a := (n, ρs)) (alts := [])); iexact HD
      isplitl []; iexact HL; iexact HR
    imod HC
    imodintro
    have := Mem.con_cell (GF := GF) (ℓ := ℓ) (b := b) (n := n) (Ls := σs.map Share.layout)
    rw [List.length_map] at this
    iapply (liftT (Loc := Loc) (K := K) (B := B) ((sep_mono_right cellsI_bigSepL₀).trans this))
    iapply (liftT_sep (GF := GF) (Loc := Loc) (K := K) (B := B))
    isplitl [Hn]; iexact Hn; iexact HC
  | @edit C P σ R_C e ℓ _ _ =>
    intro B₀
    by_cases hn : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := hn
      iintro ⟨-, #HD, Hx⟩
      ihave %f := ((dropF_edit_none (GF := GF) (Loc := Loc) (C := R_C) (P := P) (a := e) (L := L)).trans false_elim :
        _ ⊢@{T} ⌜False⌝) $$ HD
      exact f.elim
    iintro ⟨#IH, #HD, -, HR⟩
    iapply (owner_not_drop_at (GF := GF) (B₀ := B₀) (C' := R_C) (fun L e => hn ⟨L, e⟩))
    isplitl []; iexact IH; isplitl []; iexact HD; iexact HR
  | @editD C P σ R_C R e ℓ hd _ hσ _ _ =>
    intro B₀
    by_cases hn : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := hn
      cases hσ
      iintro ⟨-, #HD, Hx⟩
      ihave %f := ((dropF_edit_none (GF := GF) (Loc := Loc) (C := R_C) (P := P) (a := e) (L := L)).trans false_elim :
        _ ⊢@{T} ⌜False⌝) $$ HD
      exact f.elim
    · iintro ⟨#IH, -, #HL, Hx⟩
      ihave #Ha := evLog_dead (Zs := Zs) (m := e.atom) hd $$ HL
      ihave %f := ((dnfN_edit_dead (GF := GF) (Loc := Loc) (C := C) (P := P) (a := e) (σ := σ)
        (fun L e => hn ⟨L, e⟩)).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ [IH Ha]
      · isplitl []; iexact IH; iexact Ha
      exact f.elim
  | @claim t P R₁ c' ℓ hd _ _ _ _ _ _ =>
    intro _
    iintro ⟨#IH, -, #HL, Hx⟩
    ihave #Hd := evLog_dead (Zs := Zs) (m := t.atom) hd $$ HL
    ihave %f := ((dnfN_loan_dead (GF := GF) (Loc := Loc) (K := K) (B := B) (P := P)).trans false_elim :
      _ ⊢@{T} ⌜False⌝) $$ [IH Hd]
    · isplitl [] <;> iassumption
    exact f.elim
  | @lend s X R₁ ℓ _ _ =>
    intro _
    iintro ⟨#IH, #HD, Hx⟩
    ihave #Ha := (dnfN_show (GF := GF) (Loc := Loc) (K := K) (B := B) (P := X) (a := s)).1 $$ IH
    ihave %f := ((dropF_show_alive (GF := GF) (Loc := Loc) (τ := R₁) (a := s)).trans false_elim :
      _ ⊢@{T} ⌜False⌝) $$ [HD Ha]
    · isplitl [] <;> iassumption
    exact f.elim
  | @rd ρ ρ' a L₀ ℓ _ _ _ =>
    intro _
    iintro ⟨-, #HD, Hx⟩
    ihave %f := ((dropF_read_none (GF := GF) (Loc := Loc) (U := ρ') (a := a) (L := L₀)).trans false_elim :
      _ ⊢@{T} ⌜False⌝) $$ HD
    exact f.elim

theorem forgetWXR {q : LCode Loc K B} {R : Share CAtom K B} (h : ResCore.Res (finOf Zs) (· ∈ Ds) q R) :
    dnfN q.1 ∗ dropF R ∗ evLog Zs Ds ∗ rawI q.1 q.2 ⊢@{T} upd (liftI (Mem.cell q.2 q.1.layout)) := by
  rw [← rawI_at_empty]; exact forgetWXR_at (GF := GF) (Val := Val) h ∅

/-- A place of a type below `empty L` gives back its cell: the witness made deeply normal (`own_dnf`), its unfolding
    droppable, forgotten through the unfolding (`forgetWXR`). -/
theorem forget [IslandsFin GF (LCode Loc K B) interpI] {τ : Share CAtom K B} {ℓ : Loc} {L : Layout B} :
    leF (τ, ℓ) (.empty L, ℓ) ∗ ownI τ ℓ ⊢@{T} upd (liftI (Mem.cell ℓ L)) := by
  iintro ⟨#Hτ, HO⟩
  imod (own_dnf (GF := GF) (τ := τ) (ℓ := ℓ)) $$ HO with ⟨%σ, HS, #IH, HR⟩
  ihave ⟨%r, %Zs, %Ds, %h, #HL, #Hle⟩ := satF_openAt (GF := GF) (σ := σ) (ℓ := ℓ) (p := (τ, ℓ)) $$ HS
  have hres : ResCore.Res (finOf Zs) (· ∈ Ds) ((σ, ℓ) : LCode Loc K B) r :=
    ((ResCore.RdrSwitch.hU (GF := GF) (Loc := Loc) (Val := Val) (K := K) (B := B) (interp := interpI) _ _ _ _).1 h).2
  have hσ : σ.layout = r.layout := ResCore.ResLaws.layout h
  ihave #Hle' := leF_trans (GF := GF) (c := ((r, ℓ) : LCode Loc K B)) (c' := (τ, ℓ)) (c'' := (.empty L, ℓ)) $$ [Hle Hτ]
  · isplitl [] <;> iassumption
  ihave %hl := leF_layout (GF := GF) (r := ((r, ℓ) : LCode Loc K B)) (q := (.empty L, ℓ)) $$ Hle'
  simp only [Share.layout_empty] at hl
  rw [← hl, ← hσ]
  iapply (forgetWXR (GF := GF) (Val := Val) (q := ((σ, ℓ) : LCode Loc K B)) hres)
  isplitl []; iexact IH
  isplitl []
  · iapply (leF_dropF (GF := GF) (σ := r) (ℓ := ℓ) (L := σ.layout)); iexact Hle'
  isplitl []; iexact HL; iexact HR

end BorrowCheck.BL.RawI
