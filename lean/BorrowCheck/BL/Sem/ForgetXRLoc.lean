module

public import BorrowCheck.BL.Sem.ForgetXLoc
public import BorrowCheck.BL.Sem.RdrSwitchLoc

@[expose] public noncomputable section

/-! L4, located: C27 DISPOSE-X at the core's unfolding `ResCore.Res` (rows `edit`, `editD`, `claim`, `lend`, `rd`),
    under `[RdrSwitch]`: `ResUnf` is `hU`, the lender's step (`ResLend`) is proved by `hX` and `drop_showX`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [IslandsTokBind GF (LCode Loc K B)] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [IslandsEx GF (LCode Loc K B) interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

variable {Zs : LogL Loc K B} {Ds : List Atom}

theorem unf_of_resR {GF : BundledGFunctors} {Val : Type} [Mem GF Loc Val B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K] [IslandsG GF (LCode Loc K B) interpI] [IslandsIdxTok GF (LCode Loc K B) interpI] [ResCore.RdrSwitch GF Loc Val K B interpI] {c : LCode Loc K B} {R : Share CAtom K B}
    (h : ResCore.Res (finOf Zs) (· ∈ Ds) c R) : Islands2.Codes.unf (W := World) (finOf Zs) (· ∈ Ds) c (R, c.2) :=
  (ResCore.RdrSwitch.hU (GF := GF) (Loc := Loc) (Val := Val) (K := K) (B := B) (interp := interpI) _ _ _ _).2
    ⟨rfl, h⟩

theorem inertX_of_resR [ResCore.RdrSwitch GF Loc Val K B interpI] {C R P : Share CAtom K B} {ℓ : Loc} {s : Slot}
    (h : ResCore.Res (finOf Zs) (· ∈ Ds) (C, ℓ) R) :
    evLog Zs Ds ∗ inert s (R, ℓ) (P, ℓ) ⊢@{T} inertX s (C, ℓ) (P, ℓ) :=
  exists3_intro' (R, ℓ) Zs Ds (and_intro (pure_intro (unf_of_resR (GF := GF) (Val := Val) h)) .rfl)

theorem fundedOnX_of_resR [ResCore.RdrSwitch GF Loc Val K B interpI] {X R : Share CAtom K B} {ℓ : Loc} (h : ResCore.Res (finOf Zs) (· ∈ Ds) (X, ℓ) R) :
    evLog Zs Ds ∗ fundedF (R, ℓ) ⊢@{T} fundedOnX (X, ℓ) :=
  exists3_intro' (R, ℓ) Zs Ds (and_intro (pure_intro (unf_of_resR (GF := GF) (Val := Val) h))
    (sep_mono_right fundedF_on))

variable [ResCore.RdrSwitch GF Loc Val K B interpI]

/-- The lender's step of DISPOSE-X at enclosing binding `B₀`. -/
theorem resLendR_at {B₀ : Finset Atom} {a : CAtom} {X R : Share CAtom K B} {ℓ : Loc}
    (h : ResCore.Res (finOf Zs) (· ∈ Ds) (X, ℓ) R) :
    fundedF (.life .show a R, ℓ) ∗ evLog Zs Ds ∗ rawI_at B₀ (.life .show a X) ℓ ⊢@{T} upd emp := by
  rw [rawI_at_show]
  iintro ⟨#HF, #HL, %p, HK⟩
  rw [rawKeyIn_eq]
  iapply (IslandsEx.drop_showX_in (interp := interpI) (B := B₀) (s := a) (c := (X, ℓ)) (p := p) : _ ⊢@{T} upd _)
  isplitl []
  · iapply (fundedOnX_of_resR (GF := GF) (Val := Val) h)
    isplitl []; iexact HL
    iapply (fundedF_show (GF := GF) (a := a) (τ := R) (ℓ := ℓ)); iexact HF
  · iexact HK

/-- The key row at enclosing binding `B₀`. -/
theorem dropKeyR_at {B₀ : Finset Atom} {C R_C P σ' : Share CAtom K B} {a : CAtom} {ℓ : Loc} {L : Layout B}
    (h : ResCore.Res (finOf Zs) (· ∈ Ds) (C, ℓ) R_C) :
    fundedF (.life (.edit R_C P) a σ', ℓ) ∗ evLog Zs Ds ∗ rawI_at B₀ (.life (.edit C P) a (.none L)) ℓ ⊢@{T} upd emp := by
  rw [rawI_at_edit, rawKeyIn_eq]
  iintro ⟨#HF, #HL, -, HK⟩
  iapply (IslandsEx.dropX_in (interp := interpI) (B := B₀) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) : _ ⊢@{T} upd _)
  isplitl []
  · iapply (inertX_of_resR (GF := GF) (Val := Val) (s := a) (P := P) h)
    isplitl []; iexact HL
    iapply (fundedF_owner_inert (GF := GF) (C := R_C) (P := P) (σ' := σ') (a := a) (ℓ := ℓ) (s := a) rfl); iexact HF
  · iexact HK

/-- The owner row at enclosing binding `B₀`. -/
theorem dropOwnerR_at {B₀ : Finset Atom} {C R_C P σ σ' : Share CAtom K B} {a : CAtom} {ℓ : Loc}
    (hn : ∀ L, σ ≠ .none L) (h : ResCore.Res (finOf Zs) (· ∈ Ds) (C, ℓ) R_C) :
    fundedF (.life (.edit R_C P) a σ', ℓ) ∗ evLog Zs Ds ∗ rawI_at B₀ (.life (.edit C P) a σ) ℓ ⊢@{T}
      upd (rawI_at B₀ σ ℓ) := by
  rw [rawI_at_owner hn, rawKeyOIn_eq]
  iintro ⟨#HF, #HL, -, HK, HO⟩
  ihave ⟨-, HR⟩ := ownerK_at_split (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HO
  ihave Hal := (Timed.dead_or_alive (a := a.atom) : emp ⊢@{T} _) $$ []
  · iempintro
  ihave HX : upd (iprop(emp) : T) $$ [HK Hal HL HF]
  · icases Hal with (#Ha | #Ha)
    · ihave HK := (IslandsEx.own_inertX_in (interp := interpI) (B := B₀) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) :
        _ ⊢@{T} upd _) $$ [HK]
      · isplitl []; iexact Ha; iexact HK
      imod HK
      iapply (IslandsEx.dropX_in (interp := interpI) (B := B₀) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) : _ ⊢@{T} upd _)
      iexact HK
    · ihave HK := (IslandsEx.own_unmark_in (interp := interpI) (B := B₀) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) :
        _ ⊢@{T} upd _) $$ [HK]
      · isplitl []; iexact Ha; iexact HK
      imod HK
      iapply (IslandsEx.dropX_in (interp := interpI) (B := B₀) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) : _ ⊢@{T} upd _)
      isplitl []
      · iapply (inertX_of_resR (GF := GF) (Val := Val) (s := a) (P := P) h)
        isplitl []; iexact HL
        iapply (fundedF_owner_inert (GF := GF) (C := R_C) (P := P) (σ' := σ') (a := a) (ℓ := ℓ) (s := a) rfl)
        iexact HF
      iexact HK
  imod HX
  imodintro; iexact HR

/-- DISPOSE-X at the core's unfolding and enclosing binding `B₀`, by induction on `ResCore.Res`. -/
theorem disposeXR_at {q : LCode Loc K B} {R : Share CAtom K B} (h : ResCore.Res (finOf Zs) (· ∈ Ds) q R) :
    ∀ B₀ : Finset Atom, fundedF (R, q.2) ∗ evLog Zs Ds ∗ rawI_at B₀ q.1 q.2 ⊢@{T} upd emp := by
  induction h with
  | keep => intro B₀; exact disposeKeep_at B₀ _ _
  | @tuple σs ρs ℓ hl _ ih =>
    intro B₀; rw [rawI_at]
    iintro ⟨#HF, #HL, -, HR⟩
    iapply (disposesL_at B₀ σs ρs (Mem.field GF ℓ) 0 ℓ hl (fun i h₁ h₂ => by rw [Nat.zero_add]; exact ih i h₁ h₂ B₀))
    isplitl []; iexact HF; isplitl []; iexact HL; iexact HR
  | @con σs ρs b n ℓ hl _ ih =>
    intro B₀; rw [rawI_at, rawAltsI_at]
    iintro ⟨#HF, #HL, ⟨-, HR⟩⟩
    iapply (disposesL_at B₀ σs ρs (Mem.cfield GF ℓ n) 0 ℓ hl (fun i h₁ h₂ => by rw [Nat.zero_add]; exact ih i h₁ h₂ B₀))
    isplitl []
    · iapply (fundedF_alts_head (GF := GF) (b := b) (n := n) (σs := ρs) (alts := []) (ℓ := ℓ) (ℓ' := ℓ)); iexact HF
    isplitl []; iexact HL; iexact HR
  | @ptr σ₁ R₁ b y ℓ ℓ' hy _ ih =>
    intro B₀; rw [rawI_at]
    iintro ⟨#HF, #HL, %ℓ'', -, -, %_, HR⟩
    rw [rawI_at]
    icases HR with ⟨%hy', HR⟩
    obtain rfl := Mem.addr_inj (GF := GF) (hy'.trans hy.symm)
    iapply (ih B₀)
    isplitl []
    · iapply (fundedF_pin (GF := GF) (x := y) (σ := R₁) (ℓ := ℓ''))
      iapply (fundedF_ptr (GF := GF) (b := b) (σ := .pin y R₁) (ℓ := ℓ) (ℓ' := ℓ'')); iexact HF
    isplitl []; iexact HL; iexact HR
  | @pin σ₁ R₁ y ℓ _ ih =>
    intro B₀; rw [rawI_at]
    iintro ⟨#HF, #HL, %_, HR⟩
    iapply (ih B₀)
    isplitl []
    · iapply (fundedF_pin (GF := GF) (x := y) (σ := R₁) (ℓ := ℓ)); iexact HF
    isplitl []; iexact HL; iexact HR
  | @ex ats σs ρs b n ℓ hl _ ih =>
    intro B₀; rw [rawI_at_ex_variant, rawAltsI_at]
    set B₁ : Finset Atom := B₀ ∪ (ats.map (·.atom)).toFinset
    have hstep : ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length),
        fundedF (ρs[i], Mem.cfield GF ℓ n (0 + i)) ∗ evLog Zs Ds ∗ rawI_at B₁ σs[i] (Mem.cfield GF ℓ n (0 + i)) ⊢@{T} upd emp :=
      fun i h₁ h₂ => by rw [Nat.zero_add]; exact ih i h₁ h₂ B₁
    have hdisp := disposesL_at (GF := GF) (Val := Val) (Zs := Zs) (Ds := Ds) B₁ σs ρs (Mem.cfield GF ℓ n) 0 ℓ hl hstep
    iintro ⟨#HF, #HL, -, -, HR⟩
    iapply hdisp
    isplitl []
    · iapply (fundedF_alts_head (GF := GF) (b := b) (n := n) (σs := ρs) (alts := []) (ℓ := ℓ) (ℓ' := ℓ))
      iapply (fundedF_ex (GF := GF) (ats := ats) (σ := .variant b [(n, ρs)]) (ℓ := ℓ)).1; iexact HF
    isplitl []; iexact HL; iexact HR
  | @edit C P σ R_C e ℓ hC _ =>
    intro B₀
    by_cases hn : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := hn
      exact dropKeyR_at (GF := GF) (Val := Val) hC
    iintro ⟨#HF, #HL, HO⟩
    imod (dropOwnerR_at (GF := GF) (Val := Val) (B₀ := B₀) (σ' := σ) (fun L e => hn ⟨L, e⟩) hC) $$ [HO] with HR
    · isplitl []; iexact HF; isplitl []; iexact HL; iexact HO
    iapply (disposeKeep_at (GF := GF) B₀ σ ℓ)
    isplitl []
    · iapply (fundedF_owner_cont (GF := GF) (C := R_C) (P := P) (a := e) (σ' := σ) (ℓ := ℓ)); iexact HF
    isplitl []; iexact HL; iexact HR
  | @editD C P σ R_C R e ℓ _ hC _ _ ihσ =>
    intro B₀
    by_cases hn : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := hn
      exact dropKeyR_at (GF := GF) (Val := Val) hC
    iintro ⟨#HF, #HL, HO⟩
    imod (dropOwnerR_at (GF := GF) (Val := Val) (B₀ := B₀) (σ' := R) (fun L e => hn ⟨L, e⟩) hC) $$ [HO] with HR
    · isplitl []; iexact HF; isplitl []; iexact HL; iexact HO
    iapply (ihσ B₀)
    isplitl []
    · iapply (fundedF_owner_cont (GF := GF) (C := R_C) (P := P) (a := e) (σ' := R) (ℓ := ℓ)); iexact HF
    isplitl []; iexact HL; iexact HR
  | @claim t P R₁ c' ℓ _ _ _ _ _ _ _ =>
    intro B₀; rw [rawI_at_loan, rawClaimIn_eq]
    iintro ⟨-, -, -, HC⟩
    iapply (IslandsEx.drop_claim_in (interp := interpI) (B := B₀) (s := t) (p := (P, ℓ)) : _ ⊢@{T} upd _)
    iexact HC
  | @lend s X R₁ ℓ hr _ => intro B₀; exact resLendR_at (GF := GF) (Val := Val) hr
  | @rd ρ ρ' a L₀ ℓ _ _ _ =>
    intro B₀; rw [rawI_at_read]
    iintro ⟨-, -, -⟩
    imodintro; iempintro

/-- DISPOSE-X at the core's unfolding. -/
theorem disposeXR {q : LCode Loc K B} {R : Share CAtom K B} (h : ResCore.Res (finOf Zs) (· ∈ Ds) q R) :
    fundedF (R, q.2) ∗ evLog Zs Ds ∗ rawI q.1 q.2 ⊢@{T} upd emp := by
  rw [← rawI_at_empty]; exact disposeXR_at (GF := GF) (Val := Val) h ∅

end BorrowCheck.BL.RawI
