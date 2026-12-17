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
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [ResCore.RdrSwitch GF Loc Val K B interpI]

local notation "T" => tProp GF (LCode Loc K B)

variable {Zs : LogL Loc K B} {Ds : List Atom}

theorem unf_of_resR {GF : BundledGFunctors} {Val : Type} [Mem GF Loc Val B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [LeafI GF K] [IslandsG GF (LCode Loc K B) interpI] [IslandsIdxTok GF (LCode Loc K B) interpI] [ResCore.RdrSwitch GF Loc Val K B interpI] {c : LCode Loc K B} {R : Share CAtom K B}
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

/-- The lender's step of DISPOSE-X (`ResLend` at the core's unfolding), by `hX` and `drop_showX`. -/
theorem resLendR {a : CAtom} {X R : Share CAtom K B} {ℓ : Loc} (h : ResCore.Res (finOf Zs) (· ∈ Ds) (X, ℓ) R) :
    fundedF (.life .show a R, ℓ) ∗ evLog Zs Ds ∗ rawI (.life .show a X) ℓ ⊢@{T} upd emp := by
  rw [ResCore.RdrSwitch.hX (GF := GF) (Val := Val) (interp := interpI)]
  iintro ⟨#HF, #HL, %p, HK⟩
  iapply (drop_showX (interp := interpI) (s := a) (c := (X, ℓ)) (p := p))
  isplitl []
  · iapply (fundedOnX_of_resR (GF := GF) (Val := Val) h)
    isplitl []; iexact HL
    iapply (fundedF_show (GF := GF) (a := a) (τ := R) (ℓ := ℓ)); iexact HF
  · iexact HK

/-- The key row: the unfolded content's inertness drops the key. -/
theorem dropKeyR {C R_C P σ' : Share CAtom K B} {a : CAtom} {ℓ : Loc} {L : Layout B}
    (h : ResCore.Res (finOf Zs) (· ∈ Ds) (C, ℓ) R_C) :
    fundedF (.life (.edit R_C P) a σ', ℓ) ∗ evLog Zs Ds ∗ rawI (.life (.edit C P) a (.none L)) ℓ ⊢@{T} upd emp := by
  rw [rawI_edit]
  iintro ⟨#HF, #HL, -, HK⟩
  iapply (dropX (interp := interpI) (s := a) (c := (C, ℓ)) (p := (P, ℓ)))
  isplitl []
  · iapply (inertX_of_resR (GF := GF) (Val := Val) (s := a) (P := P) h)
    isplitl []; iexact HL
    iapply (fundedF_owner_inert (GF := GF) (C := R_C) (P := P) (σ' := σ') (a := a) (ℓ := ℓ) (s := a) rfl); iexact HF
  · iexact HK

/-- The owner row: dead `own_inertX`, live `own_unmark` with `inertX` from `R_C`, then `dropX`; the continuation
    comes back. -/
theorem dropOwnerR {C R_C P σ σ' : Share CAtom K B} {a : CAtom} {ℓ : Loc} (hn : ∀ L, σ ≠ .none L)
    (h : ResCore.Res (finOf Zs) (· ∈ Ds) (C, ℓ) R_C) :
    fundedF (.life (.edit R_C P) a σ', ℓ) ∗ evLog Zs Ds ∗ rawI (.life (.edit C P) a σ) ℓ ⊢@{T} upd (rawI σ ℓ) := by
  rw [rawI_owner hn]
  iintro ⟨#HF, #HL, -, HK, HO⟩
  ihave ⟨-, HR⟩ := ownerK_split (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HO
  ihave Hal := (Timed.dead_or_alive (a := a.atom) : emp ⊢@{T} _) $$ []
  · iempintro
  ihave HX : upd (iprop(emp) : T) $$ [HK Hal HL HF]
  · icases Hal with (#Ha | #Ha)
    · imod (own_inertX (interp := interpI) (s := a) (c := (C, ℓ)) (p := (P, ℓ))) $$ [HK] with HK
      · isplitl []; iexact Ha; iexact HK
      iapply (dropX (interp := interpI) (s := a) (c := (C, ℓ)) (p := (P, ℓ))); iexact HK
    · imod IslandsO.own_unmark (interp := interpI) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) $$ [HK] with HK
      · isplitl []; iexact Ha; iexact HK
      iapply (dropX (interp := interpI) (s := a) (c := (C, ℓ)) (p := (P, ℓ))); isplitl []
      · iapply (inertX_of_resR (GF := GF) (Val := Val) (s := a) (P := P) h)
        isplitl []; iexact HL
        iapply (fundedF_owner_inert (GF := GF) (C := R_C) (P := P) (σ' := σ') (a := a) (ℓ := ℓ) (s := a) rfl)
        iexact HF
      iexact HK
  imod HX
  imodintro; iexact HR

/-- DISPOSE-X at the core's unfolding, by induction on `ResCore.Res`. -/
theorem disposeXR {q : LCode Loc K B} {R : Share CAtom K B} (h : ResCore.Res (finOf Zs) (· ∈ Ds) q R) :
    fundedF (R, q.2) ∗ evLog Zs Ds ∗ rawI q.1 q.2 ⊢@{T} upd emp := by
  induction h with
  | keep => exact disposeKeep _ _
  | @tuple σs ρs ℓ hl _ ih =>
    rw [rawI]
    iintro ⟨#HF, #HL, -, HR⟩
    iapply (disposesL σs ρs (Mem.field GF ℓ) 0 ℓ hl (fun i h₁ h₂ => by rw [Nat.zero_add]; exact ih i h₁ h₂))
    isplitl []; iexact HF; isplitl []; iexact HL; iexact HR
  | @con σs ρs b n ℓ hl _ ih =>
    rw [rawI, rawAltsI]
    iintro ⟨#HF, #HL, ⟨-, HR⟩⟩
    iapply (disposesL σs ρs (Mem.cfield GF ℓ n) 0 ℓ hl (fun i h₁ h₂ => by rw [Nat.zero_add]; exact ih i h₁ h₂))
    isplitl []
    · iapply (fundedF_alts_head (GF := GF) (b := b) (n := n) (σs := ρs) (alts := []) (ℓ := ℓ) (ℓ' := ℓ)); iexact HF
    isplitl []; iexact HL; iexact HR
  | @ptr σ₁ R₁ b y ℓ ℓ' hy _ ih =>
    rw [rawI]
    iintro ⟨#HF, #HL, %ℓ'', -, -, %_, HR⟩
    rw [rawI]
    icases HR with ⟨%hy', HR⟩
    obtain rfl := Mem.addr_inj (GF := GF) (hy'.trans hy.symm)
    iapply ih
    isplitl []
    · iapply (fundedF_pin (GF := GF) (x := y) (σ := R₁) (ℓ := ℓ''))
      iapply (fundedF_ptr (GF := GF) (b := b) (σ := .pin y R₁) (ℓ := ℓ) (ℓ' := ℓ'')); iexact HF
    isplitl []; iexact HL; iexact HR
  | @pin σ₁ R₁ y ℓ _ ih =>
    rw [rawI]
    iintro ⟨#HF, #HL, %_, HR⟩
    iapply ih
    isplitl []
    · iapply (fundedF_pin (GF := GF) (x := y) (σ := R₁) (ℓ := ℓ)); iexact HF
    isplitl []; iexact HL; iexact HR
  | @edit C P σ R_C e ℓ hC _ =>
    by_cases hn : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := hn
      exact dropKeyR (GF := GF) (Val := Val) hC
    iintro ⟨#HF, #HL, HO⟩
    imod (dropOwnerR (GF := GF) (Val := Val) (σ' := σ) (fun L e => hn ⟨L, e⟩) hC) $$ [HO] with HR
    · isplitl []; iexact HF; isplitl []; iexact HL; iexact HO
    iapply (disposeKeep (GF := GF) σ ℓ)
    isplitl []
    · iapply (fundedF_owner_cont (GF := GF) (C := R_C) (P := P) (a := e) (σ' := σ) (ℓ := ℓ)); iexact HF
    isplitl []; iexact HL; iexact HR
  | @editD C P σ R_C R e ℓ _ hC _ _ ihσ =>
    by_cases hn : ∃ L, σ = .none L
    · obtain ⟨L, rfl⟩ := hn
      exact dropKeyR (GF := GF) (Val := Val) hC
    iintro ⟨#HF, #HL, HO⟩
    imod (dropOwnerR (GF := GF) (Val := Val) (σ' := R) (fun L e => hn ⟨L, e⟩) hC) $$ [HO] with HR
    · isplitl []; iexact HF; isplitl []; iexact HL; iexact HO
    iapply ihσ
    isplitl []
    · iapply (fundedF_owner_cont (GF := GF) (C := R_C) (P := P) (a := e) (σ' := R) (ℓ := ℓ)); iexact HF
    isplitl []; iexact HL; iexact HR
  | @claim t P R₁ c' ℓ _ _ _ _ _ _ _ =>
    rw [rawI]
    iintro ⟨-, -, -, HC⟩
    iapply (drop_claim (interp := interpI) (s := t) (p := (P, ℓ))); iexact HC
  | @lend s X R₁ ℓ hr _ => exact resLendR (GF := GF) (Val := Val) hr
  | @rd ρ ρ' a L₀ ℓ _ _ _ =>
    rw [rawI_read, ResCore.RdrSwitch.hC (GF := GF) (Val := Val) (interp := interpI)]
    iintro ⟨-, -, -⟩
    imodintro; iempintro

end BorrowCheck.BL.RawI
