module

public import BorrowCheck.BL.Sem.RdrSwitchLoc
public import BorrowCheck.BL.Sem.SeatSolidLoc
public import BorrowCheck.BL.Sem.ReadOrderLoc

@[expose] public noncomputable section

/-! L4, located: the producers of a share by the NEW reader (`complete-proof-final.md` §7 XK′: `lendShow` + I-1 +
    *root*), under `[RdrSwitch]`, over any `[IslandsIdxW]`. Twins of `SeenI`'s `share_ownLO` (the lender at the type),
    `reshareO`, with no capability: the root of some epoch (`fz_root0`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open ResCore

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdxW GF (LCode Loc K B) interpI]
  [RdrSwitch GF Loc Val K B interpI]

local notation "T" => tProp GF (LCode Loc K B)

attribute [local instance] IslandsIdxTok.root_persistent

theorem leF_show_atR {σ τ : Share CAtom K B} {s a : CAtom} {ℓ : Loc} (h : s.atom = a.atom) :
    leF (σ, ℓ) (τ, ℓ) ⊢@{T} leF (.life .show s σ, ℓ) (.life .show a τ, ℓ) :=
  fact_mono fun _ h' => ⟨rfl, leHf_show_parts (leHf_leF h'.2) (leHf_iff.1 h'.2).2 (fun _ hv _ => leHf_mono h'.2 hv)
    fun _ _ hd => IslandsReal.dead_iff.2 (by rw [h]; exact IslandsReal.dead_iff.1 hd)⟩

theorem alive_aliveDR {a : Atom} : alive a ⊢@{T} aliveD {a} := now_mono fun _ h b hb => by
  rw [Finset.mem_singleton] at hb; subst hb; exact h

/-- The lender's clause read through `hX`: its key, seated above `l`, is a guarded lender. -/
theorem guardR_show_key {l l₁ : ℚ} {s : Slot} {σ : Share CAtom K B} {ℓ : Loc} {pk p' : LCode Loc K B} (h : l < l₁) :
    IslandsI.Key s KMode.show (σ, ℓ) pk ∗ liftI (IslandsTok.LvlR s l₁ p') ⊢@{T} GuardR l (.life .show s σ) ℓ := by
  iintro ⟨HK, #Hl⟩
  unfold GuardR GuardC
  isplit
  · ipureintro; exact ⟨⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩, rfl⟩
  iapply (seatR_of_ev (GF := GF) (σ := .life .show s σ) (ℓ := ℓ) (l := l) (l' := l₁)
    (e := .show s (σ, ℓ)) (p' := p') ⟨.show Share.Cut.refl, rfl, h⟩)
  isplitl [HK]
  · iapply (holdsE_mono (e := Islands2.End.show s ((σ, ℓ) : LCode Loc K B))
      (P := IslandsI.Key s KMode.show (σ, ℓ) pk) (Q := rawI (.life .show s σ) ℓ) (by
        rw [RdrSwitch.hX (GF := GF) (Val := Val) (interp := interpI)]
        iintro H; iexists pk; iexact H))
    iapply (holdsE_keyS1 (GF := GF) (s := s) (c := (σ, ℓ))
      (p := pk)); iexact HK
  · iapply (show (liftI (IslandsTok.LvlR s l₁ p') : T) ⊢
      liftI (IslandsTok.LvlR (Islands2.End.show s ((σ, ℓ) : LCode Loc K B)).slot l₁ p') from .rfl)
    iexact Hl

/-- The share of a ROOT through a resolution below the bound (*root*, `cert_res`, O2). -/
theorem shrI_of_root {n : Nat} {s : Slot} {σ τ : Share CAtom K B} {ℓ : Loc}
    {f : Finset (Islands2.End (LCode Loc K B))} :
    alive s.atom ∗ SatF ((σ, ℓ) : LCode Loc K B) (τ, ℓ) ∗
      liftI (IslandsIdxTok.FzRoot (interp := interpI) n s (σ, ℓ) f) ⊢@{T} shrI τ s.atom ℓ := by
  unfold SatF
  iintro ⟨Ha, ⟨%R, %Zs, %Ds, %hR, #HE, #Hle⟩, #Hr⟩
  obtain ⟨hl, hRes⟩ := (RdrSwitch.hU (GF := GF) (Loc := Loc) (Val := Val) (K := K) (B := B) (interp := interpI) _ _ _ _).1 hR
  obtain ⟨r', ℓ'⟩ := R
  simp only at hl hRes
  subst ℓ'
  ihave #Hu := alive_aliveDR (GF := GF) (Loc := Loc) (K := K) (B := B) $$ Ha
  ihave #Hc := (cert_root (interp := interpI) (tol := true) (n := n) (s := s) (X := σ) (ℓ := ℓ) (f := f)) $$ Hr
  ihave #Hc' := (cert_res (interp := interpI) (n? := some n) (u := {s.atom}) (ℓ := ℓ) (r := σ) (r' := r')
    (Zs := Zs) (Ds := Ds) hRes) $$ [Hu HE Hc]
  · isplitl []; iexact Hu; isplitl []; iexact HE; iexact Hc
  ihave #Hc'' := (certAtG_forget (interp := interpI) (tol := true) (n? := some n) (u := {s.atom}) (ℓ := ℓ) (r := r')) $$ Hc'
  have hL : leF ((r', ℓ) : LCode Loc K B) (τ, ℓ) ⊢@{T} lerR (GF := GF) (Loc := Loc) {s.atom} r' τ := by
    unfold lerR; exact fact_mono fun _ h _ => leHf_leR h.2
  ihave #Hler := hL $$ Hle
  unfold shrI shrZ
  iright
  rw [shrD_switch (Val := Val) (interp := interpI)]
  unfold shrDR
  iexists r'
  isplitl []; iexact Hc''; iexact Hler

/-- `share_rawZ` by the new reader: `lendShow`, then the root of some epoch at the show key. -/
theorem share_raw0 {σ : Share CAtom K B} {a : Atom} {ℓ : Loc} {l l₁ : ℚ} (hl : l < l₁) :
    alive a ∗ GuardR l₁ σ ℓ ⊢@{T}
      upd iprop(∃ (s : CAtom) (n : Nat) (f : Finset (Islands2.End (LCode Loc K B))), ⌜s.atom = a⌝ ∧
        (GuardR l (.life .show s σ) ℓ ∗ liftI (IslandsIdxTok.FzRoot (interp := interpI) n s (σ, ℓ) f))) := by
  refine (sep_mono_right (show GuardR l₁ σ ℓ ⊢@{T} GuardC l₁
    (Islands2.Seat.SeatCodes.seat ((σ, ℓ) : LCode Loc K B)) ((σ, ℓ) : LCode Loc K B) (interpI (σ, ℓ)) from .rfl)).trans ?_
  iintro ⟨#Ha, HR⟩
  ihave HL := IslandsG.lendShow (interp := interpI) (a := a) (c := (σ, ℓ)) (l := l₁) $$ [HR]
  · isplitl []; iexact Ha
    iexact HR
  imod HL with ⟨%s, %hs, HKs, -, #Hl⟩
  subst hs
  imod (IslandsIdxW.fz_root0 (interp := interpI) (s := s) (c := ((σ, ℓ) : LCode Loc K B)) (p := (σ, ℓ))) $$ HKs
    with ⟨HKs, %n, %f, #Hr⟩
  imodintro
  iexists s, n, f
  isplit; ipureintro; rfl
  isplitl [HKs]
  · iapply (guardR_show_key (GF := GF) (l := l) (l₁ := l₁) (s := s) (σ := σ) (ℓ := ℓ) hl); iframe HKs Hl
  · iexact Hr

instance finR_persistentS {t : Slot} {c : LCode Loc K B} {f : Finset (Islands2.End (LCode Loc K B))} :
    Persistent (liftI (IslandsTok.FinR (GF := GF) t c f) : T) := by
  have := IslandsG.fin_persistent (GF := GF) (C := LCode Loc K B) t c f; infer_instance

instance evLog_persistentS {Zs : List (Slot × LCode Loc K B × Finset (Islands2.End (LCode Loc K B)))}
    {Ds : List Atom} : Persistent (evLog (GF := GF) Zs Ds : T) := by
  unfold evLog evFin; infer_instance

omit [IslandsG GF (LCode Loc K B) interpI] in
theorem satF_dupR [IslandsG GF (LCode Loc K B) interpI] {σ τ : Share CAtom K B} {ℓ : Loc} :
    SatF (GF := GF) ((σ, ℓ) : LCode Loc K B) (τ, ℓ) ⊢@{T} SatF ((σ, ℓ) : LCode Loc K B) (τ, ℓ) ∗ SatF ((σ, ℓ) : LCode Loc K B) (τ, ℓ) := by
  unfold SatF
  iintro ⟨%R, %Zs, %Ds, %h, #HE, #Hle⟩
  isplitl [] <;> (iexists R, Zs, Ds; isplit; ipureintro; exact h; isplitl []; iexact HE; iexact Hle)

theorem leHf_reshare_at {w : World} {σ τ : Share CAtom K B} {s a : CAtom} (h : s.atom = a.atom)
    (hl : w ⊩ σ ≤ₕ .life .show a τ) : w ⊩ .life .show s σ ≤ₕ .life .show a τ :=
  let ⟨hF, hD, hd⟩ := leHf_show_iff.1 hl
  leHf_show_parts hF hD hd fun _ _ hd => IslandsReal.dead_iff.2 (by rw [h]; exact IslandsReal.dead_iff.1 hd)

/-- The lender of the whole witness is below the lender type (`Res`'s `lend` row, O3). -/
theorem satF_lendR {Val : Type} [Mem GF Loc Val B] [LeafI GF K] [IslandsG GF (LCode Loc K B) interpI] [IslandsIdxTok GF (LCode Loc K B) interpI] [RdrSwitch GF Loc Val K B interpI] {σ τ : Share CAtom K B} {s a : CAtom} {ℓ : Loc} (h : s.atom = a.atom) :
    SatF (GF := GF) ((σ, ℓ) : LCode Loc K B) (.life .show a τ, ℓ) ⊢@{T}
      SatF ((.life .show s σ, ℓ) : LCode Loc K B) (.life .show a τ, ℓ) := by
  unfold SatF
  iintro ⟨%R, %Zs, %Ds, %hR, HE, Hle⟩
  obtain ⟨hl, hRes⟩ := (RdrSwitch.hU (GF := GF) (Loc := Loc) (Val := Val) (K := K) (B := B) (interp := interpI) _ _ _ _).1 hR
  obtain ⟨r', ℓ'⟩ := R
  simp only at hl hRes
  subst ℓ'
  iexists (.life .show s r', ℓ), Zs, Ds
  isplit
  · ipureintro
    exact (RdrSwitch.hU (GF := GF) (Loc := Loc) (Val := Val) (K := K) (B := B) (interp := interpI) _ _ _ _).2 ⟨rfl, .lend hRes⟩
  isplitl [HE]; iexact HE
  have hle : leF ((r', ℓ) : LCode Loc K B) (.life .show a τ, ℓ) ⊢@{T}
      leF ((.life .show s r', ℓ) : LCode Loc K B) (.life .show a τ, ℓ) :=
    fact_mono fun _ h' => ⟨h'.1, leHf_reshare_at h h'.2⟩
  iapply hle; iexact Hle

/-- The share forgets a lender of its bound (`≤ʳ` skips lenders). -/
theorem shrI_showR {τ : Share CAtom K B} {m : CAtom} {a : Atom} {ℓ : Loc} :
    shrI (GF := GF) (.life .show m τ) a ℓ ⊢@{T} shrI τ a ℓ := by
  unfold shrI shrZ
  refine or_mono_right ?_
  simp only [shrD_switch (Val := Val) (interp := interpI)]
  unfold shrDR lerR
  exact exists_mono fun _ => sep_mono_right (fact_mono fun _ h hu => leR_show_iff.1 (h hu))

/-- The witness under a guard lent at `a`: the guard of the lender and the share of the witness's bound. -/
theorem lend_guardR {σ ρ : Share CAtom K B} {a : CAtom} {ℓ : Loc} {l : ℚ} :
    alive a.atom ∗ SatF ((σ, ℓ) : LCode Loc K B) (ρ, ℓ) ∗ GuardR l σ ℓ ⊢@{T}
      upd iprop(∃ s : CAtom, ⌜s.atom = a.atom⌝ ∧
        (SatF ((σ, ℓ) : LCode Loc K B) (ρ, ℓ) ∗ GuardR l (.life .show s σ) ℓ ∗ shrI ρ a.atom ℓ)) := by
  iintro ⟨#Ha, HS, HG⟩
  have hG : GuardR (GF := GF) l σ ℓ ⊢@{T} ⌜Islands2.Seat.SeatCodes.celled ((σ, ℓ) : LCode Loc K B) ∧
      Islands2.Seat.SeatCodes.seat ((σ, ℓ) : LCode Loc K B) = ℓ⌝ ∧ SeatedC l ℓ ((σ, ℓ) : LCode Loc K B) (rawI σ ℓ) :=
    .rfl
  ihave ⟨HS, HS'⟩ := satF_dupR (GF := GF) (σ := σ) (τ := ρ) (ℓ := ℓ) $$ HS
  ihave ⟨%hc, HG⟩ := hG $$ HG
  ihave ⟨%l₁, %hl, HG⟩ := seatedC_raise (GF := GF) (C := LCode Loc K B) (P := rawI σ ℓ) (l := l) (x := ℓ)
    (c := (σ, ℓ)) $$ HG
  have hG' : iprop(⌜Islands2.Seat.SeatCodes.celled ((σ, ℓ) : LCode Loc K B) ∧
      Islands2.Seat.SeatCodes.seat ((σ, ℓ) : LCode Loc K B) = ℓ⌝ ∧ SeatedC l₁ ℓ ((σ, ℓ) : LCode Loc K B) (rawI σ ℓ))
      ⊢@{T} GuardR l₁ σ ℓ := .rfl
  imod (share_raw0 (GF := GF) (σ := σ) (a := a.atom) (ℓ := ℓ) hl) $$ [HG] with ⟨%s, %n, %f, %hs, HL, #Hr⟩
  · iframe Ha
    iapply hG'; isplit; ipureintro; exact hc; iexact HG
  ihave #Ha' := (show (alive a.atom : T) ⊢ alive s.atom by rw [hs]) $$ Ha
  ihave HZ := shrI_of_root (GF := GF) (Val := Val) (n := n) (s := s) (σ := σ) (τ := ρ) (ℓ := ℓ) (f := f) $$ [HS' Hr]
  · isplitl []; iexact Ha'
    isplitl [HS']; iexact HS'; iexact Hr
  ihave HZ := (show (shrI ρ s.atom ℓ : T) ⊢ shrI ρ a.atom ℓ by rw [hs]) $$ HZ
  imodintro
  iexists s
  isplit; ipureintro; exact hs
  iframe HS HL HZ

/-- The unfolding's congruence under a lender and the order's: the owner's witness lent at `s` is below `shw a τ`. -/
theorem satF_showR {Val : Type} [Mem GF Loc Val B] [LeafI GF K] [IslandsG GF (LCode Loc K B) interpI] [IslandsIdxTok GF (LCode Loc K B) interpI] [RdrSwitch GF Loc Val K B interpI] {σ τ : Share CAtom K B} {s a : CAtom} {ℓ : Loc} (h : s.atom = a.atom) :
    SatF (GF := GF) ((σ, ℓ) : LCode Loc K B) (τ, ℓ) ⊢@{T}
      SatF ((.life .show s σ, ℓ) : LCode Loc K B) (.life .show a τ, ℓ) := by
  unfold SatF
  iintro ⟨%R, %Zs, %Ds, %hR, HE, Hle⟩
  obtain ⟨hl, hRes⟩ := (RdrSwitch.hU (GF := GF) (Loc := Loc) (Val := Val) (K := K) (B := B) (interp := interpI) _ _ _ _).1 hR
  obtain ⟨r', ℓ'⟩ := R
  simp only at hl hRes
  subst ℓ'
  iexists (.life .show s r', ℓ), Zs, Ds
  isplit
  · ipureintro
    exact (RdrSwitch.hU (GF := GF) (Loc := Loc) (Val := Val) (K := K) (B := B) (interp := interpI) _ _ _ _).2 ⟨rfl, .lend hRes⟩
  isplitl [HE]; iexact HE
  iapply (leF_show_atR (GF := GF) (σ := r') (τ := τ) (s := s) (a := a) (ℓ := ℓ) h); iexact Hle

/-- `shareZ_guard` by the new reader, the lender at the type. -/
theorem shareR_guard {τ : Share CAtom K B} {a : CAtom} {ℓ : Loc} {l : ℚ} :
    alive a.atom ∗ ownG l τ ℓ ⊢@{T} upd iprop(ownG l (.life .show a τ) ℓ ∗ shrI τ a.atom ℓ) := by
  refine (sep_mono_right (show ownG l τ ℓ ⊢@{T}
    ∃ σ, SatF ((σ, ℓ) : LCode Loc K B) (τ, ℓ) ∗ GuardR l σ ℓ from .rfl)).trans ?_
  iintro ⟨#Ha, %σ, HS, HG⟩
  imod (lend_guardR (GF := GF) (Val := Val) (σ := σ) (ρ := τ) (a := a) (ℓ := ℓ) (l := l)) $$ [HS HG] with
    ⟨%s, %hs, HS, HL, HZ⟩
  · iframe Ha HS HG
  imodintro
  iframe HZ
  iapply (show (∃ σ', SatF ((σ', ℓ) : LCode Loc K B) (.life .show a τ, ℓ) ∗ GuardR l σ' ℓ) ⊢@{T}
    ownG l (.life .show a τ) ℓ from .rfl)
  iexists .life .show s σ
  isplitl [HS]
  · iapply (satF_showR (GF := GF) (Val := Val) (σ := σ) (τ := τ) (s := s) (a := a) (ℓ := ℓ) hs); iexact HS
  · iexact HL

/-- TWIN of `SeenI.share_ownLO` at its restated statement (the lender at the type), no capability. -/
theorem share_ownLR [IslandsTokBind GF (LCode Loc K B)] [IslandsEx GF (LCode Loc K B) interpI]
    [IslandsFin GF (LCode Loc K B) interpI] {τ : Share CAtom K B} {a : CAtom} {ℓ : Loc} {g : Option ℚ}
    (hs : g = none → τ.silent (fun _ => true) = false) :
    alive a.atom ∗ ownO g τ ℓ ⊢@{T} upd iprop(ownO g (.life .show a τ) ℓ ∗ shrI τ a.atom ℓ) := by
  cases g with
  | some l => simp only [ownO_some]; exact shareR_guard
  | none =>
    simp only [ownO_none]
    iintro ⟨#Ha, HO⟩
    imod (own_lvl (GF := GF) (τ := τ) (ℓ := ℓ) (hs rfl)) $$ HO with ⟨%l, HO⟩
    imod (shareR_guard (GF := GF) (Val := Val) (τ := τ) (a := a) (ℓ := ℓ) (l := l)) $$ [Ha HO] with ⟨HG, HZ⟩
    · iframe Ha HO
    imodintro
    iframe HZ
    iapply (ownG_ownI (GF := GF) (τ := .life .show a τ) (ℓ := ℓ) (l := l)); iexact HG

/-- `reshareZ` at a guard, by the new reader: the whole witness lent at the type's atom. -/
theorem reshareR_guard {τ : Share CAtom K B} {a : CAtom} {ℓ : Loc} {l : ℚ} :
    alive a.atom ∗ ownG l (.life .show a τ) ℓ ⊢@{T} upd iprop(ownG l (.life .show a τ) ℓ ∗ shrI τ a.atom ℓ) := by
  refine (sep_mono_right (show ownG l (.life .show a τ) ℓ ⊢@{T}
    ∃ σ, SatF ((σ, ℓ) : LCode Loc K B) (.life .show a τ, ℓ) ∗ GuardR l σ ℓ from .rfl)).trans ?_
  iintro ⟨#Ha, %σ, HS, HG⟩
  imod (lend_guardR (GF := GF) (Val := Val) (σ := σ) (ρ := .life .show a τ) (a := a) (ℓ := ℓ) (l := l)) $$ [HS HG]
    with ⟨%s, %hs, HS, HL, HZ⟩
  · iframe Ha HS HG
  ihave HZ := (shrI_showR (GF := GF) (Val := Val) (τ := τ) (m := a) (a := a.atom) (ℓ := ℓ)) $$ HZ
  imodintro
  iframe HZ
  iapply (show (∃ σ', SatF ((σ', ℓ) : LCode Loc K B) (.life .show a τ, ℓ) ∗ GuardR l σ' ℓ) ⊢@{T}
    ownG l (.life .show a τ) ℓ from .rfl)
  iexists .life .show s σ
  isplitl [HS]
  · iapply (satF_lendR (GF := GF) (Val := Val) (σ := σ) (τ := τ) (s := s) (a := a) (ℓ := ℓ) hs); iexact HS
  · iexact HL

/-- TWIN of `SeenI.reshareO` at its statement, no capability. -/
theorem reshareR [IslandsTokBind GF (LCode Loc K B)] [IslandsEx GF (LCode Loc K B) interpI]
    [IslandsFin GF (LCode Loc K B) interpI] {τ : Share CAtom K B} {a : CAtom} {ℓ : Loc} {g : Option ℚ}
    (hs : g = none → τ.silent (fun _ => true) = false) :
    alive a.atom ∗ ownO g (.life .show a τ) ℓ ⊢@{T} upd iprop(ownO g (.life .show a τ) ℓ ∗ shrI τ a.atom ℓ) := by
  cases g with
  | some l => simp only [ownO_some]; exact reshareR_guard
  | none =>
    simp only [ownO_none]
    have hs' : (Share.life .show a τ).silent (fun _ => true) = false := by simpa [Share.silent] using hs rfl
    iintro ⟨#Ha, HO⟩
    imod (own_lvl (GF := GF) (τ := .life .show a τ) (ℓ := ℓ) hs') $$ HO with ⟨%l, HO⟩
    imod (reshareR_guard (GF := GF) (Val := Val) (τ := τ) (a := a) (ℓ := ℓ) (l := l)) $$ [Ha HO] with ⟨HG, HZ⟩
    · iframe Ha HO
    imodintro
    iframe HZ
    iapply (ownG_ownI (GF := GF) (τ := .life .show a τ) (ℓ := ℓ) (l := l)); iexact HG

end BorrowCheck.BL.RawI
