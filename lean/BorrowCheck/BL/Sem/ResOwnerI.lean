module

public import BorrowCheck.BL.Sem.ReserveI
public import BorrowCheck.BL.Logic.IslandsInert
public import BorrowCheck.BL.Sem.DnfSeatLoc
public import BorrowCheck.BL.Sem.CodeLocEv
public import BorrowCheck.BL.Sem.HoleQLoc
public import BorrowCheck.BL.Sem.FocusReadLoc

@[expose] public noncomputable section

/-! L4: the owner of a two-phase borrow holds its key in the mode `own` (`KeyO`): unmarked to open it while its atom
    lives, inert by `own_inert` once it is dead. At the real type `.life (.edit C P) a (.life .none b U)` (`reserveRG`, `own_owner_openQ`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI


variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [IslandsTokBind GF (LCode Loc K B)] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [IslandsOpenTriv GF (LCode Loc K B) interpI] [IslandsEx GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

variable {C P U : Share CAtom K B} {a b : CAtom} {ℓ : Loc}

variable {σ' : Share CAtom K B}

/-- The order reads the slots of a borrower over a loan only through their atoms. -/
theorem leF_owner_loan_at {σ : Share CAtom K B} {s t : CAtom} (hs : s.atom = a.atom) (ht : t.atom = b.atom) :
    leF (σ, ℓ) (C, ℓ) ⊢@{T} leF (.life (.edit σ P) s (.life .none t U), ℓ) (.life (.edit C P) a (.life .none b U), ℓ) :=
  fact_mono fun _ h' => ⟨rfl, leHf_edit_loan h'.2 (leHf_refl _ _) (leHf_refl _ _)
    (fun _ _ hd => IslandsReal.dead_iff.2 (by rw [← hs]; exact IslandsReal.dead_iff.1 hd))
    (fun _ _ hd => IslandsReal.dead_iff.2 (by rw [ht]; exact IslandsReal.dead_iff.1 hd))⟩

/-- Reserve a place at its real type keeping the guard: the owner is guarded at the content's level, its continuation
    the loan whose claim (at a level between the content's and the owner's island's) is the evidence. -/
theorem reserveRG {l : ℚ} (hU : U.layout = P.layout) :
    liftI (Mem.laid ℓ P.layout) ∗ openable a.atom ∗ openable b.atom ∗ Timed.incl a.atom b.atom ∗ ownG l C ℓ ⊢@{T}
      upd iprop(ownG l (.life (.edit C P) a (.life .none b U)) ℓ ∗
        ownP true (.life .none a (.life (.edit P U) b (.none P.layout))) ℓ) := by
  iintro ⟨#HLd, #Ha, #Hb, #Hab, HO⟩
  unfold ownG
  icases HO with ⟨%σ, Hσ, HO⟩
  ihave ⟨%l₁, %hl₁, HO⟩ := guardR_raise (GF := GF) (σ := σ) (ℓ := ℓ) (l := l) $$ HO
  imod lend_rawAt (GF := GF) (a := a.atom) (C := σ) (P := P) (ℓ := ℓ) (l := l₁) $$ [HO] with ⟨%s, %hs, HKs, HCs, #Hls⟩
  · isplitl []; iexact Ha; iexact HO
  ihave HG : GuardR ((l + l₁) / 2) (.life .none s P) ℓ $$ [HCs]
  · unfold GuardR GuardC
    isplit
    · ipureintro; exact ⟨⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩, rfl⟩
    iapply (seatR_loan_mk (GF := GF) (l := (l + l₁) / 2) (l' := l₁) (a := s) (P := P) (p' := (P, ℓ)) (ℓ := ℓ)
      (by linarith))
    isplitl []; iexact HLd; isplitl [HCs]; iexact HCs; iexact Hls
  imod lend_rawAt (GF := GF) (a := b.atom) (C := .life .none s P) (P := U) (ℓ := ℓ) (l := (l + l₁) / 2) $$ [HG]
    with ⟨%t, %ht, HKt, HCt, #Hlt⟩
  · isplitl []; iexact Hb; iexact HG
  have hUL : (Share.life .none t U).layout = P.layout := by rw [Share.layout_life, hU]
  have hst : (Timed.incl a.atom b.atom : T) ⊢ Timed.incl s.atom t.atom := by rw [hs, ht]
  ihave #Hst := hst $$ Hab
  imod IslandsOpenTriv.own_mark (interp := interpI) (s := s) (c := (σ, ℓ)) (p := (P, ℓ)) $$ [HKs] with HKs
  · isplitl []; rw [hs]; iexact Ha; iexact HKs
  imodintro
  isplitl [HKs HCt Hσ]
  · iexists .life (.edit σ P) s (.life .none t U)
    isplitl [Hσ]
    · iapply (satF_map (GF := GF) (c := (σ, ℓ)) (p := (C, ℓ)) (fun r => (.life (.edit r P) s (.life .none t U), ℓ))
        (fun _ _ _ hu => ResCore.ResLaws.con_edit hu)
        (fun r => leF_owner_loan_at (GF := GF) (σ := r) (C := C) (P := P) (U := U) (a := a) (b := b) (ℓ := ℓ) hs ht))
      iexact Hσ
    unfold GuardR GuardC
    isplit
    · ipureintro; exact ⟨⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩, rfl⟩
    iapply (seatR_owner_mk (GF := GF) (l := l) (C := σ) (P := P) (σ' := .life .none t U) (a := s) (ℓ := ℓ)
      (fun _ e => by cases e))
    isplitr [HCt]
    · isplitl []; rw [hUL]; iexact HLd
      isplitl []; unfold ownerGuard; iright; iexists t, U; isplit; ipureintro; rfl; iexact Hst
      iexact HKs
    · iapply (seatK_mk_live (GF := GF) (l := l) (a := s.atom) (s := s) (t := t) (P := P) (U := U) (ℓ := ℓ)
        (lt := (l + l₁) / 2) (ls := l₁) ⟨by linarith, by linarith⟩)
      iframe HCt
      isplitl []; iexact Hst
      isplitl []; rw [hU]; iexact HLd
      iframe Hlt Hls
  · iapply (ownP_sub (GF := GF) (τ := .life (.edit (.life .none s P) U) t (.none P.layout)))
    isplitl []
    · iapply (leF_trans (GF := GF) (c' := ((Share.life .none s (.life (.edit P U) t (.none P.layout))), ℓ)))
      isplitl []
      · iapply (leF_res_ref (GF := GF) (a := s) (b := t) (P := P) (U := U) (L := P.layout) (ℓ := ℓ)); iexact Hst
      iapply (leF_loan_at (GF := GF) (a := s) (a' := a) (σ := .life (.edit P U) t (.none P.layout))
        (P := .life (.edit P U) b (.none P.layout)) (ℓ := ℓ) hs)
      iapply (leF_edit_at (GF := GF) (a := t) (a' := b) (σ := P) (C := P) (P := U) (L := P.layout) (ℓ := ℓ) ht)
      iapply (leF_refl (GF := GF) (c := ((P, ℓ) : LCode Loc K B))); iempintro
    · iapply (ownP_of_rawI (GF := GF) (σ := .life (.edit (.life .none s P) U) t (.none P.layout)) (ℓ := ℓ)
        (fun _ => rfl))
      rw [rawI_edit]
      isplitl []; iexact HLd; iexact HKt

/-! ## The ways back of an opened owner, quiet at the island's level -/

theorem ownerR_openQ (h : ∀ L, σ' ≠ .none L) : openable a.atom ∗ rawI (.life (.edit C P) a σ') ℓ ⊢@{T}
    upd iprop(∃ l, GuardR l C ℓ ∗ HoleQ l ℓ iprop(∀ C', GuardR l C' ℓ -∗ upd (rawI (.life (.edit C' P) a σ') ℓ))) := by
  rw [rawI_owner h]
  iintro ⟨#Ha, #HL, HK, HC⟩
  ihave #Hal := (Timed.openable_alive (a := a.atom) : _ ⊢@{T} _) $$ Ha
  imod IslandsO.own_unmark (interp := interpI) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) $$ [HK] with HK
  · isplitl []; iexact Hal; iexact HK
  imod IslandsG.key_lvl (interp := interpI) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) $$ HK with ⟨HK, %l, #Hl⟩
  ihave HD := deref_rawS (GF := GF) (a := a) (C := C) (P := P) (L := σ'.layout) (ℓ := ℓ) (l := l) $$ [HK]
  · isplitl []; iexact Ha; iframe HL HK Hl
  imod HD with ⟨HH, HO⟩
  imodintro
  iexists l
  isplitl [HO]; iexact HO
  iapply (holeQ_intro (R := ownerK a.atom a P σ' ℓ) ownerK_noBusy)
  isplitl [HH]; iexact HH
  isplitl [HC]; iexact HC
  imodintro
  iintro ⟨HH, HC⟩ %C' HO'
  ihave HK := reref_rawS (GF := GF) (C' := C') (a := a) (C := C) (P := P) (L := σ'.layout) (ℓ := ℓ) (l := l) $$ [HH HO']
  · isplitl [HH] <;> iassumption
  imod HK with ⟨-, HK, -⟩
  imod IslandsOpenTriv.own_mark (interp := interpI) (s := a) (c := (C', ℓ)) (p := (P, ℓ)) $$ [HK] with HK
  · isplitl []; iexact Ha; iexact HK
  imodintro
  iapply (rawI_owner_intro (GF := GF) (C := C') (P := P) (σ := σ') rfl h)
  isplitl []; iexact HL
  isplitl [HK]; iexact HK
  iexact HC

theorem rawI_editQ : openable a.atom ∗ rawI (.life (.edit C P) a σ') ℓ ⊢@{T}
    upd iprop(∃ l, GuardR l C ℓ ∗ HoleQ l ℓ iprop(∀ C', GuardR l C' ℓ -∗ upd (rawI (.life (.edit C' P) a σ') ℓ))) := by
  by_cases h : ∃ L, σ' = .none L
  · obtain ⟨L, rfl⟩ := h
    iintro HR
    ihave HD := deref_raw (GF := GF) (a := a) (C := C) (P := P) (L := L) (ℓ := ℓ) $$ HR
    imod HD with ⟨%l, HH, HO⟩
    imodintro
    iexists l
    isplitl [HO]; iexact HO
    iapply (holeQ_intro (a := a) (C := C) (P := P) (L := L) (ℓ := ℓ) (l := l) (R := iprop(emp)) noBusy_affine)
    isplitl [HH]; iexact HH
    isplitl []; iempintro
    imodintro
    iintro ⟨HH, -⟩ %C' HO'
    iapply (reref_raw (GF := GF) (C' := C') (a := a) (C := C) (P := P) (L := L) (ℓ := ℓ) (l := l))
    isplitl [HH] <;> iassumption
  · exact ownerR_openQ (fun L e => h ⟨L, e⟩)

theorem own_owner_openQ_none [IslandsFin GF (LCode Loc K B) interpI] : openable a.atom ∗ ownI (.life (.edit C P) a (.life .none b U)) ℓ ⊢@{T}
    upd iprop(∃ l, ownG l C ℓ ∗ HoleQ l ℓ iprop(∀ C', ownG l C' ℓ -∗
      upd (ownI (.life (.edit C' P) a (.life .none b U)) ℓ))) := by
  iintro ⟨#Ha, HO⟩
  imod own_dnfW (GF := GF) (τ := .life (.edit C P) a (.life .none b U)) (ℓ := ℓ) $$ HO
    with ⟨%σ, %r, %Zs, %Ds, %⟨hp, hv, hu, d, hD, hn⟩, #HDs, HE, #Hle, #HW, HR⟩
  ihave Hi := leF_owner_whnf_open (GF := GF) (σ := r) (C := C) (P := P) (U := U) (a := a) (b := b) (ℓ := ℓ) $$ []
  · isplitl []; iexact Ha; isplitl [] <;> iassumption
  icases Hi with (HV | ⟨%C₁, %P₁, %a₁, %σ₁, %e, #Ha₁, #HC, #HT, HL⟩)
  · iexfalso; icases HV with %hv'
    exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode Loc K B)) hD hp hn hu hv') hv
  subst e
  ihave #Hal₁ := (Timed.openable_alive (a := a₁.atom) : _ ⊢@{T} _) $$ Ha₁
  ihave %ha₁ := alive_not_mem (GF := GF) (Loc := Loc) (K := K) (B := B) (a := a₁.atom) (Ds := Ds) $$ [Hal₁ HDs]
  · isplitl []; iexact Hal₁; iexact HDs
  obtain ⟨C₀, rfl, hC⟩ := ResCore.ResLaws.edit_dnf hD hp hn hu ha₁
  ihave HD := rawI_editQ (GF := GF) (a := a₁) (C := C₀) (P := P₁) (σ' := σ₁) (ℓ := ℓ) $$ [HR]
  · isplitl []; iexact Ha₁; iexact HR
  imod HD with ⟨%l, HO₁, HB⟩
  iclear HW
  imodintro
  iexists l
  isplitl [HO₁ HE]
  · unfold ownG; iexists C₀; isplitl [HE]
    · unfold SatF
      iexists ((C₁, ℓ) : LCode Loc K B), Zs, Ds
      isplit; ipureintro; exact hC
      isplitl [HE]; iexact HE; iexact HC
    · iexact HO₁
  iapply (holeQ_wrap (l := l) (ℓ := ℓ) (R := iprop(∀ C'', leF (.life (.edit C'' P₁) a₁ σ₁, ℓ)
    (.life (.edit C'' P) a (.life .none b U), ℓ))) (noBusy_forall C fun _ => noBusy_affine))
  isplitl [HB]; iexact HB
  isplitl [HL]; iexact HL
  imodintro
  iintro ⟨HB, HL⟩ %C' HC'
  ihave ⟨%σ₂, HS₂, HR₂⟩ := ownG_unfold (GF := GF) (τ := C') (ℓ := ℓ) (l := l) $$ HC'
  ihave HK := HB $$ %σ₂ HR₂
  imod HK
  imodintro
  unfold ownI
  iexists .life (.edit σ₂ P₁) a₁ σ₁
  isplitl [HL HS₂]
  · iapply (satF_mono (GF := GF) (c := ((Share.life (.edit σ₂ P₁) a₁ σ₁, ℓ) : LCode Loc K B))
      (p := (.life (.edit C' P₁) a₁ σ₁, ℓ)))
    isplitl [HS₂]
    · iapply (satF_edit_content (GF := GF) (σ := σ₂) (C := C') (P := P₁) (a := a₁) (τ := σ₁) (ℓ := ℓ)); iexact HS₂
    · iapply HL
  · iexact HK

private theorem ownG_dest {l : ℚ} {τ : Share CAtom K B} :
    ownG l τ ℓ ⊢@{T} ∃ σ, SatF (σ, ℓ) (τ, ℓ) ∗ SeatR l σ ℓ := by
  unfold ownG GuardR GuardC
  exact exists_mono fun _ => sep_mono_right and_elim_r

private theorem ownG_mk {l : ℚ} {σ τ : Share CAtom K B} :
    SatF (σ, ℓ) (τ, ℓ) ∗ SeatR l σ ℓ ⊢@{T} ownG l τ ℓ := by
  iintro ⟨Hs, HS⟩
  ihave ⟨%hcl, HS⟩ := rawI_seated_celled (GF := GF) (σ := σ) (ℓ := ℓ) (l := l) (ℓ' := ℓ) $$ HS
  unfold ownG
  iexists σ
  unfold GuardR GuardC
  isplitl [Hs]; iexact Hs
  isplit; ipureintro; exact ⟨hcl, rfl⟩; iexact HS

/-- A live seated owner opened: the hole is at the level of the owner's island, strictly above the seat's level
    (the continuation's claim, the seat's evidence, is between them); its way back is quiet at that level. -/
theorem seatR_owner_openQ {l₀ : ℚ} (h : ∀ L, σ' ≠ .none L) : openable a.atom ∗ SeatR l₀ (.life (.edit C P) a σ') ℓ ⊢@{T}
    upd iprop(∃ l, ⌜l₀ < l⌝ ∧ (GuardR l C ℓ ∗ HoleQ l ℓ iprop(∀ C',
      GuardR l C' ℓ -∗ upd (SeatR l₀ (.life (.edit C' P) a σ') ℓ)))) := by
  iintro ⟨#Ha, HS⟩
  ihave #Hal := (Timed.openable_alive (a := a.atom) : _ ⊢@{T} _) $$ Ha
  ihave ⟨⟨#HL, #HG, HK⟩, HS⟩ := seatR_owner_dec' (GF := GF) (l := l₀) (C := C) (P := P) (σ' := σ')
    (a := a) (ℓ := ℓ) h $$ HS
  ihave ⟨%U, %t, %lt, %ls, %⟨e, hlt, hl0⟩, HC, #Hab, #HLU, #Ht, #Hs⟩ := seatK_live (GF := GF) (l := l₀)
    (a := a.atom) (s := a) (P := P) (σ := σ') (ℓ := ℓ) $$ [HS]
  · isplitl []; iexact Hal; iexact HS
  subst e
  imod IslandsO.own_unmark (interp := interpI) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) $$ [HK] with HK
  · isplitl []; iexact Hal; iexact HK
  ihave HD := deref_rawS (GF := GF) (a := a) (C := C) (P := P) (L := (Share.life .none t U).layout) (ℓ := ℓ)
    (l := ls) $$ [HK]
  · isplitl []; iexact Ha; iframe HL HK Hs
  imod HD with ⟨HH, HO⟩
  imodintro
  iexists ls
  isplit; ipureintro; linarith
  isplitl [HO]; iexact HO
  iapply (holeQ_intro (R := IslandsI.Claim t (U, ℓ)) noBusy_claim)
  isplitl [HH]; iexact HH
  isplitl [HC]; iexact HC
  imodintro
  iintro ⟨HH, HC⟩ %C' HO'
  ihave HK := reref_rawS (GF := GF) (C' := C') (a := a) (C := C) (P := P) (L := (Share.life .none t U).layout) (ℓ := ℓ)
    (l := ls) $$ [HH HO']
  · isplitl [HH] <;> iassumption
  imod HK with ⟨-, HK, -⟩
  imod IslandsOpenTriv.own_mark (interp := interpI) (s := a) (c := (C', ℓ)) (p := (P, ℓ)) $$ [HK] with HK
  · isplitl []; iexact Ha; iexact HK
  imodintro
  iapply (seatR_owner_mk (GF := GF) (l := l₀) (C := C') (P := P) (σ' := .life .none t U) (a := a) (ℓ := ℓ)
    (fun _ e => by cases e))
  isplitr [HC]
  · isplitl []; iexact HL
    isplitl []; iexact HG
    iexact HK
  · iapply (seatK_mk_live (GF := GF) (l := l₀) (a := a.atom) (s := a) (t := t) (P := P) (U := U) (ℓ := ℓ)
      (lt := lt) (ls := ls) ⟨hlt, hl0⟩)
    iframe HC; iframe Hab HLU Ht Hs

/-- A live two-phase owner, opened under any guard `g`: its content comes out guarded at the level
    `l` of its island, strictly above `g`; the way back is quiet at `l`. -/
theorem own_owner_openQ [IslandsFin GF (LCode Loc K B) interpI] {g : Option ℚ} : openable a.atom ∗ ownO g (.life (.edit C P) a (.life .none b U)) ℓ ⊢@{T}
    upd iprop(∃ l, ⌜∀ l₀, g = some l₀ → l₀ < l⌝ ∧ (ownG l C ℓ ∗ HoleQ l ℓ iprop(∀ C',
      ownG l C' ℓ -∗ upd (ownO g (.life (.edit C' P) a (.life .none b U)) ℓ)))) := by
  cases g with
  | none =>
    rw [ownO_none]
    exact own_owner_openQ_none.trans (IslandsG.upd_mono (interp := interpI) (exists_mono fun _ =>
      and_intro (pure_intro fun _ h => nomatch h) .rfl))
  | some l₀ =>
    simp only [ownO_some]
    iintro ⟨#Ha, HO⟩
    ihave ⟨%σ, Hs, HS⟩ := ownG_dest (GF := GF) (ℓ := ℓ) (l := l₀) (τ := .life (.edit C P) a (.life .none b U)) $$ HO
    imod own_dnfSW (GF := GF) (σ := σ) (τ := .life (.edit C P) a (.life .none b U)) (ℓ := ℓ) (l := l₀) $$ [Hs HS]
      with ⟨%σ₀, %r, %Zs, %Ds, %⟨hp, hv, hu, d, hD, hn⟩, #HDs, HE, #Hle, #HW, HS⟩
    · isplitl [Hs]; iexact Hs; iexact HS
    ihave Hi := leF_owner_whnf_open (GF := GF) (σ := r) (C := C) (P := P) (U := U) (a := a) (b := b) (ℓ := ℓ) $$ []
    · isplitl []; iexact Ha; isplitl [] <;> iassumption
    icases Hi with (HV | ⟨%C₁, %P₁, %a₁, %σ₁, %e, #Ha₁, #HC, #HT, HL⟩)
    · iexfalso; icases HV with %hv'
      exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode Loc K B)) hD hp hn hu hv') hv
    subst e
    ihave #Hal₁ := (Timed.openable_alive (a := a₁.atom) : _ ⊢@{T} _) $$ Ha₁
    ihave %ha₁ := alive_not_mem (GF := GF) (Loc := Loc) (K := K) (B := B) (a := a₁.atom) (Ds := Ds) $$ [Hal₁ HDs]
    · isplitl []; iexact Hal₁; iexact HDs
    obtain ⟨C₀, rfl, hC⟩ := ResCore.ResLaws.edit_dnf hD hp hn hu ha₁
    by_cases hn' : ∃ L, σ₁ = .none L
    · obtain ⟨L, rfl⟩ := hn'
      ihave %f := ((seatR_keyOnly_false (GF := GF) (l := l₀) (C := C₀) (P := P₁) (a := a₁) (L := L) (ℓ := ℓ)).trans
        false_elim : _ ⊢@{T} ⌜False⌝) $$ HS
      exact f.elim
    have hnn : ∀ L, σ₁ ≠ .none L := fun L e => hn' ⟨L, e⟩
    imod seatR_owner_openQ (GF := GF) (l₀ := l₀) (a := a₁) (C := C₀) (P := P₁) (σ' := σ₁) (ℓ := ℓ) hnn $$ [HS]
      with ⟨%l, %hl, HO₁, HB⟩
    · isplitl []; iexact Ha₁; iexact HS
    imodintro
    iexists l
    isplit
    · ipureintro; intro l₂ e₂; cases e₂; exact hl
    isplitl [HO₁ HE]
    · unfold ownG; iexists C₀; isplitl [HE]
      · unfold SatF
        iexists ((C₁, ℓ) : LCode Loc K B), Zs, Ds
        isplit; ipureintro; exact hC
        isplitl [HE]; iexact HE; iexact HC
      · iexact HO₁
    iapply (holeQ_wrap (l := l) (ℓ := ℓ) (R := iprop(∀ C'', leF (.life (.edit C'' P₁) a₁ σ₁, ℓ)
      (.life (.edit C'' P) a (.life .none b U), ℓ))) (noBusy_forall C fun _ => noBusy_affine))
    isplitl [HB]; iexact HB
    isplitl [HL]; iexact HL
    imodintro
    iintro ⟨HB, HL⟩ %C' HC'
    ihave ⟨%σ₂, HS₂, HR₂⟩ := ownG_unfold (GF := GF) (τ := C') (ℓ := ℓ) (l := l) $$ HC'
    ihave HK := HB $$ %σ₂ HR₂
    imod HK
    imodintro
    iapply (ownG_mk (GF := GF) (ℓ := ℓ) (l := l₀) (σ := .life (.edit σ₂ P₁) a₁ σ₁) (τ := .life (.edit C' P) a (.life .none b U)))
    isplitl [HL HS₂]
    · iapply (satF_mono (GF := GF) (c := ((Share.life (.edit σ₂ P₁) a₁ σ₁, ℓ) : LCode Loc K B))
        (p := (.life (.edit C' P₁) a₁ σ₁, ℓ)))
      isplitl [HS₂]
      · iapply (satF_edit_content (GF := GF) (σ := σ₂) (C := C') (P := P₁) (a := a₁) (τ := σ₁) (ℓ := ℓ)); iexact HS₂
      · iapply HL
    iexact HK

end BorrowCheck.BL.RawI
