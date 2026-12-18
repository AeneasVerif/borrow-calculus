module

public import BorrowCheck.BL.Sem.RawI
public import BorrowCheck.BL.Sem.SeatLoc
public import BorrowCheck.BL.Sem.ShowCollectLoc
public import BorrowCheck.BL.Logic.IslandsDerived
public import BorrowCheck.BL.Sem.SettledLoc

@[expose] public noncomputable section

/-! L4: the typed layer, each lemma a short proof from the registry interface (L2) and the order lifted in
    `Sem/CodeLoc`. No world, no slot arithmetic, no model lemma. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

variable {σ τ τ' υ C C' P : Share CAtom K B} {a : CAtom} {ℓ : Loc} {b : B} {L : Layout B}

/-- The hole left by opening the borrow at `a` of the place `ℓ`, with the island's level. -/
def HoleB (a : CAtom) (C P : Share CAtom K B) (L : Layout B) (ℓ : Loc) (l : ℚ) : T :=
  iprop(liftI (Mem.laid ℓ L) ∗ IslandsI.Hole a (.key .edit (C, ℓ) (P, ℓ)) ∗ liftI (IslandsTok.LvlR a l (P, ℓ)))

/-- The content `σ` at `ℓ`, guarded at the level `l`: celled, with a cell at `ℓ` or an evidence end of higher level. -/
def GuardR (l : ℚ) (σ : Share CAtom K B) (ℓ : Loc) : T := GuardC l ℓ (σ, ℓ) (rawI σ ℓ)

/-- A place of type `τ` guarded at the level `l`. -/
def ownG (l : ℚ) (τ : Share CAtom K B) (ℓ : Loc) : T := iprop(∃ σ, SatF (σ, ℓ) (τ, ℓ) ∗ GuardR l σ ℓ)

theorem cellHead_celled {ℓ : Loc} (σ : Share CAtom K B) (h : CellHead σ) :
    celledL (σ, ℓ) := by
  cases h <;> exact ⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩

/-- A content with a cell at its head is guarded at every level. -/
theorem guardR_cell {l : ℚ} (h : CellHead σ) : rawI σ ℓ ⊢@{T} GuardR l σ ℓ := by
  unfold GuardR GuardC SeatedC
  iintro HR
  isplit
  · ipureintro; exact ⟨cellHead_celled σ h, rfl⟩
  · ileft; isplit
    · ipureintro; exact ⟨rfl, h⟩
    · iexact HR

/-- A seated raw content is celled: `none` and a hollow reader hold no end and have no cell. -/
theorem rawI_seated_celled {l : ℚ} {ℓ' : Loc} :
    SeatedC l ℓ' (σ, ℓ) (rawI σ ℓ) ⊢@{T} ⌜celledL (σ, ℓ)⌝ ∧ SeatedC l ℓ' (σ, ℓ) (rawI σ ℓ) := by
  by_cases hc : celledL (σ, ℓ)
  · exact and_intro (pure_intro hc) .rfl
  have hσ : (∃ L, σ = .none L) ∨ ∃ ρ a L, σ = .life (.read ρ) a (.none L) := by
    by_contra hn
    push Not at hn
    exact hc ⟨fun L h => hn.1 L h, fun ρ a L h => hn.2 ρ a L h⟩
  have hnc : ¬ CellHead σ := by
    rintro h; rcases hσ with ⟨L, rfl⟩ | ⟨ρ, a, L, rfl⟩ <;> cases h
  have haf : ∀ e, (holdsE (C := LCode Loc K B) e (rawI σ ℓ) : T) ⊢ iprop(False) := fun e => by
    rcases hσ with ⟨L, rfl⟩ | ⟨ρ, a, L, rfl⟩
    · rw [rawI_none]; exact holdsE_affine
    · rw [rawI_read]; exact holdsE_affine
  unfold SeatedC
  iintro (⟨%h, HP⟩ | ⟨%e, %l', %p', -, HE, HL⟩)
  · exact absurd h.2 hnc
  · iexfalso; iapply (haf e); iexact HE

/-- Subtyping moves nothing. -/
theorem sub : leF (τ, ℓ) (τ', ℓ) ∗ ownI τ ℓ ⊢@{T} ownI τ' ℓ := by
  unfold ownI
  iintro ⟨#Hτ, %σ, Hσ, HR⟩
  iexists σ
  isplitl [Hσ]
  · iapply (satF_mono (GF := GF) (c := (σ, ℓ)) (p := (τ, ℓ)) (q := (τ', ℓ))); isplitl [Hσ] <;> iassumption
  · iexact HR

theorem ownI_of_rawI : rawI σ ℓ ⊢@{T} ownI σ ℓ := by
  unfold ownI
  iintro HR
  iexists σ
  isplitl []
  · iapply (leF_satF (GF := GF) (c := (σ, ℓ)) (p := (σ, ℓ)))
    iapply (leF_refl (GF := GF) (c := (σ, ℓ))); iempintro
  · iexact HR

theorem guardR_rawI {l : ℚ} : GuardR l σ ℓ ⊢@{T} rawI σ ℓ :=
  and_elim_r.trans seatedC_elim

theorem ownG_unfold {l : ℚ} : ownG l τ ℓ ⊢@{T} ∃ σ, SatF (σ, ℓ) (τ, ℓ) ∗ GuardR l σ ℓ := .rfl

theorem ownG_ownI {l : ℚ} : ownG l τ ℓ ⊢@{T} ownI τ ℓ :=
  exists_mono fun _ => sep_mono_right guardR_rawI

/-- Open a borrow: its content comes out of the island at its code, seated at the island's level; a hole stays. -/
theorem deref_raw [IslandsOpenTriv GF (LCode Loc K B) interpI] :
    openable a.atom ∗ rawI (.life (.edit C P) a (.none L)) ℓ ⊢@{T}
    upd iprop(∃ l, HoleB a C P L ℓ l ∗ GuardR l C ℓ) := by
  rw [rawI_edit]; unfold HoleB GuardR GuardC
  iintro ⟨#Ha, #HL, HK⟩
  ihave HKl := IslandsG.key_lvl (interp := interpI) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) $$ HK
  imod HKl with ⟨HK, %l, #Hl⟩
  ihave HT := IslandsOpenTriv.take (interp := interpI) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) (l := l) $$ [HK]
  · isplitl []; iexact Ha
    isplitl [HK]; iexact HK; iexact Hl
  imod HT with ⟨HI, HH⟩
  ihave ⟨%hc, HI⟩ := rawI_seated_celled (GF := GF) (σ := C) (ℓ := ℓ) (l := l) (ℓ' := ℓ) $$ HI
  imodintro
  iexists l
  isplitl [HH]
  · iframe HL; iframe HH; iexact Hl
  · isplit
    · ipureintro; exact ⟨hc, rfl⟩
    · iexact HI

/-- Close a borrow with a content guarded at the island's level, registered at its own code. -/
theorem reref_raw {l : ℚ} : HoleB a C P L ℓ l ∗ GuardR l C' ℓ ⊢@{T}
    upd (rawI (.life (.edit C' P) a (.none L)) ℓ) := by
  rw [rawI_edit]; unfold HoleB GuardR
  iintro ⟨⟨#HL, HH, #Hl⟩, HI⟩
  ihave HE : GuardC l ℓ (C', ℓ) (interpI (C', ℓ)) $$ [HI]
  · iexact HI
  ihave HK := IslandsG.put (s := a) (c := (C, ℓ)) (p := (P, ℓ)) (c' := (C', ℓ)) (l := l) $$ [HH HE]
  · isplitl [HH]; iexact HH
    isplitl []; iexact Hl
    iexact HE
  imod HK
  imodintro
  iframe HL; iexact HK

theorem lvlR_agreeT {interp' : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp'] {s : SlotL} {l l' : ℚ}
    {p p' : LCode Loc K B} :
    liftI (IslandsTok.LvlR s l p) ∗ liftI (IslandsTok.LvlR s l' p') ⊢@{T} ⌜l = l' ∧ p = p'⌝ :=
  liftI_sep.2.trans ((liftI_mono (IslandsG.lvl_agree (interp := interp'))).trans
    fun _ _ => and_elim_r)

/-- A guarded content is guarded strictly above its level. -/
theorem guardR_raise {l : ℚ} : GuardR l σ ℓ ⊢@{T} ∃ l₁, ⌜l < l₁⌝ ∧ GuardR l₁ σ ℓ := by
  unfold GuardR GuardC
  iintro ⟨%hc, HI⟩
  ihave ⟨%l₁, %hl, HI⟩ := seatedC_raise (GF := GF) (C := LCode Loc K B) (P := rawI σ ℓ) (l := l) (x := ℓ)
    (c := (σ, ℓ)) $$ HI
  iexists l₁; isplit; ipureintro; exact hl
  isplit; ipureintro; exact hc; iexact HI

/-- Lend a content guarded at `l` at exactly the level `l`. -/
theorem lend_rawAt [IslandsOpenTriv GF (LCode Loc K B) interpI] {a : Atom} {l : ℚ} :
    openable a ∗ GuardR l C ℓ ⊢@{T}
      upd iprop(∃ s, ⌜s.atom = a⌝ ∧ (IslandsI.Key s KMode.edit (C, ℓ) (P, ℓ) ∗ IslandsI.Claim s (P, ℓ) ∗
        liftI (IslandsTok.LvlR s l (P, ℓ)))) := by
  unfold GuardR
  iintro ⟨#Ha, HI⟩
  ihave HE : GuardC l ℓ (C, ℓ) (interpI (C, ℓ)) $$ [HI]
  · iexact HI
  iapply (IslandsOpenTriv.lend (interp := interpI) (a := a) (c := (C, ℓ)) (P, ℓ) (l := l))
  isplitl []; iexact Ha; iexact HE

/-- `deref_raw` at a known slot and level. -/
theorem deref_rawS [IslandsOpenTriv GF (LCode Loc K B) interpI] {l : ℚ} :
    openable a.atom ∗ liftI (Mem.laid ℓ L) ∗ IslandsI.Key a KMode.edit (C, ℓ) (P, ℓ) ∗ liftI (IslandsTok.LvlR a l (P, ℓ)) ⊢@{T}
      upd iprop(HoleB a C P L ℓ l ∗ GuardR l C ℓ) := by
  unfold HoleB GuardR GuardC
  iintro ⟨#Ha, #HL, HK, #Hl⟩
  ihave HT := IslandsOpenTriv.take (interp := interpI) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) (l := l) $$ [HK]
  · isplitl []; iexact Ha
    isplitl [HK]; iexact HK; iexact Hl
  imod HT with ⟨HI, HH⟩
  ihave ⟨%hc, HI⟩ := rawI_seated_celled (GF := GF) (σ := C) (ℓ := ℓ) (l := l) (ℓ' := ℓ) $$ HI
  imodintro
  isplitl [HH]
  · iframe HL; iframe HH; iexact Hl
  · isplit
    · ipureintro; exact ⟨hc, rfl⟩
    · iexact HI

/-- `reref_raw` exposing the slot and its level. -/
theorem reref_rawS {l : ℚ} : HoleB a C P L ℓ l ∗ GuardR l C' ℓ ⊢@{T}
    upd iprop(liftI (Mem.laid ℓ L) ∗ IslandsI.Key a KMode.edit (C', ℓ) (P, ℓ) ∗ liftI (IslandsTok.LvlR a l (P, ℓ))) := by
  unfold HoleB GuardR
  iintro ⟨⟨#HL, HH, #Hl⟩, HI⟩
  ihave HE : GuardC l ℓ (C', ℓ) (interpI (C', ℓ)) $$ [HI]
  · iexact HI
  ihave HK := IslandsG.put (s := a) (c := (C, ℓ)) (p := (P, ℓ)) (c' := (C', ℓ)) (l := l) $$ [HH HE]
  · isplitl [HH]; iexact HH
    isplitl []; iexact Hl
    iexact HE
  imod HK
  imodintro
  iframe HL; iframe HK; iexact Hl

/-- Close a borrow with ANY content guarded at the island's level below a type: the pointee of a reference. -/
theorem rerefP {l : ℚ} : HoleB a C P L ℓ l ∗ ownG l C' ℓ ⊢@{T}
    upd (ownP true (.life (.edit C' P) a (.none L)) ℓ) := by
  unfold ownG ownP
  iintro ⟨HH, %σ₀, HF, HI⟩
  ihave HK := reref_raw (GF := GF) (C' := σ₀) (a := a) (C := C) (P := P) (L := L) (ℓ := ℓ) (l := l) $$ [HH HI]
  · isplitl [HH] <;> iassumption
  imod HK
  imodintro
  iexists .life (.edit σ₀ P) a (.none L)
  isplit; ipureintro; exact fun _ => rfl
  isplitl [HF]
  · iapply (satF_map (GF := GF) (c := (σ₀, ℓ)) (fun r => (.life (.edit r P) a (.none L), ℓ))
      (fun _ _ _ h => ResCore.ResLaws.con_edit h) (fun r => leF_edit (σ := r) (C := C') (P := P) (a := a) (L := L)))
    iexact HF
  · iexact HK

/-- Borrow a place made as `C` at a live atom, for any settled promise, its content guarded at the level `l`: the place
    keeps the claim, guarded at `l` (the new island is above `l`), the borrower gets the key at `C`. -/
theorem loan_holdsE (hP : P.layout = L) :
    liftI (Mem.laid ℓ L) ∗ IslandsI.Claim a (P, ℓ) ⊢@{T} holdsE (.claim a (P, ℓ)) (rawI (.life .none a P) ℓ) := by
  refine (sep_mono_right tokT_holdsE).trans (holdsE_frame.trans (holdsE_mono ?_))
  rw [rawI_loan, hP]; exact .rfl

theorem borrow_raw [IslandsOpenTriv GF (LCode Loc K B) interpI] {a : Atom} {l : ℚ} (hP : P.layout = L) :
    liftI (Mem.laid ℓ L) ∗ openable a ∗ GuardR l C ℓ ⊢@{T}
      upd iprop(∃ s : CAtom, ⌜s.atom = a⌝ ∧
        (GuardR l (.life .none s P) ℓ ∗ rawI (.life (.edit C P) s (.none L)) ℓ)) := by
  unfold GuardR GuardC
  iintro ⟨#HLd, #Ha, %hc, HI⟩
  ihave ⟨%l₁, %hl, HI⟩ := seatedC_raise (GF := GF) (C := LCode Loc K B) (P := rawI C ℓ) (l := l) (x := ℓ)
    (c := (C, ℓ)) $$ HI
  ihave HE : GuardC l₁ ℓ (C, ℓ) (interpI (C, ℓ)) $$ [HI]
  · unfold GuardC; isplit; ipureintro; exact hc.1 |> fun h => ⟨h, rfl⟩; iexact HI
  ihave HL := IslandsOpenTriv.lend (interp := interpI) (a := a) (c := (C, ℓ)) (P, ℓ) (l := l₁) $$ [HE]
  · isplitl []; iexact Ha
    iexact HE
  imod HL with ⟨%s, %hs, HK, HCl, #Hl⟩
  imodintro
  iexists s; isplit; ipureintro; exact hs
  isplitl [HCl]
  · unfold SeatedC
    isplit
    · ipureintro; exact ⟨⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩, rfl⟩
    iright
    iexists (.claim s (P, ℓ) : EndL Loc K B), l₁, (P, ℓ)
    isplit
    · ipureintro; exact ⟨HeadL.claim, rfl, hl⟩
    isplitl [HCl]
    · iapply (loan_holdsE (GF := GF) hP); isplitl []; iexact HLd; iexact HCl
    · iapply (show (liftI (IslandsTok.LvlR s l₁ (P, ℓ)) : T) ⊢
        liftI (IslandsTok.LvlR ((.claim s ((P, ℓ) : LCode Loc K B) : EndL Loc K B)).slot l₁ (P, ℓ)) from .rfl)
      iexact Hl
  · rw [rawI_edit]; iframe HLd; iexact HK

/-- Borrow a place at a live atom, for any settled promise: the borrower's key is at the witness's code, below
    `C`. -/
theorem borrowP [IslandsOpenTriv GF (LCode Loc K B) interpI] {l : ℚ} (hP : P.layout = L) :
    liftI (Mem.laid ℓ L) ∗ openable a.atom ∗ ownG l C ℓ ⊢@{T}
      upd iprop(ownG l (.life .none a P) ℓ ∗ ownP true (.life (.edit C P) a (.none L)) ℓ) := by
  unfold ownG ownP
  iintro ⟨#HLd, #Ha, %σ₀, HF, HI⟩
  ihave HB := borrow_raw (GF := GF) (C := σ₀) (P := P) (a := a.atom) (ℓ := ℓ) (l := l) hP $$ [HI]
  · isplitl []; iexact HLd
    isplitl []; iexact Ha
    iexact HI
  imod HB with ⟨%s, %hs, HCl, HK⟩
  imodintro
  isplitl [HCl]
  · iexists .life .none s P
    isplitl []
    · iapply (leF_satF (GF := GF) (c := ((Share.life .none s P, ℓ) : LCode Loc K B))
        (p := ((Share.life .none a P, ℓ) : LCode Loc K B)))
      iapply (leF_loan_at (GF := GF) (σ := P) (P := P) (ℓ := ℓ) hs)
      iapply (leF_refl (GF := GF) (c := ((P, ℓ) : LCode Loc K B))); iempintro
    · iexact HCl
  · iexists .life (.edit σ₀ P) s (.none L)
    isplit; ipureintro; exact fun _ => rfl
    isplitl [HF]
    · iapply (satF_map (GF := GF) (c := (σ₀, ℓ)) (fun r => (.life (.edit r P) s (.none L), ℓ))
        (fun _ _ _ h => ResCore.ResLaws.con_edit h) (fun r => leF_edit_at (σ := r) (C := C) (P := P) (L := L) hs))
      iexact HF
    · iexact HK

section Persist
attribute [local instance] IslandsG.fin_persistent

instance evFin_persistentT {Zs : LogL Loc K B} :
    Persistent (evFin (GF := GF) Zs : T) := by unfold evFin; infer_instance

instance evLog_persistentT {Zs : LogL Loc K B} {Ds : List Atom} :
    Persistent (evLog (GF := GF) Zs Ds : T) := by unfold evLog evFin; infer_instance

instance evLog_affineT {Zs : LogL Loc K B} {Ds : List Atom} :
    Affine (evLog (GF := GF) Zs Ds : T) := by unfold evLog evFin; infer_instance

instance satF_affineT {c p : LCode Loc K B} : Affine (SatF (GF := GF) c p : T) := by
  unfold SatF evLog; infer_instance

instance satF_persistentT {c p : LCode Loc K B} : Persistent (SatF (GF := GF) c p : T) := by
  unfold SatF evLog; infer_instance

end Persist

/-- A place is ready for `kill A` through the log of its unfolding when its type settles once `A` is dead (C26). -/
theorem ready_ownX (A : Finset Atom) :
    settledAfter A (τ, ℓ) ∗ ownI τ ℓ ⊢@{T} ∃ Zs, evFin Zs ∗ readyX A Zs (ownI τ ℓ) := by
  iintro ⟨#HA, %σ, #HS, HR⟩
  ihave ⟨%Zs, #HZ, HX⟩ := satF_settledOnX (GF := GF) A (c := ((σ, ℓ) : LCode Loc K B)) (p := (τ, ℓ)) $$ [HA HS]
  · isplitl []; iexact HA; iexact HS
  ihave HX := interp_readyX (interp := interpI) A Zs ((σ, ℓ) : LCode Loc K B) $$ [HX HR]
  · isplitl [HX]; iexact HX; iexact HR
  have hfin : SatF (GF := GF) ((σ, ℓ) : LCode Loc K B) (τ, ℓ) ∗ readyX A Zs (interpI ((σ, ℓ) : LCode Loc K B)) ⊢@{T}
      readyX A Zs (ownI τ ℓ) :=
    (sep_mono_left only_affine).trans <| only_sep.mpr.trans <|
      only_mono (exists_intro (Ψ := fun σ => iprop(SatF (σ, ℓ) (τ, ℓ) ∗ rawI σ ℓ)) σ)
  iexists Zs
  isplitl []; iexact HZ
  iapply hfin
  isplitl []; iexact HS; iexact HX

/-! ## Two benchmark derivations -/

/-! ## Places of a type: head-normal witnesses -/

/-- A borrower over a continuation in which somebody is now: its atom is dead. -/
theorem owner_dead {a : Atom} {σ' : Share CAtom K B} : fullN σ' ∗ ownerGuard a σ' ⊢@{T} †a := by
  unfold ownerGuard
  iintro ⟨#Hs, #HG⟩
  icases HG with (#Hd | ⟨%b', %U, %e, #Hab⟩)
  · iexact Hd
  subst e
  iapply (Timed.incl_dead (a := a) (b := b'.atom) : _ ⊢@{T} _)
  isplitl []; iexact Hab
  iapply (fullN_loan (GF := GF) (Loc := Loc) (b' := b') (U := U)); iexact Hs

/-- A live borrower over a continuation: nobody is in the continuation now. -/
theorem owner_vacant {a : Atom} {σ' : Share CAtom K B} : alive a ∗ ownerGuard a σ' ⊢@{T} vacantN σ' := by
  iintro ⟨#Ha, #HG⟩
  ihave Hfv := full_or_vacant (GF := GF) (Loc := Loc) (σ := σ') $$ []
  · iempintro
  icases Hfv with (#Hs | #Hv)
  · ihave #Hd := owner_dead (GF := GF) (Loc := Loc) (a := a) (σ' := σ') $$ []
    · isplitl []; iexact Hs; iexact HG
    ihave %f := ((Timed.dead_alive (a := a)).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ [Hd Ha]
    · isplitl []; iexact Hd; iexact Ha
    exact f.elim
  · iexact Hv

/-- A dead owner's key is dropped: `own_inert` gives the certificate. -/
theorem owner_drop_dead {s : SlotL} {C P : Share CAtom K B} :
    †s.atom ∗ IslandsI.KeyO s (C, ℓ) (P, ℓ) ⊢@{T} upd emp :=
  (own_inertX (interp := interpI)).trans (upd_bind dropX)

/-- A live borrower over a continuation is a borrower over `none` (its key with the island's level) with the frame to
    put back a content below under a key of the same level. -/
theorem rawI_edit_split [IslandsOpenTriv GF (LCode Loc K B) interpI] {σ₁ : Share CAtom K B} (hl : σ₁.layout = L) :
    openable a.atom ∗ rawI (.life (.edit C P) a σ₁) ℓ ⊢@{T}
    upd iprop(∃ l : ℚ, (liftI (Mem.laid ℓ L) ∗ IslandsI.Key a KMode.edit (C, ℓ) (P, ℓ) ∗
      liftI (IslandsTok.LvlR a l (P, ℓ))) ∗
      (∀ C', liftI (Mem.laid ℓ L) -∗
        IslandsI.Key a KMode.edit (C', ℓ) (P, ℓ) -∗ liftI (IslandsTok.LvlR a l (P, ℓ)) -∗
          upd (rawI (.life (.edit C' P) a σ₁) ℓ))) := by
  by_cases h : ∃ L', σ₁ = .none L'
  · obtain ⟨L', rfl⟩ := h
    simp only [Share.layout_none] at hl; subst hl
    rw [rawI_edit]
    iintro ⟨-, #HL, HK⟩
    imod IslandsG.key_lvl (interp := interpI) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) $$ HK with ⟨HK, %l, #Hl⟩
    imodintro
    iexists l
    isplitl [HK]; iframe HL HK Hl
    iintro %C' #HL' HK' -
    imodintro
    rw [rawI_edit]
    iframe HL' HK'
  have hn : ∀ L', σ₁ ≠ .none L' := fun L' e => h ⟨L', e⟩
  rw [rawI_owner hn]
  iintro ⟨#Ha, #HL, HK, HO⟩
  ihave #Hal := (Timed.openable_alive (a := a.atom) : _ ⊢@{T} _) $$ Ha
  imod IslandsO.own_unmark (interp := interpI) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) $$ [HK] with HK
  · isplitl []; iexact Hal; iexact HK
  imod IslandsG.key_lvl (interp := interpI) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) $$ HK with ⟨HK, %l, #Hl⟩
  imodintro
  iexists l
  isplitl [HK]
  · isplitl []; rw [← hl]; iexact HL
    iframe HK Hl
  iintro %C' - HK' -
  imod IslandsOpenTriv.own_mark (interp := interpI) (s := a) (c := (C', ℓ)) (p := (P, ℓ)) $$ [HK'] with HK'
  · isplitl []; iexact Ha; iexact HK'
  imodintro
  iapply (rawI_owner_intro (GF := GF) (C := C') (P := P) (σ := σ₁) rfl hn)
  isplitl []; iexact HL
  isplitl [HK']; iexact HK'
  iexact HO

/-- A live borrower over a funded continuation is a borrower over `none`: the continuation of a live two-phase owner
    is a loan whose claim is dropped. -/
theorem rawI_shed {σ₁ : Share CAtom K B} (hl : σ₁.layout = L) :
    alive a.atom ∗ fundedF (σ₁, ℓ) ∗ rawI (.life (.edit C P) a σ₁) ℓ ⊢@{T}
    upd (rawI (.life (.edit C P) a (.none L)) ℓ) := by
  by_cases h : ∃ L', σ₁ = .none L'
  · obtain ⟨L', rfl⟩ := h
    simp only [Share.layout_none] at hl; subst hl
    iintro ⟨-, -, HR⟩; imodintro; iexact HR
  rw [rawI_owner (fun L' e => h ⟨L', e⟩), rawI_edit]
  iintro ⟨#Ha, #HF, #HL, HK, HO⟩
  ihave ⟨#HG, HR⟩ := ownerK_split (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HO
  unfold ownerGuard
  icases HG with (#Hd | ⟨%b', %U, %e, -⟩)
  · ihave %f := ((Timed.dead_alive (a := a.atom)).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ [Hd Ha]
    · isplitl []; iexact Hd; iexact Ha
    exact f.elim
  subst e
  rw [rawI_loan]
  icases HR with ⟨-, HC⟩
  ihave HX := drop_claimF (interp := interpI) (s := b') (p := (U, ℓ)) $$ [HC]
  · isplitl []
    · iapply (fundedF_loan (GF := GF) (a := b') (τ := U) (ℓ := ℓ)); iexact HF
    · iexact HC
  imod HX
  imod IslandsO.own_unmark (interp := interpI) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) $$ [HK] with HK
  · isplitl []; iexact Ha; iexact HK
  imodintro
  isplitl []; rw [← hl]; iexact HL
  iexact HK

/-! ## Variants -/

/-- The fields of a constructor, at `f 0`, `f 1`, …: made as shares whose unfoldings are below `τs`. -/
def ownsI (τs : List (Share CAtom K B)) (f : Nat → Loc) : T :=
  iprop(∃ σs, ([∗list] i ↦ σ;τ ∈ σs;τs, SatF (σ, f i) (τ, f i)) ∗ rawsI σs f 0)

theorem ownsI_of_le {σs τs : List (Share CAtom K B)} {f : Nat → Loc} :
    leF (.tuple σs, f 0) (.tuple τs, f 0) ∗ rawsI σs f 0 ⊢@{T} ownsI τs f := by
  unfold ownsI
  refine (sep_mono_left ((leF_tuple_fields f).1.trans (BigSepL2.bigSepL2_mono_of_forall leF_satF))).trans ?_
  exact exists_intro (Ψ := fun σs => iprop(([∗list] i ↦ σ;τ ∈ σs;τs, SatF (σ, f i) (τ, f i)) ∗ rawsI σs f 0)) σs

instance ownsI_intoExists {τs : List (Share CAtom K B)} {f : Nat → Loc} :
    Iris.ProofMode.IntoExists (ownsI (GF := GF) τs f)
      fun σs => iprop(([∗list] i ↦ σ;τ ∈ σs;τs, SatF (σ, f i) (τ, f i)) ∗ rawsI σs f 0) := ⟨.rfl⟩

/-- A field of a constructor, with the way back for any type. -/
theorem focus_field {τs : List (Share CAtom K B)} {f : Nat → Loc} {i : Nat} (hi : i < τs.length) :
    ownsI τs f ⊢@{T} ownI τs[i] (f i) ∗ ∀ υ, ownI υ (f i) -∗ ownsI (τs.set i υ) f := by
  unfold ownsI ownI
  iintro ⟨%σs, Ht, HF⟩
  ihave ⟨%hl, Ht⟩ := bigSepL2_len $$ Ht
  have hi' : i < σs.length := hl ▸ hi
  have hs := rawsI_set (GF := GF) (f := f) (k := 0) hi'
  simp only [Nat.zero_add] at hs
  ihave ⟨HY, HB⟩ := hs $$ HF
  ihave ⟨H1, HA⟩ := (BigSepL2.bigSepL2_insert_acc (Φ := fun i σ τ => SatF (GF := GF) ((σ, f i) : LCode Loc K B) (τ, f i))
    (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hi)) $$ Ht
  isplitl [HY H1]
  · iexists σs[i]; isplitl [H1]; iexact H1; iexact HY
  · iintro %υ ⟨%σ', HF', HS⟩
    iexists σs.set i σ'
    isplitl [HA HF']
    · iapply HA; iexact HF'
    · iapply HB; iexact HS

end BorrowCheck.BL.RawI
