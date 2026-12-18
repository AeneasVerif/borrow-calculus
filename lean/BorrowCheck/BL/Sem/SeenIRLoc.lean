module

public import BorrowCheck.BL.Sem.RdrSwitchLoc
public import BorrowCheck.BL.Sem.DnfSeatLoc
public import BorrowCheck.BL.Sem.ReadOrderLoc

@[expose] public noncomputable section

/-! L4, located: `SeenIR`, the twins of `Sem/SeenI.lean`'s laws over the new reader (`complete-proof-final.md` §7,
    XR2′ … XR6′). `zSR` / `ownRR` / `seenR` are the bodies of `zS` / `ownR` / `seenZ`; today's `RdI` is read as
    `RdN := ∃ n, RdI n`; `shrI` is `shrZ`. Each law names the `SeenI` line it twins. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI (LCode LeafI interpI shrD shrZ lerD rawI ownI ownP ownO rawO)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

section Defs

variable [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI]

/-- Today's `RdI`, read in the indexed interface. -/
abbrev RdN : T := iprop(∃ n, IslandsIdxTok.RdI (GF := GF) (interp := interpI) n)

/-- `zS`'s body. -/
def zSR (Bk : T) (u : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc) : T :=
  upd (interp := interpI) iprop(aliveD u ∗ shrD σ u ℓ ∗ RdN ∗ (RdN -∗ upd (interp := interpI) Bk))

/-- `ownR`'s body. -/
def ownRR (Bk : T) (σ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop(∃ (ρ : Share CAtom K B) (g : Option ℚ), lerF ((ρ, ℓ) : LCode Loc K B) (σ, ℓ) ∗ RdN ∗ ownO g ρ ℓ ∗
    (RdN ∗ ownO g ρ ℓ -∗ upd (interp := interpI) Bk))

/-- `seenZ`'s body: the twin of `seenI` (`SeenI:32`). -/
def seenR (Bk : T) (σ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop(ownRR Bk σ ℓ ∨ ∃ u : Finset Atom, zSR Bk u σ ℓ)

end Defs

section Share

variable {σ τ U : Share CAtom K B} {u u' : Finset Atom} {ℓ : Loc} {a b : Atom}

theorem shrD_leR : lerF ((σ, ℓ) : LCode Loc K B) (τ, ℓ) ∗ shrD σ u ℓ ⊢@{T} shrD τ u ℓ := by
  have hl : ∀ r, lerF ((σ, ℓ) : LCode Loc K B) (τ, ℓ) ∗ lerD u r σ ⊢@{T} lerD u r τ := fun r => by
    unfold lerF lerD
    exact fact_sep_fact.trans (fact_mono fun w ⟨h₁, h₂⟩ ha => leR_trans (h₂ ha) h₁.2)
  unfold shrD
  exact sep_exists_left.1.trans (exists_mono fun r => sep_left_comm.1.trans (sep_mono_right (hl r)))

theorem shrD_deadR {π : Access CAtom K B} {m : CAtom} : †m.atom ∗ shrD (.life π m σ) u ℓ ⊢@{T} shrD σ u ℓ := by
  have hl : ∀ r, †m.atom ∗ lerD u r (.life π m σ) ⊢@{T} lerD u r σ := fun r => by
    refine (sep_mono_left (fact_of_stable (ν := fun w => m.atom ∈ w.dead) fun _ _ h ha => h.2 ha)).trans ?_
    unfold lerD
    exact fact_sep_fact.trans (fact_mono fun w ⟨hm, h⟩ ha =>
      leR_trans (h ha) (life_dead_leR (IslandsReal.dead_iff.mpr hm)))
  unfold shrD
  exact sep_exists_left.1.trans (exists_mono fun r => sep_left_comm.1.trans (sep_mono_right (hl r)))

theorem shrD_showR {m : CAtom} : shrD (.life .show m σ) u ℓ ⊢@{T} shrD σ u ℓ := by
  unfold shrD lerD
  exact exists_mono fun _ => sep_mono_right (fact_mono fun _ h ha => leR_trans (h ha) show_leR)

theorem shrZ_enterR : alive a ∗ shrZ U a ℓ ⊢@{T} shrD U {a} ℓ := by
  unfold shrZ
  exact sep_or_left.1.trans (or_elim ((sep_comm.1.trans dead_alive).trans false_elim) sep_elim_right)

theorem alive_aliveDR : alive a ⊢@{T} aliveD {a} := now_mono fun _ h b hb => by
  rw [Finset.mem_singleton] at hb; subst hb; exact h

/-- The twin of `shrI_dead` (`SeenI:123`). -/
theorem shrI_deadR {π : Access CAtom K B} {m : CAtom} : †m.atom ∗ shrZ (.life π m σ) a ℓ ⊢@{T} shrZ σ a ℓ := by
  unfold shrZ
  exact sep_or_left.1.trans (or_elim (sep_elim_right.trans or_intro_l) (shrD_deadR.trans or_intro_r))

/-- The twin of `shrI_show` (`SeenI:125`). -/
theorem shrI_showR {m : CAtom} : shrZ (.life .show m σ) a ℓ ⊢@{T} shrZ σ a ℓ := by
  unfold shrZ; exact or_mono_right shrD_showR

theorem lerD_coversR {ρ : Share CAtom K B} : coversF u' u ∗ lerD u ρ U ⊢@{T} lerD u' ρ U := by
  unfold coversF lerD
  exact fact_sep_fact.trans (fact_mono fun _ ⟨h₁, h₂⟩ hu => h₂ (h₁ hu))

/-- The twin of `coversF_incl1` (`SeenI:169`). -/
theorem coversF_incl1R {m : Atom} : incl a m ⊢@{T} coversF {a} (insert m {a}) := by
  refine fact_of_stable (ν := fun w => w.le a m) (fun _ _ h hab => h.1 _ _ hab) |>.trans (fact_mono fun w hab hu x hx => ?_)
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact fun hd => hu a (Finset.mem_singleton_self _) (w.dead_down hab hd)
  · exact hu x hx

theorem coversF_inclR : incl b a ⊢@{T} coversF {b} {a} := by
  refine fact_of_stable (ν := fun w => w.le b a) (fun _ _ h hab => h.1 _ _ hab) |>.trans (fact_mono fun w hab hu x hx => ?_)
  rw [Finset.mem_singleton] at hx; subst hx
  exact fun hd => hu b (Finset.mem_singleton_self _) (w.dead_down hab hd)

variable [IslandsG GF (LCode Loc K B) interpI] [IslandsIdxTok GF (LCode Loc K B) interpI]
  [RdrSwitch GF Loc Val K B interpI]

/-- `shrD_covers` over the new certificate. -/
theorem shrD_coversR : coversF u' u ∗ shrD U u ℓ ⊢@{T} shrD U u' ℓ := by
  unfold shrD
  simp only [RdrSwitch.hC (GF := GF) (Val := Val) (interp := interpI)]
  refine sep_exists_left.1.trans (exists_mono fun r => ?_)
  exact (sep_mono_left persistent_sep_dup_mp).trans (sep_sep_sep_comm.1.trans (sep_mono cert_covers lerD_coversR))

/-- The twin of `shrI_shorten` (`SeenI:121`). -/
theorem shrI_shortenR : incl b a ∗ shrZ U a ℓ ⊢@{T} shrZ U b ℓ := by
  unfold shrZ
  refine sep_or_left.1.trans (or_elim (incl_dead.trans or_intro_l) ?_)
  exact (sep_mono_left coversF_inclR).trans (shrD_coversR.trans or_intro_r)

end Share

section Read

variable {U : Share CAtom K B} {a : CAtom} {L : Layout B} {ℓ : Loc}

theorem le_read_condR {w : World} {T₁ T₂ : Share CAtom K B}
    (h : Worlds.dead w a = false → w ⊩ T₁ ≤ʳ T₂) :
    w ⊩ Share.life (.read T₁) a (.none L) ≤ₕ .life (.read T₂) a (.none L) := by
  have hw : ∀ v, w ≤ v → Worlds.dead v a = false → Worlds.dead w a = false := fun v hv ha => by
    cases hw : Worlds.dead w a
    · rfl
    · simpa [ha] using Worlds.dead_mono hv hw
  refine leHf_iff.2 ⟨fun v hv => ⟨?_, ?_⟩, fun v _ π k C P hm => ?_⟩
  · cases ha : Worlds.dead v a
    · rw [Share.hd_alive ha, Share.hd_alive ha]
      exact (Head.match_read' rfl).2 ⟨T₁, rfl, leR_mono (h (hw v hv ha)) hv⟩
    · simp only [Share.hd_dead ha]
      rw [show (Share.none L : Share CAtom K B).hd (Worlds.dead v) = .none L by simp [Share.hd],
        Head.match_none]; rfl
  · rw [Share.hdR_life (by simp), Share.hdR_life (by simp)]
    cases ha : Worlds.dead v a
    · simp only [Bool.false_eq_true, ↓reduceIte, Access.headR, Access.head]
      exact .inr ⟨rfl, leR_mono (h (hw v hv ha)) hv⟩
    · simp only [↓reduceIte]
      exact .inl ⟨by simp [Share.hdR, Head.hollow], by simp [Share.hdR, Head.layout]⟩
  · change Share.DueP _ _ _ at hm
    cases hm with
    | cont h => cases h

theorem leF_read_of_lerDR {r : Share CAtom K B} :
    lerD {a.atom} r U ⊢@{T} leF ((Share.life (.read r) a (.none L), ℓ) : LCode Loc K B) (.life (.read U) a (.none L), ℓ) := by
  unfold lerD leF
  refine Timed.fact_mono fun w h => ⟨rfl, le_read_condR fun hd => h ?_⟩
  intro b hb
  rw [Finset.mem_singleton] at hb; subst hb
  intro hm; exact absurd (IslandsReal.dead_iff.2 hm) (by simp [hd])

/-- The twin of `ownP_read_intro` (`SeenI:112`). -/
theorem ownP_read_introR : shrZ U a.atom ℓ ⊢@{T} ownP true (.life (.read U) a (.none L)) ℓ := by
  unfold shrZ shrD
  iintro (Hd | ⟨%r, HC, Hl⟩)
  · iexists .life (.read U) a (.none L)
    isplit; ipureintro; exact fun _ => rfl
    isplitl []
    · iapply (leF_refl (GF := GF) (c := ((Share.life (.read U) a (.none L), ℓ) : LCode Loc K B))); iempintro
    · rw [RawI.rawI_read]; ileft; iexact Hd
  · iexists .life (.read r) a (.none L)
    isplit; ipureintro; exact fun _ => rfl
    isplitl [Hl]
    · iapply (leF_read_of_lerDR (GF := GF) (Loc := Loc) (r := r) (U := U)); iexact Hl
    · rw [RawI.rawI_read]; iright; iexact HC

end Read

section Seen

variable [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI]

variable {Bk : tProp GF (LCode Loc K B)} {u u' : Finset Atom} {σ σ' U P : Share CAtom K B} {a : CAtom} {ℓ : Loc}

theorem zSR_start : aliveD u ∗ shrD σ u ℓ ∗ RdN ∗ (RdN -∗ upd (interp := interpI) Bk) ⊢@{T} zSR Bk u σ ℓ :=
  IslandsG.upd_intro

theorem zSR_end : zSR Bk u σ ℓ ⊢@{T} upd (interp := interpI) Bk := by
  unfold zSR
  refine (IslandsG.upd_mono (interp := interpI) ?_).trans IslandsG.upd_trans
  exact sep_elim_right.trans (sep_elim_right.trans wand_elim_right)

theorem zSR_map {X : T} {τ : Share CAtom K B} (h : X ∗ shrD σ u ℓ ⊢@{T} shrD τ u ℓ) :
    X ∗ zSR Bk u σ ℓ ⊢@{T} zSR Bk u τ ℓ := by
  unfold zSR
  refine sep_comm.1.trans (IslandsG.upd_frame_r.trans (IslandsG.upd_mono (interp := interpI) ?_))
  iintro ⟨⟨Ha, HS, HR, HW⟩, HX⟩
  ihave HS := h $$ [HX HS]
  · isplitl [HX]; iexact HX; iexact HS
  iframe Ha HS HR HW

theorem zSR_rd : aliveD u ∗ RdN ∗ shrD σ u ℓ ⊢@{T} zSR RdN u σ ℓ := by
  iintro ⟨#Hu, HR, HS⟩
  iapply (zSR_start (Bk := RdN) (u := u) (σ := σ) (ℓ := ℓ))
  iframe Hu HS HR
  iintro HR
  iapply (IslandsG.upd_intro (interp := interpI) (P := RdN (GF := GF) (Loc := Loc) (K := K) (B := B)))
  iexact HR

theorem seenR_ownR : ownRR Bk σ ℓ ⊢@{T} seenR Bk σ ℓ := or_intro_l

theorem seenR_zS : zSR Bk u σ ℓ ⊢@{T} seenR Bk σ ℓ :=
  (exists_intro (Ψ := fun u => zSR Bk u σ ℓ) u).trans or_intro_r

theorem seenR_elim {X Y : T} (ho : X ∗ ownRR Bk σ ℓ ⊢@{T} Y) (hz : ∀ u, X ∗ zSR Bk u σ ℓ ⊢@{T} Y) :
    X ∗ seenR Bk σ ℓ ⊢@{T} Y :=
  sep_or_left.1.trans (or_elim ho (sep_exists_left.1.trans (exists_elim hz)))

theorem seenR_elim' {Y : T} (ho : ownRR Bk σ ℓ ⊢@{T} Y) (hz : ∀ u, zSR Bk u σ ℓ ⊢@{T} Y) : seenR Bk σ ℓ ⊢@{T} Y :=
  or_elim ho (exists_elim hz)

theorem ownRR_mk {ρ : Share CAtom K B} {g : Option ℚ} :
    lerF ((ρ, ℓ) : LCode Loc K B) (σ, ℓ) ∗ RdN ∗ ownO g ρ ℓ ∗ (RdN ∗ ownO g ρ ℓ -∗ upd (interp := interpI) Bk) ⊢@{T}
      ownRR Bk σ ℓ := by
  unfold ownRR
  iintro ⟨#H, HR, HO, HW⟩
  iexists ρ, g
  isplitl []; iexact H
  iframe HR HO HW

/-- The twin of `seen_start` (`SeenI:36`). -/
theorem seen_startR : RdN ∗ ownI σ ℓ ⊢@{T} upd (interp := interpI) (seenR iprop(RdN ∗ ownI σ ℓ) σ ℓ) := by
  refine Entails.trans ?_ (IslandsG.upd_intro.trans (IslandsG.upd_mono seenR_ownR))
  iintro ⟨HR, HO⟩
  iapply (ownRR_mk (GF := GF) (ρ := σ) (g := none))
  isplitl []
  · iapply (leF_lerF (GF := GF) (c := ((σ, ℓ) : LCode Loc K B)) (c' := (σ, ℓ)))
    iapply (leF_refl (GF := GF) (c := ((σ, ℓ) : LCode Loc K B))); iempintro
  rw [RawI.ownO_none]
  isplitl [HR]; iexact HR
  isplitl [HO]; iexact HO
  iintro HO; imodintro; iexact HO

theorem ownRR_end : ownRR Bk σ ℓ ⊢@{T} upd (interp := interpI) Bk := by
  unfold ownRR
  iintro ⟨%ρ, %g, -, HR, HO, HW⟩
  iapply HW; iframe HR HO

/-- The twin of `seen_end` (`SeenI:39`). -/
theorem seen_endR : seenR Bk σ ℓ ⊢@{T} upd (interp := interpI) Bk := seenR_elim' ownRR_end fun _ => zSR_end

theorem ownRR_subR : lerF ((σ, ℓ) : LCode Loc K B) (σ', ℓ) ∗ ownRR Bk σ ℓ ⊢@{T} ownRR Bk σ' ℓ := by
  unfold ownRR
  iintro ⟨#H, %ρ, %g, #Hρ, HR, HO, HW⟩
  iexists ρ, g
  isplitl []
  · iapply (RawI.lerF_trans (GF := GF) (c := ((ρ, ℓ) : LCode Loc K B)) (c' := (σ, ℓ)) (c'' := (σ', ℓ)))
    isplitl []; iexact Hρ; iexact H
  iframe HR HO HW

/-- The twin of `seen_subR` (`SeenI:41`). -/
theorem seen_subRR : lerF ((σ, ℓ) : LCode Loc K B) (σ', ℓ) ∗ seenR Bk σ ℓ ⊢@{T} seenR Bk σ' ℓ :=
  seenR_elim (ownRR_subR.trans seenR_ownR) fun _ => (zSR_map shrD_leR).trans seenR_zS

/-- The twin of `seen_sub` (`SeenI:44`). -/
theorem seen_subR' : leF (σ, ℓ) (σ', ℓ) ∗ seenR Bk σ ℓ ⊢@{T} seenR Bk σ' ℓ :=
  (sep_mono_left leF_lerF).trans seen_subRR

theorem lerF_allR {σ τ : Share CAtom K B} {x : Loc} (h : ∀ w : World, w ⊩ σ ≤ʳ τ) :
    emp ⊢@{T} lerF ((σ, x) : LCode Loc K B) (τ, x) :=
  (now_intro (ν := fun w => Islands2.Codes.ler w ((σ, x) : LCode Loc K B) (τ, x)) fun w => ⟨rfl, h w⟩).trans
    (fact_of_stable fun _ _ hv h => ⟨h.1, leR_mono h.2 hv⟩)

/-- The twin of `seen_show` (`SeenI:67`). -/
theorem seen_showR : seenR Bk (.life .show a σ) ℓ ⊢@{T} seenR Bk σ ℓ :=
  emp_sep.2.trans ((sep_mono_left (lerF_allR fun _ => show_leR)).trans seen_subRR)

/-- The twin of `seen_loan` (`SeenI:64`). -/
theorem seen_loanR : †a.atom ∗ seenR Bk (.life .none a P) ℓ ⊢@{T} seenR Bk P ℓ :=
  (sep_mono_left (RawI.leF_loan_dead (GF := GF) (τ := P) (ℓ := ℓ))).trans seen_subR'

/-- The twin of `shrStart` (`SeenI:100`). -/
theorem shrStartR : alive a.atom ∗ shrZ U a.atom ℓ ∗ RdN ⊢@{T} upd (interp := interpI) (seenR RdN U ℓ) := by
  refine Entails.trans ?_ (IslandsG.upd_mono (interp := interpI) (seenR_zS (u := {a.atom})))
  iintro ⟨#Ha, #HS, HR⟩
  ihave #HD := (shrZ_enterR (GF := GF) (U := U) (a := a.atom) (ℓ := ℓ)) $$ [Ha HS]
  · iframe Ha HS
  ihave #Hu := (alive_aliveDR (GF := GF) (Loc := Loc) (K := K) (B := B) (a := a.atom)) $$ Ha
  imodintro
  iapply (zSR_rd (GF := GF) (u := {a.atom}) (σ := U) (ℓ := ℓ))
  iframe Hu HD HR

end Seen

end BorrowCheck.BL.ResCore
