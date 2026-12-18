module

public import BorrowCheck.BL.Sem.DnfXLLoc
public import BorrowCheck.BL.Sem.LdSplitHLoc
public import BorrowCheck.BL.Logic.IslandsIdxLA

@[expose] public noncomputable section

/-! L4, located: the head split of `normSLA` at the real codes, from `HeadG · false` to `HeadG · true`, with the
    payload `PayA w T` of a segment: at the first live lender on the head spine its content starts a segment of its
    own (`payA_spine_lend`), and its normal form comes back below it or with an inconsistent log (`NLI`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open ResCore
open Worlds (dead)

section Pure

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]

/-- Below the first live lender on the spine: an unfolding below `T'` gives one of the lender's content below it. -/
theorem spineTo_show_res {w : World} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
    {t : Slot} {X T' : Share CAtom K B} {ℓ : Loc} :
    ∀ {σ : Share CAtom K B}, SpineTo w σ (.life .show t X) → ∀ {R : Share CAtom K B}, ResF true L D (σ, ℓ) R →
      LeF LeHf w R T' → ∃ R_X, ResF true L D (X, ℓ) R_X ∧ LeF LeHf w R_X T' := by
  intro σ hS
  generalize hx : (Share.life .show t X : Share CAtom K B) = x at hS
  induction hS with
  | refl =>
    subst hx
    intro R hR hF
    obtain ⟨ρ, rfl, hρ⟩ := ResF.inv_show hR
    exact ⟨ρ, hρ, (PeelW.show .refl).leF hF⟩
  | pin _ ih =>
    intro R hR hF
    obtain ⟨ρ, rfl, hρ⟩ := ResF.inv_pin hR
    exact ih hx hρ ((PeelW.pin .refl).leF hF)
  | wrap he _ ih =>
    intro R hR hF
    rcases ResF.inv_edit hR with rfl | ⟨R_C, rfl, -⟩ | ⟨R_C, R_σ, rfl, -, -, hσ⟩
    · exact ih hx .keep ((PeelW.wrap he .refl).leF hF)
    · exact ih hx .keep ((PeelW.wrap he .refl).leF hF)
    · exact ih hx hσ ((PeelW.wrap he .refl).leF hF)

end Pure

section Res

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [SeatReads GF (LCode Loc K B) Loc interpI] [IslandsFin GF (LCode Loc K B) interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsIdxW GF (LCode Loc K B) interpI] [RdrSwitch GF Loc Val K B interpI]
  [IslandsIdxA GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

attribute [local instance] IslandsG.fin_persistent Classical.propDecidable

/-- Below, after unfolding, or an inconsistent log. -/
def NLI (c' c : LCode Loc K B) : T := iprop(NLe c' c ∨ (Incon ∗ True))

/-- What the head split answers at `(σ, ℓ)`. -/
abbrev AnsH (l : ℚ) (σ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop(∃ (c' : LCode Loc K B) (Zs : SLog Loc K B) (Ds : List Atom), ⌜ResCore.same (finOf Zs) (· ∈ Ds) (σ, ℓ) c'⌝ ∧
    (evLog Zs Ds ∗ NLI c' (σ, ℓ) ∗ now (HeadG · true c'.1) ∗ SeatR (Val := Val) l c'.1 c'.2))

/-- The head split at `(σ, ℓ)`: normal through, or the first live lender on the spine, open. -/
abbrev HOutH (w : World) (l : ℚ) (σ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop((now (HeadG · true σ) ∗ SeatR (Val := Val) l σ ℓ) ∨
    ∃ (t : Slot) (X : Share CAtom K B) (p p' : LCode Loc K B) (l' : ℚ), ⌜l < l' ∧ SpineTo w σ (.life .show t X)⌝ ∧
      (alive t.atom ∗ IslandsI.Key t KMode.show ((X, ℓ) : LCode Loc K B) p ∗ liftI (IslandsTok.LvlR t l' p') ∗
      (∀ (k' : LCode Loc K B) (Zs : SLog Loc K B) (Ds : List Atom), ⌜ResCore.same (finOf Zs) (· ∈ Ds) (X, ℓ) k'⌝ →
        evLog Zs Ds ∗ NLI k' (X, ℓ) ∗ now (HeadG · true k'.1) ∗ IslandsI.Key t KMode.show k' p -∗
        AnsH (Val := Val) l σ ℓ)))

theorem nli_mono {c₁' c₁ c₂' c₂ : LCode Loc K B} (h : NLe c₁' c₁ ⊢@{T} NLe c₂' c₂) :
    NLI c₁' c₁ ⊢@{T} NLI c₂' c₂ := by
  unfold NLI
  exact or_elim (h.trans or_intro_l) or_intro_r

theorem ansH_pin {l : ℚ} {x : Nat} {σ : Share CAtom K B} {ℓ : Loc} (hx : Mem.addr GF ℓ = x) :
    AnsH (Val := Val) l σ ℓ ⊢@{T} AnsH (Val := Val) l (.pin x σ) ℓ := by
  iintro ⟨%c', %Zs, %Ds, %hs, HE, HO, #HN, HSt⟩
  obtain ⟨σ', ℓ'⟩ := c'
  have e : ℓ = ℓ' := same_loc hs
  subst e
  iexists ((.pin x σ', ℓ) : LCode Loc K B), Zs, Ds
  isplit
  · ipureintro; exact same_pin hs
  isplitl [HE]; iexact HE
  isplitl [HO]
  · iapply (nli_mono (GF := GF) (nle_pin (GF := GF) (y := x) (σ' := σ') (σ := σ) (ℓ := ℓ))); iexact HO
  isplitl []
  · iapply (show now (fun w => HeadG w true σ') ⊢@{T} now (fun w => HeadG w true (Share.pin x σ')) from
      now_mono fun _ h => h)
    iexact HN
  iapply (seatR_pin_mk (GF := GF) (l := l) (x := x) (σ₁ := σ') (ℓ := ℓ) hx); iexact HSt

theorem ansH_editD {l : ℚ} {C P σ : Share CAtom K B} {a : CAtom} {ℓ : Loc} (hn : ∀ L, σ ≠ .none L) :
    †a.atom ∗ liftI (Mem.laid ℓ σ.layout) ∗ IslandsI.KeyO a (C, ℓ) (P, ℓ) ∗ AnsH (Val := Val) l σ ℓ ⊢@{T}
      AnsH (Val := Val) l (.life (.edit C P) a σ) ℓ := by
  iintro ⟨#Hd, #HL, HK, %c', %Zs, %Ds, %hs, HE, HO, #HN, HSt⟩
  obtain ⟨σ', ℓ'⟩ := c'
  have e : ℓ = ℓ' := same_loc hs
  subst e
  have hlay : σ'.layout = σ.layout := same_layout hs
  by_cases hnone : ∃ L, σ' = .none L
  · obtain ⟨L, rfl⟩ := hnone
    ihave %hf := (show SeatR (Val := Val) l (.none L : Share CAtom K B) ℓ ⊢@{T} ⌜False⌝ from
      (seatR_noneL_false (GF := GF) (Val := Val) (l := l) (L := L) (ℓ := ℓ)).trans false_elim) $$ HSt
    exact hf.elim
  have hn' : ∀ L, σ' ≠ .none L := fun L h => hnone ⟨L, h⟩
  iexists ((.life (.edit C P) a σ', ℓ) : LCode Loc K B), Zs, Ds ++ [a.atom]
  isplit
  · ipureintro
    exact same_editD (by simp) (ResCore.same_mono (fun _ _ h => h) (fun _ h => List.mem_append_left _ h) hs)
  isplitl [HE]
  · iapply (ResCore.evLog_deaths (GF := GF) (C := LCode Loc K B)); iframe HE
    iapply (BigSepL.bigSepL_singleton (Φ := fun _ (x : Atom) => (Timed.dead x : T))).2; iexact Hd
  isplitl [HO]
  · unfold NLI
    icases HO with (HO | HI)
    · ileft
      iapply (nle_editK (GF := GF) (C := C) (P := P) (e := a) (X' := σ') (X := σ) (ℓ := ℓ) (isNone_eq_false hn))
      isplitl []; iexact Hd; iexact HO
    · iright; iexact HI
  isplitl []
  · iapply (show iprop(†a.atom ∗ now (fun w => HeadG w true σ')) ⊢@{T}
        now (fun w => HeadG w true (Share.life (.edit C P) a σ')) from
      (now_sep_now).trans (now_mono fun _ h _ _ _ => h.2))
    isplitl []; iexact Hd; iexact HN
  iapply (seatR_owner_mk (GF := GF) (l := l) (C := C) (P := P) (σ' := σ') (a := a) (ℓ := ℓ) hn')
  isplitl [HK]
  · isplitl []; rw [hlay]; iexact HL
    isplitl []; unfold ownerGuard; ileft; iexact Hd
    iexact HK
  iapply (seatK_dead (GF := GF) (l := l) (a := a.atom) (s := a) (P := P) (σ := σ') (ℓ := ℓ))
  isplitl []; iexact Hd; iexact HSt

theorem headH_left {w : World} {l : ℚ} {σ : Share CAtom K B} {ℓ : Loc} (h : ∀ v, HeadG v false σ → HeadG v true σ) :
    now (HeadG · false σ) ∗ SeatR (Val := Val) l σ ℓ ⊢@{T} HOutH (Val := Val) w l σ ℓ := by
  iintro ⟨#HN, HS⟩
  ileft
  isplitl []
  · iapply (show now (HeadG · false σ) ⊢@{T} now (HeadG · true σ) from now_mono h); iexact HN
  iexact HS

theorem headH_aux (w : World) (l : ℚ) : (σ : Share CAtom K B) → (ℓ : Loc) →
    now (· = w) ∗ now (HeadG · false σ) ∗ SeatR (Val := Val) l σ ℓ ⊢@{T} HOutH (Val := Val) w l σ ℓ
  | .pin x σ₁, ℓ => by
    iintro ⟨#Hw, #HN, HS⟩
    ihave ⟨%hx, HS⟩ := (seatR_pin_dec (GF := GF) (l := l) (x := x) (σ₁ := σ₁) (ℓ := ℓ)) $$ HS
    ihave H := headH_aux w l σ₁ ℓ $$ [HS]
    · isplitl []; iexact Hw; isplitl []
      · iapply (show now (fun v => HeadG v false (Share.pin x σ₁)) ⊢@{T} now (fun v => HeadG v false σ₁) from
          now_mono fun _ h => h)
        iexact HN
      iexact HS
    icases H with (⟨#HL, HS⟩ | ⟨%t, %k, %p, %p', %l', %⟨hl, hsp⟩, #Ha, HK, #Hl, HW⟩)
    · ileft
      isplitl []
      · iapply (show now (fun v => HeadG v true σ₁) ⊢@{T} now (fun v => HeadG v true (Share.pin x σ₁)) from
          now_mono fun _ h => h)
        iexact HL
      iapply (seatR_pin_mk (GF := GF) (l := l) (x := x) (σ₁ := σ₁) (ℓ := ℓ) hx); iexact HS
    · iright
      iexists t, k, p, p', l'
      isplit; ipureintro; exact ⟨hl, .pin hsp⟩
      isplitl []; iexact Ha
      isplitl [HK]; iexact HK
      isplitl []; iexact Hl
      iintro %k' %Zs %Ds %hs Hin
      ispecialize HW $$ %k' %Zs %Ds %hs
      iapply (ansH_pin (GF := GF) (Val := Val) (l := l) (x := x) (σ := σ₁) (ℓ := ℓ) hx)
      iapply HW; iexact Hin
  | .life .show a X, ℓ => by
    iintro ⟨#Hw, #HN, HS⟩
    ihave Hc := (Timed.dead_or_alive (a := a.atom) : emp ⊢@{T} †a.atom ∨ alive a.atom) $$ []
    · iempintro
    icases Hc with (#Hd | #Ha)
    · ihave %hf := (show iprop(†a.atom ∗ now (fun v => HeadG v false (Share.life .show a X))) ⊢@{T} ⌜False⌝ from
        (now_sep_now).trans ((now_mono fun v (h : _ ∧ HeadG v false _) => by
          have := h.2.1; rw [World.dead_iff.2 h.1] at this; cases this).trans
          (now_elim (ν := fun _ => False) fun _ h => h))) $$ [Hd HN]
      · isplitl []; iexact Hd; iexact HN
      exact hf.elim
    ihave ⟨%pk, %p', %l', %hl, HK, #Hl⟩ := (seatR_show_key (GF := GF) (Val := Val) (l := l) (a := a) (X := X)
      (ℓ := ℓ)) $$ HS
    iright
    iexists a, X, pk, p', l'
    isplit; ipureintro; exact ⟨hl, .refl⟩
    isplitl []; iexact Ha
    isplitl [HK]; iexact HK
    isplitl []; iexact Hl
    iintro %k' %Zs %Ds %hs ⟨HE', HO', #HN', HK'⟩
    obtain ⟨X', ℓ'⟩ := k'
    have e : ℓ = ℓ' := same_loc hs
    subst e
    iexists ((.life .show a X', ℓ) : LCode Loc K B), Zs, Ds
    isplit
    · ipureintro; exact same_lend hs
    isplitl [HE']; iexact HE'
    isplitl [HO']
    · iapply (nli_mono (GF := GF) (nle_lend (GF := GF) (s := a) (X' := X') (X := X) (ℓ := ℓ))); iexact HO'
    isplitl []
    · iapply (show iprop(alive a.atom ∗ now (fun v => HeadG v true X')) ⊢@{T}
          now (fun v => HeadG v true (Share.life .show a X')) from
          (now_sep_now).trans (now_mono fun v h => by
            have hd : Worlds.dead v a = false := by
              cases hh : Worlds.dead v a
              · rfl
              · exact absurd (World.dead_iff.1 hh) h.1
            exact ⟨hd, fun _ => h.2⟩))
      isplitl []; iexact Ha; iexact HN'
    iapply (show GuardR l (.life .show a X') ℓ ⊢@{T} SeatR (Val := Val) l (.life .show a X') ℓ from and_elim_r)
    iapply (guardR_show_key (GF := GF) (Val := Val) (l := l) (l₁ := l') (s := a) (σ := X') (ℓ := ℓ) (pk := pk)
      (p' := p') hl)
    isplitl [HK']; iexact HK'; iexact Hl
  | .life (.edit C P) a σ', ℓ => by
    iintro ⟨#Hw, #HN, HS⟩
    ihave Hc := (Timed.dead_or_alive (a := a.atom) : emp ⊢@{T} †a.atom ∨ alive a.atom) $$ []
    · iempintro
    icases Hc with (#Hd | #Ha)
    swap
    · ileft
      isplitl []
      · iapply (show iprop(alive a.atom ∗ now (fun v => HeadG v false (Share.life (.edit C P) a σ'))) ⊢@{T}
          now (fun v => HeadG v true (Share.life (.edit C P) a σ')) from
          (now_sep_now).trans (now_mono fun v h hd => by
            have : a.atom ∈ v.dead := World.dead_iff.1 hd
            exact absurd this h.1))
        isplitl []; iexact Ha; iexact HN
      iexact HS
    by_cases hsp : (∃ L, σ' = .none L) ∨ (∃ s L, σ' = .life .show s (.none L)) ∨ CellHead σ'
    · iapply (headH_left (GF := GF) (Val := Val) (w := w) (l := l) (σ := Share.life (.edit C P) a σ') (ℓ := ℓ)
        (fun v h hd hn hns => by
          rcases hsp with ⟨L, rfl⟩ | ⟨s, L, rfl⟩ | hc
          · exact (hn L rfl).elim
          · exact (hns s L rfl).elim
          · exact headG_of_cell hc))
      isplitl []; iexact HN; iexact HS
    have hnn : ∀ L, σ' ≠ .none L := fun L h => hsp (.inl ⟨L, h⟩)
    have hns : ∀ s L, σ' ≠ .life .show s (.none L) := fun s L h => hsp (.inr (.inl ⟨s, L, h⟩))
    have hnc : ¬ CellHead σ' := fun h => hsp (.inr (.inr h))
    ihave %hdw := (dead_now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w)) $$ [Hw Hd]
    · isplitl []; iexact Hw; iexact Hd
    ihave ⟨⟨#HL, #HG, HKO⟩, HSK⟩ := (seatR_owner_dec (GF := GF) (l := l) (C := C) (P := P) (σ' := σ') (a := a)
      (ℓ := ℓ) hnn hnc) $$ HS
    ihave HS := (seatK_rawI (GF := GF) (l := l) (a := a.atom) (s := a) (P := P) (σ := σ') (ℓ := ℓ)) $$ HSK
    ihave #HN1 := (show iprop(†a.atom ∗ now (fun v => HeadG v false (Share.life (.edit C P) a σ'))) ⊢@{T}
        now (fun v => HeadG v false σ') from
        (now_sep_now).trans (now_mono fun v h => h.2 (World.dead_iff.2 h.1) hnn hns)) $$ [Hd HN]
    · isplitl []; iexact Hd; iexact HN
    ihave H := headH_aux w l σ' ℓ $$ [HS]
    · isplitl []; iexact Hw; isplitl []; iexact HN1; iexact HS
    icases H with (⟨#HL', HS⟩ | ⟨%t, %k, %p, %p', %l', %⟨hl, hsp'⟩, #Ha, HK, #Hl, HW⟩)
    · ileft
      isplitl []
      · iapply (show now (fun v => HeadG v true σ') ⊢@{T}
          now (fun v => HeadG v true (Share.life (.edit C P) a σ')) from now_mono fun _ h _ _ _ => h)
        iexact HL'
      iapply (seatR_owner_mk (GF := GF) (l := l) (C := C) (P := P) (σ' := σ') (a := a) (ℓ := ℓ) hnn)
      isplitl [HKO]
      · isplitl []; iexact HL; isplitl []; iexact HG; iexact HKO
      iapply (seatK_dead (GF := GF) (l := l) (a := a.atom) (s := a) (P := P) (σ := σ') (ℓ := ℓ))
      isplitl []; iexact Hd; iexact HS
    · iright
      iexists t, k, p, p', l'
      isplit; ipureintro; exact ⟨hl, .wrap (World.dead_iff.2 hdw) hsp'⟩
      isplitl []; iexact Ha
      isplitl [HK]; iexact HK
      isplitl []; iexact Hl
      iintro %k' %Zs %Ds %hs Hin
      ispecialize HW $$ %k' %Zs %Ds %hs
      iapply (ansH_editD (GF := GF) (Val := Val) (l := l) (C := C) (P := P) (σ := σ') (a := a) (ℓ := ℓ) hnn)
      isplitl []; iexact Hd
      isplitl []; iexact HL
      isplitl [HKO]; iexact HKO
      iapply HW; iexact Hin
  | .val k, ℓ => by
    iintro ⟨-, H⟩
    iapply (headH_left (Val := Val) (w := w) (l := l) (σ := .val k) (ℓ := ℓ) (fun _ _ => trivial)); iexact H
  | .empty L, ℓ => by
    iintro ⟨-, #HN, H⟩
    ileft
    isplitl []
    · iapply (show now (fun v => HeadG v false (Share.empty L : Share CAtom K B)) ⊢@{T}
        now (fun v => HeadG v true (Share.empty L : Share CAtom K B)) from now_mono fun _ h => h)
      iexact HN
    iexact H
  | .tuple σs, ℓ => by
    iintro ⟨-, H⟩
    iapply (headH_left (Val := Val) (w := w) (l := l) (σ := .tuple σs) (ℓ := ℓ) (fun _ _ => trivial)); iexact H
  | .variant b alts, ℓ => by
    iintro ⟨-, H⟩
    iapply (headH_left (Val := Val) (w := w) (l := l) (σ := .variant b alts) (ℓ := ℓ) (fun _ _ => trivial)); iexact H
  | .ptr b σ₁, ℓ => by
    iintro ⟨-, H⟩
    iapply (headH_left (Val := Val) (w := w) (l := l) (σ := .ptr b σ₁) (ℓ := ℓ) (fun _ _ => trivial)); iexact H
  | .none L, ℓ => by
    iintro ⟨-, #HN, H⟩
    ileft
    isplitl []
    · iapply (show now (fun v => HeadG v false (Share.none L : Share CAtom K B)) ⊢@{T}
        now (fun v => HeadG v true (Share.none L : Share CAtom K B)) from now_mono fun _ h => h)
      iexact HN
    iexact H
  | .life .none a P, ℓ => by
    iintro ⟨-, H⟩
    iapply (headH_left (Val := Val) (w := w) (l := l) (σ := .life .none a P) (ℓ := ℓ) (fun _ h => h)); iexact H
  | .life (.read U) a σ₁, ℓ => by
    iintro ⟨-, H⟩
    iapply (headH_left (Val := Val) (w := w) (l := l) (σ := .life (.read U) a σ₁) (ℓ := ℓ) (fun _ _ => trivial)); iexact H
  | .nom b k ats σs, ℓ => by
    iintro ⟨-, H⟩
    iapply (headH_left (Val := Val) (w := w) (l := l) (σ := .nom b k ats σs) (ℓ := ℓ) (fun _ _ => trivial)); iexact H
  | .fn n ats b, ℓ => by
    iintro ⟨-, H⟩
    iapply (headH_left (Val := Val) (w := w) (l := l) (σ := .fn n ats b) (ℓ := ℓ) (fun _ _ => trivial)); iexact H
  | .ex ats σ₁, ℓ => by
    iintro ⟨-, H⟩
    iapply (headH_left (Val := Val) (w := w) (l := l) (σ := .ex ats σ₁) (ℓ := ℓ) (fun _ _ => trivial)); iexact H

include Val in
/-- The content of the first live lender on the spine starts a segment: its payload from the parent's. -/
theorem payA_spine_lend {w : World} {τ : Share CAtom K B} {u : LCode Loc K B} {σ X : Share CAtom K B} {t : Slot}
    {ℓ : Loc} (hsp : SpineTo w σ (.life .show t X)) :
    now (· = w) ∗ PayR w τ u (σ, ℓ) ⊢@{T} PayA w τ (X, ℓ) (X, ℓ) := by
  have : ∀ (Z : SLog Loc K B) (D : List Atom), Persistent (evLog (GF := GF) Z D : T) := fun _ _ => by
    unfold evLog evFin; infer_instance
  unfold PayA PayR NLe
  iintro ⟨#Hw, (⟨%Zs, %Ds, %hr, #HE, %Zs₂, %Ds₂, #HE₂, #HU⟩ | ⟨#HI, HTr⟩)⟩
  · ihave %hU := fact_now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w)
      (φ := fun v => IslandsI.UnfLe (finOf Zs₂) (· ∈ Ds₂) v ((σ, ℓ) : LCode Loc K B) u) $$ [Hw HU]
    · isplitl []; iexact Hw; iexact HU
    ihave #HE' := (ResCore.evLog_app (GF := GF) (C := LCode Loc K B)) $$ [HE HE₂]
    · isplitl []; iexact HE; iexact HE₂
    ihave %hd := evLog_deads_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) $$ [Hw HE']
    · isplitl []; iexact Hw; iexact HE'
    isplitl []; iexact Hw
    by_cases hfun : FunL (finOf (Zs ++ Zs₂))
    · obtain ⟨⟨R_u, ℓu⟩, ⟨hlu, hRu⟩, hFu⟩ := hr
      have hRu' : Islands2.Codes.unf (W := World) (finOf (Zs ++ Zs₂)) (· ∈ Ds ++ Ds₂) u (R_u, ℓu) :=
        ⟨hlu, ResF.mono (fun _ _ ⟨f, hf⟩ => ⟨f, List.mem_append_left _ hf⟩)
          (fun _ h => List.mem_append_left _ h) hRu⟩
      obtain ⟨⟨R_c, ℓc⟩, ⟨hlc, hRc⟩, hle⟩ := hU _ _ (fun _ _ ⟨f, hf⟩ => ⟨f, List.mem_append_right _ hf⟩) hfun
        (fun _ h => List.mem_append_right _ h) hd _ hRu'
      have hlc' : ℓc = ℓ := hlc
      subst ℓc
      have hFc : LeF LeHf w R_c τ := leFz_trans (fun _ _ _ _ => leHf_trans) (leHf_leF (hle w le_rfl).2) hFu
      obtain ⟨R_X, hRX, hFX⟩ := spineTo_show_res hsp hRc hFc
      ileft
      iexists Zs ++ Zs₂, Ds ++ Ds₂
      isplit
      · ipureintro; exact ⟨(R_X, ℓ), ⟨rfl, hRX⟩, hFX⟩
      isplitl []; iexact HE'
      iapply (show NLe (GF := GF) ((X, ℓ) : LCode Loc K B) (X, ℓ) ⊢@{T} iprop(∃ (Zs : SLog Loc K B) (Ds : List Atom),
        evLog Zs Ds ∗ fact fun w => IslandsI.UnfLe (finOf Zs) (· ∈ Ds) w ((X, ℓ) : LCode Loc K B) (X, ℓ)) from .rfl)
      iapply (nle_refl (GF := GF) (c := ((X, ℓ) : LCode Loc K B))); iempintro
    · iright
      isplitl []
      · unfold Incon; iexists Zs ++ Zs₂, Ds ++ Ds₂; isplit; ipureintro; exact hfun; iexact HE'
      itrivial
  · isplitl []; iexact Hw
    iright; isplitl []; iexact HI; iexact HTr

include Val in
theorem payR_dup {w : World} {τ : Share CAtom K B} {u c : LCode Loc K B} :
    PayR w τ u c ⊢@{T} iprop(PayR w τ u c ∗ PayR w τ u c) := by
  have : ∀ (Z : SLog Loc K B) (D : List Atom), Persistent (evLog (GF := GF) Z D : T) := fun _ _ => by
    unfold evLog evFin; infer_instance
  unfold PayR
  iintro (⟨%Zs, %Ds, %hr, #HE, #HU⟩ | ⟨#HI, HTr⟩)
  · isplitl []
    · ileft; iexists Zs, Ds; isplit; ipureintro; exact hr; isplitl []; iexact HE; iexact HU
    · ileft; iexists Zs, Ds; isplit; ipureintro; exact hr; isplitl []; iexact HE; iexact HU
  · isplitl [HTr]
    · iright; isplitl []; iexact HI; iexact HTr
    · iright; isplitl []; iexact HI; itrivial

include Val in
/-- The parent's payload from its own and the content's answer. -/
theorem payR_nli {w : World} {τ : Share CAtom K B} {u c c' : LCode Loc K B} :
    PayR w τ u c ∗ NLI c' c ⊢@{T} PayR w τ u c' := by
  unfold PayR NLI
  iintro ⟨(⟨%Zs, %Ds, %hr, #HE, #HU⟩ | ⟨#HI, HTr⟩), (#HO | ⟨#HI', HTr'⟩)⟩
  · ileft; iexists Zs, Ds
    isplit; ipureintro; exact hr
    isplitl []; iexact HE
    iapply (nle_trans (GF := GF) (c' := c)); isplitl []; iexact HO; iexact HU
  · iright; isplitl []; iexact HI'; iexact HTr'
  · iright; isplitl []; iexact HI; iexact HTr
  · iright; isplitl []; iexact HI; itrivial

include Val in
/-- The content's payload as an answer of the order. -/
theorem payA_nli {w : World} {τ : Share CAtom K B} {k k' : LCode Loc K B} :
    PayA w τ k k' ⊢@{T} NLI k' k := by
  unfold PayA PayR NLI
  iintro ⟨#Hw, (⟨%Zs, %Ds, %hr, #HE, #HU⟩ | HI)⟩
  · ileft; iexact HU
  · iright; iexact HI

/-- THE HEAD SPLIT OF `normSLA` at the real codes, with the segment's payload. -/
theorem rawI_headLA_split {w : World} {τ : Share CAtom K B} (l : ℚ) :
    HeadSplitLA (interpI (GF := GF) (Val := Val) (Loc := Loc) (K := K) (B := B)) (PayA w τ)
      (fun v c => HeadG v false c.1) (fun v c => HeadG v true c.1) l := by
  rintro u ⟨σ, ℓ⟩
  iintro ⟨#HG, HA, HS⟩
  ihave ⟨#Hw, HR⟩ := (show PayA w τ u (σ, ℓ) ⊢@{T} iprop(now (· = w) ∗ PayR w τ u (σ, ℓ)) from .rfl) $$ HA
  ihave H := headH_aux (Val := Val) w l σ ℓ $$ [HS]
  · isplitl []; iexact Hw; isplitl []; iexact HG
    iapply (show SeatedC l (Islands2.Seat.SeatCodes.seat ((σ, ℓ) : LCode Loc K B)) ((σ, ℓ) : LCode Loc K B)
      (interpI (σ, ℓ)) ⊢@{T} SeatR (Val := Val) l σ ℓ from .rfl); iexact HS
  icases H with (⟨#HL, HS⟩ | ⟨%t, %X, %p, %p', %l', %⟨hl, hsp⟩, #Ha, HK, #Hl, HW⟩)
  · ileft
    isplitl []; iexact HL
    isplitl [HR]
    · iapply (show iprop(now (· = w) ∗ PayR w τ u (σ, ℓ)) ⊢@{T} PayA w τ u (σ, ℓ) from .rfl)
      isplitl []; iexact Hw; iexact HR
    iexact HS
  iright
  iexists t, ((X, ℓ) : LCode Loc K B), p, p', l'
  isplit; ipureintro; exact hl
  isplitl []; iexact Ha
  isplitl [HK]; iexact HK
  isplitl []; iexact Hl
  icases (persistent_sep_dup_mp (P := now (· = w))) $$ Hw with ⟨Hw, Hw2⟩
  icases (payR_dup (GF := GF) (Val := Val) (w := w) (τ := τ) (u := u) (c := ((σ, ℓ) : LCode Loc K B))) $$ HR with ⟨HR, HR1⟩
  isplitl [HR1]
  · iapply (payA_spine_lend (GF := GF) (Val := Val) (τ := τ) (u := u) (σ := σ) (X := X) (t := t) (ℓ := ℓ) hsp)
    isplitl []; iexact Hw
    iexact HR1
  iintro %k' %Zs %Ds %hs ⟨HE, HAk, #HN', HK'⟩
  ihave HO := (payA_nli (GF := GF) (Val := Val) (w := w) (τ := τ) (k := ((X, ℓ) : LCode Loc K B)) (k' := k')) $$ HAk
  ihave HA := HW $$ %k' %Zs %Ds %hs [HE HO HK']
  · isplitl [HE]; iexact HE; isplitl [HO]; iexact HO; isplitl []; iexact HN'; iexact HK'
  icases HA with ⟨%c', %Zs', %Ds', %hs', HE', HO', #HN'', HS'⟩
  unfold AnsSLA
  iexists c', Zs', Ds'
  isplit; ipureintro; exact hs'
  isplitl [HE']; iexact HE'
  isplitl [HR HO']
  · iapply (show iprop(now (· = w) ∗ PayR w τ u c') ⊢@{T} PayA w τ u c' from .rfl)
    isplitl []; iexact Hw2
    iapply (payR_nli (GF := GF) (Val := Val) (w := w) (τ := τ) (u := u) (c := ((σ, ℓ) : LCode Loc K B)) (c' := c'))
    isplitl [HR]; iexact HR; iexact HO'
  isplitl []; iexact HN''
  iapply (show SeatR (Val := Val) l c'.1 c'.2 ⊢@{T} SeatedC l (Islands2.Seat.SeatCodes.seat c') c' (interpI c') from .rfl)
  iexact HS'

end Res

end BorrowCheck.BL.RawI
