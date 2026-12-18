module

public import BorrowCheck.BL.Sem.DnfI
public import BorrowCheck.BL.Sem.FocusI
public import BorrowCheck.BL.Sem.SettledLoc

@[expose] public noncomputable section

/-! L4: the deeply normal witness of a SEATED place is seated at the same level (`normS`): the split of `DnfI` with the
    seating carried — a cell head is kept, a dead claim or lender at the head is replaced by the content its island
    yields, seated above (the claim was the evidence). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

attribute [local instance] IslandsG.fin_persistent

variable {σ τ : Share CAtom K B} {ℓ : Loc}

/-! ## Footprints -/

section Fp

theorem holdsE_or {e : Islands2.End (LCode Loc K B)} {P Q : T} :
    holdsE e iprop(P ∨ Q) ⊢@{T} holdsE e P ∨ holdsE e Q := fun _ _ =>
  pure_elim_left fun h => or_elim ((and_intro (pure_intro h) .rfl).trans or_intro_l)
    ((and_intro (pure_intro h) .rfl).trans or_intro_r)

theorem holdsE_exists {e : Islands2.End (LCode Loc K B)} {α : Sort _} {Φ : α → T} :
    holdsE e iprop(∃ a, Φ a) ⊢@{T} ∃ a, holdsE e (Φ a) := fun w f =>
  pure_elim_left fun h => (exists_at₂ (Φ := Φ) (w := w) (f := f)).1.trans
    ((exists_mono fun a => (and_intro (pure_intro h) .rfl : Φ a w f ⊢ holdsE e (Φ a) w f)).trans
      (exists_at₂ (Φ := fun a => holdsE e (Φ a)) (w := w) (f := f)).2)

theorem holdsE_pure {e : Islands2.End (LCode Loc K B)} {φ : Prop} {P : T} :
    holdsE e iprop(⌜φ⌝ ∧ P) ⊢@{T} ⌜φ⌝ ∧ holdsE e P := fun _ _ =>
  pure_elim_left fun h => and_mono_right (and_intro (pure_intro h) .rfl)

/-- A part holding no end is outside the footprint. -/
theorem holdsE_peel {e : Islands2.End (LCode Loc K B)} {A P : T} (hA : A ⊢@{T} only (fun _ _ => False) A) :
    holdsE e iprop(A ∗ P) ⊢@{T} A ∗ holdsE e P := fun w f =>
  pure_elim_left fun he => Graded.sep_elim_at fun f₁ f₂ hf hd =>
    (sep_mono_left (hA w f₁)).trans <| Graded.pure_and_sep_elim fun h₁ => by
      have h₁' : f₁ = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => h₁ i hi
      subst h₁'
      rw [Finset.empty_union] at hf
      subst hf
      exact (sep_mono_right (and_intro (pure_intro he) .rfl)).trans (Graded.sep_intro_at (P := A w) (Q := holdsE e P w)
        (Finset.empty_union f).symm (Finset.disjoint_empty_left f))

theorem holdsE_peel_affine {e : Islands2.End (LCode Loc K B)} {A P : T} [Affine A] :
    holdsE e iprop(A ∗ P) ⊢@{T} A ∗ holdsE e P := holdsE_peel only_affine

/-- An end held by a content made of a token and a rest: the token's end, or an end of the rest. -/
theorem holdsE_tok {e e' : Islands2.End (LCode Loc K B)} {R : IProp GF} {P : T} :
    holdsE e iprop(tokT e' R ∗ P) ⊢@{T} (⌜e = e'⌝ ∧ (tokT e' R ∗ P)) ∨ (tokT e' R ∗ holdsE e P) := fun w f =>
  pure_elim_left fun he => Graded.sep_elim_at fun f₁ f₂ hf hd => Graded.pure_and_sep_elim fun h₁ => by
    subst h₁
    by_cases hee : e = e'
    · subst hee
      exact (and_intro (pure_intro rfl) ((sep_mono_left (and_intro (pure_intro rfl) .rfl)).trans
        (Graded.sep_intro_at (P := (tokT e R : T) w) (Q := P w) hf hd))).trans or_intro_l
    · have he2 : e ∈ f₂ := by
        rw [hf, Finset.mem_union, Finset.mem_singleton] at he; exact he.resolve_left hee
      exact ((sep_mono (and_intro (pure_intro rfl) .rfl) (and_intro (pure_intro he2) .rfl)).trans
        (Graded.sep_intro_at (P := (tokT e' R : T) w) (Q := holdsE e P w) hf hd)).trans or_intro_r

theorem holdsE_tok1 {e e' : Islands2.End (LCode Loc K B)} {R : IProp GF} :
    holdsE e (tokT e' R) ⊢@{T} ⌜e = e'⌝ ∧ tokT e' R := fun _ f =>
  pure_elim_left fun he => pure_elim_left fun hf => by
    subst hf
    exact and_intro (pure_intro (Finset.mem_singleton.1 he)) (and_intro (pure_intro rfl) .rfl)

theorem holdsE_claim {e : Islands2.End (LCode Loc K B)} {s : Slot} {p : LCode Loc K B} :
    holdsE e (IslandsI.Claim s p) ⊢@{T} ⌜e = .claim s p⌝ ∧ IslandsI.Claim s p := holdsE_tok1

theorem holdsE_keyS {e : Islands2.End (LCode Loc K B)} {s : Slot} {c p : LCode Loc K B} {Q : T} :
    holdsE e iprop(IslandsI.Key s KMode.show c p ∗ Q) ⊢@{T}
      (⌜e = .show s c⌝ ∧ (IslandsI.Key s KMode.show c p ∗ Q)) ∨ (IslandsI.Key s KMode.show c p ∗ holdsE e Q) :=
  holdsE_tok

theorem holdsE_keyO {e : Islands2.End (LCode Loc K B)} {s : Slot} {c p : LCode Loc K B} {Q : T} :
    holdsE e iprop(IslandsI.KeyO s c p ∗ Q) ⊢@{T}
      (⌜e = .key s .own c p⌝ ∧ (IslandsI.KeyO s c p ∗ Q)) ∨ (IslandsI.KeyO s c p ∗ holdsE e Q) :=
  holdsE_tok

end Fp

/-! ## Seated contents -/

/-- The content `σ` at `ℓ` seated at the level `l`. -/
abbrev SeatR (l : ℚ) (σ : Share CAtom K B) (ℓ : Loc) : T := SeatedC l ℓ (σ, ℓ) (rawI σ ℓ)

theorem seatedC_map {l : ℚ} {x : Loc} {c c' : LCode Loc K B} {R P Q : T} (h : R ∗ P ⊢ Q)
    (hc : Islands2.Seat.SeatCodes.cellAt x c → Islands2.Seat.SeatCodes.cellAt x c')
    (hh : ∀ e, Islands2.Seat.SeatCodes.headE c e → Islands2.Seat.SeatCodes.headE c' e) :
    R ∗ SeatedC l x c P ⊢@{T} SeatedC l x c' Q := by
  unfold SeatedC
  iintro ⟨HR, (⟨%h1, HP⟩ | ⟨%e, %l', %p', %h2, HE, HL⟩)⟩
  · ileft; isplit
    · ipureintro; exact hc h1
    · iapply h; isplitl [HR]; iexact HR; iexact HP
  · iright; iexists e, l', p'; isplit
    · ipureintro; exact ⟨hh e h2.1, h2.2⟩
    isplitl [HR HE]
    · iapply (holdsE_mono (e := e) h)
      iapply (holdsE_frame (GF := GF) (C := LCode Loc K B) (e := e) (R := R) (P := P)); isplitl [HR]; iexact HR; iexact HE
    · iexact HL

theorem seatedC_pure {l : ℚ} {x : Loc} {c : LCode Loc K B} {φ : Prop} {P : T} :
    SeatedC l x c iprop(⌜φ⌝ ∧ P) ⊢@{T} ⌜φ⌝ ∧ SeatedC l x c P := by
  unfold SeatedC
  iintro (⟨%h1, %h, HP⟩ | ⟨%e, %l', %p', %h2, HE, HL⟩)
  · isplit; ipureintro; exact h; ileft; isplit; ipureintro; exact h1; iexact HP
  · ihave ⟨%h, HE⟩ := holdsE_pure (GF := GF) (e := e) (φ := φ) (P := P) $$ HE
    isplit; ipureintro; exact h
    iright; iexists e, l', p'; isplit; ipureintro; exact h2; isplitl [HE]; iexact HE; iexact HL

theorem seatR_cell {l : ℚ} (h : CellHead σ) : rawI σ ℓ ⊢@{T} SeatR l σ ℓ := by
  unfold SeatR SeatedC
  iintro HR; ileft; isplit; ipureintro; exact ⟨rfl, h⟩; iexact HR

/-- What a dead end inside a seated place yields back, seated, below after unfolding. -/
abbrev AnsR (l : ℚ) (σ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop(∃ σ', ⌜(σ.pinOf = Option.none ∨ σ'.pinOf = σ.pinOf) ∧ σ'.layout = σ.layout⌝ ∧
    (NLe ((σ', ℓ) : LCode Loc K B) (σ, ℓ) ∗ SeatR l σ' ℓ))

/-- The seated form of `ExhYEx`: the claim or show key carries binding `B₁` and yields seated `rawI_at B₁`. -/
abbrev ExhSYEx (B₁ : Finset Atom) (t : Slot) (q : LCode Loc K B) (A : T) : T :=
  iprop((ClaimIn B₁ t q ∗ (∀ (c₀ : LCode Loc K B) (l₀ : ℚ) (p₀ : LCode Loc K B) (f₀ : Finset (EndC Loc K B)),
      liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ liftI (IslandsTok.LvlR t l₀ p₀) ∗
      SeatedC l₀ (Islands2.Seat.SeatCodes.seat q) c₀ (rawI_at B₁ c₀.1 c₀.2) -∗ A)) ∨
    (∃ p, KeyIn B₁ t .show q p ∗ (∀ (l₀ : ℚ) (p₀ : LCode Loc K B),
      liftI (IslandsTok.LvlR t l₀ p₀) ∗
      SeatedC l₀ (Islands2.Seat.SeatCodes.seat q) q (rawI_at B₁ q.1 q.2) -∗ A)))

/-- A dead claim or lender inside a seated place, with the way to plug back, seated, the content of its island. -/
abbrev DeadIS (l : ℚ) (σ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop(∃ B₁ t q, †t.atom ∗ ExhSYEx B₁ t q (AnsR l σ ℓ))

theorem seatR_ev {l : ℚ} (hnc : ¬ CellHead σ) : SeatR l σ ℓ ⊢@{T} ∃ (e : Islands2.End (LCode Loc K B)) (l' : ℚ)
    (p' : LCode Loc K B), ⌜HeadL σ ℓ e ∧ Islands2.Seat.evSeat e = some ℓ ∧ l < l'⌝ ∧
      (holdsE e (rawI σ ℓ) ∗ liftI (IslandsTok.LvlR e.slot l' p')) := by
  unfold SeatR SeatedC
  iintro (⟨%h, H⟩ | H)
  · exact absurd h.2 hnc
  · iexact H

theorem seatR_of_ev {l l' : ℚ} {e : Islands2.End (LCode Loc K B)} {p' : LCode Loc K B}
    (h : HeadL σ ℓ e ∧ Islands2.Seat.evSeat e = some ℓ ∧ l < l') :
    holdsE e (rawI σ ℓ) ∗ liftI (IslandsTok.LvlR e.slot l' p') ⊢@{T} SeatR l σ ℓ := by
  unfold SeatR SeatedC
  iintro ⟨HE, HL⟩
  iright; iexists e, l', p'; isplit; ipureintro; exact h; isplitl [HE]; iexact HE; iexact HL

theorem dnfGN_all (h : ∀ d, σ.dnfG d = true) : emp ⊢@{T} dnfGN σ := now_intro fun _ => h _

theorem seatR_false {l : ℚ} (h : rawI σ ℓ ⊢@{T} iprop(False)) : SeatR l σ ℓ ⊢@{T} iprop(False) :=
  (seatedC_elim (GF := GF) (C := LCode Loc K B) (P := rawI σ ℓ) (l := l) (x := ℓ) (c := (σ, ℓ))).trans h

theorem seatR_pin_mk {l : ℚ} {x : Nat} {σ₁ : Share CAtom K B} (hx : Mem.addr GF ℓ = x) :
    SeatR l σ₁ ℓ ⊢@{T} SeatR l (.pin x σ₁) ℓ :=
  emp_sep.2.trans (seatedC_map (GF := GF) (l := l) (x := ℓ) (c := (σ₁, ℓ)) (c' := (.pin x σ₁, ℓ)) (R := emp)
    (P := rawI σ₁ ℓ) (Q := rawI (.pin x σ₁) ℓ) (emp_sep.1.trans ((and_intro (pure_intro hx) .rfl).trans
      (rawI_pin_intro (GF := GF) (x := x) (σ := σ₁) (ℓ := ℓ)))) (fun h => ⟨h.1, .pin h.2⟩)
      (fun _ h => HeadL.pin h))

theorem owner_build {C P : Share CAtom K B} {a : CAtom} (hn : ∀ L, σ ≠ .none L) :
    iprop((liftI (Mem.laid ℓ σ.layout) ∗ ownerGuard a.atom σ ∗ IslandsI.KeyO a (C, ℓ) (P, ℓ)) ∗ ownerK a.atom a P σ ℓ)
      ⊢@{T} rawI (.life (.edit C P) a σ) ℓ := by
  iintro ⟨⟨HL, -, HK⟩, HR⟩
  iapply (rawI_owner_intro (GF := GF) (C := C) (P := P) (σ := σ) rfl hn)
  iframe

/-- The continuation of a seated borrower, seated with what the borrower holds of it. -/
abbrev SeatK (l : ℚ) (a : Atom) (s : Slot) (P σ : Share CAtom K B) (ℓ : Loc) : T :=
  SeatedC l ℓ (σ, ℓ) (ownerK a s P σ ℓ)

theorem seatK_rawI {l : ℚ} {a : Atom} {s : Slot} {P : Share CAtom K B} : SeatK l a s P σ ℓ ⊢@{T} SeatR l σ ℓ :=
  emp_sep.2.trans (seatedC_map (GF := GF) (R := iprop(emp)) (emp_sep.1.trans ownerK_rawI) id (fun _ h => h))

theorem seatK_dead {l : ℚ} {a : Atom} {s : Slot} {P : Share CAtom K B} : †a ∗ SeatR l σ ℓ ⊢@{T} SeatK l a s P σ ℓ :=
  seatedC_map (GF := GF) ownerK_dead id (fun _ h => h)

theorem seatK_guard {l : ℚ} {a : Atom} {s : Slot} {P : Share CAtom K B} :
    SeatK l a s P σ ℓ ⊢@{T} ownerGuard a σ ∗ SeatK l a s P σ ℓ := by
  unfold SeatK SeatedC
  iintro (⟨%h1, HO⟩ | ⟨%e, %l', %p', %h2, HE, #HL⟩)
  · ihave ⟨#HG, HO⟩ := ownerK_guard (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HO
    isplitl []; iexact HG; ileft; isplit; ipureintro; exact h1; iexact HO
  · ihave HE := holdsE_mono (e := e) (ownerK_guard (GF := GF) (Loc := Loc) (K := K) (B := B) (a := a) (s := s) (P := P)
      (σ := σ) (ℓ := ℓ)) $$ HE
    ihave ⟨#HG, HE⟩ := holdsE_peel_affine (GF := GF) (e := e) (A := ownerGuard a σ) (P := ownerK a s P σ ℓ) $$ HE
    isplitl []; iexact HG
    iright; iexists e, l', p'; isplit; ipureintro; exact h2; isplitl [HE]; iexact HE; iexact HL

/-- The continuation of a LIVE seated borrower is a loan whose claim is the seat's evidence: its island is above the
    seat's level and below the borrower's. -/
theorem seatK_live {l : ℚ} {a : Atom} {s : Slot} {P : Share CAtom K B} :
    alive a ∗ SeatK l a s P σ ℓ ⊢@{T} ∃ (U : Share CAtom K B) (t : Slot) (lt ls : ℚ),
      ⌜σ = .life .none t U ∧ lt < ls ∧ l < lt⌝ ∧ (IslandsI.Claim t (U, ℓ) ∗
        (Timed.incl a t.atom ∗ liftI (Mem.laid ℓ U.layout) ∗ liftI (IslandsTok.LvlR t lt (U, ℓ)) ∗
          liftI (IslandsTok.LvlR s ls (P, ℓ)))) := by
  unfold SeatK SeatedC
  iintro ⟨#Ha, (⟨%h1, HO⟩ | ⟨%e, %l', %p', %⟨hh, hev, hl⟩, HE, #Hl⟩)⟩
  · ihave ⟨#Hd, HR⟩ := ownerK_notLoan (GF := GF) (a := a) (s := s) (P := P) (σ := σ) (ℓ := ℓ)
      (fun b U e => by subst e; exact (by cases h1.2 : False)) $$ HO
    ihave %f := ((Timed.dead_alive (a := a)).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ [Hd Ha]
    · isplitl []; iexact Hd; iexact Ha
    exact f.elim
  unfold ownerK
  ihave HE := holdsE_or (GF := GF) (e := e) $$ HE
  icases HE with (HE | HE)
  · ihave ⟨#Hd, HE⟩ := holdsE_peel_affine (GF := GF) (e := e) (A := iprop(†a)) (P := rawI σ ℓ) $$ HE
    ihave %f := ((Timed.dead_alive (a := a)).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ [Hd Ha]
    · isplitl []; iexact Hd; iexact Ha
    exact f.elim
  ihave ⟨%t, HE⟩ := holdsE_exists (GF := GF) (e := e) $$ HE
  ihave ⟨%U, HE⟩ := holdsE_exists (GF := GF) (e := e) $$ HE
  ihave ⟨%lt, HE⟩ := holdsE_exists (GF := GF) (e := e) $$ HE
  ihave ⟨%ls, HE⟩ := holdsE_exists (GF := GF) (e := e) $$ HE
  ihave ⟨%⟨he, hlt⟩, HE⟩ := holdsE_pure (GF := GF) (e := e) $$ HE
  subst he
  ihave HE := holdsE_mono (e := e) (P := iprop(Timed.incl a t.atom ∗ liftI (Mem.laid ℓ U.layout) ∗
      IslandsI.Claim t (U, ℓ) ∗ liftI (IslandsTok.LvlR t lt (U, ℓ)) ∗ liftI (IslandsTok.LvlR s ls (P, ℓ))))
    (Q := iprop(Timed.incl a t.atom ∗ liftI (Mem.laid ℓ U.layout) ∗ liftI (IslandsTok.LvlR t lt (U, ℓ)) ∗
      liftI (IslandsTok.LvlR s ls (P, ℓ)) ∗ IslandsI.Claim t (U, ℓ)))
    (by iintro ⟨#H1, #H2, HC, #H3, #H4⟩; iframe HC; iframe H1 H2 H3 H4) $$ HE
  ihave ⟨#H1, HE⟩ := holdsE_peel_affine (GF := GF) (e := e) (A := Timed.incl a t.atom) $$ HE
  ihave ⟨#H2, HE⟩ := holdsE_peel (GF := GF) (e := e) (A := liftI (Mem.laid ℓ U.layout)) only_liftI $$ HE
  ihave ⟨#H3, HE⟩ := holdsE_peel (GF := GF) (e := e) (A := liftI (IslandsTok.LvlR t lt (U, ℓ))) only_liftI $$ HE
  ihave ⟨#H4, HE⟩ := holdsE_peel (GF := GF) (e := e) (A := liftI (IslandsTok.LvlR s ls (P, ℓ))) only_liftI $$ HE
  ihave ⟨%hec, HC⟩ := holdsE_claim (GF := GF) (e := e) (s := t) (p := (U, ℓ)) $$ HE
  subst hec
  ihave #Hl := (show (liftI (IslandsTok.LvlR (Islands2.End.claim t ((U, ℓ) : LCode Loc K B)).slot l' p') : T) ⊢
    liftI (IslandsTok.LvlR t l' p') from .rfl) $$ Hl
  ihave %hag := lvlR_agreeT (GF := GF) (interp' := interpI) (s := t) (l := l') (l' := lt) (p := p') (p' := (U, ℓ))
    $$ [Hl H3]
  · isplitl []; iexact Hl; iexact H3
  obtain ⟨rfl, -⟩ := hag
  iexists U, t, l', ls
  isplit; ipureintro; exact ⟨rfl, hlt, hl⟩
  iframe HC; iframe H1 H2 H3 H4

theorem seatK_mk_live {l : ℚ} {a : Atom} {s t : Slot} {P U : Share CAtom K B} {lt ls : ℚ}
    (h : lt < ls ∧ l < lt) :
    IslandsI.Claim t (U, ℓ) ∗ (Timed.incl a t.atom ∗ liftI (Mem.laid ℓ U.layout) ∗ liftI (IslandsTok.LvlR t lt (U, ℓ)) ∗
      liftI (IslandsTok.LvlR s ls (P, ℓ))) ⊢@{T} SeatK l a s P (.life .none t U) ℓ := by
  unfold SeatK SeatedC
  iintro ⟨HC, #H1, #H2, #H3, #H4⟩
  iright; iexists (.claim t (U, ℓ) : Islands2.End (LCode Loc K B)), lt, (U, ℓ)
  isplit; ipureintro; exact ⟨.claim, rfl, h.2⟩
  isplitl [HC]
  · iapply (holdsE_mono (e := .claim t (U, ℓ)) (ownerK_live (GF := GF) (a := a) (s := s) (P := P) (ℓ := ℓ) h.1))
    iapply (holdsE_mono (e := .claim t (U, ℓ)) (P := iprop(IslandsI.Claim t (U, ℓ) ∗ (Timed.incl a t.atom ∗
        liftI (Mem.laid ℓ U.layout) ∗ liftI (IslandsTok.LvlR t lt (U, ℓ)) ∗ liftI (IslandsTok.LvlR s ls (P, ℓ))))))
    · iintro ⟨HC, #H1, #H2, #H3, #H4⟩; iframe HC; iframe H1 H2 H3 H4
    iapply (holdsE_mono (e := .claim t (U, ℓ)) sep_comm.1)
    iapply (holdsE_frame (GF := GF) (C := LCode Loc K B))
    isplitl []
    · iframe H1 H2 H3 H4
    unfold IslandsI.Claim; iapply (tokT_holdsE (GF := GF) (C := LCode Loc K B)); iexact HC
  · iapply (show (liftI (IslandsTok.LvlR t lt (U, ℓ)) : T) ⊢
      liftI (IslandsTok.LvlR (Islands2.End.claim t ((U, ℓ) : LCode Loc K B)).slot lt (U, ℓ)) from .rfl)
    iexact H3

theorem seatR_owner_dec {l : ℚ} {C P σ' : Share CAtom K B} {a : CAtom} (hnn : ∀ L, σ' ≠ .none L)
    (hnc : ¬ CellHead σ') :
    SeatR l (.life (.edit C P) a σ') ℓ ⊢@{T}
      (liftI (Mem.laid ℓ σ'.layout) ∗ ownerGuard a.atom σ' ∗ IslandsI.KeyO a (C, ℓ) (P, ℓ)) ∗
        SeatK l a.atom a P σ' ℓ := by
  iintro HS
  ihave ⟨%e, %l', %p', %⟨hhd, hev, hl⟩, HE, #Hl⟩ := seatR_ev (GF := GF) (σ := .life (.edit C P) a σ') (ℓ := ℓ) (l := l)
    (fun h => by cases h with | edit h => exact hnc h) $$ HS
  ihave HE := holdsE_mono (e := e) (P := rawI (.life (.edit C P) a σ') ℓ)
    (Q := iprop(liftI (Mem.laid ℓ σ'.layout) ∗ IslandsI.KeyO a (C, ℓ) (P, ℓ) ∗ ownerK a.atom a P σ' ℓ))
    (by rw [rawI_owner hnn]) $$ HE
  ihave ⟨#HL, HE⟩ := holdsE_peel (GF := GF) (e := e) (A := liftI (Mem.laid ℓ σ'.layout))
    (P := iprop(IslandsI.KeyO a (C, ℓ) (P, ℓ) ∗ ownerK a.atom a P σ' ℓ)) only_liftI $$ HE
  ihave HE := holdsE_keyO (GF := GF) (e := e) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) (Q := ownerK a.atom a P σ' ℓ) $$ HE
  icases HE with (⟨%he, HKE⟩ | ⟨HK, HE⟩)
  · subst he; cases hev
  ihave HS : SeatK l a.atom a P σ' ℓ $$ [HE]
  · unfold SeatK SeatedC
    iright; iexists e, l', p'; isplit; ipureintro; exact ⟨headL_owner_inv hhd, hev, hl⟩
    isplitl [HE]; iexact HE; iexact Hl
  ihave ⟨#HG, HS⟩ := seatK_guard (GF := GF) (l := l) (a := a.atom) (s := a) (P := P) (σ := σ') (ℓ := ℓ) $$ HS
  isplitl [HK]
  · isplitl []; iexact HL; isplitl []; iexact HG; iexact HK
  iexact HS

theorem seatR_owner_mk {l : ℚ} {C P σ' : Share CAtom K B} {a : CAtom} (hn : ∀ L, σ' ≠ .none L) :
    (liftI (Mem.laid ℓ σ'.layout) ∗ ownerGuard a.atom σ' ∗ IslandsI.KeyO a (C, ℓ) (P, ℓ)) ∗ SeatK l a.atom a P σ' ℓ ⊢@{T}
      SeatR l (.life (.edit C P) a σ') ℓ :=
  seatedC_map (GF := GF) (l := l) (x := ℓ) (c := (σ', ℓ)) (c' := (.life (.edit C P) a σ', ℓ))
    (owner_build (GF := GF) (C := C) (P := P) (σ := σ') (a := a) (ℓ := ℓ) hn) (fun h => ⟨h.1, .edit h.2⟩)
      (fun _ h => HeadL.owner h)

/-! ## Taking a seated place apart at its head, and back -/

theorem seatR_pin_dec {l : ℚ} {x : Nat} {σ₁ : Share CAtom K B} :
    SeatR l (.pin x σ₁) ℓ ⊢@{T} ⌜Mem.addr GF ℓ = x⌝ ∧ SeatR l σ₁ ℓ := by
  have e1 : rawI (GF := GF) (.pin x σ₁) ℓ = iprop(⌜Mem.addr GF ℓ = x⌝ ∧ rawI σ₁ ℓ) := by rw [rawI]
  iintro HS
  ihave HS := seatedC_mono (GF := GF) (C := LCode Loc K B) (l := l) (x := ℓ) (c := (.pin x σ₁, ℓ))
    (show rawI (GF := GF) (.pin x σ₁) ℓ ⊢ iprop(⌜Mem.addr GF ℓ = x⌝ ∧ rawI σ₁ ℓ) by rw [e1]) $$ HS
  ihave ⟨%hx, HS⟩ := seatedC_pure (GF := GF) (l := l) (x := ℓ) (c := (.pin x σ₁, ℓ)) (φ := Mem.addr GF ℓ = x)
    (P := rawI σ₁ ℓ) $$ HS
  isplit; ipureintro; exact hx
  iapply (seatedC_map (GF := GF) (l := l) (x := ℓ) (c := (.pin x σ₁, ℓ)) (c' := (σ₁, ℓ)) (R := emp)
    (P := rawI σ₁ ℓ) (Q := rawI σ₁ ℓ) emp_sep.1 (fun h => ⟨h.1, by cases h.2 with | pin h => exact h⟩)
      (fun _ h => headL_pin_inv h))
  isplitr; iempintro; iexact HS

theorem seatR_loan_dec {l : ℚ} {a : CAtom} {P : Share CAtom K B} :
    SeatR l (.life .none a P) ℓ ⊢@{T} ∃ (l' : ℚ) (p' : LCode Loc K B), ⌜l < l'⌝ ∧
      (liftI (Mem.laid ℓ P.layout) ∗ IslandsI.Claim a (P, ℓ) ∗ liftI (IslandsTok.LvlR a l' p')) := by
  iintro HS
  ihave ⟨%e, %l', %p', %⟨hhd, hev, hl⟩, HE, #Hl⟩ := seatR_ev (GF := GF) (σ := .life .none a P) (ℓ := ℓ) (l := l)
    (fun h => by cases h) $$ HS
  ihave HE := holdsE_mono (e := e) (P := rawI (.life .none a P) ℓ)
    (Q := iprop(liftI (Mem.laid ℓ P.layout) ∗ IslandsI.Claim a (P, ℓ))) (by rw [rawI_loan]) $$ HE
  ihave ⟨#HL, HE⟩ := holdsE_peel (GF := GF) (e := e) (A := liftI (Mem.laid ℓ P.layout))
    (P := IslandsI.Claim a (P, ℓ)) only_liftI $$ HE
  ihave ⟨%he, HC⟩ := holdsE_claim (GF := GF) (e := e) (s := a) (p := (P, ℓ)) $$ HE
  subst he
  ihave #Hl := (show (liftI (IslandsTok.LvlR (Islands2.End.claim a ((P, ℓ) : LCode Loc K B)).slot l' p') : T) ⊢
    liftI (IslandsTok.LvlR a l' p') from .rfl) $$ Hl
  iexists l', p'
  isplit; ipureintro; exact hl
  isplitl []; iexact HL; isplitl [HC]; iexact HC; iexact Hl

theorem seatR_loan_mk {l l' : ℚ} {a : CAtom} {P : Share CAtom K B} {p' : LCode Loc K B} (h : l < l') :
    liftI (Mem.laid ℓ P.layout) ∗ IslandsI.Claim a (P, ℓ) ∗ liftI (IslandsTok.LvlR a l' p') ⊢@{T}
      SeatR l (.life .none a P) ℓ := by
  iintro ⟨#HL, HC, #Hl⟩
  iapply (seatR_of_ev (GF := GF) (σ := .life .none a P) (ℓ := ℓ) (l := l) (l' := l') (e := .claim a (P, ℓ)) (p' := p')
    ⟨.claim, rfl, h⟩)
  isplitl [HC]
  · iapply (loan_holdsE (GF := GF) (P := P) (L := P.layout) (ℓ := ℓ) rfl); isplitl []; iexact HL; iexact HC
  · iapply (show (liftI (IslandsTok.LvlR a l' p') : T) ⊢
      liftI (IslandsTok.LvlR (Islands2.End.claim a ((P, ℓ) : LCode Loc K B)).slot l' p') from .rfl)
    iexact Hl

theorem holdsE_keyS1 {s : Slot} {c p : LCode Loc K B} :
    IslandsI.Key s KMode.show c p ⊢@{T} holdsE (.show s c) (IslandsI.Key s KMode.show c p) := tokT_holdsE

theorem holdsE_keyE1 {e : Islands2.End (LCode Loc K B)} {s : Slot} {c p : LCode Loc K B} :
    holdsE e (IslandsI.Key s KMode.edit c p) ⊢@{T} ⌜e = .key s .edit c p⌝ ∧ IslandsI.Key s KMode.edit c p := holdsE_tok1

theorem holdsE_keyS1E {e : Islands2.End (LCode Loc K B)} {s : Slot} {c p : LCode Loc K B} :
    holdsE e (IslandsI.Key s KMode.show c p) ⊢@{T} ⌜e = .show s c⌝ ∧ IslandsI.Key s KMode.show c p := holdsE_tok1

/-- A seated lender: its key at the content it shows, and the level of its island above the seat. -/
theorem seatR_show_dec {l : ℚ} {a : CAtom} {R : Share CAtom K B} :
    SeatR l (.life .show a R) ℓ ⊢@{T} ∃ (l' : ℚ) (p' pk : LCode Loc K B), ⌜l < l'⌝ ∧
      (IslandsI.Key a KMode.show (R, ℓ) pk ∗ liftI (IslandsTok.LvlR a l' p')) := by
  iintro HS
  ihave ⟨%e, %l', %p', %⟨-, -, hl⟩, HE, #Hl⟩ := seatR_ev (GF := GF) (σ := .life .show a R) (ℓ := ℓ) (l := l)
    (fun h => by cases h) $$ HS
  ihave HE := holdsE_mono (e := e) (P := rawI (.life .show a R) ℓ)
    (Q := iprop(∃ p, IslandsI.Key a KMode.show ((R, ℓ) : LCode Loc K B) p)) (by rw [rawI_show]) $$ HE
  ihave ⟨%pk, HE⟩ := holdsE_exists (GF := GF) (e := e) $$ HE
  ihave ⟨%he, HK⟩ := holdsE_keyS1E (GF := GF) (e := e) (s := a) (c := (R, ℓ)) (p := pk) $$ HE
  subst he
  ihave #Hl := (show (liftI (IslandsTok.LvlR (Islands2.End.show a ((R, ℓ) : LCode Loc K B)).slot l' p') : T) ⊢
    liftI (IslandsTok.LvlR a l' p') from .rfl) $$ Hl
  iexists l', p', pk
  isplit; ipureintro; exact hl
  isplitl [HK]; iexact HK; iexact Hl

theorem seatR_show_mk {l l' : ℚ} {a : CAtom} {R : Share CAtom K B} {p' pk : LCode Loc K B} (h : l < l') :
    IslandsI.Key a KMode.show (R, ℓ) pk ∗ liftI (IslandsTok.LvlR a l' p') ⊢@{T} SeatR l (.life .show a R) ℓ := by
  iintro ⟨HK, #Hl⟩
  iapply (seatR_of_ev (GF := GF) (σ := .life .show a R) (ℓ := ℓ) (l := l) (l' := l')
    (e := .show a (R, ℓ)) (p' := p') ⟨.show .refl, rfl, h⟩)
  isplitl [HK]
  · iapply (holdsE_mono (e := Islands2.End.show a ((R, ℓ) : LCode Loc K B))
      (P := IslandsI.Key a KMode.show (R, ℓ) pk) (Q := rawI (.life .show a R) ℓ) (by
        rw [rawI_show]; exact exists_intro (Ψ := fun p => IslandsI.Key (GF := GF) a KMode.show ((R, ℓ) : LCode Loc K B) p) pk))
    iapply (holdsE_keyS1 (GF := GF) (s := a) (c := (R, ℓ))
      (p := pk)); iexact HK
  · iapply (show (liftI (IslandsTok.LvlR a l' p') : T) ⊢
      liftI (IslandsTok.LvlR (Islands2.End.show a ((R, ℓ) : LCode Loc K B)).slot l' p') from .rfl)
    iexact Hl

theorem seatR_keyOnly_false {l : ℚ} {C P : Share CAtom K B} {a : CAtom} {L : Layout B} :
    SeatR l (.life (.edit C P) a (.none L)) ℓ ⊢@{T} iprop(False) := by
  iintro HS
  ihave ⟨%e, %l', %p', %⟨hhd, hev, hl⟩, HE, #Hl⟩ := seatR_ev (GF := GF) (σ := .life (.edit C P) a (.none L)) (ℓ := ℓ)
    (l := l) (fun h => by cases h with | edit h => cases h) $$ HS
  ihave HE := holdsE_mono (e := e) (P := rawI (.life (.edit C P) a (.none L)) ℓ)
    (Q := iprop(liftI (Mem.laid ℓ L) ∗ IslandsI.Key a KMode.edit (C, ℓ) (P, ℓ))) (by rw [rawI_edit]) $$ HE
  ihave ⟨#HL, HE⟩ := holdsE_peel (GF := GF) (e := e) (A := liftI (Mem.laid ℓ L))
    (P := IslandsI.Key a KMode.edit (C, ℓ) (P, ℓ)) only_liftI $$ HE
  ihave ⟨%he, HK⟩ := holdsE_keyE1 (GF := GF) (e := e) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) $$ HE
  subst he; cases hev

/-! ## COLLECT, seated -/

section CollectS

variable {Zs : List (FinE Loc K B)} {Ds : List Atom}

theorem holdsE_only {e : EndC Loc K B} {φ : World → EndC Loc K B → Prop} {P : T} :
    holdsE e (only φ P) ⊢@{T} only φ (holdsE e P) := fun _ _ =>
  pure_elim_left fun he => pure_elim_left fun hφ => and_intro (pure_intro hφ) (and_intro (pure_intro he) .rfl)

theorem only_pure_intro {φ : World → EndC Loc K B → Prop} {ψ : Prop} {P : T} :
    iprop(⌜ψ⌝ ∧ only φ P) ⊢@{T} only φ iprop(⌜ψ⌝ ∧ P) :=
  pure_elim_left fun h => only_mono (and_intro (pure_intro h) .rfl)

theorem seatedC_only {φ : World → EndC Loc K B → Prop} {l : ℚ} {x : Loc} {c : LCode Loc K B} {P : T} :
    SeatedC l x c (only φ P) ⊢@{T} only φ (SeatedC l x c P) := by
  unfold SeatedC
  refine (or_elim (only_pure_intro.trans or_intro_l) ?_).trans only_or.2
  refine exists_elim fun e => exists_elim fun l' => exists_elim fun p' => ?_
  refine ((and_mono_right ((sep_mono holdsE_only only_liftI).trans only_sep.2)).trans only_pure_intro).trans ?_
  refine (only_mono ?_).trans or_intro_r
  exact (exists_intro (Ψ := fun p' => iprop(⌜Islands2.Seat.SeatCodes.headE c e ∧ Islands2.Seat.evSeat e = some x ∧
      l < l'⌝ ∧ (holdsE e P ∗ liftI (IslandsTok.LvlR e.slot l' p')))) p').trans
    ((exists_intro (Ψ := fun l' => iprop(∃ p' : LCode Loc K B, ⌜Islands2.Seat.SeatCodes.headE c e ∧
      Islands2.Seat.evSeat e = some x ∧ l < l'⌝ ∧ (holdsE e P ∗ liftI (IslandsTok.LvlR e.slot l' p')))) l').trans
    (exists_intro (Ψ := fun e => iprop(∃ (l' : ℚ) (p' : LCode Loc K B), ⌜Islands2.Seat.SeatCodes.headE c e ∧
      Islands2.Seat.evSeat e = some x ∧ l < l'⌝ ∧ (holdsE e P ∗ liftI (IslandsTok.LvlR e.slot l' p')))) e))

theorem seatedC_atFp {f : Finset (EndC Loc K B)} {l : ℚ} {x : Loc} {c : LCode Loc K B} {P : T} :
    SeatedC l x c (atFp f P) ⊢@{T} only (fun _ e => e ∈ f) (SeatedC l x c P) :=
  (seatedC_mono atFp_only).trans seatedC_only

theorem dlSX_dl0X {t : Slot} {q c : LCode Loc K B} {f : Finset (EndC Loc K B)} :
    DlSX interpI t q c f ⊢@{T} Dl0X interpI t q c f := by
  unfold DlSX Dl0X
  iintro ⟨%l₀, %p₀, H0, -, HS⟩
  isplitl [H0]; iexact H0
  iapply (seatedC_elim (GF := GF) (C := LCode Loc K B)); iexact HS

theorem dlSX_open {t : Slot} {q c : LCode Loc K B} {f : Finset (EndC Loc K B)} :
    DlSX interpI t q c f ⊢@{T} ∃ (l₀ : ℚ) (p₀ : LCode Loc K B), liftI (IslandsTok.LvlR t l₀ p₀) ∗
      SeatedC l₀ (Islands2.Seat.SeatCodes.seat q) c (atFp f (interpI c)) := by
  unfold DlSX
  iintro ⟨%l₀, %p₀, -, HL, HS⟩
  iexists l₀, p₀; iframe HL HS

theorem exhSYEx_mono {B₁ : Finset Atom} {t : Slot} {q : LCode Loc K B} {A B' : T} :
    ExhSYEx B₁ t q A ∗ (A -∗ B') ⊢@{T} ExhSYEx B₁ t q B' := by
  unfold ExhSYEx
  iintro ⟨(⟨HC, HW⟩ | ⟨%p, HK, HW⟩), HAB⟩
  · ileft; iframe HC
    iintro %c₀ %l₀ %p₀ %f₀ H0; iapply HAB; iapply HW; iexact H0
  · iright; iexists p; iframe HK
    iintro %l₀ %p₀ H0; iapply HAB; iapply HW; iexact H0

/-- An unseated way back is a seated one. -/
theorem exhYEx_exhSYEx {B₁ : Finset Atom} {t : Slot} {q : LCode Loc K B} {X Y : T} :
    ExhYEx B₁ t q X ∗ (X -∗ Y) ⊢@{T} ExhSYEx B₁ t q Y := by
  unfold ExhYEx ExhSYEx
  iintro ⟨(⟨HC, HW⟩ | ⟨%p, HK, HW⟩), HXY⟩
  · ileft; iframe HC
    iintro %c₀ %l₀ %p₀ %f₀ ⟨HF, H0, -, HS⟩
    iapply HXY; iapply HW; isplitl [HF]; iexact HF; isplitl [H0]; iexact H0
    iapply (seatedC_elim (GF := GF) (C := LCode Loc K B)); iexact HS
  · iright; iexists p; iframe HK
    iintro %l₀ %p₀ ⟨-, HS⟩
    iapply HXY; iapply HW
    iapply (seatedC_elim (GF := GF) (C := LCode Loc K B)); iexact HS

end CollectS

section DnfEx

variable [IslandsTokBind GF (LCode Loc K B)] [IslandsEx GF (LCode Loc K B) interpI]

/-- The cell case: the seating is the cell, kept by the split. -/
theorem splitWS_cell {l : ℚ} (hc : CellHead σ) : SeatR l σ ℓ ⊢@{T} (dnfGN σ ∗ SeatR l σ ℓ) ∨ DeadIS l σ ℓ := by
  iintro HS
  ihave HR := (seatedC_elim (GF := GF) (C := LCode Loc K B) (P := rawI σ ℓ) (l := l) (x := ℓ) (c := (σ, ℓ))) $$ HS
  ihave Hs := splitWY σ ℓ $$ HR
  icases Hs with (⟨#HD, HR⟩ | ⟨%B₁, %t, %q, #Hd, HC⟩)
  · ileft; isplitl []; iexact HD; iapply (seatR_cell (GF := GF) (σ := σ) (ℓ := ℓ) (l := l) hc); iexact HR
  · iright; iexists B₁, t, q; isplitl []; iexact Hd
    iapply (exhYEx_exhSYEx (B₁ := B₁) (X := AnsD σ ℓ)); isplitl [HC]; iexact HC
    iintro ⟨%σ', %hp, Hle, HR'⟩
    iexists σ'; isplit; ipureintro; exact ⟨hp.1, hp.2.2.2⟩
    isplitl [Hle]; iexact Hle
    rw [rawI_at_empty]
    iapply (seatR_cell (GF := GF) (σ := σ') (ℓ := ℓ) (l := l) (hp.2.1 hc)); iexact HR'

/-- The split of `normSY_ex` for deep normality: `splitWY` with the seating carried. -/
theorem splitWS (l : ℚ) : ∀ (σ : Share CAtom K B) (ℓ : Loc), SeatR l σ ℓ ⊢@{T} (dnfGN σ ∗ SeatR l σ ℓ) ∨ DeadIS l σ ℓ
  | .val k, _ => splitWS_cell (.val k)
  | .empty L, _ => splitWS_cell (.empty L)
  | .tuple σs, _ => splitWS_cell (.tuple σs)
  | .ptr b σ, _ => splitWS_cell (.ptr b σ)
  | .variant b [(n, σs)], _ => splitWS_cell (.variant b n σs)
  | .variant b [], ℓ => (seatR_false (by rw [rawI, rawAltsI])).trans false_elim
  | .variant b (_ :: _ :: _), ℓ => (seatR_false (by rw [rawI, rawAltsI])).trans false_elim
  | .ex xs σ, ℓ => by
    cases σ with
    | variant b alts =>
      cases alts with
      | nil => exact (seatR_false (by rw [rawI_ex_variant, rawAltsI_at]; exact sep_elim_right)).trans false_elim
      | cons p rest =>
        cases rest with
        | nil => rcases p with ⟨n, σs⟩; exact splitWS_cell (.ex (.variant b n σs))
        | cons _ _ => exact (seatR_false (by rw [rawI_ex_variant, rawAltsI_at]; exact sep_elim_right)).trans false_elim
    | _ => exact (seatR_false (by rw [rawI_ex_other (by intro _ _ e; cases e)])).trans false_elim
  | .fn (.decl k) ats b, _ => splitWS_cell (.fn k ats b)
  | .fn (.ty _) _ _, ℓ => (seatR_false (by rw [rawI])).trans false_elim
  | .nom _ _ _ _, ℓ => (seatR_false (by rw [rawI])).trans false_elim
  | .none L, ℓ => emp_sep.2.trans ((sep_mono_left (dnfGN_all fun _ => rfl)).trans or_intro_l)
  | .life (.read _) _ _, ℓ => emp_sep.2.trans ((sep_mono_left (dnfGN_all fun _ => rfl)).trans or_intro_l)
  | .pin x σ₁, ℓ => by
    by_cases hc : CellHead σ₁
    · exact splitWS_cell (.pin hc)
    have e1 : rawI (GF := GF) (.pin x σ₁) ℓ = iprop(⌜Mem.addr GF ℓ = x⌝ ∧ rawI σ₁ ℓ) := by rw [rawI]
    iintro HS
    ihave HS := seatedC_mono (GF := GF) (C := LCode Loc K B) (l := l) (x := ℓ) (c := (.pin x σ₁, ℓ))
      (show rawI (GF := GF) (.pin x σ₁) ℓ ⊢ iprop(⌜Mem.addr GF ℓ = x⌝ ∧ rawI σ₁ ℓ) by rw [e1]) $$ HS
    ihave ⟨%hx, HS⟩ := seatedC_pure (GF := GF) (l := l) (x := ℓ) (c := (.pin x σ₁, ℓ)) (φ := Mem.addr GF ℓ = x)
      (P := rawI σ₁ ℓ) $$ HS
    ihave HS := seatedC_map (GF := GF) (l := l) (x := ℓ) (c := (.pin x σ₁, ℓ)) (c' := (σ₁, ℓ)) (R := emp)
      (P := rawI σ₁ ℓ) (Q := rawI σ₁ ℓ) emp_sep.1 (fun h => ⟨h.1, by cases h.2 with | pin h => exact h⟩)
      (fun _ h => headL_pin_inv h) $$ [HS]
    · isplitr; iempintro; iexact HS
    ihave Hs := splitWS l σ₁ ℓ $$ HS
    have back : ∀ σ', SeatR l σ' ℓ ⊢@{T} SeatR l (.pin x σ') ℓ := fun σ' =>
      emp_sep.2.trans (seatedC_map (GF := GF) (l := l) (x := ℓ) (c := (σ', ℓ)) (c' := (.pin x σ', ℓ)) (R := emp)
        (P := rawI σ' ℓ) (Q := rawI (.pin x σ') ℓ) (emp_sep.1.trans ((and_intro (pure_intro hx) .rfl).trans
          (rawI_pin_intro (GF := GF) (x := x) (σ := σ') (ℓ := ℓ)))) (fun h => ⟨h.1, .pin h.2⟩)
      (fun _ h => HeadL.pin h))
    icases Hs with (⟨#HD, HS⟩ | ⟨%B₁, %t, %q, #Hd, HC⟩)
    · ileft; isplitl []
      · iapply (dnfGN_pin (GF := GF) (Loc := Loc) (K := K) (B := B)).2; iexact HD
      · iapply (back σ₁); iexact HS
    iright; iexists B₁, t, q
    isplitl []; iexact Hd
    iapply (exhSYEx_mono (B₁ := B₁) (A := AnsR l σ₁ ℓ))
    isplitl [HC]; iexact HC
    iintro ⟨%σ', %hp, Hle, HR'⟩
    iexists .pin x σ'
    isplit
    · ipureintro; exact ⟨.inr rfl, by simp only [Share.layout]; exact hp.2⟩
    isplitl [Hle]
    · iapply (nle_pin (GF := GF) (y := x) (σ' := σ') (σ := σ₁) (ℓ := ℓ)); iexact Hle
    iapply (back σ'); iexact HR'
  | .life .none a P, ℓ => by
    iintro HS
    ihave Hc := (dead_or_alive (a := a.atom) : emp ⊢@{T} †a.atom ∨ alive a.atom) $$ []
    · iempintro
    icases Hc with (#Hd | #Ha)
    rotate_left
    · ileft; isplitl []
      · iapply (dnfGN_loan (GF := GF) (Loc := Loc) (K := K) (B := B)).2; iexact Ha
      · iexact HS
    ihave ⟨%e, %l', %p', %⟨hhd, hev, hl⟩, HE, #Hl⟩ := seatR_ev (GF := GF) (σ := .life .none a P) (ℓ := ℓ) (l := l)
      (fun h => by cases h) $$ HS
    ihave HE := holdsE_mono (e := e) (P := rawI (.life .none a P) ℓ)
      (Q := iprop(liftI (Mem.laid ℓ P.layout) ∗ IslandsI.Claim a (P, ℓ))) (by rw [rawI_loan]) $$ HE
    ihave ⟨#HL, HE⟩ := holdsE_peel (GF := GF) (e := e) (A := liftI (Mem.laid ℓ P.layout))
      (P := IslandsI.Claim a (P, ℓ)) only_liftI $$ HE
    ihave ⟨%he, HC⟩ := holdsE_claim (GF := GF) (e := e) (s := a) (p := (P, ℓ)) $$ HE
    subst he
    ihave #Hl := (show (liftI (IslandsTok.LvlR (Islands2.End.claim a ((P, ℓ) : LCode Loc K B)).slot l' p') : T) ⊢
      liftI (IslandsTok.LvlR a l' p') from .rfl) $$ Hl
    iright; iexists ∅, a, (P, ℓ)
    isplitl []; iexact Hd
    unfold ExhSYEx; ileft; rw [claimIn_empty]; iframe HC
    iintro %c₀ %l₀ %p₀ %f₀ ⟨HF, H0, #Hl0, HS0⟩
    ihave %hag := lvlR_agreeT (GF := GF) (s := a) (l := l') (l' := l₀) (p := p') (p' := p₀) $$ [Hl Hl0]
    · isplitl []; iexact Hl; iexact Hl0
    ihave ⟨%hc, H0⟩ := leU_locLay (GF := GF) (c₀ := c₀) (P := P) (ℓ := ℓ) $$ H0
    obtain ⟨σ₀, ℓ₀⟩ := c₀
    obtain ⟨hl0, hy⟩ := hc
    simp only at hl0 hy
    subst hl0
    iexists σ₀
    isplit
    · ipureintro; exact ⟨.inl rfl, by simp only [Share.layout]; exact hy⟩
    isplitl [HF H0]
    · iapply (nle_pull (GF := GF) (t := a) (P := P) (ℓ := ℓ₀) (c₀ := (σ₀, ℓ₀)) (f := f₀)); iframe Hd HF H0
    · rw [rawI_at_empty]
      iapply (seatedC_lower (GF := GF) (C := LCode Loc K B) (P := rawI σ₀ ℓ₀) (l := l₀) (l₁ := l) (x := ℓ₀)
        (c := (σ₀, ℓ₀)) (by rw [← hag.1]; exact le_of_lt hl))
      iexact HS0
  | .life .show a R, ℓ => by
    iintro HS
    ihave Hc := (dead_or_alive (a := a.atom) : emp ⊢@{T} †a.atom ∨ alive a.atom) $$ []
    · iempintro
    icases Hc with (#Hd | #Ha)
    rotate_left
    · ileft; isplitl []
      · iapply (dnfGN_show (GF := GF) (Loc := Loc) (K := K) (B := B)).2; iexact Ha
      · iexact HS
    ihave ⟨%l', %p', %pk, %hl, HK, #Hl⟩ :=
      seatR_show_dec (GF := GF) (l := l) (a := a) (R := R) (ℓ := ℓ) $$ HS
    iright; iexists ∅, a, (R, ℓ)
    isplitl []; iexact Hd
    unfold ExhSYEx
    iright; iexists pk
    rw [keyIn_empty]
    iframe HK
    iintro %l₀ %p₀ ⟨#Hl0, HA⟩
    ihave %hag := lvlR_agreeT (GF := GF) (interp' := interpI) (s := a) (l := l') (l' := l₀) (p := p') (p' := p₀) $$ [Hl Hl0]
    · isplitl []; iexact Hl; iexact Hl0
    obtain ⟨hl0, -⟩ := hag
    subst hl0
    iexists R
    isplit; ipureintro; exact ⟨.inl rfl, rfl⟩
    isplitl []
    · iapply (nle_lendDead (GF := GF) (s := a) (X := R) (ℓ := ℓ)); iexact Hd
    rw [rawI_at_empty]
    iapply (seatedC_lower (GF := GF) (C := LCode Loc K B) (P := rawI R ℓ) (x := ℓ) (c := (R, ℓ))
      (l := l') (l₁ := l) (le_of_lt hl)); iexact HA
  | .life (.edit C P) a σ', ℓ => by
    by_cases hn : ∃ L, σ' = .none L
    · obtain ⟨L, rfl⟩ := hn
      exact emp_sep.2.trans ((sep_mono_left (dnfGN_all fun _ => by simp [Share.dnfG])).trans or_intro_l)
    by_cases hc : CellHead σ'
    · exact splitWS_cell (.edit hc)
    have hnn : ∀ L, σ' ≠ .none L := fun L e => hn ⟨L, e⟩
    iintro HS
    ihave Hal := (Timed.dead_or_alive (a := a.atom) : emp ⊢@{T} _) $$ []
    · iempintro
    icases Hal with (#Ha | #Ha)
    rotate_left
    · ileft; isplitl []
      · iapply (dnfGN_edit_alive (GF := GF) (Loc := Loc) (C := C) (P := P) (σ := σ')); iexact Ha
      · iexact HS
    ihave ⟨⟨#HL, #HG, HK⟩, HS⟩ := seatR_owner_dec (GF := GF) (l := l) (C := C) (P := P) (σ' := σ')
      (a := a) (ℓ := ℓ) hnn hc $$ HS
    ihave HS' := seatK_rawI (GF := GF) (l := l) (a := a.atom) (s := a) (P := P) (σ := σ') (ℓ := ℓ) $$ HS
    ihave Hs := splitWS l σ' ℓ $$ HS'
    icases Hs with (⟨#HD, HS'⟩ | ⟨%B₁, %t, %q, #Hd, HC⟩)
    · ileft; isplitl []
      · iapply (dnfGN_edit_cont (GF := GF) (Loc := Loc) (C := C) (P := P) (a := a)); iexact HD
      iapply (seatR_owner_mk (GF := GF) (l := l) (C := C) (P := P) (σ' := σ') (a := a) (ℓ := ℓ) hnn)
      isplitl [HK]
      · isplitl []; iexact HL; isplitl []; iexact HG; iexact HK
      · iapply (seatK_dead (GF := GF) (l := l) (a := a.atom) (s := a) (P := P) (σ := σ') (ℓ := ℓ)); isplitl []; iexact Ha; iexact HS'
    iright; iexists B₁, t, q
    isplitl []; iexact Hd
    iapply (exhSYEx_mono (B₁ := B₁) (A := AnsR l σ' ℓ))
    isplitl [HC]; iexact HC
    iintro ⟨%σ'', %hp, Hle, HR'⟩
    have hy := hp.2
    iexists .life (.edit C P) a (.pin (Mem.addr GF ℓ) σ'')
    isplit
    · ipureintro; exact ⟨.inl rfl, by simp only [Share.layout]; exact hy⟩
    isplitl [Hle]
    · iapply (nle_editK (GF := GF) (C := C) (P := P) (e := a) (X' := .pin (Mem.addr GF ℓ) σ'') (X := σ') (ℓ := ℓ)
        (isNone_eq_false hnn))
      isplitl []; iexact Ha
      iapply (nle_pinL (GF := GF) (y := Mem.addr GF ℓ) (σ' := σ'') (σ := σ') (ℓ := ℓ)); iexact Hle
    iapply (seatR_owner_mk (GF := GF) (l := l) (C := C) (P := P) (σ' := .pin (Mem.addr GF ℓ) σ'') (a := a) (ℓ := ℓ)
      (fun _ e => by cases e))
    isplitl [HK]
    · isplitl []; simp only [Share.layout_pin]; rw [hy]; iexact HL
      isplitl []; unfold ownerGuard; ileft; iexact Ha
      iexact HK
    · iapply (seatK_dead (GF := GF) (l := l) (a := a.atom) (s := a) (P := P) (σ := .pin (Mem.addr GF ℓ) σ'') (ℓ := ℓ))
      isplitl []; iexact Ha
      iapply (seatR_pin_mk (GF := GF) (l := l) (x := Mem.addr GF ℓ) (σ₁ := σ'') (ℓ := ℓ) rfl); iexact HR'
termination_by σ => 3 * σ.size
decreasing_by all_goals simp only [Share.size]; omega

/-- The cell case of the strip: `stripWY` keeps a cell head. -/
theorem stripWS_cell {l : ℚ} (hc : CellHead σ) : dnfGN σ ∗ SeatR l σ ℓ ⊢@{T}
    upd iprop(∃ σ₀, NLe ((σ₀, ℓ) : LCode Loc K B) (σ, ℓ) ∗ dnfN σ₀ ∗ SeatR l σ₀ ℓ) := by
  iintro ⟨#HD, HS⟩
  ihave HR := (seatedC_elim (GF := GF) (C := LCode Loc K B) (P := rawI σ ℓ) (l := l) (x := ℓ) (c := (σ, ℓ))) $$ HS
  ihave HS := stripWY σ ℓ $$ [HR]
  · isplitl []; iexact HD; iexact HR
  imod HS with ⟨%σ₀, %hp, Hle, #HD', HR⟩
  imodintro
  iexists σ₀
  isplitl [Hle]; iexact Hle
  isplitl []; iexact HD'
  iapply (seatR_cell (GF := GF) (σ := σ₀) (ℓ := ℓ) (l := l) (hp.2.1 hc)); iexact HR

theorem stripWS_keep {l : ℚ} (h : dnfGN σ ⊢@{T} dnfN σ) : dnfGN σ ∗ SeatR l σ ℓ ⊢@{T}
    upd iprop(∃ σ₀, NLe ((σ₀, ℓ) : LCode Loc K B) (σ, ℓ) ∗ dnfN σ₀ ∗ SeatR l σ₀ ℓ) := by
  iintro ⟨#HD, HS⟩
  imodintro
  iexists σ
  isplitl []; iapply (nle_refl (GF := GF) (c := ((σ, ℓ) : LCode Loc K B))); iempintro
  isplitl []; iapply h; iexact HD
  iexact HS

/-- The strip of the dead borrowers' keys, with the seating carried. -/
theorem stripWS (l : ℚ) : ∀ (σ : Share CAtom K B) (ℓ : Loc), dnfGN σ ∗ SeatR l σ ℓ ⊢@{T}
    upd iprop(∃ σ₀, NLe ((σ₀, ℓ) : LCode Loc K B) (σ, ℓ) ∗ dnfN σ₀ ∗ SeatR l σ₀ ℓ)
  | .val k, _ => stripWS_cell (.val k)
  | .empty L, _ => stripWS_cell (.empty L)
  | .tuple σs, _ => stripWS_cell (.tuple σs)
  | .ptr b σ, _ => stripWS_cell (.ptr b σ)
  | .variant b [(n, σs)], _ => stripWS_cell (.variant b n σs)
  | .variant b [], ℓ => sep_elim_right.trans ((seatR_false (by rw [rawI, rawAltsI])).trans false_elim)
  | .variant b (_ :: _ :: _), ℓ => sep_elim_right.trans ((seatR_false (by rw [rawI, rawAltsI])).trans false_elim)
  | .ex xs σ, ℓ => by
    cases σ with
    | variant b alts =>
      cases alts with
      | nil => exact sep_elim_right.trans ((seatR_false (by rw [rawI_ex_variant, rawAltsI_at]; exact sep_elim_right)).trans false_elim)
      | cons p rest =>
        cases rest with
        | nil => rcases p with ⟨n, σs⟩; exact stripWS_cell (.ex (.variant b n σs))
        | cons _ _ => exact sep_elim_right.trans ((seatR_false (by rw [rawI_ex_variant, rawAltsI_at]; exact sep_elim_right)).trans false_elim)
    | _ => exact sep_elim_right.trans ((seatR_false (by rw [rawI_ex_other (by intro _ _ e; cases e)])).trans false_elim)
  | .fn (.decl k) ats b, _ => stripWS_cell (.fn k ats b)
  | .fn (.ty _) _ _, ℓ => sep_elim_right.trans ((seatR_false (by rw [rawI])).trans false_elim)
  | .nom _ _ _ _, ℓ => sep_elim_right.trans ((seatR_false (by rw [rawI])).trans false_elim)
  | .none L, ℓ => stripWS_keep ((emp_sep.2.trans (sep_mono_left (dnfN_of fun _ => rfl))).trans sep_elim_left)
  | .life (.read _) _ _, ℓ => stripWS_keep ((emp_sep.2.trans (sep_mono_left (dnfN_of fun _ => rfl))).trans sep_elim_left)
  | .life .none a P, ℓ => stripWS_keep ((dnfGN_loan (GF := GF) (Loc := Loc) (K := K) (B := B)).1.trans
      (dnfN_loan (GF := GF) (Loc := Loc) (K := K) (B := B)).2)
  | .life .show a P, ℓ => stripWS_keep ((dnfGN_show (GF := GF) (Loc := Loc) (K := K) (B := B)).1.trans
      (dnfN_show (GF := GF) (Loc := Loc) (K := K) (B := B)).2)
  | .pin x σ₁, ℓ => by
    by_cases hc : CellHead σ₁
    · exact stripWS_cell (.pin hc)
    iintro ⟨#HD, HS⟩
    ihave ⟨%hx, HS⟩ := seatR_pin_dec (GF := GF) (l := l) (x := x) (σ₁ := σ₁) (ℓ := ℓ) $$ HS
    ihave HS := stripWS l σ₁ ℓ $$ [HS]
    · isplitl []; iapply (dnfGN_pin (GF := GF) (Loc := Loc) (K := K) (B := B)).1; iexact HD
      iexact HS
    imod HS with ⟨%σ₀, Hle, #HD', HS⟩
    imodintro; iexists .pin x σ₀
    isplitl [Hle]; iapply (nle_pin (GF := GF) (y := x) (σ' := σ₀) (σ := σ₁) (ℓ := ℓ)); iexact Hle
    isplitl []; iapply (dnfN_pin (GF := GF) (Loc := Loc) (K := K) (B := B)).2; iexact HD'
    iapply (seatR_pin_mk (GF := GF) (l := l) (x := x) (σ₁ := σ₀) (ℓ := ℓ) hx); iexact HS
  | .life (.edit C P) a σ', ℓ => by
    by_cases hn : ∃ L, σ' = .none L
    · obtain ⟨L, rfl⟩ := hn
      exact stripWS_keep ((emp_sep.2.trans (sep_mono_left (dnfN_of fun _ => by simp [Share.dnf]))).trans sep_elim_left)
    by_cases hc : CellHead σ'
    · exact stripWS_cell (.edit hc)
    have hnn : ∀ L, σ' ≠ .none L := fun L e => hn ⟨L, e⟩
    iintro ⟨#HD, HS⟩
    ihave ⟨⟨#HL, #HG, HK⟩, HS⟩ := seatR_owner_dec (GF := GF) (l := l) (C := C) (P := P) (σ' := σ')
      (a := a) (ℓ := ℓ) hnn hc $$ HS
    ihave Hal := (Timed.dead_or_alive (a := a.atom) : emp ⊢@{T} _) $$ []
    · iempintro
    icases Hal with (#Ha | #Ha)
    rotate_left
    · ihave #Hv := owner_vacant (GF := GF) (Loc := Loc) (a := a.atom) (σ' := σ') $$ []
      · isplitl []; iexact Ha; iexact HG
      imodintro; iexists .life (.edit C P) a σ'
      isplitl []; iapply (nle_refl (GF := GF) (c := ((Share.life (.edit C P) a σ', ℓ) : LCode Loc K B))); iempintro
      isplitl []
      · iapply (dnfN_edit_alive (GF := GF) (Loc := Loc) (C := C) (P := P) (σ := σ')); isplitl []; iexact Ha; iexact Hv
      iapply (seatR_owner_mk (GF := GF) (l := l) (C := C) (P := P) (σ' := σ') (a := a) (ℓ := ℓ) hnn)
      isplitl [HK]
      · isplitl []; iexact HL; isplitl []; iexact HG; iexact HK
      · iexact HS
    ihave HX := owner_drop_dead (GF := GF) (s := a) (C := C) (P := P) (ℓ := ℓ) $$ [HK]
    · isplitl []; iexact Ha; iexact HK
    ihave HS := seatK_rawI (GF := GF) (l := l) (a := a.atom) (s := a) (P := P) (σ := σ') (ℓ := ℓ) $$ HS
    ihave HS := stripWS l σ' ℓ $$ [HS]
    · isplitl []
      · iapply (dnfGN_edit_dead (GF := GF) (Loc := Loc) (C := C) (P := P) (a := a) (σ := σ')); isplitl []; iexact HD; iexact Ha
      iexact HS
    imod HX
    imod HS with ⟨%σ₀, Hle, #HD', HS⟩
    imodintro; iexists σ₀
    isplitl [Hle]
    · iapply (nle_trans (GF := GF) (c' := ((σ', ℓ) : LCode Loc K B))); isplitl [Hle]; iexact Hle
      iapply (nle_editDead (GF := GF) (C := C) (P := P) (e := a) (X := σ') (ℓ := ℓ)); iexact Ha
    isplitl []; iexact HD'; iexact HS
termination_by σ => 3 * σ.size
decreasing_by all_goals simp only [Share.size]; omega

/-- The split `normSY_ex` asks for deep normality (supporting dead claims/shows under `.ex`). -/
theorem rawI_dnf_splitSYEx (l : ℚ) :
    NormSplitSYEx (GF := GF) (fun B₀ (c : LCode Loc K B) => rawI_at (GF := GF) (Loc := Loc) (K := K) (B := B) B₀ c.1 c.2) dnfT l := by
  rintro ⟨σ, ℓ⟩
  simp only [rawI_at_empty]
  iintro HS
  ihave Hs := splitWS l σ ℓ $$ HS
  iexists (σ, ℓ)
  isplitl []
  · rw [← nle_eq_nleU]; iapply (nle_refl (GF := GF) (c := ((σ, ℓ) : LCode Loc K B))); iempintro
  icases Hs with (⟨#HD, HS⟩ | ⟨%B₁, %t, %q, #Hd, HC⟩)
  · ileft; isplitl []; unfold dnfGN dnfT; iexact HD; iexact HS
  iright; iexists B₁, t, q
  isplitl []; iexact Hd
  unfold ExhSYEx
  icases HC with (⟨HC, HW⟩ | ⟨%p, HK, HW⟩)
  · ileft; iframe HC
    iintro %c₀ %l₀ %p₀ %f₀ H0
    ihave ⟨%σ', -, Hle, HS'⟩ := HW $$ %c₀ %l₀ %p₀ %f₀ H0
    iexists (σ', ℓ)
    isplitl [Hle]; rw [← nle_eq_nleU]; iexact Hle; iexact HS'
  · iright; iexists p; iframe HK
    iintro %l₀ %p₀ H0
    ihave ⟨%σ', -, Hle, HS'⟩ := HW $$ %l₀ %p₀ H0
    iexists (σ', ℓ)
    isplitl [Hle]; rw [← nle_eq_nleU]; iexact Hle; iexact HS'

theorem _root_.BorrowCheck.BL.Share.dnf_whnf_unpin {A K B : Type} [Leaf K B] {d : A → Bool} :
    ∀ (σ : Share A K B), σ.dnf d = true → ¬ σ.unpin.Void → σ.unpin.Whnf d
  | .pin x σ, h, hv => by
    simp only [Share.unpin, Share.dnf] at h hv ⊢; exact Share.dnf_whnf_unpin σ h hv
  | .life π a σ, h, hv => by
    cases π with
    | none => simp_all [Share.unpin, Share.dnf, Share.Whnf, Share.Surface, Share.OwnerGap]
    | «show» => simp_all [Share.unpin, Share.dnf, Share.Whnf, Share.Surface, Share.OwnerGap]
    | read U =>
      cases σ <;> cases ha : d a <;>
        simp_all [Share.unpin, Share.dnf, Share.Whnf, Share.Surface, Share.OwnerGap, Share.silent, Share.Void]
    | edit C P =>
      cases σ <;> cases ha : d a <;>
        simp_all [Share.unpin, Share.dnf, Share.Whnf, Share.Surface, Share.OwnerGap, Share.silent]
  | .val _, _, _ | .empty _, _, _ | .tuple _, _, _ | .variant _ _, _, _ | .ptr _ _, _, _ | .none _, _, _
  | .nom _ _ _ _, _, _ | .fn _ _ _, _, _ | .ex _ _, _, _ => by
    simp [Share.unpin, Share.Whnf, Share.Surface, Share.OwnerGap]

theorem dnfN_whnfN_unpin (hv : ¬ σ.unpin.Void) : dnfN σ ⊢@{T} whnfN σ.unpin :=
  now_mono fun _ h => Share.dnf_whnf_unpin σ h hv

theorem dnfN_whnfN_np (hp : ∀ x υ, σ ≠ .pin x υ) (hv : ¬ σ.Void) : dnfN σ ⊢@{T} whnfN σ := by
  have hu : σ.unpin = σ := ResCore.unpin_of_not_pin hp
  have := dnfN_whnfN_unpin (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) (by rwa [hu]); rwa [hu] at this

/-- UNF-FLAT on a place: a deeply normal witness, no pin on top and not void, whose unfolding is head-normal and
    below the type. -/
theorem own_dnfW [IslandsFin GF (LCode Loc K B) interpI] : ownI τ ℓ ⊢@{T} upd iprop(∃ σ r Zs Ds,
    ⌜(∀ x υ, σ ≠ .pin x υ) ∧ ¬ σ.Void ∧
      Islands2.Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σ, ℓ) : LCode Loc K B) (r, ℓ) ∧
      ∃ d : CAtom → Bool, (∀ e : Slot, e.atom ∈ Ds → d e = true) ∧ σ.dnf d = true⌝ ∧
    (now (fun w : World => ∀ m ∈ Ds, m ∈ w.dead) ∗ evLog Zs Ds ∗ leF ((r, ℓ) : LCode Loc K B) (τ, ℓ) ∗
      whnfN r ∗ rawI σ ℓ)) := by
  iintro HO
  imod own_dnfP (GF := GF) (τ := τ) (ℓ := ℓ) $$ HO with ⟨%σ, %hp, HS, #HD, HR⟩
  by_cases hv : σ.Void
  · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR
  ihave #HW := dnfN_whnfN_np (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) hp hv $$ HD
  ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ) (ℓ := ℓ) hp $$ [HS]
  · isplitl [HS]; iexact HS; isplitl []; iexact HD; iexact HW
  ihave %hd := deaths_dnf (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) (Ds := Ds) $$ [HDs]
  · isplitl []; iexact HDs; iexact HD
  imodintro
  iexists σ, r, Zs, Ds
  isplit; ipureintro; exact ⟨hp, hv, hu, hd⟩
  isplitl []; iexact HDs
  isplitl [HE]; iexact HE
  isplitl []; iexact Hle
  isplitl []; iexact Hr
  iexact HR

/-- H: the fields of a tuple read at the tuple's unfolding fieldwise, each through the same log. -/
theorem satFs_of_unf {σs ρs τs : List (Share CAtom K B)} {f : Nat → Loc} {Zs : LogL Loc K B} {Ds : List Atom}
    [Persistent (evLog (GF := GF) Zs Ds : T)] [Affine (evLog (GF := GF) Zs Ds : T)] (hl : ρs.length = σs.length)
    (hs : ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length),
      Islands2.Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σs[i], f i) : LCode Loc K B) (ρs[i], f i)) :
    evLog (GF := GF) Zs Ds ∗ ([∗list] i ↦ ρ;τ ∈ ρs;τs, leF ((ρ, f i) : LCode Loc K B) (τ, f i)) ⊢@{T}
      [∗list] i ↦ σ;τ ∈ σs;τs, SatF ((σ, f i) : LCode Loc K B) (τ, f i) := by
  induction σs generalizing ρs τs f with
  | nil =>
    cases ρs with
    | cons _ _ => simp at hl
    | nil =>
      cases τs with
      | nil => iintro ⟨-, -⟩; iapply BigSepL2.bigSepL2_nil.2; iempintro
      | cons _ _ => iintro ⟨-, H⟩; ihave %h := BigSepL2.bigSepL2_nil_inv_left $$ H; cases h
  | cons σ σs ih =>
    cases ρs with
    | nil => simp at hl
    | cons ρ ρs =>
    cases τs with
    | nil => iintro ⟨-, H⟩; ihave %h := BigSepL2.bigSepL2_nil_inv_right $$ H; cases h
    | cons τ τs =>
    have ih' := ih (ρs := ρs) (τs := τs) (f := fun i => f (i + 1)) (by simpa using hl)
      (fun i h₁ h₂ => hs (i + 1) (by simpa using h₁) (by simpa using h₂))
    iintro ⟨#HE, HL⟩
    ihave ⟨HL0, HLs⟩ := (BigSepL2.bigSepL2_cons (Φ := fun i ρ τ => leF (GF := GF) ((ρ, f i) : LCode Loc K B) (τ, f i))).1 $$ HL
    iapply (BigSepL2.bigSepL2_cons (Φ := fun i σ τ => SatF (GF := GF) ((σ, f i) : LCode Loc K B) (τ, f i))).2
    isplitl [HL0]
    · unfold SatF
      iexists ((ρ, f 0) : LCode Loc K B), Zs, Ds
      isplit; ipureintro; exact hs 0 (by simp) (by simp)
      isplitl []; iexact HE; iexact HL0
    · iapply ih'; isplitl []; iexact HE; iexact HLs

/-- Open a place of an openable mutable borrow type on its deeply normal witness: the witness is an openable borrow
    whose content unfolds below the type's. -/
theorem edit_dnf_open [IslandsFin GF (LCode Loc K B) interpI] {C P : Share CAtom K B} {a : CAtom} {L : Layout B} :
    openable a.atom ∗ ownI (.life (.edit C P) a (.none L)) ℓ ⊢@{T}
      upd iprop(∃ C₁ P₁ a₁ σ₁, ⌜σ₁.layout = L⌝ ∧ (openable a₁.atom ∗ SatF (C₁, ℓ) (C, ℓ) ∗ fundedF (σ₁, ℓ) ∗
        (∀ C'', leF (.life (.edit C'' P₁) a₁ (.none L), ℓ) (.life (.edit C'' P) a (.none L), ℓ)) ∗
        rawI (.life (.edit C₁ P₁) a₁ σ₁) ℓ)) := by
  iintro ⟨#Ha, HO⟩
  imod own_dnfP (GF := GF) (τ := .life (.edit C P) a (.none L)) (ℓ := ℓ) $$ HO with ⟨%σ, %hp, HS, #HD, HR⟩
  by_cases hv : σ.Void
  · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR
  ihave #HW := dnfN_whnfN_np (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) hp hv $$ HD
  ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ) (ℓ := ℓ) hp $$ [HS]
  · isplitl [HS]; iexact HS; isplitl []; iexact HD; iexact HW
  ihave %hd := deaths_dnf (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) (Ds := Ds) $$ [HDs]
  · isplitl []; iexact HDs; iexact HD
  obtain ⟨d, hD, hn⟩ := hd
  ihave Hi := leF_edit_whnf_open (GF := GF) (σ := r) (C := C) (P := P) (a := a) (L := L) (ℓ := ℓ) $$ []
  · isplitl []; iexact Ha
    isplitl [] <;> iassumption
  icases Hi with (HV | ⟨%C₁, %P₁, %a₁, %σ₁, %e, #Ha₁, #HC, #HFc, Hb⟩)
  · iexfalso; icases HV with %hv'
    exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode Loc K B)) hD hp hn hu hv') hv
  obtain ⟨rfl, hl₁⟩ := e
  ihave #Hal₁ := (Timed.openable_alive (a := a₁.atom) : _ ⊢@{T} _) $$ Ha₁
  ihave %ha₁ := alive_not_mem (GF := GF) (Loc := Loc) (K := K) (B := B) (a := a₁.atom) (Ds := Ds) $$ [Hal₁ HDs]
  · isplitl []; iexact Hal₁; iexact HDs
  obtain ⟨C₀, rfl, hC⟩ := ResCore.ResLaws.edit_dnf hD hp hn hu ha₁
  imodintro
  iexists C₀, P₁, a₁, σ₁
  isplit; ipureintro; exact hl₁
  isplitl []; iexact Ha₁
  isplitl [HE]
  · unfold SatF
    iexists ((C₁, ℓ) : LCode Loc K B), Zs, Ds
    isplit; ipureintro; exact hC
    isplitl [HE]; iexact HE; iexact HC
  isplitl []; iexact HFc
  isplitl [Hb]; iexact Hb
  iexact HR

/-- Open a place of a variant type: its tag cell says some alternative `n`, and its fields have the types of
    that alternative. -/
theorem open_variant [IslandsFin GF (LCode Loc K B) interpI] {b : B} {alts : List (Nat × List (Share CAtom K B))} :
    ownI (.variant b alts) ℓ ⊢@{T} upd iprop(∃ n τs, ⌜(n, τs) ∈ alts⌝ ∧
      (liftI (Mem.cnode ℓ b n τs.length) ∗ ownsI τs (Mem.cfield GF ℓ n))) := by
  iintro HO
  imod own_dnfP (GF := GF) (τ := .variant b alts) (ℓ := ℓ) $$ HO with ⟨%σ, %hp, HS, #HD, HR⟩
  by_cases hv : σ.Void
  · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR
  ihave #HW := dnfN_whnfN_np (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) hp hv $$ HD
  ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ) (ℓ := ℓ) hp $$ [HS]
  · isplitl [HS]; iexact HS; isplitl []; iexact HD; iexact HW
  ihave %hd := deaths_dnf (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ) (Ds := Ds) $$ [HDs]
  · isplitl []; iexact HDs; iexact HD
  obtain ⟨d, hD, hn⟩ := hd
  ihave %hc := leF_variant_whnf (GF := GF) (σ := r) (b := b) (alts' := alts) (ℓ := ℓ) $$ [Hle Hr]
  · isplitl [] <;> iassumption
  rcases hc with hv' | ⟨alts₀, rfl⟩
  · exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode Loc K B)) hD hp hn hu hv') hv
  obtain ⟨alts', rfl⟩ := ResCore.ResLaws.variant_dnf (R := ((Share.variant b alts₀, ℓ) : LCode Loc K B)) hD hp hn hu rfl
  have := fun t c f => IslandsG.fin_persistent (interp := interpI) (GF := GF) (C := LCode Loc K B) t c f
  have : Persistent (evLog (GF := GF) Zs Ds : T) := by unfold evLog evFin; infer_instance
  have : Affine (evLog (GF := GF) Zs Ds : T) := by unfold evLog; infer_instance
  rw [rawI]
  ihave ⟨%n, %σs, %hm, Hn, HF⟩ := rawAltsI_elim (GF := GF) (b := b) (ℓ := ℓ) (alts := alts') $$ HR
  rcases ResCore.ResLaws.inv_variant hu with e | ⟨n₁, σs₁, ρs, e₁, e, hl, hs⟩
  · simp only [Prod.mk.injEq, Share.variant.injEq, true_and, and_true] at e
    subst e
    ihave ⟨%τs, %hm', #Ht⟩ := leF_variant_alt (GF := GF) (ℓ' := Mem.cfield GF ℓ n 0) hm $$ Hle
    ihave %hl := leF_tuple_len (GF := GF) (σs := σs) (τs := τs) (ℓ := Mem.cfield GF ℓ n 0) $$ Ht
    imodintro
    iexists n, τs
    isplit; ipureintro; exact hm'
    rw [← hl]
    isplitl [Hn]; iexact Hn
    iapply (ownsI_of_le (GF := GF) (σs := σs) (τs := τs) (f := Mem.cfield GF ℓ n)); isplitl []; iexact Ht; iexact HF
  · simp only [Prod.mk.injEq, Share.variant.injEq, true_and, and_true] at e
    subst e₁ e
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    ihave ⟨%τs, %hm', #Ht⟩ := leF_variant_alt (GF := GF) (ℓ' := Mem.cfield GF ℓ n 0) (List.mem_singleton_self (n, ρs))
      $$ Hle
    ihave %hl' := leF_tuple_len (GF := GF) (σs := ρs) (τs := τs) (ℓ := Mem.cfield GF ℓ n 0) $$ Ht
    icases HE with #HE
    imodintro
    iexists n, τs
    isplit; ipureintro; exact hm'
    rw [← hl', hl]
    isplitl [Hn]; iexact Hn
    unfold ownsI
    iexists σs
    isplitl []
    · iapply (satFs_of_unf (GF := GF) (σs := σs) (ρs := ρs) (τs := τs) (f := Mem.cfield GF ℓ n) (Zs := Zs) (Ds := Ds)
        hl hs)
      isplitl []; iexact HE
      iapply ((leF_tuple_fields (GF := GF) (σs := ρs) (τs := τs) (ℓ := Mem.cfield GF ℓ n 0) (Mem.cfield GF ℓ n)).1)
      iexact Ht
    · iexact HF

/-- A seated place has a deeply normal witness seated at the same level, below after unfolding. -/
theorem own_dnfSY {l : ℚ} : SeatR l σ ℓ ⊢@{T}
    upd iprop(∃ σ₀ ℓ₀, NLe ((σ₀, ℓ₀) : LCode Loc K B) (σ, ℓ) ∗ dnfN σ₀ ∗ SeatR l σ₀ ℓ₀) := by
  iintro HS
  ihave HN := (IslandsEx.normSY_ex (interp := interpI) (fun B₀ c => rawI_at B₀ c.1 c.2) rebindable_rawI dnfT
    (rawI_dnf_splitSYEx (GF := GF) l) (c := (σ, ℓ)) : _ ⊢@{T} upd _) $$ HS
  imod HN with ⟨%c', H1, #HD, HS⟩
  obtain ⟨σ', ℓ'⟩ := c'
  ihave H1 := nleU_nle (GF := GF) (c' := ((σ', ℓ') : LCode Loc K B)) (c := (σ, ℓ)) $$ H1
  ihave HS := stripWS l σ' ℓ' $$ [HS]
  · isplitl []; unfold dnfGN; unfold dnfT at *; iexact HD; iexact HS
  imod HS with ⟨%σ₀, H0, #HD', HS⟩
  imodintro
  iexists σ₀, ℓ'
  isplitl [H0 H1]
  · iapply (nle_trans (GF := GF) (c' := ((σ', ℓ') : LCode Loc K B))); isplitl [H0]; iexact H0; iexact H1
  isplitl []; iexact HD'; iexact HS

/-- A seated place has a deeply normal witness seated at the same level, below the type after unfolding. -/
theorem own_dnfS [IslandsFin GF (LCode Loc K B) interpI] {l : ℚ} : SatF (σ, ℓ) (τ, ℓ) ∗ SeatR l σ ℓ ⊢@{T}
    upd iprop(∃ σ₀, SatF (σ₀, ℓ) (τ, ℓ) ∗ dnfN σ₀ ∗ SeatR l σ₀ ℓ) := by
  iintro ⟨Hs, HS⟩
  imod own_dnfSY (GF := GF) (σ := σ) (ℓ := ℓ) (l := l) $$ HS with ⟨%σ₀, %ℓ₀, H0, #HD, HS⟩
  ihave HN := (nle_sat (interp := interpI) (c' := ((σ₀, ℓ₀) : LCode Loc K B)) (c := (σ, ℓ)) (p := (τ, ℓ))) $$ [H0 Hs]
  · isplitl [H0]; iexact H0; iexact Hs
  imod HN
  ihave ⟨%hl, HN⟩ := satF_locEq (GF := GF) (σ := σ₀) (τ := τ) (ℓ := ℓ) (ℓ' := ℓ₀) $$ HN
  subst ℓ₀
  imodintro; iexists σ₀
  isplitl [HN]; iexact HN
  isplitl []; iexact HD; iexact HS

theorem seatR_unpin {l : ℚ} : ∀ {σ : Share CAtom K B}, SeatR l σ ℓ ⊢@{T} SeatR l σ.unpin ℓ
  | .pin x σ => (seatR_pin_dec (GF := GF) (l := l) (x := x) (σ₁ := σ) (ℓ := ℓ)).trans (and_elim_r.trans seatR_unpin)
  | .val _ | .empty _ | .tuple _ | .variant _ _ | .ptr _ _ | .none _ | .life _ _ _ | .nom _ _ _ _ | .fn _ _ _ | .ex _ _ => .rfl

/-- UNF-FLAT on a seated place: `own_dnfW` with the seat kept. -/
theorem own_dnfSW [IslandsFin GF (LCode Loc K B) interpI] {l : ℚ} : SatF (σ, ℓ) (τ, ℓ) ∗ SeatR l σ ℓ ⊢@{T} upd iprop(∃ σ₀ r Zs Ds,
    ⌜(∀ x υ, σ₀ ≠ .pin x υ) ∧ ¬ σ₀.Void ∧
      Islands2.Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σ₀, ℓ) : LCode Loc K B) (r, ℓ) ∧
      ∃ d : CAtom → Bool, (∀ e : Slot, e.atom ∈ Ds → d e = true) ∧ σ₀.dnf d = true⌝ ∧
    (now (fun w : World => ∀ m ∈ Ds, m ∈ w.dead) ∗ evLog Zs Ds ∗ leF ((r, ℓ) : LCode Loc K B) (τ, ℓ) ∗
      whnfN r ∗ SeatR l σ₀ ℓ)) := by
  iintro ⟨HS, HR⟩
  imod own_dnfSY (GF := GF) (σ := σ) (ℓ := ℓ) (l := l) $$ HR with ⟨%σ₀, %ℓ₀, H0, #HD, HR⟩
  ihave HS := (nle_sat (interp := interpI) (c' := ((σ₀, ℓ₀) : LCode Loc K B)) (c := (σ, ℓ)) (p := (τ, ℓ))) $$ [H0 HS]
  · isplitl [H0]; iexact H0; iexact HS
  imod HS
  ihave ⟨%hl, HS⟩ := satF_locEq (GF := GF) (σ := σ₀) (τ := τ) (ℓ := ℓ) (ℓ' := ℓ₀) $$ HS
  subst ℓ₀
  ihave HS := satF_unpin (GF := GF) (σ := σ₀) (τ := τ) (ℓ := ℓ) $$ [HS]
  · isplitl [HS]; iexact HS; iexact HD
  ihave HR := seatR_unpin (GF := GF) (l := l) (σ := σ₀) (ℓ := ℓ) $$ HR
  ihave #HD' := dnfN_unpinU (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ₀) $$ HD
  have hp := ResCore.unpin_not_pin σ₀
  by_cases hv : σ₀.unpin.Void
  · iexfalso
    iapply (rawI_void (GF := GF) (ℓ := ℓ) hv)
    iapply (seatedC_elim (GF := GF) (C := LCode Loc K B) (P := rawI σ₀.unpin ℓ) (l := l) (x := ℓ)
      (c := (σ₀.unpin, ℓ))); iexact HR
  ihave #HW := dnfN_whnfN_np (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ₀.unpin) hp hv $$ HD'
  ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ₀.unpin) (ℓ := ℓ) hp $$ [HS]
  · isplitl [HS]; iexact HS; isplitl []; iexact HD'; iexact HW
  ihave %hd := deaths_dnf (GF := GF) (Loc := Loc) (K := K) (B := B) (σ := σ₀.unpin) (Ds := Ds) $$ [HDs]
  · isplitl []; iexact HDs; iexact HD'
  imodintro
  iexists σ₀.unpin, r, Zs, Ds
  isplit; ipureintro; exact ⟨hp, hv, hu, hd⟩
  isplitl []; iexact HDs
  isplitl [HE]; iexact HE
  isplitl []; iexact Hle
  isplitl []; iexact Hr
  iexact HR

end DnfEx

/-- A seated owner over a continuation: its parts, and the continuation seated. -/
theorem seatR_owner_dec' {l : ℚ} {C P σ' : Share CAtom K B} {a : CAtom} (hnn : ∀ L, σ' ≠ .none L) :
    SeatR l (.life (.edit C P) a σ') ℓ ⊢@{T}
      (liftI (Mem.laid ℓ σ'.layout) ∗ ownerGuard a.atom σ' ∗ IslandsI.KeyO a (C, ℓ) (P, ℓ)) ∗
        SeatK l a.atom a P σ' ℓ := by
  by_cases hc : CellHead σ'
  · iintro HS
    ihave HR := (seatedC_elim (GF := GF) (C := LCode Loc K B) (P := rawI (.life (.edit C P) a σ') ℓ) (l := l) (x := ℓ)
      (c := (.life (.edit C P) a σ', ℓ))) $$ HS
    rw [rawI_owner hnn]
    icases HR with ⟨HL, HK, HO⟩
    ihave ⟨#HG, HO⟩ := ownerK_guard (GF := GF) (Loc := Loc) (K := K) (B := B) $$ HO
    isplitl [HL HK]
    · iframe; iexact HG
    · unfold SeatK SeatedC; ileft; isplit; ipureintro; exact ⟨rfl, hc⟩
      iexact HO
  · exact seatR_owner_dec (GF := GF) hnn hc

/-- `rawI_edit_split` seated: the key at `none` with its level, and the way back to the seated owner for a content
    below under a key of the same level. -/
theorem seatR_edit_split [IslandsOpenTriv GF (LCode Loc K B) interpI] {l : ℚ} {C P σ₁ : Share CAtom K B} {a : CAtom} {L : Layout B} (hl : σ₁.layout = L) :
    openable a.atom ∗ SeatR l (.life (.edit C P) a σ₁) ℓ ⊢@{T} upd iprop(∃ l₁ : ℚ,
      ((liftI (Mem.laid ℓ L) ∗ IslandsI.Key a KMode.edit (C, ℓ) (P, ℓ) ∗ liftI (IslandsTok.LvlR a l₁ (P, ℓ))) ∗
      (∀ C', liftI (Mem.laid ℓ L) -∗
        IslandsI.Key a KMode.edit (C', ℓ) (P, ℓ) -∗ liftI (IslandsTok.LvlR a l₁ (P, ℓ)) -∗
          upd (SeatR l (.life (.edit C' P) a σ₁) ℓ)))) := by
  by_cases h : ∃ L', σ₁ = .none L'
  · obtain ⟨L', rfl⟩ := h
    exact sep_elim_right.trans (seatR_keyOnly_false.trans false_elim)
  have hnn : ∀ L', σ₁ ≠ .none L' := fun L' e => h ⟨L', e⟩
  iintro ⟨#Ha, HS⟩
  ihave #Hal := (Timed.openable_alive (a := a.atom) : _ ⊢@{T} _) $$ Ha
  ihave ⟨⟨#HL, #HG, HK⟩, HS⟩ := seatR_owner_dec' (GF := GF) (l := l) (C := C) (P := P) (σ' := σ₁)
    (a := a) (ℓ := ℓ) hnn $$ HS
  imod IslandsO.own_unmark (interp := interpI) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) $$ [HK] with HK
  · isplitl []; iexact Hal; iexact HK
  imod IslandsG.key_lvl (interp := interpI) (s := a) (c := (C, ℓ)) (p := (P, ℓ)) $$ HK with ⟨HK, %l₁, #Hl⟩
  imodintro
  iexists l₁
  isplitl [HK]
  · isplitl []; rw [← hl]; iexact HL
    iframe HK Hl
  iintro %C' - HK' -
  imod IslandsOpenTriv.own_mark (interp := interpI) (s := a) (c := (C', ℓ)) (p := (P, ℓ)) $$ [HK'] with HK'
  · isplitl []; iexact Ha; iexact HK'
  imodintro
  iapply (seatR_owner_mk (GF := GF) (l := l) (C := C') (P := P) (σ' := σ₁) (a := a) (ℓ := ℓ) hnn)
  isplitl [HK']
  · isplitl []; iexact HL; isplitl []; iexact HG
    iexact HK'
  · iexact HS

/-! ## Owner-mode readers: a place with or without the guard of an island -/

/-- The content `σ` at `ℓ`, guarded at the level `l` when it is an island's content (`some l`). -/
def rawO : Option ℚ → Share CAtom K B → Loc → T
  | none, σ, ℓ => rawI σ ℓ
  | some l, σ, ℓ => GuardR l σ ℓ

/-- A place of type `τ`, made as a content below `τ`, guarded or not. -/
def ownO (g : Option ℚ) (τ : Share CAtom K B) (ℓ : Loc) : T := iprop(∃ σ, SatF (σ, ℓ) (τ, ℓ) ∗ rawO g σ ℓ)

theorem rawO_none : rawO (GF := GF) none σ ℓ = rawI σ ℓ := rfl
theorem rawO_some {l : ℚ} : rawO (GF := GF) (some l) σ ℓ = GuardR l σ ℓ := rfl

theorem rawO_rawI {g : Option ℚ} : rawO g σ ℓ ⊢@{T} rawI σ ℓ := by
  cases g with
  | none => exact .rfl
  | some l => exact guardR_rawI

theorem rawO_cell {g : Option ℚ} (hc : CellHead σ) : rawI σ ℓ ⊢@{T} rawO g σ ℓ := by
  cases g with
  | none => exact .rfl
  | some l => exact guardR_cell hc

theorem ownO_none : ownO (GF := GF) none τ ℓ = ownI τ ℓ := rfl
theorem ownO_some {l : ℚ} : ownO (GF := GF) (some l) τ ℓ = ownG l τ ℓ := rfl

theorem ownO_ownI {g : Option ℚ} : ownO g τ ℓ ⊢@{T} ownI τ ℓ := by
  cases g with
  | none => exact .rfl
  | some l => exact ownG_ownI

/-- A cell is guarded at every level. -/
theorem ownO_cellS {g : Option ℚ} (hc : CellHead σ) : SatF (σ, ℓ) (τ, ℓ) ∗ rawI σ ℓ ⊢@{T} ownO g τ ℓ := by
  unfold ownO
  iintro ⟨H1, HR⟩; iexists σ
  isplitl [H1]
  · iexact H1
  iapply (rawO_cell (GF := GF) (σ := σ) (ℓ := ℓ) (g := g) hc); iexact HR

theorem ownO_cell {g : Option ℚ} (hc : CellHead σ) : leF (σ, ℓ) (τ, ℓ) ∗ rawI σ ℓ ⊢@{T} ownO g τ ℓ := by
  unfold ownO
  iintro ⟨H1, HR⟩; iexists σ
  isplitl [H1]
  · iapply (leF_satF (GF := GF) (c := (σ, ℓ)) (p := (τ, ℓ))); iexact H1
  iapply (rawO_cell (GF := GF) (σ := σ) (ℓ := ℓ) (g := g) hc); iexact HR

theorem ownO_sub {g : Option ℚ} : leF (τ, ℓ) (τ', ℓ) ∗ ownO g τ ℓ ⊢@{T} ownO g τ' ℓ := by
  unfold ownO
  iintro ⟨#H, %σ, Hσ, HR⟩
  iexists σ
  isplitl [Hσ]
  · iapply (satF_mono (GF := GF) (c := (σ, ℓ)) (p := (τ, ℓ)) (q := (τ', ℓ))); isplitl [Hσ] <;> iassumption
  · iexact HR

end BorrowCheck.BL.RawI
