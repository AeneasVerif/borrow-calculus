module

public import BorrowCheck.BL.Sem.DnfSeatLoc
public import BorrowCheck.BL.Sem.SeatLoc
public import BorrowCheck.BL.Logic.IslandsGS

@[expose] public noncomputable section

/-! L4, located: `own_live` — a content seated at `ℓ` at the level `l`, in a registry with no busy end at `ℓ` of level
    `l` or above, has its seat read in the memory: a cell head by `cell_reads`, a claim / show key at the head (through
    pins and owner edits) by `seat_live` at the head end's level (strictly above `l`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

/-- The clock at a world, for the real reading. -/
abbrev ClI (w : World) (P : T) : IProp GF := IslandsG.Cl (interp := interpI) w P

theorem cl_pure_outI {w : World} {p : Prop} {X : T} : ClI w iprop(⌜p⌝ ∧ X) ⊢ ⌜p⌝ ∗ ClI w X := by
  have h1 : iprop(⌜p⌝ ∧ X) ⊢@{T} ∃ Q, ⌜p ∧ Q = X⌝ ∧ Q :=
    pure_elim_left fun hp => (and_intro (pure_intro ⟨hp, rfl⟩) .rfl).trans
      (exists_intro (Ψ := fun Q => iprop(⌜p ∧ Q = X⌝ ∧ Q)) X)
  refine (IslandsG.cl_mono h1).trans (IslandsG.cl_existsP.trans (exists_elim fun Q => pure_elim_left fun ⟨hp, e⟩ => ?_))
  subst e
  exact emp_sep.2.trans (sep_mono_left (pure_intro hp))

theorem quietAbove_elim {l : ℚ} {x : Loc} {P : T} : quietAbove l x P ⊢@{T} P := fun _ _ => sep_elim_left

theorem quietAbove_pure {l : ℚ} {x : Loc} {φ : Prop} {P : T} :
    quietAbove l x iprop(⌜φ⌝ ∧ P) ⊢@{T} ⌜φ⌝ ∧ quietAbove l x P := fun w f => by
  show iprop((⌜φ⌝ ∧ P w f) ∗ QuietF (GF := GF) l x f) ⊢ iprop(⌜φ⌝ ∧ (P w f ∗ QuietF (GF := GF) l x f))
  exact Graded.pure_and_sep_elim fun h => and_intro (pure_intro h) .rfl

theorem quietAbove_liftI {l : ℚ} {x : Loc} {A : IProp GF} {P : T} :
    quietAbove l x iprop(liftI A ∗ P) ⊢@{T} liftI A ∗ quietAbove l x P := fun w f => by
  rw [quietAbove_at]
  refine Graded.sep_frame_elim fun f₁ f₂ hf hd => ?_
  show (iprop(⌜f₁ = ∅⌝ ∧ A) ∗ P w f₂) ∗ QuietF (GF := GF) l x f ⊢ _
  refine sep_assoc.1.trans (Graded.pure_and_sep_elim fun h₁ => ?_)
  subst h₁
  rw [Finset.empty_union] at hf
  subst hf
  exact (sep_mono_left (and_intro (pure_intro rfl) .rfl)).trans
    (Graded.sep_intro_at (P := (liftI A : T) w) (Q := quietAbove l x P w) (Finset.empty_union _).symm
      (Finset.disjoint_empty_left _))

theorem tokT_nobusy {e : Islands2.End (LCode Loc K B)} {R : IProp GF} (he : ∀ t, e ≠ Islands2.End.busy t) :
    tokT e R ⊢@{T} only (fun _ e' => ∀ t, e' ≠ Islands2.End.busy t) (tokT e R) := fun _ f => by
  show Graded.tok e R f ⊢ Graded.only _ (Graded.tok e R) f
  rw [Graded.only_at, Graded.tok_at]
  exact pure_elim_left fun hf => and_intro (pure_intro fun i hi => by subst hf; rw [Finset.mem_singleton.1 hi]; exact he)
    (and_intro (pure_intro hf) .rfl)

variable [IslandsSeatLive GF (LCode Loc K B) interpI]

theorem live_claimI {w : World} {s : Slot} {p p' : LCode Loc K B} {l l' : ℚ} (hl : l ≤ l') {Pr : T}
    {S : Mem.St GF} :
    ClI w (quietAbove l p.2 iprop(IslandsI.Claim s p ∗ Pr)) ∗ Mem.state S ∗ IslandsTok.LvlR s l' p' ⊢
      |==> (⌜∃ v, Mem.reads S p.2 v⌝ ∗ ClI w (quietAbove l p.2 iprop(IslandsI.Claim s p ∗ Pr)) ∗ Mem.state S) := by
  iintro ⟨HC, HS, Hl⟩
  ihave HC := IslandsG.cl_mono (interp := interpI) (w := w)
    (quiet_carry_out (A := IslandsI.Claim s p) (P := Pr) (x := p.2) hl) $$ HC
  ihave H := IslandsSeatLive.seat_live_claim (interp := interpI) (w := w) (s := s) (p := p) (p' := p') (l := l')
    (P := quietAbove l p.2 Pr) (S := S) $$ [HC HS Hl]
  · iframe
  imod H with ⟨%hr, HC, HS⟩
  ihave HC := IslandsG.cl_mono (interp := interpI) (w := w)
    (quiet_carry_in (l := l) (l' := l') (A := IslandsI.Claim s p) (P := Pr) (x := p.2)
      (tokT_nobusy (fun _ => nofun))) $$ HC
  imodintro
  iframe
  ipureintro; exact hr

theorem live_showI {w : World} {s : Slot} {c pk p' : LCode Loc K B} {l l' : ℚ} (hl : l ≤ l') {Pr : T}
    {S : Mem.St GF} :
    ClI w (quietAbove l c.2 iprop(IslandsI.Key s KMode.show c pk ∗ Pr)) ∗ Mem.state S ∗ IslandsTok.LvlR s l' p' ⊢
      |==> (⌜∃ v, Mem.reads S c.2 v⌝ ∗ ClI w (quietAbove l c.2 iprop(IslandsI.Key s KMode.show c pk ∗ Pr)) ∗
        Mem.state S) := by
  iintro ⟨HC, HS, Hl⟩
  ihave HC := IslandsG.cl_mono (interp := interpI) (w := w)
    (quiet_carry_out (A := IslandsI.Key s KMode.show c pk) (P := Pr) (x := c.2) hl) $$ HC
  ihave H := IslandsSeatLive.seat_live_show (interp := interpI) (w := w) (s := s) (c := c) (p := pk) (p' := p')
    (l := l') (P := quietAbove l c.2 Pr) (S := S) $$ [HC HS Hl]
  · iframe
  imod H with ⟨%hr, HC, HS⟩
  ihave HC := IslandsG.cl_mono (interp := interpI) (w := w)
    (quiet_carry_in (l := l) (l' := l') (A := IslandsI.Key s KMode.show c pk) (P := Pr) (x := c.2)
      (tokT_nobusy (fun _ => nofun))) $$ HC
  imodintro
  iframe
  ipureintro; exact hr

/-- A case of `own_live`: the content taken apart (`hd`) and put back (`hm`) under the quiet condition. -/
theorem live_case {w : World} {l : ℚ} {ℓ : Loc} {S : Mem.St GF} {φ : Prop} {X : T} {α : Type} {φa : α → Prop}
    {Y : α → T} (hd : X ⊢@{T} ∃ a, ⌜φa a⌝ ∧ Y a) (hm : ∀ a, φa a → Y a ⊢@{T} X)
    (h : ∀ a, φa a → ClI w (quietAbove l ℓ (Y a)) ∗ Mem.state S ⊢
      |==> (⌜φ⌝ ∗ ClI w (quietAbove l ℓ (Y a)) ∗ Mem.state S)) :
    ClI w (quietAbove l ℓ X) ∗ Mem.state S ⊢ |==> (⌜φ⌝ ∗ ClI w (quietAbove l ℓ X) ∗ Mem.state S) := by
  iintro ⟨HC, HS⟩
  ihave HC := IslandsG.cl_mono (interp := interpI) (w := w) ((quietAbove_mono hd).trans quietAbove_exists) $$ HC
  ihave ⟨%a, HC⟩ := cl_exists (interp := interpI) (w := w) $$ HC
  ihave HC := IslandsG.cl_mono (interp := interpI) (w := w) (quietAbove_pure (l := l) (x := ℓ) (φ := φa a) (P := Y a)) $$ HC
  ihave ⟨%ha, HC⟩ := cl_pure_outI $$ HC
  ihave H := h a ha $$ [HC HS]
  · iframe
  imod H with ⟨%hr, HC, HS⟩
  ihave HC := IslandsG.cl_mono (interp := interpI) (w := w) (quietAbove_mono (l := l) (x := ℓ) (hm a ha)) $$ HC
  imodintro
  iframe
  ipureintro; exact hr

/-- A case split of `own_live` on a disjunction, each side put back. -/
theorem live_or {w : World} {l : ℚ} {ℓ : Loc} {S : Mem.St GF} {φ : Prop} {X Y₁ Y₂ : T} (hd : X ⊢@{T} iprop(Y₁ ∨ Y₂))
    (hA : Y₁ ⊢@{T} X) (hB : Y₂ ⊢@{T} X)
    (h₁ : ClI w (quietAbove l ℓ Y₁) ∗ Mem.state S ⊢ |==> (⌜φ⌝ ∗ ClI w (quietAbove l ℓ Y₁) ∗ Mem.state S))
    (h₂ : ClI w (quietAbove l ℓ Y₂) ∗ Mem.state S ⊢ |==> (⌜φ⌝ ∗ ClI w (quietAbove l ℓ Y₂) ∗ Mem.state S)) :
    ClI w (quietAbove l ℓ X) ∗ Mem.state S ⊢ |==> (⌜φ⌝ ∗ ClI w (quietAbove l ℓ X) ∗ Mem.state S) :=
  live_case (α := Bool) (φa := fun _ => True) (Y := fun b => cond b Y₁ Y₂)
    (hd.trans (or_elim ((and_intro (pure_intro trivial) .rfl).trans (exists_intro (Ψ := fun b => iprop(⌜True⌝ ∧ cond b Y₁ Y₂)) true))
      ((and_intro (pure_intro trivial) .rfl).trans (exists_intro (Ψ := fun b => iprop(⌜True⌝ ∧ cond b Y₁ Y₂)) false))))
    (fun b _ => by cases b; exact hB; exact hA) (fun b _ => by cases b; exact h₂; exact h₁)

theorem live_false {w : World} {l : ℚ} {ℓ : Loc} {S : Mem.St GF} {φ : Prop} {X : T} (h : X ⊢@{T} iprop(False)) :
    ClI w (quietAbove l ℓ X) ∗ Mem.state S ⊢ |==> (⌜φ⌝ ∗ ClI w (quietAbove l ℓ X) ∗ Mem.state S) := by
  iintro ⟨HC, -⟩
  ihave HC := IslandsG.cl_mono (interp := interpI) (w := w)
    ((quietAbove_mono (l := l) (x := ℓ) (h.trans (false_elim (P := iprop(⌜False⌝ ∧ emp))))).trans
      quietAbove_pure) $$ HC
  ihave ⟨%hf, -⟩ := cl_pure_outI $$ HC
  exact hf.elim

theorem live_cell {w : World} {l : ℚ} {ℓ : Loc} {S : Mem.St GF} {σ : Share CAtom K B} {R : T} (hc : CellHead σ) :
    ClI w (quietAbove l ℓ iprop(SeatR l σ ℓ ∗ R)) ∗ Mem.state S ⊢
      |==> (⌜∃ v, Mem.reads S ℓ v⌝ ∗ ClI w (quietAbove l ℓ iprop(SeatR l σ ℓ ∗ R)) ∗ Mem.state S) := by
  have h : liftI (Mem.state S) ∗ quietAbove l ℓ iprop(SeatR l σ ℓ ∗ R) ⊢@{T} ⌜∃ v, Mem.reads S ℓ v⌝ :=
    (sep_mono_right (quietAbove_elim.trans (sep_mono_left
      (seatedC_elim (GF := GF) (C := LCode Loc K B) (P := rawI σ ℓ) (l := l) (x := ℓ) (c := (σ, ℓ)))))).trans <|
      sep_assoc.2.trans <| (sep_mono_left (cell_reads_raw σ ℓ)).trans <|
        sep_elim_left.trans (sep_elim_left.trans (pure_mono fun h => h hc))
  iintro ⟨HC, HS⟩
  ihave HC := IslandsG.cl_embed.2 $$ [HC HS]
  · iframe
  ihave HC := IslandsG.cl_mono (interp := interpI) (w := w) (and_intro h .rfl) $$ HC
  ihave ⟨%hr, HC⟩ := cl_pure_outI $$ HC
  ihave ⟨HS, HC⟩ := IslandsG.cl_embed.1 $$ HC
  imodintro
  iframe
  ipureintro; exact hr

theorem seatR_noHead {l : ℚ} {σ : Share CAtom K B} {ℓ : Loc} (hnc : ¬ CellHead σ) (hno : ∀ e, ¬ HeadL σ ℓ e) :
    SeatR l σ ℓ ⊢@{T} iprop(False) :=
  (seatR_ev (GF := GF) hnc).trans (exists_elim fun e => exists_elim fun _ => exists_elim fun _ =>
    pure_elim_left fun h => (hno e h.1).elim)

theorem live_noHead {w : World} {l : ℚ} {ℓ : Loc} {S : Mem.St GF} {σ : Share CAtom K B} {R : T}
    (hno : ∀ e, ¬ HeadL σ ℓ e) :
    ClI w (quietAbove l ℓ iprop(SeatR l σ ℓ ∗ R)) ∗ Mem.state S ⊢
      |==> (⌜∃ v, Mem.reads S ℓ v⌝ ∗ ClI w (quietAbove l ℓ iprop(SeatR l σ ℓ ∗ R)) ∗ Mem.state S) := by
  by_cases hc : CellHead σ
  · exact live_cell hc
  · exact live_false ((sep_mono_left (seatR_noHead hc hno)).trans sep_elim_left)

/-- `own_live`: a content seated at `ℓ` at the level `l`, in a registry whose busy ends at `ℓ` are below `l`, has its
    seat read in the memory. -/
theorem own_live {w : World} {l : ℚ} {S : Mem.St GF} : ∀ (σ : Share CAtom K B) {ℓ : Loc} {R : T},
    ClI w (quietAbove l ℓ iprop(SeatR l σ ℓ ∗ R)) ∗ Mem.state S ⊢
      |==> (⌜∃ v, Mem.reads S ℓ v⌝ ∗ ClI w (quietAbove l ℓ iprop(SeatR l σ ℓ ∗ R)) ∗ Mem.state S)
  | .pin x σ₁, ℓ, R => by
    refine live_case (α := Unit) (φa := fun _ => Mem.addr GF ℓ = x) (Y := fun _ => iprop(SeatR l σ₁ ℓ ∗ R))
      ((sep_mono_left seatR_pin_dec).trans (Graded.pure_and_sep_elim fun hx => (and_intro (pure_intro hx) .rfl).trans
        (exists_intro (Ψ := fun _ : Unit => iprop(⌜Mem.addr GF ℓ = x⌝ ∧ (SeatR l σ₁ ℓ ∗ R))) ())))
      (fun _ hx => sep_mono_left (seatR_pin_mk hx)) (fun _ _ => own_live σ₁)
  | .life (.edit C P) a σ', ℓ, R => by
    by_cases hc : CellHead (Share.life (.edit C P) a σ')
    · exact live_cell hc
    by_cases hn : ∃ L, σ' = .none L
    · obtain ⟨L, rfl⟩ := hn
      exact live_false ((sep_mono_left seatR_keyOnly_false).trans sep_elim_left)
    have hnn : ∀ L, σ' ≠ .none L := fun L e => hn ⟨L, e⟩
    have hnc : ¬ CellHead σ' := fun h => hc (.edit h)
    refine live_case (α := Slot) (φa := fun s => s = a)
      (Y := fun s => iprop(SeatK l a.atom s P σ' ℓ ∗ ((liftI (Mem.laid ℓ σ'.layout) ∗ ownerGuard a.atom σ' ∗
        IslandsI.KeyO s (C, ℓ) (P, ℓ)) ∗ R))) ?_ ?_ ?_
    · iintro ⟨H, HR⟩
      icases seatR_owner_dec (GF := GF) (C := C) (P := P) (a := a) (ℓ := ℓ) (l := l) hnn hnc $$ H
        with ⟨HSt, HS⟩
      iexists a
      isplit
      · ipureintro; rfl
      isplitl [HS]; iexact HS
      isplitl [HSt]; iexact HSt; iexact HR
    · intro s hs
      subst s
      iintro ⟨HS, HSt, HR⟩
      isplitl [HS HSt]
      · iapply (seatR_owner_mk (GF := GF) (C := C) (P := P) (σ' := σ') (a := a) (ℓ := ℓ) (l := l) hnn)
        isplitl [HSt]; iexact HSt; iexact HS
      · iexact HR
    intro s hs
    subst s
    suffices key : ∀ R' : T, ClI w (quietAbove l ℓ iprop(SeatK l a.atom a P σ' ℓ ∗ R')) ∗ Mem.state S ⊢
        |==> (⌜∃ v, Mem.reads S ℓ v⌝ ∗ ClI w (quietAbove l ℓ iprop(SeatK l a.atom a P σ' ℓ ∗ R')) ∗ Mem.state S) from
      key _
    intro R'
    refine live_or (Y₁ := iprop(alive a.atom ∗ SeatK l a.atom a P σ' ℓ ∗ R'))
      (Y₂ := iprop(SeatR l σ' ℓ ∗ (†a.atom ∗ R'))) ?_ ?_ ?_ ?_ (own_live σ')
    · iintro ⟨HS, HR⟩
      ihave Hal := (Timed.dead_or_alive (a := a.atom) : emp ⊢@{T} _) $$ []
      · iempintro
      icases Hal with (#Hd | #Ha)
      · iright; isplitl [HS]
        · iapply (seatK_rawI (GF := GF) (l := l) (a := a.atom) (s := a) (P := P) (σ := σ') (ℓ := ℓ)); iexact HS
        isplitl []; iexact Hd; iexact HR
      · ileft; isplitl []; iexact Ha; iframe
    · iintro ⟨-, H⟩; iexact H
    · iintro ⟨HS, #Hd, HR⟩
      isplitl [HS]
      · iapply (seatK_dead (GF := GF) (l := l) (a := a.atom) (s := a) (P := P) (σ := σ') (ℓ := ℓ))
        isplitl []; iexact Hd; iexact HS
      iexact HR
    refine live_case (α := Share CAtom K B × Slot × ℚ × ℚ)
      (φa := fun x => σ' = .life .none x.2.1 x.1 ∧ x.2.2.1 < x.2.2.2 ∧ l < x.2.2.1)
      (Y := fun x => iprop(IslandsI.Claim x.2.1 (x.1, ℓ) ∗ ((Timed.incl a.atom x.2.1.atom ∗ liftI (Mem.laid ℓ x.1.layout) ∗
        liftI (IslandsTok.LvlR x.2.1 x.2.2.1 (x.1, ℓ)) ∗ liftI (IslandsTok.LvlR a x.2.2.2 (P, ℓ))) ∗
          (alive a.atom ∗ R')))) ?_ ?_ ?_
    · iintro ⟨#Ha, HS, HR⟩
      ihave ⟨%U, %t, %lt, %ls, %h, HC, HX⟩ := seatK_live (GF := GF) (l := l) (a := a.atom) (s := a) (P := P)
        (σ := σ') (ℓ := ℓ) $$ [HS]
      · isplitl []; iexact Ha; iexact HS
      iexists (U, t, lt, ls)
      isplit; ipureintro; exact h
      iframe HC HX HR; iexact Ha
    · intro x hx
      obtain ⟨U, t, lt, ls⟩ := x
      obtain ⟨e, hlt, hl⟩ := hx
      subst e
      iintro ⟨HC, HX, #Ha, HR⟩
      isplitl []; iexact Ha
      isplitl [HC HX]
      · iapply (seatK_mk_live (GF := GF) (l := l) (a := a.atom) (s := a) (t := t) (P := P) (U := U) (ℓ := ℓ)
          ⟨hlt, hl⟩)
        iframe
      iexact HR
    · intro x hx
      obtain ⟨U, t, lt, ls⟩ := x
      have hdup : (iprop(IslandsI.Claim t (U, ℓ) ∗ ((Timed.incl a.atom t.atom ∗ liftI (Mem.laid ℓ U.layout) ∗
          liftI (IslandsTok.LvlR t lt (U, ℓ)) ∗ liftI (IslandsTok.LvlR a ls (P, ℓ))) ∗ (alive a.atom ∗ R'))) : T) ⊢
          iprop(liftI (IslandsTok.LvlR t lt (U, ℓ)) ∗ (IslandsI.Claim t (U, ℓ) ∗ ((Timed.incl a.atom t.atom ∗
            liftI (Mem.laid ℓ U.layout) ∗ liftI (IslandsTok.LvlR t lt (U, ℓ)) ∗ liftI (IslandsTok.LvlR a ls (P, ℓ))) ∗
              (alive a.atom ∗ R')))) := by
        iintro ⟨HC, ⟨#H1, #H2, #Hl, #H4⟩, HR⟩
        isplitl []; iexact Hl
        iframe HC HR; iframe H1 H2 Hl H4
      iintro ⟨HC, HS⟩
      ihave HC := IslandsG.cl_mono (interp := interpI) (w := w) ((quietAbove_mono hdup).trans quietAbove_liftI) $$ HC
      ihave ⟨Hl, HC⟩ := IslandsG.cl_embed.1 $$ HC
      iapply (live_claimI (w := w) (s := t) (p := (U, ℓ)) (p' := (U, ℓ)) (l := l) (l' := lt) (le_of_lt hx.2.2))
      iframe
  | .life .none a P, ℓ, R => by
    refine live_case (α := Slot × ℚ × LCode Loc K B) (φa := fun t => t.1 = a ∧ l < t.2.1)
      (Y := fun t => iprop(IslandsI.Claim t.1 (P, ℓ) ∗ ((liftI (Mem.laid ℓ P.layout) ∗
        liftI (IslandsTok.LvlR t.1 t.2.1 t.2.2)) ∗ R))) ?_ ?_ ?_
    · iintro ⟨H, HR⟩
      icases seatR_loan_dec (GF := GF) (a := a) (P := P) (ℓ := ℓ) (l := l) $$ H with ⟨%l', %p', %h, #HL, HC, #Hl⟩
      iexists (a, l', p')
      isplit
      · ipureintro; exact ⟨rfl, h⟩
      isplitl [HC]; iexact HC
      isplitl []
      · isplitl []; iexact HL; iexact Hl
      · iexact HR
    · intro t ht
      rcases t with ⟨s, l', p'⟩
      obtain ⟨hs, ht⟩ := ht
      dsimp only at hs ht
      subst s
      iintro ⟨HC, ⟨#HL, #Hl⟩, HR⟩
      isplitl [HC]
      · iapply (seatR_loan_mk (GF := GF) (a := a) (P := P) (ℓ := ℓ) (l := l) (l' := l') (p' := p') ht)
        isplitl []; iexact HL; isplitl [HC]; iexact HC; iexact Hl
      · iexact HR
    · intro t ht
      have hdup : (iprop(IslandsI.Claim t.1 (P, ℓ) ∗ ((liftI (Mem.laid ℓ P.layout) ∗
          liftI (IslandsTok.LvlR t.1 t.2.1 t.2.2)) ∗ R)) : T) ⊢
          iprop(liftI (IslandsTok.LvlR t.1 t.2.1 t.2.2) ∗ (IslandsI.Claim t.1 (P, ℓ) ∗ ((liftI (Mem.laid ℓ P.layout) ∗
          liftI (IslandsTok.LvlR t.1 t.2.1 t.2.2)) ∗ R))) := by
        iintro ⟨HC, ⟨#HL, #Hl⟩, HR⟩
        isplitl []; iexact Hl
        iframe HC HR; isplitl []; iexact HL; iexact Hl
      iintro ⟨HC, HS⟩
      ihave HC := IslandsG.cl_mono (interp := interpI) (w := w) ((quietAbove_mono hdup).trans quietAbove_liftI) $$ HC
      ihave ⟨Hl, HC⟩ := IslandsG.cl_embed.1 $$ HC
      iapply (live_claimI (w := w) (s := t.1) (p := (P, ℓ)) (p' := t.2.2) (l := l) (l' := t.2.1) (le_of_lt ht.2))
      iframe
  | .life .show a P, ℓ, R => by
    refine live_case (α := Slot × ℚ × LCode Loc K B × LCode Loc K B)
      (φa := fun t => t.1 = a ∧ l < t.2.1)
      (Y := fun t => iprop(IslandsI.Key t.1 KMode.show (P, ℓ) t.2.2.2 ∗
        (liftI (IslandsTok.LvlR t.1 t.2.1 t.2.2.1) ∗ R)))
      ?_ ?_ ?_
    · iintro ⟨H, HR⟩
      icases seatR_show_dec (GF := GF) (a := a) (R := P) (ℓ := ℓ) (l := l) $$ H
        with ⟨%l', %p', %pk, %h, HK, #Hl⟩
      iexists (a, l', p', pk)
      isplit
      · ipureintro; exact ⟨rfl, h⟩
      isplitl [HK]; iexact HK
      iframe HR Hl
    · intro t ht
      rcases t with ⟨s, l', p', pk⟩
      obtain ⟨hs, ht⟩ := ht
      dsimp only at hs ht
      subst s
      iintro ⟨HK, #Hl, HR⟩
      isplitl [HK]
      · iapply (seatR_show_mk (GF := GF) (a := a) (R := P) (ℓ := ℓ) (l := l) (l' := l')
          (p' := p') (pk := pk) ht)
        iframe HK Hl
      · iexact HR
    · intro t ht
      have hdup : (iprop(IslandsI.Key t.1 KMode.show (P, ℓ) t.2.2.2 ∗
          (liftI (IslandsTok.LvlR t.1 t.2.1 t.2.2.1) ∗ R)) : T) ⊢
          iprop(liftI (IslandsTok.LvlR t.1 t.2.1 t.2.2.1) ∗ (IslandsI.Key t.1 KMode.show (P, ℓ) t.2.2.2 ∗
          (liftI (IslandsTok.LvlR t.1 t.2.1 t.2.2.1) ∗ R))) := by
        iintro ⟨HK, #Hl, HR⟩
        isplitl []; iexact Hl
        iframe HK HR; iexact Hl
      iintro ⟨HC, HS⟩
      ihave HC := IslandsG.cl_mono (interp := interpI) (w := w) ((quietAbove_mono hdup).trans quietAbove_liftI) $$ HC
      ihave ⟨Hl, HC⟩ := IslandsG.cl_embed.1 $$ HC
      iapply (live_showI (w := w) (s := t.1) (c := (P, ℓ)) (pk := t.2.2.2) (p' := t.2.2.1) (l := l)
        (l' := t.2.1) (le_of_lt ht.2))
      iframe
  | .life (.read U) a σ', ℓ, R => live_noHead fun e h => by cases h
  | .val _, ℓ, R => live_noHead fun e h => by cases h
  | .empty _, ℓ, R => live_noHead fun e h => by cases h
  | .none _, ℓ, R => live_noHead fun e h => by cases h
  | .tuple _, ℓ, R => live_noHead fun e h => by cases h
  | .variant _ _, ℓ, R => live_noHead fun e h => by cases h
  | .nom _ _ _ _, ℓ, R => live_noHead fun e h => by cases h
  | .ptr _ _, ℓ, R => live_noHead fun e h => by cases h
  | .fn _ _ _, ℓ, R => live_noHead fun e h => by cases h
  | .ex _ _, ℓ, R => live_noHead fun e h => by cases h

end BorrowCheck.BL.RawI
