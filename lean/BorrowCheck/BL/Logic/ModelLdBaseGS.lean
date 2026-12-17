module

public import BorrowCheck.BL.Logic.IslandsGS
public import BorrowCheck.BL.Logic.ModelHeadReq
public import BorrowCheck.BL.Logic.IslandsModel
public import BorrowCheck.BL.Logic.ModelLdBaseSeatReg
public import BorrowCheck.BL.Logic.RegISeat
public import BorrowCheck.BL.Logic.RegINormS
public import BorrowCheck.BL.Logic.RegINormX

@[expose] public noncomputable section

/-! L3: the model of the registry with seats (`IslandsGS`) at the extra invariant `regXSeat`: the unchanged laws are the
    generic `um_*` of `IslandsModel`, the guarded ones are `lend_lawG` / `put_key_lawG` / `putR_lawG` / `lend_show_lawG`
    with the content `Q` built from `GuardC` and the seat obligations; `take` reads (s2) by `take_key_lawG`. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands (IWorld Newly)
open Islands2 (Codes Laws Ready ReadyNew Pin RegG IReq UpdG UpdG_mono UpdG_intro UpdG_trans UpdG_frame_r LvlM SeatG0 withG regXSeat seat_lend_obl seat_put_obl)
open Islands2.Seat (SeatCodes evSeat)
open Islands2.Seat.SeatCodes (seat celled cellAt)

variable {GF : BundledGFunctors} {C X : Type} [DecidableEq C] [Codes World C] [Laws World C] [RegG GF World C]
  [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]
  {interp : C → tProp GF C}

local instance regXSeatI : Islands2.RegX GF World C := regXSeat

/-! The guard, read at a fixed time. -/

variable (interp) in
/-- A guarded content at a fixed time: celled at `x`, its interpretation, and the guard's resource. -/
def GQ (l : ℚ) (x : X) (c : C) (w : World) : Islands2.LPropI GF C :=
  fun f => iprop(⌜celled c ∧ seat c = x ∧ Islands2.Seat.HeadUniq c f⌝ ∧ (interp c w f ∗ SeatG0 (GF := GF) l x c f))

variable (interp) in
/-- A guarded content with the level of the island it goes to. -/
def GQL (s : Slot) (l : ℚ) (p : C) (x : X) (c : C) (w : World) : Islands2.LPropI GF C :=
  fun f => iprop(⌜celled c ∧ seat c = x ∧ Islands2.Seat.HeadUniq c f⌝ ∧
    (interp c w f ∗ (LvlM s l p ∗ SeatG0 (GF := GF) l x c f)))

theorem holdsE_sep_at {w : World} {f : Finset (Islands2.End C)} {e : Islands2.End C} {P : tProp GF C} {A : IProp GF} :
    (iprop(holdsE e P ∗ liftI A) : tProp GF C) w f ⊢ iprop(⌜e ∈ f⌝ ∧ (P w f ∗ A)) :=
  Graded.sep_elim_at fun f₁ f₂ hf _ => Graded.pure_and_sep_elim₂ fun he h₂ => by
    subst h₂; rw [Finset.union_empty] at hf; subst hf; exact and_intro (pure_intro he) .rfl

theorem guardC_at (hU : HeadReq interp) {w : World} {l : ℚ} {x : X} {c : C} :
    (GuardC (GF := GF) l x c (interp c) : tProp GF C) w ⊢ GQ interp l x c w := by
  intro f
  unfold GuardC SeatedC GQ
  refine (and_mono_right (or_mono_right ((exists_at₂).1.trans (exists_mono fun e => (exists_at₂).1.trans
    (exists_mono fun l' => (exists_at₂).1))))).trans ?_
  refine pure_elim_left fun hφ => or_elim ?_ ?_
  · refine pure_elim_left fun hc => ?_
    iintro Hi
    icases (and_intro (hU c w f) .rfl) $$ Hi with ⟨%hu, Hi⟩
    isplitr
    · ipureintro; exact ⟨hφ.1, hφ.2, hu⟩
    iframe Hi
    unfold SeatG0
    ileft; ipureintro; exact hc
  · refine exists_elim fun e => exists_elim fun l' => exists_elim fun p' => pure_elim_left fun ⟨hh, hev, hl⟩ =>
      holdsE_sep_at.trans ?_
    change iprop(⌜e ∈ f⌝ ∧ (interp c w f ∗ LvlM e.slot l' p')) ⊢ _
    iintro ⟨%he, Hi, Hl⟩
    icases (and_intro (hU c w f) .rfl) $$ Hi with ⟨%hu, Hi⟩
    isplitr
    · ipureintro; exact ⟨hφ.1, hφ.2, hu⟩
    iframe Hi
    unfold SeatG0
    iright
    iexists e, l', p'
    iframe Hl
    ipureintro; exact ⟨he, hh, hev, hl⟩

theorem guardC_lvl_at (hU : HeadReq interp) {w : World} {s : Slot} {l : ℚ} {p : C} {x : X} {c : C} :
    (iprop(liftI (IslandsTok.LvlR s l p) ∗ GuardC l x c (interp c)) : tProp GF C) w ⊢
      GQL interp s l p x c w := fun f =>
  embed_sep_at.1.trans <| (sep_mono_right (guardC_at hU f)).trans <| by
    show iprop(LvlM (GF := GF) s l p ∗ (⌜celled c ∧ seat c = x ∧ Islands2.Seat.HeadUniq c f⌝ ∧
        (interp c w f ∗ SeatG0 (GF := GF) l x c f))) ⊢
        iprop(⌜celled c ∧ seat c = x ∧ Islands2.Seat.HeadUniq c f⌝ ∧ (interp c w f ∗ (LvlM s l p ∗ SeatG0 (GF := GF) l x c f)))
    iintro ⟨Hl, %hφ, Hi, HS⟩
    isplitr
    · ipureintro; exact hφ
    iframe Hi HS
    iexact Hl

/-- A token carrying a resource is the bare token and the resource. -/
theorem tok_out {e : Islands2.End C} {A : IProp GF} :
    (Graded.tok e A : Islands2.LPropI GF C) ⊢ iprop(Graded.tok e emp ∗ Graded.embed A) := fun f =>
  pure_elim_left fun hf => (emp_sep.2 : A ⊢ iprop(emp ∗ A)).trans ((sep_mono (and_intro (pure_intro hf) .rfl)
    (and_intro (pure_intro rfl) .rfl)).trans
      (Graded.sep_intro_at (P := Graded.tok e emp) (Q := Graded.embed A) (f₁ := f) (f₂ := ∅)
        (Finset.union_empty f).symm (Finset.disjoint_empty_right f)))

/-! A. The guarded stores. -/

theorem lend_out {w : World} {a : Atom} {c p : C} {l : ℚ} :
    (iprop(∃ s : Slot, ⌜s.atom = a⌝ ∧ (Graded.tok (Islands2.End.key s .edit c p) (LvlM s l p) ∗
      Graded.tok (Islands2.End.claim s p) emp)) : Islands2.LPropI GF C) ⊢
      (iprop(∃ s, ⌜s.atom = a⌝ ∧ (Key s .edit c p ∗ Claim s p ∗ liftI (IslandsTok.LvlR s l p))) : tProp GF C) w := by
  refine exists_elim fun s => .trans ?_ ((exists_intro (Ψ := fun s : Slot => (iprop(⌜s.atom = a⌝ ∧
    (Key (GF := GF) s .edit c p ∗ Claim s p ∗ liftI (IslandsTok.LvlR s l p))) : tProp GF C) w) s).trans
      (Pw.exists_at (Φ := fun s : Slot => iprop(⌜s.atom = a⌝ ∧
        (Key (GF := GF) s .edit c p ∗ Claim s p ∗ liftI (IslandsTok.LvlR s l p))))).2)
  refine and_mono_right ((sep_mono_left tok_out).trans (?_ : _ ⊢ iprop(Graded.tok (Islands2.End.key s .edit c p) emp ∗
    Graded.tok (Islands2.End.claim s p) emp ∗ Graded.embed (LvlM (GF := GF) s l p))))
  iintro ⟨⟨Hk, Hl⟩, Hc⟩
  isplitl [Hk]
  · iexact Hk
  isplitl [Hc]
  · iexact Hc
  · iexact Hl

/-! B. `take` reads (s2): the content comes out seated at the island's level. -/

theorem key_lvl_in {w : World} {s : Slot} {c p : C} {l : ℚ} :
    (iprop(Key s .edit c p ∗ liftI (IslandsTok.LvlR s l p)) : tProp GF C) w ⊢
      (Graded.tok (Islands2.End.key s .edit c p) (LvlM s l p) : Islands2.LPropI GF C) := fun _ =>
  Graded.sep_elim_at fun f₁ f₂ hf _ => Graded.pure_and_sep_elim₂ fun h₁ h₂ => by
    subst h₂; rw [Finset.union_empty] at hf; subst hf h₁; exact and_intro (pure_intro rfl) emp_sep.1

variable (interp) in
/-- A content taken out at a fixed time, with the guard's resource. -/
def SQ (l : ℚ) (x : X) (c : C) (w : World) : Islands2.LPropI GF C :=
  fun f => iprop(interp c w f ∗ SeatG0 (GF := GF) l x c f)

theorem seated_out {w : World} {l : ℚ} {x : X} {c : C} :
    SQ interp l x c w ⊢
      (SeatedC l x c (interp c) : tProp GF C) w := by
  intro f
  unfold SeatedC SQ SeatG0
  refine .trans ?_ (or_mono_right ((exists_mono fun e => (exists_mono fun l' => (exists_at₂).2).trans (exists_at₂).2).trans
    (exists_at₂).2))
  show _ ⊢ iprop((⌜cellAt x c⌝ ∧ interp c w f) ∨ ∃ (e : Islands2.End C) (l' : ℚ) (p' : C),
    ⌜SeatCodes.headE c e ∧ evSeat e = some x ∧ l < l'⌝ ∧
      (iprop(holdsE e (interp c) ∗ liftI (IslandsTok.LvlR e.slot l' p')) : tProp GF C) w f)
  iintro ⟨Hi, (%hc | ⟨%e, %l', %p', %⟨he, hh, hev, hl⟩, Hl⟩)⟩
  · ileft
    isplitr
    · ipureintro; exact hc
    · iexact Hi
  · iright
    iexists e, l', p'
    isplitr
    · ipureintro; exact ⟨hh, hev, hl⟩
    iapply (Graded.sep_intro_at (P := (holdsE e (interp c) : tProp GF C) w)
      (Q := (liftI (IslandsTok.LvlR e.slot l' p') : tProp GF C) w) (f₁ := f) (f₂ := ∅)
      (Finset.union_empty f).symm (Finset.disjoint_empty_right f))
    isplitl [Hi]
    · have hh : interp c w f ⊢ (holdsE e (interp c) : tProp GF C) w f := and_intro (pure_intro he) .rfl
      iapply hh
      iexact Hi
    · have hh : LvlM (GF := GF) e.slot l' p' ⊢ (liftI (IslandsTok.LvlR e.slot l' p') : tProp GF C) w ∅ :=
        and_intro (pure_intro rfl) .rfl
      iapply hh
      iexact Hl

/-! B'. `pull`, `cut`, `done` give the content back seated at the island's level. -/

/-! B''. The levels, read off the registry. -/

theorem ex_pair {s : Slot} :
    (iprop(∃ lp : ℚ × C, liftI (IslandsTok.LvlR s lp.1 lp.2)) : tProp GF C) ⊢
      iprop(∃ (l : ℚ) (p' : C), liftI (IslandsTok.LvlR (GF := GF) s l p')) :=
  exists_elim fun lp => (exists_intro (Ψ := fun p' => (liftI (IslandsTok.LvlR (GF := GF) s lp.1 p') : tProp GF C))
    lp.2).trans (exists_intro (Ψ := fun l => (iprop(∃ (p' : C), liftI (IslandsTok.LvlR (GF := GF) s l p')) : tProp GF C)) lp.1)

/-! B3. Normalisation with seats: each island opened gives its level and (s2) of its content. -/

/-- What an opened island gives besides its content: its level and the seat of its content. -/
def GO (t : Slot) (q c₀ : C) (f : Finset (Islands2.End C)) : IProp GF :=
  iprop(∃ (l₀ : ℚ) (p₀ : C), LvlM t l₀ p₀ ∗ SeatG0 (GF := GF) l₀ (seat q) c₀ f)

variable (interp) in
/-- An opened island's content at a fixed time, with what the island gives. -/
def GQo (w : World) (t : Slot) (q c₀ : C) : LP GF C := fun f => iprop(interp c₀ w f ∗ GO (GF := GF) t q c₀ f)

theorem go_out {w : World} {t : Slot} {q c₀ : C} :
    GQo interp w t q c₀ ⊢
      ∃ (l₀ : ℚ) (p₀ : C), (iprop(liftI (IslandsTok.LvlR t l₀ p₀) ∗ SeatedC l₀ (seat q) c₀ (interp c₀)) : tProp GF C) w :=
  fun f => by
  unfold GQo GO
  iintro ⟨Hi, %l₀, %p₀, #Hl, HS⟩
  iapply (Graded.exists_at (Φ := fun l₀ : ℚ => iprop(∃ p₀ : C, (iprop(liftI (IslandsTok.LvlR t l₀ p₀) ∗
    SeatedC l₀ (seat q) c₀ (interp c₀)) : tProp GF C) w))).2
  iexists l₀
  iapply (Graded.exists_at (Φ := fun p₀ : C => (iprop(liftI (IslandsTok.LvlR t l₀ p₀) ∗
    SeatedC l₀ (seat q) c₀ (interp c₀)) : tProp GF C) w)).2
  iexists p₀
  iapply (Graded.sep_intro_at (P := (liftI (IslandsTok.LvlR t l₀ p₀) : tProp GF C) w)
    (Q := (SeatedC l₀ (seat q) c₀ (interp c₀) : tProp GF C) w) (f₁ := ∅) (f₂ := f)
    (Finset.empty_union f).symm (Finset.disjoint_empty_left f))
  isplitl []
  · iapply (show LvlM (GF := GF) t l₀ p₀ ⊢ (liftI (IslandsTok.LvlR t l₀ p₀) : tProp GF C) w ∅ from
      and_intro (pure_intro rfl) .rfl)
    iexact Hl
  · iapply (seated_out (interp := interp) (w := w) (l := l₀) (x := seat q) (c := c₀) f)
    unfold SQ
    iframe Hi HS

theorem seated_outP {w : World} {l : ℚ} {x : X} {c : C} {P : tProp GF C} :
    withG (P w) (fun g => SeatG0 (GF := GF) l x c g) ⊢ (SeatedC l x c P : tProp GF C) w := by
  intro f
  unfold SeatedC SeatG0 withG
  refine .trans ?_ (or_mono_right ((exists_mono fun e => (exists_mono fun l' => (exists_at₂).2).trans (exists_at₂).2).trans
    (exists_at₂).2))
  show _ ⊢ iprop((⌜cellAt x c⌝ ∧ P w f) ∨ ∃ (e : Islands2.End C) (l' : ℚ) (p' : C),
    ⌜SeatCodes.headE c e ∧ evSeat e = some x ∧ l < l'⌝ ∧
      (iprop(holdsE e P ∗ liftI (IslandsTok.LvlR e.slot l' p')) : tProp GF C) w f)
  iintro ⟨Hi, (%hc | ⟨%e, %l', %p', %⟨he, hh, hev, hl⟩, Hl⟩)⟩
  · ileft
    isplitr
    · ipureintro; exact hc
    · iexact Hi
  · iright
    iexists e, l', p'
    isplitr
    · ipureintro; exact ⟨hh, hev, hl⟩
    iapply (Graded.sep_intro_at (P := (holdsE e P : tProp GF C) w)
      (Q := (liftI (IslandsTok.LvlR e.slot l' p') : tProp GF C) w) (f₁ := f) (f₂ := ∅)
      (Finset.union_empty f).symm (Finset.disjoint_empty_right f))
    isplitl [Hi]
    · have hh : P w f ⊢ (holdsE e P : tProp GF C) w f := and_intro (pure_intro he) .rfl
      iapply hh
      iexact Hi
    · have hh : Islands2.LvlM (GF := GF) e.slot l' p' ⊢ (liftI (IslandsTok.LvlR e.slot l' p') : tProp GF C) w ∅ :=
        and_intro (pure_intro rfl) .rfl
      iapply hh
      iexact Hl

theorem go_outF {w : World} {t : Slot} {q c₁ : C} {f₁ : Finset (Islands2.End C)} :
    (show LP GF C from fun f => iprop(⌜f = f₁⌝ ∧ (interp c₁ w f ∗ GO (GF := GF) t q c₁ f))) ⊢
      ∃ (l₀ : ℚ) (p₀ : C), (iprop(liftI (IslandsTok.LvlR t l₀ p₀) ∗
        SeatedC l₀ (seat q) c₁ (atFp f₁ (interp c₁))) : tProp GF C) w := fun f => by
  unfold GO
  iintro ⟨%hf, Hi, %l₀, %p₀, #Hl, HS⟩
  iapply (Graded.exists_at (Φ := fun l₀ : ℚ => iprop(∃ p₀ : C, (iprop(liftI (IslandsTok.LvlR t l₀ p₀) ∗
    SeatedC l₀ (seat q) c₁ (atFp f₁ (interp c₁))) : tProp GF C) w))).2
  iexists l₀
  iapply (Graded.exists_at (Φ := fun p₀ : C => (iprop(liftI (IslandsTok.LvlR t l₀ p₀) ∗
    SeatedC l₀ (seat q) c₁ (atFp f₁ (interp c₁))) : tProp GF C) w)).2
  iexists p₀
  iapply (Graded.sep_intro_at (P := (liftI (IslandsTok.LvlR t l₀ p₀) : tProp GF C) w)
    (Q := (SeatedC l₀ (seat q) c₁ (atFp f₁ (interp c₁)) : tProp GF C) w) (f₁ := ∅) (f₂ := f)
    (Finset.empty_union f).symm (Finset.disjoint_empty_left f))
  isplitl []
  · iapply (show LvlM (GF := GF) t l₀ p₀ ⊢ (liftI (IslandsTok.LvlR t l₀ p₀) : tProp GF C) w ∅ from
      and_intro (pure_intro rfl) .rfl)
    iexact Hl
  · iapply (seated_outP (w := w) (l := l₀) (x := seat q) (c := c₁) (P := atFp f₁ (interp c₁)) f)
    unfold withG atFp
    iframe HS
    isplit
    · ipureintro; exact hf
    · iexact Hi

/-! D. `seat_live`: along (s2), from an island at the seat `x` of level `l` or above with no busy island at `x` of
    level `l` or above, a stored content with a cell at `x`; its cell is read in the memory. -/

/-- The chain of (s2). -/
theorem seat_chain {lvl : Slot → ℚ} {st : Islands2.St World C} (hX : Islands2.InvXR st)
    (hI : Islands2.Seat.InvSeat2 lvl st) {l : ℚ} {x : X}
    (hq : ∀ t j, Islands2.End.busy t ∈ st.O → st.get t = some j → seat j.prom = x → lvl t < l) :
    ∀ (s : Slot) (i : Islands2.Isl C), st.get s = some i → i.stage ≠ .gone → seat i.prom = x → l ≤ lvl s →
      ∃ t j c f, st.get t = some j ∧ j.stage = .stored c f ∧ cellAt x c := by
  have hP := hX.inv.part
  let T : Finset Slot := (st.tab.map (·.1)).toFinset
  suffices H : ∀ n (s : Slot) (i : Islands2.Isl C), (T.filter (fun t => lvl s ≤ lvl t)).card ≤ n →
      st.get s = some i → i.stage ≠ .gone → seat i.prom = x → l ≤ lvl s →
      ∃ t j c f, st.get t = some j ∧ j.stage = .stored c f ∧ cellAt x c from
    fun s i hi hg hx hl => H _ s i le_rfl hi hg hx hl
  have hmem : ∀ s i, st.get s = some i → s ∈ T.filter (fun t => lvl s ≤ lvl t) := fun s i hi => by
    simp only [Finset.mem_filter, le_refl, and_true]
    exact List.mem_toFinset.2 (Islands2.mem_of_lookup hi)
  intro n
  induction n with
  | zero =>
    intro s i hn hi
    exact absurd (Finset.card_pos.2 ⟨s, hmem s i hi⟩) (by omega)
  | succ n ih =>
    intro s i hn hi hg hx hl
    rcases hs : i.stage with ⟨c, f⟩ | _ | ⟨c, f⟩ | _
    · rcases hI.s2 s i c f hi (.inl hs) with hc | ⟨⟨e, he, hhd⟩, hall⟩
      · exact ⟨s, i, c, f, hi, hs, hx ▸ hc⟩
      · obtain ⟨hev, hlt, j, hj, hjg, hjs⟩ := hall e he hhd
        have hsub : T.filter (fun t => lvl e.slot ≤ lvl t) ⊂ T.filter (fun t => lvl s ≤ lvl t) := by
          refine (Finset.ssubset_iff_of_subset (fun t ht => ?_)).2 ⟨s, hmem s i hi, ?_⟩
          · simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, le_trans hlt.le ht.2⟩
          · simp only [Finset.mem_filter, not_and, not_le]; intro _; exact hlt
        have hcard := Finset.card_lt_card hsub
        exact ih e.slot j (by omega) hj hjg (hjs.trans hx) (le_trans hl hlt.le)
    · exact absurd (hq s i ((hP.busy_out s).1.2 ⟨i, hi, by simp [hs, Islands2.Stage.isOut]⟩) hi hx) (not_lt.2 hl)
    · exact absurd (hq s i ((hP.busy_out s).1.2 ⟨i, hi, by simp [hs, Islands2.Stage.isOut]⟩) hi hx) (not_lt.2 hl)
    · exact absurd hs hg

theorem busy_lvl {m : Islands2.NMap (ℚ × C)} {O : Finset (Islands2.End C)} {l : ℚ} {x : X} :
    iprop(ghost_map_auth (RegG.γL GF) (DFrac.own 1) m ∗
      <pers> ∀ (t : Slot), ⌜Islands2.End.busy t ∈ O⌝ → ∃ (l' : ℚ) (p' : C), ⌜seat p' ≠ x ∨ l' < l⌝ ∧
        LvlM (GF := GF) t l' p') ⊢
      ⌜∀ t, Islands2.End.busy t ∈ O → ∀ l₀ p₀, get? m t.nat = some (l₀, p₀) → seat p₀ = x → l₀ < l⌝ := by
  refine (forall_intro fun t => ?_).trans pure_forall.2
  by_cases hb : Islands2.End.busy t ∈ O
  · have h1 : iprop(<pers> ∀ (t : Slot), ⌜Islands2.End.busy t ∈ O⌝ → ∃ (l' : ℚ) (p' : C), ⌜seat p' ≠ x ∨ l' < l⌝ ∧
          LvlM (GF := GF) t l' p') ⊢ iprop(∃ (l' : ℚ) (p' : C), ⌜seat p' ≠ x ∨ l' < l⌝ ∧ LvlM (GF := GF) t l' p') :=
      persistently_elim.trans ((forall_elim t).trans (pure_imp_elim hb))
    refine (sep_mono_right h1).trans ?_
    iintro ⟨Ha, %l', %p', %hl', Hl⟩
    unfold LvlM
    icases (ghost_map_lookup (GF := GF) (V := ℚ × C) (H := Islands2.NMap)) $$ Ha Hl with %hm
    ipureintro
    intro _ l₀ p₀ hm' hx
    rw [hm] at hm'; cases hm'
    rcases hl' with h | h
    · exact absurd hx h
    · exact h
  · exact pure_intro fun h => absurd h hb

variable [IslandsI.SeatReads GF C X interp]

theorem cell_read_at {w : World} {f : Finset (Islands2.End C)} {c : C} {x : X}
    {S : SeatReads.MemS (GF := GF) (C := C) (interp := interp)} (hc : cellAt x c) :
    iprop(SeatReads.stateR (interp := interp) S ∗ interp c w f) ⊢ ⌜SeatReads.readsAt (interp := interp) S x⌝ :=
  ((sep_mono_left (and_intro (pure_intro rfl) .rfl)).trans
    (Graded.sep_intro_at (P := (liftI (SeatReads.stateR (interp := interp) S) : tProp GF C) w) (Q := interp c w)
      (f₁ := ∅) (f₂ := f) Graded.split_empty.1 Graded.split_empty.2)).trans <|
  ((SeatReads.cell_reads (interp := interp) (S := S) (c := c)) w f).trans <|
    Graded.sep_elim_at fun _ _ _ _ => sep_elim_left.trans (pure_mono fun h => h x hc)

theorem contents_cell_read {w : World} {st : Islands2.St World C} {t : Slot} {j : Islands2.Isl C} {c : C}
    {f : Finset (Islands2.End C)} {x : X} {S : SeatReads.MemS (GF := GF) (C := C) (interp := interp)}
    (hP : Islands2.Part st) (hj : st.get t = some j) (hst : j.stage = .stored c f) (hc : cellAt x c) :
    iprop(Islands2.contents (ii interp) w st ∗ SeatReads.stateR (interp := interp) S) ⊢
      ⌜SeatReads.readsAt (interp := interp) S x⌝ := by
  unfold Islands2.contents
  refine (sep_mono_left (Islands2.star_split (Islands2.mem_of_lookup hj) hP.nodup).1).trans ?_
  have hcj : Islands2.cont (ii interp) w (st.get t) = interp c w f := by simp [Islands2.cont, hj, hst]
  refine (sep_mono_left (sep_mono_left (.of_eq hcj))).trans ?_
  iintro ⟨⟨Hi, -⟩, HS⟩
  iapply (cell_read_at (interp := interp) (w := w) (f := f) (S := S) hc)
  iframe

theorem tokT_mem {w : World} {O : Finset (Islands2.End C)} {e : Islands2.End C} {R : IProp GF} {P : tProp GF C} :
    (iprop(tokT e R ∗ P) : tProp GF C) w O ⊢ ⌜e ∈ O⌝ :=
  Graded.sep_elim_at fun f₁ _ hO _ => sep_elim_left.trans (and_elim_l.trans (pure_mono fun h => by
    subst hO h; simp))

theorem regX_open {st : Islands2.St World C} :
    (Islands2.RegX.X (GF := GF) st : IProp GF) ⊢ iprop(∃ m : Islands2.NMap (ℚ × C),
      ghost_map_auth (RegG.γL GF) (DFrac.own 1) m ∗
      ⌜Islands2.Seat.InvSeat2 (Islands2.lvlOf m) st ∧ Islands2.LvlDom m st⌝ ∗ Islands2.LvlAll m) := .rfl

theorem live_out {A B D : IProp GF} {φ : Prop} (h : iprop(A ∗ B ∗ D) ⊢ ⌜φ⌝) :
    iprop(A ∗ B ∗ D) ⊢ |==> (⌜φ⌝ ∗ A ∗ B) := by
  refine (and_intro h .rfl).trans ?_
  iintro ⟨%hφ, HA, HB, -⟩
  imodintro
  iframe
  ipureintro; exact hφ

end BorrowCheck.BL.IslandsI
