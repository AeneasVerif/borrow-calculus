module

public import BorrowCheck.BL.Logic.RegI3

@[expose] public section

/-! The registry, continued: reads over a tree of islands. A read starts at a view (`read_law`), goes on through
    the ends frozen in the contents read (`push_reg`), and ends (`unread_law`), every content read
    given back. The ticket holds the holes of the islands read and the route token; the
    contents read stay with the reader. A hop into an island already read returns it: nothing new comes out. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le ler settles settlesOn fits)

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]

/-- The hole of a read: the mark `busy s` and the pin, at the read key of `s`. -/
def RHole (s : Slot) (p : Pin W C) : LPropI GF C :=
  tok (End.busy s) (ghost_map_elem (RegG.γH GF) (DFrac.own 1) (s.hk true) p)

variable (interp : C → W → LPropI GF C)

/-- The holes of the islands read (the route, read last first). -/
def holes : List (Slot × Pin W C) → LPropI GF C
  | [] => emp
  | (y, p) :: L => iprop(RHole y p ∗ holes L)

/-- The contents read, at the world `w`. -/
def readsL (w : W) : List (Slot × Pin W C) → LPropI GF C
  | [] => emp
  | (_, p) :: L => iprop(embed (interp p.c w p.f) ∗ readsL w L)

abbrev RHoleI (s : Slot) (p : Pin W C) : IProp GF := ghost_map_elem (RegG.γH GF) (DFrac.own 1) (s.hk true) p

def holesI : List (Slot × Pin W C) → IProp GF
  | [] => emp
  | (y, p) :: L => iprop(RHoleI y p ∗ holesI L)

def readsI (w : W) : List (Slot × Pin W C) → IProp GF
  | [] => emp
  | (_, p) :: L => iprop(interp p.c w p.f ∗ readsI w L)

variable (C) in
/-- The marks of the islands of a route. -/
def bset (L : List Slot) : Finset (End C) := (L.map End.busy).toFinset

/-- A hop from a content to the island `y` through `e`, bounded by `d`: a key (alive), a show key, a claim
    (dead). -/
def Via (w : W) (e : End C) (y : Slot) (d : C) : Prop :=
  (∃ m p, e = .key y m d p) ∧ ¬ dead w y.atom ∨ e = .show y d ∨ e = .claim y d ∧ dead w y.atom

variable [Laws W C]

variable {interp}

/-! Marks. -/

omit [IWorld W] [Codes W C] [Laws W C] in
theorem bset_cons {y : Slot} {L : List Slot} : bset C (y :: L) = insert (End.busy y) (bset C L) := by
  simp [bset]

omit [IWorld W] [Codes W C] [Laws W C] in
theorem mem_bset {y : Slot} {L : List Slot} : End.busy y ∈ bset C L ↔ y ∈ L := by
  simp [bset]

omit [IWorld W] [Codes W C] [Laws W C] in
theorem bset_mono {L L' : List Slot} (h : ∀ x ∈ L, x ∈ L') : bset C L ⊆ bset C L' := by
  intro e he
  simp only [bset, List.mem_toFinset, List.mem_map] at he ⊢
  obtain ⟨x, hx, rfl⟩ := he
  exact ⟨x, h x hx, rfl⟩

omit [IWorld W] [Codes W C] [Laws W C] in
theorem bset_erase {o : Finset (End C)} {s : Slot} {ρ : List Slot} (hd : Disjoint o (bset C (s :: ρ)))
    (hn : (s :: ρ).Nodup) : (o ∪ bset C (s :: ρ)).erase (.busy s) = o ∪ bset C ρ := by
  ext e
  simp only [Finset.mem_erase, Finset.mem_union, bset_cons, Finset.mem_insert]
  constructor
  · rintro ⟨hne, h | h | h⟩
    · exact .inl h
    · exact absurd h hne
    · exact .inr h
  · rintro (h | h)
    · refine ⟨fun he => ?_, .inl h⟩
      subst he
      exact Finset.disjoint_left.1 hd h (by rw [bset_cons]; exact Finset.mem_insert_self _ _)
    · refine ⟨fun he => ?_, .inr (.inr h)⟩
      subst he
      exact (List.nodup_cons.1 hn).1 (mem_bset.1 h)

/-! Grades of the holes, of the contents read and of the ticket. -/

theorem holes_at : ∀ (L : List (Slot × Pin W C)) (g : Finset (End C)),
    holes (GF := GF) L g ⊢ iprop(⌜g = bset C (L.map (·.1))⌝ ∧ holesI L)
  | [], g => by
    simp only [holes, holesI, emp_at]
    iintro ⟨%h, H⟩
    isplit
    · ipureintro; simp [h, bset]
    · iexact H
  | (y, p) :: L, g => by
    simp only [holes, holesI, sep_at, RHole, tok_at]
    iintro ⟨%g₁, %g₂, %hg, ⟨%h1, Hh⟩, HL⟩
    icases holes_at L g₂ $$ HL with ⟨%h3, HL⟩
    isplit
    · ipureintro
      rw [hg.1, h1, h3, List.map_cons, bset_cons]
      simp
    · iframe

theorem holes_intro : ∀ (L : List (Slot × Pin W C)), (L.map (·.1)).Nodup →
    holesI L ⊢ holes (GF := GF) L (bset C (L.map (·.1)))
  | [], _ => by
    simp only [holes, holesI, emp_at]
    iintro H
    isplit
    · ipureintro; simp [bset]
    · iexact H
  | (y, p) :: L, hn => by
    have hy : End.busy y ∉ bset C (L.map (·.1)) := fun h => (List.nodup_cons.1 hn).1 (mem_bset.1 h)
    have ih : holesI L ⊢ holes (GF := GF) L (bset C (L.map (·.1))) := holes_intro L (List.nodup_cons.1 hn).2
    simp only [holes, holesI, sep_at, RHole, tok_at]
    iintro ⟨Hh, HL⟩
    iexists {End.busy y}
    iexists bset C (L.map (·.1))
    isplit
    · ipureintro
      refine ⟨?_, Finset.disjoint_singleton_left.2 hy⟩
      rw [List.map_cons, bset_cons, Finset.insert_eq]
    isplitl [Hh]
    · isplit
      · ipureintro; rfl
      · iexact Hh
    · iapply ih; iexact HL

theorem readsL_at {w : W} : ∀ (L : List (Slot × Pin W C)) (g : Finset (End C)),
    readsL interp w L g ⊢ iprop(⌜g = ∅⌝ ∧ readsI interp w L)
  | [], g => by
    simp only [readsL, readsI, emp_at]
    iintro ⟨%h, H⟩
    isplit
    · ipureintro; exact h
    · iexact H
  | (y, p) :: L, g => by
    simp only [readsL, readsI, sep_at, embed_at]
    iintro ⟨%g₁, %g₂, %hg, ⟨%h1, Hh⟩, HL⟩
    icases readsL_at L g₂ $$ HL with ⟨%h3, HL⟩
    isplit
    · ipureintro; rw [hg.1, h1, h3]; simp
    · iframe

theorem readsL_embed {w : W} {θ : List (Slot × Pin W C)} :
    readsL interp w θ ⊢ (embed (readsI interp w θ) : LPropI GF C) := fun g =>
  (readsL_at θ g).trans (by rw [embed_at])

/-! Model facts. -/

omit [Laws W C] in
theorem hole_reading {st : St W C} {H : NMap (Pin W C)} {V : NMap C} (hA : Agree st H V)
    {y : Slot} {p : Pin W C} (hH : get? H (y.hk true) = some p) :
    ∃ i, st.get y = some i ∧ i.stage = .reading p.c p.f ∧ IWorld.le p.w st.w ∧
      i.code = p.isl.code ∧ i.prom = p.isl.prom := by
  obtain ⟨i, hi, hc, hp, hs⟩ := hA.hole y true p hH
  rcases hs with ⟨h, -⟩ | ⟨-, hs, hw⟩
  · cases h
  · exact ⟨i, hi, hs, hw, hc, hp⟩

theorem no_hole {st : St W C} {H : NMap (Pin W C)} {V : NMap C} (hA : Agree st H V) {y : Slot} {j : Isl C}
    {c : C} {f : Finset (End C)} (hj : st.get y = some j) (hjs : j.stage = .stored c f) (r : Bool) :
    get? H (y.hk r) = none := by
  rcases h' : get? H (y.hk r) with _ | q
  · rfl
  · obtain ⟨k, hk, -, -, h4⟩ := hA.hole y r q h'
    rw [hj] at hk; cases hk
    rcases h4 with ⟨-, -, h4⟩ | ⟨-, h4, -⟩ <;> rw [hjs] at h4 <;> cases h4

/-- Holes elsewhere than at the read key of `s` survive an update of `s` that keeps no hole there. -/
theorem agree_other {st st' : St W C} {H : NMap (Pin W C)} {V : NMap C} (hA : Agree st H V) {s : Slot}
    {i i' : Isl C} (hi : st.get s = some i) (hget : ∀ t, st'.get t = if t = s then some i' else st.get t)
    (hw : st'.w = st.w) (hv : st'.views = st.views)
    (H' : NMap (Pin W C)) (hH' : ∀ t r, t ≠ s → get? H' (t.hk r) = get? H (t.hk r))
    (hnew : ∀ r p, get? H' (s.hk r) = some p → ∃ i, st'.get s = some i ∧ i.code = p.isl.code ∧
      i.prom = p.isl.prom ∧ (r = false ∧ i.kind = p.isl.kind ∧ i.stage = .opened ∨
        r = true ∧ i.stage = .reading p.c p.f ∧ IWorld.le p.w st'.w)) :
    Agree st' H' V := ⟨fun t r p hp => by
  by_cases ht : t = s
  · subst ht; exact hnew r p hp
  · rw [hH' t r ht] at hp
    obtain ⟨k, hk, h⟩ := hA.hole t r p hp
    refine ⟨k, by rw [hget, ite_eq_right ht]; exact hk, ?_⟩
    rw [hw]; exact h, fun t q hq => by rw [hv]; exact hA.view t q hq⟩

theorem hop_target {st : St W C} (hI : Inv st) {e : End C} {y : Slot} {d : C} (hl : st.Loc e)
    (hv : Via st.w e y d) :
    ∃ j, st.get y = some j ∧
      (j.keyEnd y = e ∧ j.code = d ∧ (¬ dead st.w y.atom ∨ j.kind = .show) ∨
        End.claim y j.prom = e ∧ j.prom = d ∧ j.kind ≠ .show ∧ dead st.w y.atom) ∧
      j.stage ≠ .opened ∧ j.stage ≠ .gone := by
  rcases hv with ⟨⟨m, p, rfl⟩, hal⟩ | rfl | ⟨rfl, hdd⟩
  · obtain ⟨j, hj, hkd, he, ho⟩ := hI.part.key_agree y m d p hl
    have hc : j.code = d := by
      unfold Isl.keyEnd at he
      rcases hk : j.kind with (_ | _ | _) | _ <;> rw [hk] at he <;> simp_all
    exact ⟨j, hj, .inl ⟨he, hc, .inl hal⟩, ho, fun hg => hal ((hI.live y j hj).1 hg (.inl hkd))⟩
  · obtain ⟨j, hj, hkd, he, ho⟩ := hI.part.show_agree y d hl
    have hc : j.kind = .show ∧ j.code = d := by
      unfold Isl.keyEnd at he
      rcases hk : j.kind with (_ | _ | _) | _ <;> rw [hk] at he <;> simp_all
    refine ⟨j, hj, .inl ⟨he, hc.2, .inr hc.1⟩, ho, fun hg => ?_⟩
    have := (hI.rd.shown y j hj hc.1 hg).2
    rw [this] at hkd; cases hkd
  · obtain ⟨j, hj, hp, hg, hk⟩ := hI.part.claim_agree y d hl
    exact ⟨j, hj, .inr ⟨by rw [hp], hp, hk, hdd⟩, fun ho => hI.part.out_alive y j hj ho hdd, hg⟩

/-! The gate. -/

/-! One pop: the content read last goes back, its mark ends. -/

omit [Laws W C] in
theorem holes_lookup {H : NMap (Pin W C)} : ∀ θ : List (Slot × Pin W C),
    ⊢ ghost_map_auth (RegG.γH GF) (DFrac.own 1) H -∗ holesI (GF := GF) θ -∗
      ⌜∀ yp ∈ θ, get? H (yp.1.hk true) = some yp.2⌝ ∗ ghost_map_auth (RegG.γH GF) (DFrac.own 1) H ∗ holesI θ
  | [] => by
    iintro HH HC
    isplitl []
    · ipureintro; simp
    · iframe
  | (y, p) :: L => by
    simp only [holesI]
    iintro HH ⟨Hy, HL⟩
    icombine HH Hy gives %h1
    icases holes_lookup L $$ HH HL with ⟨%h2, HH, HL⟩
    isplitl []
    · ipureintro
      intro yp hyp
      rcases List.mem_cons.1 hyp with rfl | h
      · exact h1
      · exact h2 yp h
    · iframe

/-! The target of a hop: an island in place that a read may enter, its content bounded by `B`. -/

/-! The facts a hop needs, read off the registry. -/

/-! A hop into an island not read yet: it is stored; its content comes out, its hole joins the ticket. -/

/-! The start of a read. -/

end BorrowCheck.BL.Islands2
