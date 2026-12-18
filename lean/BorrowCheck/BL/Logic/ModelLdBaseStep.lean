module

public import BorrowCheck.BL.Logic.ModelLdBaseSt

@[expose] public section

/-! Islands, final presentation: every transition preserves the invariant; `DeadLe` follows. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le ler settles settlesOn fits)

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C]

def End.keyOf {C : Type} : End C → Option Slot
  | .key s .. | .show s _ => some s
  | _ => none

omit [IWorld W] [Codes W C] in
theorem lookup_map_set (l : List (Slot × Isl C)) (s t : Slot) (i : Isl C) :
    (l.map fun x => if x.1 = s then (s, i) else x).lookup t =
      if t = s then (l.lookup s).map (fun _ => i) else l.lookup t := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨x, j⟩ := x
    by_cases h1 : x = s
    · subst h1
      by_cases h2 : t = x
      · subst h2; simp [List.lookup]
      · have hb : (t == x) = false := beq_false_of_ne h2
        simp [List.lookup, hb, h2, ih]
    · by_cases h2 : t = x
      · subst h2
        simp [List.lookup, h1]
      · have hb : (t == x) = false := beq_false_of_ne h2
        by_cases h3 : t = s
        · subst h3; simp [List.lookup, h1, hb, ih]
        · simp [List.lookup, h1, hb, h3, ih]

omit [IWorld W] [Codes W C] in
theorem lookup_none_not_mem {l : List (Slot × Isl C)} {s : Slot} (h : l.lookup s = none) :
    s ∉ l.map (·.1) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨x, j⟩ := x
    by_cases hx : s = x
    · subst hx; simp [List.lookup] at h
    · have hb : (s == x) = false := beq_false_of_ne hx
      simp only [List.lookup, hb] at h
      simpa [hx] using ih h

namespace St

omit [Codes W C] in
theorem get_set (st : St W C) (s t : Slot) (i : Isl C) :
    (st.set s i).get t = if t = s then (st.get s).map (fun _ => i) else st.get t :=
  lookup_map_set _ _ _ _

omit [Codes W C] in
theorem set_fst (st : St W C) (s : Slot) (i : Isl C) : (st.set s i).tab.map (·.1) = st.tab.map (·.1) := by
  simp only [set, List.map_map]
  congr 1; funext x; by_cases h : x.1 = s <;> simp [h]

omit [Codes W C] in
theorem inFp_iff (st : St W C) (e : End C) (t : Slot) : st.InFp e t ↔ ∃ i, st.get t = some i ∧ e ∈ i.fp :=
  Iff.rfl

omit [Codes W C] in
/-- Located in the footprint of a slot other than `s`: unchanged by an update of `s`. -/
theorem inFp_of_get {st st' : St W C} {s t : Slot} {e : End C} (ht : t ≠ s)
    (hg : st'.get t = st.get t) : st'.InFp e t ↔ st.InFp e t := by
  rw [inFp_iff, inFp_iff, hg]

omit [Codes W C] in
theorem get_upd {st st' : St W C} {s : Slot} {i i' : Isl C} (hi : st.get s = some i)
    (htab : st'.tab = (st.set s i').tab) (t : Slot) : st'.get t = if t = s then some i' else st.get t := by
  have : st'.get t = (st.set s i').get t := by simp only [St.get, htab]
  rw [this, get_set]
  by_cases h : t = s
  · subst h; rw [if_pos rfl, if_pos rfl, hi]; rfl
  · rw [if_neg h, if_neg h]

omit [Codes W C] in
theorem inFp_upd {st st' : St W C} {s : Slot} {i i' : Isl C} (hi : st.get s = some i)
    (htab : st'.tab = (st.set s i').tab) (e : End C) (t : Slot) :
    st'.InFp e t ↔ (t = s ∧ e ∈ i'.fp) ∨ (t ≠ s ∧ st.InFp e t) := by
  rw [inFp_iff, get_upd hi htab]
  by_cases h : t = s
  · subst h; simp
  · simp [h, inFp_iff]

omit [Codes W C] in
theorem inFp_cur {st : St W C} {s : Slot} {i : Isl C} (hi : st.get s = some i) (e : End C) (t : Slot) :
    st.InFp e t ↔ (t = s ∧ e ∈ i.fp) ∨ (t ≠ s ∧ st.InFp e t) := by
  by_cases h : t = s
  · subst h; rw [inFp_iff, hi]; simp
  · simp [h]

end St

open St

section Lemmas

variable [Laws W C]

omit [Laws W C] in
theorem PartLog.keyEnd_eq {st : St W C} {L : Slot → C → Prop} (hP : PartLog st L) {s : Slot} {i : Isl C} {e : End C}
    (hi : st.get s = some i) (hl : st.Loc e) (hk : e.keyOf = some s) :
    e = i.keyEnd s ∧ i.keyed ∧ i.stage ≠ .opened := by
  match e, hk with
  | .key _ m c p, rfl =>
    obtain ⟨j, hj, hk, he, ho⟩ := hP.key_agree _ m c p hl
    rw [hi] at hj; cases hj; exact ⟨he.symm, hk, ho⟩
  | .show _ c, rfl =>
    obtain ⟨j, hj, hk, he, ho⟩ := hP.show_agree _ c hl
    rw [hi] at hj; cases hj; exact ⟨he.symm, hk, ho⟩

omit [Laws W C] in
theorem PartLog.loc_keyOf {st : St W C} {L : Slot → C → Prop} (hP : PartLog st L) {s : Slot} {e : End C} (hl : st.Loc e)
    (hk : e.keyOf = some s) : st.get s ≠ none := by
  match e, hk with
  | .key _ m c p, rfl => obtain ⟨j, hj, -⟩ := hP.key_agree _ m c p hl; simp [hj]
  | .show _ c, rfl => obtain ⟨j, hj, -⟩ := hP.show_agree _ c hl; simp [hj]

omit [Laws W C] in
theorem Isl.keyEnd_keyOf (s : Slot) (i : Isl C) : (i.keyEnd s).keyOf = some s := by
  unfold Isl.keyEnd; split <;> rfl
/-- Nesting stays well-founded when the new edges all end at `s` and the key of `s` is in no content. -/
theorem wf_of_top {st st' : St W C} (hwf : WellFounded fun t s => st.KeyIn s t) (s : Slot)
    (htop : ∀ y, ¬ st'.KeyIn s y) (hold : ∀ x y, st'.KeyIn x y → y ≠ s → st.KeyIn x y) :
    WellFounded fun t x => st'.KeyIn x t := by
  have hs : Acc (fun t x => st'.KeyIn x t) s := ⟨_, fun y h => absurd h (htop y)⟩
  refine ⟨fun x => ?_⟩
  induction x using hwf.induction with
  | _ x ih =>
  refine ⟨_, fun y h => ?_⟩
  by_cases hy : y = s
  · exact hy ▸ hs
  · exact ih y (hold x y h hy)

omit [Laws W C] in
theorem wf_of_sub {st st' : St W C} (hwf : WellFounded fun t s => st.KeyIn s t)
    (h : ∀ x y, st'.KeyIn x y → st.KeyIn x y) : WellFounded fun t x => st'.KeyIn x t :=
  Subrelation.wf (fun {_ _} hxy => h _ _ hxy) hwf

end Lemmas

/-! The route of a read. -/

section Route

omit [IWorld W] [Codes W C] [DecidableEq C] in
theorem Isl.keyEnd_congr {s : Slot} {i i' : Isl C} (hk : i'.kind = i.kind) (hc : i'.code = i.code)
    (hp : i'.prom = i.prom) : i'.keyEnd s = i.keyEnd s := by
  simp only [Isl.keyEnd, hk, hc, hp]

/-- What a transition keeps of an island on the route. -/
def RtAgree (st st' : St W C) (y : Slot) : Prop :=
  ∀ i, st.get y = some i → ∃ i', st'.get y = some i' ∧ i'.stage = i.stage ∧ i'.prom = i.prom ∧
    (dead st'.w y.atom ↔ dead st.w y.atom) ∧
    (¬ dead st.w y.atom ∨ i.kind = .show → i'.kind = i.kind ∧ i'.code = i.code)

theorem St.Linked.transfer {st st' : St W C} {π : List Slot} (h : st.Linked π)
    (hg : ∀ y ∈ π, RtAgree st st' y) : st'.Linked π := by
  induction h with
  | nil => exact .nil
  | root _ hr ih =>
    refine .root (ih fun y hy => hg y (List.mem_cons_of_mem _ hy)) ?_
    obtain ⟨i, hi, hk, hd⟩ := hr
    obtain ⟨i', hi', -, -, hd', hkc⟩ := hg _ (by simp) i hi
    exact ⟨i', hi', (hkc (.inl hd)).1.trans hk, fun h => hd (hd'.1 h)⟩
  | @hop x y π _ hx hh ih =>
    refine .hop (ih fun y hy => hg y (List.mem_cons_of_mem _ hy)) hx ?_
    obtain ⟨i, j, c, f, hx', hxs, hy, halt⟩ := hh
    obtain ⟨i', hx'', hxs', -⟩ := hg x (List.mem_cons_of_mem _ hx) i hx'
    obtain ⟨j', hy', -, hjp, hd', hkc⟩ := hg _ (by simp) j hy
    refine ⟨i', j', c, f, hx'', hxs'.trans hxs, hy', ?_⟩
    rcases halt with ⟨hm, hd⟩ | ⟨hm, hd⟩
    · refine .inl ⟨?_, hd.imp (fun hd h => hd (hd'.1 h)) (fun h => (hkc hd).1.trans h)⟩
      rw [Isl.keyEnd_congr (hkc hd).1 (hkc hd).2 hjp]; exact hm
    · exact .inr ⟨by rw [hjp]; exact hm, hd'.2 hd⟩

theorem St.Linked.entry {st : St W C} {π : List Slot} (h : st.Linked π) :
    ∀ y ∈ π, st.Root y ∨ ∃ x, st.Hop x y := by
  induction h with
  | nil => simp
  | root _ hr ih =>
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact .inl hr
    · exact ih z hz
  | hop _ _ hh ih =>
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact .inr ⟨_, hh⟩
    · exact ih z hz

theorem RdInv.transfer {st st' : St W C} (hR : RdInv st) (hrt : st'.rt = st.rt)
    (hg : ∀ y ∈ st.rt, RtAgree st st' y)
    (hsh : ∀ s i, st'.get s = some i → i.kind = .show → i.stage = .gone → dead st'.w s.atom ∧ i.keyed = false) :
    RdInv st' := by
  refine ⟨by rw [hrt]; exact hR.linked.transfer hg, by rw [hrt]; exact hR.nodup, fun y hy => ?_, hsh⟩
  rw [hrt] at hy
  obtain ⟨i, c, f, hi, hs⟩ := hR.reading y hy
  obtain ⟨i', hi', hs', -⟩ := hg y hy i hi
  exact ⟨i', c, f, hi', hs'.trans hs⟩

theorem RdInv.of_off {st st' : St W C} (hR : RdInv st) (hrt : st'.rt = st.rt) (hw : st'.w = st.w) {s : Slot}
    (hs : s ∉ st.rt) (hgt : ∀ t, t ≠ s → st'.get t = st.get t)
    (hss : ∀ i', st'.get s = some i' → i'.kind = .show → i'.stage = .gone → dead st.w s.atom ∧ i'.keyed = false) :
    RdInv st' := by
  refine hR.transfer hrt (fun y hy i hi => ?_) (fun t j hj hk hg => ?_)
  · have hys : y ≠ s := fun h => hs (h ▸ hy)
    exact ⟨i, (hgt y hys).trans hi, rfl, rfl, by rw [hw], fun _ => ⟨rfl, rfl⟩⟩
  · rw [hw]
    by_cases ht : t = s
    · rw [ht] at hj ⊢; exact hss j hj hk hg
    · rw [hgt t ht] at hj; exact hR.shown t j hj hk hg

theorem RdInv.not_mem {st : St W C} (hR : RdInv st) {s : Slot} {i : Isl C} (hi : st.get s = some i)
    (hs : ∀ c f, i.stage ≠ .reading c f) : s ∉ st.rt := fun h => by
  obtain ⟨j, c, f, hj, hjs⟩ := hR.reading s h
  rw [hi] at hj; cases hj; exact hs c f hjs

theorem RdInv.none_not_mem {st : St W C} (hR : RdInv st) {s : Slot} (h : st.get s = none) : s ∉ st.rt :=
  fun hm => by
    obtain ⟨j, -, -, hj, -⟩ := hR.reading s hm
    rw [h] at hj; cases hj

/-- An island on the route was entered as the root, through its key (alive or shown) or through its claim
    (dead). -/
theorem RdInv.entry {st : St W C} (hR : RdInv st) {s : Slot} {i : Isl C} (hm : s ∈ st.rt)
    (hi : st.get s = some i) :
    (i.kind = .show ∧ ¬ dead st.w s.atom) ∨ (∃ x, st.InFp (i.keyEnd s) x) ∧ (¬ dead st.w s.atom ∨ i.kind = .show) ∨
      (∃ x, st.InFp (.claim s i.prom) x) ∧ dead st.w s.atom := by
  rcases hR.linked.entry s hm with ⟨j, hj, hk, hd⟩ | ⟨x, k, j, c, f, hx, hxs, hj, halt⟩
  · rw [hi] at hj; cases hj; exact .inl ⟨hk, hd⟩
  · rw [hi] at hj; cases hj
    have hfp : k.fp = f := by simp [Isl.fp, Stage.fp, hxs]
    rcases halt with ⟨hm, hd⟩ | ⟨hm, hd⟩
    · exact .inr (.inl ⟨⟨x, k, hx, by rw [hfp]; exact hm⟩, hd⟩)
    · exact .inr (.inr ⟨⟨x, k, hx, by rw [hfp]; exact hm⟩, hd⟩)

end Route

/-! `lend`. -/

section Lend

variable [Laws W C]

omit [Codes W C] in
theorem St.get_lend (st : St W C) (a : Atom) (c₁ c p : C) (f : Finset (End C)) (t : Slot) :
    (st.lend a c₁ c p f).get t =
      if t = ⟨a, st.next⟩ then some ⟨.key .edit, c, p, .stored c₁ f, true⟩ else st.get t := by
  by_cases h : t = ⟨a, st.next⟩
  · subst h; simp [St.lend, St.get, List.lookup]
  · have hb : (t == ⟨a, st.next⟩) = false := beq_false_of_ne h
    simp [St.lend, St.get, List.lookup, hb, h]

theorem lend_inv {st : St W C} {a : Atom} {c₁ c p : C} {f : Finset (End C)} {L : Slot → C → Prop} (hI : InvLog st L)
    (hp : st.LendPre a c₁ c p f) : InvLog (st.lend a c₁ c p f) L := by
  obtain ⟨hal, hfO, hfits, hle⟩ := hp
  have hP := hI.part
  set s : Slot := ⟨a, st.next⟩ with hs_def
  set i₀ : Isl C := ⟨.key .edit, c, p, .stored c₁ f, true⟩
  set st' := st.lend a c₁ c p f
  have hnone : st.get s = none := by
    by_contra h
    exact absurd (hP.ids_lt s h) (lt_irrefl _)
  have hg : ∀ t, st'.get t = if t = s then some i₀ else st.get t := St.get_lend st a c₁ c p f
  have hgs : st'.get s = some i₀ := by rw [hg, if_pos rfl]
  have hgt : ∀ t, t ≠ s → st'.get t = st.get t := fun t ht => by rw [hg, if_neg ht]
  have hfp : ∀ e t, st'.InFp e t ↔ (t = s ∧ e ∈ f) ∨ st.InFp e t := by
    intro e t
    by_cases ht : t = s
    · subst ht
      have : ¬ st.InFp e s := fun ⟨_, h, _⟩ => by rw [hnone] at h; cases h
      simp only [this, or_false, true_and]
      rw [inFp_iff, hgs]; simp [i₀, Isl.fp, Stage.fp]
    · rw [inFp_of_get ht (hgt t ht)]; simp [ht]
  have hloc : ∀ e, st'.Loc e ↔ st.Loc e ∨ e = .key s .edit c p ∨ e = .claim s p := by
    intro e
    simp only [St.Loc, hfp]
    have hO' : st'.O = st.O \ f ∪ {.key s .edit c p, .claim s p} := rfl
    rw [hO']
    constructor
    · rintro (h | ⟨t, ⟨-, h⟩ | h⟩)
      · simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with ⟨h, -⟩ | h | h
        · exact .inl (.inl h)
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · exact .inl (.inl (hfO h))
      · exact .inl (.inr ⟨t, h⟩)
    · rintro ((h | ⟨t, h⟩) | h | h)
      · by_cases hf : e ∈ f
        · exact .inr ⟨s, .inl ⟨rfl, hf⟩⟩
        · exact .inl (by simp [h, hf])
      · exact .inr ⟨t, .inr h⟩
      · exact .inl (by simp [h])
      · exact .inl (by simp [h])
  have hnloc : ∀ e, st.Loc e → e.keyOf = some s → False := fun e hl hk => hP.loc_keyOf hl hk hnone
  have hnclaim : ∀ q, ¬ st.Loc (.claim s q) := fun q hl => by
    obtain ⟨j, hj, -⟩ := hP.claim_agree s q hl; rw [hnone] at hj; cases hj
  have hloc_ne : ∀ e, st.Loc e → e ≠ .key s .edit c p ∧ e ≠ .claim s p := fun e hl =>
    ⟨fun h => hnloc e hl (by rw [h]; rfl), fun h => hnclaim p (h ▸ hl)⟩
  have hbusyf : ∀ t, End.busy t ∉ f := fun t => Laws.fits_nobusy t hfits
  refine ⟨⟨?g_nodup, ?g_ids, ?g_disjO, ?g_disjF, ?g_key, ?g_shw, ?g_here, ?g_claim, ?g_busy, ?g_unkeyed, ?g_inert,
    ?g_views, ?g_out, ?g_own⟩, ?g_bound, ?g_wf, ?g_dc, ?g_live, ?g_rd, ?g_gone, ?g_exact⟩
  case g_exact =>
    intro t j c₂ f₂ hj hk hs
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      simp [i₀] at hk
    · rw [hgt t ht] at hj; exact hI.exact t j c₂ f₂ hj hk hs
  case g_gone =>
    intro t j hj hg hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; cases hg
    · rw [hgt t ht] at hj; exact hI.gone t j hj hg hk
  case g_nodup =>
    show (s :: st.tab.map (·.1)).Nodup
    exact List.nodup_cons.2 ⟨lookup_none_not_mem hnone, hP.nodup⟩
  case g_ids =>
    refine ⟨Nat.succ_pos _, fun t ht => ?_⟩
    show 0 < t.id ∧ t.id < st.next + 1
    by_cases h : t = s
    · rw [h]; exact ⟨hP.ids.1, Nat.lt_succ_self _⟩
    · exact (hP.ids.2 t (by rwa [hgt t h] at ht)).imp_right Nat.lt_succ_of_lt
  case g_disjO =>
    intro e t h hO
    have hO' : e ∈ st.O \ f ∪ {.key s .edit c p, .claim s p} := hO
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hO'
    rcases (hfp e t).1 h with ⟨-, hf⟩ | h
    · rcases hO' with ⟨-, hn⟩ | h' | h'
      · exact hn hf
      · exact (hloc_ne e (.inl (hfO hf))).1 h'
      · exact (hloc_ne e (.inl (hfO hf))).2 h'
    · rcases hO' with ⟨h', -⟩ | h' | h'
      · exact hP.disjO e t h h'
      · exact (hloc_ne e (.inr ⟨t, h⟩)).1 h'
      · exact (hloc_ne e (.inr ⟨t, h⟩)).2 h'
  case g_disjF =>
    intro e t t' h h'
    rcases (hfp e t).1 h with ⟨rfl, hf⟩ | h <;> rcases (hfp e t').1 h' with ⟨rfl, hf'⟩ | h'
    · rfl
    · exact absurd (hfO hf) (hP.disjO e t' h')
    · exact absurd (hfO hf') (hP.disjO e t h)
    · exact hP.disjF e t t' h h'
  case g_key =>
    intro t m c' p' hl
    rcases (hloc _).1 hl with hl | h | h
    · obtain ⟨j, hj, hk⟩ := hP.key_agree t m c' p' hl
      have ht : t ≠ s := fun h => by rw [h, hnone] at hj; cases hj
      exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
    · cases h; exact ⟨i₀, hgs, rfl, rfl, by simp [i₀]⟩
    · cases h
  case g_shw =>
    intro t c' hl
    rcases (hloc _).1 hl with hl | h | h
    · obtain ⟨j, hj, hk⟩ := hP.show_agree t c' hl
      have ht : t ≠ s := fun h => by rw [h, hnone] at hj; cases hj
      exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
    · cases h
    · cases h
  case g_here =>
    intro t j hj hk ho
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact (hloc _).2 (.inr (.inl rfl))
    · rw [hgt t ht] at hj; exact (hloc _).2 (.inl (hP.key_here t j hj hk ho))
  case g_claim =>
    intro t q hl
    rcases (hloc _).1 hl with hl | h | h
    · obtain ⟨j, hj, hk⟩ := hP.claim_agree t q hl
      have ht : t ≠ s := fun h => by rw [h, hnone] at hj; cases hj
      exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
    · cases h
    · cases h; exact ⟨i₀, hgs, rfl, by simp [i₀], by simp [i₀]⟩
  case g_busy =>
    intro t
    have hO' : ∀ e, e ∈ st'.O ↔ e ∈ st.O \ f ∪ {.key s .edit c p, .claim s p} := fun _ => Iff.rfl
    refine ⟨?_, fun u h => ?_⟩
    · rw [hO']
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        or_false, hbusyf t, not_false_eq_true, and_true]
      rw [(hP.busy_out t).1]
      by_cases ht : t = s
      · subst ht; simp [hnone, hgs, i₀, Stage.isOut]
      · rw [hgt t ht]
    · rcases (hfp _ u).1 h with ⟨-, hf⟩ | h
      · exact hbusyf t hf
      · exact (hP.busy_out t).2 u h
  case g_unkeyed =>
    intro t j hj hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; cases hk
    · rw [hgt t ht] at hj; exact hP.unkeyed t j hj hk
  case g_inert =>
    intro t j hj hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; cases hk
    · rw [hgt t ht] at hj; exact hP.inert t j hj hk
  case g_views =>
    intro t q hq
    obtain ⟨j, hj, hk⟩ := hP.views t q hq
    have ht : t ≠ s := fun h => by rw [h, hnone] at hj; cases hj
    exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
  case g_own =>
    intro t j hj hm hkd hd
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      simp [i₀] at hm
    · rw [hgt t ht] at hj; exact hP.ownDead t j hj hm hkd hd
  case g_out =>
    intro t j hj ho
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; cases ho
    · rw [hgt t ht] at hj; exact hP.out_alive t j hj ho
  case g_bound =>
    intro t j c' f' hj hst
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      rcases hst with h | h <;> cases h
      exact ⟨hle, hfits⟩
    · rw [hgt t ht] at hj; exact hI.bound t j c' f' hj hst
  case g_wf =>
    refine wf_of_top hI.wf s (fun y ⟨j, hj, hy⟩ => ?_) (fun x y ⟨j, hj, hy⟩ hys => ?_)
    · rw [hgs] at hj; cases hj
      rcases (hfp _ y).1 hy with ⟨-, hf⟩ | h'
      · exact hnloc _ (.inl (hfO hf)) (Isl.keyEnd_keyOf _ _)
      · exact hnloc _ (.inr ⟨y, h'⟩) (Isl.keyEnd_keyOf _ _)
    · have hy' := (hfp _ y).1 hy
      rcases hy' with ⟨h, -⟩ | hy'
      · exact absurd h hys
      by_cases hx : x = s
      · subst hx; rw [hgs] at hj; cases hj
        exact (hnloc _ (.inr ⟨y, hy'⟩) (Isl.keyEnd_keyOf _ _)).elim
      · rw [hgt x hx] at hj; exact ⟨j, hj, hy'⟩
  case g_dc =>
    intro t j hj hpl hd hk
    by_cases ht : t = s
    · subst ht; exact absurd hd hal
    · rw [hgt t ht] at hj; exact hI.deadCode t j hj hpl hd hk
  case g_live =>
    intro t j hj
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · rw [hgt t ht] at hj; exact hI.live t j hj
  case g_rd =>
    refine hI.rd.of_off rfl rfl (hI.rd.none_not_mem hnone) hgt fun j hj hk _ => ?_
    rw [hgs] at hj; cases hj; exact absurd hk (by simp [i₀])

end Lend

/-! `take`. -/

section Take

variable [Laws W C]

/-- A take at a port other than a view: the content's ends come out. -/
theorem take_out_inv {st : St W C} {s : Slot} {i : Isl C} {P : Port C} {c₀ : C} {f : Finset (End C)}
    {L : Slot → C → Prop} (hI : InvLog st L) (hp : st.TakePre s i P c₀ f) (hv : ∀ q, P ≠ .view q) :
    InvLog (st.take s i P c₀ f) L := by
  obtain ⟨hwhen, hi, hst, hH⟩ := hp
  have hrel : P.release f = f := by cases P <;> first | rfl | exact absurd rfl (hv _)
  have hP := hI.part
  set i' : Isl C := { i with stage := P.after c₀ f, keyed := P.keyedAfter i.keyed }
  set st' := st.take s i P c₀ f
  set T := Port.toks s i P
  have htab : st'.tab = (st.set s i').tab := rfl
  have hg := get_upd hi htab
  have hgs : st'.get s = some i' := by rw [hg, if_pos rfl]
  have hgt : ∀ t, t ≠ s → st'.get t = st.get t := fun t ht => by rw [hg, if_neg ht]
  have hfp' : i'.fp = ∅ := by cases P <;> first | exact absurd rfl (hv _) | simp [i', Isl.fp, Stage.fp, Port.after]
  have hnp : ¬ i'.InPlace := fun h => by
    cases P <;> first | exact absurd rfl (hv _) | simp [i', Isl.InPlace, Port.after] at h
  have hfpi : i.fp = f := by simp [Isl.fp, Stage.fp, hst]
  have hin' : ∀ e t, st'.InFp e t ↔ t ≠ s ∧ st.InFp e t := fun e t => by
    rw [inFp_upd hi htab, hfp']; simp
  have hins : ∀ e, st.InFp e s ↔ e ∈ f := fun e => by rw [inFp_cur hi, hfpi]; simp
  have hTO : T ⊆ st.O := by
    cases P <;> simp only [St.Holds] at hH
    · exact hH.2
    · simp [T, Port.toks]
    · exact hH.2
    · exact hH.2
    · exact hH.2
  have hTs : ∀ e ∈ T, e = i.keyEnd s ∨ e = .claim s i.prom := by
    intro e he; cases P <;> simp [T, Port.toks] at he <;> simp [he]
  have hfO : ∀ e ∈ f, e ∉ st.O := fun e he => hP.disjO e s ((hins e).2 he)
  have hbf : ∀ t, End.busy t ∉ f := fun t => Laws.fits_nobusy t (hI.bound s i c₀ f hi (.inl hst)).2
  have hO' : ∀ e, e ∈ st'.O ↔ (e ∈ st.O ∧ e ∉ T) ∨ e ∈ f ∨ (P.keeps ∧ e = .busy s) := fun e => by
    show e ∈ (st.O \ T) ∪ P.release f ∪ (if P.keeps then {.busy s} else ∅) ↔ _
    rw [hrel]
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_sdiff]
    by_cases hk : P.keeps = true <;> simp [hk] <;> tauto
  have hloc : ∀ e, st'.Loc e ↔ (st.Loc e ∧ e ∉ T) ∨ (P.keeps ∧ e = .busy s) := by
    intro e
    simp only [St.Loc, hin', hO']
    constructor
    · rintro ((h | h | h) | ⟨t, -, h⟩)
      · exact .inl ⟨.inl h.1, h.2⟩
      · exact .inl ⟨.inr ⟨s, (hins e).2 h⟩, fun hT => hfO e h (hTO hT)⟩
      · exact .inr h
      · exact .inl ⟨.inr ⟨t, h⟩, fun hT => hP.disjO e t h (hTO hT)⟩
    · rintro (⟨h | ⟨t, h⟩, hT⟩ | h)
      · exact .inl (.inl ⟨h, hT⟩)
      · by_cases ht : t = s
        · subst ht; exact .inl (.inr (.inl ((hins e).1 h)))
        · exact .inr ⟨t, ht, h⟩
      · exact .inl (.inr (.inr h))
  have hkeyT : ∀ t, t ≠ s → ∀ e, e.keyOf = some t → e ∉ T := by
    intro t ht e hk hT
    rcases hTs e hT with rfl | rfl
    · rw [Isl.keyEnd_keyOf] at hk; exact ht (Option.some.inj hk).symm
    · cases hk
  -- the key end of `s` after the take: gone with the token, or unchanged
  have hkey_s : ∀ e, st'.Loc e → e.keyOf = some s →
      e = i'.keyEnd s ∧ i'.keyed ∧ i'.stage ≠ .opened := by
    intro e hl hk
    rcases (hloc e).1 hl with ⟨hl, hT⟩ | ⟨-, rfl⟩
    · obtain ⟨he, hkd, -⟩ := hP.keyEnd_eq hi hl hk
      subst he
      cases P <;> simp [T, Port.toks] at hT <;>
        first
        | exact ⟨rfl, hkd, by simp [i', Port.after]⟩
        | (simp only [St.Holds] at hH; rcases hst with _; simp_all)
    · cases hk
  have hrt : st'.rt = st.rt := by
    show P.pushRt s st.rt = st.rt
    cases P <;> first | exact absurd rfl (hv _) | rfl
  refine ⟨⟨?g_nodup, ?g_ids, ?g_disjO, ?g_disjF, ?g_key, ?g_shw, ?g_here, ?g_claim, ?g_busy, ?g_unkeyed, ?g_inert,
    ?g_views, ?g_out, ?g_own⟩, ?g_bound, ?g_wf, ?g_dc, ?g_live, ?g_rd, ?g_gone, ?g_exact⟩
  case g_exact =>
    intro t j c₂ f₂ hj hk hs
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      cases P <;> first | exact absurd rfl (hv _) | simp [i', Port.after] at hs
    · rw [hgt t ht] at hj; exact hI.exact t j c₂ f₂ hj hk hs
  case g_nodup => show ((st.set s i').tab.map (·.1)).Nodup; rw [set_fst]; exact hP.nodup
  case g_ids =>
    refine ⟨hP.ids.1, fun t ht => ?_⟩
    by_cases h : t = s
    · subst h; exact hP.ids.2 _ (by rw [hi]; simp)
    · exact hP.ids.2 t (by rwa [hgt t h] at ht)
  case g_disjO =>
    intro e t h hO
    obtain ⟨ht, h⟩ := (hin' e t).1 h
    rcases (hO' e).1 hO with ⟨hO, -⟩ | hf | ⟨-, rfl⟩
    · exact hP.disjO e t h hO
    · exact ht (hP.disjF e t s h ((hins e).2 hf))
    · exact (hP.busy_out s).2 t h
  case g_disjF =>
    intro e t t' h h'
    exact hP.disjF e t t' ((hin' e t).1 h).2 ((hin' e t').1 h').2
  case g_key =>
    intro t m c p hl
    by_cases ht : t = s
    · subst ht; obtain ⟨he, hk, ho⟩ := hkey_s _ hl rfl; exact ⟨i', hgs, hk, he.symm, ho⟩
    · rcases (hloc _).1 hl with ⟨hl, -⟩ | ⟨-, h⟩
      · obtain ⟨j, hj, hk⟩ := hP.key_agree t m c p hl; exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
      · cases h
  case g_shw =>
    intro t c hl
    by_cases ht : t = s
    · subst ht; obtain ⟨he, hk, ho⟩ := hkey_s _ hl rfl; exact ⟨i', hgs, hk, he.symm, ho⟩
    · rcases (hloc _).1 hl with ⟨hl, -⟩ | ⟨-, h⟩
      · obtain ⟨j, hj, hk⟩ := hP.show_agree t c hl; exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
      · cases h
  case g_here =>
    intro t j hj hk ho
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      have hk0 : i.keyed := by cases P <;> simp_all [i', Port.keyedAfter]
      refine (hloc _).2 (.inl ⟨hP.key_here t i hi hk0 (by rw [hst]; simp), fun hT => ?_⟩)
      cases P <;> simp [T, Port.toks, i', Port.after, Port.keyedAfter] at hT ho hk
      · exact absurd hT (by unfold Isl.keyEnd; split <;> simp)
    · rw [hgt t ht] at hj
      exact (hloc _).2 (.inl ⟨hP.key_here t j hj hk ho, hkeyT t ht _ (Isl.keyEnd_keyOf _ _)⟩)
  case g_claim =>
    intro t q hl
    rcases (hloc _).1 hl with ⟨hl, hT⟩ | ⟨-, h⟩
    · obtain ⟨j, hj, hq, hg', hk⟩ := hP.claim_agree t q hl
      by_cases ht : t = s
      · subst ht; rw [hi] at hj; cases hj
        refine ⟨i', hgs, hq, ?_, hk⟩
        cases P <;> simp [T, Port.toks, hq] at hT <;> simp [i', Port.after]
        · simp only [St.Holds] at hH; exact absurd hH.1 hk
      · exact ⟨j, by rw [hgt t ht]; exact hj, hq, hg', hk⟩
    · cases h
  case g_busy =>
    intro t
    refine ⟨?_, fun u h => (hP.busy_out t).2 u ((hin' _ u).1 h).2⟩
    rw [hO']
    have hbT : End.busy t ∉ T := fun hT => by
      rcases hTs _ hT with h | h
      · have := Isl.keyEnd_keyOf s i; rw [← h] at this; cases this
      · cases h
    simp only [hbT, not_false_eq_true, and_true, hbf t, false_or]
    by_cases ht : t = s
    · subst ht
      have hno : End.busy t ∉ st.O := fun h => by
        obtain ⟨j, hj, ho⟩ := (hP.busy_out t).1.1 h
        rw [hi] at hj; cases hj; rw [hst] at ho; cases ho
      simp only [hno, false_or, true_and, hgs, Option.some.injEq, exists_eq_left']
      cases P <;> simp [i', Port.after, Stage.isOut, Port.keeps]
    · rw [(hP.busy_out t).1, hgt t ht]; simp [ht]
  case g_unkeyed =>
    intro t j hj hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      cases P
      · simp only [St.Holds, T, Port.toks, Finset.singleton_subset_iff] at hH
        obtain ⟨-, hk', -⟩ := hP.keyEnd_eq hi (.inl hH.2) (Isl.keyEnd_keyOf _ _)
        simp [i', Port.keyedAfter, hk'] at hk
      · exact absurd rfl (hv _)
      all_goals exact .inr (.inl rfl)
    · rw [hgt t ht] at hj; exact hP.unkeyed t j hj hk
  case g_inert =>
    intro t j hj hm
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact hP.inert t i hi hm
    · rw [hgt t ht] at hj; exact hP.inert t j hj hm
  case g_views =>
    intro t q hq
    obtain ⟨j, hj, hk⟩ := hP.views t q hq
    by_cases ht : t = s
    · subst ht; rw [hi] at hj; cases hj; exact ⟨i', hgs, hk⟩
    · exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
  case g_own =>
    intro t j hj hm hkd hd
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      cases P <;> simp [i', Port.keyedAfter] at hkd hm <;> exact hP.ownDead _ i hi hm hkd hd
    · rw [hgt t ht] at hj; exact hP.ownDead t j hj hm hkd hd
  case g_out =>
    intro t j hj ho
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      cases P <;> simp [i', Port.after, Stage.isOut] at ho <;> exact hwhen
    · rw [hgt t ht] at hj; exact hP.out_alive t j hj ho
  case g_bound =>
    intro t j c f' hj hs
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      cases P <;> simp [i', Port.after] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact hI.bound t i c₀ f hi (.inl hst)
    · rw [hgt t ht] at hj; exact hI.bound t j c f' hj hs
  case g_wf =>
    refine wf_of_sub hI.wf fun x y ⟨j, hj, hy⟩ => ?_
    obtain ⟨-, hy2⟩ := (hin' _ y).1 hy
    by_cases hx : x = s
    · subst hx; rw [hgs] at hj; cases hj; exact ⟨i, hi, hy2⟩
    · rw [hgt x hx] at hj; exact ⟨j, hj, hy2⟩
  case g_dc =>
    intro t j hj hpl hd hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact absurd hpl hnp
    · rw [hgt t ht] at hj; exact hI.deadCode t j hj hpl hd hk
  case g_live =>
    intro t j hj
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      refine ⟨fun hg hk => ?_, fun c f h => ?_⟩
      · cases P with
        | key => simp [i', Port.after] at hg
        | view _ => exact absurd rfl (hv _)
        | claim => exact hwhen
        | both =>
          rcases hk with hk | hm
          · simp [i', Port.keyedAfter] at hk
          · simp only [St.Holds] at hH; simp [i', hH.1] at hm
        | shown => exact hwhen
      · cases P <;> first | exact absurd rfl (hv _) | simp [i', Port.after] at h
    · rw [hgt t ht] at hj
      exact ⟨(hI.live t j hj).1, fun c f h => by rw [hrt]; exact (hI.live t j hj).2 c f h⟩
  case g_gone =>
    intro t j hj hg hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      have hpl : i.InPlace := by simp [Isl.InPlace, hst]
      cases P <;> simp [i', Port.after, Port.keyedAfter] at hg hk
      simp only [St.Holds] at hH
      exact hI.deadCode t i hi hpl hwhen hH.1
    · rw [hgt t ht] at hj; exact hI.gone t j hj hg hk
  case g_rd =>
    refine hI.rd.of_off hrt rfl (hI.rd.not_mem hi fun c f h => by rw [hst] at h; cases h) hgt fun j hj hk hg => ?_
    rw [hgs] at hj; cases hj
    have hk' : i.kind = .show := hk
    have hg' : P.after c₀ f = .gone := hg
    cases P
    · cases hg'
    · exact absurd rfl (hv _)
    · simp only [St.Holds] at hH; exact absurd hk' hH.1
    · simp only [St.Holds] at hH; rw [hH.1] at hk'; cases hk'
    · exact ⟨hwhen, rfl⟩

/-- A read: the content stays in place, only the mark `busy` comes out. -/
theorem read_inv {st : St W C} {s : Slot} {i : Isl C} {q c₀ : C} {f : Finset (End C)}
    {L : Slot → C → Prop} (hI : InvLog st L)
    (hp : st.TakePre s i (.view q) c₀ f) : InvLog (st.take s i (.view q) c₀ f) L := by
  obtain ⟨-, hi, hst, hpush⟩ := hp
  have hP := hI.part
  set i' : Isl C := { i with stage := .reading c₀ f }
  set st' := st.take s i (.view q) c₀ f
  have htab : st'.tab = (st.set s i').tab := rfl
  have hg := get_upd hi htab
  have hgs : st'.get s = some i' := by rw [hg, if_pos rfl]
  have hgt : ∀ t, t ≠ s → st'.get t = st.get t := fun t ht => by rw [hg, if_neg ht]
  have hin' : ∀ e t, st'.InFp e t ↔ st.InFp e t := fun e t => by
    have hf : i'.fp = i.fp := by simp [i', Isl.fp, Stage.fp, hst]
    rw [inFp_upd hi htab, hf]; exact (inFp_cur hi e t).symm
  have hO' : ∀ e, e ∈ st'.O ↔ e ∈ st.O ∨ e = .busy s := fun e => by
    show e ∈ (st.O \ Port.toks s i (.view q)) ∪ Port.release f (.view q) ∪
      (if Port.keeps (C := C) (.view q) then {.busy s} else ∅) ↔ _
    simp [Port.toks, Port.release, Port.keeps, or_comm]
  have hloc : ∀ e, st'.Loc e ↔ st.Loc e ∨ e = .busy s := by
    intro e
    simp only [St.Loc, hin', hO']
    tauto
  have hpl : i.InPlace := by simp [Isl.InPlace, hst]
  have hpl' : i'.InPlace := by simp [Isl.InPlace, i']
  have hnb : End.busy s ∉ st.O := fun h => by
    obtain ⟨j, hj, ho⟩ := (hP.busy_out s).1.1 h
    rw [hi] at hj; cases hj; rw [hst] at ho; cases ho
  refine ⟨⟨?g_nodup, ?g_ids, ?g_disjO, ?g_disjF, ?g_key, ?g_shw, ?g_here, ?g_claim, ?g_busy, ?g_unkeyed, ?g_inert,
    ?g_views, ?g_out, ?g_own⟩, ?g_bound, ?g_wf, ?g_dc, ?g_live, ?g_rd, ?g_gone, ?g_exact⟩
  case g_exact =>
    intro t j c₂ f₂ hj hk hs
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      have h2 : c₂ = c₀ := by rcases hs with hs | hs <;> simp [i'] at hs; exact hs.1.symm
      rw [h2]; exact hI.exact t i c₀ f hi hk (.inl hst)
    · rw [hgt t ht] at hj; exact hI.exact t j c₂ f₂ hj hk hs
  case g_nodup => show ((st.set s i').tab.map (·.1)).Nodup; rw [set_fst]; exact hP.nodup
  case g_ids =>
    refine ⟨hP.ids.1, fun t ht => ?_⟩
    by_cases h : t = s
    · subst h; exact hP.ids.2 _ (by rw [hi]; simp)
    · exact hP.ids.2 t (by rwa [hgt t h] at ht)
  case g_disjO =>
    intro e t h hO
    rw [hin'] at h
    rcases (hO' e).1 hO with hO | rfl
    · exact hP.disjO e t h hO
    · exact (hP.busy_out s).2 t h
  case g_disjF => intro e t t' h h'; rw [hin'] at h h'; exact hP.disjF e t t' h h'
  case g_key =>
    intro t m c p hl
    rcases (hloc _).1 hl with hl | h
    · obtain ⟨j, hj, hk⟩ := hP.key_agree t m c p hl
      by_cases ht : t = s
      · subst ht; rw [hi] at hj; cases hj
        exact ⟨i', hgs, hk.1, hk.2.1, by simp [i']⟩
      · exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
    · cases h
  case g_shw =>
    intro t c hl
    rcases (hloc _).1 hl with hl | h
    · obtain ⟨j, hj, hk⟩ := hP.show_agree t c hl
      by_cases ht : t = s
      · subst ht; rw [hi] at hj; cases hj
        exact ⟨i', hgs, hk.1, hk.2.1, by simp [i']⟩
      · exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
    · cases h
  case g_here =>
    intro t j hj hk ho
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      exact (hloc _).2 (.inl (hP.key_here t i hi hk hpl.1))
    · rw [hgt t ht] at hj; exact (hloc _).2 (.inl (hP.key_here t j hj hk ho))
  case g_claim =>
    intro t q' hl
    rcases (hloc _).1 hl with hl | h
    · obtain ⟨j, hj, hq, hg', hk⟩ := hP.claim_agree t q' hl
      by_cases ht : t = s
      · subst ht; rw [hi] at hj; cases hj; exact ⟨i', hgs, hq, by simp [i'], hk⟩
      · exact ⟨j, by rw [hgt t ht]; exact hj, hq, hg', hk⟩
    · cases h
  case g_busy =>
    intro t
    refine ⟨?_, fun u h => (hP.busy_out t).2 u ((hin' _ u).1 h)⟩
    rw [hO']
    by_cases ht : t = s
    · subst ht; simp [hnb, hgs, i', Stage.isOut]
    · rw [(hP.busy_out t).1, hgt t ht]; simp [ht]
  case g_unkeyed =>
    intro t j hj hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      rcases hP.unkeyed t i hi hk with ⟨hm, -⟩ | hg' | ⟨hm, -, hf⟩
      · exact .inl ⟨hm, by simp [i']⟩
      · exact absurd hg' hpl.2
      · exact .inr (.inr ⟨hm, by simp [i'], hf⟩)
    · rw [hgt t ht] at hj; exact hP.unkeyed t j hj hk
  case g_inert =>
    intro t j hj hm
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact hP.inert t i hi hm
    · rw [hgt t ht] at hj; exact hP.inert t j hj hm
  case g_views =>
    intro t q' hq
    obtain ⟨j, hj, hk, hl⟩ := hP.views t q' hq
    by_cases ht : t = s
    · subst ht; rw [hi] at hj; cases hj; exact ⟨i', hgs, hk, hl⟩
    · exact ⟨j, by rw [hgt t ht]; exact hj, hk, hl⟩
  case g_own =>
    intro t j hj hm hkd hd
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      exact hP.ownDead _ i hi hm hkd hd
    · rw [hgt t ht] at hj; exact hP.ownDead t j hj hm hkd hd
  case g_out =>
    intro t j hj ho
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; cases ho
    · rw [hgt t ht] at hj; exact hP.out_alive t j hj ho
  case g_bound =>
    intro t j c f' hj hs
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      rcases hs with h | h <;> simp [i'] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hI.bound t i c₀ f hi (.inl hst)
    · rw [hgt t ht] at hj; exact hI.bound t j c f' hj hs
  case g_wf =>
    refine wf_of_sub hI.wf fun x y ⟨j, hj, hy⟩ => ?_
    rw [hin'] at hy
    by_cases hx : x = s
    · subst hx; rw [hgs] at hj; cases hj; exact ⟨i, hi, hy⟩
    · rw [hgt x hx] at hj; exact ⟨j, hj, hy⟩
  case g_dc =>
    intro t j hj hp hd hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact hI.deadCode t i hi hpl hd hk
    · rw [hgt t ht] at hj; exact hI.deadCode t j hj hp hd hk
  case g_live =>
    intro t j hj
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      exact ⟨fun h => (by simp [i'] at h), fun _ _ _ => List.mem_cons_self ..⟩
    · rw [hgt t ht] at hj
      exact ⟨(hI.live t j hj).1, fun c f h => List.mem_cons_of_mem _ ((hI.live t j hj).2 c f h)⟩
  case g_gone =>
    intro t j hj hg hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; simp [i'] at hg
    · rw [hgt t ht] at hj; exact hI.gone t j hj hg hk
  case g_rd =>
    have hsn : s ∉ st.rt := hI.rd.not_mem hi fun c f h => by rw [hst] at h; cases h
    have hag : ∀ y ∈ st.rt, RtAgree st st' y := fun y hy j hj => by
      have hys : y ≠ s := fun h => hsn (h ▸ hy)
      exact ⟨j, (hgt y hys).trans hj, rfl, rfl, Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩
    have hpush' : st.PushOK s := hpush
    have hrt : st'.rt = s :: st.rt := rfl
    refine ⟨?_, by rw [hrt]; exact List.nodup_cons.2 ⟨hsn, hI.rd.nodup⟩, fun y hy => ?_, fun t j hj hk hg => ?_⟩
    · rw [hrt]
      have hL : st'.Linked st.rt := hI.rd.linked.transfer hag
      rcases hpush' with ⟨j, hj, hk, hd⟩ | ⟨x, hxm, k, j, c, f, hx, hxs, hj, halt⟩
      · rw [hi] at hj; cases hj
        exact .root hL ⟨i', hgs, hk, hd⟩
      · rw [hi] at hj; cases hj
        have hxs' : x ≠ s := fun h => hsn (h ▸ hxm)
        exact .hop hL hxm ⟨k, i', c, f, (hgt x hxs').trans hx, hxs, hgs, halt⟩
    · rw [hrt] at hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨i', c₀, f, hgs, rfl⟩
      · obtain ⟨j, c, f, hj, hjs⟩ := hI.rd.reading y hy
        obtain ⟨j', hj', hjs', -⟩ := hag y hy j hj
        exact ⟨j', c, f, hj', hjs'.trans hjs⟩
    · by_cases ht : t = s
      · rw [ht, hgs] at hj; cases hj; simp [i'] at hg
      · rw [hgt t ht] at hj; exact hI.rd.shown t j hj hk hg

theorem take_inv {st : St W C} {s : Slot} {i : Isl C} {P : Port C} {c₀ : C} {f : Finset (End C)}
    {L : Slot → C → Prop} (hI : InvLog st L)
    (hp : st.TakePre s i P c₀ f) : InvLog (st.take s i P c₀ f) L := by
  cases P with
  | view q => exact read_inv hI hp
  | _ => exact take_out_inv hI hp fun _ h => by cases h

end Take

/-! `put`. -/

section Put

variable [Laws W C]

/-- A put at a key: the new content's ends go in, a fresh key end comes out. -/
theorem put_key_inv {st : St W C} {s : Slot} {i : Isl C} {P : Port C} {c₀ : C} {f : Finset (End C)} {c₁ c' : C}
    {f' : Finset (End C)} {L : Slot → C → Prop} (hI : InvLog st L) (hp : st.PutPreX L s i P c₀ f c₁ c' f') (hkP : P = .key) :
    InvLog (st.put s i P c₁ c' f') L := by
  obtain ⟨hi, hcase0, hfO, hfits, hok⟩ := hp
  have hok' : le st.w c₁ c' := by subst hkP; exact hok.1
  have hcase : i.stage = .opened ∧ P = .key ∨ i.stage = .reading c₀ f ∧ (∃ q, P = .view q) ∧ True := by
    rcases hcase0 with h | ⟨-, ⟨q, h⟩, -⟩
    · exact .inl h
    · rw [hkP] at h; cases h
  have hrel : P.release f' = f' := by rw [hkP]; rfl
  rw [hrel] at hfO
  have hP := hI.part
  set i' : Isl C := { i with code := P.newCode c' i.code, stage := .stored c₁ f' }
  set st' := st.put s i P c₁ c' f'
  set A := P.back (i'.keyEnd s)
  have htab : st'.tab = (st.set s i').tab := rfl
  have hg := get_upd hi htab
  have hgs : st'.get s = some i' := by rw [hg, if_pos rfl]
  have hgt : ∀ t, t ≠ s → st'.get t = st.get t := fun t ht => by rw [hg, if_neg ht]
  have hout : i.stage.isOut := by rcases hcase with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h, Stage.isOut]
  have hgone : i.stage ≠ .gone := by rcases hcase with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hfpi : i.fp = ∅ := by
    rcases hcase with ⟨h, -⟩ | ⟨-, ⟨q, h⟩, -⟩
    · simp [Isl.fp, Stage.fp, h]
    · rw [hkP] at h; cases h
  have hke : i'.keyEnd s = i.keyEnd s ∨ P = .key := by
    rcases hcase with ⟨-, h⟩ | ⟨-, ⟨q, rfl⟩, -⟩
    · exact .inr h
    · exact .inl rfl
  have hin' : ∀ e t, st'.InFp e t ↔ (t = s ∧ e ∈ f') ∨ (t ≠ s ∧ st.InFp e t) := fun e t => by
    rw [inFp_upd hi htab]; rfl
  have hins : ∀ e, ¬ st.InFp e s := fun e h => by rw [inFp_cur hi, hfpi] at h; simp at h
  have hfO' : ∀ e ∈ f', e ∈ st.O ∧ e ≠ .busy s := fun e he => by
    have := hfO he; rw [Finset.mem_erase] at this; exact ⟨this.2, this.1⟩
  have hbf : ∀ t, End.busy t ∉ f' := fun t => Laws.fits_nobusy t hfits
  have hAe : ∀ e, e ∈ A ↔ P = .key ∧ e = i'.keyEnd s := fun e => by cases P <;> simp [A, Port.back]
  have hAnew : ∀ e ∈ A, ¬ st.Loc e := by
    intro e he hl
    obtain ⟨rfl, rfl⟩ := (hAe e).1 he
    obtain ⟨-, -, ho⟩ := hP.keyEnd_eq hi hl (Isl.keyEnd_keyOf _ _)
    rcases hcase with ⟨h, -⟩ | ⟨-, ⟨q, h⟩, -⟩
    · exact ho h
    · cases h
  have hO' : ∀ e, e ∈ st'.O ↔ (e ∈ st.O ∧ e ≠ .busy s ∧ e ∉ f') ∨ e ∈ A := fun e => by
    show e ∈ (st.O.erase (.busy s)) \ P.release f' ∪ A ↔ _
    rw [hrel]
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]; tauto
  have hloc : ∀ e, st'.Loc e ↔ (st.Loc e ∧ e ≠ .busy s) ∨ e ∈ A := by
    intro e
    simp only [St.Loc, hin', hO']
    constructor
    · rintro ((⟨h, hb, -⟩ | h) | ⟨t, ⟨-, h⟩ | ⟨-, h⟩⟩)
      · exact .inl ⟨.inl h, hb⟩
      · exact .inr h
      · exact .inl ⟨.inl (hfO' e h).1, (hfO' e h).2⟩
      · exact .inl ⟨.inr ⟨t, h⟩, fun hb => (hP.busy_out s).2 t (hb ▸ h)⟩
    · rintro (⟨h | ⟨t, h⟩, hb⟩ | h)
      · by_cases hf : e ∈ f'
        · exact .inr ⟨s, .inl ⟨rfl, hf⟩⟩
        · exact .inl (.inl ⟨h, hb, hf⟩)
      · have ht : t ≠ s := fun ht => hins e (ht ▸ h)
        exact .inr ⟨t, .inr ⟨ht, h⟩⟩
      · exact .inl (.inr h)
  have hopk : P = .key → i.stage = .opened := fun h => by
    rcases hcase with ⟨ho, -⟩ | ⟨-, ⟨q, rfl⟩, -⟩
    · exact ho
    · cases h
  have hkd : P = .key → i.keyed := fun h => by
    cases hk : i.keyed
    · rcases hP.unkeyed s i hi hk with ⟨-, ho⟩ | hg' | ⟨-, ho, -⟩
      · exact absurd (hopk h) ho
      · exact absurd hg' hgone
      · exact absurd (hopk h) ho
    · rfl
  have hkey_s : ∀ e, st'.Loc e → e.keyOf = some s → e = i'.keyEnd s ∧ i'.keyed ∧ i'.stage ≠ .opened := by
    intro e hl hk
    rcases (hloc e).1 hl with ⟨hl, -⟩ | hA
    · obtain ⟨he, hk', ho⟩ := hP.keyEnd_eq hi hl hk
      rcases hke with h | h
      · exact ⟨he.trans h.symm, hk', by simp [i']⟩
      · exact absurd (hopk h) ho
    · obtain ⟨h, rfl⟩ := (hAe e).1 hA
      exact ⟨rfl, hkd h, by simp [i']⟩
  have hAs : ∀ e ∈ A, e.keyOf = some s := fun e he => by
    obtain ⟨-, rfl⟩ := (hAe e).1 he; exact Isl.keyEnd_keyOf _ _
  have halive : ¬ dead st.w s.atom := hP.out_alive s i hi (hopk hkP)
  have hrt : st'.rt = st.rt := by show P.popRt st.rt = st.rt; rw [hkP]; rfl
  refine ⟨⟨?g_nodup, ?g_ids, ?g_disjO, ?g_disjF, ?g_key, ?g_shw, ?g_here, ?g_claim, ?g_busy, ?g_unkeyed, ?g_inert,
    ?g_views, ?g_out, ?g_own⟩, ?g_bound, ?g_wf, ?g_dc, ?g_live, ?g_rd, ?g_gone, ?g_exact⟩
  case g_exact =>
    intro t j c₂ f₂ hj hk hs
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      subst hkP
      have hk' : i.kind = .show := hk
      simp [Port.okX, hk'] at hok
    · rw [hgt t ht] at hj; exact hI.exact t j c₂ f₂ hj hk hs
  case g_nodup => show ((st.set s i').tab.map (·.1)).Nodup; rw [set_fst]; exact hP.nodup
  case g_ids =>
    refine ⟨hP.ids.1, fun t ht => ?_⟩
    by_cases h : t = s
    · subst h; exact hP.ids.2 _ (by rw [hi]; simp)
    · exact hP.ids.2 t (by rwa [hgt t h] at ht)
  case g_disjO =>
    intro e t h hO
    rcases (hO' e).1 hO with ⟨hO2, -, hnf⟩ | hA
    · rcases (hin' e t).1 h with ⟨-, hf⟩ | ⟨-, h2⟩
      · exact hnf hf
      · exact hP.disjO e t h2 hO2
    · rcases (hin' e t).1 h with ⟨-, hf⟩ | ⟨-, h2⟩
      · exact hAnew e hA (.inl (hfO' e hf).1)
      · exact hAnew e hA (.inr ⟨t, h2⟩)
  case g_disjF =>
    intro e t t' h h'
    rcases (hin' e t).1 h with ⟨rfl, hf⟩ | ⟨ht, h2⟩ <;> rcases (hin' e t').1 h' with ⟨rfl, hf'⟩ | ⟨ht', h2'⟩
    · rfl
    · exact absurd (hfO' e hf).1 (hP.disjO e t' h2')
    · exact absurd (hfO' e hf').1 (hP.disjO e t h2)
    · exact hP.disjF e t t' h2 h2'
  case g_key =>
    intro t m c p hl
    by_cases ht : t = s
    · subst ht; obtain ⟨he, hk, ho⟩ := hkey_s _ hl rfl; exact ⟨i', hgs, hk, he.symm, ho⟩
    · rcases (hloc _).1 hl with ⟨hl, -⟩ | hA
      · obtain ⟨j, hj, hk⟩ := hP.key_agree t m c p hl; exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
      · exact absurd (Option.some.inj (hAs _ hA)) ht
  case g_shw =>
    intro t c hl
    by_cases ht : t = s
    · subst ht; obtain ⟨he, hk, ho⟩ := hkey_s _ hl rfl; exact ⟨i', hgs, hk, he.symm, ho⟩
    · rcases (hloc _).1 hl with ⟨hl, -⟩ | hA
      · obtain ⟨j, hj, hk⟩ := hP.show_agree t c hl; exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
      · exact absurd (Option.some.inj (hAs _ hA)) ht
  case g_here =>
    intro t j hj hk ho
    have hkb : ∀ u (k : Isl C), k.keyEnd u ≠ .busy s := fun u k h => by
      have := Isl.keyEnd_keyOf u k; rw [h] at this; cases this
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      rcases hcase with ⟨-, rfl⟩ | ⟨hr, ⟨q, rfl⟩, -⟩
      · exact (hloc _).2 (.inr ((hAe _).2 ⟨rfl, rfl⟩))
      · exact (hloc _).2 (.inl ⟨hP.key_here t i hi hk (by rw [hr]; simp), hkb _ _⟩)
    · rw [hgt t ht] at hj
      exact (hloc _).2 (.inl ⟨hP.key_here t j hj hk ho, hkb _ _⟩)
  case g_claim =>
    intro t q hl
    rcases (hloc _).1 hl with ⟨hl, -⟩ | hA
    · obtain ⟨j, hj, hq, hg', hk⟩ := hP.claim_agree t q hl
      by_cases ht : t = s
      · subst ht; rw [hi] at hj; cases hj
        exact ⟨i', hgs, hq, by simp [i'], hk⟩
      · exact ⟨j, by rw [hgt t ht]; exact hj, hq, hg', hk⟩
    · have := hAs _ hA; cases this
  case g_busy =>
    intro t
    refine ⟨?_, fun u h => ?_⟩
    · rw [hO']
      have hbA : End.busy t ∉ A := fun hA => by
        have := hAs _ hA; cases this
      simp only [hbA, or_false, hbf t, not_false_eq_true, and_true]
      by_cases ht : t = s
      · subst ht; simp [hgs, i', Stage.isOut]
      · rw [(hP.busy_out t).1, hgt t ht]; simp [ht]
    · rcases (hin' _ u).1 h with ⟨-, hf⟩ | ⟨-, h⟩
      · exact hbf t hf
      · exact (hP.busy_out t).2 u h
  case g_unkeyed =>
    intro t j hj hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      rcases hP.unkeyed t i hi hk with ⟨hm, -⟩ | hg' | ⟨hm, -, hf⟩
      · exact .inl ⟨hm, by simp [i']⟩
      · exact absurd hg' hgone
      · have hP' : P ≠ .key := fun h => by have := hkd h; rw [hk] at this; cases this
        have hc : P.newCode c' i.code = i.code := by cases P <;> first | rfl | exact absurd rfl hP'
        refine .inr (.inr ⟨hm, by simp [i'], ?_⟩)
        show FundedOnX L (dead st.w) st.w (P.newCode c' i.code)
        rw [hc]; exact hf
    · rw [hgt t ht] at hj; exact hP.unkeyed t j hj hk
  case g_inert =>
    intro t j hj hm
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      rcases hcase with ⟨-, rfl⟩ | ⟨-, ⟨q, rfl⟩, -⟩
      · simp only [Port.okX] at hok
        have hm' : i.kind = .key .inert := hm
        rw [hm'] at hok
        exact hok.2
      · exact hP.inert t i hi hm
    · rw [hgt t ht] at hj; exact hP.inert t j hj hm
  case g_views =>
    intro t q hq
    obtain ⟨j, hj, hk, hl⟩ := hP.views t q hq
    by_cases ht : t = s
    · subst ht; rw [hi] at hj; cases hj
      refine ⟨i', hgs, hk, ?_⟩
      rcases hcase with ⟨-, rfl⟩ | ⟨-, ⟨q', rfl⟩, -⟩
      · simp [Port.okX, hk] at hok
      · exact hl
    · exact ⟨j, by rw [hgt t ht]; exact hj, hk, hl⟩
  case g_own =>
    intro t j hj hm hkd hd
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      rcases hcase with ⟨-, rfl⟩ | ⟨-, ⟨q, rfl⟩, -⟩
      · simp only [Port.okX, show i.kind = .key .own from hm] at hok; exact hok.2.elim
      · exact hP.ownDead _ i hi hm hkd hd
    · rw [hgt t ht] at hj; exact hP.ownDead t j hj hm hkd hd
  case g_out =>
    intro t j hj ho
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; cases ho
    · rw [hgt t ht] at hj; exact hP.out_alive t j hj ho
  case g_bound =>
    intro t j c f'' hj hs
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      rcases hs with h | h <;> simp [i'] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, hfits⟩
      subst hkP; exact hok'
    · rw [hgt t ht] at hj; exact hI.bound t j c f'' hj hs
  case g_wf =>
    rcases hcase with ⟨-, rfl⟩ | ⟨-, ⟨q, rfl⟩, hw⟩
    · have hnl : ¬ st.Loc (i'.keyEnd s) := hAnew _ ((hAe _).2 ⟨rfl, rfl⟩)
      refine wf_of_top hI.wf s (fun y ⟨j, hj, hy⟩ => ?_) (fun x y ⟨j, hj, hy⟩ hys => ?_)
      · rw [hgs] at hj; cases hj
        rcases (hin' _ y).1 hy with ⟨-, hf⟩ | ⟨-, h⟩
        · exact hnl (.inl (hfO' _ hf).1)
        · exact hnl (.inr ⟨y, h⟩)
      · rcases (hin' _ y).1 hy with ⟨h, -⟩ | ⟨-, hy2⟩
        · exact absurd h hys
        by_cases hx : x = s
        · subst hx; rw [hgs] at hj; cases hj; exact (hnl (.inr ⟨y, hy2⟩)).elim
        · rw [hgt x hx] at hj; exact ⟨j, hj, hy2⟩
    · cases hkP
  case g_dc =>
    intro t j hj hpl hd hk
    by_cases ht : t = s
    · subst ht; exact absurd hd halive
    · rw [hgt t ht] at hj; exact hI.deadCode t j hj hpl hd hk
  case g_live =>
    intro t j hj
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact ⟨fun h => (by simp [i'] at h), fun _ _ h => (by simp [i'] at h)⟩
    · rw [hgt t ht] at hj
      exact ⟨(hI.live t j hj).1, fun c f h => by rw [hrt]; exact (hI.live t j hj).2 c f h⟩
  case g_gone =>
    intro t j hj hg hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; simp [i'] at hg
    · rw [hgt t ht] at hj; exact hI.gone t j hj hg hk
  case g_rd =>
    refine hI.rd.of_off hrt rfl (hI.rd.not_mem hi fun c f h => by rw [hopk hkP] at h; cases h) hgt
      fun j hj _ hg => ?_
    rw [hgs] at hj; cases hj; simp [i'] at hg

/-- The end of a read: the mark `busy` goes back, the content was never released. -/
theorem unread_inv {st : St W C} {s : Slot} {i : Isl C} {q c₀ : C} {f : Finset (End C)} {c₁ c' : C}
    {f' : Finset (End C)} {L : Slot → C → Prop} (hI : InvLog st L) (hp : st.PutPreX L s i (.view q) c₀ f c₁ c' f') :
    InvLog (st.put s i (.view q) c₁ c' f') L := by
  obtain ⟨hi, hcase, -, -, hok⟩ := hp
  obtain ⟨hst, hhd⟩ : i.stage = .reading c₀ f ∧ st.rt.head? = some s := by
    rcases hcase with ⟨-, h⟩ | ⟨h, -, h'⟩
    · cases h
    · exact ⟨h, h'⟩
  obtain ⟨π, hrt0⟩ : ∃ π, st.rt = s :: π := by
    cases h : st.rt with
    | nil => rw [h] at hhd; cases hhd
    | cons x π => rw [h] at hhd; cases hhd; exact ⟨π, rfl⟩
  obtain ⟨rfl, rfl⟩ := hok
  have hP := hI.part
  set i' : Isl C := { i with code := Port.newCode c' i.code (.view q), stage := .stored c₁ f' }
  set st' := st.put s i (.view q) c₁ c' f'
  have htab : st'.tab = (st.set s i').tab := rfl
  have hg := get_upd hi htab
  have hgs : st'.get s = some i' := by rw [hg, if_pos rfl]
  have hgt : ∀ t, t ≠ s → st'.get t = st.get t := fun t ht => by rw [hg, if_neg ht]
  have hrt : st'.rt = π := by show st.rt.tail = π; rw [hrt0]; rfl
  have hin' : ∀ e t, st'.InFp e t ↔ st.InFp e t := fun e t => by
    have hf : i'.fp = i.fp := by simp [i', Isl.fp, Stage.fp, hst]
    rw [inFp_upd hi htab, hf]; exact (inFp_cur hi e t).symm
  have hO' : ∀ e, e ∈ st'.O ↔ e ∈ st.O ∧ e ≠ .busy s := fun e => by
    show e ∈ (st.O.erase (.busy s)) \ Port.release f' (.view q) ∪ Port.back (i'.keyEnd s) (.view q) ↔ _
    simp [Port.release, Port.back, and_comm]
  have hloc : ∀ e, st'.Loc e ↔ st.Loc e ∧ e ≠ .busy s := by
    intro e
    simp only [St.Loc, hin', hO']
    constructor
    · rintro (⟨h, hn⟩ | ⟨t, h⟩)
      · exact ⟨.inl h, hn⟩
      · exact ⟨.inr ⟨t, h⟩, fun he => (hP.busy_out s).2 t (he ▸ h)⟩
    · rintro ⟨h | h, hn⟩
      · exact .inl ⟨h, hn⟩
      · exact .inr h
  have hpl : i.InPlace := by simp [Isl.InPlace, hst]
  have hout : i.stage.isOut := by simp [hst, Stage.isOut]
  have hkb : ∀ u (k : Isl C), k.keyEnd u ≠ .busy s := fun u k h => by
    have := Isl.keyEnd_keyOf u k; rw [h] at this; cases this
  refine ⟨⟨?g_nodup, ?g_ids, ?g_disjO, ?g_disjF, ?g_key, ?g_shw, ?g_here, ?g_claim, ?g_busy, ?g_unkeyed, ?g_inert,
    ?g_views, ?g_out, ?g_own⟩, ?g_bound, ?g_wf, ?g_dc, ?g_live, ?g_rd, ?g_gone, ?g_exact⟩
  case g_exact =>
    intro t j c₂ f₂ hj hk hs
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      have h2 : c₂ = c₁ := by rcases hs with hs | hs <;> simp [i'] at hs; exact hs.1.symm
      rw [h2]; exact hI.exact t i c₁ f' hi hk (.inr hst)
    · rw [hgt t ht] at hj; exact hI.exact t j c₂ f₂ hj hk hs
  case g_nodup => show ((st.set s i').tab.map (·.1)).Nodup; rw [set_fst]; exact hP.nodup
  case g_ids =>
    refine ⟨hP.ids.1, fun t ht => ?_⟩
    by_cases h : t = s
    · subst h; exact hP.ids.2 _ (by rw [hi]; simp)
    · exact hP.ids.2 t (by rwa [hgt t h] at ht)
  case g_disjO =>
    intro e t h hO
    rw [hin'] at h
    exact hP.disjO e t h ((hO' e).1 hO).1
  case g_disjF => intro e t t' h h'; rw [hin'] at h h'; exact hP.disjF e t t' h h'
  case g_key =>
    intro t m c p hl
    obtain ⟨j, hj, hk⟩ := hP.key_agree t m c p ((hloc _).1 hl).1
    by_cases ht : t = s
    · subst ht; rw [hi] at hj; cases hj; exact ⟨i', hgs, hk.1, hk.2.1, by simp [i']⟩
    · exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
  case g_shw =>
    intro t c hl
    obtain ⟨j, hj, hk⟩ := hP.show_agree t c ((hloc _).1 hl).1
    by_cases ht : t = s
    · subst ht; rw [hi] at hj; cases hj; exact ⟨i', hgs, hk.1, hk.2.1, by simp [i']⟩
    · exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
  case g_here =>
    intro t j hj hk ho
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      exact (hloc _).2 ⟨hP.key_here t i hi hk hpl.1, hkb _ _⟩
    · rw [hgt t ht] at hj; exact (hloc _).2 ⟨hP.key_here t j hj hk ho, hkb _ _⟩
  case g_claim =>
    intro t q' hl
    obtain ⟨j, hj, hq, hg', hk⟩ := hP.claim_agree t q' ((hloc _).1 hl).1
    by_cases ht : t = s
    · subst ht; rw [hi] at hj; cases hj; exact ⟨i', hgs, hq, by simp [i'], hk⟩
    · exact ⟨j, by rw [hgt t ht]; exact hj, hq, hg', hk⟩
  case g_busy =>
    intro t
    refine ⟨?_, fun u h => (hP.busy_out t).2 u ((hin' _ u).1 h)⟩
    rw [hO']
    by_cases ht : t = s
    · subst ht; simp [hgs, i', Stage.isOut]
    · rw [(hP.busy_out t).1, hgt t ht]; simp [ht]
  case g_unkeyed =>
    intro t j hj hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      rcases hP.unkeyed t i hi hk with ⟨hm, -⟩ | hg' | ⟨hm, -, hf⟩
      · exact .inl ⟨hm, by simp [i']⟩
      · exact absurd hg' hpl.2
      · exact .inr (.inr ⟨hm, by simp [i'], hf⟩)
    · rw [hgt t ht] at hj; exact hP.unkeyed t j hj hk
  case g_inert =>
    intro t j hj hm
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact hP.inert t i hi hm
    · rw [hgt t ht] at hj; exact hP.inert t j hj hm
  case g_views =>
    intro t q' hq
    obtain ⟨j, hj, hk, hl⟩ := hP.views t q' hq
    by_cases ht : t = s
    · subst ht; rw [hi] at hj; cases hj; exact ⟨i', hgs, hk, hl⟩
    · exact ⟨j, by rw [hgt t ht]; exact hj, hk, hl⟩
  case g_own =>
    intro t j hj hm hkd hd
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      exact hP.ownDead _ i hi hm hkd hd
    · rw [hgt t ht] at hj; exact hP.ownDead t j hj hm hkd hd
  case g_out =>
    intro t j hj ho
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; cases ho
    · rw [hgt t ht] at hj; exact hP.out_alive t j hj ho
  case g_bound =>
    intro t j c f'' hj hs
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      rcases hs with h | h <;> simp [i'] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hI.bound t i c₁ f' hi (.inr hst)
    · rw [hgt t ht] at hj; exact hI.bound t j c f'' hj hs
  case g_wf =>
    refine wf_of_sub hI.wf fun x y ⟨j, hj, hy⟩ => ?_
    rw [hin'] at hy
    by_cases hx : x = s
    · subst hx; rw [hgs] at hj; cases hj; exact ⟨i, hi, hy⟩
    · rw [hgt x hx] at hj; exact ⟨j, hj, hy⟩
  case g_dc =>
    intro t j hj hp hd hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact hI.deadCode t i hi hpl hd hk
    · rw [hgt t ht] at hj; exact hI.deadCode t j hj hp hd hk
  case g_live =>
    intro t j hj
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact ⟨fun h => (by simp [i'] at h), fun _ _ h => (by simp [i'] at h)⟩
    · rw [hgt t ht] at hj
      refine ⟨(hI.live t j hj).1, fun c f h => ?_⟩
      have := (hI.live t j hj).2 c f h
      rw [hrt0] at this; rw [hrt]
      exact (List.mem_cons.1 this).resolve_left ht
  case g_gone =>
    intro t j hj hg hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; simp [i'] at hg
    · rw [hgt t ht] at hj; exact hI.gone t j hj hg hk
  case g_rd =>
    have hnd := hI.rd.nodup
    rw [hrt0] at hnd
    have hsπ : s ∉ π := (List.nodup_cons.1 hnd).1
    have hL := hI.rd.linked
    rw [hrt0] at hL
    have hLπ : st.Linked π := by
      cases hL with
      | root h _ => exact h
      | hop h _ _ => exact h
    have hag : ∀ y ∈ π, RtAgree st st' y := fun y hy j hj => by
      have hys : y ≠ s := fun h => hsπ (h ▸ hy)
      exact ⟨j, (hgt y hys).trans hj, rfl, rfl, Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩
    refine ⟨by rw [hrt]; exact hLπ.transfer hag, by rw [hrt]; exact (List.nodup_cons.1 hnd).2, fun y hy => ?_,
      fun t j hj hk hg => ?_⟩
    · rw [hrt] at hy
      have hys : y ≠ s := fun h => hsπ (h ▸ hy)
      rw [hgt y hys]
      exact hI.rd.reading y (by rw [hrt0]; exact List.mem_cons_of_mem _ hy)
    · by_cases ht : t = s
      · rw [ht, hgs] at hj; cases hj; simp [i'] at hg
      · rw [hgt t ht] at hj; exact hI.rd.shown t j hj hk hg

theorem put_inv {st : St W C} {s : Slot} {i : Isl C} {P : Port C} {c₀ : C} {f : Finset (End C)} {c₁ c' : C}
    {f' : Finset (End C)} {L : Slot → C → Prop} (hI : InvLog st L) (hp : st.PutPreX L s i P c₀ f c₁ c' f') :
    InvLog (st.put s i P c₁ c' f') L := by
  rcases hp.2.1 with ⟨-, hk⟩ | ⟨-, ⟨q, rfl⟩, -⟩
  · exact put_key_inv hI hp hk
  · exact unread_inv hI hp

end Put

/-! `retag`, `share`, `drop`: the content stays, only the ends of the slot change. -/

section Ends

variable [Laws W C]

theorem retag_inv {st : St W C} {s : Slot} {i : Isl C} {m : Mode}
    {L : Slot → C → Prop} (hI : InvLog st L) (hp : st.RetagPreX L s i m) :
    InvLog (st.retag s i m) L := by
  obtain ⟨hi, hkO, hpre⟩ := hp
  have hP := hI.part
  have hkm : ∃ m₀, i.kind = .key m₀ ∧ m₀ ≠ m ∧
      (m = .inert → InertX L (dead st.w) st.w s i.code i.prom) ∧
      (m = .own → ¬ dead st.w s.atom) := by
    rcases hk : i.kind with (_ | _ | _) | _ <;> cases m <;> simp only [hk] at hpre <;>
      first
      | exact hpre.elim
      | (refine ⟨_, rfl, by simp, ?_, ?_⟩ <;> first | (intro; exact hpre) | (intro h; cases h; done))
  obtain ⟨m₀, hk0, hne, hcert, halive⟩ := hkm
  set i' : Isl C := { i with kind := .key m }
  set st' := st.retag s i m
  have htab : st'.tab = (st.set s i').tab := rfl
  have hg := get_upd hi htab
  have hgs : st'.get s = some i' := by rw [hg, if_pos rfl]
  have hgt : ∀ t, t ≠ s → st'.get t = st.get t := fun t ht => by rw [hg, if_neg ht]
  have hin' : ∀ e t, st'.InFp e t ↔ st.InFp e t := fun e t => by
    rw [inFp_upd hi htab]; exact (inFp_cur hi e t).symm
  have hke' : i'.keyEnd s = (End.key s m i.code i.prom) := by simp [i', Isl.keyEnd]
  have hke : i.keyEnd s = .key s m₀ i.code i.prom := by simp [Isl.keyEnd, hk0]
  obtain ⟨-, hkd, hop⟩ := hP.keyEnd_eq hi (.inl hkO) (Isl.keyEnd_keyOf _ _)
  have hnl : ¬ st.Loc (End.key s m i.code i.prom) := fun hl => by
    obtain ⟨h, -⟩ := hP.keyEnd_eq hi hl rfl
    rw [hke] at h; cases h; exact hne rfl
  have hO' : ∀ e, e ∈ st'.O ↔ (e ∈ st.O ∧ e ≠ i.keyEnd s) ∨ e = (End.key s m i.code i.prom) := fun e => by
    show e ∈ st.O.erase (i.keyEnd s) ∪ {(End.key s m i.code i.prom)} ↔ _
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]; tauto
  have hloc : ∀ e, st'.Loc e ↔ (st.Loc e ∧ e ≠ i.keyEnd s) ∨ e = (End.key s m i.code i.prom) := by
    intro e
    simp only [St.Loc, hin', hO']
    constructor
    · rintro ((⟨h, hn⟩ | h) | ⟨t, h⟩)
      · exact .inl ⟨.inl h, hn⟩
      · exact .inr h
      · exact .inl ⟨.inr ⟨t, h⟩, fun he => hP.disjO e t h (he ▸ hkO)⟩
    · rintro (⟨h | h, hn⟩ | h)
      · exact .inl (.inl ⟨h, hn⟩)
      · exact .inr h
      · exact .inl (.inr h)
  have hkey_s : ∀ e, st'.Loc e → e.keyOf = some s → e = i'.keyEnd s ∧ i'.keyed ∧ i'.stage ≠ .opened := by
    intro e hl hk
    rcases (hloc e).1 hl with ⟨hl, hn⟩ | rfl
    · exact absurd (hP.keyEnd_eq hi hl hk).1 hn
    · exact ⟨hke'.symm, hkd, hop⟩
  refine ⟨⟨?g_nodup, ?g_ids, ?g_disjO, ?g_disjF, ?g_key, ?g_shw, ?g_here, ?g_claim, ?g_busy, ?g_unkeyed, ?g_inert,
    ?g_views, ?g_out, ?g_own⟩, ?g_bound, ?g_wf, ?g_dc, ?g_live, ?g_rd, ?g_gone, ?g_exact⟩
  case g_own =>
    intro t j hj hm hkd hd
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      exact absurd hd (halive (by simpa [i'] using hm))
    · rw [hgt t ht] at hj; exact hP.ownDead t j hj hm hkd hd
  case g_exact =>
    intro t j c₂ f₂ hj hk hs
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      simp [i'] at hk
    · rw [hgt t ht] at hj; exact hI.exact t j c₂ f₂ hj hk hs
  case g_nodup => show ((st.set s i').tab.map (·.1)).Nodup; rw [set_fst]; exact hP.nodup
  case g_ids =>
    refine ⟨hP.ids.1, fun t ht => ?_⟩
    by_cases h : t = s
    · subst h; exact hP.ids.2 _ (by rw [hi]; simp)
    · exact hP.ids.2 t (by rwa [hgt t h] at ht)
  case g_disjO =>
    intro e t h hO
    rw [hin'] at h
    rcases (hO' e).1 hO with ⟨hO, -⟩ | rfl
    · exact hP.disjO e t h hO
    · exact hnl (.inr ⟨t, h⟩)
  case g_disjF => intro e t t' h h'; rw [hin'] at h h'; exact hP.disjF e t t' h h'
  case g_key =>
    intro t m' c p hl
    by_cases ht : t = s
    · subst ht; obtain ⟨he, hk, ho⟩ := hkey_s _ hl rfl; exact ⟨i', hgs, hk, he.symm, ho⟩
    · rcases (hloc _).1 hl with ⟨hl, -⟩ | h
      · obtain ⟨j, hj, hk⟩ := hP.key_agree t m' c p hl; exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
      · cases h; exact absurd rfl ht
  case g_shw =>
    intro t c hl
    by_cases ht : t = s
    · subst ht; obtain ⟨he, hk, ho⟩ := hkey_s _ hl rfl; exact ⟨i', hgs, hk, he.symm, ho⟩
    · rcases (hloc _).1 hl with ⟨hl, -⟩ | h
      · obtain ⟨j, hj, hk⟩ := hP.show_agree t c hl; exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
      · cases h
  case g_here =>
    intro t j hj hk ho
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; rw [hke']; exact (hloc _).2 (.inr rfl)
    · rw [hgt t ht] at hj
      refine (hloc _).2 (.inl ⟨hP.key_here t j hj hk ho, fun h => ht ?_⟩)
      have := Isl.keyEnd_keyOf t j; rw [h, Isl.keyEnd_keyOf] at this; exact (Option.some.inj this).symm
  case g_claim =>
    intro t q hl
    rcases (hloc _).1 hl with ⟨hl, -⟩ | h
    · obtain ⟨j, hj, hq, hg', hk⟩ := hP.claim_agree t q hl
      by_cases ht : t = s
      · subst ht; rw [hi] at hj; cases hj; exact ⟨i', hgs, hq, hg', by simp [i']⟩
      · exact ⟨j, by rw [hgt t ht]; exact hj, hq, hg', hk⟩
    · cases h
  case g_busy =>
    intro t
    refine ⟨?_, fun u h => (hP.busy_out t).2 u ((hin' _ u).1 h)⟩
    have hb1 : End.busy t ≠ i.keyEnd s := fun h => by
      have := Isl.keyEnd_keyOf s i; rw [← h] at this; cases this
    rw [hO']
    simp only [hb1, ne_eq, not_false_eq_true, and_true, reduceCtorEq, or_false]
    rw [(hP.busy_out t).1]
    by_cases ht : t = s
    · subst ht; rw [hi, hgs]; simp [i']
    · rw [hgt t ht]
  case g_unkeyed =>
    intro t j hj hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; simp [i', hkd] at hk
    · rw [hgt t ht] at hj; exact hP.unkeyed t j hj hk
  case g_inert =>
    intro t j hj hm
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      have hm' : m = .inert := by simpa [i'] using hm
      exact hcert hm'
    · rw [hgt t ht] at hj; exact hP.inert t j hj hm
  case g_views =>
    intro t q hq
    obtain ⟨j, hj, hk, hl⟩ := hP.views t q hq
    by_cases ht : t = s
    · subst ht; rw [hi] at hj; cases hj; rw [hk0] at hk; cases hk
    · exact ⟨j, by rw [hgt t ht]; exact hj, hk, hl⟩
  case g_out =>
    intro t j hj ho
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact hP.out_alive t i hi ho
    · rw [hgt t ht] at hj; exact hP.out_alive t j hj ho
  case g_bound =>
    intro t j c f hj hs
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact hI.bound t i c f hi hs
    · rw [hgt t ht] at hj; exact hI.bound t j c f hj hs
  case g_wf =>
    refine wf_of_sub hI.wf fun x y ⟨j, hj, hy⟩ => ?_
    rw [hin'] at hy
    by_cases hx : x = s
    · subst hx; rw [hgs] at hj; cases hj; rw [hke'] at hy; exact (hnl (.inr ⟨y, hy⟩)).elim
    · rw [hgt x hx] at hj; exact ⟨j, hj, hy⟩
  case g_dc =>
    intro t j hj hpl hd hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact hI.deadCode t i hi hpl hd (by rw [hk0]; simp)
    · rw [hgt t ht] at hj; exact hI.deadCode t j hj hpl hd hk
  case g_live =>
    intro t j hj
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      exact ⟨fun hg _ => (hI.live t i hi).1 hg (.inl hkd), (hI.live t i hi).2⟩
    · rw [hgt t ht] at hj; exact hI.live t j hj
  case g_gone =>
    intro t j hj hg hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact hI.gone t i hi hg hk
    · rw [hgt t ht] at hj; exact hI.gone t j hj hg hk
  case g_rd =>
    refine hI.rd.transfer rfl (fun y hy j hj => ?_) (fun t j hj hk hg => ?_)
    · by_cases hys : y = s
      · rw [hys] at hj hy ⊢; rw [hi] at hj; cases hj
        refine ⟨i', hgs, rfl, rfl, Iff.rfl, fun hd => ?_⟩
        exfalso
        rcases hd with hd | hd
        · rcases hI.rd.entry hy hi with ⟨hk, -⟩ | ⟨⟨x, hx⟩, -⟩ | ⟨-, hd'⟩
          · rw [hk0] at hk; cases hk
          · exact hP.disjO _ x hx hkO
          · exact hd hd'
        · rw [hk0] at hd; cases hd
      · exact ⟨j, (hgt y hys).trans hj, rfl, rfl, Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩
    · by_cases ht : t = s
      · rw [ht, hgs] at hj; cases hj; simp [i'] at hk
      · rw [hgt t ht] at hj; exact hI.rd.shown t j hj hk hg

theorem share_inv {st : St W C} {s : Slot} {i : Isl C} {L : Slot → C → Prop} (hI : InvLog st L) (hp : st.SharePre s i) :
    InvLog (st.share s i) L := by
  obtain ⟨hi, hk0, hkO, hcO, hstg⟩ := hp
  have hP := hI.part
  set i' : Isl C := { i with kind := .show }
  set st' := st.share s i
  have htab : st'.tab = (st.set s i').tab := rfl
  have hg := get_upd hi htab
  have hgs : st'.get s = some i' := by rw [hg, if_pos rfl]
  have hgt : ∀ t, t ≠ s → st'.get t = st.get t := fun t ht => by rw [hg, if_neg ht]
  have hin' : ∀ e t, st'.InFp e t ↔ st.InFp e t := fun e t => by
    rw [inFp_upd hi htab]; exact (inFp_cur hi e t).symm
  have hke : i.keyEnd s = .key s .edit i.code i.prom := by simp [Isl.keyEnd, hk0]
  have hke' : i'.keyEnd s = .show s i.code := by simp [i', Isl.keyEnd]
  obtain ⟨-, hkd, hop⟩ := hP.keyEnd_eq hi (.inl hkO) rfl
  have hnl : ¬ st.Loc (.show s i.code) := fun hl => by
    obtain ⟨h, -⟩ := hP.keyEnd_eq hi hl rfl
    rw [hke] at h; cases h
  have hO' : ∀ e, e ∈ st'.O ↔ (e ∈ st.O ∧ e ≠ .key s .edit i.code i.prom ∧ e ≠ .claim s i.prom) ∨
      e = .show s i.code := fun e => by
    show e ∈ (st.O.erase (.key s .edit i.code i.prom)).erase (.claim s i.prom) ∪ {.show s i.code} ↔ _
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]; tauto
  have hloc : ∀ e, st'.Loc e ↔
      (st.Loc e ∧ e ≠ .key s .edit i.code i.prom ∧ e ≠ .claim s i.prom) ∨ e = .show s i.code := by
    intro e
    simp only [St.Loc, hin', hO']
    constructor
    · rintro ((⟨h, hn⟩ | h) | ⟨t, h⟩)
      · exact .inl ⟨.inl h, hn⟩
      · exact .inr h
      · exact .inl ⟨.inr ⟨t, h⟩, fun he => hP.disjO e t h (he ▸ hkO),
          fun he => hP.disjO e t h (he ▸ hcO)⟩
    · rintro (⟨h | h, hn⟩ | h)
      · exact .inl (.inl ⟨h, hn⟩)
      · exact .inr h
      · exact .inl (.inr h)
  have hkey_s : ∀ e, st'.Loc e → e.keyOf = some s → e = i'.keyEnd s ∧ i'.keyed ∧ i'.stage ≠ .opened := by
    intro e hl hk
    rcases (hloc e).1 hl with ⟨hl, hn, -⟩ | rfl
    · exact absurd ((hP.keyEnd_eq hi hl hk).1.trans hke) hn
    · exact ⟨hke'.symm, hkd, hop⟩
  have hkb : ∀ u (k : Isl C), k.keyEnd u ≠ .busy s := fun u k h => by
    have := Isl.keyEnd_keyOf u k; rw [h] at this; cases this
  refine ⟨⟨?g_nodup, ?g_ids, ?g_disjO, ?g_disjF, ?g_key, ?g_shw, ?g_here, ?g_claim, ?g_busy, ?g_unkeyed, ?g_inert,
    ?g_views, ?g_out, ?g_own⟩, ?g_bound, ?g_wf, ?g_dc, ?g_live, ?g_rd, ?g_gone, ?g_exact⟩
  case g_exact =>
    intro t j c₂ f₂ hj hk hs
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      have hs' : i.stage = .stored c₂ f₂ ∨ i.stage = .reading c₂ f₂ := hs
      rw [hstg] at hs'
      rcases hs' with hs' | hs' <;> simp at hs'
      exact hs'.1.symm
    · rw [hgt t ht] at hj; exact hI.exact t j c₂ f₂ hj hk hs
  case g_nodup => show ((st.set s i').tab.map (·.1)).Nodup; rw [set_fst]; exact hP.nodup
  case g_ids =>
    refine ⟨hP.ids.1, fun t ht => ?_⟩
    by_cases h : t = s
    · subst h; exact hP.ids.2 _ (by rw [hi]; simp)
    · exact hP.ids.2 t (by rwa [hgt t h] at ht)
  case g_disjO =>
    intro e t h hO
    rw [hin'] at h
    rcases (hO' e).1 hO with ⟨hO, -⟩ | rfl
    · exact hP.disjO e t h hO
    · exact hnl (.inr ⟨t, h⟩)
  case g_disjF => intro e t t' h h'; rw [hin'] at h h'; exact hP.disjF e t t' h h'
  case g_key =>
    intro t m' c p hl
    by_cases ht : t = s
    · subst ht; obtain ⟨he, hk, ho⟩ := hkey_s _ hl rfl; exact ⟨i', hgs, hk, he.symm, ho⟩
    · rcases (hloc _).1 hl with ⟨hl, -⟩ | h
      · obtain ⟨j, hj, hk⟩ := hP.key_agree t m' c p hl; exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
      · cases h
  case g_shw =>
    intro t c hl
    by_cases ht : t = s
    · subst ht; obtain ⟨he, hk, ho⟩ := hkey_s _ hl rfl; exact ⟨i', hgs, hk, he.symm, ho⟩
    · rcases (hloc _).1 hl with ⟨hl, -⟩ | h
      · obtain ⟨j, hj, hk⟩ := hP.show_agree t c hl; exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
      · cases h; exact absurd rfl ht
  case g_here =>
    intro t j hj hk ho
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; rw [hke']; exact (hloc _).2 (.inr rfl)
    · rw [hgt t ht] at hj
      refine (hloc _).2 (.inl ⟨hP.key_here t j hj hk ho, fun h => ht ?_, fun h => ?_⟩)
      · have := Isl.keyEnd_keyOf t j; rw [h] at this; exact (Option.some.inj this).symm
      · have := Isl.keyEnd_keyOf t j; rw [h] at this; cases this
  case g_claim =>
    intro t q hl
    rcases (hloc _).1 hl with ⟨hl, -, hn⟩ | h
    · obtain ⟨j, hj, hq, hg', hk⟩ := hP.claim_agree t q hl
      by_cases ht : t = s
      · subst ht; rw [hi] at hj; cases hj; exact absurd (by rw [hq]) hn
      · exact ⟨j, by rw [hgt t ht]; exact hj, hq, hg', hk⟩
    · cases h
  case g_busy =>
    intro t
    refine ⟨?_, fun u h => (hP.busy_out t).2 u ((hin' _ u).1 h)⟩
    rw [hO']
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true, or_false]
    rw [(hP.busy_out t).1]
    by_cases ht : t = s
    · subst ht; rw [hi, hgs]; simp [i']
    · rw [hgt t ht]
  case g_unkeyed =>
    intro t j hj hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; simp [i', hkd] at hk
    · rw [hgt t ht] at hj; exact hP.unkeyed t j hj hk
  case g_inert =>
    intro t j hj hm
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; cases hm
    · rw [hgt t ht] at hj; exact hP.inert t j hj hm
  case g_views =>
    intro t q hq
    rcases List.mem_cons.1 hq with h | hq
    · cases h; exact ⟨i', hgs, rfl, Laws.req_refl (W := W) _⟩
    obtain ⟨j, hj, hk, hl⟩ := hP.views t q hq
    by_cases ht : t = s
    · subst ht; rw [hi] at hj; cases hj; rw [hk0] at hk; cases hk
    · exact ⟨j, by rw [hgt t ht]; exact hj, hk, hl⟩
  case g_own =>
    intro t j hj hm hkd hd
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      simp [i'] at hm
    · rw [hgt t ht] at hj; exact hP.ownDead t j hj hm hkd hd
  case g_out =>
    intro t j hj ho
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact hP.out_alive t i hi ho
    · rw [hgt t ht] at hj; exact hP.out_alive t j hj ho
  case g_bound =>
    intro t j c f hj hs
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact hI.bound t i c f hi hs
    · rw [hgt t ht] at hj; exact hI.bound t j c f hj hs
  case g_wf =>
    refine wf_of_sub hI.wf fun x y ⟨j, hj, hy⟩ => ?_
    rw [hin'] at hy
    by_cases hx : x = s
    · subst hx; rw [hgs] at hj; cases hj; rw [hke'] at hy; exact (hnl (.inr ⟨y, hy⟩)).elim
    · rw [hgt x hx] at hj; exact ⟨j, hj, hy⟩
  case g_dc =>
    intro t j hj hpl hd hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact absurd rfl hk
    · rw [hgt t ht] at hj; exact hI.deadCode t j hj hpl hd hk
  case g_live =>
    intro t j hj
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      exact ⟨fun hg h => h.elim (fun h1 => (hI.live t i hi).1 hg (.inl h1)) (fun h2 => by simp [i'] at h2),
        (hI.live t i hi).2⟩
    · rw [hgt t ht] at hj; exact hI.live t j hj
  case g_gone =>
    intro t j hj hg hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact hI.gone t i hi hg hk
    · rw [hgt t ht] at hj; exact hI.gone t j hj hg hk
  case g_rd =>
    have hsn : s ∉ st.rt := fun hm => by
      rcases hI.rd.entry hm hi with ⟨hk, -⟩ | ⟨⟨x, hx⟩, -⟩ | ⟨⟨x, hx⟩, -⟩
      · rw [hk0] at hk; cases hk
      · rw [hke] at hx; exact hP.disjO _ x hx hkO
      · exact hP.disjO _ x hx hcO
    refine hI.rd.of_off rfl rfl hsn hgt fun j hj _ hg => ?_
    rw [hgs] at hj; cases hj
    obtain ⟨k, hk, -, hgk, -⟩ := hP.claim_agree s i.prom (.inl hcO)
    rw [hi] at hk; cases hk; exact absurd hg hgk

theorem drop_inv {st : St W C} {s : Slot} {i : Isl C} {L : Slot → C → Prop} (hI : InvLog st L) (hp : st.DropPre s i) :
    InvLog (st.drop s i) L := by
  obtain ⟨hi, hk0, hkO⟩ := hp
  have hP := hI.part
  set i' : Isl C := { i with keyed := false }
  set st' := st.drop s i
  have htab : st'.tab = (st.set s i').tab := rfl
  have hg := get_upd hi htab
  have hgs : st'.get s = some i' := by rw [hg, if_pos rfl]
  have hgt : ∀ t, t ≠ s → st'.get t = st.get t := fun t ht => by rw [hg, if_neg ht]
  have hin' : ∀ e t, st'.InFp e t ↔ st.InFp e t := fun e t => by
    rw [inFp_upd hi htab]; exact (inFp_cur hi e t).symm
  have hke : i.keyEnd s = .key s .inert i.code i.prom := by simp [Isl.keyEnd, hk0]
  obtain ⟨-, hkd, hop⟩ := hP.keyEnd_eq hi (.inl hkO) rfl
  have hO' : ∀ e, e ∈ st'.O ↔ e ∈ st.O ∧ e ≠ .key s .inert i.code i.prom := fun e => by
    show e ∈ st.O.erase (.key s .inert i.code i.prom) ↔ _
    rw [Finset.mem_erase]; tauto
  have hloc : ∀ e, st'.Loc e ↔ st.Loc e ∧ e ≠ .key s .inert i.code i.prom := by
    intro e
    simp only [St.Loc, hin', hO']
    constructor
    · rintro (⟨h, hn⟩ | ⟨t, h⟩)
      · exact ⟨.inl h, hn⟩
      · exact ⟨.inr ⟨t, h⟩, fun he => hP.disjO e t h (he ▸ hkO)⟩
    · rintro ⟨h | h, hn⟩
      · exact .inl ⟨h, hn⟩
      · exact .inr h
  have hnone : ∀ e, st'.Loc e → e.keyOf = some s → False := by
    intro e hl hk
    obtain ⟨hl, hn⟩ := (hloc e).1 hl
    exact hn ((hP.keyEnd_eq hi hl hk).1.trans hke)
  refine ⟨⟨?g_nodup, ?g_ids, ?g_disjO, ?g_disjF, ?g_key, ?g_shw, ?g_here, ?g_claim, ?g_busy, ?g_unkeyed, ?g_inert,
    ?g_views, ?g_out, ?g_own⟩, ?g_bound, ?g_wf, ?g_dc, ?g_live, ?g_rd, ?g_gone, ?g_exact⟩
  case g_exact =>
    intro t j c₂ f₂ hj hk hs
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      exact hI.exact t i c₂ f₂ hi hk hs
    · rw [hgt t ht] at hj; exact hI.exact t j c₂ f₂ hj hk hs
  case g_nodup => show ((st.set s i').tab.map (·.1)).Nodup; rw [set_fst]; exact hP.nodup
  case g_ids =>
    refine ⟨hP.ids.1, fun t ht => ?_⟩
    by_cases h : t = s
    · subst h; exact hP.ids.2 _ (by rw [hi]; simp)
    · exact hP.ids.2 t (by rwa [hgt t h] at ht)
  case g_disjO =>
    intro e t h hO
    rw [hin'] at h
    exact hP.disjO e t h ((hO' e).1 hO).1
  case g_disjF => intro e t t' h h'; rw [hin'] at h h'; exact hP.disjF e t t' h h'
  case g_key =>
    intro t m' c p hl
    by_cases ht : t = s
    · subst ht; exact (hnone _ hl rfl).elim
    · obtain ⟨j, hj, hk⟩ := hP.key_agree t m' c p ((hloc _).1 hl).1
      exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
  case g_shw =>
    intro t c hl
    by_cases ht : t = s
    · subst ht; exact (hnone _ hl rfl).elim
    · obtain ⟨j, hj, hk⟩ := hP.show_agree t c ((hloc _).1 hl).1
      exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
  case g_here =>
    intro t j hj hk ho
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; cases hk
    · rw [hgt t ht] at hj
      refine (hloc _).2 ⟨hP.key_here t j hj hk ho, fun h => ht ?_⟩
      have := Isl.keyEnd_keyOf t j; rw [h] at this; exact (Option.some.inj this).symm
  case g_claim =>
    intro t q hl
    obtain ⟨j, hj, hq, hg', hk⟩ := hP.claim_agree t q ((hloc _).1 hl).1
    by_cases ht : t = s
    · subst ht; rw [hi] at hj; cases hj; exact ⟨i', hgs, hq, hg', hk⟩
    · exact ⟨j, by rw [hgt t ht]; exact hj, hq, hg', hk⟩
  case g_busy =>
    intro t
    refine ⟨?_, fun u h => (hP.busy_out t).2 u ((hin' _ u).1 h)⟩
    rw [hO']
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true]
    rw [(hP.busy_out t).1]
    by_cases ht : t = s
    · subst ht; rw [hi, hgs]; simp [i']
    · rw [hgt t ht]
  case g_unkeyed =>
    intro t j hj hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact .inl ⟨hk0, hop⟩
    · rw [hgt t ht] at hj; exact hP.unkeyed t j hj hk
  case g_inert =>
    intro t j hj hm
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact hP.inert t i hi hm
    · rw [hgt t ht] at hj; exact hP.inert t j hj hm
  case g_views =>
    intro t q hq
    obtain ⟨j, hj, hk, hl⟩ := hP.views t q hq
    by_cases ht : t = s
    · subst ht; rw [hi] at hj; cases hj; rw [hk0] at hk; cases hk
    · exact ⟨j, by rw [hgt t ht]; exact hj, hk, hl⟩
  case g_own =>
    intro t j hj hm hkd hd
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      simp [i'] at hkd
    · rw [hgt t ht] at hj; exact hP.ownDead t j hj hm hkd hd
  case g_out =>
    intro t j hj ho
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact hP.out_alive t i hi ho
    · rw [hgt t ht] at hj; exact hP.out_alive t j hj ho
  case g_bound =>
    intro t j c f hj hs
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact hI.bound t i c f hi hs
    · rw [hgt t ht] at hj; exact hI.bound t j c f hj hs
  case g_wf =>
    refine wf_of_sub hI.wf fun x y ⟨j, hj, hy⟩ => ?_
    rw [hin'] at hy
    by_cases hx : x = s
    · subst hx; rw [hgs] at hj; cases hj; exact ⟨i, hi, hy⟩
    · rw [hgt x hx] at hj; exact ⟨j, hj, hy⟩
  case g_dc =>
    intro t j hj hpl hd hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact hI.deadCode t i hi hpl hd hk
    · rw [hgt t ht] at hj; exact hI.deadCode t j hj hpl hd hk
  case g_live =>
    intro t j hj
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      exact ⟨fun hg _ => (hI.live t i hi).1 hg (.inr hk0), (hI.live t i hi).2⟩
    · rw [hgt t ht] at hj; exact hI.live t j hj
  case g_gone =>
    intro t j hj hg hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; simp [i'] at hk
    · rw [hgt t ht] at hj; exact hI.gone t j hj hg hk
  case g_rd =>
    refine hI.rd.transfer rfl (fun y hy j hj => ?_) (fun t j hj hk hg => ?_)
    · by_cases hys : y = s
      · rw [hys] at hj ⊢; rw [hi] at hj; cases hj; exact ⟨i', hgs, rfl, rfl, Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩
      · exact ⟨j, (hgt y hys).trans hj, rfl, rfl, Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩
    · by_cases ht : t = s
      · rw [ht, hgs] at hj; cases hj
        have hk' : i.kind = .show := hk
        rw [hk0] at hk'; cases hk'
      · rw [hgt t ht] at hj; exact hI.rd.shown t j hj hk hg

theorem dropShow_inv {st : St W C} {s : Slot} {i : Isl C}
    {L : Slot → C → Prop} (hI : InvLog st L) (hp : st.DropShowPreX L s i) :
    InvLog (st.dropShow s i) L := by
  obtain ⟨hi, hk0, hkO, hfund⟩ := hp
  have hP := hI.part
  set i' : Isl C := { i with keyed := false }
  set st' := st.dropShow s i
  have htab : st'.tab = (st.set s i').tab := rfl
  have hg := get_upd hi htab
  have hgs : st'.get s = some i' := by rw [hg, if_pos rfl]
  have hgt : ∀ t, t ≠ s → st'.get t = st.get t := fun t ht => by rw [hg, if_neg ht]
  have hin' : ∀ e t, st'.InFp e t ↔ st.InFp e t := fun e t => by
    rw [inFp_upd hi htab]; exact (inFp_cur hi e t).symm
  have hke : i.keyEnd s = .show s i.code := by simp [Isl.keyEnd, hk0]
  obtain ⟨-, hkd, hop⟩ := hP.keyEnd_eq hi (.inl hkO) rfl
  have hO' : ∀ e, e ∈ st'.O ↔ e ∈ st.O ∧ e ≠ .show s i.code := fun e => by
    show e ∈ st.O.erase (.show s i.code) ↔ _
    rw [Finset.mem_erase]; tauto
  have hloc : ∀ e, st'.Loc e ↔ st.Loc e ∧ e ≠ .show s i.code := by
    intro e
    simp only [St.Loc, hin', hO']
    constructor
    · rintro (⟨h, hn⟩ | ⟨t, h⟩)
      · exact ⟨.inl h, hn⟩
      · exact ⟨.inr ⟨t, h⟩, fun he => hP.disjO e t h (he ▸ hkO)⟩
    · rintro ⟨h | h, hn⟩
      · exact .inl ⟨h, hn⟩
      · exact .inr h
  have hnone : ∀ e, st'.Loc e → e.keyOf = some s → False := by
    intro e hl hk
    obtain ⟨hl, hn⟩ := (hloc e).1 hl
    exact hn ((hP.keyEnd_eq hi hl hk).1.trans hke)
  refine ⟨⟨?g_nodup, ?g_ids, ?g_disjO, ?g_disjF, ?g_key, ?g_shw, ?g_here, ?g_claim, ?g_busy, ?g_unkeyed, ?g_inert,
    ?g_views, ?g_out, ?g_own⟩, ?g_bound, ?g_wf, ?g_dc, ?g_live, ?g_rd, ?g_gone, ?g_exact⟩
  case g_exact =>
    intro t j c₂ f₂ hj hk hs
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      exact hI.exact t i c₂ f₂ hi hk hs
    · rw [hgt t ht] at hj; exact hI.exact t j c₂ f₂ hj hk hs
  case g_nodup => show ((st.set s i').tab.map (·.1)).Nodup; rw [set_fst]; exact hP.nodup
  case g_ids =>
    refine ⟨hP.ids.1, fun t ht => ?_⟩
    by_cases h : t = s
    · subst h; exact hP.ids.2 _ (by rw [hi]; simp)
    · exact hP.ids.2 t (by rwa [hgt t h] at ht)
  case g_disjO =>
    intro e t h hO
    rw [hin'] at h
    exact hP.disjO e t h ((hO' e).1 hO).1
  case g_disjF => intro e t t' h h'; rw [hin'] at h h'; exact hP.disjF e t t' h h'
  case g_key =>
    intro t m' c p hl
    by_cases ht : t = s
    · subst ht; exact (hnone _ hl rfl).elim
    · obtain ⟨j, hj, hk⟩ := hP.key_agree t m' c p ((hloc _).1 hl).1
      exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
  case g_shw =>
    intro t c hl
    by_cases ht : t = s
    · subst ht; exact (hnone _ hl rfl).elim
    · obtain ⟨j, hj, hk⟩ := hP.show_agree t c ((hloc _).1 hl).1
      exact ⟨j, by rw [hgt t ht]; exact hj, hk⟩
  case g_here =>
    intro t j hj hk ho
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; cases hk
    · rw [hgt t ht] at hj
      refine (hloc _).2 ⟨hP.key_here t j hj hk ho, fun h => ht ?_⟩
      have := Isl.keyEnd_keyOf t j; rw [h] at this; exact (Option.some.inj this).symm
  case g_claim =>
    intro t q hl
    obtain ⟨j, hj, hq, hg', hk⟩ := hP.claim_agree t q ((hloc _).1 hl).1
    by_cases ht : t = s
    · subst ht; rw [hi] at hj; cases hj; exact ⟨i', hgs, hq, hg', hk⟩
    · exact ⟨j, by rw [hgt t ht]; exact hj, hq, hg', hk⟩
  case g_busy =>
    intro t
    refine ⟨?_, fun u h => (hP.busy_out t).2 u ((hin' _ u).1 h)⟩
    rw [hO']
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true]
    rw [(hP.busy_out t).1]
    by_cases ht : t = s
    · subst ht; rw [hi, hgs]; simp [i']
    · rw [hgt t ht]
  case g_unkeyed =>
    intro t j hj hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact .inr (.inr ⟨hk0, hop, hfund⟩)
    · rw [hgt t ht] at hj; exact hP.unkeyed t j hj hk
  case g_inert =>
    intro t j hj hm
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact hP.inert t i hi hm
    · rw [hgt t ht] at hj; exact hP.inert t j hj hm
  case g_views =>
    intro t q hq
    obtain ⟨j, hj, hk, hl⟩ := hP.views t q hq
    by_cases ht : t = s
    · subst ht; rw [hi] at hj; cases hj; exact ⟨i', hgs, hk, hl⟩
    · exact ⟨j, by rw [hgt t ht]; exact hj, hk, hl⟩
  case g_own =>
    intro t j hj hm hkd hd
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      simp [i'] at hkd
    · rw [hgt t ht] at hj; exact hP.ownDead t j hj hm hkd hd
  case g_out =>
    intro t j hj ho
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact hP.out_alive t i hi ho
    · rw [hgt t ht] at hj; exact hP.out_alive t j hj ho
  case g_bound =>
    intro t j c f hj hs
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact hI.bound t i c f hi hs
    · rw [hgt t ht] at hj; exact hI.bound t j c f hj hs
  case g_wf =>
    refine wf_of_sub hI.wf fun x y ⟨j, hj, hy⟩ => ?_
    rw [hin'] at hy
    by_cases hx : x = s
    · subst hx; rw [hgs] at hj; cases hj; exact ⟨i, hi, hy⟩
    · rw [hgt x hx] at hj; exact ⟨j, hj, hy⟩
  case g_dc =>
    intro t j hj hpl hd hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; exact hI.deadCode t i hi hpl hd hk
    · rw [hgt t ht] at hj; exact hI.deadCode t j hj hpl hd hk
  case g_live =>
    intro t j hj
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      exact ⟨fun _ h => h.elim (fun h1 => by simp [i'] at h1) (fun h2 => by simp [i', hk0] at h2), (hI.live t i hi).2⟩
    · rw [hgt t ht] at hj; exact hI.live t j hj
  case g_gone =>
    intro t j hj hg hk
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj; simp [i'] at hk
    · rw [hgt t ht] at hj; exact hI.gone t j hj hg hk
  case g_rd =>
    refine hI.rd.transfer rfl (fun y hy j hj => ?_) (fun t j hj hk hg => ?_)
    · by_cases hys : y = s
      · rw [hys] at hj ⊢; rw [hi] at hj; cases hj; exact ⟨i', hgs, rfl, rfl, Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩
      · exact ⟨j, (hgt y hys).trans hj, rfl, rfl, Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩
    · by_cases ht : t = s
      · rw [ht, hgs] at hj; cases hj
        obtain ⟨hd, hkf⟩ := hI.rd.shown s i hi hk hg
        rw [hkf] at hkd; cases hkd
      · rw [hgt t ht] at hj; exact hI.rd.shown t j hj hk hg

/-- Giving up a claim: only an outside end goes. -/
theorem dropClaim_inv {st : St W C} {s : Slot} {p : C}
    {L : Slot → C → Prop} (hI : InvLog st L) (_hp : st.DropClaimPre s p) :
    InvLog (st.dropClaim s p) L := by
  have hP := hI.part
  have hloc : ∀ e, (st.dropClaim s p).Loc e → st.Loc e := fun e h => h.imp Finset.mem_of_mem_erase id
  have hkc : ∀ u (k : Isl C), k.keyEnd u ≠ .claim s p := fun u k h => by
    have := Isl.keyEnd_keyOf u k; rw [h] at this; cases this
  refine ⟨⟨hP.nodup, hP.ids, fun e t h h' => hP.disjO e t h (Finset.mem_of_mem_erase h'), hP.disjF,
    fun t m c q h => hP.key_agree t m c q (hloc _ h), fun t c h => hP.show_agree t c (hloc _ h),
    fun t j hj hk ho => (hP.key_here t j hj hk ho).imp (fun h => Finset.mem_erase.2 ⟨hkc _ _, h⟩) id,
    fun t q h => hP.claim_agree t q (hloc _ h), fun t => ⟨?_, (hP.busy_out t).2⟩, hP.unkeyed, hP.inert, hP.views,
    hP.out_alive, hP.ownDead⟩, hI.bound, hI.wf, hI.deadCode, hI.live,
    hI.rd.transfer rfl (fun y _ j hj => ⟨j, hj, rfl, rfl, Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩) hI.rd.shown, hI.gone, hI.exact⟩
  show End.busy t ∈ st.O.erase (.claim s p) ↔ ∃ i, st.get t = some i ∧ _
  rw [Finset.mem_erase, ← (hP.busy_out t).1]; simp

/-- Recording a view from a held show key. -/
theorem addView_inv {st : St W C} {s : Slot} {c : C} {L : Slot → C → Prop} (hI : InvLog st L) (hp : st.AddViewPre s c) :
    InvLog (st.addView s c) L := by
  have hP := hI.part
  refine ⟨⟨hP.nodup, hP.ids, hP.disjO, hP.disjF, hP.key_agree, hP.show_agree, hP.key_here, hP.claim_agree,
    hP.busy_out, hP.unkeyed, hP.inert, ?_, hP.out_alive, hP.ownDead⟩, hI.bound, hI.wf, hI.deadCode, hI.live,
    hI.rd.transfer rfl (fun y _ j hj => ⟨j, hj, rfl, rfl, Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩) hI.rd.shown, hI.gone, hI.exact⟩
  intro t q hq
  rcases List.mem_cons.1 hq with h | hq
  · cases h
    obtain ⟨i, hi, -, he, -⟩ := hP.show_agree s c (.inl hp)
    unfold Isl.keyEnd at he
    rcases hk : i.kind with (_ | _) | _ <;> rw [hk] at he <;> simp only [End.show.injEq, reduceCtorEq] at he
    obtain ⟨-, rfl⟩ := he
    exact ⟨i, hi, hk, Laws.req_refl (W := W) _⟩
  · exact hP.views t q hq

end Ends

/-! `kill` and `constrain`. -/

section Kill

variable [Laws W C]

omit [IWorld W] [Codes W C] [DecidableEq C] in
theorem Isl.fp_mem {i : Isl C} {e : End C} (h : e ∈ i.fp) :
    ∃ c f, (i.stage = .stored c f ∨ i.stage = .reading c f) ∧ e ∈ f := by
  unfold Isl.fp Stage.fp at h
  split at h
  · next c f hs => exact ⟨c, f, .inl hs, h⟩
  · next c f hs => exact ⟨c, f, .inr hs, h⟩
  · simp at h

theorem newly_dead {w v : W} : ∀ a, Islands.Newly w v a → dead v a := fun _ h => h.1

/-- (K1) Under the guard, every located key end is newly ready through an unfolding (by induction on nesting; a
    nested end is read off its holder's code, which is the content's own code by exactness). -/
theorem kill_key {st : St W C} {A : Finset Atom} {L : Slot → C → Prop} (hI : InvLog st L) (hE : st.ExactAll)
    (hK : st.KillPreX L A) :
    ∀ s i, st.get s = some i → st.Loc (i.keyEnd s) →
      ReadyNewX L (dead st.w) (IWorld.kill st.w A.toList) (Islands.Newly st.w (IWorld.kill st.w A.toList))
        (i.keyEnd s) := by
  set v := IWorld.kill st.w A.toList
  set N := Islands.Newly st.w v
  have hwv : IWorld.le st.w v := IWorld.le_kill _ _
  intro s
  induction s using hI.wf.induction with
  | _ s ih =>
  intro i hi hloc
  rcases hloc with hO | ⟨t, it, ht, hmem⟩
  · exact hK _ hO
  have hkt : st.KeyIn s t := ⟨i, hi, it, ht, hmem⟩
  have hpl := Isl.inPlace_of_fp hmem
  obtain ⟨c₀, f, hst, hf⟩ := Isl.fp_mem hmem
  have hset : ∃ R, Codes.unf (W := W) L (dead st.w) it.code R ∧ settlesOn v N R := by
    by_cases hm : it.kind = .key .inert
    · obtain ⟨R, hR, hs, -⟩ := hI.part.inert t it ht hm _ hwv
      exact ⟨R, hR, Laws.settlesOn_of_settles newly_dead hs⟩
    cases hk : it.keyed
    · rcases hI.part.unkeyed t it ht hk with ⟨hm', _⟩ | hg | ⟨-, -, hf⟩
      · exact absurd hm' hm
      · exact absurd hg hpl.2
      · obtain ⟨R, hR, hs⟩ := hf _ hwv
        exact ⟨R, hR, Laws.settlesOn_mono newly_dead hs⟩
    have hr := ih t hkt it ht (hI.part.key_here t it ht hk hpl.1)
    unfold Isl.keyEnd at hr
    rcases hm' : it.kind with (_ | _ | _) | _
    · rw [hm'] at hr; obtain ⟨R, hR, hs, -⟩ := hr; exact ⟨R, hR, hs⟩
    · exact absurd hm' hm
    · rw [hm'] at hr; obtain ⟨R, hR, hs, -⟩ := hr; exact ⟨R, hR, hs⟩
    · rw [hm'] at hr; exact hr
  have hb := hI.bound t it c₀ f ht hst
  rw [hE t it c₀ f ht hst] at hb
  obtain ⟨R, hR, hs⟩ := hset
  exact Laws.fits_readyOnX newly_dead hb.2 hR hs _ hf

/-- Weakened `kill_inv`: needs only no newly-dying `.busy` ends in `st.O` and settlement for every
    non-gone, non-opened, keyed edit/own slot whose atom newly dies. -/
theorem kill_inv_weak {st : St W C} {A : Finset Atom} {L : Slot → C → Prop} (hI : InvLog st L)
    (hbusy : ∀ s, End.busy s ∈ st.O → ¬ Islands.Newly st.w (IWorld.kill st.w A.toList) s.atom)
    (hslots : ∀ s i, st.get s = some i → i.stage ≠ .gone → i.stage ≠ .opened → i.keyed = true →
      Islands.Newly st.w (IWorld.kill st.w A.toList) s.atom →
      (i.kind = .key .edit → Sat L (dead st.w) (IWorld.kill st.w A.toList) i.code i.prom) ∧
      (i.kind = .key .own → ∃ R, Codes.unf (W := W) L (dead st.w) i.code R ∧
        le (IWorld.kill st.w A.toList) R i.prom ∧
        ∀ v', IWorld.le (IWorld.kill st.w A.toList) v' → settles v' R)) :
    InvLog (st.kill A) L := by
  set v := IWorld.kill st.w A.toList
  set N := Islands.Newly st.w v
  have hwv : IWorld.le st.w v := IWorld.le_kill _ _
  have hD : ∀ a, dead st.w a → dead v a := fun _ h => IWorld.dead_mono hwv h
  have hP := hI.part
  refine ⟨{ hP with
    inert := fun s i hi hm => (hP.inert s i hi hm).mono (fun _ _ h => h) hD hwv
    unkeyed := fun s i hi hk => (hP.unkeyed s i hi hk).imp id
      (Or.imp id fun ⟨a, b, h⟩ => ⟨a, b, h.mono (fun _ _ h => h) hD hwv⟩)
    views := fun s q hq => hP.views s q hq
    out_alive := fun s i hi ho hd =>
      hbusy s ((hP.busy_out s).1.2 ⟨i, hi, by rw [ho]; rfl⟩) ⟨hd, hP.out_alive s i hi ho⟩
    ownDead := fun s i hi hm hk hd => ?_ },
    fun s i c f hi hs => ⟨Laws.le_mono hwv (hI.bound s i c f hi hs).1, (hI.bound s i c f hi hs).2⟩,
    hI.wf, ?_,
    fun s i hi => ⟨fun hg hk => IWorld.dead_mono hwv ((hI.live s i hi).1 hg hk), (hI.live s i hi).2⟩, ?_,
    fun s i hi hg hk => (hI.gone s i hi hg hk).mono (fun _ _ h => h) hD hwv, hI.exact⟩
  · have hi' : st.get s = some i := hi
    by_cases hold : dead st.w s.atom
    · obtain ⟨R, hR, h⟩ := hP.ownDead s i hi' hm hk hold
      exact ⟨R, Laws.unf_mono (fun _ _ h => h) hD hR, fun v' hv' => h v' (IWorld.le_trans hwv hv')⟩
    have hN : N s.atom := ⟨hd, hold⟩
    have hop : i.stage ≠ .opened := fun ho => hbusy s ((hP.busy_out s).1.2 ⟨i, hi', by rw [ho]; rfl⟩) hN
    have hng : i.stage ≠ .gone := fun hg => hold ((hI.live s i hi').1 hg (.inl hk))
    obtain ⟨R, hR, hle, hfut⟩ := (hslots s i hi' hng hop hk hN).2 hm
    exact ⟨R, Laws.unf_mono (fun _ _ h => h) hD hR, fun v' hv' => ⟨hfut v' hv', Laws.le_mono hv' hle⟩⟩
  · intro s i hi hpl hdead hk
    have hi' : st.get s = some i := hi
    by_cases hold : dead st.w s.atom
    · exact (hI.deadCode s i hi' hpl hold hk).mono (fun _ _ h => h) hD hwv
    have hN : N s.atom := ⟨hdead, hold⟩
    cases hkd : i.keyed
    · rcases hP.unkeyed s i hi' hkd with ⟨hm, _⟩ | hg | ⟨hm, -⟩
      · obtain ⟨R, hR, -, hle⟩ := hP.inert s i hi' hm _ hwv
        exact ⟨R, Laws.unf_mono (fun _ _ h => h) hD hR, hle hdead⟩
      · exact absurd hg hpl.2
      · exact absurd hm hk
    · rcases hm : i.kind with (_ | _ | _) | _
      · exact ((hslots s i hi' hpl.2 hpl.1 hkd hN).1 hm).mono (fun _ _ h => h) hD (IWorld.le_refl _)
      · obtain ⟨R, hR, -, hle⟩ := hP.inert s i hi' hm _ hwv
        exact ⟨R, Laws.unf_mono (fun _ _ h => h) hD hR, hle hdead⟩
      · obtain ⟨R, hR, hle, -⟩ := (hslots s i hi' hpl.2 hpl.1 hkd hN).2 hm
        exact ⟨R, Laws.unf_mono (fun _ _ h => h) hD hR, hle⟩
      · exact absurd hm hk
  · refine hI.rd.transfer rfl (fun y hy j hj => ⟨j, hj, rfl, rfl, ⟨fun hd => ?_, IWorld.dead_mono hwv⟩,
      fun _ => ⟨rfl, rfl⟩⟩) (fun s i hi hk hg => ?_)
    · by_contra hnd
      obtain ⟨k, c, f, hk, hks⟩ := hI.rd.reading y hy
      exact hbusy y ((hP.busy_out y).1.2 ⟨k, hk, by rw [hks]; rfl⟩) ⟨hd, hnd⟩
    · obtain ⟨h1, h2⟩ := hI.rd.shown s i hi hk hg
      exact ⟨IWorld.dead_mono hwv h1, h2⟩

/-- (K2) and the other conjuncts. -/
theorem kill_inv {st : St W C} {A : Finset Atom} {L : Slot → C → Prop} (hI : InvLog st L) (hE : st.ExactAll)
    (hK : st.KillPreX L A) : InvLog (st.kill A) L := by
  set v := IWorld.kill st.w A.toList
  set N := Islands.Newly st.w v
  have hwv : IWorld.le st.w v := IWorld.le_kill _ _
  have hD : ∀ a, dead st.w a → dead v a := fun _ h => IWorld.dead_mono hwv h
  have hP := hI.part
  refine ⟨{ hP with
    inert := fun s i hi hm => (hP.inert s i hi hm).mono (fun _ _ h => h) hD hwv
    unkeyed := fun s i hi hk => (hP.unkeyed s i hi hk).imp id
      (Or.imp id fun ⟨a, b, h⟩ => ⟨a, b, h.mono (fun _ _ h => h) hD hwv⟩)
    views := fun s q hq => ?_
    out_alive := fun s i hi ho hd =>
      hK _ ((hP.busy_out s).1.2 ⟨i, hi, by rw [ho]; rfl⟩) ⟨hd, hP.out_alive s i hi ho⟩
    ownDead := fun s i hi hm hk hd => ?_ },
    fun s i c f hi hs => ?_, hI.wf, ?_,
    fun s i hi => ⟨fun hg hk => IWorld.dead_mono hwv ((hI.live s i hi).1 hg hk), (hI.live s i hi).2⟩, ?_,
    fun s i hi hg hk => (hI.gone s i hi hg hk).mono (fun _ _ h => h) hD hwv, hI.exact⟩
  · exact hP.views s q hq
  · have hi' : st.get s = some i := hi
    by_cases hold : dead st.w s.atom
    · obtain ⟨R, hR, h⟩ := hP.ownDead s i hi' hm hk hold
      exact ⟨R, Laws.unf_mono (fun _ _ h => h) hD hR, fun v' hv' => h v' (IWorld.le_trans hwv hv')⟩
    have hN : N s.atom := ⟨hd, hold⟩
    have hop : i.stage ≠ .opened := fun ho => hK _ ((hP.busy_out s).1.2 ⟨i, hi', by rw [ho]; rfl⟩) hN
    have hr := kill_key hI hE hK s i hi' (hP.key_here s i hi' hk hop)
    unfold Isl.keyEnd at hr
    rw [hm] at hr
    obtain ⟨R, hR, -, hR'⟩ := hr
    obtain ⟨hle, hfut⟩ := hR' hN
    exact ⟨R, Laws.unf_mono (fun _ _ h => h) hD hR, fun v' hv' => ⟨hfut v' hv', Laws.le_mono hv' hle⟩⟩
  · have := hI.bound s i c f hi hs
    exact ⟨Laws.le_mono hwv this.1, this.2⟩
  · intro s i hi hpl hdead hk
    have hi' : st.get s = some i := hi
    by_cases hold : dead st.w s.atom
    · exact (hI.deadCode s i hi' hpl hold hk).mono (fun _ _ h => h) hD hwv
    have hN : N s.atom := ⟨hdead, hold⟩
    cases hkd : i.keyed
    · rcases hP.unkeyed s i hi' hkd with ⟨hm, _⟩ | hg | ⟨hm, -⟩
      · obtain ⟨R, hR, -, hle⟩ := hP.inert s i hi' hm _ hwv
        exact ⟨R, Laws.unf_mono (fun _ _ h => h) hD hR, hle hdead⟩
      · exact absurd hg hpl.2
      · exact absurd hm hk
    · have hr := kill_key hI hE hK s i hi' (hP.key_here s i hi' hkd hpl.1)
      unfold Isl.keyEnd at hr
      rcases hm : i.kind with (_ | _ | _) | _
      · rw [hm] at hr
        obtain ⟨R, hR, -, hle⟩ := hr
        exact ⟨R, Laws.unf_mono (fun _ _ h => h) hD hR, hle hN⟩
      · obtain ⟨R, hR, -, hle⟩ := hP.inert s i hi' hm _ hwv
        exact ⟨R, Laws.unf_mono (fun _ _ h => h) hD hR, hle hdead⟩
      · rw [hm] at hr
        obtain ⟨R, hR, -, hle⟩ := hr
        exact ⟨R, Laws.unf_mono (fun _ _ h => h) hD hR, (hle hN).1⟩
      · exact absurd hm hk
  · refine hI.rd.transfer rfl (fun y hy j hj => ⟨j, hj, rfl, rfl, ⟨fun hd => ?_, IWorld.dead_mono hwv⟩,
      fun _ => ⟨rfl, rfl⟩⟩) (fun s i hi hk hg => ?_)
    · by_contra hnd
      obtain ⟨k, c, f, hk, hks⟩ := hI.rd.reading y hy
      exact hK _ ((hP.busy_out y).1.2 ⟨k, hk, by rw [hks]; rfl⟩) ⟨hd, hnd⟩
    · obtain ⟨h1, h2⟩ := hI.rd.shown s i hi hk hg
      exact ⟨IWorld.dead_mono hwv h1, h2⟩

theorem constrain_inv {st : St W C} {a b : Atom} {L : Slot → C → Prop} (hI : InvLog st L)
    (hb : st.ConstrainPre b) : InvLog (st.constrain a b) L := by
  have hwv : IWorld.le st.w (IWorld.constrain st.w a b) := IWorld.le_constrain hb
  have hd : ∀ x, dead (IWorld.constrain st.w a b) x ↔ dead st.w x := fun _ => IWorld.constrain_dead hb
  have hD : ∀ x, dead st.w x → dead (IWorld.constrain st.w a b) x := fun x h => (hd x).2 h
  have hP := hI.part
  refine ⟨{ hP with
    inert := fun s i hi hm => (hP.inert s i hi hm).mono (fun _ _ h => h) hD hwv
    unkeyed := fun s i hi hk => (hP.unkeyed s i hi hk).imp id
      (Or.imp id fun ⟨a, b, h⟩ => ⟨a, b, h.mono (fun _ _ h => h) hD hwv⟩)
    views := fun s q hq => ?_
    out_alive := fun s i hi ho h => hP.out_alive s i hi ho ((hd _).1 h)
    ownDead := fun s i hi hm hk h =>
      let ⟨R, hR, h'⟩ := hP.ownDead s i hi hm hk ((hd _).1 h)
      ⟨R, Laws.unf_mono (fun _ _ h => h) hD hR, fun v hv => h' v (IWorld.le_trans hwv hv)⟩ },
    fun s i c f hi hs => ?_, hI.wf,
    fun s i hi hpl hdd hk => (hI.deadCode s i hi hpl ((hd _).1 hdd) hk).mono (fun _ _ h => h) hD hwv,
    fun s i hi => ⟨fun hg hk => (hd _).2 ((hI.live s i hi).1 hg hk), (hI.live s i hi).2⟩,
    hI.rd.transfer rfl (fun y _ j hj => ⟨j, hj, rfl, rfl, hd _, fun _ => ⟨rfl, rfl⟩⟩)
      (fun s i hi hk hg => ⟨(hd _).2 (hI.rd.shown s i hi hk hg).1, (hI.rd.shown s i hi hk hg).2⟩),
    fun s i hi hg hk => (hI.gone s i hi hg hk).mono (fun _ _ h => h) hD hwv, hI.exact⟩
  · exact hP.views s q hq
  · have := hI.bound s i c f hi hs
    exact ⟨Laws.le_mono hwv this.1, this.2⟩

end Kill

/-! What follows from the invariant. -/

section Consequences

variable [Laws W C]

/-- A dead island in place, not shown, holds a content below its promise after unfolding. -/
theorem deadSat {st : St W C} {L : Slot → C → Prop} (hI : InvLog st L) (hE : st.ExactAll) {s : Slot} {i : Isl C}
    {c : C} {f : Finset (End C)} (hi : st.get s = some i) (hs : i.stage = .stored c f ∨ i.stage = .reading c f)
    (hd : dead st.w s.atom) (hk : i.kind ≠ .show) : Sat L (dead st.w) st.w c i.prom := by
  rw [hE s i c f hi hs]
  exact hI.deadCode s i hi (by rcases hs with h | h <;> simp [Isl.InPlace, h]) hd hk

/-- An island being read is the root of the read, or was entered through its key (alive or shown) or its
    claim (dead). -/
theorem reading_entry {st : St W C}
    {L : Slot → C → Prop} (hI : InvLog st L) {s : Slot} {i : Isl C} {c : C} {f : Finset (End C)}
    (hi : st.get s = some i) (hs : i.stage = .reading c f) :
    (i.kind = .show ∧ ¬ dead st.w s.atom) ∨ (∃ x, st.InFp (i.keyEnd s) x) ∧ (¬ dead st.w s.atom ∨ i.kind = .show) ∨
      (∃ x, st.InFp (.claim s i.prom) x) ∧ dead st.w s.atom :=
  hI.rd.entry ((hI.live s i hi).2 c f hs) hi

omit [IWorld W] [Codes W C] in
theorem live_map_le (l : List (Slot × Isl C)) (s : Slot) (i' : Isl C) (hg : i'.stage = .gone) :
    ((l.map fun x => if x.1 = s then (s, i') else x).filter fun x => x.2.stage ≠ .gone).length ≤
      (l.filter fun x => x.2.stage ≠ .gone).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : x.1 = s
    · rw [List.map_cons, if_pos hx, List.filter_cons_of_neg (by simp [hg])]
      by_cases hc : x.2.stage = .gone
      · rw [List.filter_cons_of_neg (by simp [hc])]; exact ih
      · rw [List.filter_cons_of_pos (by simp [hc]), List.length_cons]; exact Nat.le_succ_of_le ih
    · rw [List.map_cons, if_neg hx]
      by_cases hc : x.2.stage = .gone
      · rw [List.filter_cons_of_neg (by simp [hc]), List.filter_cons_of_neg (by simp [hc])]; exact ih
      · rw [List.filter_cons_of_pos (by simp [hc]), List.filter_cons_of_pos (by simp [hc]), List.length_cons,
          List.length_cons]
        exact Nat.succ_le_succ ih

omit [IWorld W] [Codes W C] in
theorem live_map_lt (l : List (Slot × Isl C)) (s : Slot) (i i' : Isl C) (hi : l.lookup s = some i)
    (hn : i.stage ≠ .gone) (hg : i'.stage = .gone) :
    ((l.map fun x => if x.1 = s then (s, i') else x).filter fun x => x.2.stage ≠ .gone).length <
      (l.filter fun x => x.2.stage ≠ .gone).length := by
  induction l with
  | nil => simp at hi
  | cons x l ih =>
    obtain ⟨x, j⟩ := x
    by_cases hx : x = s
    · subst hx
      simp [List.lookup] at hi
      subst hi
      rw [List.map_cons, if_pos rfl, List.filter_cons_of_neg (by simp [hg]), List.filter_cons_of_pos (by simp [hn]),
        List.length_cons]
      exact Nat.lt_succ_of_le (live_map_le l x i' hg)
    · have hb : (s == x) = false := beq_false_of_ne (Ne.symm hx)
      simp only [List.lookup, hb] at hi
      have := ih hi
      rw [List.map_cons, if_neg hx]
      by_cases hc : j.stage = .gone
      · rw [List.filter_cons_of_neg (by simp [hc]), List.filter_cons_of_neg (by simp [hc])]; exact this
      · rw [List.filter_cons_of_pos (by simp [hc]), List.filter_cons_of_pos (by simp [hc]), List.length_cons,
          List.length_cons]
        exact Nat.succ_lt_succ this

/-- A take that ends the island (a pull, a cut, a done) lowers the number of islands not gone. -/
theorem live_take_gone {st : St W C} {s : Slot} {i : Isl C} {P : Port C} {c₀ : C} {f : Finset (End C)}
    (hp : st.TakePre s i P c₀ f) (hP : P.after c₀ f = .gone) : (st.take s i P c₀ f).live < st.live := by
  obtain ⟨-, hi, hst, -⟩ := hp
  exact live_map_lt st.tab s i _ hi (by rw [hst]; simp) hP

theorem live_take_claim {st : St W C} {s : Slot} {i : Isl C} {c₀ : C} {f : Finset (End C)}
    (hp : st.TakePre s i .claim c₀ f) : (st.take s i .claim c₀ f).live < st.live :=
  live_take_gone hp rfl

/-- A held show key: its island is stored, or it is the root of the read in progress. -/
theorem show_stored {st : St W C}
    {L : Slot → C → Prop} (hI : InvLog st L) {s : Slot} {c : C} (hk : End.show s c ∈ st.O) :
    ∃ i c₀ f, st.get s = some i ∧ i.kind = .show ∧ i.code = c ∧
      (i.stage = .stored c₀ f ∨ (i.stage = .reading c₀ f ∧ s ∈ st.rt ∧ ¬ dead st.w s.atom)) := by
  obtain ⟨i, hi, hkd, he, ho⟩ := hI.part.show_agree s c (.inl hk)
  have hkc : i.kind = .show ∧ i.code = c := by
    unfold Isl.keyEnd at he
    rcases hm : i.kind with (_ | _) | _ <;> rw [hm] at he <;> simp only [End.show.injEq, reduceCtorEq] at he
    exact ⟨rfl, he.2⟩
  rcases hst : i.stage with ⟨c₀, f⟩ | _ | ⟨c₀, f⟩ | _
  · exact ⟨i, c₀, f, hi, hkc.1, hkc.2, .inl hst⟩
  · exact absurd hst ho
  · have hm := (hI.live s i hi).2 c₀ f hst
    refine ⟨i, c₀, f, hi, hkc.1, hkc.2, .inr ⟨hst, hm, ?_⟩⟩
    rcases hI.rd.entry hm hi with ⟨-, hd⟩ | ⟨⟨x, hx⟩, -⟩ | ⟨⟨x, hx⟩, -⟩
    · exact hd
    · rw [he] at hx; exact absurd hk (hI.part.disjO _ x hx)
    · obtain ⟨k, hk', -, -, hns⟩ := hI.part.claim_agree s i.prom (.inr ⟨x, hx⟩)
      rw [hi] at hk'; cases hk'; exact absurd hkc.1 hns
  · have := (hI.rd.shown s i hi hkc.1 hst).2; rw [this] at hkd; cases hkd

theorem InvLog.mono {st : St W C} {L L' : Slot → C → Prop} (hI : InvLog st L) (hL : ∀ t c, L t c → L' t c) :
    InvLog st L' :=
  have hP := hI.part
  have hD : ∀ a, dead st.w a → dead st.w a := fun _ h => h
  ⟨{ hP with
    inert := fun s i hi hm => (hP.inert s i hi hm).mono hL hD (IWorld.le_refl _)
    unkeyed := fun s i hi hk => (hP.unkeyed s i hi hk).imp id
      (Or.imp id fun ⟨a, b, h⟩ => ⟨a, b, h.mono hL hD (IWorld.le_refl _)⟩)
    ownDead := fun s i hi hm hk h => let ⟨R, hR, h'⟩ := hP.ownDead s i hi hm hk h; ⟨R, Laws.unf_mono hL hD hR, h'⟩ },
    hI.bound, hI.wf, fun s i hi hpl hd hk => (hI.deadCode s i hi hpl hd hk).mono hL hD (IWorld.le_refl _),
    hI.live, hI.rd, fun s i hi hg hk => (hI.gone s i hi hg hk).mono hL hD (IWorld.le_refl _), hI.exact⟩

end Consequences

end BorrowCheck.BL.Islands2
