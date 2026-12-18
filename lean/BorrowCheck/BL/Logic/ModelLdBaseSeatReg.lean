module

public import BorrowCheck.BL.Logic.ModelLdBaseSeat
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat

@[expose] public noncomputable section

/-! L3: the seats as the extra invariant of the realisation (`RegX`): the level map is a ghost authority, the state
    satisfies `InvSeat2` — (s1) and (s2) of `ModelSeat.InvSeat`, without the hands (an opened island carries nothing;
    its `put` re-establishes (s2) by its guard). Every unguarded step keeps it. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.Islands2.Seat

open St SeatCodes Iris Iris.BI

variable {W C X L : Type} [Islands.IWorld W] [Codes W C] [DecidableEq C] [SeatCodes C X] [LinearOrder L]
  [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

/-- (s1) and (s2): a code not gone is celled at its promise's seat; a stored or read content is seated. -/
structure InvSeat2 (lvl : Slot → L) (st : St W C) : Prop where
  s1 : ∀ s i, st.get s = some i → i.stage ≠ .gone → seat i.code = seat i.prom ∧ celled i.code
  s2 : ∀ s i c f, st.get s = some i → (i.stage = .stored c f ∨ i.stage = .reading c f) →
    Seated lvl st s (seat i.prom) c f
  /-- A shown island whose show key exists is not gone: only `done` and `drop_show` end it, both consuming the key
      (a death does not end a shown island). -/
  s3 : ∀ s i, st.get s = some i → i.kind = .show → i.keyed = true → i.stage ≠ .gone
  /-- A view names a code at its island's seat. -/
  s4 : ∀ s q, (s, q) ∈ st.views → ∃ i, st.get s = some i ∧ seat q = seat i.prom

theorem invSeat2_empty (lvl : Slot → L) (w : W) : InvSeat2 lvl (⟨w, ∅, [], [], 1, []⟩ : St W C) :=
  ⟨fun s i h => by simp [St.get] at h, fun s i c f h => by simp [St.get] at h, fun s i h => by simp [St.get] at h,
    fun s q h => by simp at h⟩

/-- (s3) after replacing the island of `s`. -/
theorem s3_upd {lvl : Slot → L} {st st' : St W C} (hI : InvSeat2 lvl st) {s : Slot} {i' : Isl C}
    (hget : ∀ t, st'.get t = if t = s then some i' else st.get t)
    (h : i'.kind = .show → i'.keyed = true → i'.stage ≠ .gone) :
    ∀ t j, st'.get t = some j → j.kind = .show → j.keyed = true → j.stage ≠ .gone := by
  intro t j hj
  rw [hget] at hj; split at hj
  · cases hj; exact h
  · exact hI.s3 t j hj

/-- (s4) after replacing the island of `s` by one with the same promise, the views unchanged. -/
theorem s4_upd {lvl : Slot → L} {st st' : St W C} (hI : InvSeat2 lvl st) {s : Slot} {i i' : Isl C}
    (hi : st.get s = some i) (hget : ∀ t, st'.get t = if t = s then some i' else st.get t) (hp : i'.prom = i.prom)
    (hv : st'.views = st.views) : ∀ t q, (t, q) ∈ st'.views → ∃ j, st'.get t = some j ∧ seat q = seat j.prom := by
  intro t q hq
  rw [hv] at hq
  obtain ⟨j, hj, hs⟩ := hI.s4 t q hq
  rw [hget]; split
  · rename_i ht; subst ht; rw [hi] at hj; cases hj; exact ⟨i', rfl, hp ▸ hs⟩
  · exact ⟨j, hj, hs⟩

variable [Laws W C]

theorem InvSeat2.lend {lvl : Slot → L} {st : St W C} (hI : InvSeat2 lvl st) (hP : Part st) {a : Atom} {c p : C}
    {f : Finset (End C)} (hg : Guard lvl st ⟨a, st.next⟩ (seat p) c f) : InvSeat2 lvl (st.lend a c c p f) := by
  set s : Slot := ⟨a, st.next⟩
  have hnone : st.get s = none := by
    by_contra h; exact absurd (hP.ids_lt s h) (lt_irrefl _)
  have hget : ∀ t, (st.lend a c c p f).get t =
      if t = s then some ⟨.key .edit, c, p, .stored c f, true⟩ else st.get t := St.get_lend st a c c p f
  have hk : Keeps st (st.lend a c c p f) := keeps_of fun t j hj hgo => by
    have ht : t ≠ s := fun e => by subst e; rw [hnone] at hj; cases hj
    exact ⟨j, by rw [hget, ite_eq_right ht]; exact hj, hgo, rfl⟩
  obtain ⟨hcel, hseat, hsd⟩ := hg
  refine ⟨fun t i hi hgo => ?_, fun t i c' f' hi hs => ?_, s3_upd hI hget (fun h => by cases h), fun t q hq => ?_⟩
  rotate_left 2
  · obtain ⟨j, hj, hs⟩ := hI.s4 t q hq
    have ht : t ≠ s := fun e => by subst e; rw [hnone] at hj; cases hj
    exact ⟨j, by rw [hget, ite_eq_right ht]; exact hj, hs⟩
  · rw [hget] at hi; split at hi
    · cases hi; exact ⟨hseat, hcel⟩
    · exact hI.s1 t i hi hgo
  · rw [hget] at hi; split at hi
    · rename_i ht; subst ht; cases hi; rcases hs with hs | hs <;> cases hs; exact hsd.keep hk
    · exact (hI.s2 t i c' f' hi hs).keep hk

theorem InvSeat2.takeKey {lvl : Slot → L} {st : St W C} (hI : InvSeat2 lvl st) {s : Slot} {i : Isl C} {c : C}
    {f : Finset (End C)} (hp : st.TakePre s i .key c f) : InvSeat2 lvl (st.take s i .key c f) := by
  obtain ⟨-, hi, hst, -⟩ := hp
  set i' : Isl C := { i with stage := Port.after c f (Port.key (C := C)), keyed := Port.keyedAfter i.keyed (Port.key (C := C)) }
  have hget : ∀ t, (st.take s i .key c f).get t = if t = s then some i' else st.get t := St.get_upd hi rfl
  have hk : Keeps st (st.take s i .key c f) := keeps_of fun t j hj hgo => by
    by_cases ht : t = s
    · subst ht; rw [hi] at hj; cases hj
      exact ⟨i', by rw [hget, ite_eq_left rfl], by simp [i', Port.after], rfl⟩
    · exact ⟨j, by rw [hget, ite_eq_right ht]; exact hj, hgo, rfl⟩
  have hgi : i.stage ≠ .gone := by rw [hst]; nofun
  refine ⟨fun t j hj hgo => ?_, fun t j c' f' hj hs => ?_, s3_upd hI hget fun _ _ => by simp [i', Port.after],
    s4_upd hI hi hget rfl rfl⟩
  · rw [hget] at hj; split at hj
    · cases hj; subst_vars; exact hI.s1 _ i hi hgi
    · exact hI.s1 t j hj hgo
  · rw [hget] at hj; split at hj
    · cases hj; rcases hs with hs | hs <;> simp [i', Port.after] at hs
    · exact (hI.s2 t j c' f' hj hs).keep hk

theorem InvSeat2.put {lvl : Slot → L} {st : St W C} (hI : InvSeat2 lvl st) {s : Slot} {i : Isl C} {c₀ c' : C}
    {f f' : Finset (End C)} (hp : st.PutPre s i .key c₀ f c' c' f') (hg : Guard lvl st s (seat i.prom) c' f') :
    InvSeat2 lvl (st.put s i .key c' c' f') := by
  obtain ⟨hi, hP, -⟩ := hp
  set i' : Isl C := { i with code := Port.newCode c' i.code (Port.key (C := C)), stage := .stored c' f' }
  have hget : ∀ t, (st.put s i .key c' c' f').get t = if t = s then some i' else st.get t := St.get_upd hi rfl
  have hk : Keeps st (st.put s i .key c' c' f') := keeps_of fun t j hj hgo => by
    by_cases ht : t = s
    · subst ht; rw [hi] at hj; cases hj
      exact ⟨i', by rw [hget, ite_eq_left rfl], by simp [i'], rfl⟩
    · exact ⟨j, by rw [hget, ite_eq_right ht]; exact hj, hgo, rfl⟩
  obtain ⟨hcel, hseat, hsd⟩ := hg
  refine ⟨fun t j hj hgo => ?_, fun t j c₁ f₁ hj hs => ?_, s3_upd hI hget fun _ _ => by simp [i'],
    s4_upd hI hi hget rfl rfl⟩
  · rw [hget] at hj; split at hj
    · cases hj; exact ⟨hseat, hcel⟩
    · exact hI.s1 t j hj hgo
  · rw [hget] at hj; split at hj
    · rename_i ht; subst ht; cases hj; rcases hs with hs | hs <;> cases hs; exact hsd.keep hk
    · exact (hI.s2 t j c₁ f₁ hj hs).keep hk

theorem InvSeat2.same {lvl : Slot → L} {st st' : St W C} (hI : InvSeat2 lvl st) (hsame : Same st st')
    (h3 : ∀ t j, st'.get t = some j → j.kind = .show → j.keyed = true → j.stage ≠ .gone)
    (hv : ∀ t q, (t, q) ∈ st'.views → (t, q) ∈ st.views ∨ ∃ j, st.get t = some j ∧ j.stage ≠ .gone ∧ q = j.code) :
    InvSeat2 lvl st' := by
  have hk : Keeps st st' := keeps_of fun t j hj hgo => by
    rcases hsame t with h | ⟨i, i', hi, hi', hp, -, hst⟩
    · exact ⟨j, by rw [h]; exact hj, hgo, rfl⟩
    · rw [hi] at hj; cases hj
      refine ⟨i', hi', ?_, hp⟩
      rcases hst with h | ⟨c, f, ⟨-, h⟩ | ⟨-, h⟩⟩ <;> rw [h] <;> first | exact hgo | nofun
  refine ⟨fun t j hj hgo => ?_, fun t j c f hj hs => ?_, h3, fun t q hq => ?_⟩
  rotate_left 2
  · have hold : ∃ j, st.get t = some j ∧ seat q = seat j.prom := by
      rcases hv t q hq with h | ⟨j, hj, hg, rfl⟩
      · exact hI.s4 t q h
      · exact ⟨j, hj, (hI.s1 t j hj hg).1⟩
    obtain ⟨j, hj, hs⟩ := hold
    rcases hsame t with h | ⟨i, i', hi, hi', hp, -, -⟩
    · exact ⟨j, by rw [h]; exact hj, hs⟩
    · rw [hi] at hj; cases hj; exact ⟨i', hi', by rw [hp]; exact hs⟩
  · rcases hsame t with h | ⟨i, i', hi, hi', hp, hc, hst⟩
    · rw [h] at hj; exact hI.s1 t j hj hgo
    · rw [hi'] at hj; cases hj
      have hgi : i.stage ≠ .gone := by
        rcases hst with h | ⟨c, f, ⟨h, -⟩ | ⟨h, -⟩⟩
        · rw [← h]; exact hgo
        all_goals rw [h]; nofun
      rw [hc, hp]; exact hI.s1 t i hi hgi
  · rcases hsame t with h | ⟨i, i', hi, hi', hp, hc, hst⟩
    · rw [h] at hj; exact (hI.s2 t j c f hj hs).keep hk
    · rw [hi'] at hj; cases hj
      rw [hp]
      rcases hst with h | ⟨c₁, f₁, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rw [h] at hs; exact (hI.s2 t i c f hi hs).keep hk
      · rw [h2] at hs; rcases hs with hs | hs <;> cases hs; exact (hI.s2 t i c f hi (.inl h1)).keep hk
      · rw [h2] at hs; rcases hs with hs | hs <;> cases hs; exact (hI.s2 t i c f hi (.inr h1)).keep hk

/-- A take at a claim / shown / both port: the island taken out is no evidence of a content in the registry. -/
theorem InvSeat2.takeOut {lvl : Slot → L} {st : St W C} (hI : InvSeat2 lvl st) (hP : Part st) {s : Slot}
    {i : Isl C} {P : Port C} {c : C} {f : Finset (End C)} (hp : st.TakePre s i P c f)
    (hPk : P = .claim ∨ P = .shown ∨ P = .both) : InvSeat2 lvl (st.take s i P c f) := by
  obtain ⟨-, hi, hst, hold⟩ := hp
  set i' : Isl C := { i with stage := Port.after c f P, keyed := Port.keyedAfter i.keyed P }
  have hget : ∀ t, (st.take s i P c f).get t = if t = s then some i' else st.get t := St.get_upd hi rfl
  have hgone : i'.stage = .gone := by rcases hPk with rfl | rfl | rfl <;> rfl
  have hnot : ∀ t j e, st.get t = some j → e ∈ j.fp → evSeat (X := X) e ≠ none → e.slot ≠ s := by
    intro t j e hj he hev hes
    have hloc : st.InFp e t := ⟨j, hj, he⟩
    have hnO : e ∉ st.O := hP.disjO e t hloc
    rcases e with ⟨y, m, c₁, p₁⟩ | ⟨y, c₁⟩ | ⟨y, p₁⟩ | y
    · exact hev rfl
    · simp only [End.slot] at hes; subst hes
      obtain ⟨k, hk, -, hke, -⟩ := hP.show_agree _ c₁ (.inr ⟨t, hloc⟩)
      rw [hi] at hk; cases hk
      rcases hPk with rfl | rfl | rfl
      · obtain ⟨hkind, -⟩ := hold
        apply hkind; unfold Isl.keyEnd at hke; split at hke
        · cases hke
        · assumption
      · obtain ⟨-, hto⟩ := hold
        apply hnO; apply hto; simp [Port.toks, hke]
      · obtain ⟨hkind, -⟩ := hold
        unfold Isl.keyEnd at hke; rw [hkind] at hke; cases hke
    · simp only [End.slot] at hes; subst hes
      obtain ⟨k, hk, hkp, -, hks⟩ := hP.claim_agree _ p₁ (.inr ⟨t, hloc⟩)
      rw [hi] at hk; cases hk
      rcases hPk with rfl | rfl | rfl
      · obtain ⟨-, hto⟩ := hold
        apply hnO; apply hto; simp [Port.toks, hkp]
      · obtain ⟨hkind, -⟩ := hold; exact hks hkind
      · obtain ⟨-, hto⟩ := hold
        apply hnO; apply hto; simp [Port.toks, hkp]
    · exact hev rfl
  have h3 := s3_upd hI hget (i' := i') fun hk hkd => by
    rcases hPk with rfl | rfl | rfl
    · exact absurd hk hold.1
    · simp [i', Port.keyedAfter] at hkd
    · simp [i', Port.keyedAfter] at hkd
  refine ⟨fun t j hj hgo => ?_, fun t j c₁ f₁ hj hs => ?_, h3, s4_upd hI hi hget rfl rfl⟩
  · rw [hget] at hj; split at hj
    · cases hj; exact absurd hgone hgo
    · exact hI.s1 t j hj hgo
  · rw [hget] at hj; split at hj
    · cases hj; rw [hgone] at hs; rcases hs with hs | hs <;> cases hs
    · have hfp : j.fp = f₁ := by rcases hs with hs | hs <;> simp [Isl.fp, hs, Stage.fp]
      rcases hI.s2 t j c₁ f₁ hj hs with h | ⟨hex, hall⟩
      · exact .inl h
      · refine .inr ⟨hex, fun e he hh => ?_⟩
        obtain ⟨h1, h2, k, hk, hkg, hks⟩ := hall e he hh
        have hne : e.slot ≠ s := hnot t j e hj (hfp ▸ he) (by rw [h1]; nofun)
        exact ⟨h1, h2, k, by rw [hget, ite_eq_right hne]; exact hk, hkg, hks⟩

/-- An evidence end located in the registry (outside or in a content) is the end of a live island at its seat. -/
theorem InvSeat2.liveAt {lvl : Slot → L} {st : St W C} (hI : InvSeat2 lvl st) (hX : InvXR st) {e : End C} {x : X}
    (hloc : st.Loc e) (hev : evSeat e = some x) : LiveAt st e.slot x := by
  have hP : Part st := hX.inv.part
  rcases e with ⟨y, m, c, p⟩ | ⟨y, c⟩ | ⟨y, p⟩ | y
  · cases hev
  · obtain ⟨j, hj, hkd, hke, -⟩ := hP.show_agree y c hloc
    have hk : j.kind = .show ∧ j.code = c := by
      unfold Isl.keyEnd at hke; split at hke
      · cases hke
      · rename_i h; cases hke; exact ⟨h, rfl⟩
    have hg := hI.s3 y j hj hk.1 hkd
    refine ⟨j, hj, hg, ?_⟩
    simp only [evSeat, Option.some.injEq] at hev
    rw [← (hI.s1 y j hj hg).1, hk.2, hev]
  · obtain ⟨j, hj, hp, hg, -⟩ := hP.claim_agree y p hloc
    simp only [evSeat, Option.some.injEq] at hev
    exact ⟨j, hj, hg, by rw [hp, hev]⟩
  · cases hev

/-- `InvSeat2` depends on the levels of the slots of the table only. -/
theorem InvSeat2.relevel {lvl lvl' : Slot → L} {st : St W C} (hI : InvSeat2 lvl st)
    (h : ∀ s, st.get s ≠ none → lvl' s = lvl s) : InvSeat2 lvl' st := by
  refine ⟨hI.s1, fun s i c f hi hs => ?_, hI.s3, hI.s4⟩
  rcases hI.s2 s i c f hi hs with hc | ⟨hex, hall⟩
  · exact .inl hc
  · refine .inr ⟨hex, fun e he hh => ?_⟩
    obtain ⟨h1, h2, j, hj, hjg, hjs⟩ := hall e he hh
    refine ⟨h1, ?_, j, hj, hjg, hjs⟩
    rw [h s (by rw [hi]; nofun), h e.slot (by rw [hj]; nofun)]; exact h2

/-- Every unguarded step keeps `InvSeat2`. -/
theorem InvSeat2.step {lvl : Slot → L} {st st' : St W C} (hI : InvSeat2 lvl st) (hX : InvXR st) {L₀ : Slot → C → Prop} (hs : StepUL L₀ st st') :
    InvSeat2 lvl st' := by
  have hP : Part st := hX.inv.part
  cases hs with
  | take s i P c f hp =>
    rcases P with _ | q | _ | _ | _
    · exact hI.takeKey hp
    · exact hI.same (same_upd hp.2.1
        (i' := { i with stage := Port.after c f (Port.view q), keyed := Port.keyedAfter i.keyed (Port.view q) }) rfl rfl rfl
        (.inr ⟨c, f, .inl ⟨hp.2.2.1, rfl⟩⟩))
        (s3_upd hI (St.get_upd hp.2.1 rfl) fun _ _ => by simp [Port.after]) (fun _ _ h => .inl h)
    · exact hI.takeOut hP hp (.inl rfl)
    · exact hI.takeOut hP hp (.inr (.inr rfl))
    · exact hI.takeOut hP hp (.inr (.inl rfl))
  | unread s i q c₀ f c' f' hp =>
    obtain ⟨hi, hP', -, -, hok⟩ := hp
    have hrd : i.stage = .reading c₀ f := by rcases hP' with ⟨-, h⟩ | ⟨h, -⟩; cases h; exact h
    obtain ⟨rfl, rfl⟩ : c' = c₀ ∧ f' = f := hok
    exact hI.same (same_upd hi (i' := { i with code := Port.newCode c' i.code (Port.view q), stage := .stored c' f' })
      rfl rfl rfl (.inr ⟨c', f', .inr ⟨hrd, rfl⟩⟩)) (s3_upd hI (St.get_upd hi rfl) fun _ _ => by simp) (fun _ _ h => .inl h)
  | retag s i m hp =>
    exact hI.same (same_upd hp.1 (i' := { i with kind := .key m }) rfl rfl rfl (.inl rfl))
      (s3_upd hI (St.get_upd hp.1 rfl) fun h => by simp at h) (fun _ _ h => .inl h)
  | share s i hp =>
    exact hI.same (same_upd hp.1 (i' := { i with kind := .show }) rfl rfl rfl (.inl rfl))
      (s3_upd hI (St.get_upd hp.1 rfl) fun _ _ => by simp only; rw [hp.2.2.2.2]; nofun) fun t q h => by
        rcases List.mem_cons.1 h with h | h
        · cases h; exact .inr ⟨i, hp.1, by rw [hp.2.2.2.2]; nofun, rfl⟩
        · exact .inl h
  | drop s i hp =>
    exact hI.same (same_upd hp.1 (i' := { i with keyed := false }) rfl rfl rfl (.inl rfl))
      (s3_upd hI (St.get_upd hp.1 rfl) fun _ h => by simp at h) (fun _ _ h => .inl h)
  | dropClaim s p hp => exact hI.same (fun _ => .inl rfl) hI.s3 (fun _ _ h => .inl h)
  | dropShow s i hp =>
    exact hI.same (same_upd hp.1 (i' := { i with keyed := false }) rfl rfl rfl (.inl rfl))
      (s3_upd hI (St.get_upd hp.1 rfl) fun _ h => by simp at h) (fun _ _ h => .inl h)
  | addView s c hp =>
    refine hI.same (fun _ => .inl rfl) hI.s3 fun t q h => ?_
    rcases List.mem_cons.1 h with h | h
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain ⟨j, hj, hkd, hke, -⟩ := hP.show_agree _ _ (.inl hp)
      have hk : j.kind = .show ∧ j.code = c := by
        unfold Isl.keyEnd at hke; split at hke
        · cases hke
        · rename_i hh; cases hke; exact ⟨hh, rfl⟩
      exact .inr ⟨j, by rw [h1]; exact hj, hI.s3 _ j hj hk.1 hkd, by rw [h2, hk.2]⟩
    · exact .inl h
  | kill A hp => exact hI.same (fun _ => .inl rfl) hI.s3 (fun _ _ h => .inl h)
  | constrain a b hp => exact hI.same (fun _ => .inl rfl) hI.s3 (fun _ _ h => .inl h)

/-- A step that asks nothing keeps every island's promise. -/
theorem _root_.BorrowCheck.BL.Islands2.StepUL.get_prom {st st' : St W C} {L₀ : Slot → C → Prop} (hs : StepUL L₀ st st') {t : Slot} {j : Isl C}
    (h : st.get t = some j) : ∃ j', st'.get t = some j' ∧ j'.prom = j.prom := by
  have upd : ∀ {s : Slot} {i i' : Isl C} {st'' : St W C}, st.get s = some i → st''.tab = (st.set s i').tab →
      i'.prom = i.prom → ∃ j', st''.get t = some j' ∧ j'.prom = j.prom := fun {s i i' st''} hi htab hp => by
    rw [St.get_upd hi htab]; split
    · rename_i ht; subst ht; rw [hi] at h; cases h; exact ⟨i', rfl, hp⟩
    · exact ⟨j, h, rfl⟩
  cases hs with
  | take s i P c f hp => exact upd hp.2.1 rfl rfl
  | unread s i q c₀ f c' f' hp => exact upd hp.1 rfl rfl
  | retag s i m hp => exact upd hp.1 rfl rfl
  | share s i hp => exact upd hp.1 rfl rfl
  | drop s i hp => exact upd hp.1 rfl rfl
  | dropClaim s p hp => exact ⟨j, h, rfl⟩
  | dropShow s i hp => exact upd hp.1 rfl rfl
  | addView s c hp => exact ⟨j, h, rfl⟩
  | kill A hp => exact ⟨j, h, rfl⟩
  | constrain a b hp => exact ⟨j, h, rfl⟩

end BorrowCheck.BL.Islands2.Seat

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Seat SeatCodes

variable {GF : BundledGFunctors} {W C X : Type} [Islands.IWorld W] [Codes W C] [DecidableEq C] [SeatCodes C X]
  [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)] [Laws W C] [RegG GF W C]

/-- The level of a slot in the ghost map (`0` when absent). -/
def lvlOf (m : NMap (ℚ × C)) (s : Slot) : ℚ := ((get? m s.nat).map Prod.fst).getD 0

theorem lvlOf_of {m : NMap (ℚ × C)} {s : Slot} {l : ℚ} {p : C} (h : get? m s.nat = some (l, p)) : lvlOf m s = l := by
  unfold lvlOf; rw [h]; rfl

/-- Every entry of the level map as a persistent token. -/
def LvlAll (m : NMap (ℚ × C)) : IProp GF :=
  iprop(□ ∀ (s : Slot) (l : ℚ) (p : C), ⌜get? m s.nat = some (l, p)⌝ → LvlM s l p)

instance lvlAll_persistent (m : NMap (ℚ × C)) : Persistent (LvlAll (GF := GF) m) := by
  unfold LvlAll; infer_instance

theorem lvlAll_elim {m : NMap (ℚ × C)} {s : Slot} {l : ℚ} {p : C} (h : get? m s.nat = some (l, p)) :
    LvlAll (GF := GF) m ⊢ LvlM s l p := by
  unfold LvlAll
  iintro #H
  iapply H
  ipureintro; exact h

/-- The level map covers exactly the slots of the table, each entry with its island's promise. -/
def LvlDom (m : NMap (ℚ × C)) (st : St W C) : Prop :=
  (∀ s l p, get? m s.nat = some (l, p) → ∃ i, st.get s = some i ∧ i.prom = p) ∧
    ∀ s, st.get s ≠ none → get? m s.nat ≠ none

/-- No island appears in the table by a step that asks nothing. -/
theorem _root_.BorrowCheck.BL.Islands2.StepUL.get_ne_none_rev {st st' : St W C} {L₀ : Slot → C → Prop} (hs : StepUL L₀ st st') {t : Slot}
    (h : st'.get t ≠ none) : st.get t ≠ none := by
  have upd : ∀ {s : Slot} {i i' : Isl C} {st'' : St W C}, st.get s = some i → st''.tab = (st.set s i').tab →
      st''.get t ≠ none → st.get t ≠ none := fun {s i i' st''} hi htab h' => by
    rw [St.get_upd hi htab] at h'; split at h'
    · rename_i ht; subst ht; rw [hi]; nofun
    · exact h'
  cases hs with
  | take s i P c f hp => exact upd hp.2.1 rfl h
  | unread s i q c₀ f c' f' hp => exact upd hp.1 rfl h
  | retag s i m hp => exact upd hp.1 rfl h
  | share s i hp => exact upd hp.1 rfl h
  | drop s i hp => exact upd hp.1 rfl h
  | dropClaim s p hp => exact h
  | dropShow s i hp => exact upd hp.1 rfl h
  | addView s c hp => exact h
  | kill A hp => exact h
  | constrain a b hp => exact h

theorem LvlDom.step {m : NMap (ℚ × C)} {st st' : St W C} (hD : LvlDom m st) {L₀ : Slot → C → Prop} (hs : StepUL L₀ st st') : LvlDom m st' :=
  ⟨fun s l p h => by
      obtain ⟨i, hi, hp⟩ := hD.1 s l p h
      obtain ⟨i', hi', hp'⟩ := hs.get_prom hi
      exact ⟨i', hi', hp'.trans hp⟩,
    fun s h => hD.2 s (hs.get_ne_none_rev h)⟩

/-- Extra invariant stacked beside the seats inside `regXSeat` / `regXSeatM`.
    Default instance (`regXExtraEmp`): `EP P_O _ := ⌜P_O = ∅⌝`, `OpenCap := Unit`, `KeyExtra := emp`. -/
class RegXExtra (GF : BundledGFunctors) (W C : Type) [Islands.IWorld W] [Codes W C] [DecidableEq C]
    [RegG GF W C] [Laws W C] where
  EP : Finset (End C) → St W C → IProp GF
  EInit : W → IProp GF
  KeyExtra : Slot → IProp GF := fun _ => emp
  ClaimExtra : Slot → IProp GF := fun _ => emp
  keyExtra_affine : ∀ s, Affine (KeyExtra s) := by intro _; infer_instance
  claimExtra_affine : ∀ s, Affine (ClaimExtra s) := by intro _; infer_instance
  /-- Extra resource read off `interp c w f` (without consuming it) before storing `(c, f)`
      in `lend`, `put`, `lendShow`, or `show_in`. Default: `fun _ _ => emp`. -/
  StoreFact : C → Finset (End C) → IProp GF := fun _ _ => emp
  OpenCap : Type
  OpenR : OpenCap → IProp GF
  OpenOk : OpenCap → Atom → Prop
  KillCap : Type
  KillR : KillCap → IProp GF
  KillOk : KillCap → W → Finset Atom → Prop
  ep_views : ∀ P_O st v, EP P_O { st with views := v } = EP P_O st
  ep_init : ∀ w, EInit w ⊢ |==> EP ∅ ⟨w, ∅, [], [], 1, []⟩
  ep_nobusy : ∀ P_O st, EP P_O st ⊢ ⌜∀ e ∈ P_O, ∀ t, e ≠ .busy t⌝
  ep_constrain : ∀ {P_O : Finset (End C)} {st : St W C} {a b : Atom},
    ¬ Islands.IWorld.dead st.w b → ¬ Islands.IWorld.sealed st.w b →
    EP P_O st ⊢ |==> EP P_O { st with w := Islands.IWorld.constrain st.w a b }
  ep_kill : ∀ {P_O : Finset (End C)} {st : St W C} {J : NMap (Slot × C × Finset (End C))}
    {A : Finset Atom} {κ : KillCap},
    KillOk κ st.w A → InvLog st (fun t c => ∃ f, (t, c, f) ∈ IssF J) → st.ExactAll → P_O ⊆ st.O →
    ghost_map_auth (RegG.γF GF) (DFrac.own 1) J ∗ EP P_O st ∗ KillR κ ⊢
      |==> (⌜∀ s i, st.get s = some i → i.stage ≠ .gone → i.stage ≠ .opened → i.keyed = true →
          Islands.Newly st.w (Islands.IWorld.kill st.w A.toList) s.atom →
          (∀ e ∈ st.O \ P_O, ReadyNewX (fun t c => ∃ f, (t, c, f) ∈ IssF J) (Islands.IWorld.dead st.w)
            (Islands.IWorld.kill st.w A.toList) (Islands.Newly st.w (Islands.IWorld.kill st.w A.toList)) e) →
          (i.kind = .key .edit →
            Sat (fun t c => ∃ f, (t, c, f) ∈ IssF J) (Islands.IWorld.dead st.w)
              (Islands.IWorld.kill st.w A.toList) i.code i.prom) ∧
          (i.kind = .key .own → ∃ R, Codes.unf (W := W) (fun t c => ∃ f, (t, c, f) ∈ IssF J)
            (Islands.IWorld.dead st.w) i.code R ∧
            Codes.le (Islands.IWorld.kill st.w A.toList) R i.prom ∧
            ∀ v', Islands.IWorld.le (Islands.IWorld.kill st.w A.toList) v' → Codes.settles v' R)⌝ ∗
        ghost_map_auth (RegG.γF GF) (DFrac.own 1) J ∗ EP P_O (st.kill A) ∗ KillR κ)
  ep_lend : ∀ {P_O : Finset (End C)} {st : St W C} {a : Atom} {c p : C} {f : Finset (End C)}
    {κ : OpenCap} {P_in : IProp GF},
    OpenOk κ a → ¬ Islands.IWorld.sealed st.w a → InvXR st → st.LendPre a c c f →
    Disjoint f P_O → P_O ⊆ st.O → (P_in ⊢ StoreFact c f ∗ True) →
    EP P_O st ∗ OpenR κ ∗ P_in ⊢
      |==> (EP P_O (st.lend a c c p f) ∗ OpenR κ ∗ KeyExtra ⟨a, st.next⟩ ∗ ClaimExtra ⟨a, st.next⟩ ∗ P_in)
  ep_lendShow : ∀ {P_O : Finset (End C)} {st : St W C} {a : Atom} {c : C} {f : Finset (End C)}
    {P_in : IProp GF},
    InvXR st → st.LendPre a c c f → Disjoint f P_O → P_O ⊆ st.O → (P_in ⊢ StoreFact c f ∗ True) →
    EP P_O st ∗ P_in ⊢
      |==> (EP P_O ((st.lend a c c c f).share ⟨a, st.next⟩ ⟨.key .edit, c, c, .stored c f, true⟩) ∗
        KeyExtra ⟨a, st.next⟩ ∗ P_in)
  ep_take_key : ∀ {P_O : Finset (End C)} {st : St W C} {s : Slot} {i : Isl C} {c : C} {f : Finset (End C)}
    {κ : OpenCap}, OpenOk κ s.atom → ¬ Islands.IWorld.sealed st.w s.atom → InvXR st →
    st.TakePre s i .key c f → i.keyEnd s ∉ P_O → P_O ⊆ st.O →
    EP P_O st ∗ OpenR κ ∗ KeyExtra s ⊢ |==> (EP P_O (st.take s i .key c f) ∗ OpenR κ ∗ KeyExtra s)
  ep_take_other : ∀ {P_O : Finset (End C)} {st : St W C} {s : Slot} {i : Isl C} {P : Port C} {c : C}
    {f : Finset (End C)}, P ≠ .key → InvXR st → st.TakePre s i P c f →
    Disjoint (Port.toks s i P) P_O → P_O ⊆ st.O →
    EP P_O st ∗ (match P with
      | .key => KeyExtra s | .view _ => emp | .claim => ClaimExtra s | .shown => KeyExtra s
      | .both => iprop(KeyExtra s ∗ ClaimExtra s)) ⊢ |==> EP P_O (st.take s i P c f)
  ep_put_key : ∀ {P_O : Finset (End C)} {L : Slot → C → Prop} {st : St W C} {s : Slot} {i : Isl C}
    {c₀ c' : C} {f f' : Finset (End C)} {P_in : IProp GF},
    InvXR st → i.kind = .key .edit → st.PutPreX L s i .key c₀ f c' c' f' →
    Disjoint f' P_O → P_O ⊆ st.O → (P_in ⊢ StoreFact c' f' ∗ True) →
    EP P_O st ∗ P_in ⊢ |==> (EP P_O (st.put s i .key c' c' f') ∗ P_in)
  ep_unread : ∀ {P_O : Finset (End C)} {L : Slot → C → Prop} {st : St W C} {s : Slot} {i : Isl C}
    {q c : C} {f : Finset (End C)}, InvXR st → st.PutPreX L s i (.view q) c f c c f → P_O ⊆ st.O →
    EP P_O st ⊢ |==> EP P_O (st.put s i (.view q) c c f)
  ep_gout : ∀ {P_O : Finset (End C)} {st : St W C} {s : Slot} {i : Isl C} {c : C} {f : Finset (End C)},
    InvXR st → st.get s = some i → i.kind = .show → i.stage = .stored c f →
    i.keyEnd s ∈ st.O → i.keyEnd s ∉ P_O → P_O ⊆ st.O →
    EP P_O st ∗ KeyExtra s ⊢ |==> (EP P_O (st.take s i .key c f) ∗ KeyExtra s)
  ep_gin : ∀ {P_O : Finset (End C)} {st : St W C} {s : Slot} {i : Isl C} {c' : C} {f' : Finset (End C)}
    {P_in : IProp GF},
    InvXR st → st.get s = some i → i.kind = .show → i.stage = .opened →
    f' ⊆ st.O.erase (.busy s) → Codes.fits (W := W) c' f' → Disjoint f' P_O → P_O ⊆ st.O →
    (P_in ⊢ StoreFact c' f' ∗ True) →
    EP P_O st ∗ P_in ⊢ |==> (EP P_O (st.put s i .key c' c' f') ∗ P_in)
  ep_own_mark : ∀ {P_O : Finset (End C)} {L : Slot → C → Prop} {st : St W C} {s : Slot} {i : Isl C}
    {κ : OpenCap}, OpenOk κ s.atom → ¬ Islands.IWorld.sealed st.w s.atom → InvXR st →
    i.kind = .key .edit → st.RetagPreX L s i .own → i.keyEnd s ∉ P_O → P_O ⊆ st.O →
    EP P_O st ∗ OpenR κ ∗ KeyExtra s ⊢ |==> (EP P_O (st.retag s i .own) ∗ OpenR κ ∗ KeyExtra s)
  ep_retag_other : ∀ {P_O : Finset (End C)} {L : Slot → C → Prop} {st : St W C} {s : Slot} {i : Isl C}
    {m : Mode}, (m = .inert ∨ i.kind = .key .own ∧ m = .edit) → InvXR st →
    st.RetagPreX L s i m → i.keyEnd s ∉ P_O → P_O ⊆ st.O →
    EP P_O st ⊢ |==> EP P_O (st.retag s i m)
  ep_drop : ∀ {P_O : Finset (End C)} {st : St W C} {s : Slot} {i : Isl C},
    InvXR st → st.DropPre s i → i.keyEnd s ∉ P_O → P_O ⊆ st.O →
    EP P_O st ⊢ |==> EP P_O (st.drop s i)
  ep_dropClaim : ∀ {P_O : Finset (End C)} {st : St W C} {s : Slot} {p : C},
    InvXR st → st.DropClaimPre s p → End.claim s p ∉ P_O → P_O ⊆ st.O →
    EP P_O st ⊢ |==> EP P_O (st.dropClaim s p)
  ep_dropShow : ∀ {P_O : Finset (End C)} {L : Slot → C → Prop} {st : St W C} {s : Slot} {i : Isl C},
    InvXR st → st.DropShowPreX L s i → End.show s i.code ∉ P_O → P_O ⊆ st.O →
    EP P_O st ⊢ |==> EP P_O (st.dropShow s i)

attribute [instance] RegXExtra.keyExtra_affine RegXExtra.claimExtra_affine

/-- Extra token payload consumed by `ep_take_other` for port `P`. -/
abbrev RegXExtra.portExtra {GF : BundledGFunctors} {W C : Type} [Islands.IWorld W] [Codes W C]
    [DecidableEq C] [RegG GF W C] [Laws W C] [RegXExtra GF W C] (s : Slot) : Port C → IProp GF
  | .key => RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s
  | .view _ => emp
  | .claim => RegXExtra.ClaimExtra (GF := GF) (W := W) (C := C) s
  | .shown => RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s
  | .both => iprop(RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) s ∗
      RegXExtra.ClaimExtra (GF := GF) (W := W) (C := C) s)

/-- Soundness obligation linking an interpretation `interp` to `RegXExtra.StoreFact` (default `True`
    for `regXExtraEmp`; instantiated from `ExBindInterp` for `regXExtraEx`). -/
class StoreBindReq (GF : BundledGFunctors) (W C : Type) [Islands.IWorld W] [Codes W C]
    [DecidableEq C] [RegG GF W C] [Laws W C] [RegXExtra GF W C]
    (interp : C → W → LPropI GF C) : Prop where
  store_bind : ∀ c w f, interp c w f ⊢ RegXExtra.StoreFact (GF := GF) (W := W) c f ∗ True

instance (priority := low) regXExtraEmp {GF : BundledGFunctors} {W C : Type} [Islands.IWorld W] [Codes W C]
    [DecidableEq C] [RegG GF W C] [Laws W C] :
    RegXExtra GF W C where
  EP P_O _ := iprop(⌜P_O = ∅⌝)
  EInit _ := emp
  OpenCap := Unit
  OpenR _ := emp
  OpenOk _ _ := True
  KillCap := Unit
  KillR _ := emp
  KillOk _ _ _ := True
  ep_views _ _ _ := rfl
  ep_init _ := BIUpdate.intro.trans (BIUpdate.mono (pure_intro rfl))
  ep_nobusy _ _ := pure_mono fun h e he => by rw [h] at he; cases he
  ep_constrain _ _ := BIUpdate.intro
  ep_kill {P_O st J A _} _ hI hE _ := by
    iintro ⟨HJ, %hPO, HK⟩
    subst hPO
    imodintro
    iframe HJ HK
    isplitr
    · ipureintro
      intro s i hi _ hop hkd hN hO
      have hK : st.KillPreX (fun t c => ∃ f, (t, c, f) ∈ IssF J) A := fun e he => hO e (by simpa using he)
      have hr := kill_key hI hE hK s i hi (hI.part.key_here s i hi hkd hop)
      constructor
      · intro hm
        unfold Isl.keyEnd at hr; rw [hm] at hr
        obtain ⟨R, hR, -, hle⟩ := hr
        exact ⟨R, hR, hle hN⟩
      · intro hm
        unfold Isl.keyEnd at hr; rw [hm] at hr
        obtain ⟨R, hR, -, hle⟩ := hr
        obtain ⟨h1, h2⟩ := hle hN
        exact ⟨R, hR, h1, h2⟩
    · ipureintro; rfl
  ep_lend _ _ _ _ _ _ _ := by iintro ⟨H1, H2, H3⟩; imodintro; iframe H1 H2 H3
  ep_lendShow _ _ _ _ _ := by iintro ⟨H1, H2⟩; imodintro; iframe H1 H2
  ep_take_key _ _ _ _ _ _ := BIUpdate.intro
  ep_take_other {P_O st s i P c f} _ _ _ _ _ := by
    cases P <;> exact sep_elim_left.trans BIUpdate.intro
  ep_put_key _ _ _ _ _ _ := BIUpdate.intro
  ep_unread _ _ _ := BIUpdate.intro
  ep_gout _ _ _ _ _ _ _ := BIUpdate.intro
  ep_gin _ _ _ _ _ _ _ _ _ := BIUpdate.intro
  ep_own_mark _ _ _ _ _ _ _ := BIUpdate.intro
  ep_retag_other _ _ _ _ _ := BIUpdate.intro
  ep_drop _ _ _ _ := BIUpdate.intro
  ep_dropClaim _ _ _ _ := BIUpdate.intro
  ep_dropShow _ _ _ _ := BIUpdate.intro

instance (priority := low) storeBindReqEmp {GF : BundledGFunctors} {W C : Type} [Islands.IWorld W]
    [Codes W C] [DecidableEq C] [RegG GF W C] [Laws W C] {interp : C → W → LPropI GF C} :
    @StoreBindReq GF W C _ _ _ _ _ regXExtraEmp interp :=
  ⟨fun _ _ _ => emp_sep.2.trans (sep_mono_right true_intro)⟩

/-- The seats as the extra invariant: the authority over the level map, `InvSeat2` at its levels, the map's domain is
    the table with the islands' promises, and every entry as a persistent token, paired with `RegXExtra` in `XP`. -/
@[instance_reducible] def regXSeat [RegXExtra GF W C] : RegX GF W C where
  X st := iprop(∃ m : NMap (ℚ × C), ghost_map_auth (RegG.γL GF) (DFrac.own 1) m ∗
    ⌜InvSeat2 (lvlOf m) st ∧ LvlDom m st⌝ ∗ LvlAll m)
  XInit _ := ghost_map_auth (RegG.γL GF) (DFrac.own 1) (∅ : NMap (ℚ × C))
  x_init w := by
    iintro H
    imodintro
    iexists ∅
    iframe H
    isplitr
    · ipureintro
      exact ⟨invSeat2_empty _ w, ⟨fun s l p h => (by rw [get?_empty] at h; cases h), fun s h => (by simp [St.get] at h)⟩⟩
    · unfold LvlAll
      iintro !> %s %l %p %h
      rw [get?_empty] at h; cases h
  x_step hX hs := by
    iintro ⟨%m, H, %⟨hI, hD⟩, #HL⟩
    imodintro
    iexists m
    iframe H HL
    ipureintro; exact ⟨hI.step hX hs, hD.step hs⟩
  XP P_O st := iprop((∃ m : NMap (ℚ × C), ghost_map_auth (RegG.γL GF) (DFrac.own 1) m ∗
    ⌜InvSeat2 (lvlOf m) st ∧ LvlDom m st⌝ ∗ LvlAll m) ∗ RegXExtra.EP P_O st)
  XPInit w := iprop(ghost_map_auth (RegG.γL GF) (DFrac.own 1) (∅ : NMap (ℚ × C)) ∗ RegXExtra.EInit (C := C) w)
  xp_init w := by
    iintro ⟨H, HE⟩
    imod (RegXExtra.ep_init (GF := GF) (W := W) (C := C) w) $$ HE with HE
    imodintro
    iframe HE
    iexists ∅
    iframe H
    isplitr
    · ipureintro
      exact ⟨invSeat2_empty _ w, ⟨fun s l p h => (by rw [get?_empty] at h; cases h), fun s h => (by simp [St.get] at h)⟩⟩
    · unfold LvlAll
      iintro !> %s %l %p %h
      rw [get?_empty] at h; cases h
  xp_nobusy P_O st := sep_elim_right.trans (RegXExtra.ep_nobusy P_O st)

/-- The guard's resource at the footprint `f` of the new content: a cell at the seat, or a head end in `f` at the seat
    at a higher level. -/
def SeatG0 (l : ℚ) (x : X) (c : C) (f : Finset (End C)) : IProp GF :=
  iprop(⌜cellAt x c⌝ ∨ ∃ (e : End C) (l' : ℚ) (p' : C), ⌜e ∈ f ∧ headE c e ∧ evSeat e = some x ∧ l < l'⌝ ∗
    LvlM e.slot l' p')

theorem lvlOf_insert {m : NMap (ℚ × C)} {s t : Slot} {l : ℚ} {p : C} :
    lvlOf (insert m s.nat (l, p)) t = if s = t then l else lvlOf m t := by
  unfold lvlOf
  rw [LawfulPartialMap.get?_insert]
  by_cases h : s = t
  · subst h; simp
  · rw [ite_eq_right (fun e => h (Slot.nat_inj.1 e)), ite_eq_right h]

theorem regXSeat_X [RegXExtra GF W C] {st : St W C} : (@RegX.X GF W C _ _ _ regXSeat st) =
    iprop(∃ m : NMap (ℚ × C), ghost_map_auth (RegG.γL GF) (DFrac.own 1) m ∗
      ⌜InvSeat2 (lvlOf m) st ∧ LvlDom m st⌝ ∗ LvlAll m) := rfl

theorem regXSeat_XP [RegXExtra GF W C] {P_O : Finset (End C)} {st : St W C} :
    (@RegX.XP GF W C _ _ _ regXSeat P_O st) =
      iprop((@RegX.X GF W C _ _ _ regXSeat st) ∗ RegXExtra.EP P_O st) := rfl

/-- The head end's level, read off the authority: `SeatG0` gives `Seated` at the map's levels, the head end being the
    only one of the footprint. -/
theorem seatG0_seated {m : NMap (ℚ × C)} {lvl : Slot → ℚ} {st : St W C} {s : Slot} {l : ℚ} {x : X} {c : C}
    {f : Finset (End C)} (hU : HeadUniq c f) (hl : lvl s = l)
    (hev : ∀ e l' p', e ∈ f → evSeat e = some x → get? m e.slot.nat = some (l', p') →
      LiveAt st e.slot x ∧ lvl e.slot = l') :
    ghost_map_auth (RegG.γL GF) (DFrac.own 1) m ∗ SeatG0 (GF := GF) l x c f ⊢ ⌜Seated lvl st s x c f⌝ := by
  unfold SeatG0
  iintro ⟨Hm, (%hc | ⟨%e, %l', %p', %⟨he, hh, hev', hlt⟩, He⟩)⟩
  · ipureintro; exact .inl hc
  · unfold LvlM
    icases (ghost_map_lookup (GF := GF) (V := ℚ × C) (H := NMap)) $$ Hm He with %hm
    ipureintro
    obtain ⟨hlive, hle⟩ := hev e l' p' he hev' hm
    refine .inr ⟨⟨e, he, hh⟩, fun e' he' hh' => ?_⟩
    obtain rfl := hU e' he' e he hh' hh
    exact ⟨hev', by rw [hl, hle]; exact hlt, hlive⟩

/-- The obligation of `lend` at the seats: the new island gets the level `l` with its promise. -/
theorem seat_lend_obl [RegXExtra GF W C] (l : ℚ) {st : St W C} {a : Atom} {c p : C} {f : Finset (End C)} (hX : InvXR st)
    (hpre : st.LendPre a c c f) (hΦ : celled c ∧ seat c = seat p) (hU : HeadUniq c f) :
    (@RegX.X GF W C _ _ _ regXSeat st) ∗ SeatG0 (GF := GF) l (seat p) c f ⊢
      |==> ((@RegX.X GF W C _ _ _ regXSeat (st.lend a c c p f)) ∗ LvlM ⟨a, st.next⟩ l p) := by
  have hP : Part st := hX.inv.part
  have hnone : st.get ⟨a, st.next⟩ = none := by
    by_contra h; exact absurd (hP.ids_lt _ h) (lt_irrefl _)
  rw [regXSeat_X, regXSeat_X]
  iintro ⟨⟨%m, Hm, %⟨hI, hD⟩, #HL⟩, HG⟩
  have hmn : get? m (Slot.nat ⟨a, st.next⟩) = none := by
    cases h : get? m (Slot.nat ⟨a, st.next⟩) with
    | none => rfl
    | some lp => obtain ⟨i, hi, -⟩ := hD.1 _ lp.1 lp.2 h; rw [hnone] at hi; cases hi
  have hev : ∀ (e : End C) (l' : ℚ) (p' : C), e ∈ f → evSeat e = some (seat p) → get? m e.slot.nat = some (l', p') →
      LiveAt st e.slot (seat p) ∧ lvlOf (insert m (Slot.nat ⟨a, st.next⟩) (l, p)) e.slot = l' := by
    intro e l' p' he hev hm
    have hlive := hI.liveAt hX (.inl (hpre.2.1 he)) hev
    obtain ⟨j, hj, -, -⟩ := id hlive
    have hne : (⟨a, st.next⟩ : Slot) ≠ e.slot := fun h => by rw [← h, hnone] at hj; cases hj
    exact ⟨hlive, by rw [lvlOf_insert, ite_eq_right hne, lvlOf_of hm]⟩
  ihave %hseat : ⌜Seated (lvlOf (insert m (Slot.nat ⟨a, st.next⟩) (l, p))) st ⟨a, st.next⟩ (seat p) c f⌝ $$ [Hm HG]
  · iapply (seatG0_seated hU (by rw [lvlOf_insert, ite_eq_left rfl]) hev)
    iframe
  imod (ghost_map_insert_persist (GF := GF) (V := ℚ × C) (H := NMap) (Slot.nat ⟨a, st.next⟩) (l, p) hmn) $$ Hm
    with ⟨Hm, #Hl⟩
  imodintro
  isplitr []
  · iexists insert m (Slot.nat ⟨a, st.next⟩) (l, p)
    iframe Hm
    isplitr
    · ipureintro
      refine ⟨(hI.relevel fun t ht => ?_).lend hP ⟨hΦ.1, hΦ.2, hseat⟩, fun t l₀ p₀ h => ?_, fun t ht => ?_⟩
      · rw [lvlOf_insert, ite_eq_right (fun e => by subst e; exact ht hnone)]
      · rw [LawfulPartialMap.get?_insert] at h
        rw [St.get_lend]
        by_cases ht : t = ⟨a, st.next⟩
        · rw [ite_eq_left (by rw [ht])] at h; cases h; rw [ite_eq_left ht]; exact ⟨_, rfl, rfl⟩
        · rw [ite_eq_right ht]
          rw [ite_eq_right (fun e => ht (Slot.nat_inj.1 e).symm)] at h
          exact hD.1 t l₀ p₀ h
      · rw [LawfulPartialMap.get?_insert]
        rw [St.get_lend] at ht
        by_cases hts : t = ⟨a, st.next⟩
        · rw [ite_eq_left (by rw [hts])]; nofun
        · rw [ite_eq_right (fun e => hts (Slot.nat_inj.1 e).symm)]
          rw [ite_eq_right hts] at ht
          exact hD.2 t ht
    · unfold LvlAll
      iintro !> %t %l₀ %p₀ %h
      rw [LawfulPartialMap.get?_insert] at h
      by_cases hts : t = ⟨a, st.next⟩
      · subst hts
        rw [ite_eq_left rfl] at h
        cases h
        unfold LvlM; iexact Hl
      · rw [ite_eq_right (fun e => hts (Slot.nat_inj.1 e).symm)] at h
        iapply HL
        ipureintro; exact h
  · unfold LvlM; iexact Hl

/-- The obligation of a `put` at the key at the seats: the island keeps its level `l`. The seat `x` of the guard is
    the promise's (a key) or the code's (a show key; equal by (s1), the island being opened). -/
theorem seat_put_obl [RegXExtra GF W C] (l : ℚ) {st : St W C} {s : Slot} {i : Isl C} {c₀ c' : C} {f f' : Finset (End C)} {x : X} {p : C}
    (hX : InvXR st) (hpre : st.PutPre s i .key c₀ f c' c' f') (hx : x = seat i.prom ∨ x = seat i.code)
    (hΦ : celled c' ∧ seat c' = x) (hU : HeadUniq c' f') :
    (@RegX.X GF W C _ _ _ regXSeat st) ∗ (LvlM s l p ∗ SeatG0 (GF := GF) l x c' f') ⊢
      |==> ((@RegX.X GF W C _ _ _ regXSeat (st.put s i .key c' c' f')) ∗ LvlM s l p) := by
  rw [regXSeat_X, regXSeat_X]
  iintro ⟨⟨%m, Hm, %⟨hI, hD⟩, #HL⟩, #Hl, HG⟩
  have hop : i.stage = .opened := by
    rcases hpre.2.1 with ⟨h, -⟩ | ⟨-, ⟨q, hq⟩, -⟩
    · exact h
    · cases hq
  have hxp : x = seat i.prom := by
    rcases hx with h | h
    · exact h
    · rw [h]; exact (hI.s1 s i hpre.1 (by rw [hop]; nofun)).1
  subst hxp
  unfold LvlM
  icases (ghost_map_lookup (GF := GF) (V := ℚ × C) (H := NMap)) $$ Hm Hl with %hml
  have hev : ∀ (e : End C) (l' : ℚ) (p' : C), e ∈ f' → evSeat e = some (seat i.prom) →
      get? m e.slot.nat = some (l', p') → LiveAt st e.slot (seat i.prom) ∧ lvlOf m e.slot = l' :=
    fun e l' p' he hev hm => ⟨hI.liveAt hX (.inl (Finset.mem_erase.1 (hpre.2.2.1 he)).2) hev, lvlOf_of hm⟩
  ihave %hseat : ⌜Seated (lvlOf m) st s (seat i.prom) c' f'⌝ $$ [Hm HG]
  · iapply (seatG0_seated hU (lvlOf_of hml) hev)
    iframe
  imodintro
  isplitr []
  · iexists m
    iframe Hm HL
    ipureintro
    have hget : ∀ t, (st.put s i .key c' c' f').get t = if t = s then
        some { i with code := Port.newCode c' i.code (Port.key (C := C)), stage := .stored c' f' } else st.get t :=
      St.get_upd hpre.1 rfl
    refine ⟨hI.put hpre ⟨hΦ.1, hΦ.2, hseat⟩, fun t l₀ p₀ h => ?_, fun t ht => ?_⟩
    · obtain ⟨j, hj, hp⟩ := hD.1 t l₀ p₀ h
      rw [hget]; split
      · rename_i hts; subst hts; rw [hpre.1] at hj; cases hj; exact ⟨_, rfl, hp⟩
      · exact ⟨j, hj, hp⟩
    · rw [hget] at ht; split at ht
      · rename_i hts; subst hts; exact hD.2 _ (by rw [hpre.1]; nofun)
      · exact hD.2 t ht
  · iexact Hl

end BorrowCheck.BL.Islands2
