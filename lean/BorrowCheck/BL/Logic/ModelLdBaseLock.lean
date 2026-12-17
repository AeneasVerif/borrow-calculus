module

public import BorrowCheck.BL.Logic.ModelLdBaseExact

@[expose] public section

/-! The lock at the table, and the certificates. `Locked st t u`: an island nobody can change is locked until the
    deadline `u` (a shown island in place; across a key, a show key, an ended claim in a locked content); `lock_gen`:
    every step of a table that `TabStep` allows keeps a locked island as it is, up to stored ↔ read, while `u` lives. `StepR`: the steps of the table (`StepXR`) other than the checkout of a
    shown island. `lock_stepT`: the lock theorem on tables under `InvXR` (what the realisation steps through).
    `InvFz st I`: every issued certificate `(t, d, c, f)` whose deadline `d` is live names an island in place with the
    content `c`, the ends `f`, locked until `d`. It is kept by every `StepR` step; a certificate is issued at a view of a
    live shown island and across a key, a show key or an ended claim found in a certified content; two certificates of
    one island agree while both live. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.Islands2.Seat

open St

variable {W C : Type} [Islands.IWorld W] [Codes W C] [DecidableEq C]

def HS (i : Isl C) (c : C) (f : Finset (End C)) : Prop := i.stage = .stored c f ∨ i.stage = .reading c f

/-- A deadline is live while none of its atoms has ended. -/
def LiveD (u : Finset Atom) (w : W) : Prop := ∀ b ∈ u, ¬ Islands.IWorld.dead w b

/-- `t` is locked until the deadline `u`. -/
inductive Locked (st : St W C) : Slot → Finset Atom → Prop
  | root {t : Slot} {i : Isl C} {c : C} {f : Finset (End C)} :
      st.get t = some i → i.kind = .show → HS i c f → Locked st t {t.atom}
  | key {s t : Slot} {i j : Isl C} {c : C} {f : Finset (End C)} {u : Finset Atom} {m : Mode} :
      Locked st s u → st.get s = some i → HS i c f → st.get t = some j → j.kind = .key m → j.keyEnd t ∈ f →
      Locked st t (insert t.atom u)
  | shown {s t : Slot} {i j : Isl C} {c : C} {f : Finset (End C)} {u : Finset Atom} :
      Locked st s u → st.get s = some i → HS i c f → st.get t = some j → j.kind = .show → j.keyEnd t ∈ f →
      Locked st t u
  | claim {s t : Slot} {i : Isl C} {c : C} {f : Finset (End C)} {u : Finset Atom} {p : C} :
      Locked st s u → st.get s = some i → HS i c f → End.claim t p ∈ f → Islands.IWorld.dead st.w t.atom →
      Locked st t u

/-- The island of `t` is unchanged but for stored ↔ read, its kind and its key flag. -/
def SameAt (st st' : St W C) (t : Slot) : Prop :=
  st'.get t = st.get t ∨ ∃ i i', st.get t = some i ∧ st'.get t = some i' ∧ i'.prom = i.prom ∧ i'.code = i.code ∧
    ((i'.stage = i.stage) ∨ ∃ c f, (i.stage = .stored c f ∧ i'.stage = .reading c f) ∨
      (i.stage = .reading c f ∧ i'.stage = .stored c f))

theorem SameAt.hs {st st' : St W C} {t : Slot} {i : Isl C} {c : C} {f : Finset (End C)} (h : SameAt st st' t)
    (hi : st.get t = some i) (hc : HS i c f) :
    ∃ i', st'.get t = some i' ∧ HS i' c f ∧ i'.code = i.code ∧ i'.prom = i.prom := by
  rcases h with h | ⟨j, j', hj, hj', hp, hcd, hst⟩
  · exact ⟨i, h.trans hi, hc, rfl, rfl⟩
  · rw [hi] at hj; cases hj
    refine ⟨j', hj', ?_, hcd, hp⟩
    rcases hst with h | ⟨c₁, f₁, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · unfold HS; rw [h]; exact hc
    · rcases hc with h | h <;> rw [h1] at h <;> cases h; exact .inr h2
    · rcases hc with h | h <;> rw [h1] at h <;> cases h; exact .inl h2

theorem LiveD.of_le {u : Finset Atom} {w v : W} (hv : Islands.IWorld.le w v) (h : LiveD u v) : LiveD u w :=
  fun b hb hd => h b hb (Islands.IWorld.dead_mono hv hd)

theorem HS.fp {i : Isl C} {c : C} {f : Finset (End C)} (h : HS i c f) : i.fp = f := by
  rcases h with h | h <;> simp [Isl.fp, Stage.fp, h]

theorem upd_at {st st' : St W C} {s t : Slot} {i i' j : Isl C} (hi : st.get s = some i)
    (htab : st'.tab = (st.set s i').tab) (hj : st.get t = some j) :
    st'.get t = some j ∨ (t = s ∧ i = j ∧ st'.get t = some i') := by
  rw [St.get_upd hi htab t]
  by_cases h : t = s
  · subst h; rw [hi] at hj; cases hj; exact .inr ⟨rfl, rfl, by simp⟩
  · simp only [h, ↓reduceIte]; exact .inl hj

/-- What a step of a table does to the island of `t`. -/
def AtStep (st st' : St W C) (t : Slot) (j : Isl C) : Prop :=
  st'.get t = some j ∨
  (∃ P c₀ f, st.TakePre t j P c₀ f ∧ ¬ (P = .key ∧ j.kind = .show) ∧
    st'.get t = some { j with stage := P.after c₀ f, keyed := P.keyedAfter j.keyed }) ∨
  (∃ P c₀ f c' f', st.PutPreX LTop t j P c₀ f c' c' f' ∧
    st'.get t = some { j with code := P.newCode c' j.code, stage := .stored c' f' }) ∨
  (∃ m, st.RetagPreX LTop t j m ∧ st'.get t = some { j with kind := .key m }) ∨
  (st.SharePre t j ∧ st'.get t = some { j with kind := .show }) ∨
  (st.DropPre t j ∧ st'.get t = some { j with keyed := false }) ∨
  (st.DropShowPreX LTop t j ∧ st'.get t = some { j with keyed := false })

/-- The island of `t` keeps its kind, code, promise and content, up to stored ↔ read and the key flag. -/
def KeptAt (st' : St W C) (t : Slot) (j : Isl C) : Prop :=
  ∃ j', st'.get t = some j' ∧ j'.kind = j.kind ∧ j'.code = j.code ∧ j'.prom = j.prom ∧
    (j'.stage = j.stage ∨ ∃ c f, (j.stage = .stored c f ∧ j'.stage = .reading c f) ∨
      (j.stage = .reading c f ∧ j'.stage = .stored c f))

theorem KeptAt.same {st st' : St W C} {t : Slot} {j : Isl C} (hj : st.get t = some j) (h : KeptAt st' t j) :
    SameAt st st' t := by
  obtain ⟨j', hj', -, hc, hp, hst⟩ := h
  exact .inr ⟨j, j', hj, hj', hp, hc, hst⟩

theorem KeptAt.get {st st' : St W C} {t : Slot} {j : Isl C} (hj : st.get t = some j) (h : KeptAt st' t j) :
    ∃ j', st'.get t = some j' ∧ j'.kind = j.kind ∧ j'.keyEnd t = j.keyEnd t ∧ ∀ c f, HS j c f → HS j' c f := by
  have hS := h.same hj
  obtain ⟨j', hj', hk, hc, hp, -⟩ := h
  refine ⟨j', hj', hk, by simp only [Isl.keyEnd, hk, hc, hp], fun c f h => ?_⟩
  obtain ⟨j'', h1, h2, -⟩ := hS.hs hj h
  rw [hj'] at h1; cases h1; exact h2

theorem kept_keyed {st' : St W C} {t : Slot} {j : Isl C} (b : Bool) (h : st'.get t = some { j with keyed := b }) :
    KeptAt st' t j := ⟨_, h, rfl, rfl, rfl, .inl rfl⟩

theorem kept_eq {st' : St W C} {t : Slot} {j : Isl C} (h : st'.get t = some j) : KeptAt st' t j :=
  ⟨_, h, rfl, rfl, rfl, .inl rfl⟩

theorem kept_view {st st' : St W C} {t : Slot} {j : Isl C} {q c₀ : C} {f : Finset (End C)}
    (hp : st.TakePre t j (.view q) c₀ f)
    (h : st'.get t = some { j with stage := (Port.view q).after c₀ f, keyed := (Port.view q).keyedAfter j.keyed }) :
    KeptAt st' t j := ⟨_, h, rfl, rfl, rfl, .inr ⟨c₀, f, .inl ⟨hp.2.2.1, rfl⟩⟩⟩

theorem kept_put {st st' : St W C} {t : Slot} {j : Isl C} {P : Port C} {c₀ c' : C} {f f' : Finset (End C)}
    {L : Slot → C → Prop} (hp : st.PutPreX L t j P c₀ f c' c' f') (ho : j.stage ≠ .opened)
    (h : st'.get t = some { j with code := P.newCode c' j.code, stage := .stored c' f' }) : KeptAt st' t j := by
  obtain ⟨-, hP', -, -, hok⟩ := hp
  rcases hP' with ⟨h1, -⟩ | ⟨hrd, ⟨q, rfl⟩, -⟩
  · exact absurd h1 ho
  · obtain ⟨rfl, rfl⟩ : c' = c₀ ∧ f' = f := hok
    exact ⟨_, h, rfl, rfl, rfl, .inr ⟨c', f', .inr ⟨hrd, rfl⟩⟩⟩

theorem enclosed_ne_opened {st : St W C} (hP : Part st) {s t : Slot} {j : Isl C} (hj : st.get t = some j)
    (hin : st.InFp (j.keyEnd t) s) : j.stage ≠ .opened := by
  have hl : st.Loc (j.keyEnd t) := .inr ⟨s, hin⟩
  unfold Isl.keyEnd at hl
  split at hl
  · obtain ⟨i, hi, -, -, ho⟩ := hP.key_agree _ _ _ _ hl
    rw [hj] at hi; cases hi; exact ho
  · obtain ⟨i, hi, -, -, ho⟩ := hP.show_agree _ _ hl
    rw [hj] at hi; cases hi; exact ho

/-- Every island of a table changes as `AtStep` allows. -/
def TabStep (st st' : St W C) : Prop := ∀ t j, st.get t = some j → AtStep st st' t j

theorem TabStep.enclosed {st st' : St W C} (hs : TabStep st st') (hP : Part st) {s t : Slot} {j : Isl C}
    (hj : st.get t = some j) (hin : st.InFp (j.keyEnd t) s)
    (hd : j.kind = .show ∨ ¬ Islands.IWorld.dead st.w t.atom) : KeptAt st' t j := by
  have hO : j.keyEnd t ∉ st.O := hP.disjO _ _ hin
  rcases hs t j hj with h | ⟨P, c₀, f, hp, -, h⟩ | ⟨P, c₀, f, c', f', hp, h⟩ | ⟨m, hp, -⟩ | ⟨hp, -⟩ |
    ⟨hp, -⟩ | ⟨hp, -⟩
  · exact kept_eq h
  · obtain ⟨hw, -, -, hh⟩ := id hp
    cases P with
    | key => simp [St.Holds, Port.toks] at hh; exact absurd hh.2 hO
    | view q => exact kept_view hp h
    | claim =>
      simp only [St.Holds] at hh; simp only [Port.when] at hw
      rcases hd with hd | hd
      · exact absurd hd hh.1
      · exact absurd hw hd
    | both => simp [St.Holds, Port.toks, Finset.insert_subset_iff] at hh; exact absurd hh.2.1 hO
    | shown => simp [St.Holds, Port.toks] at hh; exact absurd hh.2 hO
  · exact kept_put hp (enclosed_ne_opened hP hj hin) h
  · exact absurd hp.2.1 hO
  · obtain ⟨-, hk, hkO, -⟩ := hp
    exact absurd (by simpa [Isl.keyEnd, hk] using hkO) hO
  · obtain ⟨-, hk, hkO⟩ := hp
    exact absurd (by simpa [Isl.keyEnd, hk] using hkO) hO
  · obtain ⟨-, hk, hkO, -⟩ := hp
    exact absurd (by simpa [Isl.keyEnd, hk] using hkO) hO

theorem TabStep.root {st st' : St W C} (hs : TabStep st st') {t : Slot} {i : Isl C} {c : C}
    {f : Finset (End C)} (hi : st.get t = some i) (hk : i.kind = .show) (hc : HS i c f)
    (hd : ¬ Islands.IWorld.dead st.w t.atom) : KeptAt st' t i := by
  rcases hs t i hi with h | ⟨P, c₀, f₀, hp, hnk, h⟩ | ⟨P, c₀, f₀, c', f', hp, h⟩ | ⟨m, hp, -⟩ |
    ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨-, h⟩
  · exact kept_eq h
  · obtain ⟨hw, -, -, hh⟩ := id hp
    cases P with
    | key => exact absurd ⟨rfl, hk⟩ hnk
    | view q => exact kept_view hp h
    | claim => simp only [St.Holds] at hh; exact absurd hk hh.1
    | both => simp only [St.Holds] at hh; rw [hk] at hh; cases hh.1
    | shown => simp only [Port.when] at hw; exact absurd hw hd
  · exact kept_put hp (by rcases hc with h | h <;> rw [h] <;> nofun) h
  · obtain ⟨-, -, hm⟩ := hp; rw [hk] at hm; exact hm.elim
  · rw [hp.2.1] at hk; cases hk
  · rw [hp.2.1] at hk; cases hk
  · exact kept_keyed _ h

theorem TabStep.claim {st st' : St W C} (hs : TabStep st st') (hP : Part st) {s t : Slot} {p : C}
    (hin : st.InFp (.claim t p) s) (hd : Islands.IWorld.dead st.w t.atom) : SameAt st st' t := by
  have hO : End.claim t p ∉ st.O := hP.disjO _ _ hin
  obtain ⟨j, hj, hjp, -, hjk⟩ := hP.claim_agree t p (.inr ⟨s, hin⟩)
  subst hjp
  rcases hs t j hj with h | ⟨P, c₀, f, hp, -, h⟩ | ⟨P, c₀, f, c', f', hp, h⟩ | ⟨m, hp, h⟩ | ⟨hp, -⟩ |
    ⟨hp, h⟩ | ⟨hp, -⟩
  · exact (kept_eq h).same hj
  · obtain ⟨hw, -, -, hh⟩ := id hp
    cases P with
    | key => simp only [Port.when] at hw; exact absurd hd hw
    | view q => exact (kept_view hp h).same hj
    | claim => simp [St.Holds, Port.toks] at hh; exact absurd hh.2 hO
    | both => simp [St.Holds, Port.toks, Finset.insert_subset_iff] at hh; exact absurd hh.2.2 hO
    | shown => simp only [St.Holds] at hh; exact absurd hh.1 hjk
  · refine (kept_put hp (fun ho => ?_) h).same hj
    exact hP.out_alive t j hj ho hd
  · exact .inr ⟨j, _, hj, h, rfl, rfl, .inl rfl⟩
  · exact absurd hp.2.2.2.1 hO
  · exact (kept_keyed _ h).same hj
  · exact absurd hp.2.1 hjk

/-- The lock, for any step of a table. -/
theorem lock_gen {st st' : St W C} (hP : Part st) (hw : Islands.IWorld.le st.w st'.w) (hs : TabStep st st')
    {t : Slot} {u : Finset Atom} (hl : Locked st t u) (hu : LiveD u st'.w) : SameAt st st' t ∧ Locked st' t u := by
  have hnd : ∀ {v : Finset Atom} {b : Atom}, LiveD v st'.w → b ∈ v → ¬ Islands.IWorld.dead st.w b :=
    fun hv hb => LiveD.of_le hw hv _ hb
  revert hu
  induction hl with
  | @root t i c f hi hk hc =>
    intro hu
    have hK := hs.root hi hk hc (hnd hu (Finset.mem_singleton_self _))
    obtain ⟨i', hi', hk', -, hc'⟩ := hK.get hi
    exact ⟨hK.same hi, .root hi' (hk'.trans hk) (hc' _ _ hc)⟩
  | @key s t i j c f u m _ hi hc hj hk hkf ih =>
    intro hu
    obtain ⟨ihS, ihl⟩ := ih fun b hb => hu b (Finset.mem_insert_of_mem hb)
    obtain ⟨i', hi', hc', -, -⟩ := ihS.hs hi hc
    have hK := hs.enclosed hP hj ⟨i, hi, by rw [hc.fp]; exact hkf⟩ (.inr (hnd hu (Finset.mem_insert_self _ _)))
    obtain ⟨j', hj', hk', he', -⟩ := hK.get hj
    exact ⟨hK.same hj, .key ihl hi' hc' hj' (hk'.trans hk) (by rw [he']; exact hkf)⟩
  | @shown s t i j c f u _ hi hc hj hk hkf ih =>
    intro hu
    obtain ⟨ihS, ihl⟩ := ih hu
    obtain ⟨i', hi', hc', -, -⟩ := ihS.hs hi hc
    have hK := hs.enclosed hP hj ⟨i, hi, by rw [hc.fp]; exact hkf⟩ (.inl hk)
    obtain ⟨j', hj', hk', he', -⟩ := hK.get hj
    exact ⟨hK.same hj, .shown ihl hi' hc' hj' (hk'.trans hk) (by rw [he']; exact hkf)⟩
  | @claim s t i c f u p _ hi hc hp hd ih =>
    intro hu
    obtain ⟨ihS, ihl⟩ := ih hu
    obtain ⟨i', hi', hc', -, -⟩ := ihS.hs hi hc
    exact ⟨hs.claim hP ⟨i, hi, by rw [hc.fp]; exact hp⟩ hd, .claim ihl hi' hc' hp (Islands.IWorld.dead_mono hw hd)⟩

/-- The checkout of a shown island through its key port, and its return, on tables. -/
inductive ShowOutT (st st' : St W C) : Prop
  | take (s : Slot) (i : Isl C) (c : C) (f : Finset (End C)) :
      st.TakePre s i .key c f → i.kind = .show → st' = st.take s i .key c f → ShowOutT st st'
  | put (s : Slot) (i : Isl C) (c₀ : C) (f : Finset (End C)) (c' : C) (f' : Finset (End C)) :
      st.PutPre s i .key c₀ f c' c' f' → i.kind = .show → st' = st.put s i .key c' c' f' → ShowOutT st st'

/-- The interference on tables, guarded through the log `L`. -/
def StepRL (L : Slot → C → Prop) (st st' : St W C) : Prop := StepXL L st st' ∧ ¬ ShowOutT st st'

theorem stepXL_world_le {st st' : St W C} {L : Slot → C → Prop} (hs : StepXL L st st') :
    Islands.IWorld.le st.w st'.w := by
  cases hs with
  | kill A _ => exact Islands.IWorld.le_kill _ _
  | constrain a b hp => exact Islands.IWorld.le_constrain hp
  | _ => exact Islands.IWorld.le_refl _

/-- What a step of the interference does to each island of the table. -/
theorem stepRL_tab [Laws W C] {st st' : St W C} {L L' : Slot → C → Prop} (hs : StepRL L st st')
    (hP : PartLog st L') : TabStep st st' := by
  intro t j hj
  obtain ⟨hs, hn⟩ := hs
  have hnew : ∀ a, t ≠ ⟨a, st.next⟩ := fun a e => by
    have := hP.ids_lt t (by rw [hj]; nofun); rw [e] at this; exact lt_irrefl _ this
  cases hs with
  | lend a c p f _ =>
    left; show (st.lend a c c p f).get t = some j
    rw [St.get_lend]; simp only [hnew a, ↓reduceIte]; exact hj
  | take s i P c f hp =>
    rcases upd_at hp.2.1 rfl hj with h | ⟨rfl, rfl, h⟩
    · exact .inl h
    · refine .inr (.inl ⟨P, c, f, hp, fun ⟨hP, hk⟩ => ?_, h⟩)
      subst hP; exact hn (.take t i c f hp hk rfl)
  | put s i P c₀ f c' f' hp =>
    rcases upd_at hp.1 rfl hj with h | ⟨rfl, rfl, h⟩
    · exact .inl h
    · exact .inr (.inr (.inl ⟨P, c₀, f, c', f', hp.mono fun _ _ _ => trivial, h⟩))
  | retag s i m hp =>
    rcases upd_at hp.1 rfl hj with h | ⟨rfl, rfl, h⟩
    · exact .inl h
    · exact .inr (.inr (.inr (.inl ⟨m, hp.mono fun _ _ _ => trivial, h⟩)))
  | share s i hp =>
    rcases upd_at hp.1 rfl hj with h | ⟨rfl, rfl, h⟩
    · exact .inl h
    · exact .inr (.inr (.inr (.inr (.inl ⟨hp, h⟩))))
  | drop s i hp =>
    rcases upd_at hp.1 rfl hj with h | ⟨rfl, rfl, h⟩
    · exact .inl h
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨hp, h⟩)))))
  | dropShow s i hp =>
    rcases upd_at hp.1 rfl hj with h | ⟨rfl, rfl, h⟩
    · exact .inl h
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨hp.mono fun _ _ _ => trivial, h⟩)))))
  | dropClaim => exact .inl hj
  | addView => exact .inl hj
  | kill => exact .inl hj
  | constrain => exact .inl hj

/-- THE LOCK, on tables. -/
theorem lock_stepTL [Laws W C] {st st' : St W C} {L : Slot → C → Prop} (hI : InvXR st) (hs : StepRL L st st')
    {t : Slot} {u : Finset Atom} (hl : Locked st t u) (hu : LiveD u st'.w) : SameAt st st' t ∧ Locked st' t u :=
  lock_gen hI.inv.part (stepXL_world_le hs.1) (stepRL_tab hs hI.inv.part) hl hu

/-- A certificate: an island, the deadline of its lock, its content and the ends in it. -/
abbrev Cert (C : Type) := Slot × Finset Atom × C × Finset (End C)

theorem HS.of_inPlace {i : Isl C} (h₁ : i.stage ≠ .opened) (h₂ : i.stage ≠ .gone) : ∃ c f, HS i c f := by
  cases hst : i.stage with
  | stored c f => exact ⟨c, f, .inl hst⟩
  | opened => exact absurd hst h₁
  | reading c f => exact ⟨c, f, .inr hst⟩
  | gone => exact absurd hst h₂

end BorrowCheck.BL.Islands2.Seat
