module

public import BorrowCheck.BL.Logic.ModelLdInv

@[expose] public section

/-! The one-step, local preservation lemmas of the lodger's invariants. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.Islands2

open Seat
open Islands (IWorld)
open Islands.IWorld (dead)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] [Liens W C]

/-- What the issues and the log steps ask. -/
def IssuePre (ls : LSt W C) (z : Ct C) : Prop :=
  z.n = ls.ep ∧
  ((z.fl = .root ∧ z.d = {z.t.atom} ∧ ∃ i, ls.st.get z.t = some i ∧ i.kind = .show ∧ HS i z.c z.f) ∨
   (z.fl = .child ∧ ∃ zp e j, ls.Cur zp ∧ e ∈ zp.f ∧ ChildAt ls.st.w zp.d e z.t z.d ∧ ls.st.get z.t = some j ∧
     HS j z.c z.f))

def LogPre (ls : LSt W C) (t : Slot) (c : C) (f : Finset (End C)) : Prop :=
  dead ls.st.w t.atom ∧
  ((∃ z, ls.Cur z ∧ z.t = t ∧ z.c = c ∧ z.f = f) ∨
   (∃ z j c₁, ls.Cur z ∧ End.show t c ∈ z.f ∧ ls.st.get t = some j ∧ HS j c₁ f) ∨
   (∃ p j, ls.st.Loc (.claim t p) ∧ ls.st.get t = some j ∧ HS j c f))

theorem LStep.split {ls ls' : LSt W C} (h : LStep ls ls') :
    (∃ st', StepXL ls.Lg ls.st st' ∧ ls' = ls.withSt st') ∨
    (∃ a c f, ls.st.LendPre a c c f ∧ ls' = ls.withSt (ls.st.lendShow a c f)) ∨
    (∃ s i c f, ls.st.GOutPre s i c f ∧
      ls' = { ls with st := ls.st.take s i .key c f, ep := ls.ep + 1, opn := s :: ls.opn }) ∨
    (∃ s i c' f', ls.st.GInPre ls.Lg s i c' f' ∧
      ls' = { ls with st := ls.st.put s i .key c' c' f', opn := ls.opn.erase s }) ∨
    (ls'.st = ls.st ∧ ls'.ep = ls.ep ∧ ls'.opn = ls.opn ∧
      ((ls'.F = ls.F ∧ ∃ z, ls'.I = insert z ls.I ∧ IssuePre ls z) ∨
       (ls'.I = ls.I ∧ ∃ t c f, ls'.F = insert (t, c, f) ls.F ∧ LogPre ls t c f))) := by
  cases h with
  | lend a c p f hp => exact .inl ⟨_, .lend a c p f hp, rfl⟩
  | lendShow a c f hp => exact .inr (.inl ⟨a, c, f, hp, rfl⟩)
  | take s i P c₀ f hp => exact .inl ⟨_, .take s i P c₀ f hp, rfl⟩
  | put s i P c₀ f c' f' hp => exact .inl ⟨_, .put s i P c₀ f c' f' hp, rfl⟩
  | retag s i m hp => exact .inl ⟨_, .retag s i m hp, rfl⟩
  | drop s i hp => exact .inl ⟨_, .drop s i hp, rfl⟩
  | dropClaim s p hp => exact .inl ⟨_, .dropClaim s p hp, rfl⟩
  | dropShow s i hp => exact .inl ⟨_, .dropShow s i hp, rfl⟩
  | addView s c hp => exact .inl ⟨_, .addView s c hp, rfl⟩
  | kill A hp => exact .inl ⟨_, .kill A hp, rfl⟩
  | constrain a b hp => exact .inl ⟨_, .constrain a b hp, rfl⟩
  | gout s i c f hp => exact .inr (.inr (.inl ⟨s, i, c, f, hp, rfl⟩))
  | gin s i c' f' hp => exact .inr (.inr (.inr (.inl ⟨s, i, c', f', hp, rfl⟩)))
  | issueRoot t i c f hi hk hc =>
    exact .inr (.inr (.inr (.inr ⟨rfl, rfl, rfl, .inl ⟨rfl, _, rfl, rfl, .inl ⟨rfl, rfl, i, hi, hk, hc⟩⟩⟩)))
  | issueChild z e t d j c f hz he hc hj hjc =>
    exact .inr (.inr (.inr (.inr ⟨rfl, rfl, rfl, .inl ⟨rfl, _, rfl, rfl, .inr ⟨rfl, z, e, j, hz, he, hc, hj, hjc⟩⟩⟩)))
  | finFz z hz hd =>
    exact .inr (.inr (.inr (.inr ⟨rfl, rfl, rfl, .inr ⟨rfl, _, _, _, rfl, hd, .inl ⟨z, hz, rfl, rfl, rfl⟩⟩⟩)))
  | finIn z t k j c₁ f hz he hd hj hc =>
    exact .inr (.inr (.inr (.inr ⟨rfl, rfl, rfl, .inr ⟨rfl, _, _, _, rfl, hd, .inr (.inl ⟨z, j, c₁, hz, he, hj, hc⟩)⟩⟩)))
  | finCl t p j c f hl hd hj hc =>
    exact .inr (.inr (.inr (.inr ⟨rfl, rfl, rfl, .inr ⟨rfl, _, _, _, rfl, hd, .inr (.inr ⟨p, j, hl, hj, hc⟩)⟩⟩)))

section Laws

variable [Laws W C]

theorem lendShow_steps {L : Slot → C → Prop} {st : St W C} {a : Atom} {c : C} {f : Finset (End C)}
    (hp : st.LendPre a c c f) :
    StepXL L st (st.lend a c c c f) ∧ StepXL L (st.lend a c c c f) (st.lendShow a c f) := by
  refine ⟨.lend a c c f hp, .share _ _ ⟨?_, rfl, ?_, ?_, rfl⟩⟩
  · rw [St.get_lend, ite_eq_left rfl]; rfl
  · simp [St.lend, St.shownIsl]
  · simp [St.lend, St.shownIsl]

theorem stepRL_of {L : Slot → C → Prop} {st st' : St W C} (hs : StepXL L st st') : StepRL L st st' :=
  ⟨hs, noShowOutT st st'⟩

/-- What a step of a table keeps of an island: its promise, and a shown kind. -/
theorem TabStep.prom {st st' : St W C} (hs : TabStep st st') {t : Slot} {j : Isl C} (hj : st.get t = some j) :
    ∃ j', st'.get t = some j' ∧ j'.prom = j.prom ∧ (j.kind = .show → j'.kind = .show) := by
  rcases hs t j hj with h | ⟨P, c₀, f, -, -, h⟩ | ⟨P, c₀, f, c', f', -, h⟩ | ⟨m, hp, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact ⟨j, h, rfl, id⟩
  · exact ⟨_, h, rfl, id⟩
  · exact ⟨_, h, rfl, id⟩
  · refine ⟨_, h, rfl, fun hk => ?_⟩
    obtain ⟨-, -, hm⟩ := hp; rw [hk] at hm; exact hm.elim
  · exact ⟨_, h, rfl, fun _ => rfl⟩
  · exact ⟨_, h, rfl, id⟩
  · exact ⟨_, h, rfl, id⟩

/-- A step of a table keeps a live shown island shown, not gone, at its code. -/
theorem TabStep.shown {st st' : St W C} (hs : TabStep st st') {t : Slot} {j : Isl C} (hj : st.get t = some j)
    (hk : j.kind = .show) (hg : j.stage ≠ .gone) (ha : ¬ dead st.w t.atom) :
    ∃ j', st'.get t = some j' ∧ j'.kind = .show ∧ j'.stage ≠ .gone ∧ j'.code = j.code := by
  rcases hs t j hj with h | ⟨P, c₀, f, hp, hnk, h⟩ | ⟨P, c₀, f, c', f', hp, h⟩ | ⟨m, hp, -⟩ | ⟨hp, -⟩ | ⟨hp, -⟩ |
    ⟨-, h⟩
  · exact ⟨j, h, hk, hg, rfl⟩
  · obtain ⟨hw, -, -, hh⟩ := hp
    cases P with
    | key => exact absurd ⟨rfl, hk⟩ hnk
    | view q => exact ⟨_, h, hk, by simp [Port.after], rfl⟩
    | claim => simp only [St.Holds] at hh; exact absurd hk hh.1
    | both => simp only [St.Holds] at hh; rw [hk] at hh; cases hh.1
    | shown => simp only [Port.when] at hw; exact absurd hw ha
  · obtain ⟨-, hP', -, -, hok⟩ := hp
    rcases hP' with ⟨-, rfl⟩ | ⟨-, ⟨q, rfl⟩, -⟩
    · simp only [Port.okX, hk] at hok; exact hok.2.elim
    · exact ⟨_, h, hk, by simp, rfl⟩
  · obtain ⟨-, -, hm⟩ := hp; rw [hk] at hm; exact hm.elim
  · rw [hp.2.1] at hk; cases hk
  · rw [hp.2.1] at hk; cases hk
  · exact ⟨_, h, hk, hg, rfl⟩

omit [Codes W C] in
theorem get_take {st : St W C} {s : Slot} {i : Isl C} (P : Port C) (c : C) (f : Finset (End C))
    (hi : st.get s = some i) (t : Slot) :
    (st.take s i P c f).get t =
      if t = s then some { i with stage := P.after c f, keyed := P.keyedAfter i.keyed } else st.get t :=
  St.get_upd hi rfl t

omit [Codes W C] in
theorem get_put {st : St W C} {s : Slot} {i : Isl C} (P : Port C) (c₁ c' : C) (f' : Finset (End C))
    (hi : st.get s = some i) (t : Slot) :
    (st.put s i P c₁ c' f').get t =
      if t = s then some { i with code := P.newCode c' i.code, stage := .stored c₁ f' } else st.get t :=
  St.get_upd hi rfl t

theorem LInv.xr {ls : LSt W C} (hL : LInv ls) : InvXR ls.st := ⟨hL.inv.mono fun _ _ _ => trivial, hL.exactAll⟩

/-- The table of a step, as `TabStep` sees it, from the pre-state; a (lendShow) is two steps. -/
theorem LInv.tab {ls : LSt W C} (hL : LInv ls) {st' : St W C} (hs : StepXL ls.Lg ls.st st') : TabStep ls.st st' :=
  stepRL_tab (stepRL_of hs) hL.inv.part

theorem idx_step {ls ls' : LSt W C} (h : LStep ls ls') (hI : Idx ls) : Idx ls' := by
  rcases h.split with ⟨_, -, rfl⟩ | ⟨a, c, f, -, rfl⟩ | ⟨s, i, c, f, -, rfl⟩ | ⟨s, i, c', f', -, rfl⟩ |
    ⟨-, he, -, ⟨-, z, hI', hz⟩ | ⟨hI', -⟩⟩
  · exact hI
  · exact hI
  · exact fun z hz => Nat.le_succ_of_le (hI z hz)
  · exact hI
  · intro z' hz'
    rw [hI'] at hz'
    rcases hz' with rfl | hz'
    · rw [he]; exact hz.1.le
    · rw [he]; exact hI z' hz'
  · intro z' hz'; rw [hI'] at hz'; rw [he]; exact hI z' hz'

theorem issTab_step {ls ls' : LSt W C} (hL : LInv ls) (h : LStep ls ls') : IssTab ls' := by
  have hT := hL.issTab
  rcases h.split with ⟨st', hs, rfl⟩ | ⟨a, c, f, hp, rfl⟩ | ⟨s, i, c, f, hp, rfl⟩ | ⟨s, i, c', f', hp, rfl⟩ |
    ⟨hst, -, -, ⟨-, z, hI', hz⟩ | ⟨hI', -⟩⟩
  · intro z hz
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hT z hz)
    obtain ⟨j', hj', -⟩ := TabStep.prom (hL.tab hs) hj
    show st'.get z.t ≠ none; rw [hj']; nofun
  · intro z hz
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hT z hz)
    obtain ⟨h1, h2⟩ := lendShow_steps (L := ls.Lg) hp
    obtain ⟨j₁, hj₁, -⟩ := TabStep.prom (hL.tab h1) hj
    have hP₁ : PartLog (ls.st.lend a c c c f) ls.Lg := (lend_inv hL.inv hp).part
    obtain ⟨j₂, hj₂, -⟩ := TabStep.prom (stepRL_tab (stepRL_of h2) hP₁) hj₁
    show (ls.st.lendShow a c f).get z.t ≠ none; rw [hj₂]; nofun
  · intro z hz
    show (ls.st.take s i .key c f).get z.t ≠ none
    rw [get_take _ _ _ hp.2.1]; split
    · nofun
    · exact hT z hz
  · intro z hz
    show (ls.st.put s i .key c' c' f').get z.t ≠ none
    rw [get_put _ _ _ _ hp.1]; split
    · nofun
    · exact hT z hz
  · intro z' hz'
    rw [hI'] at hz'
    rw [hst]
    rcases hz' with rfl | hz'
    · rcases hz.2 with ⟨-, -, i, hi, -⟩ | ⟨-, -, -, j, -, -, -, hj, -⟩
      · rw [hi]; nofun
      · rw [hj]; nofun
    · exact hT z' hz'
  · intro z' hz'; rw [hI'] at hz'; rw [hst]; exact hT z' hz'

/-- `lock_gin`, by the frame: a put at an opened shown island changes no island on a `Locked` derivation. -/
theorem locked_frame {st st' : St W C} (hP : Part st) {s : Slot} {i : Isl C} (hi : st.get s = some i)
    (hk : i.kind = .show) (ho : i.stage = .opened) (hw : st'.w = st.w)
    (hg : ∀ x, x ≠ s → st'.get x = st.get x) {t : Slot} {u : Finset Atom} (hl : Locked st t u) :
    t ≠ s ∧ Locked st' t u := by
  have hHS : ∀ {x j c f}, st.get x = some j → HS j c f → x ≠ s := fun hj hc e => by
    subst e; rw [hi] at hj; cases hj; rcases hc with h | h <;> rw [ho] at h <;> cases h
  induction hl with
  | @root t j c f hj hk' hc =>
    have hne := hHS hj hc
    exact ⟨hne, .root (by rw [hg _ hne]; exact hj) hk' hc⟩
  | @key s₁ t j₁ j c f u m _ hj₁ hc hj hk' hkf ih =>
    have hne : t ≠ s := fun e => by subst e; rw [hi] at hj; cases hj; rw [hk] at hk'; cases hk'
    exact ⟨hne, .key ih.2 (by rw [hg _ ih.1]; exact hj₁) hc (by rw [hg _ hne]; exact hj) hk' hkf⟩
  | @shown s₁ t j₁ j c f u _ hj₁ hc hj hk' hkf ih =>
    have hne : t ≠ s := fun e => by
      subst e
      exact enclosed_ne_opened hP hj ⟨j₁, hj₁, by rw [hc.fp]; exact hkf⟩ (by rw [hi] at hj; cases hj; exact ho)
    exact ⟨hne, .shown ih.2 (by rw [hg _ ih.1]; exact hj₁) hc (by rw [hg _ hne]; exact hj) hk' hkf⟩
  | @claim s₁ t j₁ c f u p _ hj₁ hc hp hd ih =>
    have hne : t ≠ s := fun e => by subst e; exact hP.out_alive _ i hi ho hd
    exact ⟨hne, .claim ih.2 (by rw [hg _ ih.1]; exact hj₁) hc hp (by rw [hw]; exact hd)⟩

theorem z1_base {st st' : St W C} {L : Slot → C → Prop} (hX : InvXR st) (hs : StepXL L st st') {I : Set (Ct C)}
    {n : Nat} (h : ∀ z ∈ I, z.n = n → LiveD z.d st.w → ∃ i, st.get z.t = some i ∧ HS i z.c z.f ∧ Locked st z.t z.d) :
    ∀ z ∈ I, z.n = n → LiveD z.d st'.w → ∃ i, st'.get z.t = some i ∧ HS i z.c z.f ∧ Locked st' z.t z.d := by
  intro z hz hn hd
  obtain ⟨i, hi, hc, hl⟩ := h z hz hn (LiveD.of_le (stepXL_world_le hs) hd)
  obtain ⟨hS, hl'⟩ := lock_stepTL hX (stepRL_of hs) hl hd
  obtain ⟨i', hi', hc', -⟩ := hS.hs hi hc
  exact ⟨i', hi', hc', hl'⟩

theorem z1_step {ls ls' : LSt W C} (hL : LInv ls) (h : LStep ls ls') : Z1 ls' := by
  have hZ := hL.z1
  rcases h.split with ⟨st', hs, rfl⟩ | ⟨a, c, f, hp, rfl⟩ | ⟨s, i, c, f, hp, rfl⟩ | ⟨s, i, c', f', hp, rfl⟩ |
    ⟨hst, he, -, ⟨-, z, hI', hz⟩ | ⟨hI', -⟩⟩
  · exact z1_base hL.xr hs hZ
  · obtain ⟨h1, h2⟩ := lendShow_steps (L := ls.Lg) hp
    exact z1_base (hL.xr.lend hp) h2 (z1_base hL.xr h1 hZ)
  · intro z hz hn
    have := hL.idx z hz
    simp only at hn this; omega
  · intro z hz hn hd
    obtain ⟨j, hj, hc, hl⟩ := hZ z hz hn hd
    obtain ⟨hi, ho, -, -, hk, -⟩ := hp
    have hg : ∀ x, x ≠ s → (ls.st.put s i .key c' c' f').get x = ls.st.get x := fun x hx => by
      rw [get_put _ _ _ _ hi]; simp [hx]
    obtain ⟨hne, hl'⟩ := locked_frame (st' := ls.st.put s i .key c' c' f') hL.xr.inv.part hi hk ho rfl hg hl
    exact ⟨j, by rw [hg _ hne]; exact hj, hc, hl'⟩
  · intro z' hz' hn hd
    rw [hI'] at hz'; rw [hst] at hd ⊢; rw [he] at hn
    rcases hz' with rfl | hz'
    · rcases hz.2 with ⟨-, hd', i, hi, hk, hc⟩ | ⟨-, zp, e, j, hzp, hep, hch, hj, hjc⟩
      · rw [hd']; exact ⟨i, hi, hc, .root hi hk hc⟩
      · obtain ⟨i, hi, hc, hl⟩ := hZ zp hzp.1 hzp.2.1 hzp.2.2
        have hin : ls.st.InFp e zp.t := ⟨i, hi, by rw [hc.fp]; exact hep⟩
        refine ⟨j, hj, hjc, ?_⟩
        rcases e with ⟨t', m, k, p⟩ | ⟨t', k⟩ | ⟨t', p⟩ | t'
        · obtain ⟨rfl, hd', -⟩ := hch
          obtain ⟨j', hj', -, hke, -⟩ := hL.inv.part.key_agree _ m k p (.inr ⟨_, hin⟩)
          rw [hj] at hj'; cases hj'
          have hjk : j.kind = .key m := by
            unfold Isl.keyEnd at hke; split at hke <;> cases hke; assumption
          rw [hd']; exact .key hl hi hc hj hjk (by rw [hke]; exact hep)
        · obtain ⟨rfl, hd'⟩ := hch
          obtain ⟨j', hj', -, hke, -⟩ := hL.inv.part.show_agree _ k (.inr ⟨_, hin⟩)
          rw [hj] at hj'; cases hj'
          have hjk : j.kind = .show := by
            unfold Isl.keyEnd at hke; split at hke <;> cases hke; assumption
          rw [hd']; exact .shown hl hi hc hj hjk (by rw [hke]; exact hep)
        · obtain ⟨rfl, hd', hdd⟩ := hch
          rw [hd']; exact .claim hl hi hc hep hdd
        · exact hch.elim
    · exact hZ z' hz' hn hd
  · intro z' hz' hn hd
    rw [hI'] at hz'; rw [hst] at hd ⊢; rw [he] at hn
    exact hZ z' hz' hn hd

theorem InvFinD.issue {st : St W C} {F : Set (Slot × C × Finset (End C))} (h : InvFinD st F) {t : Slot} {i : Isl C}
    {c : C} {f : Finset (End C)} (hi : st.get t = some i) (hd : dead st.w t.atom) (hc : HS i c f) :
    InvFinD st (insert (t, c, f) F) := by
  have hag : ∀ {c' f'}, (t, c', f') ∈ F → c' = c ∧ f' = f := fun hm => by
    obtain ⟨j, hj, hg | ⟨-, hc'⟩⟩ := h.2 _ _ _ hm <;> rw [hi] at hj <;> cases hj
    · exact absurd hg hc.ne_gone
    · exact hc.unique hc'
  refine ⟨fun t₁ c₁ f₁ c₂ f₂ h₁ h₂ => ?_, fun t₁ c₁ f₁ hm => ?_⟩
  · rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · cases h₁; cases h₂; exact ⟨rfl, rfl⟩
    · cases h₁; exact hag h₂
    · cases h₂; obtain ⟨rfl, rfl⟩ := hag h₁; exact ⟨rfl, rfl⟩
    · exact h.1 _ _ _ _ _ h₁ h₂
  · rcases hm with hm | hm
    · cases hm; exact ⟨i, hi, .inr ⟨hd, hc⟩⟩
    · exact h.2 _ _ _ hm

theorem InvFinD.fun {st : St W C} {F : Set (Slot × C × Finset (End C))} (h : InvFinD st F) :
    ∀ t c₁ c₂, LJ F t c₁ → LJ F t c₂ → c₁ = c₂ :=
  fun _ _ _ ⟨_, h₁⟩ ⟨_, h₂⟩ => (h.1 _ _ _ _ _ h₁ h₂).1.symm

theorem invFinD_base {st st' : St W C} {L : Slot → C → Prop} (hX : InvXR st) (hs : StepXL L st st')
    {F : Set (Slot × C × Finset (End C))} (h : InvFinD st F) : InvFinD st' F := by
  refine ⟨h.1, fun t c f hm => ?_⟩
  obtain ⟨i, hi, hg | ⟨hd, hc⟩⟩ := h.2 t c f hm
  · obtain ⟨i', hi', hg'⟩ := gone_step hX hs hi hg
    exact ⟨i', hi', .inl hg'⟩
  · obtain ⟨i', hi', -, -, hg' | ⟨-, hc'⟩⟩ := final_step hX hs hi hc (.inr hd)
    · exact ⟨i', hi', .inl hg'⟩
    · exact ⟨i', hi', .inr ⟨IWorld.dead_mono (stepXL_world_le hs) hd, hc'⟩⟩

/-- The show end of a current certificate names a shown island of that code. -/
theorem LInv.cur_show {ls : LSt W C} (hL : LInv ls) {z : Ct C} (hz : ls.Cur z) {t : Slot} {k : C}
    (he : End.show t k ∈ z.f) : ∃ j, ls.st.get t = some j ∧ j.kind = .show ∧ j.code = k := by
  obtain ⟨i, hi, hc, -⟩ := hL.z1 z hz.1 hz.2.1 hz.2.2
  obtain ⟨j, hj, -, hke, -⟩ := hL.inv.part.show_agree t k (.inr ⟨z.t, i, hi, by rw [hc.fp]; exact he⟩)
  refine ⟨j, hj, ?_⟩
  unfold Isl.keyEnd at hke; split at hke <;> cases hke; exact ⟨‹_›, rfl⟩

theorem log_step {ls ls' : LSt W C} (hL : LInv ls) (h : LStep ls ls') : InvFinD ls'.st ls'.F := by
  have hF := hL.log
  rcases h.split with ⟨st', hs, rfl⟩ | ⟨a, c, f, hp, rfl⟩ | ⟨s, i, c, f, hp, rfl⟩ | ⟨s, i, c', f', hp, rfl⟩ |
    ⟨hst, -, -, ⟨hF', -⟩ | ⟨-, t, c, f, hF', hd, hpre⟩⟩
  · exact invFinD_base hL.xr hs hF
  · obtain ⟨h1, h2⟩ := lendShow_steps (L := ls.Lg) hp
    exact invFinD_base (hL.xr.lend hp) h2 (invFinD_base hL.xr h1 hF)
  · refine ⟨hF.1, fun t c₁ f₁ hm => ?_⟩
    obtain ⟨j, hj, hj'⟩ := hF.2 t c₁ f₁ hm
    show ∃ j₀, (ls.st.take s i .key c f).get t = some j₀ ∧ _
    rw [get_take _ _ _ hp.2.1]
    by_cases ht : t = s
    · subst ht; rw [hp.2.1] at hj; cases hj
      rcases hj' with hg | ⟨hd, -⟩
      · rw [hp.2.2.1] at hg; cases hg
      · exact absurd hd hp.1
    · rw [ite_eq_right ht]; exact ⟨j, hj, hj'⟩
  · refine ⟨hF.1, fun t c₁ f₁ hm => ?_⟩
    obtain ⟨j, hj, hj'⟩ := hF.2 t c₁ f₁ hm
    show ∃ j₀, (ls.st.put s i .key c' c' f').get t = some j₀ ∧ _
    rw [get_put _ _ _ _ hp.1]
    by_cases ht : t = s
    · subst ht; rw [hp.1] at hj; cases hj
      rcases hj' with hg | ⟨-, hc⟩
      · rw [hp.2.1] at hg; cases hg
      · rcases hc with h | h <;> rw [hp.2.1] at h <;> cases h
    · rw [ite_eq_right ht]; exact ⟨j, hj, hj'⟩
  · rw [hF', hst]; exact hF
  · rw [hF', hst]
    rcases hpre with ⟨z, hz, rfl, rfl, rfl⟩ | ⟨z, j, c₁, hz, he, hj, hc⟩ | ⟨p, j, -, hj, hc⟩
    · obtain ⟨i, hi, hc, -⟩ := hL.z1 z hz.1 hz.2.1 hz.2.2
      exact hF.issue hi hd hc
    · obtain ⟨j', hj', -, hcode⟩ := hL.cur_show hz he
      rw [hj] at hj'; cases hj'
      have : c₁ = c := (hL.exactAll t j c₁ f hj hc).trans hcode
      subst this
      exact hF.issue hj hd hc
    · exact hF.issue hj hd hc

theorem finSat_base {st st' : St W C} {L : Slot → C → Prop} (hP : PartLog st L) (hs : StepXL L st st')
    {F : Set (Slot × C × Finset (End C))} (hN : ∀ t c f, (t, c, f) ∈ F → ∃ i, st.get t = some i)
    (h : FinSat st F) : FinSat st' F ∧ ∀ t c f, (t, c, f) ∈ F → ∃ i, st'.get t = some i := by
  have hT := stepRL_tab (stepRL_of hs) hP
  have hw := stepXL_world_le hs
  refine ⟨fun t c f hm i' hi' hk' => ?_, fun t c f hm => ?_⟩
  · obtain ⟨i, hi⟩ := hN t c f hm
    obtain ⟨j', hj', hp, hsh⟩ := TabStep.prom hT hi
    rw [hi'] at hj'; cases hj'
    rw [hp]
    exact (h t c f hm i hi fun hk => hk' (hsh hk)).mono (fun _ _ h => h) (fun _ h => IWorld.dead_mono hw h) hw
  · obtain ⟨i, hi⟩ := hN t c f hm
    obtain ⟨j', hj', -⟩ := TabStep.prom hT hi
    exact ⟨j', hj'⟩

theorem finSat_step {ls ls' : LSt W C} (hL : LInv ls) (h : LStep ls ls') : FinSat ls'.st ls'.F := by
  have hS := hL.finSat
  have hN : ∀ t c f, (t, c, f) ∈ ls.F → ∃ i, ls.st.get t = some i := fun t c f hm => by
    obtain ⟨i, hi, -⟩ := hL.log.2 t c f hm; exact ⟨i, hi⟩
  rcases h.split with ⟨st', hs, rfl⟩ | ⟨a, c, f, hp, rfl⟩ | ⟨s, i, c, f, hp, rfl⟩ | ⟨s, i, c', f', hp, rfl⟩ |
    ⟨hst, -, -, ⟨hF', -⟩ | ⟨-, t, c, f, hF', hd, hpre⟩⟩
  · exact (finSat_base hL.inv.part hs hN hS).1
  · obtain ⟨h1, h2⟩ := lendShow_steps (L := ls.Lg) hp
    obtain ⟨hS₁, hN₁⟩ := finSat_base hL.inv.part h1 hN hS
    exact (finSat_base (lend_inv hL.inv hp).part h2 hN₁ hS₁).1
  · intro t c₁ f₁ hm i' hi' hk'
    change (ls.st.take s i .key c f).get t = some i' at hi'
    rw [get_take _ _ _ hp.2.1] at hi'
    by_cases ht : t = s
    · subst ht; rw [ite_eq_left rfl] at hi'; cases hi'
      exact hS t c₁ f₁ hm i hp.2.1 hk'
    · rw [ite_eq_right ht] at hi'; exact hS t c₁ f₁ hm i' hi' hk'
  · intro t c₁ f₁ hm i' hi' hk'
    change (ls.st.put s i .key c' c' f').get t = some i' at hi'
    rw [get_put _ _ _ _ hp.1] at hi'
    by_cases ht : t = s
    · subst ht; rw [ite_eq_left rfl] at hi'; cases hi'
      exact hS t c₁ f₁ hm i hp.1 hk'
    · rw [ite_eq_right ht] at hi'; exact hS t c₁ f₁ hm i' hi' hk'
  · rw [hF', hst]; exact hS
  · rw [hF', hst]
    have hsub : ls.F ⊆ insert (t, c, f) ls.F := Set.subset_insert _ _
    intro t₁ c₁ f₁ hm i' hi' hk'
    rcases hm with hm | hm
    · cases hm
      rcases hpre with ⟨z, hz, rfl, rfl, rfl⟩ | ⟨z, j, c₂, hz, he, hj, hc⟩ | ⟨p, j, -, hj, hc⟩
      · obtain ⟨i, hi, hc, -⟩ := hL.z1 z hz.1 hz.2.1 hz.2.2
        rw [hi] at hi'; cases hi'
        exact (deadSat hL.inv hL.exactAll hi hc hd hk').mono (LJ.mono hsub) (fun _ h => h) (IWorld.le_refl _)
      · obtain ⟨j', hj', hk, -⟩ := hL.cur_show hz he
        rw [hi'] at hj'; cases hj'; exact absurd hk hk'
      · rw [hj] at hi'; cases hi'
        exact (deadSat hL.inv hL.exactAll hj hc hd hk').mono (LJ.mono hsub) (fun _ h => h) (IWorld.le_refl _)
    · exact (hS t₁ c₁ f₁ hm i' hi' hk').mono (LJ.mono hsub) (fun _ h => h) (IWorld.le_refl _)

theorem root_base [LienLaws W C] {st st' : St W C} {L : Slot → C → Prop} (hP : PartLog st L) (hs : StepXL L st st')
    {I : Set (Ct C)} {Lg : Slot → C → Prop}
    (h : ∀ z ∈ I, z.fl = .root → ¬ dead st.w z.t.atom → ∃ i, st.get z.t = some i ∧ i.kind = .show ∧
      i.stage ≠ .gone ∧ Liens.same (W := W) Lg (dead st.w) i.code z.c) :
    ∀ z ∈ I, z.fl = .root → ¬ dead st'.w z.t.atom → ∃ i, st'.get z.t = some i ∧ i.kind = .show ∧
      i.stage ≠ .gone ∧ Liens.same (W := W) Lg (dead st'.w) i.code z.c := by
  have hw := stepXL_world_le hs
  intro z hz hr ha
  have ha₀ : ¬ dead st.w z.t.atom := fun hd => ha (IWorld.dead_mono hw hd)
  obtain ⟨i, hi, hk, hg, hsm⟩ := h z hz hr ha₀
  obtain ⟨j, hj, hk', hg', hc⟩ := TabStep.shown (stepRL_tab (stepRL_of hs) hP) hi hk hg ha₀
  exact ⟨j, hj, hk', hg', by
    rw [hc]; exact LienLaws.same_mono (fun _ _ h => h) (fun _ h => IWorld.dead_mono hw h) hsm⟩

theorem root_step [LienLaws W C] {ls ls' : LSt W C} (hL : LInv ls) (h : LStep ls ls') : InvRoot ls' := by
  have hR := hL.root
  rcases h.split with ⟨st', hs, rfl⟩ | ⟨a, c, f, hp, rfl⟩ | ⟨s, i, c, f, hp, rfl⟩ | ⟨s, i, c', f', hp, rfl⟩ |
    ⟨hst, -, -, ⟨hF', z, hI', hz⟩ | ⟨hI', t, c, f, hF', -, -⟩⟩
  · exact root_base hL.inv.part hs hR
  · obtain ⟨h1, h2⟩ := lendShow_steps (L := ls.Lg) hp
    exact root_base (lend_inv hL.inv hp).part h2 (root_base hL.inv.part h1 hR)
  · intro z hz hr ha
    obtain ⟨j, hj, hk, hg, hsm⟩ := hR z hz hr ha
    show ∃ j₀, (ls.st.take s i .key c f).get z.t = some j₀ ∧ _
    rw [get_take _ _ _ hp.2.1]
    by_cases ht : z.t = s
    · rw [ite_eq_left ht]; rw [ht, hp.2.1] at hj; cases hj
      exact ⟨_, rfl, hk, by simp [Port.after], hsm⟩
    · rw [ite_eq_right ht]; exact ⟨j, hj, hk, hg, hsm⟩
  · intro z hz hr ha
    obtain ⟨j, hj, hk, hg, hsm⟩ := hR z hz hr ha
    show ∃ j₀, (ls.st.put s i .key c' c' f').get z.t = some j₀ ∧ _
    rw [get_put _ _ _ _ hp.1]
    by_cases ht : z.t = s
    · rw [ite_eq_left ht]; rw [ht, hp.1] at hj; cases hj
      refine ⟨_, rfl, hk, by simp, ?_⟩
      exact LienLaws.same_trans hL.log.fun (LienLaws.same_symm hp.2.2.2.2.2) hsm
    · rw [ite_eq_right ht]; exact ⟨j, hj, hk, hg, hsm⟩
  · intro z' hz' hr ha
    rw [hI'] at hz'
    have hL' : ls'.Lg = ls.Lg := by simp only [LSt.Lg, hF']
    rw [hL', hst] at *
    rcases hz' with rfl | hz'
    · rcases hz.2 with ⟨-, -, i, hi, hk, hc⟩ | ⟨hc, -⟩
      · refine ⟨i, hi, hk, hc.ne_gone, ?_⟩
        have : z'.c = i.code := hL.exactAll _ i _ _ hi hc
        rw [this]; exact LienLaws.same_refl _ _ _
      · rw [hc] at hr; cases hr
    · exact hR z' hz' hr ha
  · intro z' hz' hr ha
    rw [hI'] at hz'; rw [hst] at *
    obtain ⟨j, hj, hk, hg, hsm⟩ := hR z' hz' hr ha
    refine ⟨j, hj, hk, hg, ?_⟩
    show Liens.same (W := W) (LJ ls'.F) _ _ _
    rw [hF']
    exact LienLaws.same_mono (LJ.mono (Set.subset_insert _ _)) (fun _ h => h) hsm

/-- (RES-C), from (CL-PROM) and (FIN-SAT). -/
theorem LInv.resC [LienLaws W C] {ls : LSt W C} (hL : LInv ls) : ResCI ls := by
  intro c R hc hu
  refine LienLaws.resC (S := KindCode ls) (fun c hc t P hcl c' ⟨f, hf⟩ _ => ?_) hc hu
  obtain ⟨i, hi, hp, hk⟩ := hL.clProm c hc t P hcl
  refine ⟨.inr (.inl ⟨t, f, hf⟩), ?_⟩
  rw [← hp]; exact hL.finSat t c' f hf i hi hk

theorem ClOK.frame {st st' : St W C} (hg : ∀ t i, st.get t = some i → ∃ i', st'.get t = some i' ∧
      i'.prom = i.prom ∧ i'.kind = i.kind) {c : C} (h : ClOK st c) : ClOK st' c := by
  intro t P hcl
  obtain ⟨i, hi, hp, hk⟩ := h t P hcl
  obtain ⟨i', hi', hp', hk'⟩ := hg t i hi
  exact ⟨i', hi', hp'.trans hp, by rw [hk']; exact hk⟩

/-- (CL-PROM) across a step that leaves the table as it is (`kill`, `constrain`, `addView`, `dropClaim`). -/
theorem clProm_frame {ls ls' : LSt W C} (hg : ∀ t, ls'.st.get t = ls.st.get t) (hI : ls'.I = ls.I)
    (hF : ls'.F = ls.F) (h : ClProm ls) : ClProm ls' := by
  intro c hc
  refine ClOK.frame (fun t i hi => ⟨i, by rw [hg]; exact hi, rfl, rfl⟩) (h c ?_)
  rcases hc with ⟨s, i, hi, hc⟩ | ⟨t, f, hm⟩ | ⟨z, hz, hr, hzc⟩
  · exact .inl ⟨s, i, by rw [← hg]; exact hi, hc⟩
  · exact .inr (.inl ⟨t, f, by rw [← hF]; exact hm⟩)
  · exact .inr (.inr ⟨z, by rw [← hI]; exact hz, hr, hzc⟩)

theorem clProm_kill {ls : LSt W C} (A : Finset Atom) (h : ClProm ls) : ClProm (ls.withSt (ls.st.kill A)) :=
  clProm_frame (fun _ => rfl) rfl rfl h

theorem clProm_constrain {ls : LSt W C} (a b : Atom) (h : ClProm ls) :
    ClProm (ls.withSt (ls.st.constrain a b)) := clProm_frame (fun _ => rfl) rfl rfl h

theorem clProm_addView {ls : LSt W C} (s : Slot) (c : C) (h : ClProm ls) :
    ClProm (ls.withSt (ls.st.addView s c)) := clProm_frame (fun _ => rfl) rfl rfl h

theorem clProm_dropClaim {ls : LSt W C} (s : Slot) (p : C) (h : ClProm ls) :
    ClProm (ls.withSt (ls.st.dropClaim s p)) := clProm_frame (fun _ => rfl) rfl rfl h

/-- (CL-PROM) across (G-out), the issues and the log steps. -/
theorem clProm_gout {ls : LSt W C} (hL : LInv ls) {s : Slot} {i : Isl C} {c : C} {f : Finset (End C)}
    (hp : ls.st.GOutPre s i c f) :
    ClProm { ls with st := ls.st.take s i .key c f, ep := ls.ep + 1, opn := s :: ls.opn } := by
  have hg : ∀ t, (ls.st.take s i .key c f).get t =
      if t = s then some { i with stage := (Port.key : Port C).after c f, keyed := (Port.key : Port C).keyedAfter i.keyed }
      else ls.st.get t := get_take _ _ _ hp.2.1
  intro c₀ hc
  refine ClOK.frame (st := ls.st) (fun t j hj => ?_) (hL.clProm c₀ ?_)
  · rw [hg]
    by_cases ht : t = s
    · rw [ite_eq_left ht]; rw [ht, hp.2.1] at hj; cases hj; exact ⟨_, rfl, rfl, rfl⟩
    · rw [ite_eq_right ht]; exact ⟨j, hj, rfl, rfl⟩
  · rcases hc with ⟨t, j, hj, hc⟩ | hc | hc
    · change (ls.st.take s i .key c f).get t = some j at hj
      rw [hg] at hj
      by_cases ht : t = s
      · rw [ite_eq_left ht] at hj; cases hj
        rcases hc with rfl | ⟨f₁, hc⟩
        · exact .inl ⟨t, i, by rw [ht]; exact hp.2.1, .inl rfl⟩
        · rcases hc with h | h <;> simp [Port.after] at h
      · rw [ite_eq_right ht] at hj; exact .inl ⟨t, j, hj, hc⟩
    · exact .inr (.inl hc)
    · exact .inr (.inr hc)

theorem clProm_ghost {ls ls' : LSt W C} (hL : LInv ls) (hst : ls'.st = ls.st)
    (h : (ls'.F = ls.F ∧ ∃ z, ls'.I = insert z ls.I ∧ IssuePre ls z) ∨
      (ls'.I = ls.I ∧ ∃ t c f, ls'.F = insert (t, c, f) ls.F ∧ LogPre ls t c f)) : ClProm ls' := by
  intro c hc
  rw [hst]
  refine hL.clProm c ?_
  rcases h with ⟨hF, z, hI, hz⟩ | ⟨hI, t, c₁, f₁, hF, -, hpre⟩
  · rcases hc with ⟨s, i, hi, hc⟩ | ⟨t, f, hm⟩ | ⟨z', hz', hr, hzc⟩
    · rw [hst] at hi; exact .inl ⟨s, i, hi, hc⟩
    · rw [hF] at hm; exact .inr (.inl ⟨t, f, hm⟩)
    · rw [hI] at hz'
      rcases hz' with rfl | hz'
      · rcases hz.2 with ⟨-, -, i, hi, -, hc⟩ | ⟨hc, -⟩
        · exact .inl ⟨z'.t, i, hi, .inr ⟨z'.f, by rw [← hzc]; exact hc⟩⟩
        · rw [hc] at hr; cases hr
      · exact .inr (.inr ⟨z', hz', hr, hzc⟩)
  · rcases hc with ⟨s, i, hi, hc⟩ | ⟨t', f, hm⟩ | ⟨z', hz', hr, hzc⟩
    · rw [hst] at hi; exact .inl ⟨s, i, hi, hc⟩
    · rw [hF] at hm
      rcases hm with hm | hm
      · cases hm
        rcases hpre with ⟨z, hz, rfl, rfl, rfl⟩ | ⟨z, j, c₂, hz, he, hj, hc⟩ | ⟨p, j, -, hj, hc⟩
        · obtain ⟨i, hi, hc, -⟩ := hL.z1 z hz.1 hz.2.1 hz.2.2
          exact .inl ⟨z.t, i, hi, .inr ⟨z.f, hc⟩⟩
        · obtain ⟨j', hj', -, hcode⟩ := hL.cur_show hz he
          exact .inl ⟨_, j', hj', .inl hcode.symm⟩
        · exact .inl ⟨_, j, hj, .inr ⟨_, hc⟩⟩
      · exact .inr (.inl ⟨t', f, hm⟩)
    · rw [hI] at hz'; exact .inr (.inr ⟨z', hz', hr, hzc⟩)

/-- (CAP) across (G-out), (G-in), the issues and the log steps. -/
theorem cap_gout {ls : LSt W C} (hL : LInv ls) {s : Slot} {i : Isl C} {c : C} {f : Finset (End C)}
    (hp : ls.st.GOutPre s i c f) :
    Cap { ls with st := ls.st.take s i .key c f, ep := ls.ep + 1, opn := s :: ls.opn } := by
  obtain ⟨hnd, hiff⟩ := hL.cap
  have hns : s ∉ ls.opn := fun hm => by
    obtain ⟨j, hj, -, ho⟩ := (hiff s).1 hm
    rw [hp.2.1] at hj; cases hj; rw [hp.2.2.1] at ho; cases ho
  refine ⟨List.nodup_cons.2 ⟨hns, hnd⟩, fun x => ?_⟩
  show x ∈ s :: ls.opn ↔ ∃ j, (ls.st.take s i .key c f).get x = some j ∧ _
  rw [get_take _ _ _ hp.2.1, List.mem_cons]
  by_cases hx : x = s
  · rw [ite_eq_left hx]
    exact ⟨fun _ => ⟨_, rfl, hp.2.2.2.2.1, rfl⟩, fun _ => .inl hx⟩
  · rw [ite_eq_right hx]; simp only [hx, false_or]; exact hiff x

theorem cap_gin {ls : LSt W C} (hL : LInv ls) {s : Slot} {i : Isl C} {c' : C} {f' : Finset (End C)}
    (hp : ls.st.GInPre ls.Lg s i c' f') :
    Cap { ls with st := ls.st.put s i .key c' c' f', opn := ls.opn.erase s } := by
  obtain ⟨hnd, hiff⟩ := hL.cap
  refine ⟨hnd.erase s, fun x => ?_⟩
  show x ∈ ls.opn.erase s ↔ ∃ j, (ls.st.put s i .key c' c' f').get x = some j ∧ _
  rw [get_put _ _ _ _ hp.1, hnd.mem_erase_iff]
  by_cases hx : x = s
  · rw [ite_eq_left hx]
    exact ⟨fun h => absurd hx h.1, fun ⟨j, hj, _, ho⟩ => by cases hj; simp at ho⟩
  · rw [ite_eq_right hx]; simp only [ne_eq, hx, not_false_eq_true, true_and]; exact hiff x

theorem cap_ghost {ls ls' : LSt W C} (hst : ls'.st = ls.st) (ho : ls'.opn = ls.opn) (h : Cap ls) : Cap ls' := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨ho ▸ h1, fun x => by rw [ho, hst]; exact h2 x⟩

/-- (CL-PROM) across a step that rewrites one island without a new code. -/
theorem clProm_set {ls ls' : LSt W C} {s : Slot} {i i' : Isl C} (hi : ls.st.get s = some i)
    (htab : ls'.st.tab = (ls.st.set s i').tab) (hI : ls'.I = ls.I) (hF : ls'.F = ls.F)
    (hp : i'.prom = i.prom) (hk : i.kind ≠ .show → i'.kind ≠ .show) (hc : i'.code = i.code)
    (hs : ∀ c f, HS i' c f → HS i c f) (h : ClProm ls) : ClProm ls' := by
  have hg := St.get_upd hi htab
  intro c hcode t P hcl
  have hK : KindCode ls c := by
    rcases hcode with ⟨t₁, j, hj, hj'⟩ | ⟨t₁, f, hm⟩ | ⟨z, hz, hr, hzc⟩
    · rw [hg] at hj
      by_cases ht : t₁ = s
      · rw [ite_eq_left ht] at hj; cases hj
        refine .inl ⟨s, i, hi, ?_⟩
        rcases hj' with h' | ⟨f, h'⟩
        · exact .inl (h'.trans hc)
        · exact .inr ⟨f, hs _ _ h'⟩
      · rw [ite_eq_right ht] at hj; exact .inl ⟨t₁, j, hj, hj'⟩
    · exact .inr (.inl ⟨t₁, f, by rw [← hF]; exact hm⟩)
    · exact .inr (.inr ⟨z, by rw [← hI]; exact hz, hr, hzc⟩)
  obtain ⟨j, hj, hjp, hjk⟩ := h c hK t P hcl
  rw [hg]
  by_cases ht : t = s
  · rw [ite_eq_left ht]; rw [ht, hi] at hj; cases hj; exact ⟨i', rfl, hp.trans hjp, hk hjk⟩
  · rw [ite_eq_right ht]; exact ⟨j, hj, hjp, hjk⟩

theorem clProm_take {ls : LSt W C} {s : Slot} {i : Isl C} {P : Port C} {c₀ : C} {f : Finset (End C)}
    (hp : ls.st.TakePre s i P c₀ f) (h : ClProm ls) : ClProm (ls.withSt (ls.st.take s i P c₀ f)) :=
  clProm_set hp.2.1 rfl rfl rfl rfl id rfl (fun c f' hc => by
    cases P <;> rcases hc with h' | h' <;> simp [Port.after] at h'
    obtain ⟨rfl, rfl⟩ := h'; exact .inl hp.2.2.1) h

theorem clProm_retag {ls : LSt W C} {s : Slot} {i : Isl C} {m : Mode} (hp : ls.st.RetagPreX ls.Lg s i m)
    (h : ClProm ls) : ClProm (ls.withSt (ls.st.retag s i m)) :=
  clProm_set hp.1 rfl rfl rfl rfl (fun _ => nofun) rfl (fun _ _ hc => hc) h

theorem clProm_drop {ls : LSt W C} {s : Slot} {i : Isl C} (hp : ls.st.DropPre s i) (h : ClProm ls) :
    ClProm (ls.withSt (ls.st.drop s i)) :=
  clProm_set hp.1 rfl rfl rfl rfl id rfl (fun _ _ hc => hc) h

theorem clProm_dropShow {ls : LSt W C} {s : Slot} {i : Isl C} (hp : ls.st.DropShowPreX ls.Lg s i)
    (h : ClProm ls) : ClProm (ls.withSt (ls.st.dropShow s i)) :=
  clProm_set hp.1 rfl rfl rfl rfl id rfl (fun _ _ hc => hc) h

/-- (CAP) across a step that rewrites one island, the shown and opened ones kept. -/
theorem cap_set {ls ls' : LSt W C} {s : Slot} {i i' : Isl C} (hi : ls.st.get s = some i)
    (htab : ls'.st.tab = (ls.st.set s i').tab) (ho : ls'.opn = ls.opn)
    (hk : i'.kind = .show ∧ i'.stage = .opened ↔ i.kind = .show ∧ i.stage = .opened) (h : Cap ls) : Cap ls' := by
  obtain ⟨hnd, hiff⟩ := h
  refine ⟨ho ▸ hnd, fun x => ?_⟩
  rw [ho, hiff x, St.get_upd hi htab]
  by_cases hx : x = s
  · rw [ite_eq_left hx, hx, hi]
    exact ⟨fun ⟨_, hj, h'⟩ => by cases hj; exact ⟨i', rfl, hk.2 h'⟩, fun ⟨_, hj, h'⟩ => by cases hj; exact ⟨i, rfl, hk.1 h'⟩⟩
  · rw [ite_eq_right hx]

theorem cap_frame {ls ls' : LSt W C} (hg : ∀ t, ls'.st.get t = ls.st.get t) (ho : ls'.opn = ls.opn) (h : Cap ls) :
    Cap ls' := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨ho ▸ h1, fun x => by rw [ho, hg]; exact h2 x⟩

/-- (CAP) across a new island that is not opened. -/
theorem cap_new {ls ls' : LSt W C} {s : Slot} {i₀ : Isl C} (hs : ls.st.get s = none)
    (hg : ∀ t, ls'.st.get t = if t = s then some i₀ else ls.st.get t) (ho : ls'.opn = ls.opn)
    (h₀ : i₀.stage ≠ .opened) (h : Cap ls) : Cap ls' := by
  obtain ⟨hnd, hiff⟩ := h
  refine ⟨ho ▸ hnd, fun x => ?_⟩
  rw [ho, hg]
  by_cases hx : x = s
  · rw [ite_eq_left hx]
    refine ⟨fun hm => ?_, fun ⟨_, hj, _, h'⟩ => by cases hj; exact absurd h' h₀⟩
    obtain ⟨_, hj, -⟩ := (hiff x).1 hm
    rw [hx, hs] at hj; cases hj
  · rw [ite_eq_right hx]; exact hiff x

theorem cap_step {ls ls' : LSt W C} (hL : LInv ls) (h : LStep ls ls') : Cap ls' := by
  have hC := hL.cap
  have hfresh : ∀ a, ls.st.get ⟨a, ls.st.next⟩ = none := fun a => by
    by_contra hn; exact absurd (hL.inv.part.ids_lt _ hn) (lt_irrefl _)
  cases h with
  | lend a c p f hp =>
    exact cap_new (hfresh a) (St.get_lend ls.st a c c p f) rfl (by nofun) hC
  | lendShow a c f hp =>
    refine cap_new (hfresh a) (i₀ := { St.shownIsl c f with kind := .show }) (fun t => ?_) rfl
      (by simp [St.shownIsl]) hC
    have h₁ : (ls.st.lend a c c c f).get ⟨a, ls.st.next⟩ = some (St.shownIsl c f) := by
      rw [St.get_lend, ite_eq_left rfl]; rfl
    show (ls.st.lendShow a c f).get t = _
    rw [St.get_upd (st' := ls.st.lendShow a c f) (i' := { St.shownIsl c f with kind := .show }) h₁ rfl t, St.get_lend]
    by_cases ht : t = ⟨a, ls.st.next⟩
    · rw [ite_eq_left ht, ite_eq_left ht]
    · rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right ht]
  | take s i P c₀ f hp =>
    refine cap_set hp.2.1 rfl rfl ?_ hC
    have hst := hp.2.2.1
    constructor
    · rintro ⟨hk, ho⟩
      cases P with
      | key => exact absurd hk hp.2.2.2.1
      | _ => simp [Port.after] at ho
    · rintro ⟨-, ho⟩; rw [hst] at ho; cases ho
  | put s i P c₀ f c' f' hp =>
    refine cap_set hp.1 rfl rfl ?_ hC
    obtain ⟨-, hP', -, -, hok⟩ := hp
    constructor
    · rintro ⟨-, ho⟩; simp at ho
    · rintro ⟨hk, ho⟩
      rcases hP' with ⟨-, rfl⟩ | ⟨hrd, -⟩
      · simp only [Port.okX, hk] at hok; exact hok.2.elim
      · rw [hrd] at ho; cases ho
  | retag s i m hp =>
    refine cap_set hp.1 rfl rfl ⟨(fun h' => by cases h'.1), (fun ⟨hk, _⟩ => ?_)⟩ hC
    obtain ⟨-, -, hm⟩ := hp; rw [hk] at hm; exact hm.elim
  | drop s i hp => exact cap_set hp.1 rfl rfl Iff.rfl hC
  | dropClaim s p hp => exact cap_frame (fun _ => rfl) rfl hC
  | dropShow s i hp => exact cap_set hp.1 rfl rfl Iff.rfl hC
  | addView s c hp => exact cap_frame (fun _ => rfl) rfl hC
  | kill A hp => exact cap_frame (fun _ => rfl) rfl hC
  | constrain a b hp => exact cap_frame (fun _ => rfl) rfl hC
  | gout s i c f hp => exact cap_gout hL hp
  | gin s i c' f' hp => exact cap_gin hL hp
  | issueRoot => exact cap_ghost rfl rfl hC
  | issueChild => exact cap_ghost rfl rfl hC
  | finFz => exact cap_ghost rfl rfl hC
  | finIn => exact cap_ghost rfl rfl hC
  | finCl => exact cap_ghost rfl rfl hC

/-- A code that fits ends in hand has its claims named by the table. -/
theorem LInv.clOK_fits [LienLaws W C] {ls : LSt W C} (hL : LInv ls) {c : C} {f : Finset (End C)}
    (hf : Codes.fits (W := W) c f) (hO : ∀ e ∈ f, ls.st.Loc e) : ClOK ls.st c := by
  have hP := hL.inv.part
  intro t P hcl
  rcases LienLaws.claims_fits hf hcl with hm | ⟨e, he, ce, hce, hcl'⟩
  · obtain ⟨i, hi, hp, -, hk⟩ := hP.claim_agree t P (hO _ hm)
    exact ⟨i, hi, hp, hk⟩
  · have hK : KindCode ls ce := by
      rcases e with ⟨s, m, k, p⟩ | ⟨s, k⟩ | ⟨s, p⟩ | s <;> simp only [endCode, reduceCtorEq] at hce
      · obtain ⟨i, hi, -, hke, -⟩ := hP.key_agree s m k p (hO _ he)
        have : i.code = k := by unfold Isl.keyEnd at hke; split at hke <;> cases hke; rfl
        exact .inl ⟨s, i, hi, .inl (this.trans (Option.some.inj hce)).symm⟩
      · obtain ⟨i, hi, -, hke, -⟩ := hP.show_agree s k (hO _ he)
        have : i.code = k := by unfold Isl.keyEnd at hke; split at hke <;> cases hke; rfl
        exact .inl ⟨s, i, hi, .inl (this.trans (Option.some.inj hce)).symm⟩
    exact hL.clProm ce hK t P hcl'

/-- (CL-PROM) across a step that rewrites one island; a new code it holds has its claims named. -/
theorem clProm_set' {ls ls' : LSt W C} {s : Slot} {i i' : Isl C} (hi : ls.st.get s = some i)
    (hg : ∀ t, ls'.st.get t = if t = s then some i' else ls.st.get t) (hI : ls'.I = ls.I) (hF : ls'.F = ls.F)
    (hp : i'.prom = i.prom) (hk : i.kind ≠ .show → i'.kind ≠ .show)
    (hnew : ∀ c, (c = i'.code ∨ ∃ f, HS i' c f) → KindCode ls c ∨ ClOK ls.st c) (h : ClProm ls) : ClProm ls' := by
  have hfr : ∀ c, ClOK ls.st c → ClOK ls'.st c := fun c hc t P hcl => by
    obtain ⟨j, hj, hjp, hjk⟩ := hc t P hcl
    rw [hg]
    by_cases ht : t = s
    · rw [ite_eq_left ht]; rw [ht, hi] at hj; cases hj; exact ⟨i', rfl, hp.trans hjp, hk hjk⟩
    · rw [ite_eq_right ht]; exact ⟨j, hj, hjp, hjk⟩
  intro c hcode
  refine hfr c ?_
  rcases hcode with ⟨t₁, j, hj, hj'⟩ | ⟨t₁, f, hm⟩ | ⟨z, hz, hr, hzc⟩
  · rw [hg] at hj
    by_cases ht : t₁ = s
    · rw [ite_eq_left ht] at hj; cases hj
      rcases hnew c hj' with h' | h'
      · exact h c h'
      · exact h'
    · rw [ite_eq_right ht] at hj; exact h c (.inl ⟨t₁, j, hj, hj'⟩)
  · exact h c (.inr (.inl ⟨t₁, f, by rw [← hF]; exact hm⟩))
  · exact h c (.inr (.inr ⟨z, by rw [← hI]; exact hz, hr, hzc⟩))

/-- (CL-PROM) across a new island. -/
theorem clProm_new {ls ls' : LSt W C} {s : Slot} {i₀ : Isl C} (hs : ls.st.get s = none)
    (hg : ∀ t, ls'.st.get t = if t = s then some i₀ else ls.st.get t) (hI : ls'.I = ls.I) (hF : ls'.F = ls.F)
    (hnew : ∀ c, (c = i₀.code ∨ ∃ f, HS i₀ c f) → ClOK ls.st c) (h : ClProm ls) : ClProm ls' := by
  have hfr : ∀ c, ClOK ls.st c → ClOK ls'.st c := fun c hc t P hcl => by
    obtain ⟨j, hj, hjp, hjk⟩ := hc t P hcl
    have ht : t ≠ s := fun e => by rw [e, hs] at hj; cases hj
    exact ⟨j, by rw [hg, ite_eq_right ht]; exact hj, hjp, hjk⟩
  intro c hcode
  refine hfr c ?_
  rcases hcode with ⟨t₁, j, hj, hj'⟩ | ⟨t₁, f, hm⟩ | ⟨z, hz, hr, hzc⟩
  · rw [hg] at hj
    by_cases ht : t₁ = s
    · rw [ite_eq_left ht] at hj; cases hj; exact hnew c hj'
    · rw [ite_eq_right ht] at hj; exact h c (.inl ⟨t₁, j, hj, hj'⟩)
  · exact h c (.inr (.inl ⟨t₁, f, by rw [← hF]; exact hm⟩))
  · exact h c (.inr (.inr ⟨z, by rw [← hI]; exact hz, hr, hzc⟩))

theorem clProm_lend [LienLaws W C] {ls : LSt W C} (hL : LInv ls) {a : Atom} {c p : C} {f : Finset (End C)}
    (hp : ls.st.LendPre a c c f) : ClProm (ls.withSt (ls.st.lend a c c p f)) := by
  have hs : ls.st.get ⟨a, ls.st.next⟩ = none := by
    by_contra hn; exact absurd (hL.inv.part.ids_lt _ hn) (lt_irrefl _)
  have hc := hL.clOK_fits hp.2.2.1 fun e he => .inl (hp.2.1 he)
  refine clProm_new hs (St.get_lend ls.st a c c p f) rfl rfl (fun c₀ h₀ => ?_) hL.clProm
  rcases h₀ with rfl | ⟨f₀, h₀⟩
  · exact hc
  · rcases h₀ with h₀ | h₀ <;> cases h₀; exact hc

theorem clProm_lendShow [LienLaws W C] {ls : LSt W C} (hL : LInv ls) {a : Atom} {c : C} {f : Finset (End C)}
    (hp : ls.st.LendPre a c c f) : ClProm (ls.withSt (ls.st.lendShow a c f)) := by
  have hs : ls.st.get ⟨a, ls.st.next⟩ = none := by
    by_contra hn; exact absurd (hL.inv.part.ids_lt _ hn) (lt_irrefl _)
  have hc := hL.clOK_fits hp.2.2.1 fun e he => .inl (hp.2.1 he)
  have h₁ : (ls.st.lend a c c c f).get ⟨a, ls.st.next⟩ = some (St.shownIsl c f) := by
    rw [St.get_lend, ite_eq_left rfl]; rfl
  refine clProm_new (i₀ := { St.shownIsl c f with kind := .show }) hs (fun t => ?_) rfl rfl
    (fun c₀ h₀ => ?_) hL.clProm
  · show (ls.st.lendShow a c f).get t = _
    rw [St.get_upd (st' := ls.st.lendShow a c f) (i' := { St.shownIsl c f with kind := .show }) h₁ rfl t, St.get_lend]
    by_cases ht : t = ⟨a, ls.st.next⟩
    · rw [ite_eq_left ht, ite_eq_left ht]
    · rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right ht]
  · rcases h₀ with rfl | ⟨f₀, h₀⟩
    · exact hc
    · rcases h₀ with h₀ | h₀ <;> simp [St.shownIsl] at h₀; rw [← h₀.1]; exact hc

theorem clProm_put [LienLaws W C] {ls : LSt W C} (hL : LInv ls) {s : Slot} {i : Isl C} {P : Port C} {c₀ : C}
    {f : Finset (End C)} {c' : C} {f' : Finset (End C)} (hp : ls.st.PutPreX ls.Lg s i P c₀ f c' c' f') :
    ClProm (ls.withSt (ls.st.put s i P c' c' f')) := by
  obtain ⟨hi, hP', hrel, hfit, hok⟩ := hp
  refine clProm_set' hi (get_put _ _ _ _ hi) rfl rfl rfl id (fun c₁ h₁ => ?_) hL.clProm
  rcases hP' with ⟨-, rfl⟩ | ⟨hrd, ⟨q, rfl⟩, -⟩
  · have hc : ClOK ls.st c' := hL.clOK_fits hfit fun e he =>
      .inl (Finset.mem_of_mem_erase (hrel (by simpa [Port.release] using he)))
    rcases h₁ with rfl | ⟨f₁, h₁⟩
    · exact .inr hc
    · rcases h₁ with h₁ | h₁ <;> simp at h₁; rw [← h₁.1]; exact .inr hc
  · obtain ⟨rfl, rfl⟩ : c' = c₀ ∧ f' = f := hok
    rcases h₁ with rfl | ⟨f₁, h₁⟩
    · exact .inl (.inl ⟨s, i, hi, .inl rfl⟩)
    · rcases h₁ with h₁ | h₁ <;> simp at h₁; rw [← h₁.1]; exact .inl (.inl ⟨s, i, hi, .inr ⟨_, .inr hrd⟩⟩)

theorem clProm_gin [LienLaws W C] {ls : LSt W C} (hL : LInv ls) {s : Slot} {i : Isl C} {c' : C}
    {f' : Finset (End C)} (hp : ls.st.GInPre ls.Lg s i c' f') :
    ClProm { ls with st := ls.st.put s i .key c' c' f', opn := ls.opn.erase s } := by
  obtain ⟨hi, -, hrel, hfit, -⟩ := hp
  have hc : ClOK ls.st c' := hL.clOK_fits hfit fun e he =>
    .inl (Finset.mem_of_mem_erase (hrel (by simpa [Port.release] using he)))
  refine clProm_set' (ls' := { ls with st := ls.st.put s i .key c' c' f', opn := ls.opn.erase s }) hi
    (get_put _ _ _ _ hi) rfl rfl rfl id (fun c₁ h₁ => ?_) hL.clProm
  rcases h₁ with rfl | ⟨f₁, h₁⟩
  · exact .inr hc
  · rcases h₁ with h₁ | h₁ <;> simp at h₁; rw [← h₁.1]; exact .inr hc

theorem clProm_step [LienLaws W C] {ls ls' : LSt W C} (hL : LInv ls) (h : LStep ls ls') : ClProm ls' := by
  have hC := hL.clProm
  cases h with
  | lend a c p f hp => exact clProm_lend hL hp
  | lendShow a c f hp => exact clProm_lendShow hL hp
  | take s i P c₀ f hp => exact clProm_take hp hC
  | put s i P c₀ f c' f' hp => exact clProm_put hL hp
  | retag s i m hp => exact clProm_retag hp hC
  | drop s i hp => exact clProm_drop hp hC
  | dropClaim s p hp => exact clProm_dropClaim s p hC
  | dropShow s i hp => exact clProm_dropShow hp hC
  | addView s c hp => exact clProm_addView s c hC
  | kill A hp => exact clProm_kill A hC
  | constrain a b hp => exact clProm_constrain a b hC
  | gout s i c f hp => exact clProm_gout hL hp
  | gin s i c' f' hp => exact clProm_gin hL hp
  | issueRoot t i c f hi hk hc =>
    exact clProm_ghost hL rfl (.inl ⟨rfl, _, rfl, rfl, .inl ⟨rfl, rfl, i, hi, hk, hc⟩⟩)
  | issueChild z e t d j c f hz he hc hj hjc =>
    exact clProm_ghost hL rfl (.inl ⟨rfl, _, rfl, rfl, .inr ⟨rfl, z, e, j, hz, he, hc, hj, hjc⟩⟩)
  | finFz z hz hd => exact clProm_ghost hL rfl (.inr ⟨rfl, _, _, _, rfl, hd, .inl ⟨z, hz, rfl, rfl, rfl⟩⟩)
  | finIn z t k j c₁ f hz he hd hj hc =>
    exact clProm_ghost hL rfl (.inr ⟨rfl, _, _, _, rfl, hd, .inr (.inl ⟨z, j, c₁, hz, he, hj, hc⟩)⟩)
  | finCl t p j c f hl hd hj hc =>
    exact clProm_ghost hL rfl (.inr ⟨rfl, _, _, _, rfl, hd, .inr (.inr ⟨p, j, hl, hj, hc⟩)⟩)

theorem exactAll_step {ls ls' : LSt W C} (hL : LInv ls) (h : LStep ls ls') : ls'.st.ExactAll := by
  rcases h.split with ⟨st', hs, rfl⟩ | ⟨a, c, f, hp, rfl⟩ | ⟨s, i, c, f, hp, rfl⟩ | ⟨s, i, c', f', hp, rfl⟩ |
    ⟨hst, -⟩
  · exact stepXL_exactAll hL.exactAll hs
  · obtain ⟨h1, h2⟩ := lendShow_steps (L := ls.Lg) hp
    exact stepXL_exactAll (stepXL_exactAll hL.exactAll h1) h2
  · refine exactAll_set (s := s) hL.exactAll fun c₁ f₁ hs => ?_
    simp [Port.after] at hs
  · refine exactAll_set (s := s) hL.exactAll fun c₁ f₁ hs => ?_
    simp only [Stage.stored.injEq, reduceCtorEq, or_false] at hs
    exact hs.1.symm
  · rw [hst]; exact hL.exactAll

/-- Every invariant of the lodger's but the table's at the bracket: kept by every step. -/
theorem LInv.step_parts [LienLaws W C] {ls ls' : LSt W C} (hL : LInv ls) (h : LStep ls ls') :
    ls'.st.ExactAll ∧ InvFinD ls'.st ls'.F ∧ FinSat ls'.st ls'.F ∧ ClProm ls' ∧ InvRoot ls' ∧ Z1 ls' ∧
      Idx ls' ∧ IssTab ls' ∧ Cap ls' :=
  ⟨exactAll_step hL h, log_step hL h, finSat_step hL h, clProm_step hL h, root_step hL h, z1_step hL h,
    idx_step h hL.idx, issTab_step hL h, cap_step hL h⟩

end Laws

end Lodger

end BorrowCheck.BL.Islands2
