module

public import BorrowCheck.BL.Logic.ModelLdBaseLock

@[expose] public section

/-! FINAL: an island that is shown, or whose atom has ended, keeps its code, its promise and its content
    `(c, f)` on every step of `StepXR` until it is gone (`final_step`). `InvFin st J`: every issued final
    certificate is single-valued per slot and true of the table, up to `gone`; kept by every step, issued at a
    shown or dead island in place, at a claim of a dead island and at a show end in place; it agrees with the
    lock certificates; a `take` at the claim or the shown port releases exactly the certified ends. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.Islands2.Seat

open St

variable {W C : Type} [Islands.IWorld W] [Codes W C] [DecidableEq C]

/-- The island may be certified for ever: it is shown, or its atom has ended. -/
def Finable (st : St W C) (t : Slot) (i : Isl C) : Prop := i.kind = .show ∨ Islands.IWorld.dead st.w t.atom

theorem HS.unique {i : Isl C} {c c' : C} {f f' : Finset (End C)} (h : HS i c f) (h' : HS i c' f') :
    c' = c ∧ f' = f := by
  rcases h with h | h <;> rcases h' with h' | h' <;> rw [h] at h' <;> cases h' <;> exact ⟨rfl, rfl⟩

theorem HS.ne_gone {i : Isl C} {c : C} {f : Finset (End C)} (h : HS i c f) : i.stage ≠ .gone := by
  rcases h with h | h <;> rw [h] <;> nofun

/-- No step of a table checks a shown island out or puts one back. -/
theorem noShowOutT (st st' : St W C) : ¬ ShowOutT st st' := by
  rintro (⟨s, i, c, f, hp, hk, -⟩ | ⟨s, i, c₀, f, c', f', hp, hk, -⟩)
  · have hh := hp.2.2.2
    simp only [St.Holds] at hh
    exact hh.1 hk
  · obtain ⟨-, -, -, -, hok⟩ := hp
    simp only [Port.ok, hk] at hok
    exact hok.2

theorem Finable.mono {st st' : St W C} {t : Slot} {i i' : Isl C} (hw : Islands.IWorld.le st.w st'.w)
    (hk : i'.kind = i.kind ∨ i'.kind = .show) (h : Finable st t i) : Finable st' t i' := by
  rcases hk with hk | hk
  · rcases h with h | h
    · exact .inl (hk.trans h)
    · exact .inr (Islands.IWorld.dead_mono hw h)
  · exact .inl hk

/-- F1, FINAL. -/
theorem final_step [Laws W C] {st st' : St W C} {t : Slot} {i : Isl C} {c : C} {f : Finset (End C)}
    {L : Slot → C → Prop} (hI : InvXR st) (hs : StepXL L st st') (hi : st.get t = some i) (hc : HS i c f) (hF : Finable st t i) :
    ∃ i', st'.get t = some i' ∧ i'.code = i.code ∧ i'.prom = i.prom ∧
      (i'.stage = .gone ∨ (Finable st' t i' ∧ HS i' c f)) := by
  have hw := stepXL_world_le hs
  rcases stepRL_tab ⟨hs, noShowOutT st st'⟩ hI.inv.part t i hi with
    h | ⟨P, c₀, f₀, hp, -, h⟩ | ⟨P, c₀, f₀, c', f', hp, h⟩ | ⟨m, hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩
  · exact ⟨i, h, rfl, rfl, .inr ⟨hF.mono hw (.inl rfl), hc⟩⟩
  · obtain ⟨hwh, -, hst, hh⟩ := hp
    refine ⟨_, h, rfl, rfl, ?_⟩
    cases P with
    | key =>
      simp only [St.Holds] at hh
      simp only [Port.when] at hwh
      rcases hF with hF | hF
      · exact absurd hF hh.1
      · exact absurd hF hwh
    | view q =>
      obtain ⟨rfl, rfl⟩ : c₀ = c ∧ f₀ = f := hc.unique (.inl hst)
      exact .inr ⟨hF.mono hw (.inl rfl), .inr rfl⟩
    | claim => exact .inl rfl
    | both => exact .inl rfl
    | shown => exact .inl rfl
  · obtain ⟨-, hP', -, -, hok⟩ := hp
    rcases hP' with ⟨ho, -⟩ | ⟨hrd, ⟨q, rfl⟩, -⟩
    · exact absurd ho (by rcases hc with h' | h' <;> rw [h'] <;> nofun)
    · obtain ⟨rfl, rfl⟩ : c' = c₀ ∧ f' = f₀ := hok
      obtain ⟨rfl, rfl⟩ : c' = c ∧ f' = f := hc.unique (.inr hrd)
      exact ⟨_, h, rfl, rfl, .inr ⟨hF.mono hw (.inl rfl), .inl rfl⟩⟩
  · refine ⟨_, h, rfl, rfl, .inr ⟨?_, hc⟩⟩
    rcases hF with hF | hF
    · obtain ⟨-, -, hm⟩ := hp; rw [hF] at hm; exact hm.elim
    · exact .inr (Islands.IWorld.dead_mono hw hF)
  · exact ⟨_, h, rfl, rfl, .inr ⟨.inl rfl, hc⟩⟩
  · exact ⟨_, h, rfl, rfl, .inr ⟨hF.mono hw (.inl rfl), hc⟩⟩
  · exact ⟨_, h, rfl, rfl, .inr ⟨hF.mono hw (.inl rfl), hc⟩⟩

/-- A gone island stays gone. -/
theorem gone_step [Laws W C] {st st' : St W C} {t : Slot} {i : Isl C} {L : Slot → C → Prop} (hI : InvXR st)
    (hs : StepXL L st st') (hi : st.get t = some i) (hg : i.stage = .gone) :
    ∃ i', st'.get t = some i' ∧ i'.stage = .gone := by
  rcases stepRL_tab ⟨hs, noShowOutT st st'⟩ hI.inv.part t i hi with
    h | ⟨P, c₀, f₀, hp, -, h⟩ | ⟨P, c₀, f₀, c', f', hp, h⟩ | ⟨m, hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩ | ⟨hp, h⟩
  · exact ⟨i, h, hg⟩
  · rw [hp.2.2.1] at hg; cases hg
  · obtain ⟨-, hP', -⟩ := hp
    rcases hP' with ⟨ho, -⟩ | ⟨hrd, -⟩ <;> rw [hg] at * <;> cases ‹Stage.gone = _›
  · exact ⟨_, h, hg⟩
  · exact ⟨_, h, hg⟩
  · exact ⟨_, h, hg⟩
  · exact ⟨_, h, hg⟩

/-- The log of the issued final certificates, as an unfolding reads it. -/
def LJ (J : Set (Slot × C × Finset (End C))) : Slot → C → Prop := fun t c => ∃ f, (t, c, f) ∈ J

theorem LJ.mono {J J' : Set (Slot × C × Finset (End C))} (h : J ⊆ J') : ∀ t c, LJ J t c → LJ J' t c :=
  fun _ _ ⟨f, hf⟩ => ⟨f, h hf⟩

end BorrowCheck.BL.Islands2.Seat
