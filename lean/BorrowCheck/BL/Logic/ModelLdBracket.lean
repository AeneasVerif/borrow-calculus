module

public import BorrowCheck.BL.Logic.ModelLdState
public import BorrowCheck.BL.Logic.ModelLdBaseStep

@[expose] public section

/-! The bracket keeps the table's invariant: (G-out) is the built key-port take without `kind ≠ .show` (its proof
    never used it), (G-in) the built key-port put with the row of a shown island: the content is the new code and
    every recorded view of the island is `req` of it. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.Islands2

open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le ler settles settlesOn fits)

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C]

namespace St

variable (st : St W C)

/-- `Holds` with the key port's token only. -/
def HoldsG (s : Slot) (i : Isl C) : Port C → Prop
  | .view _ => st.PushOK s
  | .key => Port.toks s i .key ⊆ st.O
  | .both => i.kind = .key .edit ∧ Port.toks s i .both ⊆ st.O
  | .shown => i.kind = .show ∧ Port.toks s i .shown ⊆ st.O
  | .claim => i.kind ≠ .show ∧ Port.toks s i .claim ⊆ st.O

abbrev TakePreG (s : Slot) (i : Isl C) (P : Port C) (c₀ : C) (f : Finset (End C)) : Prop :=
  Port.when st.w s P ∧ st.get s = some i ∧ i.stage = .stored c₀ f ∧ st.HoldsG s i P

end St

/-- `okX` with the row of a shown island. -/
def Port.okG (w : W) (s : Slot) (i : Isl C) (vs : List (Slot × C)) (L : Slot → C → Prop) (c₀ : C)
    (f : Finset (End C)) (c₁ c' : C) (f' : Finset (End C)) : Port C → Prop
  | .key => le w c₁ c' ∧ match i.kind with
    | .key .edit => True
    | .key .inert => InertX L (dead w) w s c' i.prom
    | .key .own => False
    | .show => c₁ = c' ∧ ∀ q, (s, q) ∈ vs → Codes.req (W := W) q c'
  | .view _ => c₁ = c₀ ∧ f' = f
  | _ => False

namespace St

variable (st : St W C)

abbrev PutPreG (L : Slot → C → Prop) (s : Slot) (i : Isl C) (P : Port C) (c₀ : C) (f : Finset (End C)) (c₁ c' : C)
    (f' : Finset (End C)) : Prop :=
  st.get s = some i ∧ (i.stage = .opened ∧ P = .key ∨ i.stage = .reading c₀ f ∧ (∃ q, P = .view q) ∧ st.rt.head? = some s) ∧
    P.release f' ⊆ st.O.erase (.busy s) ∧ fits (W := W) c₁ f' ∧ Port.okG st.w s i st.views L c₀ f c₁ c' f' P

end St

open St

variable [Laws W C]

theorem take_outG_inv {st : St W C} {s : Slot} {i : Isl C} {P : Port C} {c₀ : C} {f : Finset (End C)}
    {L : Slot → C → Prop} (hI : InvLog st L) (hp : st.TakePreG s i P c₀ f) (hv : ∀ q, P ≠ .view q) :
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
    cases P <;> simp only [St.HoldsG] at hH
    · exact hH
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
        | (simp only [St.HoldsG] at hH; rcases hst with _; simp_all)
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
        · simp only [St.HoldsG] at hH; exact absurd hH.1 hk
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
      · simp only [St.HoldsG, T, Port.toks, Finset.singleton_subset_iff] at hH
        obtain ⟨-, hk', -⟩ := hP.keyEnd_eq hi (.inl hH) (Isl.keyEnd_keyOf _ _)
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
          · simp only [St.HoldsG] at hH; simp [i', hH.1] at hm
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
      simp only [St.HoldsG] at hH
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
    · simp only [St.HoldsG] at hH; exact absurd hk' hH.1
    · simp only [St.HoldsG] at hH; rw [hH.1] at hk'; cases hk'
    · exact ⟨hwhen, rfl⟩


theorem put_keyG_inv {st : St W C} {s : Slot} {i : Isl C} {P : Port C} {c₀ : C} {f : Finset (End C)} {c₁ c' : C}
    {f' : Finset (End C)} {L : Slot → C → Prop} (hI : InvLog st L) (hp : st.PutPreG L s i P c₀ f c₁ c' f') (hkP : P = .key) :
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
      simp only [Port.okG, hk'] at hok
      rcases hs with h | h <;> simp [i'] at h
      obtain ⟨rfl, -⟩ := h
      exact hok.2.1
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
      · simp only [Port.okG] at hok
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
      · simp only [Port.okG, hk] at hok; exact hok.2.2 q hq
      · exact hl
    · exact ⟨j, by rw [hgt t ht]; exact hj, hk, hl⟩
  case g_own =>
    intro t j hj hm hkd hd
    by_cases ht : t = s
    · subst ht; rw [hgs] at hj; cases hj
      rcases hcase with ⟨-, rfl⟩ | ⟨-, ⟨q, rfl⟩, -⟩
      · simp only [Port.okG, show i.kind = .key .own from hm] at hok; exact hok.2.elim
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


/-- (G-out) keeps the table's invariant. -/
theorem gout_inv {st : St W C} {s : Slot} {i : Isl C} {c : C} {f : Finset (End C)} {L : Slot → C → Prop}
    (hI : InvLog st L) (hp : st.GOutPre s i c f) : InvLog (st.take s i .key c f) L :=
  take_outG_inv hI ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩ fun _ h => by cases h

/-- (G-in) keeps the table's invariant once every recorded view of the island is `req` of the new code. -/
theorem gin_inv [Lodger.Liens W C] {st : St W C} {s : Slot} {i : Isl C} {c' : C} {f' : Finset (End C)}
    {L L' : Slot → C → Prop} (hI : InvLog st L) (hp : st.GInPre L' s i c' f')
    (hv : ∀ q, (s, q) ∈ st.views → Codes.req (W := W) q c') : InvLog (st.put s i .key c' c' f') L := by
  obtain ⟨hi, ho, hf, hfits, hk, -⟩ := hp
  refine put_keyG_inv (c₀ := c') (f := f') hI ⟨hi, .inl ⟨ho, rfl⟩, hf, hfits, ?_⟩ rfl
  unfold Port.okG
  rw [hk]
  exact ⟨Laws.le_refl _ _, rfl, hv⟩

end BorrowCheck.BL.Islands2
