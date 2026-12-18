module

public import BorrowCheck.BL.Logic.ModelLdOwnLift

@[expose] public noncomputable section

/-! The owner's `take` and `put` at the key port on `RegLR`: one step `take .key` / `put .key` each, kept by
    THEOREM N (through `updLR_step`); the extra invariant moves by `hX`, as in `RegISeat` / `RegI`. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  [RegLG GF C] [Liens W C] [Laws W C] [LienLaws W C] (interp : C → W → LPropI GF C)

/-- `take` at a live key: the content comes out, the hole pins the island. -/
theorem take_lawLR {w : W} {s : Slot} {m : Mode} {c p : C} (hal : ¬ dead w s.atom) {G0 : IProp GF}
    {G' : Finset (End C) → IProp GF}
    (hX : ∀ (P_O : Finset (End C)) (ls : LSt W C) (i : Isl C) (f : Finset (End C)),
      ls.st.w = w → LInvV ls → ls.st.TakePre s i .key c f → i.prom = p → i.keyEnd s ∉ P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ∗ G0 ⊢ |==> (RegX.XP P_O (ls.st.take s i .key c f) ∗ G' f)) :
    (tok (End.key s m c p) G0 : LPropI GF C) ⊢ updLR interp w iprop(∃ (pin : Pin W C),
      ⌜pin.isl.kind = .key m ∧ pin.isl.code = c ∧ pin.isl.prom = p⌝ ∧
        ((fun f => iprop(interp c w f ∗ G' f) : LPropI GF C) ∗ Hole s pin)) :=
  updLR_step interp fun o g P_O ls H V J hd hPO hw hO hL hA hF => by
    subst hw
    rw [tok_at]
    iintro HH HV HJ Hc HX ⟨%hg, HG0⟩
    subst hg
    have hI := hL.inv
    have hP := hI.part
    have hkO : End.key s m c p ∈ ls.st.O := by rw [hO]; simp
    have hko : End.key s m c p ∉ o := Finset.disjoint_singleton_right.1 hd
    obtain ⟨i, c₀, f, hi0, he, hkm, hkc, hkp, hst, -⟩ := key_facts hI hkO hal
    have hi : ls.st.get s = some i := hi0
    have hc₀ : c₀ = c := hkc ▸ hL.base.exactAll s i c₀ f hi (.inl hst)
    subst hc₀
    have hpre : ls.st.TakePre s i .key c₀ f :=
      ⟨hal, hi, hst, by simp [hkm], show Port.toks s i .key ⊆ ls.st.O by simp [Port.toks, he, hkO]⟩
    have hins : ∀ e, e ∈ f → ls.nv.st.InFp e s := fun e he' => ⟨i, hi0, by simp [Isl.fp, Stage.fp, hst, he']⟩
    have hbO : End.busy s ∉ ls.st.O := fun h' => by
      obtain ⟨j, hj, ho⟩ := (hP.busy_out s).1.1 h'
      change ls.st.get s = some j at hj
      rw [hi] at hj; cases hj; rw [hst] at ho; cases ho
    have hbf : End.busy s ∉ f := Laws.fits_nobusy s (hI.bound s i c₀ f hi0 (.inl hst)).2
    have hog : Disjoint o (f ∪ {End.busy s}) := by
      rw [Finset.disjoint_union_right, Finset.disjoint_singleton_right]
      refine ⟨Finset.disjoint_right.2 fun e hef heo =>
        hP.disjO e s (hins e hef) (by show e ∈ ls.st.O; rw [hO]; simp [heo]),
        fun h' => hbO (by rw [hO]; simp [h'])⟩
    have hO' : (ls.st.take s i .key c₀ f).O = o ∪ (f ∪ {End.busy s}) := by
      show ls.st.O \ Port.toks s i .key ∪ Port.release f .key ∪
        (if Port.keeps (C := C) .key then {.busy s} else ∅) = _
      simp only [Port.toks, Port.release, Port.keeps, he, hO, ite_true]
      ext e
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ((⟨h | h, h'⟩ | h) | h)
        · exact .inl h
        · exact absurd h h'
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (.inl ⟨.inl h, fun e' => hko (e' ▸ h)⟩)
        · exact .inl (.inr h)
        · exact .inr h
    have hnone : get? H (s.hk false) = none := by
      rcases hH : get? H (s.hk false) with _ | q
      · rfl
      · obtain ⟨j, hj, -, -, h4⟩ := hA.hole s false q hH
        rw [hi] at hj; cases hj; rw [hst] at h4; simp at h4
    set pin : Pin W C := ⟨i, c₀, f, ls.st.w⟩
    set i' : Isl C := { i with stage := Port.after c₀ f (.key : Port C), keyed := Port.keyedAfter i.keyed (.key : Port C) }
    have htab : (ls.st.take s i .key c₀ f).tab = (ls.st.set s i').tab := rfl
    have htabN : (ls.st.take s i .key c₀ f).tab = (ls.nv.st.set s i').tab := rfl
    have hA' : Agree (ls.st.take s i .key c₀ f) (insert H (s.hk false) pin) V := ⟨fun t r q hq => by
      rw [LawfulPartialMap.get?_insert] at hq
      split_ifs at hq with hk
      · obtain ⟨rfl, rfl⟩ := Slot.hk_inj.1 hk; cases hq
        exact ⟨i', by rw [St.get_upd hi htab, ite_eq_left rfl], rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
      · obtain ⟨j, hj, h⟩ := hA.hole t r q hq
        by_cases ht : t = s
        · subst ht; rw [hi] at hj; cases hj
          rcases h.2.2 with ⟨-, -, h4⟩ | ⟨-, h4, -⟩ <;> rw [hst] at h4 <;> cases h4
        · exact ⟨j, by rw [St.get_upd hi htab, ite_eq_right ht]; exact hj, h⟩, hA.view⟩
    have hc := contents_upd (interp := interp) (w := ls.st.w) hP hi0 htabN
    have hci : cont interp ls.st.w (some i) = interp c₀ ls.st.w f := by simp [cont, hst]
    have hci' : cont interp ls.st.w (some i') = emp := by simp [cont, i', Port.after]
    rw [hci, hci'] at hc
    have hc' : contents interp ls.st.w ls.st ⊢ contents interp ls.st.w (ls.st.take s i .key c₀ f) ∗
        interp c₀ ls.st.w f := sep_emp.2.trans hc
    imod ghost_map_insert (s.hk false) pin hnone $$ HH with ⟨HH, Hh⟩
    icases hc' $$ Hc with ⟨Hc, Hi⟩
    ihave HXG := (hX P_O _ _ _ rfl hL hpre hkp (fun hm => hko (he ▸ hPO hm)) (hPO.trans (hO ▸ Finset.subset_union_left))) $$ [HX HG0]
    · iframe
    imod HXG with ⟨HX, HG'⟩
    imodintro
    iexists ls.st.take s i .key c₀ f, insert H (s.hk false) pin, V, f ∪ {End.busy s}
    iframe HH HV HJ Hc HX
    isplitl []
    · ipureintro; exact ⟨.take _ _ _ _ _ hpre, rfl, hO', hog, rfl, hA'⟩
    · iapply (exists_at (Φ := fun pin : Pin W C => iprop(
          ⌜pin.isl.kind = .key m ∧ pin.isl.code = c₀ ∧ pin.isl.prom = p⌝ ∧
            ((fun f => iprop(interp c₀ ls.st.w f ∗ G' f) : LPropI GF C) ∗ Hole s pin)) )).mpr
      iexists pin
      rw [and_at, pure_at]
      isplitr
      · ipureintro; exact ⟨hkm, hkc, hkp⟩
      · iapply (sep_intro_at (P := (fun f => iprop(interp c₀ ls.st.w f ∗ G' f) : LPropI GF C)) (Q := Hole s pin)
          (f₁ := f) (f₂ := {End.busy s}) rfl (Finset.disjoint_singleton_right.2 hbf))
        isplitl [Hi HG']
        · iframe
        rw [Hole, tok_at]
        isplitr
        · ipureintro; rfl
        · iexact Hh

/-- `put` at an opened edit key: the new content, registered at its own code, under the same promise. -/
theorem put_lawLR (R : IReq interp) {w : W} {s : Slot} {p c' : C} {pin : Pin W C}
    (hk : pin.isl.kind = .key .edit) (hp : pin.isl.prom = p)
    {Q : LPropI GF C} {Φ : Finset (End C) → Prop} {G0 : Finset (End C) → IProp GF} {G' : IProp GF}
    (hQ : ∀ f, Q f ⊢ iprop(⌜Φ f⌝ ∧ (interp c' w f ∗ G0 f)))
    (hX : ∀ (P_O : Finset (End C)) (ls : LSt W C) (i : Isl C) (c₀ : C) (f f' : Finset (End C)),
      LInvV ls → i.prom = p → i.kind = .key .edit → ls.st.PutPreX ls.Lg s i .key c₀ f c' c' f' →
      Φ f' → Disjoint f' P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ∗ G0 f' ∗ interp c' ls.st.w f' ⊢
        |==> (RegX.XP P_O (ls.st.put s i .key c' c' f') ∗ G' ∗ interp c' ls.st.w f')) :
    (iprop(Hole s pin ∗ Q) : LPropI GF C) ⊢ updLR interp w (tok (End.key s .edit c' p) G') :=
  updLR_step interp fun o g P_O ls H V J hd hPO hw hO hL hA hF => by
    subst hw
    rw [sep_at]
    iintro HH HV HJ Hc HX ⟨%g₁, %f', %hg, Hh, Hi⟩
    obtain ⟨rfl, hd'⟩ := hg
    rw [Hole, tok_at]
    icases Hh with ⟨%hg₁, Hh⟩
    subst hg₁
    icases (hQ f') $$ Hi with ⟨%hΦ, Hi, HG0⟩
    icases (and_intro (R.fits c' ls.st.w f') .rfl) $$ Hi with ⟨%hfits, Hi⟩
    icombine HH Hh gives %hH
    have hI := hL.inv
    have hP := hI.part
    obtain ⟨i, hi0, hic, hip, hstg⟩ := hA.hole s false pin hH
    have hi : ls.st.get s = some i := hi0
    obtain ⟨hik, hop⟩ : i.kind = pin.isl.kind ∧ i.stage = .opened := by
      rcases hstg with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · cases h
    have hkm : i.kind = .key .edit := hik.trans hk
    have hpp : i.prom = p := hip.trans hp
    have hbf : End.busy s ∉ f' := Finset.disjoint_singleton_left.1 hd'
    have hfO : f' ⊆ ls.st.O.erase (.busy s) := fun e he => by
      rw [Finset.mem_erase, hO]
      exact ⟨fun h => hbf (h ▸ he), by simp [he]⟩
    have hpre : ls.st.PutPreX ls.Lg s i .key pin.c pin.f c' c' f' := by
      refine ⟨hi, .inl ⟨hop, rfl⟩, hfO, hfits, ⟨Laws.le_refl _ _, ?_⟩⟩
      show match i.kind with
        | .key .edit => True
        | .key .inert => InertX ls.Lg (dead ls.st.w) ls.st.w s c' i.prom
        | .key .own => False
        | .show => False
      rw [hkm]; trivial
    set i' : Isl C := { i with code := Port.newCode c' i.code (.key : Port C), stage := .stored c' f' }
    have hke : i'.keyEnd s = End.key s .edit c' p := by simp [Isl.keyEnd, i', hkm, hpp, Port.newCode]
    have hnl : ¬ ls.nv.st.Loc (End.key s .edit c' p) := fun hl => by
      obtain ⟨-, -, ho⟩ := hP.keyEnd_eq hi0 hl rfl; exact ho hop
    have hog : Disjoint o {End.key s .edit c' p} :=
      Finset.disjoint_singleton_right.2 fun h => hnl (.inl (by show _ ∈ ls.st.O; rw [hO]; simp [h]))
    have hO' : (ls.st.put s i .key c' c' f').O = o ∪ {End.key s .edit c' p} := by
      show (ls.st.O.erase (.busy s)) \ Port.release f' .key ∪ Port.back (i'.keyEnd s) .key = _
      simp only [Port.release, Port.back, hke, hO]
      congr 1
      ext e
      have h1 : e ∈ o → e ∉ {End.busy s} ∪ f' := fun h => Finset.disjoint_left.1 hd h
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton] at h1 ⊢
      tauto
    have htab : (ls.st.put s i .key c' c' f').tab = (ls.st.set s i').tab := rfl
    have htabN : (ls.st.put s i .key c' c' f').tab = (ls.nv.st.set s i').tab := rfl
    have hA' : Agree (ls.st.put s i .key c' c' f') (delete H (s.hk false)) V := ⟨fun t r q hq => by
      rw [LawfulPartialMap.get?_delete] at hq
      split_ifs at hq with hk
      obtain ⟨j, hj, h⟩ := hA.hole t r q hq
      by_cases ht : t = s
      · subst ht; rw [hi] at hj; cases hj
        rcases h.2.2 with ⟨rfl, -⟩ | ⟨-, h4, -⟩
        · exact absurd rfl hk
        · rw [hop] at h4; cases h4
      · exact ⟨j, by rw [St.get_upd hi htab, ite_eq_right ht]; exact hj, h⟩, hA.view⟩
    have hc := contents_upd (interp := interp) (w := ls.st.w) hP hi0 htabN
    have hci : cont interp ls.st.w (some i) = emp := by simp [cont, hop]
    have hci' : cont interp ls.st.w (some i') = interp c' ls.st.w f' := by simp [cont, i']
    rw [hci, hci'] at hc
    have hc' : contents interp ls.st.w ls.st ∗ interp c' ls.st.w f' ⊢
        contents interp ls.st.w (ls.st.put s i .key c' c' f') := hc.trans sep_emp.1
    imod ghost_map_delete (s.hk false) pin $$ HH Hh with HH
    have hP1 : G' ⊢ (tok (End.key s .edit c' p) G' : LPropI GF C) {End.key s .edit c' p} :=
      and_intro (pure_intro rfl) .rfl
    have hdf'P : Disjoint f' P_O :=
      (Finset.disjoint_of_subset_left hPO (Finset.disjoint_union_right.1 hd).2).symm
    ihave HXG := (hX P_O _ _ _ _ _ hL hpp hkm hpre hΦ hdf'P (hPO.trans (hO ▸ Finset.subset_union_left))) $$ [HX HG0 Hi]
    · iframe
    imod HXG with ⟨HX, HG', Hi⟩
    ihave Hc := hc' $$ [Hc Hi]
    · iframe
    imodintro
    iexists ls.st.put s i .key c' c' f', delete H (s.hk false), V, {End.key s .edit c' p}
    iframe HH HV HJ Hc HX
    isplitl []
    · ipureintro; exact ⟨.put _ _ _ _ _ _ _ hpre, rfl, hO', hog, rfl, hA'⟩
    · iapply hP1
      iexact HG'

end Lodger

end BorrowCheck.BL.Islands2
