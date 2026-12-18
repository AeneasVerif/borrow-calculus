module

public import BorrowCheck.BL.Logic.ModelLdBrk

@[expose] public section

/-! I-12 `show_out` on the registry with reads: the step (G-out), kept by THEOREM N. The writer's token gives the
    epoch and the opened stack (CAP) and keeps the gate idle (no ticket out); the epoch moves to `n + 1` with the
    route token, the stack grows by `s`, the content comes out at its footprint, a hole is left. The extra invariant
    moves by the hypothesis `hX` (discharged at the seats in `ModelLdBrkSeat`). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (fits)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  [RegLG GF C] [Liens W C] [Laws W C] [LienLaws W C] {interp : C → W → LPropI GF C}

/-- I-12 SHOW-OUT, the step (G-out). -/
theorem show_out_lawLR {w : W} {n : Nat} {S : List Slot} {s : Slot} {c : C} (hal : ¬ dead w s.atom) {G0 : IProp GF}
    {G' : Finset (End C) → IProp GF}
    (hX : ∀ (P_O : Finset (End C)) (ls : LSt W C) (i : Isl C) (f : Finset (End C)),
      LInvV ls → ls.st.GOutPre s i c f → i.code = c → i.keyEnd s ∉ P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ∗ G0 ⊢ |==> (RegX.XP P_O (ls.st.take s i .key c f) ∗ G' f)) :
    (tok (End.show s c) iprop(G0 ∗ WrN (GF := GF) (C := C) n S) : LPropI GF C) ⊢
      updLR interp w iprop(∃ (pin : Pin W C), ⌜pin.isl.kind = .show ∧ pin.isl.code = c⌝ ∧
        ((fun f => iprop(interp c w f ∗ G' f ∗ WrN (GF := GF) (C := C) (n + 1) (s :: S)) : LPropI GF C) ∗
          Hole s pin)) := by
  refine UpdG_of fun o g hd => ?_
  rw [tok_at]
  unfold RegLR
  iintro ⟨⟨%ls, %P_O, %H, %V, %Z, %J, %E, %h, HH, HV, HZ, HJ, HE, HGR, Hc, HX⟩, %hg, HG0, HW⟩
  subst hg
  obtain ⟨rfl, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := h
  have hdoP : Disjoint o P_O := (Finset.disjoint_union_left.1 hdP).1
  have hdsP : End.show s c ∉ P_O := Finset.disjoint_singleton_left.1 (Finset.disjoint_union_left.1 hdP).2
  set o' : Finset (End C) := o ∪ P_O
  have hd' : Disjoint o' {End.show s c} := Finset.disjoint_union_left.2 ⟨hd, Finset.disjoint_singleton_right.2 hdsP⟩
  have hO'0 : ls.st.O = o' ∪ {End.show s c} := by rw [hO]; ext e; simp only [o', Finset.mem_union]; tauto
  icases (wr_agree (GF := GF) (C := C)) $$ HE HW with ⟨%hn, HE, HW⟩
  rw [hE0] at hn
  obtain ⟨hn, hS⟩ := Prod.mk.inj (Option.some.inj hn)
  subst hn hS
  unfold GateLR
  icases HGR with (⟨%hr0, Hrt⟩ | ⟨%n', HW'⟩)
  rotate_left
  · have hcl : ⊢ WrN (GF := GF) (C := C) ls.ep ls.opn -∗ WrN (GF := GF) (C := C) n' [] -∗ False := by
      rw [wrN_capE, wrN_capE]; exact capE_clash
    iexfalso; iapply hcl $$ HW HW'
  have hI0 := hL.inv
  have hP := hI0.part
  have hkO : End.show s c ∈ ls.st.O := by rw [hO'0]; simp
  have hko : End.show s c ∉ o' := Finset.disjoint_singleton_right.1 hd'
  obtain ⟨i, c₀, f, hi0, hks, hkc, hst⟩ := show_stored (st := ls.nv.st) hL.base.inv hkO
  have hi : ls.st.get s = some i := hi0
  replace hst : i.stage = .stored c₀ f := by
    rcases hst with h | ⟨-, hr, -⟩
    · exact h
    · change s ∈ ls.st.rt at hr; rw [hr0] at hr; cases hr
  have hc₀ : c₀ = c := hkc ▸ hL.base.exactAll s i c₀ f hi0 (.inl hst)
  subst hc₀
  have he : i.keyEnd s = .show s c₀ := by simp [Isl.keyEnd, hks, hkc]
  have hpre : ls.st.GOutPre s i c₀ f :=
    ⟨hal, hi, hst, show Port.toks s i .key ⊆ ls.st.O by simp [Port.toks, he, hkO], hks, hr0⟩
  have hins : ∀ e, e ∈ f → ls.nv.st.InFp e s := fun e he' => ⟨i, hi0, by simp [Isl.fp, Stage.fp, hst, he']⟩
  have hbO : End.busy s ∉ ls.st.O := fun h' => by
    obtain ⟨j, hj, ho⟩ := (hP.busy_out s).1.1 h'
    change ls.st.get s = some j at hj
    rw [hi] at hj; cases hj; rw [hst] at ho; cases ho
  have hbf : End.busy s ∉ f := Laws.fits_nobusy s (hI0.bound s i c₀ f hi0 (.inl hst)).2
  have hog : Disjoint o' (f ∪ {End.busy s}) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_singleton_right]
    refine ⟨Finset.disjoint_right.2 fun e hef heo => hP.disjO e s (hins e hef) (by show e ∈ ls.st.O; rw [hO'0]; simp [heo]),
      fun h' => hbO (by rw [hO'0]; simp [h'])⟩
  have hO' : (ls.st.take s i .key c₀ f).O = o' ∪ (f ∪ {End.busy s}) := by
    show ls.st.O \ Port.toks s i .key ∪ Port.release f .key ∪ (if Port.keeps (C := C) .key then {.busy s} else ∅) = _
    simp only [Port.toks, Port.release, Port.keeps, he, hO'0, ite_true]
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
      rw [hi] at hj; cases hj
      rcases h4 with ⟨-, -, h4⟩ | ⟨h4, -⟩
      · rw [hst] at h4; cases h4
      · cases h4
  set pin : Pin W C := ⟨i, c₀, f, ls.st.w⟩
  set i' : Isl C := { i with stage := Port.after c₀ f (.key : Port C), keyed := Port.keyedAfter i.keyed (.key : Port C) }
  set ls' : LSt W C := { ls with st := ls.st.take s i .key c₀ f, ep := ls.ep + 1, opn := s :: ls.opn }
  have htab : (ls.st.take s i .key c₀ f).tab = (ls.st.set s i').tab := rfl
  have htabN : (ls.st.take s i .key c₀ f).tab = (ls.nv.st.set s i').tab := rfl
  have hA' : Agree ls'.st (insert H (s.hk false) pin) V := ⟨fun t r q hq => by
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
  have hc' : contents interp ls.st.w ls.st ⊢ contents interp ls.st.w ls'.st ∗ interp c₀ ls.st.w f :=
    sep_emp.2.trans hc
  icases hc' $$ Hc with ⟨Hc, Hi⟩
  ihave HXG := (hX P_O _ _ _ hL hpre hkc (by rw [he]; exact hdsP) (hO ▸ Finset.subset_union_right)) $$ [HX HG0]
  · iframe
  imod HXG with ⟨HX, HG'⟩
  have hXc : RegX.XP (GF := GF) P_O (ls.st.take s i .key c₀ f) ⊢ RegX.XP P_O ls'.st := .rfl
  icases hXc $$ HX with HX
  imod ghost_map_insert (s.hk false) pin hnone $$ HH with ⟨HH, Hh⟩
  have hW0 : WrN (GF := GF) (C := C) ls.ep ls.opn ⊢ ghost_map_elem (RegLG.γE GF (C := C)) (DFrac.own 1) 0 (ls.ep, ls.opn) :=
    .rfl
  have hW1 : ghost_map_elem (RegLG.γE GF (C := C)) (DFrac.own 1) 0 (ls.ep + 1, s :: ls.opn) ⊢
      WrN (GF := GF) (C := C) (ls.ep + 1) (s :: ls.opn) := .rfl
  icases hW0 $$ HW with HW
  imod ghost_map_update (ls.ep + 1, s :: ls.opn) $$ HE HW with ⟨HE, HW⟩
  icases hW1 $$ HW with HW
  imod ghost_map_update (ls.ep + 1, ([] : List Slot)) $$ HE Hrt with ⟨HE, Hrt⟩
  have hdo' : Disjoint o (f ∪ {End.busy s}) := (Finset.disjoint_union_left.1 hog).1
  have hdP' : Disjoint P_O (f ∪ {End.busy s}) := (Finset.disjoint_union_left.1 hog).2
  imodintro
  iexists f ∪ {End.busy s}
  isplitl []
  · ipureintro; exact hdo'
  isplitl [HH HV HZ HJ HE Hrt HX Hc]
  · iexists ls', P_O, insert H (s.hk false) pin, V, Z, J, insert (insert E 0 (ls.ep + 1, s :: ls.opn)) 1 (ls.ep + 1, [])
    iframe HH HV HZ HJ HE HX Hc
    isplitl []
    · ipureintro
      refine ⟨rfl, ?_, Finset.disjoint_union_left.2 ⟨hdoP, hdP'.symm⟩, theorem_N hL (.gout _ _ _ _ hpre), hA', hI, hF, ?_, ?_⟩
      · show (ls.st.take s i .key c₀ f).O = _; rw [hO']; ext e; simp only [o', Finset.mem_union]; tauto
      · rw [LawfulPartialMap.get?_insert, ite_eq_right (by decide), LawfulPartialMap.get?_insert, ite_eq_left rfl]
      · rw [LawfulPartialMap.get?_insert, ite_eq_left rfl]; show _ = some (_, ls.st.rt); rw [hr0]
    · ileft
      isplitl []
      · ipureintro; show ls.st.rt = []; exact hr0
      · iexact Hrt
  · iapply (exists_at (Φ := fun pin : Pin W C => iprop(⌜pin.isl.kind = .show ∧ pin.isl.code = c₀⌝ ∧
        ((fun f => iprop(interp c₀ ls.st.w f ∗ G' f ∗ WrN (GF := GF) (C := C) (ls.ep + 1) (s :: ls.opn)) :
          LPropI GF C) ∗ Hole s pin)))).mpr
    iexists pin
    rw [and_at, pure_at]
    isplitr
    · ipureintro; exact ⟨hks, hkc⟩
    · iapply (sep_intro_at (P := (fun f => iprop(interp c₀ ls.st.w f ∗ G' f ∗
          WrN (GF := GF) (C := C) (ls.ep + 1) (s :: ls.opn)) : LPropI GF C)) (Q := Hole s pin) (f₁ := f)
        (f₂ := {End.busy s}) rfl (Finset.disjoint_singleton_right.2 hbf))
      isplitl [Hi HG' HW]
      · iframe
      rw [Hole, tok_at]
      isplitr
      · ipureintro; rfl
      · iexact Hh

end Lodger

end BorrowCheck.BL.Islands2
