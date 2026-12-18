module

public import BorrowCheck.BL.Logic.ModelLdBrkOut

@[expose] public section

/-! I-13 `show_in` on the registry with reads: the step (G-in), kept by THEOREM N. The premise `same` is asked at the
    log in hand (`finOf Zs`, the deaths `Ds`); `fin_lookup_listL` puts it inside the registry's log `RegLog J`. The
    writer's token gives the stack `s :: S` (CAP) and comes back at `S`; the hole is closed, the shown key returned at
    the new code. The extra invariant moves by the hypothesis `hX`. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (fits)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  [RegLG GF C] [Liens W C]

/-- The log entries in hand. -/
def evFinL (Zs : List (Slot × C × Finset (End C))) : IProp GF :=
  iprop([∗list] z ∈ Zs, FinM (GF := GF) (W := W) z.1 z.2.1 z.2.2)

instance evFinL_persistent {Zs : List (Slot × C × Finset (End C))} : Persistent (evFinL (GF := GF) (W := W) Zs) := by
  unfold evFinL; infer_instance

theorem fin_lookup_listL {J : NMap (Slot × C × Finset (End C))} :
    ∀ {Zs : List (Slot × C × Finset (End C))},
    ⊢ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J -∗ evFinL (GF := GF) (W := W) Zs -∗
      ⌜∀ t c, IslandsI.finOf Zs t c → Seat.LJ (IssF J) t c⌝ ∗ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J
  | [] => by
    iintro HJ -
    iframe HJ
    ipureintro
    rintro t c ⟨f, hf⟩
    cases hf
  | z :: Zs => by
    iintro HJ HZ
    have hc : evFinL (GF := GF) (W := W) (z :: Zs) ⊢
        FinM (GF := GF) (W := W) z.1 z.2.1 z.2.2 ∗ evFinL (GF := GF) (W := W) Zs := by
      unfold evFinL; exact BigSepL.bigSepL_cons.1
    icases hc $$ HZ with ⟨Hz, HZs⟩
    icases (fin_lookup (x := z)) $$ HJ Hz with ⟨%h1, HJ⟩
    icases (fin_lookup_listL (J := J) (Zs := Zs)) $$ HJ HZs with ⟨%h2, HJ⟩
    iframe HJ
    ipureintro
    rintro t c ⟨f, hf⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨f, h1⟩
    · exact h2 t c ⟨f, hf⟩

variable [Laws W C] [LienLaws W C] {interp : C → W → LPropI GF C}

/-- I-13 SHOW-IN, the step (G-in). -/
theorem show_in_lawLR {w : W} {n : Nat} {S : List Slot} {s : Slot} {pin : Pin W C} {c' : C}
    {Zs : List (Slot × C × Finset (End C))} {Ds : List Atom} (hk : pin.isl.kind = .show)
    (hDs : ∀ a ∈ Ds, dead w a) (hsame : Liens.same (W := W) (IslandsI.finOf Zs) (· ∈ Ds) pin.isl.code c')
    {Q : LPropI GF C} {G0 : Finset (End C) → IProp GF} {G' : IProp GF}
    (hQ : ∀ f, Q f ⊢ iprop(⌜fits (W := W) c' f⌝ ∧ (interp c' w f ∗ G0 f ∗
      (WrN (GF := GF) (C := C) n (s :: S) ∗ evFinL (GF := GF) (W := W) Zs))))
    (hX : ∀ (P_O : Finset (End C)) (ls : LSt W C) (i : Isl C) (f' : Finset (End C)),
      LInvV ls → ls.st.GInPre ls.Lg s i c' f' → i.code = pin.isl.code → Disjoint f' P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ∗ G0 f' ∗ interp c' ls.st.w f' ⊢
        |==> (RegX.XP P_O (ls.st.put s i .key c' c' f') ∗ G' ∗ interp c' ls.st.w f')) :
    (iprop(Hole s pin ∗ Q) : LPropI GF C) ⊢
      updLR interp w (tok (End.show s c') iprop(G' ∗ WrN (GF := GF) (C := C) n S ∗ evFinL (GF := GF) (W := W) Zs)) := by
  refine UpdG_of fun o g hd => sep_comm.1.trans (sep_frame_elim fun g₁ f' hg hd' => ?_)
  rw [Hole, tok_at]
  unfold RegLR
  iintro ⟨⟨⟨%hg₁, Hh⟩, Hi⟩, %ls, %P_O, %H, %V, %Z, %J, %E, %h, HH, HV, HZ, HJ, HE, HGR, Hc, HX⟩
  subst hg₁ hg
  icases (hQ f') $$ Hi with ⟨%hfits, Hi, HG0, HW, #HZs⟩
  icombine HH Hh gives %hH
  obtain ⟨rfl, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := h
  have hdoP : Disjoint o P_O := (Finset.disjoint_union_left.1 hdP).1
  have hdgP : Disjoint ({End.busy s} ∪ f') P_O := (Finset.disjoint_union_left.1 hdP).2
  have hdf'P : Disjoint f' P_O := (Finset.disjoint_union_left.1 hdgP).2
  set o' : Finset (End C) := o ∪ P_O
  have hd_all : Disjoint o' ({End.busy s} ∪ f') := Finset.disjoint_union_left.2 ⟨hd, hdgP.symm⟩
  have hO'0 : ls.st.O = o' ∪ ({End.busy s} ∪ f') := by rw [hO]; ext e; simp only [o', Finset.mem_union]; tauto
  icases (wr_agree (GF := GF) (C := C)) $$ HE HW with ⟨%hn, HE, HW⟩
  rw [hE0] at hn
  obtain ⟨hn, hS⟩ := Prod.mk.inj (Option.some.inj hn)
  subst hn
  icases (fin_lookup_listL (J := J) (Zs := Zs)) $$ HJ HZs with ⟨%hZs, HJ⟩
  have hI0 := hL.inv
  have hP := hI0.part
  obtain ⟨i, hi0, hic, hip, hstg⟩ := hA.hole s false pin hH
  have hi : ls.st.get s = some i := hi0
  obtain ⟨hik, hop⟩ : i.kind = pin.isl.kind ∧ i.stage = .opened := by
    rcases hstg with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · cases h
  have hks : i.kind = .show := hik.trans hk
  have hbf : End.busy s ∉ f' := Finset.disjoint_singleton_left.1 hd'
  have hfO : f' ⊆ ls.st.O.erase (.busy s) := fun e he => by
    rw [Finset.mem_erase, hO'0]
    exact ⟨fun h => hbf (h ▸ he), by simp [he]⟩
  have hsm : Liens.same (W := W) ls.Lg (dead ls.st.w) i.code c' := by
    rw [hic]
    refine LienLaws.same_mono (fun t c h => ?_) (fun a h => hDs a h) hsame
    show Seat.LJ ls.F t c
    rw [hF]; exact hZs t c h
  have hpre : ls.st.GInPre ls.Lg s i c' f' := ⟨hi, hop, hfO, hfits, hks, hsm⟩
  set i' : Isl C := { i with code := Port.newCode c' i.code (.key : Port C), stage := .stored c' f' }
  set ls' : LSt W C := { ls with st := ls.st.put s i .key c' c' f', opn := ls.opn.erase s }
  have hke : i'.keyEnd s = End.show s c' := by simp [Isl.keyEnd, i', hks, Port.newCode]
  have hnl : End.show s c' ∉ ls.st.O := fun h' => by
    obtain ⟨j, c₀, f₀, hj, -, -, hst⟩ := show_stored (st := ls.nv.st) hL.base.inv h'
    change ls.st.get s = some j at hj
    rw [hi] at hj; cases hj
    rcases hst with h | ⟨h, -⟩ <;> rw [hop] at h <;> cases h
  have hog : Disjoint o' {End.show s c'} :=
    Finset.disjoint_singleton_right.2 fun h => hnl (by rw [hO'0]; simp [h])
  have hO' : ls'.st.O = o' ∪ {End.show s c'} := by
    show (ls.st.O.erase (.busy s)) \ Port.release f' .key ∪ Port.back (i'.keyEnd s) .key = _
    simp only [Port.release, Port.back, hke, hO'0]
    congr 1
    ext e
    have h1 : e ∈ o' → e ∉ {End.busy s} ∪ f' := fun h => Finset.disjoint_left.1 hd_all h
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton] at h1 ⊢
    tauto
  have htab : (ls.st.put s i .key c' c' f').tab = (ls.st.set s i').tab := rfl
  have htabN : (ls.st.put s i .key c' c' f').tab = (ls.nv.st.set s i').tab := rfl
  have hA' : Agree ls'.st (delete H (s.hk false)) V := ⟨fun t r q hq => by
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
  have hc' : contents interp ls.st.w ls.st ∗ interp c' ls.st.w f' ⊢ contents interp ls.st.w ls'.st :=
    hc.trans sep_emp.1
  have hGL : GateLR (GF := GF) ls ⊢ GateLR ls' := .rfl
  icases hGL $$ HGR with HGR
  imod ghost_map_delete (s.hk false) pin $$ HH Hh with HH
  have hW0 : WrN (GF := GF) (C := C) ls.ep (s :: S) ⊢
      ghost_map_elem (RegLG.γE GF (C := C)) (DFrac.own 1) 0 (ls.ep, s :: S) := .rfl
  have hW1 : ghost_map_elem (RegLG.γE GF (C := C)) (DFrac.own 1) 0 (ls.ep, S) ⊢
      WrN (GF := GF) (C := C) ls.ep S := .rfl
  icases hW0 $$ HW with HW
  imod ghost_map_update (ls.ep, S) $$ HE HW with ⟨HE, HW⟩
  icases hW1 $$ HW with HW
  have hP1 : iprop(G' ∗ WrN (GF := GF) (C := C) ls.ep S ∗ evFinL (GF := GF) (W := W) Zs) ⊢
      (tok (End.show s c') iprop(G' ∗ WrN (GF := GF) (C := C) ls.ep S ∗ evFinL (GF := GF) (W := W) Zs) : LPropI GF C)
        {End.show s c'} := and_intro (pure_intro rfl) .rfl
  ihave HXG := (hX P_O _ _ _ hL hpre hic hdf'P (hO ▸ Finset.subset_union_right)) $$ [HX HG0 Hi]
  · iframe
  imod HXG with ⟨HX, HG', Hi⟩
  have hXc : RegX.XP (GF := GF) P_O (ls.st.put s i .key c' c' f') ⊢ RegX.XP P_O ls'.st := .rfl
  icases hXc $$ HX with HX
  have hS' : ls.opn.erase s = S := by rw [hS]; exact List.erase_cons_head s S
  have hdo' : Disjoint o {End.show s c'} := (Finset.disjoint_union_left.1 hog).1
  have hdP' : Disjoint P_O {End.show s c'} := (Finset.disjoint_union_left.1 hog).2
  imodintro
  iexists {End.show s c'}
  isplitl []
  · ipureintro; exact hdo'
  isplitl [HH HV HZ HJ HE HGR HX Hc Hi]
  · iexists ls', P_O, delete H (s.hk false), V, Z, J, insert E 0 (ls.ep, S)
    iframe HH HV HZ HJ HE HGR HX
    isplitr
    · ipureintro
      refine ⟨rfl, ?_, Finset.disjoint_union_left.2 ⟨hdoP, hdP'.symm⟩, theorem_N hL (.gin _ _ _ _ hpre), hA', hI, hF, ?_, ?_⟩
      · rw [hO']; ext e; simp only [o', Finset.mem_union]; tauto
      · rw [LawfulPartialMap.get?_insert, ite_eq_left rfl]; show _ = some (_, ls.opn.erase s); rw [hS']
      · rw [LawfulPartialMap.get?_insert, ite_eq_right (by decide)]; exact hE1
    · iapply hc'; iframe
  · iapply hP1
    iframe
    iexact HZs

end Lodger

end BorrowCheck.BL.Islands2
