module

public import BorrowCheck.BL.Logic.ModelLdBrk

@[expose] public section

/-! (lendShow) on the registry with reads, one step of the model kept by THEOREM N; inside a bracket, with the
    writer's token `WrN n S`, followed by the issue of the fresh island's ROOT at the epoch `n` (I-1 at `kx = 0`): the
    token comes back unchanged. -/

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

/-- (lendShow): a new island, shown at once, its content of its code. -/
theorem lend_show_lawLR {w : W} {a : Atom} {c : C} (ha : ¬ dead w a) {Q : LPropI GF C}
    {G0 : Finset (End C) → IProp GF} {G' : Slot → IProp GF}
    (hQ : ∀ f, Q f ⊢ iprop(⌜fits (W := W) c f⌝ ∧ (interp c w f ∗ G0 f)))
    (hX : ∀ (P_O : Finset (End C)) (ls : LSt W C) (f : Finset (End C)),
      LInvV ls → ls.st.LendPre a c c f → Disjoint f P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ∗ G0 f ∗ interp c ls.st.w f ⊢
        |==> (RegX.XP P_O (ls.st.lendShow a c f) ∗ G' ⟨a, ls.st.next⟩ ∗ interp c ls.st.w f)) :
    Q ⊢ updLR interp w iprop(∃ s : Slot, ⌜s.atom = a⌝ ∧ (tok (End.show s c) (G' s) ∗ View s c)) := by
  refine UpdG_of fun o f hd => ?_
  unfold RegLR
  iintro ⟨⟨%ls, %P_O, %H, %V, %Z, %J, %E, %h, HH, HV, HZ, HJ, HE, HGR, Hc, HX⟩, Hi⟩
  icases (hQ f) $$ Hi with ⟨%hfits, Hi, HG0⟩
  obtain ⟨rfl, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := h
  have hdoP : Disjoint o P_O := (Finset.disjoint_union_left.1 hdP).1
  have hdfP : Disjoint f P_O := (Finset.disjoint_union_left.1 hdP).2
  set o' : Finset (End C) := o ∪ P_O
  have hd_all : Disjoint o' f := Finset.disjoint_union_left.2 ⟨hd, hdfP.symm⟩
  have hO'0 : ls.st.O = o' ∪ f := by rw [hO]; ext e; simp only [o', Finset.mem_union]; tauto
  have hI0 := hL.inv
  set st := ls.st with hst
  set s : Slot := ⟨a, st.next⟩ with hs
  have hnone : st.get s = none := by
    by_contra h'
    exact absurd (hI0.part.ids_lt _ h') (lt_irrefl _)
  have hpre : st.LendPre a c c f :=
    ⟨ha, by rw [hO'0]; exact Finset.subset_union_right, hfits, Laws.le_refl _ _⟩
  set st₁ := st.lend a c c c f
  set i₀ : Isl C := ⟨.key .edit, c, c, .stored c f, true⟩
  have hi₀ : st₁.get s = some i₀ := by rw [St.get_lend, ite_eq_left rfl]
  have hO₁ : st₁.O = st.O \ f ∪ {End.key s .edit c c, End.claim s c} := rfl
  set st₂ := st₁.share s i₀
  have hnl : ∀ e, ls.nv.st.Loc e → e ≠ .key s .edit c c ∧ e ≠ .claim s c ∧ e ≠ .show s c := fun e hl =>
    ⟨fun h => hI0.part.loc_keyOf hl (by rw [h]; rfl) hnone,
     fun h => (by obtain ⟨j, hj, -⟩ := hI0.part.claim_agree s c (h ▸ hl); change st.get s = some j at hj
                  rw [hnone] at hj; cases hj),
     fun h => hI0.part.loc_keyOf hl (by rw [h]; rfl) hnone⟩
  have hoL : ∀ e, e ∈ o' → ls.nv.st.Loc e := fun e h => .inl (by show e ∈ ls.st.O; rw [hO'0]; simp [h])
  have hog : Disjoint o' {End.show s c} :=
    Finset.disjoint_singleton_right.2 fun h => (hnl _ (hoL _ h)).2.2 rfl
  have hO₂ : st₂.O = o' ∪ {End.show s c} := by
    show (st₁.O.erase (End.key s .edit c c)).erase (End.claim s c) ∪ {End.show s c} = _
    rw [hO₁, hO'0]
    ext e
    have h1 : e ∈ o' → e ∉ f := fun h => Finset.disjoint_left.1 hd_all h
    have h2 : e ∈ o' → e ≠ End.key s .edit c c := fun h => (hnl e (hoL e h)).1
    have h3 : e ∈ o' → e ≠ End.claim s c := fun h => (hnl e (hoL e h)).2.1
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  set i' : Isl C := { i₀ with kind := .show }
  have htab : st₂.tab = (st₁.set s i').tab := rfl
  have hget : ∀ t, t ≠ s → st₂.get t = st.get t := fun t ht => by
    rw [St.get_upd hi₀ htab, ite_eq_right ht, St.get_lend, ite_eq_right ht]
  obtain ⟨k, hnoneV⟩ := fresh_view V s.nat
  have hA' : Agree st₂ H (insert V (Nat.pair s.nat k) c) := ⟨fun t r q hq => by
    obtain ⟨j, hj, h⟩ := hA.hole t r q hq
    have ht : t ≠ s := fun e => by rw [e, hnone] at hj; cases hj
    exact ⟨j, by rw [hget t ht]; exact hj, h⟩, fun n q hq => by
    rw [LawfulPartialMap.get?_insert] at hq
    split_ifs at hq with ht
    · cases hq
      exact ⟨s, k, ht.symm, List.mem_cons_self⟩
    · obtain ⟨t, j, hn, hv⟩ := hA.view n q hq
      exact ⟨t, j, hn, List.mem_cons_of_mem _ hv⟩⟩
  have hct := contents_lend (interp := interp) (w := st.w) (p := c) hnone (c₁ := c) (c := c) (f := f)
  have hcont : contents interp st.w st₂ = contents interp st.w st₁ :=
    contents_congr (by rw [htab, St.set_fst]) fun t => by
      rw [St.get_upd hi₀ htab]
      by_cases ht : t = s
      · rw [ite_eq_left ht, ht, hi₀]; rfl
      · rw [ite_eq_right ht]
  have hcc : iprop(contents interp st.w st ∗ interp c st.w f) ⊢ contents interp ls.st.w (ls.withSt st₂).st := by
    show _ ⊢ contents interp st.w st₂
    rw [hcont]; exact sep_comm.1.trans hct
  have hGL : GateLR (GF := GF) ls ⊢ GateLR (ls.withSt st₂) := .rfl
  icases hGL $$ HGR with HGR
  imod ghost_map_insert_persist (Nat.pair s.nat k) c hnoneV $$ HV with ⟨HV, Hv⟩
  ihave HXG := (hX P_O _ _ hL hpre hdfP (hO ▸ Finset.subset_union_right)) $$ [HX HG0 Hi]
  · iframe
  imod HXG with ⟨HX, HG', Hi⟩
  have hXc : RegX.XP (GF := GF) P_O (st.lendShow a c f) ⊢ RegX.XP P_O (ls.withSt st₂).st := .rfl
  icases hXc $$ HX with HX
  have hdo' : Disjoint o {End.show s c} := (Finset.disjoint_union_left.1 hog).1
  have hdP' : Disjoint P_O {End.show s c} := (Finset.disjoint_union_left.1 hog).2
  imodintro
  iexists {End.show s c}
  isplitl []
  · ipureintro; exact hdo'
  isplitl [HH HV HZ HJ HE HGR Hc Hi HX]
  · iexists ls.withSt st₂, P_O, H, insert V (Nat.pair s.nat k) c, Z, J, E
    iframe HH HV HZ HJ HE HGR HX
    isplitr
    · ipureintro
      refine ⟨rfl, ?_, Finset.disjoint_union_left.2 ⟨hdoP, hdP'.symm⟩, theorem_N hL (.lendShow a c f hpre), hA', hI, hF, hE0, hE1⟩
      show st₂.O = _; rw [hO₂]; ext e; simp only [o', Finset.mem_union]; tauto
    · iapply hcc; iframe
  · iapply (exists_at (Φ := fun s : Slot => iprop(⌜s.atom = a⌝ ∧
        (tok (End.show s c) (G' s) ∗ View s c) : LPropI GF C))).mpr
    iexists s
    rw [and_at, pure_at]
    isplitr
    · ipureintro; rfl
    iapply (sep_intro_at (P := tok (End.show s c) (G' s)) (Q := View s c) (f₁ := {End.show s c}) (f₂ := ∅)
      (by simp) (by simp))
    isplitr [Hv]
    · rw [tok_at]
      isplit
      · ipureintro; rfl
      · iexact HG'
    · rw [View, embed_at]
      isplitr
      · ipureintro; rfl
      · iexists k; iexact Hv

end Lodger

end BorrowCheck.BL.Islands2
