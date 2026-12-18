module

public import BorrowCheck.BL.Logic.ModelLdOwnLift
public import BorrowCheck.BL.Logic.RegINormX

@[expose] public noncomputable section

/-! `norm` on `RegLR`: the registry counted by the islands not gone (`RegLRN`); an opening at a dead end is one
    `LStep.take` (claim or shown port), certified (`FinO t (some x)`) or not; the loop of `norm_loopX` over it. -/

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

def RegLRN (w : W) (O : Finset (End C)) (n : Nat) : IProp GF :=
  iprop(∃ (ls : LSt W C) (P_O : Finset (End C)) (H : NMap (Pin W C)) (V : NMap C) (Z : NMap (Ct C))
      (J : NMap (Slot × C × Finset (End C))) (E : NMap (Nat × List Slot)),
    ⌜ls.st.w = w ∧ ls.st.O = O ∪ P_O ∧ Disjoint O P_O ∧ LInvV ls ∧ Agree ls.st H V ∧ ls.I = IssI Z ∧ ls.F = IssF J ∧
      get? E 0 = some (ls.ep, ls.opn) ∧ get? E 1 = some (ls.ep, ls.st.rt) ∧ ls.st.live = n⌝ ∗
    ghost_map_auth (RegG.γH GF) (DFrac.own 1) H ∗ ghost_map_auth (RegG.γV GF) (DFrac.own 1) V ∗
    ghost_map_auth (RegLG.γI GF) (DFrac.own 1) Z ∗ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J ∗
    ghost_map_auth (RegLG.γE GF) (DFrac.own 1) E ∗ GateLR (GF := GF) ls ∗ contents interp w ls.st ∗
    RegX.XP P_O ls.st)

variable {interp}

theorem regLR_regLRN {w : W} {O : Finset (End C)} : RegLR interp w O ⊢ ∃ n, RegLRN interp w O n := by
  unfold RegLR RegLRN
  iintro ⟨%ls, %P_O, %H, %V, %Z, %J, %E, %h, HR⟩
  iexists ls.st.live, ls, P_O, H, V, Z, J, E
  isplitl []
  · ipureintro; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2, rfl⟩
  · iexact HR

theorem regLRN_regLR {w : W} {O : Finset (End C)} {n : Nat} : RegLRN interp w O n ⊢ RegLR interp w O := by
  unfold RegLR RegLRN
  iintro ⟨%ls, %P_O, %H, %V, %Z, %J, %E, %h, HR⟩
  iexists ls, P_O, H, V, Z, J, E
  isplitl []
  · ipureintro; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
  · iexact HR

/-- A step of the table that keeps the route, on the counted registry. -/
theorem regLRN_step {w : W} {O : Finset (End C)} {n : Nat} {A : IProp GF}
    {Φ : Finset (End C) → Nat → IProp GF}
    (h : ∀ (P_O : Finset (End C)) (ls : LSt W C) (H : NMap (Pin W C)) (V : NMap C)
        (J : NMap (Slot × C × Finset (End C))),
      ls.st.w = w → ls.st.O = O ∪ P_O → Disjoint O P_O → LInvV ls → Agree ls.st H V → ls.F = IssF J →
      ls.st.live = n →
      ⊢ ghost_map_auth (RegG.γH GF) (DFrac.own 1) H -∗ ghost_map_auth (RegG.γV GF) (DFrac.own 1) V -∗
        ghost_map_auth (RegG.γF GF) (DFrac.own 1) J -∗ contents interp w ls.st -∗ RegX.XP P_O ls.st -∗ A -∗
        |==> ∃ (st' : St W C) (O' : Finset (End C)) (H' : NMap (Pin W C)) (V' : NMap C)
            (J' : NMap (Slot × C × Finset (End C))),
          ⌜LStep ls (ls.withSt st') ∧ st'.w = w ∧ st'.O = O' ∪ P_O ∧ Disjoint O' P_O ∧
            st'.rt = ls.st.rt ∧ Agree st' H' V' ∧ IssF J' = IssF J⌝ ∗
          ghost_map_auth (RegG.γH GF) (DFrac.own 1) H' ∗ ghost_map_auth (RegG.γV GF) (DFrac.own 1) V' ∗
          ghost_map_auth (RegG.γF GF) (DFrac.own 1) J' ∗ contents interp w st' ∗ RegX.XP P_O st' ∗ Φ O' st'.live) :
    RegLRN interp w O n ∗ A ⊢ |==> ∃ (O' : Finset (End C)) (m : Nat), RegLRN interp w O' m ∗ Φ O' m := by
  unfold RegLRN
  iintro ⟨⟨%ls, %P_O, %H, %V, %Z, %J, %E, %hh, HH, HV, HZ, HJ, HE, HGR, Hc, HX⟩, HA⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE, hE1, hn⟩ := hh
  imod (h P_O ls H V J hw hO hdP hL hA hF hn) $$ HH HV HJ Hc HX HA with
    ⟨%st', %O', %H', %V', %J', %hh, HH, HV, HJ, Hc, HX, HY⟩
  obtain ⟨hst, hw', hO', hdP', hrt, hA', hJ'⟩ := hh
  have hG : GateLR (GF := GF) ls ⊢ GateLR (ls.withSt st') := by
    have e : (ls.withSt st').st.rt = ls.st.rt := hrt
    unfold GateLR; rw [e]; exact .rfl
  have hc : contents interp w st' ⊢ contents interp w (ls.withSt st').st := .rfl
  have hx : RegX.XP (GF := GF) P_O st' ⊢ RegX.XP P_O (ls.withSt st').st := .rfl
  icases hG $$ HGR with HGR
  icases hc $$ Hc with Hc
  icases hx $$ HX with HX
  imodintro
  iexists O', st'.live
  iframe HY
  iexists ls.withSt st', P_O, H', V', Z, J', E
  iframe HH HV HZ HJ HE HGR Hc HX
  ipureintro
  exact ⟨hw', hO', hdP', theorem_N hL hst, hA', hI, hF.trans hJ'.symm, hE,
    by show get? E 1 = some (ls.ep, st'.rt); rw [hrt]; exact hE1, rfl⟩

/-- An optional final certificate of an island. -/
def FinO (t : Slot) : Option (C × Finset (End C)) → IProp GF
  | none => iprop(emp)
  | some x => FinM (GF := GF) (W := W) t x.1 x.2

theorem finO_lookup {J : NMap (Slot × C × Finset (End C))} {t : Slot} {K : Option (C × Finset (End C))} :
    ghost_map_auth (RegG.γF GF) (DFrac.own 1) J ∗ FinO (GF := GF) (W := W) t K ⊢
      ⌜∀ x, K = some x → (t, x.1, x.2) ∈ IssF J⌝ ∗ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J := by
  cases K with
  | none =>
    iintro ⟨HJ, -⟩
    iframe HJ
    ipureintro; intro x h; cases h
  | some x =>
    unfold FinO
    iintro ⟨HJ, Hf⟩
    icases (fin_lookup (x := (t, x.1, x.2))) $$ HJ Hf with ⟨%hm, HJ⟩
    iframe HJ
    ipureintro; intro y h; cases h; exact hm

/-- A pull at the counted registry: `LStep.take` at the claim; the count drops. -/
theorem pull_regLRN {w : W} {o : Finset (End C)} {n : Nat} {s : Slot} {p : C} (hdd : dead w s.atom)
    (hd : Disjoint o {End.claim s p}) {G0 : IProp GF} {G' : C → Finset (End C) → IProp GF}
    {K : Option (C × Finset (End C))}
    (hX : ∀ (P_O : Finset (End C)) (ls : LSt W C) (i : Isl C) (c₀ : C) (f : Finset (End C)), LInvV ls →
      ls.st.TakePre s i .claim c₀ f → i.prom = p → Disjoint (Port.toks s i .claim) P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ∗ G0 ⊢ |==> (RegX.XP P_O (ls.st.take s i .claim c₀ f) ∗ G' c₀ f)) :
    RegLRN interp w (o ∪ {End.claim s p}) n ∗ (FinO (GF := GF) (W := W) s K ∗ G0) ⊢
      |==> ∃ (c₀ : C) (f : Finset (End C)) (m : Nat),
        ⌜Disjoint o f ∧ m < n ∧ ∀ x, K = some x → x = (c₀, f)⌝ ∗
        RegLRN interp w (o ∪ f) m ∗ (interp c₀ w f ∗ G' c₀ f ∗ SatCert w p c₀) := by
  refine (regLRN_step (Φ := fun O' m => iprop(∃ (c₀ : C) (f : Finset (End C)),
      ⌜O' = o ∪ f ∧ Disjoint o f ∧ m < n ∧ ∀ x, K = some x → x = (c₀, f)⌝ ∗
      (interp c₀ w f ∗ G' c₀ f ∗ SatCert w p c₀))) ?_).trans (bupd_mono ?_)
  · intro P_O ls H V J hw hO hdP hL hA hF hn
    subst hw hn
    iintro HH HV HJ Hc HX ⟨HK, HG0⟩
    icases finO_lookup $$ [HJ HK] with ⟨%hm, HJ⟩
    · iframe
    have hI0 := hL.inv
    have hP := hI0.part
    have hcO : End.claim s p ∈ ls.st.O := by rw [hO]; simp
    have hko : End.claim s p ∉ o := Finset.disjoint_singleton_right.1 hd
    have hdoP : Disjoint o P_O := (Finset.disjoint_union_left.1 hdP).1
    have hkcP : End.claim s p ∉ P_O := Finset.disjoint_singleton_left.1 (Finset.disjoint_union_left.1 hdP).2
    obtain ⟨i, hi0, hip, hig, hik⟩ := hP.claim_agree s p (.inl hcO)
    have hi : ls.st.get s = some i := hi0
    obtain ⟨c₀, f, hst⟩ : ∃ c₀ f, i.stage = .stored c₀ f := by
      rcases hs : i.stage with ⟨c₀, f⟩ | _ | ⟨c₀, f⟩ | _
      · exact ⟨c₀, f, rfl⟩
      · exact absurd hdd (hP.out_alive s i hi0 hs)
      · rcases reading_entry hI0 hi0 hs with ⟨h, -⟩ | ⟨-, hd⟩ | ⟨⟨x, hx⟩, -⟩
        · exact absurd h hik
        · exact absurd hdd (hd.resolve_right hik)
        · rw [hip] at hx; exact absurd hcO (hP.disjO _ x hx)
      · exact absurd hs hig
    have hK : ∀ x, K = some x → x = (c₀, f) := by
      intro x hx
      obtain ⟨j, hj, hg | ⟨-, hc⟩⟩ := hL.base.log.2 s x.1 x.2 (show (s, x.1, x.2) ∈ ls.F by rw [hF]; exact hm x hx) <;>
        change ls.st.get s = some j at hj <;> rw [hi] at hj <;> cases hj
      · rw [hst] at hg; cases hg
      · obtain ⟨h₁, h₂⟩ := Seat.HS.unique (.inl hst) hc
        exact Prod.ext h₁ h₂
    obtain ⟨R, hR, hle⟩ := deadSat hL.base.inv hL.base.exactAll hi (.inl hst) hdd hik
    obtain ⟨Ds, hDs, hR'⟩ := Laws.unf_fin hR
    have hpre : ls.st.TakePre s i .claim c₀ f :=
      ⟨hdd, hi, hst, hik, show Port.toks s i .claim ⊆ ls.st.O by simp [Port.toks, hip, hcO]⟩
    have hins : ∀ e, e ∈ f → ls.nv.st.InFp e s := fun e he' => ⟨i, hi0, by simp [Isl.fp, Stage.fp, hst, he']⟩
    have hog : Disjoint o f :=
      Finset.disjoint_right.2 fun e hef heo => hP.disjO e s (hins e hef) (by show e ∈ ls.st.O; rw [hO]; simp [heo])
    have hdfP : Disjoint f P_O :=
      Finset.disjoint_left.2 fun e hef heP => hP.disjO e s (hins e hef) (by show e ∈ ls.st.O; rw [hO]; simp [heP])
    have hdP' : Disjoint (o ∪ f) P_O := Finset.disjoint_union_left.2 ⟨hdoP, hdfP⟩
    have hO' : (ls.st.take s i .claim c₀ f).O = (o ∪ f) ∪ P_O := by
      show ls.st.O \ Port.toks s i .claim ∪ Port.release f .claim ∪
        (if Port.keeps (C := C) .claim then {.busy s} else ∅) = _
      simp only [Port.toks, Port.release, Port.keeps, hip, hO, Bool.false_eq_true, ite_false, Finset.union_empty]
      ext e
      have h1 : e ∈ o → e ≠ End.claim s p := fun h e' => hko (e' ▸ h)
      have h2 : e ∈ P_O → e ≠ End.claim s p := fun h e' => hkcP (e' ▸ h)
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at h1 h2 ⊢
      tauto
    set i' : Isl C := { i with stage := Port.after c₀ f (.claim : Port C), keyed := Port.keyedAfter i.keyed (.claim : Port C) }
    have htabN : (ls.st.take s i .claim c₀ f).tab = (ls.nv.st.set s i').tab := rfl
    have htab : (ls.st.take s i .claim c₀ f).tab = (ls.st.set s i').tab := rfl
    have hA' : Agree (ls.st.take s i .claim c₀ f) H V := ⟨fun t r q hq => by
      obtain ⟨j, hj, h⟩ := hA.hole t r q hq
      by_cases ht : t = s
      · subst ht; rw [hi] at hj; cases hj
        rcases h.2.2 with ⟨-, -, h4⟩ | ⟨-, h4, -⟩ <;> rw [hst] at h4 <;> cases h4
      · exact ⟨j, by rw [St.get_upd hi htab, ite_eq_right ht]; exact hj, h⟩, hA.view⟩
    have hc := contents_upd (interp := interp) (w := ls.st.w) hP hi0 htabN
    have hci : cont interp ls.st.w (some i) = interp c₀ ls.st.w f := by simp [cont, hst]
    have hci' : cont interp ls.st.w (some i') = emp := by simp [cont, i', Port.after]
    rw [hci, hci'] at hc
    have hc' : contents interp ls.st.w ls.st ⊢ contents interp ls.st.w (ls.st.take s i .claim c₀ f) ∗
        interp c₀ ls.st.w f := sep_emp.2.trans hc
    icases hc' $$ Hc with ⟨Hc, Hi⟩
    have hdisT : Disjoint (Port.toks s i .claim) P_O := by
      simp only [Port.toks, hip]; exact Finset.disjoint_singleton_left.2 hkcP
    imod (hX P_O _ _ _ _ hL hpre hip hdisT (hO ▸ Finset.subset_union_right)) $$ [HX HG0] with ⟨HX, HG'⟩
    · iframe
    imod (fin_all (GF := GF) (W := W) (J := J)) $$ HJ with ⟨%J2, %Zs, %hJ2, HJ, HL⟩
    obtain ⟨hJ2, hZs⟩ := hJ2
    imodintro
    iexists ls.st.take s i .claim c₀ f, o ∪ f, H, V, J2
    iframe HH HV HJ Hc HX
    isplitl []
    · ipureintro; exact ⟨.take _ _ _ _ _ hpre, rfl, hO', hdP', rfl, hA', hJ2⟩
    · iexists c₀, f
      iframe Hi HG'
      isplitl []
      · ipureintro; exact ⟨rfl, hog, live_take_claim hpre, hK⟩
      · unfold SatCert
        iexists (R, Zs, Ds)
        iframe HL
        ipureintro
        exact ⟨Laws.unf_mono (fun _ _ ⟨g, hg⟩ => ⟨g, (hZs _).2 (hF ▸ hg)⟩) (fun _ h => h) hR', hip ▸ hle, hDs⟩
  · iintro ⟨%O', %m, HR, %c₀, %f, %h, HY⟩
    obtain ⟨rfl, h⟩ := h
    iexists c₀, f, m
    iframe HR HY
    ipureintro; exact h

/-- A `done` at the counted registry: `LStep.take` at the shown port; the count drops. -/
theorem done_regLRN {w : W} {o : Finset (End C)} {n : Nat} {s : Slot} {c : C} (hdd : dead w s.atom)
    (hd : Disjoint o {End.show s c}) {G0 : IProp GF} {G' : C → Finset (End C) → IProp GF}
    {K : Option (C × Finset (End C))}
    (hX : ∀ (P_O : Finset (End C)) (ls : LSt W C) (i : Isl C) (c₀ : C) (f : Finset (End C)), LInvV ls →
      ls.st.TakePre s i .shown c₀ f → i.code = c → Disjoint (Port.toks s i .shown) P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ∗ G0 ⊢ |==> (RegX.XP P_O (ls.st.take s i .shown c₀ f) ∗ G' c₀ f)) :
    RegLRN interp w (o ∪ {End.show s c}) n ∗ (FinO (GF := GF) (W := W) s K ∗ G0) ⊢
      |==> ∃ (c₀ : C) (f : Finset (End C)) (m : Nat),
        ⌜le w c₀ c ∧ Disjoint o f ∧ m < n ∧ ∀ x, K = some x → x = (c₀, f)⌝ ∗
        RegLRN interp w (o ∪ f) m ∗ (interp c₀ w f ∗ G' c₀ f) := by
  refine (regLRN_step (Φ := fun O' m => iprop(∃ (c₀ : C) (f : Finset (End C)),
      ⌜O' = o ∪ f ∧ le w c₀ c ∧ Disjoint o f ∧ m < n ∧ ∀ x, K = some x → x = (c₀, f)⌝ ∗
      (interp c₀ w f ∗ G' c₀ f))) ?_).trans (bupd_mono ?_)
  · intro P_O ls H V J hw hO hdP hL hA hF hn
    subst hw hn
    iintro HH HV HJ Hc HX ⟨HK, HG0⟩
    icases finO_lookup $$ [HJ HK] with ⟨%hm, HJ⟩
    · iframe
    have hI0 := hL.inv
    have hP := hI0.part
    have hkO : End.show s c ∈ ls.st.O := by rw [hO]; simp
    have hko : End.show s c ∉ o := Finset.disjoint_singleton_right.1 hd
    have hdoP : Disjoint o P_O := (Finset.disjoint_union_left.1 hdP).1
    have hksP : End.show s c ∉ P_O := Finset.disjoint_singleton_left.1 (Finset.disjoint_union_left.1 hdP).2
    obtain ⟨i, c₀, f, hi0, hks, hkc, hst⟩ := show_stored hI0 hkO
    have hi : ls.st.get s = some i := hi0
    replace hst : i.stage = .stored c₀ f := by
      rcases hst with h | ⟨-, -, hal⟩
      · exact h
      · exact absurd hdd hal
    have hK : ∀ x, K = some x → x = (c₀, f) := by
      intro x hx
      obtain ⟨j, hj, hg | ⟨-, hc⟩⟩ := hL.base.log.2 s x.1 x.2 (show (s, x.1, x.2) ∈ ls.F by rw [hF]; exact hm x hx) <;>
        change ls.st.get s = some j at hj <;> rw [hi] at hj <;> cases hj
      · rw [hst] at hg; cases hg
      · obtain ⟨h₁, h₂⟩ := Seat.HS.unique (.inl hst) hc
        exact Prod.ext h₁ h₂
    have hle : le ls.st.w c₀ c := hkc ▸ (hI0.bound s i c₀ f hi0 (.inl hst)).1
    have he : i.keyEnd s = .show s c := by simp [Isl.keyEnd, hks, hkc]
    have hpre : ls.st.TakePre s i .shown c₀ f :=
      ⟨hdd, hi, hst, hks, show Port.toks s i .shown ⊆ ls.st.O by simp [Port.toks, he, hkO]⟩
    have hins : ∀ e, e ∈ f → ls.nv.st.InFp e s := fun e he' => ⟨i, hi0, by simp [Isl.fp, Stage.fp, hst, he']⟩
    have hog : Disjoint o f :=
      Finset.disjoint_right.2 fun e hef heo => hP.disjO e s (hins e hef) (by show e ∈ ls.st.O; rw [hO]; simp [heo])
    have hdfP : Disjoint f P_O :=
      Finset.disjoint_left.2 fun e hef heP => hP.disjO e s (hins e hef) (by show e ∈ ls.st.O; rw [hO]; simp [heP])
    have hdP' : Disjoint (o ∪ f) P_O := Finset.disjoint_union_left.2 ⟨hdoP, hdfP⟩
    have hO' : (ls.st.take s i .shown c₀ f).O = (o ∪ f) ∪ P_O := by
      show ls.st.O \ Port.toks s i .shown ∪ Port.release f .shown ∪
        (if Port.keeps (C := C) .shown then {.busy s} else ∅) = _
      simp only [Port.toks, Port.release, Port.keeps, he, hO, Bool.false_eq_true, ite_false, Finset.union_empty]
      ext e
      have h1 : e ∈ o → e ≠ End.show s c := fun h e' => hko (e' ▸ h)
      have h2 : e ∈ P_O → e ≠ End.show s c := fun h e' => hksP (e' ▸ h)
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at h1 h2 ⊢
      tauto
    set i' : Isl C := { i with stage := Port.after c₀ f (.shown : Port C), keyed := Port.keyedAfter i.keyed (.shown : Port C) }
    have htab : (ls.st.take s i .shown c₀ f).tab = (ls.st.set s i').tab := rfl
    have htabN : (ls.st.take s i .shown c₀ f).tab = (ls.nv.st.set s i').tab := rfl
    have hA' : Agree (ls.st.take s i .shown c₀ f) H V := ⟨fun t r q hq => by
      obtain ⟨j, hj, h⟩ := hA.hole t r q hq
      by_cases ht : t = s
      · subst ht; rw [hi] at hj; cases hj
        rcases h.2.2 with ⟨-, -, h4⟩ | ⟨-, h4, -⟩ <;> rw [hst] at h4 <;> cases h4
      · exact ⟨j, by rw [St.get_upd hi htab, ite_eq_right ht]; exact hj, h⟩, hA.view⟩
    have hc := contents_upd (interp := interp) (w := ls.st.w) hP hi0 htabN
    have hci : cont interp ls.st.w (some i) = interp c₀ ls.st.w f := by simp [cont, hst]
    have hci' : cont interp ls.st.w (some i') = emp := by simp [cont, i', Port.after]
    rw [hci, hci'] at hc
    have hc' : contents interp ls.st.w ls.st ⊢ contents interp ls.st.w (ls.st.take s i .shown c₀ f) ∗
        interp c₀ ls.st.w f := sep_emp.2.trans hc
    icases hc' $$ Hc with ⟨Hc, Hi⟩
    have hdisT : Disjoint (Port.toks s i .shown) P_O := by
      simp only [Port.toks, he]; exact Finset.disjoint_singleton_left.2 hksP
    imod (hX P_O _ _ _ _ hL hpre hkc hdisT (hO ▸ Finset.subset_union_right)) $$ [HX HG0] with ⟨HX, HG'⟩
    · iframe
    imodintro
    iexists ls.st.take s i .shown c₀ f, o ∪ f, H, V, J
    iframe HH HV HJ Hc HX
    isplitl []
    · ipureintro; exact ⟨.take _ _ _ _ _ hpre, rfl, hO', hdP', rfl, hA', rfl⟩
    · iexists c₀, f
      iframe Hi HG'
      ipureintro; exact ⟨rfl, hle, hog, live_take_gone hpre rfl, hK⟩
  · iintro ⟨%O', %m, HR, %c₀, %f, %h, HY⟩
    obtain ⟨rfl, h⟩ := h
    iexists c₀, f, m
    iframe HR HY
    ipureintro; exact h

/-- A final certificate issued at a dead end of the counted registry (FIN-CLAIM / FIN-SHOW, a ghost step). -/
theorem issue_regLRN {w : W} {O : Finset (End C)} {n : Nat} {t : Slot} {q : C} {e : End C}
    (hdd : dead w t.atom) (he : e = End.claim t q ∨ e = End.show t q) (hm : e ∈ O) :
    RegLRN interp w O n ⊢ |==> ∃ (c : C) (f : Finset (End C)), ⌜e = End.show t q → c = q⌝ ∗
      RegLRN interp w O n ∗ FinM (GF := GF) (W := W) t c f := by
  unfold RegLRN
  iintro ⟨%ls, %P_O, %H, %V, %Z, %J, %E, %hh, HH, HV, HZ, HJ, HE, HG, Hc, HX⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE, hE1, hn⟩ := hh
  subst hw
  have hm' : e ∈ ls.st.O := hO ▸ Finset.mem_union_left _ hm
  have hx : ∃ c f, (e = End.show t q → c = q) ∧ LInvV { ls with F := insert (t, c, f) ls.F } := by
    rcases he with rfl | rfl
    · obtain ⟨ct, ft, -, hst⟩ := hL.fin_claim hm' hdd
      exact ⟨ct, ft, ⟨fun h => absurd h (by simp), theorem_N hL hst⟩⟩
    · obtain ⟨i, f, hi, hk, hc⟩ := hL.show_out hm'
      exact ⟨q, f, ⟨fun _ => rfl, lInvV_finShow hL ⟨hdd, i, hi, hk, hc⟩⟩⟩
  obtain ⟨c, f, hcq, hL'⟩ := hx
  imod (fin_issue' (GF := GF) (W := W) (t, c, f)) $$ HJ with ⟨%J', %hJ', HJ, Hf⟩
  have hGL : GateLR (GF := GF) ls ⊢ GateLR { ls with F := insert (t, c, f) ls.F } := .rfl
  icases hGL $$ HG with HG
  imodintro
  iexists c, f
  isplitl []
  · ipureintro; exact hcq
  iframe Hf
  iexists { ls with F := insert (t, c, f) ls.F }, P_O, H, V, Z, J', E
  iframe HH HV HZ HJ HE HG Hc HX
  ipureintro
  exact ⟨rfl, hO, hdP, hL', hA, hI, by rw [hJ', hF], hE, hE1, hn⟩

theorem deadEnd_openLR {w : W} {o : Finset (End C)} {n : Nat} {t : Slot} {q : C} {e : End C}
    (hdd : dead w t.atom) (he : e = End.claim t q ∨ e = End.show t q) (hd : Disjoint o {e})
    {Gc Gs : IProp GF} {G' : C → Finset (End C) → IProp GF} {K : Option (C × Finset (End C))}
    (hXc : ∀ (P_O : Finset (End C)) (ls : LSt W C) (i : Isl C) (c₀ : C) (f : Finset (End C)), LInvV ls →
      ls.st.TakePre t i .claim c₀ f → i.prom = q → Disjoint (Port.toks t i .claim) P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ∗ Gc ⊢ |==> (RegX.XP P_O (ls.st.take t i .claim c₀ f) ∗ G' c₀ f))
    (hXs : ∀ (P_O : Finset (End C)) (ls : LSt W C) (i : Isl C) (c₀ : C) (f : Finset (End C)), LInvV ls →
      ls.st.TakePre t i .shown c₀ f → i.code = q → Disjoint (Port.toks t i .shown) P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ∗ Gs ⊢ |==> (RegX.XP P_O (ls.st.take t i .shown c₀ f) ∗ G' c₀ f)) :
    RegLRN interp w (o ∪ {e}) n ∗ (FinO (GF := GF) (W := W) t K ∗
      (if e = End.claim t q then Gc else Gs)) ⊢
      |==> ∃ (c₀ : C) (f : Finset (End C)) (m : Nat),
        ⌜Disjoint o f ∧ m < n ∧ ∀ x, K = some x → x = (c₀, f)⌝ ∗
        RegLRN interp w (o ∪ f) m ∗ (interp c₀ w f ∗ G' c₀ f ∗ SatCert w q c₀) := by
  rcases he with rfl | rfl
  · simp only [↓reduceIte]
    exact pull_regLRN hdd hd hXc
  · have hne : End.show t q ≠ End.claim t q := by intro h; cases h
    simp only [hne, ↓reduceIte]
    iintro H
    imod (done_regLRN hdd hd hXs) $$ H with ⟨%c₀, %f, %m, %hm, HR, Hi, HG⟩
    imodintro
    iexists c₀, f, m
    isplitl []
    · ipureintro; exact hm.2
    iframe HR Hi HG
    iapply (satCert_of_le (GF := GF) hm.1)

end Lodger

end BorrowCheck.BL.Islands2
