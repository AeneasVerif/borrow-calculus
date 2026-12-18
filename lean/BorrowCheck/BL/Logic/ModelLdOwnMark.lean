module

public import BorrowCheck.BL.Logic.ModelLdOwnTake

@[expose] public noncomputable section

/-! The owner's `lend`, the retag of a key (`own_mark` / `own_unmark`, and `edit → inert` before a `drop`) on
    `RegLR`, one step each (`LStep.lend`, `LStep.retag`); `key_facts` and `own_dead` read off the invariant. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le settles)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  [RegLG GF C] [Liens W C] [Laws W C] [LienLaws W C] (interp : C → W → LPropI GF C)

/-- A key held changes its mode `m₀ → m` (the guard of `edit → inert` by readiness in every future). -/
theorem retag_lawLR {w : W} {s : Slot} {m₀ m : Mode} {c p : C} (hne : m₀ ≠ m)
    (hpre : match Kind.key m₀, m with
      | .key .edit, .inert => ∀ v, IWorld.le w v → Ready v (.key s .edit c p)
      | .key .inert, .edit => True
      | .key .edit, .own => ¬ dead w s.atom
      | .key .own, .edit => True
      | _, _ => False) {G0 G' : IProp GF}
    (hX : ∀ (P_O : Finset (End C)) (ls : LSt W C) (i : Isl C),
      ls.st.w = w → LInvV ls → i.kind = .key m₀ → ls.st.RetagPre s i m → i.keyEnd s ∉ P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ∗ G0 ⊢ |==> (RegX.XP P_O (ls.st.retag s i m) ∗ G')) :
    (tok (End.key s m₀ c p) G0 : LPropI GF C) ⊢ updLR interp w (tok (End.key s m c p) G') :=
  updLR_step interp fun o g P_O ls H V J hd hPO hw hO hL hA hF => by
    subst hw
    rw [tok_at]
    iintro HH HV HJ Hc HX ⟨%hg, HG0⟩
    subst hg
    have hP := hL.inv.part
    have hkO : End.key s m₀ c p ∈ ls.st.O := by rw [hO]; simp
    have hko : End.key s m₀ c p ∉ o := Finset.disjoint_singleton_right.1 hd
    obtain ⟨i, hi0, hkd, he, hop⟩ := hP.key_agree s m₀ c p (.inl hkO)
    have hi : ls.st.get s = some i := hi0
    have hk' : i.kind = .key m₀ ∧ i.code = c ∧ i.prom = p := by
      unfold Isl.keyEnd at he
      rcases hk : i.kind with (_ | _ | _) | _ <;> rw [hk] at he <;> simp_all
    obtain ⟨hk0, hkc, hkp⟩ := hk'
    have hpre0 : ls.st.RetagPre s i m := by
      refine ⟨hi, he ▸ hkO, ?_⟩
      simp only [hk0, hkc, hkp]
      cases m₀ <;> cases m <;> exact hpre
    have hpre1 : ls.st.RetagPreX ls.Lg s i m := St.RetagPre.toX hpre0 ls.Lg
    set st1 := ls.st.retag s i m
    set i1 : Isl C := { i with kind := .key m }
    have htab1 : st1.tab = (ls.st.set s i1).tab := rfl
    have hget : ∀ t, st1.get t = if t = s then some i1 else ls.st.get t := fun t => St.get_upd hi htab1 t
    have hnl : End.key s m c p ∉ ls.st.O := fun h' => by
      obtain ⟨h1, -⟩ := hP.keyEnd_eq hi0 (.inl h') rfl
      rw [he] at h1; cases h1; exact hne rfl
    have hO1 : st1.O = o ∪ {End.key s m c p} := by
      show ls.st.O.erase (i.keyEnd s) ∪ {.key s m i.code i.prom} = _
      rw [he, hkc, hkp, hO]
      ext e
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro (⟨hne', h | h⟩ | h)
        · exact .inl h
        · exact absurd h hne'
        · exact .inr h
      · rintro (h | h)
        · exact .inl ⟨fun e' => hko (e' ▸ h), .inl h⟩
        · exact .inr h
    have hA' : Agree st1 H V := ⟨fun t r q hq => by
      obtain ⟨j, hj, h⟩ := hA.hole t r q hq
      by_cases ht : t = s
      · subst ht; rw [hi] at hj; cases hj
        rcases h.2.2 with ⟨-, -, h4⟩ | h4
        · exact absurd h4 hop
        · exact ⟨i1, by rw [hget, ite_eq_left rfl], h.1, h.2.1, .inr h4⟩
      · exact ⟨j, by rw [hget, ite_eq_right ht]; exact hj, h⟩, hA.view⟩
    have hcont : contents interp ls.st.w st1 = contents interp ls.st.w ls.st := by
      refine contents_congr (by rw [htab1, St.set_fst]) fun t => ?_
      rw [hget]
      by_cases ht : t = s
      · rw [ite_eq_left ht, ht, hi]; rfl
      · rw [ite_eq_right ht]
    imod (hX P_O ls i rfl hL hk0 hpre0 (fun hm => hko (he ▸ hPO hm)) (hPO.trans (hO ▸ Finset.subset_union_left)))
      $$ [HX HG0] with ⟨HX, HG'⟩
    · iframe
    imodintro
    iexists st1, H, V, {End.key s m c p}
    rw [hcont]
    iframe HH HV HJ Hc HX
    isplitl []
    · ipureintro
      exact ⟨.retag _ _ _ hpre1, rfl, hO1,
        Finset.disjoint_singleton_right.2 fun h' => hnl (by rw [hO]; exact Finset.mem_union_left _ h'), rfl, hA'⟩
    · rw [tok_at]
      isplitr
      · ipureintro; rfl
      · iexact HG'

/-- `lend` at a live atom: a new edit island at the content's own code, under the promise `p`. -/
theorem lend_lawLR (R : IReq interp) {w : W} {a : Atom} {c p : C} (ha : ¬ dead w a) {Q : LPropI GF C}
    {Φ : Finset (End C) → Prop} {G0 : Finset (End C) → IProp GF} {G' Gc' : Slot → IProp GF}
    (hQ : ∀ f, Q f ⊢ iprop(⌜Φ f⌝ ∧ (interp c w f ∗ G0 f)))
    (hX : ∀ (P_O : Finset (End C)) (ls : LSt W C) (f : Finset (End C)),
      ls.st.w = w → LInvV ls → ls.st.LendPre a c c f → Φ f → Disjoint f P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ∗ G0 f ∗ interp c ls.st.w f ⊢
        |==> (RegX.XP P_O (ls.st.lend a c c p f) ∗ G' ⟨a, ls.st.next⟩ ∗ Gc' ⟨a, ls.st.next⟩ ∗ interp c ls.st.w f)) :
    Q ⊢ updLR interp w iprop(∃ s : Slot, ⌜s.atom = a⌝ ∧ (tok (End.key s .edit c p) (G' s) ∗ tok (End.claim s p) (Gc' s))) :=
  updLR_step interp fun o f P_O ls H V J hd hPO hw hO hL hA hF => by
    subst hw
    iintro HH HV HJ Hc HX Hi
    icases (hQ f) $$ Hi with ⟨%hΦ, Hi, HG0⟩
    icases (and_intro (R.fits c ls.st.w f) .rfl) $$ Hi with ⟨%hfits, Hi⟩
    have hI := hL.inv
    have hnone : ls.st.get ⟨a, ls.st.next⟩ = none := by
      by_contra h'
      exact absurd (hI.part.ids_lt _ h') (lt_irrefl _)
    have hpre : ls.st.LendPre a c c f := ⟨ha, by rw [hO]; exact Finset.subset_union_right, hfits, Laws.le_refl _ _⟩
    have hog : Disjoint o {End.key ⟨a, ls.st.next⟩ .edit c p, End.claim ⟨a, ls.st.next⟩ p} := by
      rw [Finset.disjoint_right]
      intro e he heo
      have hl : ls.nv.st.Loc e := .inl (by show e ∈ ls.st.O; rw [hO]; exact Finset.mem_union_left _ heo)
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact hI.part.loc_keyOf hl rfl hnone
      · obtain ⟨j, hj, -⟩ := hI.part.claim_agree _ _ hl; change ls.st.get _ = some j at hj; rw [hnone] at hj; cases hj
    have hO' : (ls.st.lend a c c p f).O = o ∪ {End.key ⟨a, ls.st.next⟩ .edit c p, End.claim ⟨a, ls.st.next⟩ p} := by
      show ls.st.O \ f ∪ _ = _
      rw [hO, Finset.union_sdiff_cancel_right hd]
    have hA' : Agree (ls.st.lend a c c p f) H V := ⟨fun t r q hq => by
      obtain ⟨i, hi, h1⟩ := hA.hole t r q hq
      have ht : t ≠ ⟨a, ls.st.next⟩ := fun e => by rw [e, hnone] at hi; cases hi
      exact ⟨i, by rw [St.get_lend, ite_eq_right ht]; exact hi, h1⟩, hA.view⟩
    have hct := contents_lend (interp := interp) (w := ls.st.w) (p := p) hnone (c₁ := c) (c := c) (f := f)
    have hP : iprop(G' ⟨a, ls.st.next⟩ ∗ Gc' ⟨a, ls.st.next⟩) ⊢
        (iprop(tok (End.key ⟨a, ls.st.next⟩ .edit c p) (G' ⟨a, ls.st.next⟩) ∗
          tok (End.claim ⟨a, ls.st.next⟩ p) (Gc' ⟨a, ls.st.next⟩)) : LPropI GF C)
          {End.key ⟨a, ls.st.next⟩ .edit c p, End.claim ⟨a, ls.st.next⟩ p} :=
      (sep_mono (and_intro (pure_intro rfl) .rfl) (and_intro (pure_intro rfl) .rfl)).trans
        (Graded.sep_intro_at
          (P := tok (End.key ⟨a, ls.st.next⟩ .edit c p) (G' ⟨a, ls.st.next⟩))
          (Q := tok (End.claim ⟨a, ls.st.next⟩ p) (Gc' ⟨a, ls.st.next⟩))
          (f₁ := {End.key ⟨a, ls.st.next⟩ .edit c p}) (f₂ := {End.claim ⟨a, ls.st.next⟩ p})
          (by simp) (by simp))
    have hdfP : Disjoint f P_O := (Finset.disjoint_of_subset_left hPO hd).symm
    ihave HXG := (hX P_O _ _ rfl hL hpre hΦ hdfP (hPO.trans (hO ▸ Finset.subset_union_left))) $$ [HX HG0 Hi]
    · iframe
    imod HXG with ⟨HX, HG', HGc', Hi⟩
    ihave Hc := hct $$ [Hc Hi]
    · iframe
    imodintro
    iexists ls.st.lend a c c p f, H, V, {End.key ⟨a, ls.st.next⟩ .edit c p, End.claim ⟨a, ls.st.next⟩ p}
    iframe HH HV HJ Hc HX
    isplitl []
    · ipureintro; exact ⟨.lend _ _ _ _ hpre, rfl, hO', hog, rfl, hA'⟩
    · iapply (exists_at (Φ := fun s : Slot => iprop(⌜s.atom = a⌝ ∧
          (tok (End.key s .edit c p) (G' s) ∗ tok (End.claim s p) (Gc' s)) : LPropI GF C))).mpr
      iexists ⟨a, ls.st.next⟩
      rw [and_at, pure_at]
      isplitr
      · ipureintro; rfl
      · iapply hP
        iframe HG' HGc'

end Lodger

end BorrowCheck.BL.Islands2
