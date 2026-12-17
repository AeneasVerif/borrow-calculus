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
      | _, _ => False)
    (hX : ∀ (ls : LSt W C) (i : Isl C), LInvV ls → ls.st.RetagPre s i m →
      RegX.X (GF := GF) ls.st ⊢ |==> RegX.X (ls.st.retag s i m)) :
    (tok (End.key s m₀ c p) emp : LPropI GF C) ⊢ updLR interp w (tok (End.key s m c p) emp) :=
  updLR_step interp fun o g ls H V J hd hw hO hL hA hF => by
    subst hw
    rw [tok_at]
    iintro HH HV HJ Hc HX ⟨%hg, -⟩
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
        · exact ⟨i1, by rw [hget, if_pos rfl], h.1, h.2.1, .inr h4⟩
      · exact ⟨j, by rw [hget, if_neg ht]; exact hj, h⟩, hA.view⟩
    have hcont : contents interp ls.st.w st1 = contents interp ls.st.w ls.st := by
      refine contents_congr (by rw [htab1, St.set_fst]) fun t => ?_
      rw [hget]
      by_cases ht : t = s
      · rw [if_pos ht, ht, hi]; rfl
      · rw [if_neg ht]
    imod (hX ls i hL hpre0) $$ HX with HX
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
      · iempintro

/-- `lend` at a live atom: a new edit island at the content's own code, under the promise `p`. -/
theorem lend_lawLR (R : IReq interp) {w : W} {a : Atom} {c p : C} (ha : ¬ dead w a) {Q : LPropI GF C}
    {Φ : Finset (End C) → Prop} {G0 : Finset (End C) → IProp GF} {G' : Slot → IProp GF}
    (hQ : ∀ f, Q f ⊢ iprop(⌜Φ f⌝ ∧ (interp c w f ∗ G0 f)))
    (hX : ∀ (ls : LSt W C) (f : Finset (End C)), LInvV ls → ls.st.LendPre a c c p f → Φ f →
      RegX.X (GF := GF) ls.st ∗ G0 f ⊢ |==> (RegX.X (ls.st.lend a c c p f) ∗ G' ⟨a, ls.st.next⟩)) :
    Q ⊢ updLR interp w iprop(∃ s : Slot, ⌜s.atom = a⌝ ∧ (tok (End.key s .edit c p) (G' s) ∗ tok (End.claim s p) emp)) :=
  updLR_step interp fun o f ls H V J hd hw hO hL hA hF => by
    subst hw
    iintro HH HV HJ Hc HX Hi
    icases (hQ f) $$ Hi with ⟨%hΦ, Hi, HG0⟩
    icases (and_intro (R.fits c ls.st.w f) .rfl) $$ Hi with ⟨%hfits, Hi⟩
    have hI := hL.inv
    have hnone : ls.st.get ⟨a, ls.st.next⟩ = none := by
      by_contra h'
      exact absurd (hI.part.ids_lt _ h') (lt_irrefl _)
    have hpre : ls.st.LendPre a c c p f := ⟨ha, by rw [hO]; exact Finset.subset_union_right, hfits, Laws.le_refl _ _⟩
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
      exact ⟨i, by rw [St.get_lend, if_neg ht]; exact hi, h1⟩, hA.view⟩
    have hct := contents_lend (interp := interp) (w := ls.st.w) (p := p) hnone (c₁ := c) (c := c) (f := f)
    have hP := tok2_atG (GF := GF) (G := G' ⟨a, ls.st.next⟩) (e₁ := End.key ⟨a, ls.st.next⟩ .edit c p)
      (e₂ := End.claim ⟨a, ls.st.next⟩ p) (by simp)
    ihave HXG := (hX _ _ hL hpre hΦ) $$ [HX HG0]
    · iframe
    imod HXG with ⟨HX, HG'⟩
    ihave Hc := hct $$ [Hc Hi]
    · iframe
    imodintro
    iexists ls.st.lend a c c p f, H, V, {End.key ⟨a, ls.st.next⟩ .edit c p, End.claim ⟨a, ls.st.next⟩ p}
    iframe HH HV HJ Hc HX
    isplitl []
    · ipureintro; exact ⟨.lend _ _ _ _ hpre, rfl, hO', hog, rfl, hA'⟩
    · iapply (exists_at (Φ := fun s : Slot => iprop(⌜s.atom = a⌝ ∧
          (tok (End.key s .edit c p) (G' s) ∗ tok (End.claim s p) emp) : LPropI GF C))).mpr
      iexists ⟨a, ls.st.next⟩
      rw [and_at, pure_at]
      isplitr
      · ipureintro; rfl
      · iapply hP
        iexact HG'

end Lodger

end BorrowCheck.BL.Islands2
