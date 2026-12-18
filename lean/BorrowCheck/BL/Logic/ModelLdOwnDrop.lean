module

public import BorrowCheck.BL.Logic.ModelLdOwnMark

@[expose] public noncomputable section

/-! The owner's drops on `RegLR`: an inert key (`LStep.drop`), an edit key with an inert certificate (`retag` to
    inert, then `drop`), a claim (`LStep.dropClaim`), a show key whose code's dues are met (`LStep.dropShow`, guarded
    at the registry's real log). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le settlesOn)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  [RegLG GF C] [Liens W C] [Laws W C] [LienLaws W C] (interp : C → W → LPropI GF C)

/-- A key of an island whose atom is irrelevant to the table is given up: the island keeps its stage. -/
theorem unkey_agree {st st' : St W C} {s : Slot} {i i1 : Isl C} {H : NMap (Pin W C)} {V : NMap C}
    (hA : Agree st H V) (hi : st.get s = some i) (hop : i.stage ≠ .opened)
    (hget : ∀ t, st'.get t = if t = s then some i1 else st.get t) (hc : i1.code = i.code) (hp : i1.prom = i.prom)
    (hs : i1.stage = i.stage) (hw : st'.w = st.w) (hv : st'.views = st.views) : Agree st' H V :=
  ⟨fun t r q hq => by
    obtain ⟨j, hj, h⟩ := hA.hole t r q hq
    by_cases ht : t = s
    · subst ht; rw [hi] at hj; cases hj
      rcases h.2.2 with ⟨-, -, h4⟩ | ⟨h3, h4, h5⟩
      · exact absurd h4 hop
      · exact ⟨i1, by rw [hget, ite_eq_left rfl], hc.trans h.1, hp.trans h.2.1, .inr ⟨h3, hs.trans h4, hw ▸ h5⟩⟩
    · exact ⟨j, by rw [hget, ite_eq_right ht]; exact hj, by rw [hw]; exact h⟩,
   fun k q hq => by obtain ⟨s, j, h1, h2⟩ := hA.view k q hq; exact ⟨s, j, h1, hv ▸ h2⟩⟩

theorem drop_inert_lawLR {w : W} {s : Slot} {c p : C}
    (hX : ∀ (P_O : Finset (End C)) (ls : LSt W C) (i : Isl C),
      LInvV ls → ls.st.DropPre s i → i.keyEnd s ∉ P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ⊢ |==> RegX.XP P_O (ls.st.drop s i)) :
    (tok (End.key s .inert c p) emp : LPropI GF C) ⊢ updLR interp w emp :=
  updLR_step interp fun o g P_O ls H V J hd hPO hw hO hL hA hF => by
    subst hw
    rw [tok_at]
    iintro HH HV HJ Hc HX ⟨%hg, -⟩
    subst hg
    have hP := hL.inv.part
    have hkO : End.key s .inert c p ∈ ls.st.O := by rw [hO]; simp
    have hko : End.key s .inert c p ∉ o := Finset.disjoint_singleton_right.1 hd
    obtain ⟨i, hi0, -, he, hop⟩ := hP.key_agree s .inert c p (.inl hkO)
    have hi : ls.st.get s = some i := hi0
    have hk' : i.kind = .key .inert ∧ i.code = c ∧ i.prom = p := by
      unfold Isl.keyEnd at he
      rcases hk : i.kind with (_ | _ | _) | _ <;> rw [hk] at he <;> simp_all
    obtain ⟨hk0, hkc, hkp⟩ := hk'
    have hpre : ls.st.DropPre s i := ⟨hi, hk0, by rw [hkc, hkp]; exact hkO⟩
    set i1 : Isl C := { i with keyed := false }
    have htab1 : (ls.st.drop s i).tab = (ls.st.set s i1).tab := rfl
    have hget : ∀ t, (ls.st.drop s i).get t = if t = s then some i1 else ls.st.get t :=
      fun t => St.get_upd hi htab1 t
    have hO1 : (ls.st.drop s i).O = o ∪ ∅ := by
      show ls.st.O.erase (.key s .inert i.code i.prom) = _
      rw [hkc, hkp, hO, Finset.union_empty]
      ext e; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h | h⟩
        · exact h
        · exact absurd h h1
      · intro h; exact ⟨fun e' => hko (e' ▸ h), .inl h⟩
    have hcont : contents interp ls.st.w (ls.st.drop s i) = contents interp ls.st.w ls.st := by
      refine contents_congr (by rw [htab1, St.set_fst]) fun t => ?_
      rw [hget]
      by_cases ht : t = s
      · rw [ite_eq_left ht, ht, hi]; rfl
      · rw [ite_eq_right ht]
    imod (hX P_O ls i hL hpre (fun hm => hko (he ▸ hPO hm)) (hPO.trans (hO ▸ Finset.subset_union_left))) $$ HX with HX
    imodintro
    iexists ls.st.drop s i, H, V, ∅
    rw [hcont]
    iframe HH HV HJ Hc HX
    isplitl []
    · ipureintro
      exact ⟨.drop _ _ hpre, rfl, hO1, Finset.disjoint_empty_right o, rfl,
        unkey_agree hA hi hop hget rfl rfl rfl rfl rfl⟩
    · rw [emp_at]
      isplit
      · ipureintro; rfl
      · iempintro

/-- `drop_claim`: a claim given up; the island stays, its content garbage. -/
theorem drop_claim_lawLR {w : W} {s : Slot} {p : C}
    (hX : ∀ (P_O : Finset (End C)) (ls : LSt W C),
      LInvV ls → ls.st.DropClaimPre s p → End.claim s p ∉ P_O → P_O ⊆ ls.st.O →
      RegX.XP (GF := GF) P_O ls.st ⊢ |==> RegX.XP P_O (ls.st.dropClaim s p)) :
    (tok (End.claim s p) emp : LPropI GF C) ⊢ updLR interp w emp :=
  updLR_step interp fun o g P_O ls H V J hd hPO hw hO hL hA hF => by
    subst hw
    rw [tok_at]
    iintro HH HV HJ Hc HX ⟨%hg, -⟩
    subst hg
    have hcO : End.claim s p ∈ ls.st.O := by rw [hO]; simp
    have hco : End.claim s p ∉ o := Finset.disjoint_singleton_right.1 hd
    have hO' : (ls.st.dropClaim s p).O = o ∪ ∅ := by
      show ls.st.O.erase _ = _
      rw [hO, Finset.union_empty]
      ext e; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h | h⟩
        · exact h
        · exact absurd h h1
      · intro h; exact ⟨fun e' => hco (e' ▸ h), .inl h⟩
    have hcc : contents interp ls.st.w ls.st ⊢ contents interp ls.st.w (ls.st.dropClaim s p) :=
      contents_mono (st' := ls.st.dropClaim s p) rfl fun _ _ _ _ _ _ => .rfl
    icases hcc $$ Hc with Hc
    imod (hX P_O ls hL hcO (fun hm => hco (hPO hm)) (hPO.trans (hO ▸ Finset.subset_union_left))) $$ HX with HX
    imodintro
    iexists ls.st.dropClaim s p, H, V, ∅
    iframe HH HV HJ Hc HX
    isplitl []
    · ipureintro
      exact ⟨.dropClaim _ _ hcO, rfl, hO', Finset.disjoint_empty_right o, rfl, ⟨hA.hole, hA.view⟩⟩
    · rw [emp_at]
      isplit
      · ipureintro; rfl
      · iempintro

end Lodger

end BorrowCheck.BL.Islands2
