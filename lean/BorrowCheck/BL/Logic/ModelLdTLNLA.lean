module

public import BorrowCheck.BL.Logic.ModelLdTLNL
public import BorrowCheck.BL.Logic.IslandsIdxLA

@[expose] public noncomputable section

/-! L3: `normSLA` of `IslandsIdxLA` over the lodger's registry: the rounds of `normSL` with the payload `A` carried
    in place of `NLe` (no transitivity is needed: the payload is handed over and taken back). -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands2 (Codes Laws Pin RegG IReq UpdG UpdG_mono LvlM FinM regXSeat regXSeatM)
open Islands2.Lodger (RegLG Liens LienLaws)
open Islands2.Seat (SeatCodes)
open Islands2.Seat.SeatCodes (seat celled)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]
  [Liens World C] [Laws World C] [LienLaws World C] [Islands2.RegXExtra GF World C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

attribute [local instance] idxCodesLR finR_persistentLR lvlR_persistentLR evLog_persistentLR

variable {interp : C → tProp GF C}

variable (interp) in
/-- The answer of `normSLA` at level `l` for `c`, the writer's token at the stack `S`. -/
def ResLA (A : C → C → tProp GF C) (G : World → C → Prop) (l : ℚ) (u c : C) (S : List Slot) : tProp GF C :=
  iprop(∃ (c' : C) (Zs : List (Slot × C × Finset (Islands2.End C))) (Ds : List Atom) (n' : Nat),
    ⌜IdxCodes.same (finOf Zs) (· ∈ Ds) c c'⌝ ∧
      (evLog Zs Ds ∗ now (G · c') ∗ A u c' ∗ SeatedC l (seat c') c' (interp c') ∗ WrNLR (GF := GF) (C := C) n' S))

section Loop

variable (M : Finset ℚ) (R : IReq (ii interp)) [Islands2.StoreBindReq GF World C (ii interp)] (hU : HeadReq interp) (A : C → C → tProp GF C) (G₀ G : World → C → Prop)
  (hN : ∀ (l : ℚ) (u : C), NormSplitSUA interp (A u) G₀ l) (hH : ∀ l, HeadSplitLA interp A G₀ G l)
  (hC : ∀ (l : ℚ) (c : C), SeatedC l (seat c) c (interp c) ⊢ ⌜celled c⌝)
  (hS : ∀ L D (c c' : C), IdxCodes.same L D c c' → seat c' = seat c)

theorem resLA_of {l : ℚ} {u c c' : C} {n : Nat} {S : List Slot} :
    (iprop(SameU c c' ∗ now (G · c') ∗ A u c' ∗ SeatedC l (seat c') c' (interp c') ∗ WrNLR (GF := GF) (C := C) n S) :
      tProp GF C) ⊢ updOf (UMM interp M) (ResLA interp A G l u c S) := by
  iintro ⟨Hs, HY⟩
  imod (sameU_exactM M (interp := interp) (Y := iprop(now (G · c') ∗ A u c' ∗ SeatedC l (seat c') c' (interp c') ∗
    WrNLR (GF := GF) (C := C) n S))) $$ [Hs HY] with ⟨%Zs, %Ds, %hs, HE, HY⟩
  · iframe
  imodintro
  unfold ResLA
  iexists c', Zs, Ds, n
  isplit
  · ipureintro; exact hs
  · iframe

include R hU hN hH hC hS in
/-- One round at level `l`; `hrec` is the round at a higher level of `M`. -/
theorem roundMA {l : ℚ}
    (hrec : ∀ l', l < l' → l' ∈ M → ∀ (n : Nat) (S : List Slot) (u c : C),
      (iprop(WrNLR (GF := GF) (C := C) n S ∗ A u c ∗ SeatedC l' (seat c) c (interp c)) : tProp GF C) ⊢
        updOf (UMM interp M) (ResLA interp A G l' u c S))
    {n : Nat} {S : List Slot} {u c : C} :
    (iprop(WrNLR (GF := GF) (C := C) n S ∗ A u c ∗ SeatedC l (seat c) c (interp c)) : tProp GF C) ⊢
      updOf (UMM interp M) (ResLA interp A G l u c S) := by
  unfold ResLA at hrec
  iintro ⟨HW, HA, HSc⟩
  imod (umM_normSUA0 M (A u) G₀ (hN l u) (c := c)) $$ [HA HSc] with ⟨%c₁, Hs1, Hn0, HA1, HSc1⟩
  · isplitl [HA]; iexact HA; iexact HSc
  ihave H := (hH l u c₁) $$ [Hn0 HA1 HSc1]
  · isplitl [Hn0]; iexact Hn0; isplitl [HA1]; iexact HA1; iexact HSc1
  icases H with (⟨Hn, HA1, HSc1⟩ | ⟨%t, %k, %p, %p', %l', %hl, Hal, HK, #HLv, HAk, HPl⟩)
  · iapply (resLA_of M A G (u := u) (c := c) (c' := c₁))
    iframe
  imod (umM_lvl_in M (interp := interp)) $$ HLv with HlM
  ihave %hlM := (liftI_pure_out (GF := GF) (C := C)) $$ HlM
  imod (umM_show_out M (interp := interp) (n := n) (S := S) (s := t) (c := k) (p := p) (p' := p') (l := l')) $$
    [HW Hal HK] with ⟨HSk, HH, HW⟩
  · iframe; iexact HLv
  imod (hrec l' hl hlM (n + 1) (t :: S) k k) $$ [HW HAk HSk] with ⟨%k', %Zs, %Ds, %n', %hs, HE, Hnk, HAk', HSk', HW⟩
  · iframe
  icases (persistent_sep_dup_mp (P := evLog (GF := GF) Zs Ds)) $$ HE with ⟨HE, HE2⟩
  have hsk : seat k' = seat k := hS _ _ _ _ hs
  icases (and_intro (hC l' k') .rfl) $$ HSk' with ⟨%hcel, HSk'⟩
  have hg : (SeatedC l' (seat k') k' (interp k') : tProp GF C) ⊢ GuardC l' (seat k) k' (interp k') := by
    unfold GuardC; exact and_intro (pure_intro ⟨hcel, hsk⟩) (by rw [hsk])
  imod (umM_show_in M R hU (n := n') (S := S) (s := t) (c := k) (c' := k') (p := p) (p' := p') (l := l') (Zs := Zs)
    (Ds := Ds)) $$ [HE HH HSk' HW] with ⟨HK', HW⟩
  · isplit
    · ipureintro; exact hs
    iframe HE HH HW
    isplitl []
    · iexact HLv
    · iapply hg; iexact HSk'
  ihave HAns := HPl $$ %k' %Zs %Ds %hs [HE2 HAk' Hnk HK']
  · iframe
  unfold AnsSLA
  icases HAns with ⟨%c', %Zs₂, %Ds₂, %hs₂, HE₂, HA2, Hn2, HSc2⟩
  ihave Hs2 := (sameU_of_same hs₂) $$ HE₂
  ihave Hs := (sameU_trans (GF := GF) (C := C) (a := c) (b := c₁) (c := c')) $$ [Hs1 Hs2]
  · iframe
  iapply (resLA_of M A G (u := u) (c := c) (c' := c'))
  iframe

include R hU hN hH hC hS in
theorem normSLA_M : ∀ (N : Nat) (l : ℚ), (M.filter (l < ·)).card ≤ N → ∀ (n : Nat) (S : List Slot) (u c : C),
    (iprop(WrNLR (GF := GF) (C := C) n S ∗ A u c ∗ SeatedC l (seat c) c (interp c)) : tProp GF C) ⊢
      updOf (UMM interp M) (ResLA interp A G l u c S)
  | N, l, hN', n, S, u, c => roundMA M R hU A G₀ G hN hH hC hS (l := l) (fun l' hl hlM => by
      have hsub : M.filter (l' < ·) ⊂ M.filter (l < ·) :=
        (Finset.ssubset_iff_of_subset (fun x hx => by
          simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hl.trans hx.2⟩)).2
          ⟨l', by simp [hlM, hl], by simp⟩
      have hlt := Finset.card_lt_card hsub
      cases N with
      | zero => omega
      | succ N => exact normSLA_M N l' (by omega))

end Loop

theorem normSLA_model (R : IReq (ii interp)) [Islands2.StoreBindReq GF World C (ii interp)] (hU : HeadReq interp) (A : C → C → tProp GF C) (G₀ G : World → C → Prop)
    (hN : ∀ (l : ℚ) (u : C), NormSplitSUA interp (A u) G₀ l) (hH : ∀ l, HeadSplitLA interp A G₀ G l)
    (hC : ∀ (l : ℚ) (c : C), SeatedC l (seat c) c (interp c) ⊢ ⌜celled c⌝)
    (hS : ∀ L D (c c' : C), IdxCodes.same L D c c' → seat c' = seat c) {n : Nat} {S : List Slot} {l : ℚ} {u c : C} :
    (iprop(WrNLR (GF := GF) (C := C) n S ∗ A u c ∗ SeatedC l (seat c) c (interp c)) : tProp GF C) ⊢
      updOf (UMLR interp) (ResLA interp A G l u c S) := fun w =>
  Islands2.Lodger.updLR_ofM fun M => normSLA_M M R hU A G₀ G hN hH hC hS _ l le_rfl n S u c w

variable [SeatReads GF C X interp] [Islands2.StoreBindReq GF World C (ii interp)] (R : IReq (ii interp)) (hU : HeadReq interp)

theorem islandsIdxLAModelLR :
    letI := islandsModelLR R hU
    letI := islandsIdxTok0LR (GF := GF) (C := C)
    letI := islandsIdxTokLR R hU
    IslandsIdxLA GF C interp := by
  letI := islandsModelLR R hU
  letI := islandsIdxTok0LR (GF := GF) (C := C)
  letI := islandsIdxTokLR R hU
  exact ⟨fun A G₀ G hN hH hC hS => normSLA_model R hU A G₀ G hN hH hC hS⟩

end BorrowCheck.BL.IslandsI
