module

public import BorrowCheck.BL.Logic.ModelLdRd
public import BorrowCheck.BL.Logic.ModelLdRegLaws
public import BorrowCheck.BL.Logic.ModelLdCur
public import BorrowCheck.BL.Logic.ModelLdRegSeat

@[expose] public section

/-! The capability-polymorphic laws on the registry with reads (`complete-proof-final.md` §1.8): `K = CapE kx n S`,
    the writer's or the judgement's token at `kx = 0`, a ticket's route token at `kx = 1`; (CAP) gives the epoch,
    and at a ticket an empty opened stack (no bracket opens under a read: the gate holds `WrN n []`). I-2, I-3, I-4,
    I-7, I-8, I-9, I-10 `fin_in` / `fin_fz`, I-17's model side; each by one step of the model and THEOREM N. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (le)
open Seat (LiveD)

namespace Lodger

/-- The opened stack a capability names: its own at `0`, none at a ticket. -/
def capStk : Nat → List Slot → List Slot
  | 0, S => S
  | _, _ => []

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C] [RegX GF W C]
  [RegLG GF C] [Liens W C]

theorem gate_opn {ls : LSt W C} {E : NMap (Nat × List Slot)} {kx n : Nat} {S : List Slot} (hk : kx ≤ 1)
    (hE0 : get? E 0 = some (ls.ep, ls.opn)) (hE1 : get? E 1 = some (ls.ep, ls.st.rt)) :
    ⊢ ghost_map_auth (RegLG.γE GF (C := C)) (DFrac.own 1) E -∗ GateLR (GF := GF) ls -∗ CapE (GF := GF) (C := C) kx n S -∗
      ⌜ls.ep = n ∧ ls.opn = capStk kx S⌝ ∗ ghost_map_auth (RegLG.γE GF (C := C)) (DFrac.own 1) E ∗
        GateLR (GF := GF) ls ∗ CapE (GF := GF) (C := C) kx n S := by
  iintro HE HG HK
  icases capE_agree $$ HE HK with ⟨%h, HE, HK⟩
  obtain ⟨hep, h0⟩ := cap_ep hk hE0 hE1 h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
  · iframe HE HG HK; ipureintro; exact ⟨hep, h0 rfl⟩
  · unfold GateLR
    icases HG with (⟨%hr0, Hrt⟩ | ⟨%n', HW⟩)
    · iexfalso; iapply capE_clash $$ HK Hrt
    · icases (wr_agree (GF := GF) (C := C)) $$ HE HW with ⟨%h', HE, HW⟩
      rw [hE0] at h'
      iframe HE HK
      isplitl []
      · ipureintro; exact ⟨hep, (Prod.mk.inj (Option.some.inj h')).2⟩
      · iright; iexists n'; iexact HW

variable (interp : C → W → LPropI GF C)

/-- The registry opened at its certificates and its log under a capability: the epoch is `n`, the opened stack
    the capability's. -/
theorem regLR_ghostC {w : W} {O : Finset (End C)} {kx n : Nat} {S : List Slot} {P Q : IProp GF} (hk : kx ≤ 1)
    (h : ∀ (ls : LSt W C) (Z : NMap (Ct C)) (J : NMap (Slot × C × Finset (End C))),
      ls.st.w = w → O ⊆ ls.st.O → LInvV ls → ls.I = IssI Z → ls.F = IssF J → ls.ep = n → ls.opn = capStk kx S →
      ⊢ ghost_map_auth (RegLG.γI GF) (DFrac.own 1) Z -∗ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J -∗ P -∗
        |==> ∃ (I' : Set (Ct C)) (F' : Set (Slot × C × Finset (End C))) (Z' : NMap (Ct C))
          (J' : NMap (Slot × C × Finset (End C))),
          ⌜LInvV { ls with I := I', F := F' } ∧ I' = IssI Z' ∧ F' = IssF J'⌝ ∗
          ghost_map_auth (RegLG.γI GF) (DFrac.own 1) Z' ∗ ghost_map_auth (RegG.γF GF) (DFrac.own 1) J' ∗ Q) :
    ⊢ RegLR interp w O -∗ iprop(CapE (GF := GF) (C := C) kx n S ∗ P) -∗
      |==> (RegLR interp w O ∗ iprop(CapE (GF := GF) (C := C) kx n S ∗ Q)) := by
  unfold RegLR
  iintro ⟨%ls, %P_O, %H, %V, %Z, %J, %E, %hh, HH, HV, HZ, HJ, HE, HG, Hc, HX⟩ ⟨HK, HP⟩
  obtain ⟨hw, hO, hdP, hL, hA, hI, hF, hE0, hE1⟩ := hh
  icases (gate_opn hk hE0 hE1) $$ HE HG HK with ⟨%hc, HE, HG, HK⟩
  imod (h ls Z J hw (hO ▸ Finset.subset_union_left) hL hI hF hc.1 hc.2) $$ HZ HJ HP with
    ⟨%I', %F', %Z', %J', %hh', HZ, HJ, HQ⟩
  obtain ⟨hL', hI', hF'⟩ := hh'
  have hGL : GateLR (GF := GF) ls ⊢ GateLR { ls with I := I', F := F' } := .rfl
  icases hGL $$ HG with HG
  imodintro
  iframe HQ HK
  iexists { ls with I := I', F := F' }, P_O, H, V, Z', J', E
  iframe HH HV HZ HJ HE HG Hc HX
  ipureintro
  exact ⟨hw, hO, hdP, hL', hA, hI', hF', hE0, hE1⟩

variable [Laws W C] [LienLaws W C]

/-- I-2 FZ-SHOW. -/
theorem fz_show_lawLR {w : W} {kx n : Nat} {S : List Slot} {s t : Slot} {d : Finset Atom} {c k : C}
    {f : Finset (End C)} (hk : kx ≤ 1) (he : End.show t k ∈ f) (hl : LiveD d w) :
    (embed iprop(CapE (GF := GF) (C := C) kx n S ∗ FzRN (GF := GF) n s d c f) : LPropI GF C) ⊢
      updLR interp w (embed iprop(CapE (GF := GF) (C := C) kx n S ∗
        ∃ ft : Finset (End C), FzRN (GF := GF) n t d k ft)) :=
  updLR_embed interp fun _ => regLR_ghostC interp hk fun ls Z J hw _ hL hI hF hep _ => by
    subst hw hep
    iintro HZ HJ #Hs
    icases ct_lookup $$ HZ Hs with ⟨%hm, HZ⟩
    obtain ⟨fl, hm⟩ := hm
    have hz : ls.Cur ⟨ls.ep, s, d, c, f, fl⟩ := ⟨by rw [hI]; exact hm, rfl, hl⟩
    obtain ⟨ft, hst⟩ := hL.issue_show hz he
    imod (ct_issueN (GF := GF) ls.ep t d k ft .child) $$ HZ with ⟨%Z', %hZ', HZ, Hk⟩
    imodintro
    iexists insert ⟨ls.ep, t, d, k, ft, .child⟩ ls.I, ls.F, Z', J
    iframe HZ HJ
    isplitl []
    · ipureintro; exact ⟨theorem_N hL hst, by rw [hZ', hI], hF⟩
    · iexists ft; iexact Hk

/-- I-3 FZ-KEY. -/
theorem fz_key_lawLR {w : W} {kx n : Nat} {S : List Slot} {s t : Slot} {d : Finset Atom} {c k p : C}
    {f : Finset (End C)} {m : Mode} (hk : kx ≤ 1) (he : End.key t m k p ∈ f) (hl : LiveD (insert t.atom d) w) :
    (embed iprop(CapE (GF := GF) (C := C) kx n S ∗ FzRN (GF := GF) n s d c f) : LPropI GF C) ⊢
      updLR interp w (embed iprop(CapE (GF := GF) (C := C) kx n S ∗
        ∃ ft : Finset (End C), FzRN (GF := GF) n t (insert t.atom d) k ft)) :=
  updLR_embed interp fun _ => regLR_ghostC interp hk fun ls Z J hw _ hL hI hF hep _ => by
    subst hw hep
    iintro HZ HJ #Hs
    icases ct_lookup $$ HZ Hs with ⟨%hm, HZ⟩
    obtain ⟨fl, hm⟩ := hm
    have hz : ls.Cur ⟨ls.ep, s, d, c, f, fl⟩ :=
      ⟨by rw [hI]; exact hm, rfl, fun b hb => hl b (Finset.mem_insert_of_mem hb)⟩
    obtain ⟨ft, hst⟩ := hL.issue_key hz he (hl _ (Finset.mem_insert_self _ _))
    imod (ct_issueN (GF := GF) ls.ep t (Insert.insert t.atom d) k ft .child) $$ HZ with ⟨%Z', %hZ', HZ, Hk⟩
    imodintro
    iexists insert ⟨ls.ep, t, insert t.atom d, k, ft, .child⟩ ls.I, ls.F, Z', J
    iframe HZ HJ
    isplitl []
    · ipureintro; exact ⟨theorem_N hL hst, by rw [hZ', hI], hF⟩
    · iexists ft; iexact Hk

/-- I-4 FZ-CLAIM. -/
theorem fz_claim_lawLR {w : W} {kx n : Nat} {S : List Slot} {s t : Slot} {d : Finset Atom} {c p : C}
    {f : Finset (End C)} (hk : kx ≤ 1) (he : End.claim t p ∈ f) (hd : dead w t.atom) (hl : LiveD d w) :
    (embed iprop(CapE (GF := GF) (C := C) kx n S ∗ FzRN (GF := GF) n s d c f) : LPropI GF C) ⊢
      updLR interp w (embed iprop(CapE (GF := GF) (C := C) kx n S ∗
        ∃ (ct : C) (ft : Finset (End C)) (R : C) (Zs : List (Slot × C × Finset (End C))) (Ds : List Atom),
          ⌜Codes.unf (W := W) (fun t c => ∃ f, (t, c, f) ∈ Zs) (· ∈ Ds) ct R ∧ le w R p ∧ ∀ m ∈ Ds, dead w m⌝ ∗
          ([∗list] z ∈ Zs, FinM (GF := GF) (W := W) z.1 z.2.1 z.2.2) ∗ FinM (GF := GF) (W := W) t ct ft ∗
          FzRN (GF := GF) n t d ct ft)) :=
  updLR_embed interp fun _ => regLR_ghostC interp hk fun ls Z J hw _ hL hI hF hep _ => by
    subst hw hep
    iintro HZ HJ #Hs
    icases ct_lookup $$ HZ Hs with ⟨%hm, HZ⟩
    obtain ⟨fl, hm⟩ := hm
    have hz : ls.Cur ⟨ls.ep, s, d, c, f, fl⟩ := ⟨by rw [hI]; exact hm, rfl, hl⟩
    obtain ⟨ct, ft, hsat, hst1, hst2⟩ := hL.issue_claim hz he hd
    obtain ⟨R, hR, hle⟩ := hsat
    obtain ⟨Ds, hDs, hR'⟩ := Laws.unf_fin hR
    imod (ct_issueN (GF := GF) ls.ep t d ct ft .child) $$ HZ with ⟨%Z', %hZ', HZ, Hk⟩
    imod (fin_issue' (GF := GF) (W := W) (t, ct, ft)) $$ HJ with ⟨%J1, %hJ1, HJ, Hf⟩
    imod (fin_all (GF := GF) (W := W) (J := J1)) $$ HJ with ⟨%J2, %Zs, %hJ2, HJ, HL⟩
    obtain ⟨hJ2, hZs⟩ := hJ2
    imodintro
    iexists insert ⟨ls.ep, t, d, ct, ft, .child⟩ ls.I, insert (t, ct, ft) ls.F, Z', J2
    iframe HZ HJ
    isplitl []
    · ipureintro
      exact ⟨theorem_N (theorem_N hL hst1) hst2, by rw [hZ', hI], by rw [hJ2, hJ1, hF]⟩
    · iexists ct, ft, R, Zs, Ds
      iframe HL Hf
      isplitl []
      · ipureintro
        refine ⟨Laws.unf_mono (fun _ _ ⟨g, hg⟩ => ⟨g, (hZs _).2 ?_⟩) (fun _ h => h) hR', hle, hDs⟩
        rw [hJ1, ← hF]; exact Set.mem_insert_of_mem _ hg
      · iexact Hk

/-- I-10 FIN-FZ. -/
theorem fin_fz_lawLR {w : W} {kx n : Nat} {S : List Slot} {t : Slot} {d : Finset Atom} {c : C}
    {f : Finset (End C)} (hk : kx ≤ 1) (hd : dead w t.atom) (hl : LiveD d w) :
    (embed iprop(CapE (GF := GF) (C := C) kx n S ∗ FzRN (GF := GF) n t d c f) : LPropI GF C) ⊢
      updLR interp w (embed iprop(CapE (GF := GF) (C := C) kx n S ∗ FinM (GF := GF) (W := W) t c f)) :=
  updLR_embed interp fun _ => regLR_ghostC interp hk fun ls Z J hw _ hL hI hF hep _ => by
    subst hw hep
    iintro HZ HJ #Hs
    icases ct_lookup $$ HZ Hs with ⟨%hm, HZ⟩
    obtain ⟨fl, hm⟩ := hm
    have hz : ls.Cur ⟨ls.ep, t, d, c, f, fl⟩ := ⟨by rw [hI]; exact hm, rfl, hl⟩
    have hst := LInvV.fin_fz (ls := ls) hz hd
    imod (fin_issue' (GF := GF) (W := W) (t, c, f)) $$ HJ with ⟨%J', %hJ', HJ, Hf⟩
    imodintro
    iexists ls.I, insert (t, c, f) ls.F, Z, J'
    iframe HZ HJ Hf
    ipureintro; exact ⟨theorem_N hL hst, hI, by rw [hJ', hF]⟩

/-- I-9 FZ-CUR at the current world, any capability; `r` not on its opened stack (a ticket's is empty). -/
theorem fz_cur_lawLR [LienSameUnf W C] {w : W} {kx n m : Nat} {S : List Slot} {r : Slot} {q : C}
    {f : Finset (End C)} (hk : kx ≤ 1) (ha : ¬ dead w r.atom) (hr : r ∉ capStk kx S) :
    (embed iprop(CapE (GF := GF) (C := C) kx n S ∗ FzRoot (GF := GF) m r q f) : LPropI GF C) ⊢
      updLR interp w (embed iprop(CapE (GF := GF) (C := C) kx n S ∗
        ∃ (c : C) (f' : Finset (End C)) (Zs : List (Slot × C × Finset (End C))) (Q C' : C),
          FzRoot (GF := GF) n r c f' ∗ ([∗list] z ∈ Zs, FinM (GF := GF) (W := W) z.1 z.2.1 z.2.2) ∗
          ⌜Liens.unfSC w (fun t c => ∃ f, (t, c, f) ∈ Zs) (dead w) q Q ∧
            Liens.unfSC w (fun t c => ∃ f, (t, c, f) ∈ Zs) (dead w) c C' ∧ Liens.reqE (W := W) Q C'⌝)) :=
  updLR_embed interp fun _ => regLR_ghostC interp hk fun ls Z J hw _ hL hI hF hep hopn => by
    subst hw hep
    iintro HZ HJ #Hs
    icases root_lookup $$ HZ Hs with ⟨%hm, HZ⟩
    rw [← hI] at hm
    obtain ⟨c, f', hst, Q, C', hQ, hC, hreq⟩ := hL.refresh hm ha (by rw [hopn]; exact hr)
    imod (ct_issue (GF := GF) (⟨ls.ep, r, {r.atom}, c, f', .root⟩ : Ct C)) $$ HZ with ⟨%Z', %hZ', HZ, Hk⟩
    imod (fin_all (GF := GF) (W := W) (J := J)) $$ HJ with ⟨%J', %Zs, %hJ', HJ, HL⟩
    obtain ⟨hJ', hZs⟩ := hJ'
    have hLg : (fun t c => ∃ f, (t, c, f) ∈ Zs) = ls.Lg := by
      funext t c; apply propext
      exact exists_congr fun g => by rw [hZs, ← hF]
    imodintro
    iexists insert ⟨ls.ep, r, {r.atom}, c, f', .root⟩ ls.I, ls.F, Z', J'
    iframe HZ HJ
    isplitl []
    · ipureintro; exact ⟨theorem_N hL hst, by rw [hZ', hI], by rw [hJ', hF]⟩
    · iexists c, f', Zs, Q, C'
      iframe HL
      isplitl [Hk]
      · unfold FzRoot; iexact Hk
      · ipureintro; rw [hLg]; exact ⟨hQ, hC, hreq⟩

end Lodger

end BorrowCheck.BL.Islands2
