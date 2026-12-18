module

public import BorrowCheck.BL.Logic.ModelLdInst
public import BorrowCheck.BL.Logic.IslandsIdxUA

@[expose] public noncomputable section

/-! L3: `normUA` of `IslandsIdxUA` over the lodger's registry: the loop of `umLR_normU0` with the payload in its
    state. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands (IWorld Newly)
open Islands2 (Codes Laws Pin RegG IReq UpdG UpdG_mono LvlM FinM regXSeat)
open Islands2.Lodger (RegLG Liens LienLaws GOL)
open Islands2.Seat (SeatCodes)
open Islands2.Seat.SeatCodes (seat)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]
  [Liens World C] [Laws World C] [LienLaws World C] [Islands2.RegXExtra GF World C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

local instance regXSeatLRNUA : Islands2.RegX GF World C := regXSeat

attribute [local instance] idxCodesLR

variable {interp : C → tProp GF C}

section StepA

variable (A : C → tProp GF C)

def NormStepUA (interp : C → tProp GF C) (G : World → C → Prop) (c : C) : tProp GF C :=
  iprop(∃ d, SameU c d ∗ ((now (G · d) ∗ A d ∗ interp d) ∨ ∃ t q, dead t.atom ∗ (((Claim t q ∨ ∃ p, Key t .show q p) ∗
    ((∀ (c₀ : C) (f₀ : Finset (Islands2.End C)), liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ interp c₀ -∗
        AnsUA interp A d) ∨
     ∃ (c₁ : C) (f₁ : Finset (Islands2.End C)), liftI (IslandsTok.FinR t c₁ f₁) ∗
      (Dl0X interp t q c₁ f₁ -∗ ∃ n, Opens (Dl0X interp) (AnsUA interp A d) n))) ∨
    ((∃ p, Key t .show q p) ∗ ∀ f,
      (Dl0X interp t q q f -∗ ∃ n, Opens (Dl0X interp) (AnsUA interp A d) n)))))

def NormQUA (interp : C → tProp GF C) (c : C) : tProp GF C :=
  iprop((A c ∗ interp c) ∨ ∃ n, Opens (Dl0X interp) (AnsUA interp A c) n)

variable {A}

theorem normStepUA_of {G : World → C → Prop} (hG : NormSplitUA interp A G) (c : C) :
    A c ∗ interp c ⊢ NormStepUA A interp G c := by
  unfold NormStepUA
  iintro H
  ihave ⟨%d, Hd, H⟩ := hG c $$ H
  iexists d
  iframe Hd
  icases H with (HN | ⟨%t, %q, #Ht, H⟩)
  · ileft; iexact HN
  iright; iexists t, q
  iframe Ht
  icases H with (⟨HC, HP⟩ | ⟨%p, HK, HW⟩)
  · ileft
    isplitl [HC]
    · ileft; iexact HC
    · ileft; iexact HP
  · iright
    isplitl [HK]
    · iexists p; iexact HK
    · iexact HW

theorem normStepUA_same {G : World → C → Prop} {c c' : C} :
    SameU c c' ∗ NormStepUA A interp G c' ⊢ NormStepUA A interp G c := by
  unfold NormStepUA
  iintro ⟨H1, ⟨%d, Hd, H⟩⟩
  iexists d
  iframe H
  iapply (sameU_trans (b := c'))
  iframe

theorem normQUA_step {G : World → C → Prop} (hG : NormSplitUA interp A G) (c : C) :
    NormQUA A interp c ⊢ NormStepUA A interp G c := by
  have hX : AnsUA interp A c ⊢ NormStepUA A interp G c := by
    unfold AnsUA
    iintro ⟨%c', H1, H⟩
    iapply (normStepUA_same (c' := c'))
    isplitl [H1]; iexact H1
    iapply (normStepUA_of hG c'); iexact H
  have hO : ∀ n, Opens (Dl0X interp) (AnsUA interp A c) n ⊢ NormStepUA A interp G c := by
    intro n
    cases n with
    | zero => exact hX
    | succ n =>
      show iprop(_ ∨ _) ⊢ _
      iintro (HX | ⟨%t, %q, %c₁, %f₁, #Hd, HC, HF, HW⟩)
      · iapply hX; iexact HX
      unfold NormStepUA
      iexists c
      isplitl []
      · iapply (sameU_refl (GF := GF) (c := c)); iempintro
      iright; iexists t, q
      iframe Hd
      ileft
      isplitl [HC]
      · ileft; iexact HC
      iright; iexists c₁, f₁
      iframe HF
      iintro HD
      iexists n
      iapply HW; iexact HD
  unfold NormQUA
  iintro (H | ⟨%n, H⟩)
  · iapply (normStepUA_of hG c); iexact H
  · iapply (hO n); iexact H

end StepA

theorem umLR_normUA0 (A : C → tProp GF C) (G : World → C → Prop) (hG : NormSplitUA interp A G) {c : C} :
    (iprop(A c ∗ interp c) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(∃ c', SameU c c' ∗ now (G · c') ∗ A c' ∗ interp c') := fun w => by
  let Rel : C → C → IProp GF := sameAtLR w
  let Pl : C → C → Slot → LP GF C := fun d q t =>
    (iprop(∀ (c₀ : C) (f₀ : Finset (Islands2.End C)), liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ interp c₀ -∗
        AnsUA interp A d) : tProp GF C) w
  let PlF : C → C → Slot → C → Finset (Islands2.End C) → LP GF C := fun d q t c₁ f₁ =>
    (iprop(Dl0X interp t q c₁ f₁ -∗ ∃ n, Opens (Dl0X interp) (AnsUA interp A d) n) : tProp GF C) w
  let PlS : C → C → Slot → LP GF C := fun d q t =>
    (iprop(∀ f, Dl0X interp t q q f -∗ ∃ n, Opens (Dl0X interp) (AnsUA interp A d) n) : tProp GF C) w
  have hAns : ∀ c, (AnsUA interp A c : tProp GF C) w ⊢
      (iprop(∃ c', Graded.embed (Rel c' c) ∗ (NormQUA A interp c' : tProp GF C) w) : LP GF C) := by
    intro c
    unfold AnsUA
    refine (Pw.exists_at (Φ := fun c' : C => iprop(SameU c c' ∗ A c' ∗ interp c'))).1.trans (exists_elim fun c' => ?_)
    exact (sep_mono (sameU_embedAtLR (c' := c') (c := c)) or_intro_l).trans
      (exists_intro (Ψ := fun c' : C =>
        (iprop(Graded.embed (Rel c' c) ∗ (NormQUA A interp c' : tProp GF C) w) : LP GF C)) c')
  have hPl : ∀ c q (t : Slot) c₁ f₁,
      iprop(Graded.embed (FinM (GF := GF) (W := World) t c₁ f₁) ∗ Pl c q t) ∗
      (show LP GF C from fun f => iprop(⌜f = f₁⌝ ∧ (ii interp c₁ w f ∗ (fun _ _ _ _ => (emp : IProp GF)) t q c₁ f ∗
        Islands2.SatCert (GF := GF) w q c₁))) ⊢
        (iprop(∃ c', Graded.embed (Rel c' c) ∗ (NormQUA A interp c' : tProp GF C) w) : LP GF C) := by
    intro c q t c₁ f₁
    have hdrop : (show LP GF C from fun f => iprop(⌜f = f₁⌝ ∧ (ii interp c₁ w f ∗
        (fun _ _ _ _ => (emp : IProp GF)) t q c₁ f ∗ Islands2.SatCert (GF := GF) w q c₁))) ⊢
        (show LP GF C from fun f => iprop(interp c₁ w f ∗ (emp : IProp GF) ∗ Islands2.SatCert (GF := GF) w q c₁)) :=
      fun _ => and_elim_r
    refine (sep_mono_right (hdrop.trans (cert_fib (Y := interp c₁)))).trans ?_
    have L : (iprop((liftI (IslandsTok.FinR t c₁ f₁) ∗ (∀ (c₀ : C) (f₀ : Finset (Islands2.End C)),
        liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ interp c₀ -∗ AnsUA interp A c)) ∗
        (leU c₁ q ∗ interp c₁)) : tProp GF C) ⊢ AnsUA interp A c := by
      iintro ⟨⟨HF, H⟩, HA⟩; iapply H; iframe
    exact (L w).trans (hAns c)
  have hPlF : ∀ c q (t : Slot) c₁ f₁,
      PlF c q t c₁ f₁ ∗ (show LP GF C from fun f => iprop(⌜f = f₁⌝ ∧ (ii interp c₁ w f ∗
        (fun _ _ _ _ => (emp : IProp GF)) t q c₁ f ∗ Islands2.SatCert (GF := GF) w q c₁))) ⊢
        (iprop(∃ c', Graded.embed (Rel c' c) ∗ (NormQUA A interp c' : tProp GF C) w) : LP GF C) := by
    intro c q t c₁ f₁
    have hD : (show LP GF C from fun f => iprop(⌜f = f₁⌝ ∧ (ii interp c₁ w f ∗ (fun _ _ _ _ => (emp : IProp GF)) t q c₁ f ∗
        Islands2.SatCert (GF := GF) w q c₁))) ⊢ (Dl0X interp t q c₁ f₁ : tProp GF C) w :=
      (show (show LP GF C from fun f => iprop(⌜f = f₁⌝ ∧ (ii interp c₁ w f ∗ (fun _ _ _ _ => (emp : IProp GF)) t q c₁ f ∗
          Islands2.SatCert (GF := GF) w q c₁))) ⊢
          (show LP GF C from fun f => iprop((atFp f₁ (interp c₁) : tProp GF C) w f ∗ (emp : IProp GF) ∗
            Islands2.SatCert (GF := GF) w q c₁))
        from fun _ => pure_elim_left fun h => sep_mono_left (and_intro (pure_intro h) .rfl)).trans cert_fib
    refine (sep_mono_right hD).trans (wand_elim_left.trans ?_)
    exact (emp_sep.2.trans (sep_mono sameAtLR_refl or_intro_r)).trans
      (exists_intro (Ψ := fun c' : C =>
        (iprop(Graded.embed (Rel c' c) ∗ (NormQUA A interp c' : tProp GF C) w) : LP GF C)) c)
  have hT : ∀ c, (NormQUA A interp c : tProp GF C) w ⊢
      (iprop(∃ d : C, Graded.embed (Rel d c) ∗ (iprop((now (G · d) : tProp GF C) w ∗
          (iprop(A d ∗ interp d) : tProp GF C) w) ∨
        ∃ (t : Slot) (q : C), ⌜Islands.IWorld.dead w t.atom⌝ ∧
          ((Islands2.Lodger.DeadEndR (Islands2.RegXExtra.ClaimExtra (GF := GF) (W := World) (C := C))
              (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C)) t q ∗
            (Pl d q t ∨ ∃ (c₁ : C) (f₁ : Finset (Islands2.End C)),
              Graded.embed (Islands2.FinM (GF := GF) (W := World) t c₁ f₁) ∗ PlF d q t c₁ f₁)) ∨
          (Graded.tok (Islands2.End.show t q) (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) t) ∗
            PlS d q t)))) : LP GF C) := by
    intro c
    refine (Pw.entails_iff.mp (normQUA_step hG c) w).trans ?_
    unfold NormStepUA
    refine Pw.exists_at.1.trans ?_
    refine exists_mono fun d => sep_mono sameU_embedAtLR ?_
    refine or_mono .rfl ?_
    refine Pw.exists_at.1.trans (exists_mono fun t => ?_)
    refine Pw.exists_at.1.trans (exists_mono fun q => ?_)
    refine now_sep_elim (ν := fun x => t.atom ∈ x.dead) fun ht => (and_intro (pure_intro ht) ?_)
    refine or_mono (sep_mono (or_mono .rfl ?_) (or_mono .rfl ?_)) (sep_mono ?_ .rfl)
    · exact (Pw.exists_at (Φ := fun p : C => (Key t .show q p : tProp GF C))).1.trans (exists_elim fun _ => .rfl)
    · exact Pw.exists_at.1.trans (exists_mono fun c₁ => Pw.exists_at.1.trans (exists_mono fun f₁ => .rfl))
    · exact (Pw.exists_at (Φ := fun p : C => (Key t .show q p : tProp GF C))).1.trans (exists_elim fun _ => .rfl)
  have hPlS : ∀ c q (t : Slot) f₁,
      PlS c q t ∗ (show LP GF C from fun f => iprop(⌜f = f₁⌝ ∧ (ii interp q w f ∗ (fun _ _ _ _ => (emp : IProp GF)) t q q f ∗
        Islands2.SatCert (GF := GF) w q q))) ⊢
        (iprop(∃ c', Graded.embed (Rel c' c) ∗ (NormQUA A interp c' : tProp GF C) w) : LP GF C) := fun c q t f₁ =>
    (sep_mono_left ((Pw.forall_at (Φ := fun f => iprop(Dl0X interp t q q f -∗
      ∃ n, Opens (Dl0X interp) (AnsUA interp A c) n))).1.trans (forall_elim f₁))).trans (hPlF c q t q f₁)
  have hN := Islands2.Lodger.norm_lawLRU (interp := ii interp) (w := w) (c := c) Rel (fun _ _ _ => sameAtLR_trans)
    (fun c => (NormQUA A interp c : tProp GF C) w)
    (fun d => iprop((now (G · d) : tProp GF C) w ∗ (iprop(A d ∗ interp d) : tProp GF C) w)) Pl PlF
    (Islands2.RegXExtra.ClaimExtra (GF := GF) (W := World) (C := C))
    (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C))
    (fun _ _ _ _ => emp) hPl hPlF PlS hPlS hT
    (fun _ _ _ _ _ _ _ hL hpre hip hdis hPO =>
      (Islands2.Lodger.gol_take (by simp) hL hpre (.inl (by rw [hip])) hdis hPO).trans
        (bupd_mono (sep_elim_left.trans sep_emp.2)))
    (fun _ _ _ _ _ _ _ hL hpre hic hdis hPO =>
      (Islands2.Lodger.gol_take (by simp) hL hpre (.inr (by rw [hic])) hdis hPO).trans
        (bupd_mono (sep_elim_left.trans sep_emp.2)))
  have h0 : (iprop(A c ∗ interp c) : tProp GF C) w ⊢ (NormQUA A interp c : tProp GF C) w := or_intro_l
  refine (h0.trans hN).trans (UpdG_mono ?_)
  refine exists_elim fun c' => ?_
  exact (sep_mono_left (embed_at_empty (P := SameU c c') (w := w))).trans
    ((exists_intro (Ψ := fun c' : C =>
      (iprop(SameU c c' ∗ now (G · c') ∗ A c' ∗ interp c') : tProp GF C) w) c').trans
      (Pw.exists_at (Φ := fun c' : C => iprop(SameU (GF := GF) c c' ∗ now (G · c') ∗ A c' ∗ interp c'))).2)

variable [SeatReads GF C X interp] [Islands2.StoreBindReq GF World C (ii interp)] (R : IReq (ii interp)) (hU : HeadReq interp)

theorem islandsIdxUAModelLR :
    letI := islandsModelLR R hU
    IslandsIdxUA GF C interp := by
  letI := islandsModelLR R hU
  exact ⟨fun A G hG => letI := islandsFinModelLR R hU; normU_of_sameU (umLR_normUA0 A G hG)⟩

end BorrowCheck.BL.IslandsI
