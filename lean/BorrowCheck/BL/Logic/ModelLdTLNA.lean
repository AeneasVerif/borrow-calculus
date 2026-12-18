module

public import BorrowCheck.BL.Logic.ModelLdInst
public import BorrowCheck.BL.Logic.IslandsIdxA

@[expose] public noncomputable section

/-! L3: `normSUA` of `IslandsIdxA` over the lodger's registry: the loop of `umLR_normSU0` with the payload in its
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

local instance regXSeatLRNA : Islands2.RegX GF World C := regXSeat

attribute [local instance] idxCodesLR

variable {interp : C → tProp GF C}

section StepA

variable (A : C → tProp GF C)

def NormStepSUA (interp : C → tProp GF C) (G : World → C → Prop) (l : ℚ) (c : C) : tProp GF C :=
  iprop(∃ d, SameU c d ∗ ((now (G · d) ∗ A d ∗ SeatedC l (seat d) d (interp d)) ∨
    ∃ t q, dead t.atom ∗ (((Claim t q ∨ ∃ p, Key t .show q p) ∗
    ((∀ (c₀ : C) (f₀ : Finset (Islands2.End C)) (l₀ : ℚ) (p₀ : C), liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗
        liftI (IslandsTok.LvlR t l₀ p₀) ∗ SeatedC l₀ (seat q) c₀ (interp c₀) -∗ AnsSUA interp A l d) ∨
     ∃ (c₁ : C) (f₁ : Finset (Islands2.End C)), liftI (IslandsTok.FinR t c₁ f₁) ∗
      (DlSX interp t q c₁ f₁ -∗ ∃ n, Opens (DlSX interp) (AnsSUA interp A l d) n))) ∨
    ((∃ p, Key t .show q p) ∗ ∀ f,
      (DlSX interp t q q f -∗ ∃ n, Opens (DlSX interp) (AnsSUA interp A l d) n)))))

def NormQSUA (interp : C → tProp GF C) (l : ℚ) (c : C) : tProp GF C :=
  iprop((A c ∗ SeatedC l (seat c) c (interp c)) ∨ ∃ n, Opens (DlSX interp) (AnsSUA interp A l c) n)

variable {A}

theorem normStepSUA_of {G : World → C → Prop} {l : ℚ} (hG : NormSplitSUA interp A G l) (c : C) :
    A c ∗ SeatedC l (seat c) c (interp c) ⊢ NormStepSUA A interp G l c := by
  unfold NormStepSUA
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

theorem normStepSUA_same {G : World → C → Prop} {l : ℚ} {c c' : C} :
    SameU c c' ∗ NormStepSUA A interp G l c' ⊢ NormStepSUA A interp G l c := by
  unfold NormStepSUA
  iintro ⟨H1, ⟨%d, Hd, H⟩⟩
  iexists d
  iframe H
  iapply (sameU_trans (b := c'))
  iframe

theorem normQSUA_step {G : World → C → Prop} {l : ℚ} (hG : NormSplitSUA interp A G l) (c : C) :
    NormQSUA A interp l c ⊢ NormStepSUA A interp G l c := by
  have hX : AnsSUA interp A l c ⊢ NormStepSUA A interp G l c := by
    unfold AnsSUA
    iintro ⟨%c', H1, H⟩
    iapply (normStepSUA_same (c' := c'))
    isplitl [H1]; iexact H1
    iapply (normStepSUA_of hG c'); iexact H
  have hO : ∀ n, Opens (DlSX interp) (AnsSUA interp A l c) n ⊢ NormStepSUA A interp G l c := by
    intro n
    cases n with
    | zero => exact hX
    | succ n =>
      show iprop(_ ∨ _) ⊢ _
      iintro (HX | ⟨%t, %q, %c₁, %f₁, #Hd, HC, HF, HW⟩)
      · iapply hX; iexact HX
      unfold NormStepSUA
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
  unfold NormQSUA
  iintro (H | ⟨%n, H⟩)
  · iapply (normStepSUA_of hG c); iexact H
  · iapply (hO n); iexact H

end StepA

theorem umLR_normSUA0 (A : C → tProp GF C) (G : World → C → Prop) {l : ℚ} (hG : NormSplitSUA interp A G l) {c : C} :
    (iprop(A c ∗ SeatedC l (seat c) c (interp c)) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(∃ c', SameU c c' ∗ now (G · c') ∗ A c' ∗ SeatedC l (seat c') c' (interp c')) :=
    fun w => by
  let Rel : C → C → IProp GF := sameAtLR w
  let Pl : C → C → Slot → LP GF C := fun d q t =>
    (iprop(∀ (c₀ : C) (f₀ : Finset (Islands2.End C)) (l₀ : ℚ) (p₀ : C), liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗
        liftI (IslandsTok.LvlR t l₀ p₀) ∗ SeatedC l₀ (seat q) c₀ (interp c₀) -∗ AnsSUA interp A l d) : tProp GF C) w
  let PlF : C → C → Slot → C → Finset (Islands2.End C) → LP GF C := fun d q t c₁ f₁ =>
    (iprop(DlSX interp t q c₁ f₁ -∗ ∃ n, Opens (DlSX interp) (AnsSUA interp A l d) n) : tProp GF C) w
  let PlS : C → C → Slot → LP GF C := fun d q t =>
    (iprop(∀ f, DlSX interp t q q f -∗ ∃ n, Opens (DlSX interp) (AnsSUA interp A l d) n) : tProp GF C) w
  have hAns : ∀ c, (AnsSUA interp A l c : tProp GF C) w ⊢
      (iprop(∃ c', Graded.embed (Rel c' c) ∗ (NormQSUA A interp l c' : tProp GF C) w) : LP GF C) := by
    intro c
    unfold AnsSUA
    refine (Pw.exists_at (Φ := fun c' : C => iprop(SameU c c' ∗ A c' ∗ SeatedC l (seat c') c' (interp c')))).1.trans
      (exists_elim fun c' => ?_)
    exact (sep_mono (sameU_embedAtLR (c' := c') (c := c)) or_intro_l).trans
      (exists_intro (Ψ := fun c' : C =>
        (iprop(Graded.embed (Rel c' c) ∗ (NormQSUA A interp l c' : tProp GF C) w) : LP GF C)) c')
  have hPl : ∀ c q t c₁ f₁,
      iprop(Graded.embed (FinM (GF := GF) (W := World) t c₁ f₁) ∗ Pl c q t) ∗
      (show LP GF C from fun f => iprop(⌜f = f₁⌝ ∧ (interp c₁ w f ∗ GOL (GF := GF) (W := World) t q c₁ f ∗
        Islands2.SatCert (GF := GF) w q c₁))) ⊢
        (iprop(∃ c', Graded.embed (Rel c' c) ∗ (NormQSUA A interp l c' : tProp GF C) w) : LP GF C) := by
    intro c q t c₁ f₁
    refine (sep_mono_right ((show (show LP GF C from fun f => iprop(⌜f = f₁⌝ ∧ (interp c₁ w f ∗
        GOL (GF := GF) (W := World) t q c₁ f ∗ Islands2.SatCert (GF := GF) w q c₁))) ⊢
        (show LP GF C from fun f => iprop(GQo interp w t q c₁ f ∗ Islands2.SatCert (GF := GF) w q c₁))
        from fun _ => and_elim_r.trans ((sep_mono_right (sep_mono_left gol_go)).trans sep_assoc.2)).trans
      (sep_embed_fib.trans (sep_comm.1.trans (sep_mono_left satCert_leU))))).trans ?_
    refine (sep_mono_right (sep_mono_right (go_out (interp := interp) (w := w) (t := t) (q := q) (c₀ := c₁)))).trans ?_
    refine (sep_mono_right (sep_exists_left.1.trans (exists_mono fun _ => sep_exists_left.1))).trans ?_
    refine sep_exists_left.1.trans (exists_elim fun l₀ => sep_exists_left.1.trans (exists_elim fun p₀ => ?_))
    have L : (iprop((liftI (IslandsTok.FinR t c₁ f₁) ∗ (∀ (c₀ : C) (f₀ : Finset (Islands2.End C)) (l₀ : ℚ) (p₀ : C),
        liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ liftI (IslandsTok.LvlR t l₀ p₀) ∗
          SeatedC l₀ (seat q) c₀ (interp c₀) -∗ AnsSUA interp A l c)) ∗
        (leU c₁ q ∗ liftI (IslandsTok.LvlR t l₀ p₀) ∗ SeatedC l₀ (seat q) c₁ (interp c₁))) : tProp GF C) ⊢
        AnsSUA interp A l c := by
      iintro ⟨⟨HF, H⟩, HA⟩; iapply H; iframe
    exact (L w).trans (hAns c)
  have hPlF : ∀ c q t c₁ f₁,
      PlF c q t c₁ f₁ ∗ (show LP GF C from fun f => iprop(⌜f = f₁⌝ ∧ (interp c₁ w f ∗ GOL (GF := GF) (W := World) t q c₁ f ∗
        Islands2.SatCert (GF := GF) w q c₁))) ⊢
        (iprop(∃ c', Graded.embed (Rel c' c) ∗ (NormQSUA A interp l c' : tProp GF C) w) : LP GF C) := by
    intro c q t c₁ f₁
    have hD : (show LP GF C from fun f => iprop(⌜f = f₁⌝ ∧ (interp c₁ w f ∗ GOL (GF := GF) (W := World) t q c₁ f ∗
        Islands2.SatCert (GF := GF) w q c₁))) ⊢ (DlSX interp t q c₁ f₁ : tProp GF C) w := by
      refine (show (show LP GF C from fun f => iprop(⌜f = f₁⌝ ∧ (interp c₁ w f ∗ GOL (GF := GF) (W := World) t q c₁ f ∗
          Islands2.SatCert (GF := GF) w q c₁))) ⊢
          (show LP GF C from fun f => iprop((⌜f = f₁⌝ ∧ (interp c₁ w f ∗ GO (GF := GF) t q c₁ f)) ∗
            Islands2.SatCert (GF := GF) w q c₁))
        from fun _ => pure_elim_left fun h => (sep_mono_right (sep_mono_left gol_go)).trans
          (sep_assoc.2.trans (sep_mono_left (and_intro (pure_intro h) .rfl)))).trans ?_
      refine sep_embed_fib.trans ((sep_mono (go_outF (interp := interp)) satCert_leU).trans ?_)
      refine sep_comm.1.trans (sep_exists_left.1.trans (exists_elim fun l₀ => sep_exists_left.1.trans
        (exists_elim fun p₀ => ?_)))
      unfold DlSX
      exact ex2_at (Φ := fun (l₀ : ℚ) (p₀ : C) => iprop(leU c₁ q ∗ liftI (IslandsTok.LvlR t l₀ p₀) ∗
        SeatedC l₀ (seat q) c₁ (atFp f₁ (interp c₁)))) l₀ p₀ .rfl
    refine (sep_mono_right hD).trans (wand_elim_left.trans ?_)
    exact (emp_sep.2.trans (sep_mono sameAtLR_refl or_intro_r)).trans
      (exists_intro (Ψ := fun c' : C =>
        (iprop(Graded.embed (Rel c' c) ∗ (NormQSUA A interp l c' : tProp GF C) w) : LP GF C)) c)
  have hT : ∀ c, (NormQSUA A interp l c : tProp GF C) w ⊢
      (iprop(∃ d : C, Graded.embed (Rel d c) ∗ (iprop((now (G · d) : tProp GF C) w ∗
          (iprop(A d ∗ SeatedC l (seat d) d (interp d)) : tProp GF C) w) ∨
        ∃ (t : Slot) (q : C), ⌜Islands.IWorld.dead w t.atom⌝ ∧
          ((Islands2.Lodger.DeadEndR (Islands2.RegXExtra.ClaimExtra (GF := GF) (W := World) (C := C))
              (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C)) t q ∗
            (Pl d q t ∨ ∃ (c₁ : C) (f₁ : Finset (Islands2.End C)),
              Graded.embed (Islands2.FinM (GF := GF) (W := World) t c₁ f₁) ∗ PlF d q t c₁ f₁)) ∨
          (Graded.tok (Islands2.End.show t q) (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) t) ∗
            PlS d q t)))) : LP GF C) := by
    intro c
    refine (Pw.entails_iff.mp (normQSUA_step hG c) w).trans ?_
    unfold NormStepSUA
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
      PlS c q t ∗ (show LP GF C from fun f => iprop(⌜f = f₁⌝ ∧ (interp q w f ∗ GOL (GF := GF) (W := World) t q q f ∗
        Islands2.SatCert (GF := GF) w q q))) ⊢
        (iprop(∃ c', Graded.embed (Rel c' c) ∗ (NormQSUA A interp l c' : tProp GF C) w) : LP GF C) := fun c q t f₁ =>
    (sep_mono_left ((Pw.forall_at (Φ := fun f => iprop(DlSX interp t q q f -∗
      ∃ n, Opens (DlSX interp) (AnsSUA interp A l c) n))).1.trans (forall_elim f₁))).trans (hPlF c q t q f₁)
  have hN := Islands2.Lodger.norm_lawLRSU (ii interp) (w := w) (c := c) Rel (fun _ _ _ => sameAtLR_trans)
    (fun c => (NormQSUA A interp l c : tProp GF C) w)
    (fun d => iprop((now (G · d) : tProp GF C) w ∗ (iprop(A d ∗ SeatedC l (seat d) d (interp d)) : tProp GF C) w))
    Pl PlF hPl hPlF PlS hPlS hT
  have h0 : (iprop(A c ∗ SeatedC l (seat c) c (interp c)) : tProp GF C) w ⊢ (NormQSUA A interp l c : tProp GF C) w :=
    or_intro_l
  refine (h0.trans hN).trans (UpdG_mono ?_)
  refine exists_elim fun c' => ?_
  exact (sep_mono_left (embed_at_empty (P := SameU c c') (w := w))).trans
    ((exists_intro (Ψ := fun c' : C =>
      (iprop(SameU c c' ∗ now (G · c') ∗ A c' ∗ SeatedC l (seat c') c' (interp c')) : tProp GF C) w) c').trans
      (Pw.exists_at (Φ := fun c' : C => iprop(SameU (GF := GF) c c' ∗ now (G · c') ∗ A c' ∗
        SeatedC l (seat c') c' (interp c')))).2)

variable [SeatReads GF C X interp] [Islands2.StoreBindReq GF World C (ii interp)] (R : IReq (ii interp)) (hU : HeadReq interp)

theorem islandsIdxAModelLR :
    letI := islandsModelLR R hU
    IslandsIdxA GF C interp := by
  letI := islandsModelLR R hU
  exact ⟨fun A G _ hG => letI := islandsFinModelLR R hU; normU_of_sameU (umLR_normSUA0 A G hG)⟩

end BorrowCheck.BL.IslandsI
