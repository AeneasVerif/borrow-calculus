module

public import BorrowCheck.BL.Logic.ModelLdTLNLM

@[expose] public noncomputable section

/-! L3: the lodger's registry with its levels in a fixed `M` (`UMM M`), lifted to time-indexed propositions: the
    update and its modal instances, and at `M` the laws the loop of `normSL` runs: `normSUA`, I-12, I-13, the level
    of a lender in `M`, the functional log. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands (IWorld Newly)
open Islands2 (Codes Laws Pin RegG IReq UpdG UpdG_mono UpdG_intro UpdG_trans UpdG_frame_r LvlM FinM SeatG0 regXSeat regXSeatM)
open Islands2.Lodger (RegLG Liens LienLaws GOL evFinL FzRN)
open Islands2.Seat (SeatCodes)
open Islands2.Seat.SeatCodes (seat celled)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]
  [Liens World C] [Laws World C] [LienLaws World C] [Islands2.RegXExtra GF World C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

attribute [local instance] idxCodesLR

variable (interp : C → tProp GF C) in
/-- The update over the lodger's registry with its levels in `M`. -/
def UMM (M : Finset ℚ) (w : World) (P : LP GF C) : LP GF C :=
  letI : Islands2.RegX GF World C := regXSeatM M; Islands2.Lodger.updLR (ii interp) w P

variable {interp : C → tProp GF C}

section Upd

variable {M : Finset ℚ} {P Q : tProp GF C}

theorem updM_intro : P ⊢ updOf (UMM interp M) P := fun _ => UpdG_intro
theorem updM_mono (h : P ⊢ Q) : updOf (UMM interp M) P ⊢ updOf (UMM interp M) Q := fun w => UpdG_mono (h w)
theorem updM_trans : updOf (UMM interp M) (updOf (UMM interp M) P) ⊢ updOf (UMM interp M) P := fun _ => UpdG_trans
theorem updM_frame_r : updOf (UMM interp M) P ∗ Q ⊢ updOf (UMM interp M) iprop(P ∗ Q) := fun _ => UpdG_frame_r

open Iris.ProofMode in
instance fromModal_updM io (P : tProp GF C) :
    FromModal io modality_id True (updOf (UMM interp M) P) (updOf (UMM interp M) P) P where
  from_modal := by simp [modality_id]; exact updM_intro

open Iris.ProofMode in
instance elimModal_updM p io (P Q : tProp GF C) :
    ElimModal True p io false (updOf (UMM interp M) P) P (updOf (UMM interp M) Q) (updOf (UMM interp M) Q) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans <| updM_frame_r.trans <|
    (updM_mono wand_elim_right).trans updM_trans

end Upd

theorem umM_normSUA0 (M : Finset ℚ) (A : C → tProp GF C) (G : World → C → Prop) {l : ℚ} (hG : NormSplitSUA interp A G l) {c : C} :
    (iprop(A c ∗ SeatedC l (seat c) c (interp c)) : tProp GF C) ⊢
      updOf (UMM interp M) iprop(∃ c', SameU c c' ∗ now (G · c') ∗ A c' ∗ SeatedC l (seat c') c' (interp c')) :=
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
  have hN := Islands2.Lodger.norm_lawLRSUM M (ii interp) (w := w) (c := c) Rel (fun _ _ _ => sameAtLR_trans)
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

/-- I-12 `show_out`. -/
theorem umM_show_out (M : Finset ℚ) {n : Nat} {S : List Slot} {s : Slot} {c p p' : C} {l : ℚ} :
    (iprop(WrNLR n S ∗ alive s.atom ∗ Key s .show c p ∗ liftI (IslandsTok.LvlR s l p')) : tProp GF C) ⊢
      updOf (UMM interp M) iprop(SeatedC l (seat c) c (interp c) ∗ Hole s (.key .show c p) ∗
        WrNLR (GF := GF) (C := C) (n + 1) (s :: S)) := by
  intro w
  refine sep_left_comm.1.trans <| now_sep_elim (ν := fun x => s.atom ∉ x.dead) fun ha => ?_
  refine sep_comm.1.trans (sep_assoc.1.trans ?_)
  refine (sep_mono_right ((liftI_sep (ι := Islands2.End C) (A := LvlM (GF := GF) s l p')
    (B := Islands2.Lodger.WrN (GF := GF) (C := C) n S)).2 w)).trans ?_
  refine (tok_lift_in.trans (tokM_mono sep_assoc.2)).trans ?_
  refine (Islands2.Lodger.show_out_lawLRSM (M := M) (interp := ii interp) (w := w) (p := p') ha).trans (UpdG_mono ?_)
  refine exists_elim fun pin => pure_elim_left fun hk => ?_
  have hout : (show LP GF C from fun f => iprop(interp c w f ∗
      (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s ∗ SeatG0 (GF := GF) l (seat c) c f) ∗
      Islands2.Lodger.WrN (GF := GF) (C := C) (n + 1) (s :: S))) ⊢
      iprop((SQ interp l (seat c) c w ∗ Graded.embed (Islands2.Lodger.WrN (GF := GF) (C := C) (n + 1) (s :: S))) ∗
        Graded.embed (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s)) := fun f => by
    refine .trans ?_ (Graded.sep_intro_at
      (P := iprop(SQ interp l (seat c) c w ∗ Graded.embed (Islands2.Lodger.WrN (GF := GF) (C := C) (n + 1) (s :: S))))
      (Q := Graded.embed (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s))
      (f₁ := f) (f₂ := ∅) (Finset.union_empty f).symm (Finset.disjoint_empty_right f))
    iintro ⟨Hi, ⟨HKe, HS⟩, HW⟩
    isplitr [HKe]
    · iapply (Graded.sep_intro_at
        (P := SQ interp l (seat c) c w)
        (Q := Graded.embed (Islands2.Lodger.WrN (GF := GF) (C := C) (n + 1) (s :: S)))
        (f₁ := f) (f₂ := ∅) (Finset.union_empty f).symm (Finset.disjoint_empty_right f))
      isplitl [Hi HS]
      · unfold SQ; iframe
      · rw [Graded.embed_at]
        isplit
        · ipureintro; rfl
        · iexact HW
    · rw [Graded.embed_at]
      isplit
      · ipureintro; rfl
      · iexact HKe
  refine (sep_mono_left hout).trans <| sep_assoc.1.trans <|
    (sep_mono (sep_mono_left seated_out) (holeLR_close (w := w) (π := .key .show c p) hk)).trans ?_
  exact sep_assoc.1.trans (sep_mono_right sep_comm.1)

/-- I-13 `show_in`, with the guard at the old code's seat `seat c` and `⌜same⌝ ∧` for the field's `⌜same⌝ ∗` (a pure
    conjunct of `∗` may hold ends no resource accounts for). -/
theorem umM_show_in (M : Finset ℚ) (R : IReq (ii interp)) [Islands2.StoreBindReq GF World C (ii interp)]
    (hU : HeadReq interp) {n : Nat} {S : List Slot} {s : Slot}
    {c c' p p' : C} {l : ℚ} {Zs : List (Slot × C × Finset (Islands2.End C))} {Ds : List Atom} :
    (iprop(⌜IdxCodes.same (finOf Zs) (· ∈ Ds) c c'⌝ ∧ (evLog Zs Ds ∗ Hole s (.key .show c p) ∗
      liftI (IslandsTok.LvlR s l p') ∗ GuardC l (seat c) c' (interp c') ∗ WrNLR n (s :: S))) : tProp GF C) ⊢
      updOf (UMM interp M) iprop(Key s .show c' p ∗ WrNLR (GF := GF) (C := C) n S) := by
  refine pure_elim_left fun hs => show_in_prep.trans (pure_elim_left fun hΦ => ?_)
  intro w
  refine now_sep_elim (ν := fun x => ∀ m ∈ Ds, m ∈ x.dead) fun hD => ?_
  refine (sep_mono_left holeLR_open).trans <| wand_elim <| exists_elim fun pin => pure_elim_left fun hpin => wand_intro ?_
  obtain ⟨hk, hc⟩ : pin.isl.kind = .show ∧ pin.isl.code = c := hpin
  refine sep_assoc.1.trans <| (sep_mono_right (sep_mono_right ((sep_mono (guardC_lvl_at hU)
    ((liftI_sep (A := Islands2.Lodger.WrN (GF := GF) (C := C) n (s :: S))
    (B := evFinL (GF := GF) (W := World) Zs)).2 w)).trans sep_comm.1))).trans ?_
  refine (Islands2.Lodger.show_in_lawLRSM (M := M) (interp := ii interp) (w := w) (n := n) (S := S) (s := s) (pin := pin) (c' := c') (p := p') (l := l)
    (Zs := Zs) (Ds := Ds) hk hD (by rw [hc]; exact hs) (by rw [hc]; exact hΦ)
    (Q := iprop(Graded.embed (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) s) ∗
      Graded.embed iprop(Islands2.Lodger.WrN (GF := GF) (C := C) n (s :: S) ∗
      evFinL (GF := GF) (W := World) Zs) ∗ GQL interp s l p' (seat c) c' w)) fun f => ?_).trans (UpdG_mono ?_)
  · refine embed_sep_at.1.trans <| (sep_mono_right embed_sep_at.1).trans ?_
    rw [hc]
    unfold GQL
    iintro ⟨HKe, HR, %hφ, HI, HL, HG⟩
    icases (and_intro (R.fits c' w f) .rfl) $$ HI with ⟨%hf, HI⟩
    isplit
    · ipureintro; exact hf
    iframe HI HR HKe HL HG
    ipureintro; exact hφ.2.2
  · intro f
    rw [Graded.tok_at]
    iintro ⟨%hf, ⟨HKe, -⟩, HW, -⟩
    iapply (Graded.sep_intro_at
      (P := (Key (GF := GF) s .show c' p : tProp GF C) w)
      (Q := (WrNLR (GF := GF) (C := C) n S : tProp GF C) w)
      (f₁ := f) (f₂ := ∅) (Finset.union_empty f).symm (Finset.disjoint_empty_right f))
    isplitl [HKe]
    · unfold Key tokT Timed.lift Graded.tok
      isplit
      · ipureintro; exact hf
      · iexact HKe
    · unfold WrNLR liftI Timed.lift Graded.embed
      isplit
      · ipureintro; rfl
      · iexact HW

theorem umM_lvl_in (M : Finset ℚ) {t : Slot} {l : ℚ} {p : C} :
    (liftI (IslandsTok.LvlR (GF := GF) t l p) : tProp GF C) ⊢ updOf (UMM interp M) (liftI iprop(⌜l ∈ M⌝)) := fun w =>
  Islands2.Lodger.lvl_inM (M := M) (interp := ii interp) (w := w)

theorem umM_fin_agree (M : Finset ℚ) {t : Slot} {c c' : C} {f f' : Finset (Islands2.End C)} :
    (iprop(liftI (IslandsTok.FinR (GF := GF) t c f) ∗ liftI (IslandsTok.FinR t c' f')) : tProp GF C) ⊢
      updOf (UMM interp M) (liftI iprop(⌜c' = c ∧ f' = f⌝)) := fun w =>
  (liftI_sep (A := FinM (GF := GF) (W := World) t c f) (B := FinM (GF := GF) (W := World) t c' f')).2 w |>.trans
    (Islands2.Lodger.fin_agree_lawLRM (M := M) (interp := ii interp) (w := w))

end BorrowCheck.BL.IslandsI
