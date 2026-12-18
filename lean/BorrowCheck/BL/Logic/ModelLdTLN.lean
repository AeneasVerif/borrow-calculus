module

public import BorrowCheck.BL.Logic.ModelLdTLI
public import BorrowCheck.BL.Logic.ModelLdBaseGS

@[expose] public noncomputable section

/-! L3: `norm` / `normS` and `ticket_supp` of `IslandsG` over the lodger's registry, at the fields' statements. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands (IWorld Newly)
open Islands2 (Codes Laws Pin RegG IReq UpdG UpdG_mono LvlM regXSeat)
open Islands2.Lodger (RegLG Liens LienLaws GOL)
open Islands2.Seat (SeatCodes)
open Islands2.Seat.SeatCodes (seat)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]
  [Liens World C] [Laws World C] [LienLaws World C] [Islands2.RegXExtra GF World C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

local instance regXSeatLRN : Islands2.RegX GF World C := regXSeat

variable {interp : C → tProp GF C}

theorem gol_go {t : Slot} {q c₀ : C} {f : Finset (Islands2.End C)} :
    GOL (GF := GF) (W := World) t q c₀ f ⊢ GO (GF := GF) t q c₀ f := by
  unfold GOL GO
  iintro ⟨%lp, H⟩
  iexists lp.1, lp.2
  iexact H

/-- The ticket of the interface: an epoch and a route. -/
def TicketMLR (θ : Nat × List (Slot × Pin World C)) : tProp GF C := fun _ => Islands2.Lodger.TicketLR (GF := GF) θ.1 θ.2

/-- `NLe` at the world `w`, read without ends (the lodger's tokens). -/
def nleAtLR (w : World) (c' c : C) : IProp GF := (NLe c' c : tProp GF C) w ∅

theorem nle_fp0LR {c' c : C} : Fp0 (NLe c' c : tProp GF C) :=
  fp0_exists fun _ => fp0_exists fun _ => fp0_sep (fp0_sep (fp0_bigSepL (fun _ => fp0_liftI) _)
    (fp0_bigSepL (fun _ => fp0_now) _)) fp0_fact

theorem nleAtLR_trans {w : World} {a b c : C} : nleAtLR (GF := GF) w a b ∗ nleAtLR w b c ⊢ nleAtLR w a c :=
  (sep_comm.1.trans (Graded.sep_intro_at (P := (NLe b c : tProp GF C) w) (Q := (NLe a b : tProp GF C) w)
    (f₁ := ∅) (f₂ := ∅) (Finset.empty_union ∅).symm (Finset.disjoint_empty_left _))).trans
    (at₂ (sep_comm.1.trans (nle_trans (GF := GF) (C := C))) w ∅)

theorem nle_embedAtLR {w : World} {c' c : C} : (NLe c' c : tProp GF C) w ⊢ Graded.embed (nleAtLR w c' c) :=
  fp0_embed nle_fp0LR

theorem nleAtLR_refl {w : World} {c : C} : (emp : LP GF C) ⊢ Graded.embed (nleAtLR (GF := GF) w c c) :=
  (Pw.entails_iff.mp (nle_refl (GF := GF) (C := C) (c := c)) w).trans nle_embedAtLR

theorem umLR_normY (G : World → C → Prop) (hG : NormSplitY interp G) {c : C} :
    interp c ⊢ updOf (UMLR interp) iprop(∃ c', nleU c' c ∗ now (G · c') ∗ interp c') := fun w => by
  let Rel : C → C → IProp GF := nleAtLR w
  have hRt : ∀ a b c, Rel a b ∗ Rel b c ⊢ Rel a c := fun _ _ _ => nleAtLR_trans
  have hE : ∀ c' c, (NLe c' c : tProp GF C) w ⊢ Graded.embed (Rel c' c) := fun _ _ => nle_embedAtLR
  have hRefl : ∀ c, (emp : LP GF C) ⊢ Graded.embed (Rel c c) := fun _ => nleAtLR_refl
  let Pl : C → C → Slot → LP GF C := fun d q t =>
    (iprop(∀ c₀ f₀, liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ interp c₀ -∗ ∃ c', NLe c' d ∗ interp c') : tProp GF C) w
  let PlF : C → C → Slot → C → Finset (Islands2.End C) → LP GF C := fun d q t c₁ f₁ =>
    (iprop(Dl0X interp t q c₁ f₁ -∗ ∃ n, Opens (Dl0X interp) iprop(∃ c', NLe c' d ∗ interp c') n) : tProp GF C) w
  let PlS : C → C → Slot → LP GF C := fun d q t =>
    (iprop(∀ f, Dl0X interp t q q f -∗ ∃ n, Opens (Dl0X interp) iprop(∃ c', NLe c' d ∗ interp c') n) : tProp GF C) w
  have hPl : ∀ c q (t : Slot) c₀ f₀,
      Pl c q t ∗ (show LP GF C from fun f => iprop(⌜f = f₀⌝ ∧ (ii interp c₀ w f ∗
        (fun _ _ _ _ => (emp : IProp GF)) t q c₀ f ∗ Islands2.SatCert (GF := GF) w q c₀ ∗
        Islands2.FinM (GF := GF) (W := World) t c₀ f₀))) ⊢
        (iprop(∃ c', Graded.embed (Rel c' c) ∗ (NormQY interp c' : tProp GF C) w) : LP GF C) := by
    intro c q t c₀ f₀
    refine (sep_mono_right (cert_fin_fib (Y := interp c₀))).trans ?_
    refine (sep_mono_left ((Pw.forall_at (Φ := fun c₀ : C => iprop(∀ f₀, liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗
      interp c₀ -∗ ∃ c', NLe c' c ∗ interp c'))).1.trans ((forall_elim c₀).trans
      ((Pw.forall_at (Φ := fun f₀ => iprop(liftI (IslandsTok.FinR t c₀ f₀) ∗ leU c₀ q ∗ interp c₀ -∗
        ∃ c', NLe c' c ∗ interp c'))).1.trans (forall_elim f₀))))).trans (wand_elim_left.trans ?_)
    refine (Pw.exists_at (Φ := fun c' : C => iprop(NLe c' c ∗ interp c'))).1.trans (exists_elim fun c' => ?_)
    exact (sep_mono (hE c' c) or_intro_l).trans
      (exists_intro (Ψ := fun c' : C => (iprop(Graded.embed (Rel c' c) ∗ (NormQY interp c' : tProp GF C) w) : LP GF C)) c')
  have hPlF : ∀ c q (t : Slot) c₁ f₁,
      PlF c q t c₁ f₁ ∗ (show LP GF C from fun f => iprop(⌜f = f₁⌝ ∧ (ii interp c₁ w f ∗
        (fun _ _ _ _ => (emp : IProp GF)) t q c₁ f ∗ Islands2.SatCert (GF := GF) w q c₁))) ⊢
        (iprop(∃ c', Graded.embed (Rel c' c) ∗ (NormQY interp c' : tProp GF C) w) : LP GF C) := by
    intro c q t c₁ f₁
    have hD : (show LP GF C from fun f => iprop(⌜f = f₁⌝ ∧ (ii interp c₁ w f ∗ (fun _ _ _ _ => (emp : IProp GF)) t q c₁ f ∗
        Islands2.SatCert (GF := GF) w q c₁))) ⊢ (Dl0X interp t q c₁ f₁ : tProp GF C) w :=
      (show (show LP GF C from fun f => iprop(⌜f = f₁⌝ ∧ (ii interp c₁ w f ∗ (fun _ _ _ _ => (emp : IProp GF)) t q c₁ f ∗
          Islands2.SatCert (GF := GF) w q c₁))) ⊢
          (show LP GF C from fun f => iprop((atFp f₁ (interp c₁) : tProp GF C) w f ∗ (emp : IProp GF) ∗
            Islands2.SatCert (GF := GF) w q c₁))
        from fun _ => pure_elim_left fun h => sep_mono_left (and_intro (pure_intro h) .rfl)).trans cert_fib
    refine (sep_mono_right hD).trans (wand_elim_left.trans ?_)
    exact (emp_sep.2.trans (sep_mono (hRefl c) or_intro_r)).trans
      (exists_intro (Ψ := fun c' : C => (iprop(Graded.embed (Rel c' c) ∗ (NormQY interp c' : tProp GF C) w) : LP GF C)) c)
  have hT : ∀ c, (NormQY interp c : tProp GF C) w ⊢
      (iprop(∃ d : C, Graded.embed (Rel d c) ∗ (((now (G · d) : tProp GF C) w ∗ ii interp d w) ∨
        ∃ (t : Slot) (q : C), ⌜Islands.IWorld.dead w t.atom⌝ ∧
          ((Islands2.Lodger.DeadEndR (Islands2.RegXExtra.ClaimExtra (GF := GF) (W := World) (C := C))
              (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C)) t q ∗
            (Pl d q t ∨ ∃ (c₁ : C) (f₁ : Finset (Islands2.End C)),
              Graded.embed (Islands2.FinM (GF := GF) (W := World) t c₁ f₁) ∗ PlF d q t c₁ f₁)) ∨
          (Graded.tok (Islands2.End.show t q) (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) t) ∗
            PlS d q t)))) : LP GF C) := by
    intro c
    refine (Pw.entails_iff.mp (normQY_step hG c) w).trans ?_
    unfold NormStepY
    refine Pw.exists_at.1.trans ?_
    refine exists_mono fun d => sep_mono (hE d c) ?_
    refine or_mono .rfl ?_
    refine Pw.exists_at.1.trans (exists_mono fun t => ?_)
    refine Pw.exists_at.1.trans (exists_mono fun q => ?_)
    refine now_sep_elim (ν := fun x => t.atom ∈ x.dead) fun ht => (and_intro (pure_intro ht) ?_)
    refine or_mono (sep_mono (or_mono .rfl ?_) (or_mono .rfl ?_)) (sep_mono ?_ .rfl)
    · exact (Pw.exists_at (Φ := fun p : C => (Key t .show q p : tProp GF C))).1.trans (exists_elim fun _ => .rfl)
    · exact Pw.exists_at.1.trans (exists_mono fun c₁ => Pw.exists_at.1.trans (exists_mono fun f₁ => .rfl))
    · exact (Pw.exists_at (Φ := fun p : C => (Key t .show q p : tProp GF C))).1.trans (exists_elim fun _ => .rfl)
  have hPlS : ∀ c q t f₁,
      PlS c q t ∗ (show LP GF C from fun f => iprop(⌜f = f₁⌝ ∧ (ii interp q w f ∗
        (fun _ _ _ _ => (emp : IProp GF)) t q q f ∗ Islands2.SatCert (GF := GF) w q q))) ⊢
        (iprop(∃ c', Graded.embed (Rel c' c) ∗ (NormQY interp c' : tProp GF C) w) : LP GF C) := fun c q t f₁ =>
    (sep_mono_left ((Pw.forall_at (Φ := fun f => iprop(Dl0X interp t q q f -∗
      ∃ n, Opens (Dl0X interp) iprop(∃ c', NLe c' c ∗ interp c') n))).1.trans (forall_elim f₁))).trans (hPlF c q t q f₁)
  have hN := Islands2.Lodger.norm_lawLRK (interp := ii interp) (w := w) (c := c) Rel hRt
    (fun c => (NormQY interp c : tProp GF C) w)
    (fun d => iprop((now (G · d) : tProp GF C) w ∗ ii interp d w)) Pl PlF
    (Islands2.RegXExtra.ClaimExtra (GF := GF) (W := World) (C := C))
    (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C)) (fun _ _ _ _ => emp) hPl hPlF PlS hPlS hT
    (fun _ _ _ _ _ _ _ hL hpre hip hdis hPO =>
      (Islands2.Lodger.gol_take (by simp) hL hpre (.inl (by rw [hip])) hdis hPO).trans
        (bupd_mono (sep_elim_left.trans sep_emp.2)))
    (fun _ _ _ _ _ _ _ hL hpre hic hdis hPO =>
      (Islands2.Lodger.gol_take (by simp) hL hpre (.inr (by rw [hic])) hdis hPO).trans
        (bupd_mono (sep_elim_left.trans sep_emp.2)))
  have h0 : interp c w ⊢ (NormQY interp c : tProp GF C) w := or_intro_l
  refine (h0.trans hN).trans (UpdG_mono ?_)
  refine exists_elim fun c' => ?_
  exact (sep_mono_left (embed_at_empty (P := nleU c' c) (w := w))).trans
    ((exists_intro (Ψ := fun c' : C => (iprop(nleU c' c ∗ now (G · c') ∗ interp c') : tProp GF C) w) c').trans
      (Pw.exists_at (Φ := fun c' : C => iprop(nleU (GF := GF) c' c ∗ now (G · c') ∗ interp c'))).2)

theorem umLR_normSY (G : World → C → Prop) {l : ℚ} (hG : NormSplitSY interp G l) {c : C} :
    (SeatedC l (seat c) c (interp c) : tProp GF C) ⊢
      updOf (UMLR interp) iprop(∃ c', nleU c' c ∗ now (G · c') ∗ SeatedC l (seat c') c' (interp c')) := fun w => by
  let Pl : C → C → Slot → LP GF C := fun d q t =>
    (iprop(∀ (c₀ : C) (l₀ : ℚ) (p₀ : C) (f₀ : Finset (Islands2.End C)), liftI (IslandsTok.FinR t c₀ f₀) ∗
      leU c₀ q ∗ liftI (IslandsTok.LvlR t l₀ p₀) ∗ SeatedC l₀ (seat q) c₀ (interp c₀) -∗ AnsSY interp l d) : tProp GF C) w
  let PlF : C → C → Slot → C → Finset (Islands2.End C) → LP GF C := fun d q t c₁ f₁ =>
    (iprop(DlSX interp t q c₁ f₁ -∗ ∃ n, Opens (DlSX interp) (AnsSY interp l d) n) : tProp GF C) w
  let PlS : C → C → Slot → LP GF C := fun d q t =>
    (iprop(∀ f, DlSX interp t q q f -∗ ∃ n, Opens (DlSX interp) (AnsSY interp l d) n) : tProp GF C) w
  have hAns : ∀ c, (AnsSY interp l c : tProp GF C) w ⊢
      (iprop(∃ c', Graded.embed (nleAtLR w c' c) ∗ (NormQSY interp l c' : tProp GF C) w) : LP GF C) := by
    intro c
    unfold AnsSY
    refine (Pw.exists_at (Φ := fun c' : C => iprop(nleU c' c ∗ SeatedC l (seat c') c' (interp c')))).1.trans
      (exists_elim fun c' => ?_)
    exact (sep_mono (nle_embedAtLR (c' := c') (c := c)) or_intro_l).trans
      (exists_intro (Ψ := fun c' : C => (iprop(Graded.embed (nleAtLR w c' c) ∗ (NormQSY interp l c' : tProp GF C) w) : LP GF C)) c')
  have hPl : ∀ c q t c₀ f₀,
      Pl c q t ∗ (show LP GF C from fun f => iprop(⌜f = f₀⌝ ∧ (interp c₀ w f ∗ GOL (GF := GF) (W := World) t q c₀ f ∗
        Islands2.SatCert (GF := GF) w q c₀ ∗ Islands2.FinM (GF := GF) (W := World) t c₀ f₀))) ⊢
        (iprop(∃ c', Graded.embed (nleAtLR w c' c) ∗ (NormQSY interp l c' : tProp GF C) w) : LP GF C) := by
    intro c q t c₀ f₀
    have hS : (show LP GF C from fun f => iprop(⌜f = f₀⌝ ∧ (interp c₀ w f ∗ GOL (GF := GF) (W := World) t q c₀ f ∗
        Islands2.SatCert (GF := GF) w q c₀ ∗ Islands2.FinM (GF := GF) (W := World) t c₀ f₀))) ⊢
        (show LP GF C from fun f => iprop((interp c₀ w f ∗ GOL (GF := GF) (W := World) t q c₀ f ∗
          Islands2.SatCert (GF := GF) w q c₀) ∗ Islands2.FinM (GF := GF) (W := World) t c₀ f₀)) :=
      fun _ => pure_elim_left fun _ => (sep_mono_right sep_assoc.2).trans sep_assoc.2
    refine (sep_mono_right (hS.trans sep_embed_fib)).trans ((sep_mono_right sep_comm.1).trans (sep_assoc.2.trans ?_))
    refine (sep_mono_right ((show (show LP GF C from fun f => iprop(interp c₀ w f ∗ GOL (GF := GF) (W := World) t q c₀ f ∗
        Islands2.SatCert (GF := GF) w q c₀)) ⊢
        (show LP GF C from fun f => iprop(GQo interp w t q c₀ f ∗ Islands2.SatCert (GF := GF) w q c₀))
        from fun _ => (sep_mono_right (sep_mono_left gol_go)).trans sep_assoc.2).trans
      (sep_embed_fib.trans (sep_comm.1.trans (sep_mono_left satCert_leU))))).trans ?_
    refine (sep_mono_right (sep_mono_right (go_out (interp := interp) (w := w) (t := t) (q := q) (c₀ := c₀)))).trans ?_
    refine (sep_mono_right (sep_exists_left.1.trans (exists_mono fun _ => sep_exists_left.1))).trans ?_
    refine sep_exists_left.1.trans (exists_elim fun l₀ => sep_exists_left.1.trans (exists_elim fun p₀ => ?_))
    have L : (iprop(((∀ (c₀ : C) (l₀ : ℚ) (p₀ : C) (f₀ : Finset (Islands2.End C)), liftI (IslandsTok.FinR t c₀ f₀) ∗
        leU c₀ q ∗ liftI (IslandsTok.LvlR t l₀ p₀) ∗ SeatedC l₀ (seat q) c₀ (interp c₀) -∗ AnsSY interp l c) ∗
        liftI (IslandsTok.FinR t c₀ f₀)) ∗
        (leU c₀ q ∗ liftI (IslandsTok.LvlR t l₀ p₀) ∗ SeatedC l₀ (seat q) c₀ (interp c₀))) : tProp GF C) ⊢
        AnsSY interp l c := by
      iintro ⟨⟨H, HF⟩, HA⟩; iapply H; isplitl [HF]; iexact HF; iexact HA
    exact (L w).trans (hAns c)
  have hPlF : ∀ c q t c₁ f₁,
      PlF c q t c₁ f₁ ∗ (show LP GF C from fun f => iprop(⌜f = f₁⌝ ∧ (interp c₁ w f ∗ GOL (GF := GF) (W := World) t q c₁ f ∗
        Islands2.SatCert (GF := GF) w q c₁))) ⊢
        (iprop(∃ c', Graded.embed (nleAtLR w c' c) ∗ (NormQSY interp l c' : tProp GF C) w) : LP GF C) := by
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
    exact (emp_sep.2.trans (sep_mono nleAtLR_refl or_intro_r)).trans
      (exists_intro (Ψ := fun c' : C => (iprop(Graded.embed (nleAtLR w c' c) ∗ (NormQSY interp l c' : tProp GF C) w) : LP GF C)) c)
  have hT : ∀ c, (NormQSY interp l c : tProp GF C) w ⊢
      (iprop(∃ d : C, Graded.embed (nleAtLR w d c) ∗ (iprop((now (G · d) : tProp GF C) w ∗
          (SeatedC l (seat d) d (interp d) : tProp GF C) w) ∨
        ∃ (t : Slot) (q : C), ⌜Islands.IWorld.dead w t.atom⌝ ∧
          ((Islands2.Lodger.DeadEndR (Islands2.RegXExtra.ClaimExtra (GF := GF) (W := World) (C := C))
              (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C)) t q ∗
            (Pl d q t ∨ ∃ (c₁ : C) (f₁ : Finset (Islands2.End C)),
              Graded.embed (Islands2.FinM (GF := GF) (W := World) t c₁ f₁) ∗ PlF d q t c₁ f₁)) ∨
          (Graded.tok (Islands2.End.show t q) (Islands2.RegXExtra.KeyExtra (GF := GF) (W := World) (C := C) t) ∗
            PlS d q t)))) : LP GF C) := by
    intro c
    refine (normQSY_step hG c w).trans ?_
    unfold NormStepSY
    refine Pw.exists_at.1.trans ?_
    refine exists_mono fun d => sep_mono nle_embedAtLR ?_
    refine or_mono .rfl ?_
    refine Pw.exists_at.1.trans (exists_mono fun t => ?_)
    refine Pw.exists_at.1.trans (exists_mono fun q => ?_)
    refine now_sep_elim (ν := fun x => t.atom ∈ x.dead) fun ht => (and_intro (pure_intro ht) ?_)
    refine or_mono (sep_mono (or_mono .rfl ?_) (or_mono .rfl ?_)) (sep_mono ?_ .rfl)
    · exact (Pw.exists_at (Φ := fun p : C => (Key t .show q p : tProp GF C))).1.trans (exists_elim fun _ => .rfl)
    · exact Pw.exists_at.1.trans (exists_mono fun c₁ => Pw.exists_at.1.trans (exists_mono fun f₁ => .rfl))
    · exact (Pw.exists_at (Φ := fun p : C => (Key t .show q p : tProp GF C))).1.trans (exists_elim fun _ => .rfl)
  have hPlS : ∀ c q t f₁,
      PlS c q t ∗ (show LP GF C from fun f => iprop(⌜f = f₁⌝ ∧ (interp q w f ∗ GOL (GF := GF) (W := World) t q q f ∗
        Islands2.SatCert (GF := GF) w q q))) ⊢
        (iprop(∃ c', Graded.embed (nleAtLR w c' c) ∗ (NormQSY interp l c' : tProp GF C) w) : LP GF C) := fun c q t f₁ =>
    (sep_mono_left ((Pw.forall_at (Φ := fun f => iprop(DlSX interp t q q f -∗
      ∃ n, Opens (DlSX interp) (AnsSY interp l c) n))).1.trans (forall_elim f₁))).trans (hPlF c q t q f₁)
  have hN := Islands2.Lodger.norm_lawLRSYK (interp := ii interp) (w := w) (c := c) (nleAtLR w) (fun _ _ _ => nleAtLR_trans)
    (fun c => (NormQSY interp l c : tProp GF C) w)
    (fun d => iprop((now (G · d) : tProp GF C) w ∗ (SeatedC l (seat d) d (interp d) : tProp GF C) w)) Pl PlF
    hPl hPlF PlS hPlS hT
  have h0 : (SeatedC l (seat c) c (interp c) : tProp GF C) w ⊢ (NormQSY interp l c : tProp GF C) w := or_intro_l
  refine (h0.trans hN).trans (UpdG_mono ?_)
  refine exists_elim fun c' => ?_
  exact (sep_mono_left (embed_at_empty (P := nleU c' c) (w := w))).trans
    ((exists_intro (Ψ := fun c' : C => (iprop(nleU c' c ∗ now (G · c') ∗ SeatedC l (seat c') c' (interp c')) : tProp GF C) w)
      c').trans (Pw.exists_at (Φ := fun c' : C => iprop(nleU (GF := GF) c' c ∗ now (G · c') ∗
        SeatedC l (seat c') c' (interp c')))).2)

end BorrowCheck.BL.IslandsI
