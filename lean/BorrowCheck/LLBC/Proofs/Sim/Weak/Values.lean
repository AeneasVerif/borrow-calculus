module

public import BorrowCheck.LLBC.Proofs.Sim.Translation.Layout
import all BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand

@[expose] public section

namespace BorrowCheck.LLBCA

open private bcCopy_wf_shape from BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand

private theorem compat_view {D : BC.DeclCtx} {v : Value} {τ : BC.Value}
    (h : CompatType D v τ) : BC.Compat D v.toBC τ := h


private theorem weak_future {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ t : BC.Value} {ts : List BC.Value}
    (hτ : τ.WellFormed D Δ.toBC)
    (hs : ∀ u ∈ ts, u.WellFormed D Δ.toBC ∧ BC.Compat D τ u)
    (ht : t ∈ τ :: ts) : t.WellFormed D Δ.toBC ∧ BC.Compat D (latestFuture τ ts) t := by
  have hlast := (weak_latestFuture hτ.toL (fun u hu => ⟨(hs u hu).1.toL, (hs u hu).2⟩)).2
  rcases List.mem_cons.mp ht with rfl | ht
  · exact ⟨hτ, hlast.symm⟩
  · exact ⟨(hs t ht).1, hlast.symm.trans (hs t ht).2⟩

private theorem weak_adt_fold {D : BC.DeclCtx} {Δ : TyVarCtx}
    {T : String} {Td : BC.TypeDecl} {tag : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {αs : List (Option Lifetime)}
    {ts : List BC.Value} {vs : List Value}
    (h : (Value.adt T tag cons αs? ts vs).WeakWellFormed D Δ)
    (hd : D.HasTypeDecl T Td) (ha : αs.length = Td.lifetimes.length) :
    BC.Compat D (Value.adt T tag cons αs? ts vs).toBC (.adt T (αs.map BC.LftVar.ofOpt) ts) := by
  have hbc := h.toBC
  have hcl := h.toBC_closed
  obtain ⟨⟨Td', hd', hshape, hα, ht, hn, hfields⟩, hvs, hargs⟩ := h
  cases hd'.unique hd
  have hfoldCl : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).Closed := by
    refine ⟨fun α hα => ?_, values_closedIn_of_forall fun τ hτ => (hargs τ hτ).closed⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα
    exact BC.LftVar.closedIn_ofOpt [] a
  apply BC.Compat.ofShapeRec hbc
    (BC.Value.WellFormedL.adt_iff.mpr
      ⟨⟨Td, hd, by simpa only [List.length_map] using ha.symm, ht.symm⟩,
        (fun _x _hx => (hargs _x _hx).toL)⟩) hcl hfoldCl
  cases cons with
  | false =>
      cases αs? with
      | none => cases hshape.mpr rfl
      | some => simp only [Value.toBC, BC.Value.shape]
  | true => simp [Value.toBC, BC.Value.shape]

/-- The visible type of a weakly well-formed function pointer is layout-compatible with any
    type at which the pointer is pinned, which is well formed. -/
private theorem pin_compat_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_b : LLBCA.LftCtx}
    {f : String} {τs : List BC.Value} {τ_fn τ_fn_0 τ : BC.Value} (hD : D.WellFormed)
    (hw : (Value.fnPtr f τs τ_fn τ_fn_0).WeakWellFormed D Δ) (hp : PinProt D Δ Γ Γ_b f τs τ true) :
    BC.Compat D τ_fn τ ∧ BC.Value.WellFormed D Δ.toBC τ := by
  obtain ⟨hτs, -, f_d, hf, ⟨βs, κs, -, hc⟩, hlτ, -, -⟩ := hw
  obtain ⟨hwτ, βs', κs', -, hc'⟩ := Pin.wf hD hf hlτ hτs hp
  exact ⟨hc.symm.trans
    ((BC.FunDecl.sig_compat hD hf βs βs' κs κs' hlτ hlτ hτs hτs rfl).trans hc'), hwτ⟩

theorem SharedSubtypeVTP.toBC_compat_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_b Γ : LLBCA.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTP Γ_b D Δ Γ v τ) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) : BC.Compat D v.toBC τ := by
  induction h with
  | lit hv ht hs =>
      subst hv; subst ht
      exact (Value.literal_toBC_compat D _ _).trans (hs.toCompatRec hD (by simp))
  | fnPtr hv _ hs =>
      subst hv
      simp only [Value.toBC]
      exact (pin_compat_weak hD hw hs).1
  | symbolicElim hv ht hs ih =>
      rename_i Γ source target s vis lv lt
      subst hv; subst ht
      have hc := ih trivial
      simp only [Value.toBC] at hc ⊢
      cases vis with
      | false => simpa only [Value.toBC] using hc
      | true =>
          simp only [Value.toBC]
          exact .symbolic rfl hc
  | symbolicSubtype hv ht hs ih =>
      rename_i Γ source target s vis lv lt
      subst hv; subst ht
      have hc := ih trivial
      simp only [Value.toBC] at hc ⊢
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact hc.trans (BC.Compat.symbolic rfl (.refl rfl)).symm
      | true =>
          simp only [Value.toBC]
          exact (BC.Compat.symbolic rfl hc).trans
            (BC.Compat.symbolic rfl (.refl rfl)).symm
  | ifThenElseTrue hv ht hi hpin ih =>
      subst hv; subst ht
      have hc := ih hw.1
      have hcOther := hw.2.2.2.1.symm.trans (hpin.toCompatRec hD hw.2.2.2.2.toL)
      have hwo := (hpin.wellFormedL_iff hD).mp hw.2.2.2.2.toL
      apply BC.Compat.ofShapeRec hw.toBC
        (BC.Value.WellFormedL.ifThenElse_iff.mpr
          ⟨hc.symm.trans (hw.2.2.1.trans hcOther),
            (hc.wellFormedL_iff hD).mp hw.1.toBC, hwo⟩) hw.toBC_closed
        ⟨(BC.Compat.closed_iff hD hc).mp hw.1.toBC_closed,
          (BC.Compat.closed_iff hD hcOther).mp hw.2.1.closed⟩
      simpa only [Value.toBC, if_true, BC.Value.shape] using hc.toShape
  | ifThenElseFalse hv ht hpin hi ih =>
      subst hv; subst ht
      have hc := ih hw.1
      have hcOther := hw.2.2.2.1.symm.trans (hpin.toCompatRec hD hw.2.2.2.2.toL)
      have hwo := (hpin.wellFormedL_iff hD).mp hw.2.2.2.2.toL
      apply BC.Compat.ofShapeRec hw.toBC
        (BC.Value.WellFormedL.ifThenElse_iff.mpr
          ⟨hcOther.symm.trans (hw.2.2.1.symm.trans hc), hwo,
            (hc.wellFormedL_iff hD).mp hw.1.toBC⟩) hw.toBC_closed
        ⟨(BC.Compat.closed_iff hD hcOther).mp hw.2.1.closed,
          (BC.Compat.closed_iff hD hc).mp hw.1.toBC_closed⟩
      simpa only [Value.toBC, Bool.false_eq_true, if_false, BC.Value.shape] using hcOther.toShape
  | var hv ht hc =>
      subst hv; subst ht
      simp only [Value.toBC]
      exact .refl rfl
  | tuple hv ht hlen hs ih =>
      rename_i Γ v τ vs ts
      subst hv; subst ht
      simp only [Value.toBC]
      refine .tuple rfl rfl (by simpa using hlen) ?_
      intro i hi
      have hiv : i < vs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using
        ih i hiv (hw.get (List.getElem?_eq_getElem hiv))
  | mutBorrow hv ht hl hp hs ih =>
      subst hv; subst ht
      obtain ⟨hcv, hwv, hwp, hpin, hwpin⟩ := hw
      have hpc := (hp.closed_iff hD).mpr (BC.Value.WellFormed.closed _ hwpin)
      have hwview := (hp.wellFormedL_iff hD hpc).mpr hwpin.toL
      have hcp := hpin.trans (hp.toCompatRec hD hwview hpc).symm
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl hcp (ih hwv)
  | cyclicMutBorrow hv ht hl hp hc =>
      subst hv; subst ht
      obtain ⟨-, -, -, -, -, hcp, hwp₀, hcc, -⟩ := hw
      have hpc := (hp.closed_iff hD).mpr (BC.Value.WellFormed.closed _ hwp₀)
      have hwp' := (hp.wellFormedL_iff hD hpc).mpr hwp₀.toL
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (hcp.trans (hp.toCompatRec hD hwp' hpc).symm)
        (hcc.symm.trans (hc.toCompat hD))
  | deadMutBorrow hv ht hl hp hc =>
      subst hv; subst ht
      obtain ⟨-, -, -, hcp, hwp₀, hcc, -⟩ := hw
      have hpc := (hp.closed_iff hD).mpr (BC.Value.WellFormed.closed _ hwp₀)
      have hwp' := (hp.wellFormedL_iff hD hpc).mpr hwp₀.toL
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (hcp.trans (hp.toCompatRec hD hwp' hpc).symm)
        (hcc.symm.trans (hc.toCompat hD))
  | shrBorrow hv ht hl hs =>
      subst hv; subst ht
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (hw.1.symm.trans (hs.pkill.toCompatRec hD hw.2.1.toL))
  | deadShrBorrow hv ht hl hs =>
      subst hv; subst ht
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (hw.2.1.symm.trans (hs.pkill.toCompatRec hD hw.2.2.toL))
  | mutLoan hv hl hm hs =>
      rename_i Γ v τ vis ℓ α₀ α β base view ts
      subst hv
      obtain ⟨ht, hc⟩ := weak_future hw.1 hw.2 hm
      have hc' := (BC.Compat.mutLoan rfl hc.symm).symm.trans
        (hs.pkill.toCompatRec hD (BC.Value.WellFormedL.mutLoan_iff.mpr ht.toL))
      cases vis with
      | false => simpa only [Value.toBC] using hc'
      | true =>
          simp only [Value.toBC]
          exact BC.Compat.mutLoan (α := some α) rfl hc'
  | cyclicMutLoan hv hm hs =>
      rename_i Γ v τ vis ℓ A α β base view ts
      subst hv
      obtain ⟨ht, hc⟩ := weak_future hw.1 hw.2 hm
      have hc' := (BC.Compat.mutLoan rfl hc.symm).symm.trans
        (hs.pkill.toCompatRec hD (BC.Value.WellFormedL.mutLoan_iff.mpr ht.toL))
      cases vis with
      | false => simpa only [Value.toBC] using hc'
      | true => simpa only [Value.toBC] using BC.Compat.mutLoan (α := α) rfl hc'
  | virtualMutLoan hv hl hm hs =>
      subst hv
      obtain ⟨ht, hc⟩ := weak_future hw.2.2.1 hw.2.2.2 hm
      simp only [Value.toBC]
      exact .mutLoan (α := some _) rfl ((BC.Compat.mutLoan rfl hc.symm).symm.trans
        (hs.pkill.toCompatRec hD (BC.Value.WellFormedL.mutLoan_iff.mpr ht.toL)))
  | fakeMutLoan hv ht hl hs ih =>
      subst hv; subst ht
      simp only [Value.toBC]
      exact .mutLoan rfl (BC.Compat.mutLoan rfl (ih hw).symm).symm
  | virtualMutLoanSkip hv hs ih =>
      subst hv
      have hc := (weak_latestFuture hw.2.2.1.toL (fun _x _hx => ⟨(hw.2.2.2 _x _hx).1.toL, (hw.2.2.2 _x _hx).2⟩)).2
      simp only [Value.toBC]
      exact .mutLoan (α := some _) rfl (hc.symm.trans ((compat_view hw.2.1).symm.trans (ih hw.1)))
  | fakeMutLoanSkip hv hs ih =>
      subst hv
      simp only [Value.toBC]
      exact .mutLoan rfl (ih hw)
  | shrLoan hv ht hs ih =>
      rename_i Γ v τ vis ℓ α β body target
      subst hv; subst ht
      have hc := (BC.Compat.shrLoan (α := β) rfl (ih hw).symm).symm
      cases vis with
      | false => simpa only [Value.toBC] using hc
      | true => simpa only [Value.toBC] using BC.Compat.shrLoan (α := α) rfl hc
  | box hv ht hs ih =>
      subst hv; subst ht
      simp only [Value.toBC]
      exact .box rfl rfl (ih hw)
  | botBot hv ht hc =>
      subst hv; subst ht
      simp only [Value.toBC]
      exact .bot rfl (BC.Compat.bot rfl hc.symm).symm
  | botEnter hv hs ih =>
      subst hv
      simp only [Value.toBC]
      exact .bot rfl ((compat_view hw.1).symm.trans (ih hw.2.1))
  | adt hv ht hd hα hlenτ hc hm hf hlen hs ih =>
      subst hv; subst ht
      exact (weak_adt_fold hw hd hα).trans (.adt rfl rfl rfl hlenτ hc)
  | cons hv ht hlenτ hc hlen hs ih =>
      subst hv; subst ht
      rename_i Γ T n cons αs ts ts' vs fs
      have hwhole := hw
      obtain ⟨⟨Td, hd, hshape, ha, ht, hm, hf⟩, hvs, hh⟩ := hw
      have hα : (αs.getD (List.replicate Td.lifetimes.length none)).length =
          Td.lifetimes.length := by
        cases αs with
        | none => simp
        | some as => exact ha as rfl
      obtain ⟨hlenf, hfields⟩ := hf _ rfl
      refine (weak_adt_fold hwhole hd ?_).trans (BC.Compat.symm (.consAdt rfl rfl hd ?_
        hlenτ.symm (fun j hj => (hc j (by omega)).symm) hm rfl (hlen.symm.trans hlenf) ?_))
      · simpa using hα
      · simpa using hα
      intro i hi
      have hiv : i < _ := lt_of_lt_of_eq hi hlen.symm
      exact (ih i hiv (hvs.get (List.getElem?_eq_getElem hiv))).symm.trans
        (compat_view (hfields i hiv (lt_of_lt_of_eq hiv hlenf)))
  | bot ht hc =>
      subst ht
      exact (BC.Compat.bot rfl (compat_view hc).symm).symm
  | shrLoanLeft hv hs ih =>
      rename_i Γ v τ vis ℓ α body
      subst hv
      cases vis with
      | false => simpa only [Value.toBC] using ih hw
      | true => simpa only [Value.toBC] using BC.Compat.shrLoan (α := α) rfl (ih hw)
  | mutLoanRight ht hs ih =>
      subst ht
      exact (BC.Compat.mutLoan rfl (ih hw).symm).symm
  | shrLoanRight ht hs ih =>
      subst ht
      exact (BC.Compat.shrLoan rfl (ih hw).symm).symm
  | resBorrow hv hle hge hm hc hs =>
      rename_i Γ v τ p f₀ f f' view ts res ℓ α₀ α β₀ α' β β'
      subst hv
      replace hc := hc.pkill
      obtain ⟨hpf, hp, hwf, hfpin, hwfpin, hts⟩ := hw
      obtain ⟨hview, hlatest⟩ := weak_future hp hts hm
      have hbase := (weak_latestFuture hp.toL (fun _x _hx => ⟨(hts _x _hx).1.toL, (hts _x _hx).2⟩)).2
      have hcc := (hc.closed_iff hD).mpr (BC.Value.WellFormed.closed _ hwfpin)
      have hwf' := (hc.wellFormedL_iff hD hcc).mpr hwfpin.toL
      have hf := hfpin.trans (hc.toCompatRec hD hwf' hcc).symm
      have hfv := (hbase.symm.trans hpf).trans hf
      have hviewf := hlatest.symm.trans hfv
      have hwr : (BC.Value.resBorrow α' view β' f').WellFormedL D Δ.toBC :=
        BC.Value.WellFormedL.resBorrow_iff.mpr ⟨hviewf, hview.toL, hwf'⟩
      cases res with
      | false =>
          simp only [Value.toBC]
          exact (BC.Compat.mutBorrow rfl rfl hf hlatest).trans
            ((BC.Compat.resBorrow rfl (.refl rfl)).symm.trans (hs.pkill.toCompatRec hD hwr))
      | true =>
          simp only [Value.toBC]
          exact (BC.Compat.resBorrow (α := some _) rfl
            (.mutBorrow rfl rfl hf hlatest)).trans
            ((BC.Compat.resBorrow rfl (.refl rfl)).symm.trans (hs.pkill.toCompatRec hD hwr))
  | cyclicResBorrow hv ht hge hm hc hs =>
      subst hv; subst ht
      replace hc := hc.pkill
      obtain ⟨hfp, hwf, hfpin, hwfpin, hp, hts⟩ := hw
      obtain ⟨hview, hlatest⟩ := weak_future hp hts hm
      have hcc := (hc.closed_iff hD).mpr (BC.Value.WellFormed.closed _ hwfpin)
      have hf := hfpin.trans
        (hc.toCompatRec hD ((hc.wellFormedL_iff hD hcc).mpr hwfpin.toL) hcc).symm
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl hf (hlatest.trans (hs.pkill.toCompatRec hD hview.toL))
  | activatedResBorrow hv ht hs ih =>
      subst hv; subst ht
      simp only [Value.toBC]
      exact (BC.Compat.resBorrow rfl ((compat_view hw.2.2).symm.trans (ih hw.2.1))).trans
        (BC.Compat.resBorrow rfl (.refl rfl)).symm
  | activatedResBorrowSkip hv hs ih =>
      subst hv
      simp only [Value.toBC]
      exact .resBorrow rfl ((compat_view hw.2.2).symm.trans (ih hw.2.1))
  | resBorrowRight ht hs ih =>
      subst ht
      exact (ih hw).trans (BC.Compat.resBorrow rfl (.refl rfl)).symm
  | resLoan hv hl hβ hp hs hm hsub ih =>
      rename_i Γ v τ vc outp outc f view ts res vis ℓ α₀ β₀ α α' β β'
      subst hv
      obtain ⟨hwc, hcp, hpf, hwp, hwf, hts⟩ := hw
      have hcur := ih hwc
      obtain ⟨hwview, hlatest⟩ := weak_future hwf hts hm
      have hbase := (weak_latestFuture hwf.toL (fun _x _hx => ⟨(hts _x _hx).1.toL, (hts _x _hx).2⟩)).2
      have hcf := (compat_view hcp).trans hpf
      have hcv := hcf.trans (hbase.trans hlatest)
      have hpc' := hp.symm.trans ((compat_view hcp).symm.trans hcur)
      have hcf' := hcur.symm.trans hcv
      have hwr : (BC.Value.resLoan α' outp outc β' view).WellFormedL D Δ.toBC :=
        BC.Value.WellFormedL.resLoan_iff.mpr
        ⟨hpc', hpc'.trans hcf', (hp.wellFormedL_iff hD).mp hwp.toL,
          (hcur.wellFormedL_iff hD).mp hwc.toBC, hwview.toL⟩
      have htarget := (BC.Compat.resLoan rfl hpc' hcf' hcur.symm).symm.trans
        (hsub.pkill.toCompatRec hD hwr)
      cases res with
      | false =>
          cases vis with
          | false =>
              simpa only [Value.toBC] using (hbase.symm.trans hcf.symm).trans htarget
          | true =>
              simp only [Value.toBC]
              exact .mutLoan rfl ((hbase.symm.trans hcf.symm).trans htarget)
      | true =>
          simp only [Value.toBC]
          exact .resLoan rfl (compat_view hcp).symm (hcf.trans hbase) htarget
  | @cyclicResLoan Γ v vc τ base view ts vis ℓ A β₀ β β' hv hl hm hs =>
      subst hv
      obtain ⟨ht, hc⟩ := weak_future hw.2.1 hw.2.2 hm
      have hc' := (BC.Compat.mutLoan rfl hc.symm).symm.trans
        (hs.pkill.toCompatRec hD (BC.Value.WellFormedL.mutLoan_iff.mpr ht.toL))
      cases vis with
      | false => simpa only [Value.toBC] using hc'
      | true =>
          simp only [Value.toBC]
          exact BC.Compat.mutLoan (α := some β) rfl hc'
  | activatedResLoan hv ht hd hp hs hbody ih =>
      subst hv; subst ht
      obtain ⟨hmeta, hwv, hview⟩ := hw
      obtain ⟨hpc, hpf, hwp, hwc, hwf⟩ := BC.Value.WellFormedL.resLoan_iff.mp hmeta.toL
      have hcur := hs.toCompatRec hD hwc
      have hbody := (compat_view hview).symm.trans (ih hwv)
      have hfuture := hbody.mutLoan_left.symm.mutLoan_left.symm
      have hpc' := hp.symm.trans (hpc.trans hcur)
      have hcf' := hcur.symm.trans ((hpc.symm.trans hpf).trans hfuture)
      simp only [Value.toBC]
      exact (BC.Compat.resLoan rfl hpc (hpc.symm.trans hpf) hcur).trans
        (BC.Compat.resLoan rfl hpc' hcf' (.refl rfl)).symm
  | activatedResLoanSkip hv hs ih =>
      subst hv
      obtain ⟨hmeta, hwv, hview⟩ := hw
      obtain ⟨hpc, hpf, hwp, hwc, hwf⟩ := BC.Value.WellFormedL.resLoan_iff.mp hmeta.toL
      have hcf := hpc.symm.trans hpf
      simp only [Value.toBC]
      exact .resLoan rfl hpc hcf
        ((BC.Compat.mutLoan rfl hcf.symm).symm.trans
          ((compat_view hview).symm.trans (ih hwv)))
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      subst ht
      exact (ih hw).trans
        (BC.Compat.resLoan rfl hpc hcf (BC.Compat.mutLoan rfl hcf.symm).symm).symm

/-- The view chosen by `SharedSubtypeVT` from a weakly well-formed value is well formed:
    it is compatible with the (closed, well-formed) BC image of the value
    (`toBC_compat_weak`), and compatibility preserves closedness. -/
theorem SharedSubtypeVT.wellFormed_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ v τ) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) : τ.WellFormed D Δ.toBC :=
  BC.Value.WellFormed.iff_closed_L.mpr
    ⟨(BC.Compat.closed_iff hD (h.toBC_compat_weak hD hw)).mp hw.toBC_closed,
      (BC.Compat.wellFormedL_iff hD (h.toBC_compat_weak hD hw)).mp hw.toBC⟩

theorem SharedSubtypeVT.compatible_from_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Γwf : BC.LftCtx} {v : Value} {w : LLBC.Value} {τ : BC.Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γwf)
    (hw : v.WeakWellFormed D Δ) (hs : SharedSubtypeVT D Δ Γ v τ)
    (he : ToLLBC D Δ v w) : w.Compatible D (τ.subst Δ.layoutSubst) := by
  obtain ⟨μ, hl, hc⟩ := hw.layout_toLLBC hD hΔ he
  exact ⟨μ, hl, hc.trans (Call.compat_layout hD hw.toBC.arityOk (hs.toBC_compat_weak hD hw))⟩

theorem Copy.weak_preserves_value {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) :
    v'.WeakWellFormed D Δ ∧ BC.Compat D v.toBC v'.toBC := by
  induction h with
  | @literalValue source target q q' lit transparent transparent' vis vis' s hv hv' htags =>
      subst hv; subst hv'
      refine ⟨trivial, ?_⟩
      exact (Value.literal_toBC_compat D q ⟨transparent, lit⟩).trans
        (Value.literal_toBC_compat D q' ⟨transparent', lit⟩).symm
  | symbolicElim hv hv' hc ih =>
      rename_i source target s vis lv lv'
      subst hv; subst hv'
      obtain ⟨hw', hc'⟩ := ih trivial
      refine ⟨hw', ?_⟩
      simp only [Value.toBC] at hc' ⊢
      cases vis with
      | false => simpa only [Value.toBC] using hc'
      | true =>
          simp only [Value.toBC]
          exact .symbolic rfl hc'
  | ifThenElseSkip hv hc ih =>
      rename_i source child target s b other₀ other
      subst hv
      obtain ⟨hw', hc'⟩ := ih hw.1
      refine ⟨hw', ?_⟩
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, if_false]
          exact .ifThenElse rfl (hw.2.2.1.symm.trans hc') hc'
      | true =>
          simp only [Value.toBC, if_true]
          exact .ifThenElse rfl hc' (hw.2.2.1.symm.trans hc')
  | @ifThenElse source target child child' s b other₀ other other'
      hv hv' hi hcOther hvalid ih =>
      subst hv; subst hv'
      obtain ⟨hwChild, hcChild⟩ := ih hw.1
      have hwOtherL := (BC.Compat.wellFormedL_iff hD hcOther).mp hw.2.1.toL
      have hwOther : BC.Value.WellFormed D Δ.toBC other' := by
        exact BC.Value.WellFormed.iff_closed_L.mpr
          ⟨(BC.Compat.closed_iff hD hcOther).mp hw.2.1.closed, hwOtherL⟩
      have hnew : (Value.ifThenElse s b child' other' other').WeakWellFormed D Δ :=
        ⟨hwChild, hwOther, hcChild.symm.trans (hw.2.2.1.trans hcOther), .refl rfl, hwOther⟩
      refine ⟨hnew, BC.Compat.ofShapeRec hw.toBC hnew.toBC hw.toBC_closed hnew.toBC_closed ?_⟩
      cases b with
      | false =>
          simpa only [Value.toBC, Bool.false_eq_true, if_false, BC.Value.shape] using hcOther.toShape
      | true =>
          simpa only [Value.toBC, if_true, BC.Value.shape] using hcChild.toShape
  | lit hv hv' =>
      subst hv; subst hv'
      exact ⟨trivial, .refl rfl⟩
  | fnPtr hv hv' hshape hsub hvalid =>
      subst hv; subst hv'
      obtain ⟨hcomp, hwτ'⟩ := pin_compat_weak hD hw hsub
      obtain ⟨hτs, -, f_d, hf, ⟨n₀, κs₀, hc⟩, hlτ, hc₀, hw₀⟩ := hw
      refine ⟨⟨hτs, hwτ', f_d, hf, ⟨n₀, κs₀, hc.1, hc.2.trans hcomp⟩, hlτ, hc₀.trans hcomp, hw₀⟩,
        ?_⟩
      simpa only [Value.toBC] using hcomp
  | var hv hv' hcopy hc ih =>
      subst hv; subst hv'
      obtain ⟨τ, hl, ht, hcompat, hiw⟩ := hw
      obtain ⟨hw', hc'⟩ := ih hiw
      refine ⟨⟨τ, hl, ht, ?_, hw'⟩, ?_⟩
      · exact hc'.symm.trans (compat_view hcompat)
      · simp only [Value.toBC]
        exact .refl rfl
  | shrBorrow hv hv' hs hl =>
      subst hv; subst hv'
      rename_i _ _ _ _ _ _ τ'
      have hτ : BC.Value.WellFormed D Δ.toBC τ' := by
        have hcτ := hs.pkill.toCompatRec hD hw.2.1.toL
        exact BC.Value.WellFormed.iff_closed_L.mpr
          ⟨(BC.Compat.closed_iff hD hcτ).mp hw.2.1.closed, (hcτ.wellFormedL_iff hD).mp hw.2.1.toL⟩
      refine ⟨⟨.refl rfl, hτ, hτ⟩, ?_⟩
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (hw.1.symm.trans (hs.pkill.toCompatRec hD hw.2.1.toL))
  | @tuple v v' vs vs' hv hv' hlen hc ih =>
      subst hv; subst hv'
      simp only [Value.WeakWellFormed] at hw
      constructor
      · apply Values.WeakWellFormed.of_mem
        intro u hu
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        have hi' : i < vs.length := by omega
        exact (ih i hi' (hw.get (List.getElem?_eq_getElem hi'))).1
      · simp only [Value.toBC]
        refine .tuple rfl rfl (by simpa using hlen) ?_
        intro i hi
        have hi' : i < vs.length := by simpa only [List.length_map] using hi
        simpa only [List.getElem_map] using
          (ih i hi' (hw.get (List.getElem?_eq_getElem hi'))).2
  | @shrLoan v v' inner vis ℓ α hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨hw', hc'⟩ := ih hw
      refine ⟨hw', ?_⟩
      cases vis with
      | false => simpa only [Value.toBC] using hc'
      | true =>
          simp only [Value.toBC]
          exact .shrLoan rfl hc'
  | virtualMutLoanSkip hv hc ih =>
      subst hv
      obtain ⟨hw', hc'⟩ := ih hw.1
      have hbase := compat_view hw.2.1
      have hlast := (weak_latestFuture hw.2.2.1.toL (fun _x _hx => ⟨(hw.2.2.2 _x _hx).1.toL, (hw.2.2.2 _x _hx).2⟩)).2
      refine ⟨hw', ?_⟩
      simp only [Value.toBC]
      exact .mutLoan (α := some _) rfl (hlast.symm.trans (hbase.symm.trans hc'))
  | fakeMutLoanSkip hv hc ih =>
      subst hv
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨hw', hc'⟩ := ih hw
      refine ⟨hw', ?_⟩
      simp only [Value.toBC]
      exact .mutLoan rfl hc'
  | activatedResBorrowSkip hv hc ih =>
      subst hv
      obtain ⟨hw', hc'⟩ := ih hw.2.1
      refine ⟨hw', ?_⟩
      simp only [Value.toBC]
      exact .resBorrow rfl ((compat_view hw.2.2).symm.trans hc')
  | activatedResLoanSkip hv hc ih =>
      subst hv
      obtain ⟨hmeta, hwv, hview⟩ := hw
      obtain ⟨hpc, hpf, hp, hc, hf⟩ := BC.Value.WellFormedL.resLoan_iff.mp hmeta.toL
      obtain ⟨hw', hc'⟩ := ih hwv
      have hcf := hpc.symm.trans hpf
      refine ⟨hw', ?_⟩
      simp only [Value.toBC]
      exact .resLoan rfl hpc hcf
        ((BC.Compat.mutLoan rfl hcf.symm).symm.trans ((compat_view hview).symm.trans hc'))
  | botSkip hv hc ih =>
      subst hv
      obtain ⟨hw', hc'⟩ := ih hw.2.1
      refine ⟨hw', ?_⟩
      simp only [Value.toBC]
      exact .bot rfl ((compat_view hw.1).symm.trans hc')

end BorrowCheck.LLBCA

end
