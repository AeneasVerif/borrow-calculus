module

public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat

@[expose] public section

namespace BorrowCheck.LLBCA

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
    refine ⟨fun α hα => ?_, BC.Values.LC_iff.mpr fun τ hτ => (hargs τ hτ).closed⟩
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

theorem SharedSubtypeVT.toBC_compat_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ v τ) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) : BC.Compat D v.toBC τ := by
  induction h with
  | lit hv ht hs =>
      subst hv; subst ht
      exact (Value.literal_toBC_compat D _ _).trans (hs.toCompatRec hD (by simp))
  | fnPtr hv _ hs =>
      subst hv
      obtain ⟨-, -, -, -, -, -, hc₀, hw₀⟩ := hw
      simp only [Value.toBC]
      exact hc₀.symm.trans (hs.toCompatRec hD hw₀.toL)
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
  | mutBorrow hv ht hl hp hwX1 hs ih =>
      subst hv; subst ht
      obtain ⟨hcv, hwv, hwp, hpin, hwpin⟩ := hw
      have hwview := (hp.wellFormedL_iff hD).mpr hwpin.toL
      have hcp := hpin.trans (hp.toCompatRec hD hwview).symm
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl hcp (ih hwv)
  | cyclicMutBorrow hv ht hl hp hwX1 hc =>
      subst hv; subst ht
      obtain ⟨-, -, -, -, -, hcp, hwp₀, hcc, hwc₀⟩ := hw
      have hwp' := (hp.wellFormedL_iff hD).mpr hwp₀.toL
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (hcp.trans (hp.toCompatRec hD hwp').symm)
        (hcc.symm.trans (hc.toCompatRec hD hwc₀.toL))
  | deadMutBorrow hv ht hl hp hwX1 hc =>
      subst hv; subst ht
      obtain ⟨-, -, -, hcp, hwp₀, hcc, hwc₀⟩ := hw
      have hwp' := (hp.wellFormedL_iff hD).mpr hwp₀.toL
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (hcp.trans (hp.toCompatRec hD hwp').symm)
        (hcc.symm.trans (hc.toCompatRec hD hwc₀.toL))
  | shrBorrow hv ht hl hs =>
      subst hv; subst ht
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (hw.1.symm.trans (hs.toCompatRec hD hw.2.1.toL))
  | deadShrBorrow hv ht hl hs =>
      subst hv; subst ht
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (hw.2.1.symm.trans (hs.toCompatRec hD hw.2.2.toL))
  | mutLoan hv hl hm hs =>
      rename_i Γ v τ vis ℓ α₀ α β base view ts
      subst hv
      obtain ⟨ht, hc⟩ := weak_future hw.1 hw.2 hm
      have hc' := (BC.Compat.mutLoan rfl hc.symm).symm.trans
        (hs.toCompatRec hD (BC.Value.WellFormedL.mutLoan_iff.mpr ht.toL))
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
        (hs.toCompatRec hD (BC.Value.WellFormedL.mutLoan_iff.mpr ht.toL))
      cases vis with
      | false => simpa only [Value.toBC] using hc'
      | true => simpa only [Value.toBC] using BC.Compat.mutLoan (α := α) rfl hc'
  | virtualMutLoan hv hl hm hs =>
      subst hv
      obtain ⟨ht, hc⟩ := weak_future hw.2.2.1 hw.2.2.2 hm
      simp only [Value.toBC]
      exact .mutLoan (α := some _) rfl ((BC.Compat.mutLoan rfl hc.symm).symm.trans
        (hs.toCompatRec hD (BC.Value.WellFormedL.mutLoan_iff.mpr ht.toL)))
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
  | botBot hv ht hc hwX1 =>
      subst hv; subst ht
      simp only [Value.toBC]
      exact .bot rfl (BC.Compat.bot rfl hc.symm).symm
  | botEnter hv hs ih =>
      subst hv
      simp only [Value.toBC]
      exact .bot rfl ((compat_view hw.1).symm.trans (ih hw.2.1))
  | adt hv ht hd hα hlenτ hc hwX1 hwX2 hm hf hlen hs ih =>
      subst hv; subst ht
      exact (weak_adt_fold hw hd hα).trans (.adt rfl rfl rfl hlenτ hc)
  | cons hv ht hlenτ hc hwX1 hlen hs ih =>
      subst hv; subst ht
      rename_i Γ T n cons αs ts ts' vs fs
      have hwhole := hw
      obtain ⟨⟨Td, hd, hshape, ha, ht, -, hm, hf⟩, hvs, hh⟩ := hw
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
  | bot ht hc hwX1 =>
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
  | resBorrow hv hle hge hm hc hwX1 hs =>
      rename_i Γ v τ p f₀ f f' view ts res ℓ α₀ α β₀ α' β β'
      subst hv
      obtain ⟨hpf, hp, hwf, hfpin, hwfpin, hts⟩ := hw
      obtain ⟨hview, hlatest⟩ := weak_future hp hts hm
      have hbase := (weak_latestFuture hp.toL (fun _x _hx => ⟨(hts _x _hx).1.toL, (hts _x _hx).2⟩)).2
      have hwf' := (hc.wellFormedL_iff hD).mpr hwfpin.toL
      have hf := hfpin.trans (hc.toCompatRec hD hwf').symm
      have hfv := (hbase.symm.trans hpf).trans hf
      have hviewf := hlatest.symm.trans hfv
      have hwr : (BC.Value.resBorrow α' view β' f').WellFormedL D Δ.toBC :=
        BC.Value.WellFormedL.resBorrow_iff.mpr ⟨hviewf, hview.toL, hwf'⟩
      cases res with
      | false =>
          simp only [Value.toBC]
          exact (BC.Compat.mutBorrow rfl rfl hf hlatest).trans
            ((BC.Compat.resBorrow rfl (.refl rfl)).symm.trans (hs.toCompatRec hD hwr))
      | true =>
          simp only [Value.toBC]
          exact (BC.Compat.resBorrow (α := some _) rfl
            (.mutBorrow rfl rfl hf hlatest)).trans
            ((BC.Compat.resBorrow rfl (.refl rfl)).symm.trans (hs.toCompatRec hD hwr))
  | cyclicResBorrow hv ht hge hm hc hwX1 hs =>
      subst hv; subst ht
      obtain ⟨hfp, hwf, hfpin, hwfpin, hp, hts⟩ := hw
      obtain ⟨hview, hlatest⟩ := weak_future hp hts hm
      have hf := hfpin.trans (hc.toCompatRec hD ((hc.wellFormedL_iff hD).mpr hwfpin.toL)).symm
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl hf (hlatest.trans (hs.toCompatRec hD hview.toL))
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
  | resLoan hv hl hβ hp hwX1 hs hm hsub ih =>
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
        (hsub.toCompatRec hD hwr)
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
        (hs.toCompatRec hD (BC.Value.WellFormedL.mutLoan_iff.mpr ht.toL))
      cases vis with
      | false => simpa only [Value.toBC] using hc'
      | true =>
          simp only [Value.toBC]
          exact BC.Compat.mutLoan (α := some β) rfl hc'
  | activatedResLoan hv ht hd hp hwX1 hs hbody ih =>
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
  | resLoanDeadRight ht hd hpc hcf hwX1 hwX2 hs ih =>
      subst ht
      exact (ih hw).trans
        (BC.Compat.resLoan rfl hpc hcf (BC.Compat.mutLoan rfl hcf.symm).symm).symm

/-- The target of a shared view of a weakly well-formed value has a closed well-formed
    layout (it is compatible with the closed, well-formed image of the value). -/
private theorem wkTgt {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : BC.LftCtx}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ v τ) (hw : v.WeakWellFormed D Δ) :
    BC.Value.WellFormedL D Δ.toBC τ ∧ τ.Closed :=
  have hc := h.toBC_compat_weak hD hw
  ⟨(BC.Compat.wellFormedL_iff hD hc hw.toBC_closed).mp hw.toBC, (hc.closed_iff hD).mp hw.toBC_closed⟩

/-- `SharedSubtypeVT.wellFormedCS_aux` for weakly well-formed sources: every shared view
    of a weakly well-formed value satisfies the `callable` part of well-formedness. -/
private theorem SharedSubtypeVT.wellFormedCS_weak_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} (hD : D.WellFormed) {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    v.WeakWellFormed D Δ → (BC.Value.WellFormedL D Δ.toBC τ ∧ τ.Closed) →
      BC.Value.WellFormedCS D Δ.toBC τ := by
  induction h with
  | lit hv hτ hs =>
      intro _ _
      subst_vars
      simp
  | var hv hτ hcontains =>
      intro _ _
      subst_vars
      simp
  | symbolicElim hv hτ hi ih =>
      intro _ _
      subst_vars
      simp
  | symbolicSubtype hv hτ hi ih =>
      intro _ _
      subst_vars
      simp
  | fnPtr hv hτ' hs =>
      intro hwf _
      subst hv
      obtain ⟨_, _, _, _, _, _, _, hw₀⟩ := hwf
      exact sharedFwdCS hD hs hw₀
  | ifThenElseTrue hv hτ hi ht ih =>
      intro hwf _
      subst_vars
      exact BC.Value.WellFormedCS.ifThenElse_iff.mpr
        ⟨ih hwf.1 (wkTgt hD hi hwf.1), sharedFwdCS hD ht hwf.2.2.2.2⟩
  | ifThenElseFalse hv hτ ht hi ih =>
      intro hwf _
      subst_vars
      exact BC.Value.WellFormedCS.ifThenElse_iff.mpr
        ⟨sharedFwdCS hD ht hwf.2.2.2.2, ih hwf.1 (wkTgt hD hi hwf.1)⟩
  | tuple hv hτ hlen hsubs ih =>
      intro hwf _
      subst_vars
      refine BC.Value.WellFormedCS.tuple_iff.mpr (fun μ hμ => ?_)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hμ
      rename_i _ vs _ _
      have hwf' : Values.WeakWellFormed D Δ vs := hwf
      have hiv : i < vs.length := by omega
      have hwi := Values.WeakWellFormed.get hwf' (List.getElem?_eq_getElem hiv)
      exact ih i (by omega) hwi (wkTgt hD (hsubs i (by omega)) hwi)
  | mutBorrow hv hτ hα hpromise hwp hcurrent ih =>
      intro hwf _
      subst_vars
      obtain ⟨_, hwfv, _⟩ := hwf
      exact BC.Value.WellFormedCS.mutBorrow_iff.mpr
        ⟨hwp.toCS, ih hwfv (wkTgt hD hcurrent hwfv)⟩
  | cyclicMutBorrow hv hτ hα hpromise hwp hcurrent =>
      intro hwf _
      subst_vars
      obtain ⟨_, _, _, _, _, _, _, _, hwfc₀⟩ := hwf
      exact BC.Value.WellFormedCS.mutBorrow_iff.mpr
        ⟨hwp.toCS, sharedFwdCS hD hcurrent hwfc₀⟩
  | deadMutBorrow hv hτ hα hpromise hwp hcurrent =>
      intro hwf _
      subst_vars
      obtain ⟨_, _, _, _, _, _, hwfc₀⟩ := hwf
      exact BC.Value.WellFormedCS.mutBorrow_iff.mpr
        ⟨hwp.toCS, sharedFwdCS hD hcurrent hwfc₀⟩
  | shrBorrow hv hτ hα hshared =>
      intro hwf _
      subst_vars
      exact BC.Value.WellFormedCS.shrBorrow_iff.mpr (sharedFwdCS hD hshared hwf.2.1)
  | deadShrBorrow hv hτ hα hshared =>
      intro hwf _
      subst_vars
      exact BC.Value.WellFormedCS.shrBorrow_iff.mpr (sharedFwdCS hD hshared hwf.2.2)
  | mutLoan hv hα hmem hshared =>
      intro hwf htgt
      subst_vars
      have hview : ∀ t ∈ _ :: _, BC.Value.WellFormed D Δ.toBC t :=
        List.forall_mem_cons.mpr ⟨hwf.1, fun t ht => (hwf.2 t ht).1⟩
      exact sharedCS hD hshared htgt
        (BC.Value.WellFormedCS.mutLoan_iff.mpr (hview _ hmem).toCS)
  | cyclicMutLoan hv hmem hshared =>
      intro hwf htgt
      subst_vars
      have hview : ∀ t ∈ _ :: _, BC.Value.WellFormed D Δ.toBC t :=
        List.forall_mem_cons.mpr ⟨hwf.1, fun t ht => (hwf.2 t ht).1⟩
      exact sharedCS hD hshared htgt
        (BC.Value.WellFormedCS.mutLoan_iff.mpr (hview _ hmem).toCS)
  | virtualMutLoan hv hα hmem hshared =>
      intro hwf htgt
      subst_vars
      have hview : ∀ t ∈ _ :: _, BC.Value.WellFormed D Δ.toBC t :=
        List.forall_mem_cons.mpr ⟨hwf.2.2.1, fun t ht => (hwf.2.2.2 t ht).1⟩
      exact sharedCS hD hshared htgt
        (BC.Value.WellFormedCS.mutLoan_iff.mpr (hview _ hmem).toCS)
  | cyclicResLoan hv hb hmem hshared =>
      intro hwf htgt
      subst_vars
      have hview : ∀ t ∈ _ :: _, BC.Value.WellFormed D Δ.toBC t :=
        List.forall_mem_cons.mpr ⟨hwf.2.1, fun t ht => (hwf.2.2 t ht).1⟩
      exact sharedCS hD hshared htgt
        (BC.Value.WellFormedCS.mutLoan_iff.mpr (hview _ hmem).toCS)
  | fakeMutLoan hv hτ hα hinner ih =>
      intro hwf _
      subst_vars
      simp only [Value.WeakWellFormed] at hwf
      exact BC.Value.WellFormedCS.mutLoan_iff.mpr (ih hwf (wkTgt hD hinner hwf))
  | virtualMutLoanSkip hv hinner ih =>
      intro hwf htgt
      subst_vars
      exact ih hwf.1 htgt
  | fakeMutLoanSkip hv hinner ih =>
      intro hwf htgt
      subst_vars
      exact ih hwf htgt
  | shrLoan hv hτ hinner ih =>
      intro hwf _
      subst_vars
      exact BC.Value.WellFormedCS.shrLoan_iff.mpr (ih hwf (wkTgt hD hinner hwf))
  | resBorrow hv ha hb hmem hf hwf'f hshared =>
      intro hwf htgt
      subst_vars
      have hview : ∀ t ∈ _ :: _, BC.Value.WellFormed D Δ.toBC t :=
        List.forall_mem_cons.mpr ⟨hwf.2.1, fun t ht => (hwf.2.2.2.2.2 t ht).1⟩
      exact sharedCS hD hshared htgt
        (BC.Value.WellFormedCS.resBorrow_iff.mpr ⟨(hview _ hmem).toCS, hwf'f.toCS⟩)
  | cyclicResBorrow hv hτ hb hmem hf hwf'f hcurrent =>
      intro hwf _
      subst_vars
      have hview : ∀ t ∈ _ :: _, BC.Value.WellFormed D Δ.toBC t :=
        List.forall_mem_cons.mpr ⟨hwf.2.2.2.2.1, fun t ht => (hwf.2.2.2.2.2 t ht).1⟩
      exact BC.Value.WellFormedCS.mutBorrow_iff.mpr
        ⟨hwf'f.toCS, sharedFwdCS hD hcurrent (hview _ hmem)⟩
  | activatedResBorrow hv hτ hinner ih =>
      intro hwf _
      subst_vars
      have h := BC.Value.WellFormedCS.mutBorrow_iff.mp
        (ih hwf.2.1 (wkTgt hD hinner hwf.2.1))
      exact BC.Value.WellFormedCS.resBorrow_iff.mpr ⟨h.2, h.1⟩
  | activatedResBorrowSkip hv hinner ih =>
      intro hwf htgt
      subst_vars
      exact ih hwf.2.1 htgt
  | resBorrowRight hτ hinner ih =>
      intro hwf _
      subst hτ
      have h := BC.Value.WellFormedCS.mutBorrow_iff.mp
        (ih hwf (wkTgt hD hinner hwf))
      exact BC.Value.WellFormedCS.resBorrow_iff.mpr ⟨h.2, h.1⟩
  | resLoan hv ha hb hp hwp' hcurrent hmem hshared ih =>
      intro hwf htgt
      subst_vars
      have hc := hwf.1
      have hview : ∀ t ∈ _ :: _, BC.Value.WellFormed D Δ.toBC t :=
        List.forall_mem_cons.mpr ⟨hwf.2.2.2.2.1, fun t ht => (hwf.2.2.2.2.2 t ht).1⟩
      exact sharedCS hD hshared htgt
        (BC.Value.WellFormedCS.resLoan_iff.mpr ⟨hwp'.toCS,
          ih hc (wkTgt hD hcurrent hc), (hview _ hmem).toCS⟩)
  | activatedResLoan hv hτ hd hp hwp' hc hinner ih =>
      intro hwf _
      subst_vars
      have hr := BC.Value.WellFormed.resLoan_iff.mp hwf.1
      have hf := BC.Value.WellFormedCS.mutLoan_iff.mp
        (ih hwf.2.1 (wkTgt hD hinner hwf.2.1))
      exact BC.Value.WellFormedCS.resLoan_iff.mpr
        ⟨hwp'.toCS, sharedFwdCS hD hc hr.2.2.2.1, hf⟩
  | activatedResLoanSkip hv hinner ih =>
      intro hwf htgt
      subst_vars
      exact ih hwf.2.1 htgt
  | resLoanDeadRight hτ hdead hpc hcf hwP hwC hinner ih =>
      intro hwf _
      subst hτ
      have hf := BC.Value.WellFormedCS.mutLoan_iff.mp (ih hwf (wkTgt hD hinner hwf))
      exact BC.Value.WellFormedCS.resLoan_iff.mpr ⟨hwP.toCS, hwC.toCS, hf⟩
  | box hv hτ hinner ih =>
      intro hwf _
      subst_vars
      simp only [Value.WeakWellFormed] at hwf
      exact BC.Value.WellFormedCS.box_iff.mpr (ih hwf (wkTgt hD hinner hwf))
  | botBot hv hτ hcompat hwb =>
      intro _ _
      subst_vars
      exact BC.Value.WellFormedCS.bot_iff.mpr hwb.toCS
  | botEnter hv hinner ih =>
      intro hwf htgt
      subst_vars
      exact ih hwf.2.1 htgt
  | bot hτ hcompat hwb =>
      intro _ _
      subst_vars
      exact BC.Value.WellFormedCS.bot_iff.mpr hwb.toCS
  | shrLoanLeft hv hinner ih =>
      intro hwf htgt
      subst_vars
      exact ih hwf htgt
  | mutLoanRight hτ hinner ih =>
      intro hwf _
      subst_vars
      exact BC.Value.WellFormedCS.mutLoan_iff.mpr (ih hwf (wkTgt hD hinner hwf))
  | shrLoanRight hτ hinner ih =>
      intro hwf _
      subst_vars
      exact BC.Value.WellFormedCS.shrLoan_iff.mpr (ih hwf (wkTgt hD hinner hwf))
  | adt hv hτ hd hlenα hlenτ hcompat hcall hwargs hm hfieldTypes hlen hfields ih =>
      intro _ _
      subst_vars
      refine BC.Value.WellFormedCS.adt_iff.mpr ⟨fun T_d' hd' => ?_, fun τ hτ => ?_⟩
      · obtain rfl := hd.unique hd'
        exact hcall
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
        exact (hwargs j hj).toCS
  | cons hv hτ hlenτ hcompat hwargs hlen hfields ih =>
      intro hwf _
      subst_vars
      obtain ⟨_, hvs, _⟩ := hwf
      refine BC.Value.WellFormedCS.cons_iff.mpr ⟨fun τ hτ => ?_, fun μ hμ => ?_⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
        exact (hwargs j hj).toCS
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hμ
        have hwk := Values.WeakWellFormed.get (i := k) hvs (List.getElem?_eq_getElem (by omega))
        exact ih k (by omega) hwk (wkTgt hD (hfields k (by omega)) hwk)

/-- The view chosen by `SharedSubtypeVT` from a weakly well-formed value is well formed:
    it is compatible with the (closed, well-formed) BC image of the value
    (`toBC_compat_weak`), and compatibility preserves closedness. -/
theorem SharedSubtypeVT.wellFormed_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ v τ) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) : τ.WellFormed D Δ.toBC :=
  (h.toBC_compat_weak hD hw).wf_fwd hD hw.toBCWF (h.wellFormedCS_weak_aux hD hw (wkTgt hD h hw))


/-- The BC source of the shared view of a weakly well-formed reserved loan
    (SharedSubtype-ReservedLoan) has the `callable` part of well-formedness. -/
theorem Value.WeakWellFormed.resLoanView_CS {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : BC.LftCtx} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Value} {v_c : Value} {τs : List BC.Value}
    (hw : (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).WeakWellFormed D Δ)
    {α' β' : Option BC.LftVar} {τ'_p τ'_c τ_view : BC.Value}
    (hwp : BC.Value.WellFormed D Δ.toBC τ'_p) (hc : SharedSubtypeVT D Δ Γ v_c τ'_c)
    (hm : τ_view ∈ τ_f :: τs) :
    (BC.Value.resLoan α' τ'_p τ'_c β' τ_view).WellFormedCS D Δ.toBC := by
  simp only [Value.WeakWellFormed] at hw
  refine BC.Value.WellFormedCS.resLoan_iff.mpr ⟨hwp.toCS, (hc.wellFormed_weak hD hw.1).toCS, ?_⟩
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hw.2.2.2.2.1.toCS
  · exact (hw.2.2.2.2.2 _ hm).1.toCS

/-- The BC source of the shared view of a weakly well-formed reserved borrow
    (SharedSubtype-ReservedBorrow) has the `callable` part of well-formedness. -/
theorem Value.WeakWellFormed.resBorrowView_CS {D : BC.DeclCtx} {Δ : TyVarCtx}
    {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime}
    {τ_p τ_f_0 τ_f : BC.Value} {τs : List BC.Value}
    (hw : (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f).WeakWellFormed D Δ)
    {α' β' : Option BC.LftVar} {τ'_f τ_view : BC.Value}
    (hwf : BC.Value.WellFormed D Δ.toBC τ'_f) (hm : τ_view ∈ τ_p :: τs) :
    (BC.Value.resBorrow α' τ_view β' τ'_f).WellFormedCS D Δ.toBC := by
  simp only [Value.WeakWellFormed] at hw
  refine BC.Value.WellFormedCS.resBorrow_iff.mpr ⟨?_, hwf.toCS⟩
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hw.2.1.toCS
  · exact (hw.2.2.2.2.2 _ hm).1.toCS

/-- A view of a future list of a weakly well-formed loan has the `callable` part of
    well-formedness. -/
theorem futureView_CS {D : BC.DeclCtx} {Δ : TyVarCtx} {τ_f τ_view : BC.Value}
    {τs : List BC.Value} (hwf : BC.Value.WellFormed D Δ.toBC τ_f)
    (hs : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ ∧ BC.Compat D τ_f τ)
    (hm : τ_view ∈ τ_f :: τs) : τ_view.WellFormedCS D Δ.toBC := by
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hwf.toCS
  · exact (hs _ hm).1.toCS

/-- The shared core of a weakly well-formed value is well formed. -/
theorem Value.WeakWellFormed.sharedCore_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.WeakWellFormed D Δ) (hD : D.WellFormed) : (v.sharedCore D).WellFormed D Δ.toBC :=
  h.sharedCore_compat.wf_bwd hD h.toBCWF h.sharedCore_CS

end BorrowCheck.LLBCA

end
