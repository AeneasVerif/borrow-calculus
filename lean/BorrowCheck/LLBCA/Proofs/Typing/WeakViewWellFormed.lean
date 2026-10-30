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
    {ts : List BC.Value} {vs : List Value} {ηs : List Lifetime}
    (h : (Value.adt T tag cons αs? ts vs ηs).WeakWellFormed D Δ)
    (hd : D.HasTypeDecl T Td) (ha : αs.length = Td.lifetimes.length)
    (hD : D.WellFormed := by assumption) :
    BC.Compat D (Value.adt T tag cons αs? ts vs ηs).toBC (.adt T (αs.map BC.LftVar.ofOpt) ts) := by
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

/-- A compatibility with the source of an extended subtyping step of a weakly well-formed
    value's BC image extends to the step's target. -/
private theorem compat_via {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {v : Value} (hw : v.WeakWellFormed D Δ) {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {σ τ : BC.Value} (hc : BC.Compat D v.toBC σ)
    (hs : BC.ExtSubtype D Δ.toBC Γ Α m σ τ) : BC.Compat D v.toBC τ :=
  hc.trans (hs.toCompatRec hD ((BC.Compat.wellFormedL_iff hD hc hw.toBC_closed).mp hw.toBC)
    ((BC.Compat.closed_iff hD hc).mp hw.toBC_closed))

private theorem compat_via_pin {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {v : Value} (hw : v.WeakWellFormed D Δ) {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {σ τ : BC.Value} (hc : BC.Compat D v.toBC σ)
    (hs : Pin D Δ Γ Α m σ τ) : BC.Compat D v.toBC τ :=
  hs.induction (fun c => BC.Compat D v.toBC c) hc
    (fun _ _ _ _ _ _ _ _ hab hca => compat_via hD hw hca hab)

theorem SharedSubtypeVT.toBC_compat_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ m v τ) (hD : D.WellFormed)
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
      rename_i Γ m₀ source target s vis lv lt
      subst hv; subst ht
      have hc := ih trivial
      simp only [Value.toBC] at hc ⊢
      cases vis with
      | false => simpa only [Value.toBC] using hc
      | true =>
          simp only [Value.toBC]
          exact .symbolic rfl hc
  | symbolicSubtype hv ht hs ih =>
      rename_i Γ m₀ source target s vis lv lt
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
      have hcOther := hw.2.2.2.1.symm.trans (pinned_toCompatRec hD hpin hw.2.2.2.2.toL)
      have hwo := (pinned_wellFormedL_iff hD hpin).mp hw.2.2.2.2.toL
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
      have hcOther := hw.2.2.2.1.symm.trans (pinned_toCompatRec hD hpin hw.2.2.2.2.toL)
      have hwo := (pinned_wellFormedL_iff hD hpin).mp hw.2.2.2.2.toL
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
      rename_i Γ m₀ v τ vs ts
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
      have hcl := (hp.closed_iff hD).mpr hwpin.closed
      have hwview := (hp.wellFormedL_iff hD).mpr hwpin.toL
      have hcp := hpin.trans (hp.toCompatRec hD hwview).symm
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl hcp (ih hwv)
  | cyclicMutBorrow hv ht hl hp hc =>
      subst hv; subst ht
      obtain ⟨-, -, -, -, -, hcp, hwp₀, hcc, hwc₀⟩ := hw
      have hcl := (hp.closed_iff hD).mpr hwp₀.closed
      have hwp' := (hp.wellFormedL_iff hD).mpr hwp₀.toL
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (hcp.trans (hp.toCompatRec hD hwp').symm)
        (hcc.symm.trans (hc.toCompatRec hD hwc₀.toL))
  | deadMutBorrow hv ht hl hp hc =>
      subst hv; subst ht
      obtain ⟨-, -, -, hcp, hwp₀, hcc, hwc₀⟩ := hw
      have hcl := (hp.closed_iff hD).mpr hwp₀.closed
      have hwp' := (hp.wellFormedL_iff hD).mpr hwp₀.toL
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (hcp.trans (hp.toCompatRec hD hwp').symm)
        (hcc.symm.trans (hc.toCompatRec hD hwc₀.toL))
  | shrBorrow hv ht hl hs =>
      rename_i α₀ _ _ _ _ _
      subst hv; subst ht
      simp only [Value.toBC]
      exact (BC.Compat.shrBorrow (β := some α₀) rfl rfl hw.1.symm).trans
        (hs.toCompatRec hD (BC.Value.WellFormedL.shrBorrow_iff.mpr hw.2.1.toL))
  | deadShrBorrow hv ht hl hs =>
      subst hv; subst ht
      simp only [Value.toBC]
      exact (BC.Compat.shrBorrow rfl rfl hw.2.1.symm).trans
        (hs.toCompatRec hD (BC.Value.WellFormedL.shrBorrow_iff.mpr hw.2.2.toL))
  | mutLoan hv hl hm hs =>
      rename_i Γ m₀ v τ vis ℓ α₀ α β base view ts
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
      rename_i Γ m₀ v τ vis ℓ A α β base view ts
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
      rename_i Γ m₀ v τ vis ℓ α β body target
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
      rename_i Γ m₀ T n cons αs ts ts' vs ηs fs
      have hwhole := hw
      obtain ⟨⟨Td, hd, hshape, ha, ht, hm, hf⟩, hvs, hh⟩ := hw
      have hα : (αs.getD (List.replicate Td.lifetimes.length none)).length =
          Td.lifetimes.length := by
        cases αs with
        | none => simp
        | some as => exact ha as rfl
      obtain ⟨hlenf, hfields⟩ := hf _ rfl
      refine (weak_adt_fold hwhole hd ?_).trans (BC.Compat.symm (.consAdt
        (αs' := αs.getD (List.replicate Td.lifetimes.length none)) rfl rfl hd ?_
        hlenτ.symm (fun j hj => (hc j (by omega)).symm) hm rfl
        (hlen.symm.trans (hlenf.trans (fieldTypes_length_eq _ _ _ _ _ _ _ _))) ?_))
      · simpa using hα
      · simpa using hα
      intro i hi
      have hiv : i < _ := lt_of_lt_of_eq hi hlen.symm
      have hk := lt_of_lt_of_eq hiv hlenf
      exact ((ih i hiv (hvs.get (List.getElem?_eq_getElem hiv))).symm.trans
        (compat_view (hfields i hiv hk))).trans
        (fieldTypes_compat_lfts (Δ := Δ) hD hd ht.symm hh i hk
          (by rw [fieldTypes_length_eq _ _ _ _ _ (ηs.map some) _ ts]; exact hk))
  | bot ht hc =>
      subst ht
      exact (BC.Compat.bot rfl (compat_view hc).symm).symm
  | shrLoanLeft hv hs ih =>
      rename_i Γ m₀ v τ vis ℓ α body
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
  | mutLoanRightExists ht hm hinner hs ih =>
      subst ht
      have hc := ih hw
      have hcl := (BC.Compat.closed_iff hD hc).mp hw.toBC_closed
      exact hc.trans (hs.toCompatRec hD ((hc.wellFormedL_iff hD hw.toBC_closed).mp hw.toBC) hcl)
  | resBorrowRightExists ht hm hinner hs ih =>
      subst ht
      have hc := ih hw
      have hcl := (BC.Compat.closed_iff hD hc).mp hw.toBC_closed
      exact hc.trans (hs.toCompatRec hD ((hc.wellFormedL_iff hD hw.toBC_closed).mp hw.toBC) hcl)
  | lower _ _ _ ih => exact ih hw
  | resBorrow hv hle hge hm hc hs =>
      rename_i Γ m₀ v τ p f₀ f f' view ts res ℓ α₀ α β₀ α' β β'
      subst hv
      obtain ⟨hpf, hp, hwf, hfpin, hwfpin, hts⟩ := hw
      have hcl := (hc.closed_iff hD).mpr hwfpin.closed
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
  | cyclicResBorrow hv ht hge hm hc hs =>
      subst hv; subst ht
      obtain ⟨hfp, hwf, hfpin, hwfpin, hp, hts⟩ := hw
      have hcl := (hc.closed_iff hD).mpr hwfpin.closed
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
  | resLoan hv hl hβ hp hs hm hsub ih =>
      rename_i Γ m₀ v τ vc outp outc f view ts res vis ℓ α₀ β₀ α α' β β'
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
  | @cyclicResLoan Γ m₀ v vc τ base view ts vis ℓ A β₀ β β' hv hl hm hs =>
      subst hv
      obtain ⟨ht, hc⟩ := weak_future hw.2.1 hw.2.2 hm
      have hc' := (BC.Compat.mutLoan rfl hc.symm).symm.trans
        (hs.toCompatRec hD (BC.Value.WellFormedL.mutLoan_iff.mpr ht.toL))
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
  | ghost hv hs ih =>
      subst hv
      simpa only [Value.toBC] using ih hw
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      subst ht
      exact (ih hw).trans
        (BC.Compat.resLoan rfl hpc hcf (BC.Compat.mutLoan rfl hcf.symm).symm).symm
  | mutBorrowExists hv ht hm hγ hβ hcp hcur hs ih =>
      subst hv; subst ht
      have hwhole := hw
      obtain ⟨hcv, hwv, hwp, hpin, hwpin⟩ := hw
      refine compat_via hD hwhole ?_ hs
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (hpin.trans hcp) (ih hwv)
  | cyclicMutBorrowExists hv ht hm hβ hcp hX =>
      subst hv; subst ht
      have hwhole := hw
      obtain ⟨-, -, -, -, -, hcp', hwp₀, hcc, hwc₀⟩ := hw
      refine compat_via_pin hD hwhole ?_ hX
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl hcp' hcc.symm
  | deadMutBorrowExists hv ht hm hβ hcp hX =>
      subst hv; subst ht
      have hwhole := hw
      obtain ⟨-, -, -, hcp', hwp₀, hcc, hwc₀⟩ := hw
      refine compat_via_pin hD hwhole ?_ hX
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl hcp' hcc.symm
  | mutLoanExists hv hρ hl hm hs =>
      rename_i vis ℓ α₀ α β base view ts
      subst hv
      obtain ⟨ht, hc⟩ := weak_future hw.1 hw.2 hm
      have hc' := (BC.Compat.mutLoan rfl hc.symm).symm.trans
        (hs.toCompatRec hD (BC.Value.WellFormedL.mutLoan_iff.mpr ht.toL))
      cases vis with
      | false => simpa only [Value.toBC] using hc'
      | true =>
          simp only [Value.toBC]
          exact BC.Compat.mutLoan (α := some α) rfl hc'
  | virtualMutLoanExists hv hρ hl hm hs =>
      subst hv
      obtain ⟨ht, hc⟩ := weak_future hw.2.2.1 hw.2.2.2 hm
      simp only [Value.toBC]
      exact .mutLoan (α := some _) rfl ((BC.Compat.mutLoan rfl hc.symm).symm.trans
        (hs.toCompatRec hD (BC.Value.WellFormedL.mutLoan_iff.mpr ht.toL)))
  | fakeMutLoanExists hv ht hρ hl hs ih =>
      subst hv; subst ht
      simp only [Value.toBC]
      exact .mutLoan rfl (BC.Compat.mutLoan rfl (ih hw).symm).symm
  | resBorrowExists hv hρ hle hge hm hcf hs =>
      rename_i p f₀ f f' view ts res ℓ α₀ α β₀ α' β β'
      subst hv
      obtain ⟨hpf, hp, hwf, hfpin, hwfpin, hts⟩ := hw
      obtain ⟨hview, hlatest⟩ := weak_future hp hts hm
      have hbase := (weak_latestFuture hp.toL (fun _x _hx => ⟨(hts _x _hx).1.toL, (hts _x _hx).2⟩)).2
      have hwf' := (BC.Compat.wellFormedL_iff hD hcf hwfpin.closed).mp hwfpin.toL
      have hf := hfpin.trans hcf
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
  | cyclicResBorrowExists hv ht hρ hge hm hcf hs =>
      subst hv; subst ht
      have hwhole := hw
      obtain ⟨hfp, hwf, hfpin, hwfpin, hp, hts⟩ := hw
      obtain ⟨hview, hlatest⟩ := weak_future hp hts hm
      refine compat_via_pin hD hwhole ?_ hs
      simp only [Value.toBC]
      exact .mutBorrow (β := some _) rfl rfl hfpin hlatest
  | resLoanExists hv hρ hμ hl hβ hp hs hm hsub ih =>
      rename_i outp outc f view ts res vis ℓ α₀ β₀ α α' β β' μ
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
  | @cyclicResLoanExists Γ m₀ v vc ρ τ base view ts vis ℓ A β₀ β β' hv hρ hl hm hs =>
      subst hv
      obtain ⟨ht, hc⟩ := weak_future hw.2.1 hw.2.2 hm
      have hc' := (BC.Compat.mutLoan rfl hc.symm).symm.trans
        (hs.toCompatRec hD (BC.Value.WellFormedL.mutLoan_iff.mpr ht.toL))
      cases vis with
      | false => simpa only [Value.toBC] using hc'
      | true =>
          simp only [Value.toBC]
          exact BC.Compat.mutLoan (α := some β) rfl hc'
  | adtView hv ht hρ hd hα hlenτ hc hm hf hlen hs ih =>
      subst hv; subst ht
      exact (weak_adt_fold hw hd hα).trans (.adt rfl rfl rfl hlenτ hc)

/-- The view chosen by `SharedSubtypeVT` from a weakly well-formed value is well formed:
    it is compatible with the (closed, well-formed) BC image of the value
    (`toBC_compat_weak`), and compatibility preserves closedness. -/
theorem SharedSubtypeVT.wellFormed_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ m v τ) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) : τ.WellFormed D Δ.toBC :=
  (h.toBC_compat_weak hD hw).wf_fwd hD hw.toBCWF

/-- The shared core of a weakly well-formed value is well formed. -/
theorem Value.WeakWellFormed.sharedCore_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.WeakWellFormed D Δ) (hD : D.WellFormed) : (v.sharedCore D).WellFormed D Δ.toBC :=
  h.sharedCore_compat.wf_bwd hD h.toBCWF

end BorrowCheck.LLBCA

end
