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
    (hτ : τ.WellFormedL D Δ.toBC)
    (hs : ∀ u ∈ ts, u.WellFormedL D Δ.toBC ∧ BC.Compat D τ u)
    (ht : t ∈ τ :: ts) : t.WellFormedL D Δ.toBC ∧ BC.Compat D (latestFuture τ ts) t := by
  have hlast := (weak_latestFuture hτ hs).2
  rcases List.mem_cons.mp ht with rfl | ht
  · exact ⟨hτ, hlast.symm⟩
  · exact ⟨(hs t ht).1, hlast.symm.trans (hs t ht).2⟩

private theorem weak_adt_fold {D : BC.DeclCtx} {Δ : TyVarCtx}
    {T : String} {Td : BC.TypeDecl} {tag : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {αs : List (Option BC.LftVar)}
    {ts : List BC.Value} {vs : List Value}
    (h : (Value.adt T tag cons αs? ts vs).WeakWellFormed D Δ)
    (hd : D.HasTypeDecl T Td) (ha : αs.length = Td.lifetimes.length) :
    BC.Compat D (Value.adt T tag cons αs? ts vs).toBC (.adt T αs ts) := by
  have hbc := h.toBC
  obtain ⟨⟨Td', hd', hshape, hα, ht, hn, hfields⟩, hvs, hargs⟩ := h
  cases hd'.unique hd
  apply BC.Compat.ofShapeRec hbc
    (BC.Value.WellFormedL.adt_iff.mpr ⟨⟨Td, hd, ha.symm, ht.symm⟩, (fun _x _hx => (hargs _x _hx).toL)⟩)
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
            (hc.wellFormedL_iff hD).mp hw.1.toBC, hwo⟩)
      simpa only [Value.toBC, if_true, BC.Value.shape] using hc.toShape
  | ifThenElseFalse hv ht hpin hi ih =>
      subst hv; subst ht
      have hc := ih hw.1
      have hcOther := hw.2.2.2.1.symm.trans (hpin.toCompatRec hD hw.2.2.2.2.toL)
      have hwo := (hpin.wellFormedL_iff hD).mp hw.2.2.2.2.toL
      apply BC.Compat.ofShapeRec hw.toBC
        (BC.Value.WellFormedL.ifThenElse_iff.mpr
          ⟨hcOther.symm.trans (hw.2.2.1.symm.trans hc), hwo,
            (hc.wellFormedL_iff hD).mp hw.1.toBC⟩)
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
      have hwview := (hp.wellFormedL_iff hD).mpr hwpin.toL
      have hcp := hpin.trans (hp.toCompatRec hD hwview).symm
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl hcp (ih hwv)
  | cyclicMutBorrow hv ht hl hp hc =>
      subst hv; subst ht
      obtain ⟨-, -, -, -, -, hcp, hwp₀, hcc, hwc₀⟩ := hw
      have hwp' := (hp.wellFormedL_iff hD).mpr hwp₀.toL
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (hcp.trans (hp.toCompatRec hD hwp').symm)
        (hcc.symm.trans (hc.toCompatRec hD hwc₀.toL))
  | deadMutBorrow hv ht hl hp hc =>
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
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cyclicMutLoan hv hm hs =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | virtualMutLoan hv hl hm hs =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | fakeMutLoan hv ht hl hs ih =>
      subst hv; subst ht
      simp only [Value.toBC]
      exact .mutLoan rfl (BC.Compat.mutLoan rfl (ih hw).symm).symm
  | virtualMutLoanSkip hv hs ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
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
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cyclicResBorrow hv ht hge hm hc hs =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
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
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | @cyclicResLoan Γ v vc τ base view ts vis ℓ A β₀ β β' hv hl hm hs =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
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

theorem SharedSubtypeVT.compatible_from_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γwf : BC.LftCtx} {v : Value} {w : LLBC.Value} {τ : BC.Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γwf)
    (hw : v.WeakWellFormed D Δ) (hs : SharedSubtypeVT D Δ Γ v τ)
    (he : ToLLBC D Δ v w) : w.Compatible D (τ.subst Δ.layoutSubst) := by
  obtain ⟨μ, hl, hc⟩ := hw.layout_toLLBC hD hΔ he
  exact ⟨μ, hl, hc.trans (Call.compat_subst hD hw.toBC.arityOk (hs.toBC_compat_weak hD hw))⟩

theorem Copy.weak_preserves_value {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) :
    v'.WeakWellFormed D Δ ∧ BC.Compat D v.toBC v'.toBC := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

end BorrowCheck.LLBCA

end
