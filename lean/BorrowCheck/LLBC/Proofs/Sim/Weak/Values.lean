module

public import BorrowCheck.LLBC.Proofs.Sim.Translation.Layout
public import BorrowCheck.LLBCA.Proofs.Typing.WeakViewWellFormed
import all BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand

@[expose] public section

namespace BorrowCheck.LLBCA

open private bcCopy_wf_shape from BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand

private theorem compat_view {D : BC.DeclCtx} {v : Value} {τ : BC.Value}
    (h : CompatType D v τ) : BC.Compat D v.toBC τ := h

theorem SharedSubtypeVT.compatible_from_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Γwf : BC.LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {w : LLBC.Value}
    {τ : BC.Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γwf)
    (hw : v.WeakWellFormed D Δ) (hs : SharedSubtypeVT D Δ Γ m v τ)
    (he : ToLLBC D Δ v w) : w.Compatible D (τ.subst Δ.layoutSubst) := by
  obtain ⟨μ, hl, hc⟩ := hw.layout_toLLBC hD hΔ he
  exact ⟨μ, hl, hc.trans (Call.compat_layout hD hw.toBC.arityOk (hs.toBC_compat_weak hD hw))⟩

theorem Copy.weak_preserves_value {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
      have hwOther := hcOther.wf_fwd hD hw.2.1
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
      obtain ⟨hτs, -, f_d, hf, ⟨n₀, κs₀, hc⟩, hlτ, hc₀, hw₀⟩ := hw
      have hc' := hsub.toCompatRec hD hw₀.toL
      refine ⟨⟨hτs, ?_, f_d, hf, ⟨n₀, κs₀, hc.1, (hc.2.trans hc₀.symm).trans hc'⟩, hlτ, hc', hw₀⟩, ?_⟩
      · exact hsub.wf_fwd hD hw₀
      · simpa only [Value.toBC] using hc₀.symm.trans hc'
  | var hv hv' hcopy hc ih =>
      subst hv; subst hv'
      obtain ⟨τ, hl, ht, hcompat, hiw⟩ := hw
      obtain ⟨hw', hc'⟩ := ih hiw
      refine ⟨⟨τ, hl, ht, ?_, hw'⟩, ?_⟩
      · exact hc'.symm.trans (compat_view hcompat)
      · simp only [Value.toBC]
        exact .refl rfl
  | shrBorrow hv hv' hm hs hl =>
      subst hv; subst hv'
      rename_i _ _ _ _ _ _ τ' _
      obtain ⟨hcs, hτ⟩ := hs.shrBorrow_content hD hw.2.1
      refine ⟨⟨.refl rfl, hτ, hτ⟩, ?_⟩
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (hw.1.symm.trans hcs)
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
  | ghost hv hv' hc ih =>
      subst hv hv'
      obtain ⟨hw', hc'⟩ := ih hw
      exact ⟨hw', by simpa only [Value.toBC] using hc'⟩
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
