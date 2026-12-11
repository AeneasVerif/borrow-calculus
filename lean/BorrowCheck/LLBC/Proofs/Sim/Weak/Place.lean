module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Values
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SelectedCycles
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc

@[expose] public section

namespace BorrowCheck.LLBCA

theorem PlaceEval.empty_compat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {π π' : Path} {v v' : Value} {P : Projs} {k : Capa}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hp : PlaceEval Γ Ω π v P k v' π') (hr : EnvRead Ω π v)
    (hP : P = []) : BC.Compat D v'.toBC v.toBC := by
  induction hp with
  | base hnil hv =>
      subst hv
      exact .refl
  | ifThenElse hv hp ih =>
      rename_i π π' source child out s b other₀ other P k
      subst hv
      have hw := hs.read hr
      have hi := ih (hr.append (.ifThenElse rfl rfl (.base rfl rfl))) hP
      apply BC.Compat.symm
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, if_false]
          exact .ifThenElse rfl (hw.2.2.1.symm.trans hi.symm) hi.symm
      | true =>
          simp only [Value.toBC, if_true]
          exact .ifThenElse rfl hi.symm (hw.2.2.1.symm.trans hi.symm)
  | derefBox hv hcons hp ih | derefMutBorrow hv hcons hc hp ih
  | derefPinnedMutBorrow hv hcons hc hp ih
  | derefMutBorrowDerefCapa hv hcons hc hl hp ih
  | fieldTuple hv hg hcons hp ih | fieldAdt hv hg hcons hp ih | fieldVariants hv hg hcons hp ih =>
      rw [hP] at hcons
      cases hcons
  | derefShrBorrow hv hl hc hp ih => cases hP
  | cyclicResBorrow hv hcons hc hl hp ih =>
      rw [hP] at hcons
      cases hcons
  | enterActivatedResBorrow hv hp ih =>
      subst hv
      have hw := hs.read hr
      have hi := ih (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl))) hP
      simp only [Value.toBC]
      exact (hi.trans hw.2.2).trans (BC.Compat.resBorrow rfl (.refl)).symm
  | enterActivatedResLoan hv hp ih =>
      subst hv
      have hw := hs.read hr
      have hi := ih (hr.append (.activatedResLoan rfl rfl (.base rfl rfl))) hP
      obtain ⟨hpc, hpf, hp, hc, hf⟩ := BC.Ty.WellFormedL.resLoan_iff.mp hw.1.toL
      have hcf := hpc.symm.trans hpf
      simp only [Value.toBC]
      exact (hi.trans hw.2.2).trans
        (BC.Compat.resLoan rfl hpc hcf (BC.Compat.mutLoan rfl hcf.symm).symm).symm
  | @enterReservedLoan π π' v vc v' res vis ℓ α₀ β₀ α β p f ts P k hv hcap hp ih =>
      subst hv
      have hw := hs.read hr
      have hi := ih (hr.append (.resLoan rfl rfl (.base rfl rfl))) hP
      have hcf := hw.2.1.trans hw.2.2.1
      have hf := (weak_latestFuture hw.2.2.2.2.1.toL (fun _x _hx => ⟨(hw.2.2.2.2.2 _x _hx).1.toL, (hw.2.2.2.2.2 _x _hx).2⟩)).2
      cases res with
      | false =>
          cases vis with
          | false => simpa only [Value.toBC] using hi.trans (hcf.trans hf)
          | true =>
              simp only [Value.toBC]
              exact hi.trans (BC.Compat.mutLoan rfl (hcf.trans hf).symm).symm
      | true =>
          simp only [Value.toBC]
          exact hi.trans (BC.Compat.resLoan rfl hw.2.1.symm (hcf.trans hf) (.refl)).symm
  | @enterSharedLoan π π' v v₀ v' vis ℓ α P k hv hc hp ih =>
      subst hv
      have hi := ih (hr.append (.shrLoan rfl rfl (.base rfl rfl))) hP
      cases vis with
      | false => simpa only [Value.toBC] using hi
      | true =>
          simp only [Value.toBC]
          exact hi.trans (BC.Compat.shrLoan rfl (.refl)).symm
  | enterVirtualMutLoan hv hc hp ih =>
      subst hv
      have hw := hs.read hr
      have hi := ih (hr.append (.virtualMutLoan rfl rfl (.base rfl rfl))) hP
      have hf := (weak_latestFuture hw.2.2.1.toL (fun _x _hx => ⟨(hw.2.2.2 _x _hx).1.toL, (hw.2.2.2 _x _hx).2⟩)).2
      simp only [Value.toBC]
      exact (hi.trans hw.2.1).trans (BC.Compat.mutLoan (α := some _) rfl hf.symm).symm
  | enterFakeMutLoan hv hp ih =>
      subst hv
      have hi := ih (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl))) hP
      simp only [Value.toBC]
      exact hi.trans (BC.Compat.mutLoan rfl (.refl)).symm
  | @cyclicMutLoan π π_b π' v v_c v' vis ℓ A α β tp₀ tp tc₀ tc tf ts P k hv hb hp ih =>
      subst hv
      obtain ⟨π_b, β₀, tp₀₀, tp₀, tc₀₀, tc₀, vc₀, hb₀, hc⟩ := hs.cmlToCmb hr
      have he := hs.borrowUnique hb₀ hb rfl rfl
      subst π_b
      cases hb₀.det hb
      have hw := hs.read hr
      have hi := ih (hb.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))) hP
      have hf := (weak_latestFuture hw.1.toL (fun _x _hx => ⟨(hw.2 _x _hx).1.toL, (hw.2 _x _hx).2⟩)).2
      cases vis with
      | false => simpa only [Value.toBC] using (hi.trans hc).trans hf
      | true =>
          simp only [Value.toBC]
          exact (hi.trans hc).trans (BC.Compat.mutLoan rfl hf.symm).symm
  | enterVirtualBottom hv hp ih =>
      subst hv
      have hw := hs.read hr
      have hi := ih (hr.append (.bot rfl rfl (.base rfl rfl))) hP
      simp only [Value.toBC]
      exact (hi.trans hw.1).trans (BC.Compat.bot rfl (.refl)).symm
  | enterDeadMutBorrow hv hp ih =>
      subst hv
      have hw := hs.read hr
      have hi := ih (hr.append (.deadMutBorrow rfl rfl (.base rfl rfl))) hP
      simp only [Value.toBC]
      exact hi.trans hw.2.2.2.2.2.2.2.1
  | enterDeadShrBorrow hv hp ih =>
      subst hv
      have hw := hs.read hr
      have hi := ih (hr.append (.deadShrBorrow rfl rfl (.base rfl rfl))) hP
      simp only [Value.toBC]
      exact hi.trans hw.2.2.2.1

theorem PlaceEval.result_compat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {π π₁ π₂ : Path} {v v₁ v₂ : Value} {P : Projs} {k : Capa}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (h₁ : PlaceEval Γ Ω π v P k v₁ π₁) (hr : EnvRead Ω π v)
    (h₂ : PlaceEval Γ Ω π v P k v₂ π₂) :
    BC.Compat D v₁.toBC v₂.toBC := by
  induction h₁ generalizing v₂ π₂ with
  | base hP hv =>
      subst hv
      exact (h₂.empty_compat hs hr hP).symm
  | ifThenElse hv hp ih =>
      subst hv
      cases h₂ with
      | base hP he =>
          subst he
          exact (PlaceEval.ifThenElse rfl hp).empty_compat hs hr hP
      | ifThenElse he hq =>
          cases he
          exact ih (hr.append (.ifThenElse rfl rfl (.base rfl rfl))) hq
      | derefBox he | derefMutBorrow he | derefMutBorrowDerefCapa he | derefPinnedMutBorrow he | derefShrBorrow he
      | enterSharedLoan he
      | enterVirtualMutLoan he | enterFakeMutLoan he | cyclicMutLoan he
      | enterVirtualBottom he | enterDeadMutBorrow he | enterDeadShrBorrow he
      | fieldTuple he | fieldAdt he | fieldVariants he
      | enterActivatedResBorrow he | enterActivatedResLoan he
      | enterReservedLoan he | cyclicResBorrow he => cases he
  | derefBox hv hP hp ih =>
      subst hv; subst hP
      cases h₂ with
      | ifThenElse he => cases he
      | base he hv => cases he
      | derefBox he hQ hq =>
          cases he; cases hQ
          exact ih (hr.append (.derefBox rfl rfl (.base rfl rfl))) hq
      | derefMutBorrow he | derefMutBorrowDerefCapa he | derefPinnedMutBorrow he | derefShrBorrow he
      | enterSharedLoan he
      | enterVirtualMutLoan he | enterFakeMutLoan he | cyclicMutLoan he
      | enterVirtualBottom he | enterDeadMutBorrow he | enterDeadShrBorrow he
      | fieldTuple he | fieldAdt he | fieldVariants he
      | enterActivatedResBorrow he | enterActivatedResLoan he | enterReservedLoan he | cyclicResBorrow he => cases he
  | derefMutBorrow hv hP hk hp ih =>
      subst hv; subst hP
      cases h₂ with
      | ifThenElse he => cases he
      | base he hv => cases he
      | derefMutBorrow he hQ hk hq | derefMutBorrowDerefCapa he hQ hk hl hq =>
          cases he; cases hQ
          exact ih (hr.append (.derefMutBorrow rfl rfl (.base rfl rfl))) hq
      | derefBox he | derefShrBorrow he | derefPinnedMutBorrow he
      | enterSharedLoan he
      | enterVirtualMutLoan he | enterFakeMutLoan he | cyclicMutLoan he
      | enterVirtualBottom he | enterDeadMutBorrow he | enterDeadShrBorrow he
      | fieldTuple he | fieldAdt he | fieldVariants he
      | enterActivatedResBorrow he | enterActivatedResLoan he | enterReservedLoan he | cyclicResBorrow he => cases he
  | derefPinnedMutBorrow hv hP hk hp ih =>
      subst hv; subst hP
      cases h₂ with
      | ifThenElse he => cases he
      | base he hv => cases he
      | derefPinnedMutBorrow he hQ hk hq =>
          cases he; cases hQ
          exact ih (hr.append (.pinnedMutBorrow rfl rfl (.base rfl rfl))) hq
      | derefBox he | derefMutBorrow he | derefMutBorrowDerefCapa he | derefShrBorrow he
      | enterSharedLoan he
      | enterVirtualMutLoan he | enterFakeMutLoan he | cyclicMutLoan he
      | enterVirtualBottom he | enterDeadMutBorrow he | enterDeadShrBorrow he
      | fieldTuple he | fieldAdt he | fieldVariants he
      | enterActivatedResBorrow he | enterActivatedResLoan he | enterReservedLoan he
      | cyclicResBorrow he => cases he
  | derefMutBorrowDerefCapa hv hP hk hl hp ih =>
      subst hv; subst hP
      cases h₂ with
      | ifThenElse he => cases he
      | base he hv => cases he
      | derefMutBorrow he hQ hk hq | derefMutBorrowDerefCapa he hQ hk hl hq =>
          cases he; cases hQ
          exact ih (hr.append (.derefMutBorrow rfl rfl (.base rfl rfl))) hq
      | derefBox he | derefShrBorrow he | derefPinnedMutBorrow he
      | enterSharedLoan he
      | enterVirtualMutLoan he | enterFakeMutLoan he | cyclicMutLoan he
      | enterVirtualBottom he | enterDeadMutBorrow he | enterDeadShrBorrow he
      | fieldTuple he | fieldAdt he | fieldVariants he
      | enterActivatedResBorrow he | enterActivatedResLoan he | enterReservedLoan he | cyclicResBorrow he => cases he
  | derefShrBorrow hv hl hk hp ih =>
      subst hv
      cases h₂ with
      | ifThenElse he => cases he
      | base he hv => cases he
      | derefShrBorrow he hl' hk' hq =>
          cases he
          have hpath := hs.loanUnique hl hl' rfl rfl
          subst_vars
          cases hl.det hl'
          exact ih (hl.append (.shrLoan rfl rfl (.base rfl rfl))) hq
      | derefBox he | derefMutBorrow he | derefMutBorrowDerefCapa he | derefPinnedMutBorrow he
      | enterSharedLoan he
      | enterVirtualMutLoan he | enterFakeMutLoan he | cyclicMutLoan he
      | enterVirtualBottom he | enterDeadMutBorrow he | enterDeadShrBorrow he
      | fieldTuple he | fieldAdt he | fieldVariants he
      | enterActivatedResBorrow he | enterActivatedResLoan he | enterReservedLoan he | cyclicResBorrow he => cases he
  | enterSharedLoan hv hk hp ih =>
      subst hv
      cases h₂ with
      | ifThenElse he => cases he
      | base hP he =>
          subst he
          exact (PlaceEval.enterSharedLoan rfl hk hp).empty_compat hs hr hP
      | enterSharedLoan he hk hq =>
          cases he
          exact ih (hr.append (.shrLoan rfl rfl (.base rfl rfl))) hq
      | derefBox he | derefMutBorrow he | derefMutBorrowDerefCapa he | derefPinnedMutBorrow he | derefShrBorrow he
      | enterVirtualMutLoan he
      | enterFakeMutLoan he | cyclicMutLoan he | enterVirtualBottom he
      | enterDeadMutBorrow he | enterDeadShrBorrow he
      | fieldTuple he | fieldAdt he | fieldVariants he | enterActivatedResBorrow he
          | enterActivatedResLoan he
      | enterReservedLoan he | cyclicResBorrow he => cases he
  | enterVirtualMutLoan hv hk hp ih =>
      subst hv
      cases h₂ with
      | ifThenElse he => cases he
      | base hP he =>
          subst he
          exact (PlaceEval.enterVirtualMutLoan rfl hk hp).empty_compat hs hr hP
      | enterVirtualMutLoan he hk hq =>
          cases he
          exact ih (hr.append (.virtualMutLoan rfl rfl (.base rfl rfl))) hq
      | derefBox he | derefMutBorrow he | derefMutBorrowDerefCapa he | derefPinnedMutBorrow he | derefShrBorrow he
      | enterSharedLoan he
      | enterFakeMutLoan he | cyclicMutLoan he | enterVirtualBottom he
      | enterDeadMutBorrow he | enterDeadShrBorrow he
      | fieldTuple he | fieldAdt he | fieldVariants he | enterActivatedResBorrow he
          | enterActivatedResLoan he
      | enterReservedLoan he | cyclicResBorrow he => cases he
  | enterFakeMutLoan hv hp ih =>
      subst hv
      cases h₂ with
      | ifThenElse he => cases he
      | base hP he =>
          subst he
          exact (PlaceEval.enterFakeMutLoan rfl hp).empty_compat hs hr hP
      | enterFakeMutLoan he hq =>
          cases he
          exact ih (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl))) hq
      | derefBox he | derefMutBorrow he | derefMutBorrowDerefCapa he | derefPinnedMutBorrow he | derefShrBorrow he
      | enterSharedLoan he
      | enterVirtualMutLoan he | cyclicMutLoan he | enterVirtualBottom he
      | enterDeadMutBorrow he | enterDeadShrBorrow he
      | fieldTuple he | fieldAdt he | fieldVariants he | enterActivatedResBorrow he
          | enterActivatedResLoan he
      | enterReservedLoan he | cyclicResBorrow he => cases he
  | cyclicMutLoan hv hb hp ih =>
      subst hv
      cases h₂ with
      | ifThenElse he => cases he
      | base hP he =>
          subst he
          exact (PlaceEval.cyclicMutLoan rfl hb hp).empty_compat hs hr hP
      | cyclicMutLoan he hb' hq =>
          cases he
          have hpath := hs.borrowUnique hb hb' rfl rfl
          subst_vars
          cases hb.det hb'
          exact ih (hb.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))) hq
      | derefBox he | derefMutBorrow he | derefMutBorrowDerefCapa he | derefPinnedMutBorrow he | derefShrBorrow he
      | enterSharedLoan he
      | enterVirtualMutLoan he | enterFakeMutLoan he | enterVirtualBottom he
      | enterDeadMutBorrow he | enterDeadShrBorrow he
      | fieldTuple he | fieldAdt he | fieldVariants he | enterActivatedResBorrow he
          | enterActivatedResLoan he
      | enterReservedLoan he | cyclicResBorrow he => cases he
  | enterVirtualBottom hv hp ih =>
      subst hv
      cases h₂ with
      | ifThenElse he => cases he
      | base hP he =>
          subst he
          exact (PlaceEval.enterVirtualBottom rfl hp).empty_compat hs hr hP
      | enterVirtualBottom he hq =>
          cases he
          exact ih (hr.append (.bot rfl rfl (.base rfl rfl))) hq
      | derefBox he | derefMutBorrow he | derefMutBorrowDerefCapa he | derefPinnedMutBorrow he | derefShrBorrow he
      | enterSharedLoan he
      | enterVirtualMutLoan he | enterFakeMutLoan he | cyclicMutLoan he
      | enterDeadMutBorrow he | enterDeadShrBorrow he
      | fieldTuple he | fieldAdt he | fieldVariants he | enterActivatedResBorrow he
          | enterActivatedResLoan he
      | enterReservedLoan he | cyclicResBorrow he => cases he
  | enterDeadMutBorrow hv hp ih =>
      subst hv
      cases h₂ with
      | ifThenElse he => cases he
      | base hP he =>
          subst he
          exact (PlaceEval.enterDeadMutBorrow rfl hp).empty_compat hs hr hP
      | enterDeadMutBorrow he hq =>
          cases he
          exact ih (hr.append (.deadMutBorrow rfl rfl (.base rfl rfl))) hq
      | derefBox he | derefMutBorrow he | derefMutBorrowDerefCapa he | derefShrBorrow he
      | derefPinnedMutBorrow he
      | enterSharedLoan he
      | enterVirtualMutLoan he | enterFakeMutLoan he | cyclicMutLoan he
      | enterVirtualBottom he | enterDeadShrBorrow he
      | fieldTuple he | fieldAdt he | fieldVariants he | enterActivatedResBorrow he
          | enterActivatedResLoan he
      | enterReservedLoan he | cyclicResBorrow he => cases he
  | enterDeadShrBorrow hv hp ih =>
      subst hv
      cases h₂ with
      | ifThenElse he => cases he
      | base hP he =>
          subst he
          exact (PlaceEval.enterDeadShrBorrow rfl hp).empty_compat hs hr hP
      | enterDeadShrBorrow he hq =>
          cases he
          exact ih (hr.append (.deadShrBorrow rfl rfl (.base rfl rfl))) hq
      | derefBox he | derefMutBorrow he | derefMutBorrowDerefCapa he | derefShrBorrow he
      | derefPinnedMutBorrow he
      | enterSharedLoan he
      | enterVirtualMutLoan he | enterFakeMutLoan he | cyclicMutLoan he
      | enterVirtualBottom he | enterDeadMutBorrow he
      | fieldTuple he | fieldAdt he | fieldVariants he | enterActivatedResBorrow he
          | enterActivatedResLoan he
      | enterReservedLoan he | cyclicResBorrow he => cases he
  | fieldTuple hv hg hP hp ih =>
      subst hv; subst hP
      cases h₂ with
      | ifThenElse he => cases he
      | base he hv => cases he
      | fieldTuple he hg' hQ hq =>
          cases he; cases hQ
          cases Option.some.inj (hg.symm.trans hg')
          exact ih (hr.append (.fieldTuple rfl hg rfl (.base rfl rfl))) hq
      | derefBox he | derefMutBorrow he | derefMutBorrowDerefCapa he | derefPinnedMutBorrow he
      | enterSharedLoan he
      | enterVirtualMutLoan he | enterFakeMutLoan he | cyclicMutLoan he
      | enterVirtualBottom he | enterDeadMutBorrow he | enterDeadShrBorrow he | fieldAdt he
          | fieldVariants he | enterActivatedResBorrow he | enterActivatedResLoan he
      | enterReservedLoan he | cyclicResBorrow he => cases he
  | fieldAdt hv hg hP hp ih =>
      subst hv; subst hP
      cases h₂ with
      | ifThenElse he => cases he
      | base he hv => cases he
      | fieldAdt he hg' hQ hq =>
          cases he; cases hQ
          cases Option.some.inj (hg.symm.trans hg')
          exact ih (hr.append (.fieldAdt rfl hg rfl (.base rfl rfl))) hq
      | derefBox he | derefMutBorrow he | derefMutBorrowDerefCapa he | derefPinnedMutBorrow he
      | enterSharedLoan he
      | enterVirtualMutLoan he | enterFakeMutLoan he | cyclicMutLoan he
      | enterVirtualBottom he | enterDeadMutBorrow he | enterDeadShrBorrow he | fieldTuple he
          | fieldVariants he
      | enterActivatedResBorrow he | enterActivatedResLoan he
      | enterReservedLoan he | cyclicResBorrow he => cases he
  | fieldVariants hv hg hP hp ih =>
      subst hv; subst hP
      cases h₂ with
      | ifThenElse he => cases he
      | base he hv => cases he
      | fieldVariants he hg' hQ hq =>
          cases he; cases hQ
          cases Option.some.inj (hg.symm.trans hg')
          exact ih (hr.append (.fieldVariants rfl hg rfl (.base rfl rfl))) hq
      | derefBox he | derefMutBorrow he | derefMutBorrowDerefCapa he | derefPinnedMutBorrow he
      | enterSharedLoan he
      | enterVirtualMutLoan he | enterFakeMutLoan he | cyclicMutLoan he
      | enterVirtualBottom he | enterDeadMutBorrow he | enterDeadShrBorrow he | fieldTuple he
          | fieldAdt he
      | enterActivatedResBorrow he | enterActivatedResLoan he
      | enterReservedLoan he | cyclicResBorrow he => cases he
  | enterActivatedResBorrow hv hp ih =>
      subst hv
      cases h₂ with
      | ifThenElse he => cases he
      | base hP he =>
          subst he
          exact (PlaceEval.enterActivatedResBorrow rfl hp).empty_compat hs hr hP
      | enterActivatedResBorrow he hq =>
          cases he
          exact ih (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl))) hq
      | derefBox he | derefMutBorrow he | derefMutBorrowDerefCapa he | derefPinnedMutBorrow he | derefShrBorrow he
      | enterSharedLoan he
      | enterVirtualMutLoan he | enterFakeMutLoan he | cyclicMutLoan he
      | enterVirtualBottom he | enterDeadMutBorrow he | enterDeadShrBorrow he | fieldTuple he
          | fieldAdt he | fieldVariants he | enterActivatedResLoan he
      | enterReservedLoan he | cyclicResBorrow he => cases he
  | enterActivatedResLoan hv hp ih =>
      subst hv
      cases h₂ with
      | ifThenElse he => cases he
      | base hP he =>
          subst he
          exact (PlaceEval.enterActivatedResLoan rfl hp).empty_compat hs hr hP
      | enterActivatedResLoan he hq =>
          cases he
          exact ih (hr.append (.activatedResLoan rfl rfl (.base rfl rfl))) hq
      | derefBox he | derefMutBorrow he | derefMutBorrowDerefCapa he | derefPinnedMutBorrow he | derefShrBorrow he
      | enterSharedLoan he
      | enterVirtualMutLoan he | enterFakeMutLoan he | cyclicMutLoan he
      | enterVirtualBottom he | enterDeadMutBorrow he | enterDeadShrBorrow he | fieldTuple he
          | fieldAdt he | fieldVariants he | enterActivatedResBorrow he
      | enterReservedLoan he | cyclicResBorrow he => cases he
  | enterReservedLoan hv hk hp ih =>
      subst hv
      cases h₂ with
      | ifThenElse he => cases he
      | base hP he =>
          subst he
          exact (PlaceEval.enterReservedLoan rfl hk hp).empty_compat hs hr hP
      | enterReservedLoan he hk hq =>
          cases he
          exact ih (hr.append (.resLoan rfl rfl (.base rfl rfl))) hq
      | derefBox he | derefMutBorrow he | derefMutBorrowDerefCapa he | derefPinnedMutBorrow he | derefShrBorrow he
      | enterSharedLoan he
      | enterVirtualMutLoan he | enterFakeMutLoan he | cyclicMutLoan he
      | enterVirtualBottom he | enterDeadMutBorrow he | enterDeadShrBorrow he | fieldTuple he
          | fieldAdt he | fieldVariants he | enterActivatedResBorrow he
      | enterActivatedResLoan he | cyclicResBorrow he => cases he
  | cyclicResBorrow hv hP hk hl hp ih =>
      subst hv; subst hP
      cases h₂ with
      | ifThenElse he => cases he
      | base he hv => cases he
      | cyclicResBorrow he hQ hk hl' hq =>
          cases he
          cases hQ
          have hpath := hs.loanUnique hl hl' rfl rfl
          subst_vars
          cases hl.det hl'
          exact ih (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))) hq
      | derefBox he | derefMutBorrow he | derefMutBorrowDerefCapa he | derefPinnedMutBorrow he | derefShrBorrow he
      | enterSharedLoan he
      | enterVirtualMutLoan he | enterFakeMutLoan he | cyclicMutLoan he
      | enterVirtualBottom he | enterDeadMutBorrow he | enterDeadShrBorrow he | fieldTuple he
          | fieldAdt he | fieldVariants he | enterActivatedResBorrow he
      | enterActivatedResLoan he | enterReservedLoan he => cases he

end BorrowCheck.LLBCA

end
