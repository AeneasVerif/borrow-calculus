module

public import BorrowCheck.LLBCA.Proofs.Typing.RealizedCases266F

/-!
# The realized transport core, assembled (round m266A)

`reports/bc3-wA-m266.md`. The step part of the realized core's induction, one case lemma per BC rule
(`RealizedCases266{A..F}.lean`, `RealizedCore265.lean` §3–4), proves `StepCasesR_m265A D`. Hence the
realized core `transportSubtypeBackwardCoreHKeptFR_m257I` (`RealizedCore265.lean`) and the eleven
realized entries derived from it (`RetargetRealized257.lean`, `….of_core`) hold with no hypothesis.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck
open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-- **The step part of the realized core**, by the BC rule of the (trans-free) step. -/
theorem stepCasesR_m266A : StepCasesR_m265A D := by
  intro Δ Γ' Γh hD hl k n ihk ih ihS Γ Α Λ v τ τ' hΛ hto hwf hHL hAD hvalid hallτ' hsub hsize hk hR
  have hsubBC : BC.Subtype D Δ.toBC Γ Α τ τ' := hsub.toSubtype
  cases hsub with
  | refl heq =>
      subst heq
      exact KeyStepR_m265A.reflCase hto hwf hvalid hR
  | literalValue hs ht =>
      subst hs ht
      exact ih.literalValueCase hD hΛ hto hwf hHL hAD hvalid hallτ' hsize hk hR
  | symbolicElim hs ht =>
      subst hs ht
      exact ih.symbolicLeftCase hD hΛ hto hwf hHL hAD hvalid hallτ' (.refl rfl) hsize hk hR
  | symbolicSubtype hs ht hinner =>
      subst hs ht
      exact ih.symbolicSubtypeCase hD hΛ hto hwf hHL hAD hvalid hallτ' hinner hsize hk hR
  | ifThenElse hs ht h₀ h₁ =>
      subst hs ht
      exact ih.ifThenElseCase hD hΛ hto hwf hHL hAD hvalid hallτ' h₀ h₁ hsize hk hR
  | symbolicLeft hs hc =>
      subst hs
      exact ih.symbolicLeftCase hD hΛ hto hwf hHL hAD hvalid hallτ' hc hsize hk hR
  | mutBorrow hs ht hα hpromise hcurrent hwpR =>
      subst hs ht
      exact ih.mutBorrowCase hD hΛ hto hwf hHL hAD hvalid hallτ' hα hpromise hcurrent hwpR
        hsize hk hR
  | shrBorrow hs ht hα hshared =>
      subst hs ht
      exact ih.shrBorrowCase hD hΛ hto hwf hHL hAD hvalid hallτ' hα hshared hsize hk hR
  | mutLoan hs ht hα hinner =>
      subst hs ht
      exact ih.mutLoanCase hD ihS hΛ hto hwf hHL hAD hvalid hallτ' hα hinner hsize hk hR
  | shrLoan hs ht hα hinner =>
      subst hs ht
      exact ih.shrLoanCase hD hΛ hto hwf hHL hAD hvalid hallτ' hα hinner hsize hk hR
  | resLoan hs ht hα hβ hp hc hf hwpR =>
      subst hs ht
      exact ih.resLoanCase hD hΛ hto hwf hHL hAD hvalid hallτ' hα hβ hp hc hf hwpR hsize hk hR
  | resBorrow hs ht hα hβ hp hf hwfR =>
      subst hs ht
      exact ih.resBorrowCase hD hΛ hto hwf hHL hAD hvalid hallτ' hα hβ hp hf hwfR hsize hk hR
  | resLoanLeft hs hpc hcf hcs hce hforget hcont hwpR =>
      subst hs
      exact ih.resLoanLeftCase hD hl ihk hΛ hto hwf hHL hAD hvalid hallτ' hpc hcf hcs hce
        hforget hcont hwpR hsize hk hR
  | resBorrowLeft hs hdead hcont =>
      subst hs
      exact ih.resBorrowLeftCase hD hΛ hto hwf hHL hAD hvalid hallτ' hdead hcont hsize hk hR
  | resLoanRight ht hdead hpc hcf hcont hwpR hwcR =>
      subst ht
      exact ih.arlRight hD hΛ hwf hHL hAD hvalid hallτ' hdead hpc hcf (hto ▸ hcont.toSubtype)
        hsize hk hR
  | resBorrowRight ht hcont hwfR =>
      subst ht
      exact ih.arbRight hD hΛ hwf hHL hAD hvalid hallτ' (hto ▸ hcont.toSubtype) hsize hk hR
  | shrLoanSubsumed hs ht hmem hle hinner =>
      subst hs ht
      exact ih.shrLoanSubsumedCase hD hl hΛ hto hwf hHL hAD hvalid hallτ' hmem hle hinner hsize hk
        hR
  | box hs ht hinner =>
      subst hs ht
      exact ih.boxCase hD hΛ hto hwf hHL hAD hvalid hallτ' hinner hsize hk hR
  | tuple hs ht hlen hcomponents =>
      subst hs ht
      exact ih.tupleCase hD hΛ hto hwf hHL hAD hvalid hallτ' hlen hcomponents hsize hk hR
  | bot hs ht hforget hcompat hwbR =>
      subst hs ht
      exact KeyStepR_m265A.botCase hD hl hto hwf hHL hAD hvalid hforget hcompat hwbR hR
  | mutBorrowDeadRight ht hdead hforget hpc hcompat =>
      subst ht
      exact KeyStepR_m265A.mutBorrowDeadRightCase hD hl hto hwf hHL hAD hvalid hallτ' hsubBC
        hdead hforget hpc hcompat hR
  | shrBorrowDeadRight ht hdead hforget hcompat =>
      subst ht
      exact KeyStepR_m265A.shrBorrowDeadRightCase hD hl hto hwf hHL hAD hvalid hallτ' hsubBC
        hdead hforget hcompat hR
  | mutLoanDeadLeft hs ht hdead hinner =>
      subst hs ht
      exact ih.mutLoanDeadLeftCase hD ihS hΛ hto hwf hHL hAD hvalid hallτ' hdead hinner hsize hk hR
  | shrLoanDeadLeft hs ht hdead hinner =>
      subst hs ht
      exact ih.shrLoanDeadLeftCase hD hΛ hto hwf hHL hAD hvalid hallτ' hdead hinner hsize hk hR
  | mutLoanRightForget hs ht hinner hforget =>
      subst hs ht
      exact ih.mutLoanRightForgetCase hD hl hΛ hto hwf hHL hAD hvalid hallτ' hsubBC hinner
        hforget hsize hk hR
  | mutLoanRight hs ht hinner =>
      subst hs ht
      exact ih.mutLoanRightCase hΛ hto hwf hHL hAD hvalid hallτ' hinner hsize hk hR
  | shrLoanRight hs ht hinner =>
      subst hs ht
      exact ih.shrLoanRightCase hΛ hto hwf hHL hAD hvalid hallτ' hinner hsize hk hR
  | adt hs ht hdB hlenα hlft hlenτ hargs hcall hwTR hwSR =>
      subst hs ht
      exact ih.adtCase hD hΛ hto hwf hHL hAD hvalid hallτ' hdB hlenα hlft hlenτ hargs hcall hwTR
        hwSR hsize hk hR
  | cons hs ht hlenτ hargs hlenυ hfields hwTR =>
      subst hs ht
      exact ih.consCase hD hΛ hto hwf hHL hAD hvalid hallτ' hlenτ hargs hlenυ hfields hwTR hsize hk
        hR
  | consAdt harity hs ht hdB hlenβ' hlenτ hargs hwfArgs hnidx hex hfieldTypes hlenυ hfields =>
      subst hs ht
      exact ih.consAdtCase hD harity hΛ hto hwf hHL hAD hvalid hallτ' hdB hlenβ' hlenτ hargs
        hwfArgs hnidx hex hfieldTypes hlenυ hfields hsize hk hR
  | adtStruct harity hs ht hdB hlenαB hlen1 hex hlenτ hhdr hftypes hlenυ hfields hwSR hwTR =>
      subst hs ht
      exact ih.adtStructCase hD harity hΛ hto hwf hHL hAD hvalid hallτ' hdB hlenαB hlen1 hex hlenτ
        hhdr hftypes hlenυ hfields hwSR hwTR hsize hk hR
  | adtStructAdt harity hs ht hdB hone hexS hlenβ hlenβ' hlenτ hcompArgs hwfArgs hfields hwSR =>
      subst hs ht
      exact ih.adtStructAdtCase hD harity hΛ hto hwf hHL hAD hvalid hallτ' hdB hone hexS hlenβ
        hlenβ' hlenτ hcompArgs hwfArgs hfields hwSR hsize hk hR
  | fnPtr hs ht hsubFn =>
      subst hs ht
      exact ih.fnPtrCase hD hΛ hto hwf hHL hAD hvalid hallτ' hsubFn hsize hk hR

/-- **G1-core, hypothesis-free**: the realized transport core. -/
theorem transportSubtypeBackwardCoreHKeptFR_m257I.holds_m266A :
    transportSubtypeBackwardCoreHKeptFR_m257I D :=
  transportSubtypeBackwardCoreHKeptFR_m257I.of_stepCases_m265A stepCasesR_m266A

/-! ## The eleven realized entries, hypothesis-free -/

theorem transportNoHardSubtypeSequenceBackwardKeptR_m257I.holds_m266A :
    transportNoHardSubtypeSequenceBackwardKeptR_m257I D :=
  transportNoHardSubtypeSequenceBackwardKeptR_m257I.of_core
    transportSubtypeBackwardCoreHKeptFR_m257I.holds_m266A

theorem transportLiveSubtypeSequenceBackwardResR_m257I.holds_m266A :
    transportLiveSubtypeSequenceBackwardResR_m257I D :=
  transportLiveSubtypeSequenceBackwardResR_m257I.of_core
    transportSubtypeBackwardCoreHKeptFR_m257I.holds_m266A

theorem transportLiveSubtypeSequenceBackwardR_m257I.holds_m266A :
    transportLiveSubtypeSequenceBackwardR_m257I D :=
  transportLiveSubtypeSequenceBackwardR_m257I.of_core
    transportSubtypeBackwardCoreHKeptFR_m257I.holds_m266A

theorem transportSubtypeSequenceBackwardR_m257I.holds_m266A :
    transportSubtypeSequenceBackwardR_m257I D :=
  transportSubtypeSequenceBackwardR_m257I.of_core
    transportSubtypeBackwardCoreHKeptFR_m257I.holds_m266A

theorem transportSubtypeSequenceBackwardFrozenR_m257I.holds_m266A :
    transportSubtypeSequenceBackwardFrozenR_m257I D :=
  transportSubtypeSequenceBackwardFrozenR_m257I.of_core
    transportSubtypeBackwardCoreHKeptFR_m257I.holds_m266A

theorem transportNoHardSubtypeSequenceBackwardFrozenR_m257I.holds_m266A :
    transportNoHardSubtypeSequenceBackwardFrozenR_m257I D :=
  transportNoHardSubtypeSequenceBackwardFrozenR_m257I.of_core
    transportSubtypeBackwardCoreHKeptFR_m257I.holds_m266A

theorem transportSubtypeSequenceBackwardInR_m257I.holds_m266A :
    transportSubtypeSequenceBackwardInR_m257I D :=
  transportSubtypeSequenceBackwardInR_m257I.of_core
    transportSubtypeBackwardCoreHKeptFR_m257I.holds_m266A

theorem retargetValueResFfkR_m257I.holds_m266A :
    retargetValueResFfkR_m257I D :=
  retargetValueResFfkR_m257I.of_core
    transportSubtypeBackwardCoreHKeptFR_m257I.holds_m266A

theorem retargetValueResAnchorsR_m257I.holds_m266A :
    retargetValueResAnchorsR_m257I D :=
  retargetValueResAnchorsR_m257I.of_core
    transportSubtypeBackwardCoreHKeptFR_m257I.holds_m266A

theorem retargetValueR_m257I.holds_m266A :
    retargetValueR_m257I D :=
  retargetValueR_m257I.of_core
    transportSubtypeBackwardCoreHKeptFR_m257I.holds_m266A

theorem retargetValueKeptR_m257I.holds_m266A :
    retargetValueKeptR_m257I D :=
  retargetValueKeptR_m257I.of_core
    transportSubtypeBackwardCoreHKeptFR_m257I.holds_m266A

end BorrowCheck.LLBCA
