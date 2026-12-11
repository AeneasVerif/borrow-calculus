module

public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RvalueBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Move.Moveable
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Values.zeroLoans_eq_nil_iff {vs : List Value} :
    Values.zeroLoans vs = [] ↔ ∀ v ∈ vs, v.zeroLoans = [] := by
  induction vs with
  | nil => simp [Values.zeroLoans]
  | cons v vs ih => simp [Values.zeroLoans, ih]

private theorem Value.ClosedCycles.not_cyclicLoan {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).ClosedCycles) : False := by
  obtain ⟨Q, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hr, hp⟩ := h.1 (.base rfl rfl)
  obtain ⟨suffix, heq⟩ := hp
  have hlen := congrArg List.length heq
  simp at hlen

/-- A structurally moveable, locally valid value with closed cyclic pairs has
    no zero-distance mutable-loan target. -/
theorem Value.StructMoveable.zeroLoans {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {v : Value} (hD : D.WellFormed)
    (hm : v.StructMoveable D Δ Γ) (hwf : v.WellFormed D Δ Γ ∅ true)
    (hal : v.AllValidLifetimes Γ) (hc : v.ClosedCycles) (hHL : v.HiddenLive Γ) :
    v.zeroLoans = [] := by
  revert hm hwf hal hc hHL
  apply Value.rec
    (motive_1 := fun v => v.StructMoveable D Δ Γ →
      v.WellFormed D Δ Γ ∅ true → v.AllValidLifetimes Γ → v.ClosedCycles →
      v.HiddenLive Γ → v.zeroLoans = [])
    (motive_2 := fun vs => ∀ v ∈ vs, v.StructMoveable D Δ Γ →
      v.WellFormed D Δ Γ ∅ true → v.AllValidLifetimes Γ → v.ClosedCycles →
      v.HiddenLive Γ → v.zeroLoans = [])
    (motive_3 := fun v? => ∀ v, v? = some v → v.StructMoveable D Δ Γ →
      v.WellFormed D Δ Γ ∅ true → v.AllValidLifetimes Γ → v.ClosedCycles →
      v.HiddenLive Γ → v.zeroLoans = [])
    (t := v)
  case resLoan | cyclicResLoan => intros; simp_all only [Value.StructMoveable]
  case resBorrow | cyclicResBorrow => intros; rfl
  case activatedResLoan =>
    intro α p c β f v ih hm hwf hal hc hHL
    simp only [Value.StructMoveable] at hm
    exact ih hm hwf.2.2.1 hal.2.2.1
      (hc.read_without_cycle (.activatedResLoan rfl rfl (.base rfl rfl)) (by simp)) hHL
  case activatedResBorrow =>
    intro α p β f v ih hm hwf hal hc hHL
    simp only [Value.StructMoveable] at hm
    exact ih hm hwf.2.1 hal.2.2.1
      (hc.read_without_cycle (.activatedResBorrow rfl rfl (.base rfl rfl)) (by simp)) hHL
  case lit => intros; rfl
  case fnPtr => intros; rfl
  case ifThenElse =>
    intro s b v τ_i_0 τ ih hm hwf hal hc hHL
    simp only [Value.StructMoveable] at hm
    exact ih hm hwf.1 hal.1
      (hc.read_without_cycle (.ifThenElse rfl rfl (.base rfl rfl)) (by simp)) hHL
  case box => intros; rfl
  case mutBorrow => intros; rfl
  case cyclicMutBorrow => intros; rfl
  case pinnedMutBorrow => intros; rfl
  case shrBorrow => intros; rfl
  case mutLoan => intros; simp_all only [Value.StructMoveable]
  case virtualMutLoan => intros; simp_all only [Value.StructMoveable]
  case cyclicMutLoan =>
    intro vis ℓ Α_c α τ_f τs hm hwf hal hc hHL
    exact False.elim hc.not_cyclicLoan
  case var =>
    intro name v ih hm hwf hal hc hHL
    simp only [Value.StructMoveable] at hm
    exact ih hm hwf.choose_spec.2.1 hal
      (hc.read_without_cycle (.var rfl rfl (.base rfl rfl)) (by simp)) hHL
  case fakeMutLoan =>
    intro α v ih hm hwf hal hc hHL
    simp only [Value.StructMoveable] at hm
    exact ih hm.2 hwf hal.2
      (hc.read_without_cycle (.fakeMutLoan rfl rfl (.base rfl rfl)) (by simp)) hHL
  case shrLoan =>
    intro vis ℓ α v ih hm hwf hal hc hHL
    simp only [Value.StructMoveable] at hm
    have hw : v.WellFormed D Δ Γ ∅ true := hwf.2.change_alpha_of_hidden (by
      intro β hβ
      rcases hm with ⟨rfl, hm⟩
      split at hβ
      · have heq : β = none := by simpa using hβ
        subst β
        exact (.inl (.emptyDead rfl))
      · simp at hβ) (by
      intro η _ hη _
      rcases hm with ⟨rfl, hm⟩
      split at hη
      · simp at hη
      · simp at hη)
    exact ih hm.2 hw hal.2
      (hc.read_without_cycle (.shrLoan rfl rfl (.base rfl rfl)) (by simp)) hHL
  case deadMutBorrow =>
    intro α τ_p_0 τ_p τ_c_0 τ_c v ih hm hwf hal hc hHL
    cases v with
    | none => rfl
    | some v =>
        exact ih v rfl (by simpa only [Value.StructMoveable] using hm) hwf.2.2.2.2.2.2.2.2.2 hal.2.2.2.2.2
          (hc.read_without_cycle (.deadMutBorrow rfl rfl (.base rfl rfl)) (by simp)) hHL
  case deadShrBorrow =>
    intro α τ₀ τ v ih hm hwf hal hc hHL
    cases v with
    | none => rfl
    | some v =>
        exact ih v rfl (by simpa only [Value.StructMoveable] using hm) hwf.2.2.2.2.2.2 hal.2.2.2
          (hc.read_without_cycle (.deadShrBorrow rfl rfl (.base rfl rfl)) (by simp)) hHL
  case bot =>
    intro v τ ih hm hwf hal hc hHL
    cases v with
    | none => rfl
    | some v =>
        have hsm := hwf.1.structMoveable_of_wellFormed hD hwf.2.2.1 hal hHL
        exact ih v rfl hsm hwf.2.2.1 hal
          (hc.read_without_cycle (.bot rfl rfl (.base rfl rfl)) (by simp)) hHL
  case tuple =>
    intro vs ih hm hwf hal hc hHL
    simp only [Value.StructMoveable] at hm
    apply Values.zeroLoans_eq_nil_iff.mpr
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ih _ hv (hm _ hv) (Values.WellFormed.get hwf i hi)
      (Values.AllValidLifetimes.get hal i hi)
      (hc.read_without_cycle
        (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)) (by simp))
      (fun η hη => hHL η (Values.mem_hidden_of_getElem hi hη))
  case adt =>
    intro T n cons αs τs vs ηs ζ φ ih hm hwf hal hc hHL
    simp only [Value.StructMoveable] at hm
    apply Values.zeroLoans_eq_nil_iff.mpr
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ih _ hv (hm _ hv) (Values.WellFormed.get hwf.adt_values i hi)
      (hal.read (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
      (hc.read_without_cycle
        (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)) (by simp))
      (fun η hη => hHL η (List.mem_append_right ηs (Values.mem_hidden_of_getElem hi hη)))
  case variants =>
    intro T n τs vs V ih hm hwf hal hc hHL
    simp only [Value.StructMoveable] at hm
    apply Values.zeroLoans_eq_nil_iff.mpr
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ih _ hv (hm _ hv) (Values.WellFormed.get hwf.2.2 i hi)
      (hal.read (.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
      (hc.read_without_cycle
        (.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)) (by simp))
      (fun η hη => hHL η (Values.mem_hidden_of_getElem hi hη))
  case nil => simp
  case cons =>
    intro v vs ih iht w hw hm hwf hal hc hHL
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih hm hwf hal hc hHL
    · exact iht w hw hm hwf hal hc hHL
  case none => simp
  case some =>
    intro v ih w heq hm hwf hal hc hHL
    cases heq
    exact ih hm hwf hal hc hHL

theorem Moveable.zeroLoans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v : Value} (hm : Moveable D Δ Ω v)
    (hwf : v.WellFormed D Δ Γ ∅ true) (hal : v.AllValidLifetimes Γ)
    (hc : v.ClosedCycles) : v.zeroLoans = [] := by
  induction hm with
  | resBorrow hv | cyclicResBorrow hv => subst hv; rfl
  | activatedResLoan hv hi ih =>
      subst hv
      exact ih hwf.2.2.1 hal.2.2.1
        (hc.read_without_cycle (.activatedResLoan rfl rfl (.base rfl rfl)) (by simp))
  | activatedResBorrow hv hi ih =>
      subst hv
      exact ih hwf.2.1 hal.2.2.1
        (hc.read_without_cycle (.activatedResBorrow rfl rfl (.base rfl rfl)) (by simp))
  | lit hv
  | mutBorrow hv
  | cyclicMutBorrow hv | pinnedMutBorrow hv
  | shrBorrow hv
  | box hv
  | fnPtr hv => subst hv; rfl
  | ifThenElse hv hm ih =>
      subst hv
      exact ih hwf.1 hal.1
        (hc.read_without_cycle (.ifThenElse rfl rfl (.base rfl rfl)) (by simp))
  | var hv hm ih =>
      subst hv
      exact ih hwf.choose_spec.2.1 hal
        (hc.read_without_cycle (.var rfl rfl (.base rfl rfl)) (by simp))
  | tuple hv hfields ih =>
      subst hv
      apply Values.zeroLoans_eq_nil_iff.mpr
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      exact ih _ hw (Values.WellFormed.get hwf i hi)
        (Values.AllValidLifetimes.get hal i hi)
        (hc.read_without_cycle
          (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)) (by simp))
  | adt hv hfields ih =>
      subst hv
      apply Values.zeroLoans_eq_nil_iff.mpr
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      exact ih _ hw (Values.WellFormed.get hwf.adt_values i hi)
        (hal.read (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
        (hc.read_without_cycle
          (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)) (by simp))
  | variants hv hfields ih =>
      subst hv
      apply Values.zeroLoans_eq_nil_iff.mpr
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      exact ih _ hw (Values.WellFormed.get hwf.2.2 i hi)
        (hal.read (.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
        (hc.read_without_cycle
          (.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)) (by simp))
  | @deadMutBorrow Ω v α τ_p_0 τ_p τ_c_0 τ_c ov hv hm ih =>
      subst hv
      cases ov with
      | none => rfl
      | some w =>
          exact ih w rfl hwf.2.2.2.2.2.2.2.2.2 hal.2.2.2.2.2
            (hc.read_without_cycle (.deadMutBorrow rfl rfl (.base rfl rfl)) (by simp))
  | @deadShrBorrow Ω v α τ₀ τ ov hv hm ih =>
      subst hv
      cases ov with
      | none => rfl
      | some w =>
          exact ih w rfl hwf.2.2.2.2.2.2 hal.2.2.2
            (hc.read_without_cycle (.deadShrBorrow rfl rfl (.base rfl rfl)) (by simp))
  | @bot Ω v ov τ hv hm ih =>
      subst hv
      cases ov with
      | none => rfl
      | some w =>
          exact ih w rfl hwf.2.2.1 hal
            (hc.read_without_cycle (.bot rfl rfl (.base rfl rfl)) (by simp))
  | fakeMutLoan hv hα hm ih =>
      subst hv
      exact ih hwf hal.2
        (hc.read_without_cycle (.fakeMutLoan rfl rfl (.base rfl rfl)) (by simp))
  | shrLoan hv hα hno hm ih =>
      subst hv
      have hw := hwf.2.change_alpha_of_hidden (Α' := ∅) (by
        intro β hβ
        subst hα
        split at hβ
        · have heq : β = none := by simpa using hβ
          subst β
          exact (.inl (.emptyDead rfl))
        · simp at hβ) (by
        intro η _ hη _
        subst hα
        split at hη
        · simp at hη
        · simp at hη)
      exact ih hw hal.2
        (hc.read_without_cycle (.shrLoan rfl rfl (.base rfl rfl)) (by simp))
  | cyclicMutLoan hv hα hr hw hb hm ih =>
      subst hv
      exact False.elim hc.not_cyclicLoan

theorem Copy.zeroLoans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : Copy D Δ Γ v w) : w.zeroLoans = [] := by
  induction h with
  | activatedResLoanSkip hv hi ih | activatedResBorrowSkip hv hi ih => exact ih
  | lit hv hw
  | literalValue hv hw
  | shrBorrow hv hw hs hl
  | fnPtr hv hw => subst hw; rfl
  | symbolicElim hv hw hi ih => subst hw; rfl
  | ifThenElseSkip hv hi ih => exact ih
  | var hv hw hcopy hinner ih => subst hw; exact ih
  | ifThenElse hv hw hi hcompat hvalid ih => subst hw; exact ih
  | tuple hv hw hlen hfields ih =>
      subst hw
      apply Values.zeroLoans_eq_nil_iff.mpr
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      exact ih i (by omega)
  | adt hv hw hlen hfields _ _ _ _ _ _ _ ih =>
      subst hw
      apply Values.zeroLoans_eq_nil_iff.mpr
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      exact ih i (by omega)
  | adtVariants hv hw hlen hfields _ _ _ _ _ _ _ _ _ _ ih =>
      subst hw
      apply Values.zeroLoans_eq_nil_iff.mpr
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      exact ih i (by omega)
  | shrLoan hv hinner ih
  | variantsSkip hv hinner ih
  | virtualMutLoanSkip hv hinner ih
  | fakeMutLoanSkip hv hinner ih
  | botSkip hv hinner ih
  | deadMutBorrowSkip hv hinner ih
  | deadShrBorrowSkip hv hinner ih => exact ih

theorem EvalOp.zeroLoans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value}
    (he : EvalOp D Δ Γ Ω op v Ω')
    {Γw : BC.LftCtx} (hwf : v.WellFormed D Δ Γw ∅ true) (hal : v.AllValidLifetimes Γw)
    (hc : v.ClosedCycles) : v.zeroLoans = [] := by
  induction he with
  | move hop hp hm hcompat hw => exact hm.zeroLoans hwf hal hc
  | copy hop hp hcopy hout => exact hcopy.zeroLoans
  | lit hop hv hout | literalValue hop hv hout => subst hv; rfl
  | tuple hop hv henvs hfirst hlast hvalues hsteps ih =>
      subst hv
      apply Values.zeroLoans_eq_nil_iff.mpr
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      exact ih i (by omega) (Values.WellFormed.get hwf i hi)
        (Values.AllValidLifetimes.get hal i hi)
        (hc.read_without_cycle
          (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)) (by simp))
  | cons hop hv hdecl hn htys hwfArgs henvs hfirst hlast
      hvalues hsteps hfields hlenf hcompat ih =>
      subst hv
      apply Values.zeroLoans_eq_nil_iff.mpr
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      exact ih i (by omega) (Values.WellFormed.get hwf.adt_values i hi)
        (hal.read (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
        (hc.read_without_cycle
          (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)) (by simp))

/-- An actual rvalue held under the simulation invariant cannot introduce a
    zero-distance loan target above its eventual assignment destination. -/
theorem EvalRv.zeroLoans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {rv : BC.Rvalue} {v : Value}
    (he : EvalRv D Δ Γ Ω rv v Ω')
    {Γw : BC.LftCtx} (hwf : v.WellFormed D Δ Γw ∅ true) (hal : v.AllValidLifetimes Γw)
    (hc : v.ClosedCycles) : v.zeroLoans = [] := by
  cases he with
  | resBorrow hr hp ha hb hc hf hl hw hv hf' hwrite hout => subst hout; rfl
  | op hrv hop => exact hop.zeroLoans hwf hal hc
  | mutBorrow hrv hp hcompat hvalid hlive hge hfresh hw hv
  | shrBorrowFresh hrv hp hlive hge hshared hvalid hfresh hw hv
  | shrBorrowBorrow hrv hc hp hl hlive hge hpe hshared hvalid hfresh hw hv
  | shrBorrowLoan hrv hc hp hlive hge hpe hshared hvalid hfresh hw hv
  | boolNot hrv hop hview hv
  | binOpArith hrv hop₁ hview₁ hop₂ hview₂ hab hv
  | binOpCmp hrv hop₁ hview₁ hop₂ hview₂ hv
  | binOpBoolCmp hrv hop₁ hview₁ hop₂ hview₂ hv
  | intNot hrv hop hview hv
  | intNeg hrv hop hview hs hv
  | binOpBit hrv hop₁ hview₁ hop₂ hview₂ hv
  | binOpBoolBit hrv hop₁ hview₁ hop₂ hview₂ hv
  | binOpShift hrv hop₁ hview₁ hop₂ hview₂ hv
  | intCast hrv hop hview hv
  | boolCast hrv hop hview hv
  | new hrv hop hv => subst hv; rfl
  | fnPtr hrv hf hlα hlτ _ _ _ _ _ _ _ _ _ _ _ _ hv hΩ => subst hv; rfl

end BorrowCheck.LLBCA

end
