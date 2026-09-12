module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Normalize

@[expose] public section

namespace BorrowCheck.LLBCA.Call.EndableInstantiation

private def booleanVisible : BC.Value → Prop
  | .lit .bool => True
  | .mutLoan _ τ => booleanVisible τ
  | .shrLoan _ τ => booleanVisible τ
  | _ => False

private theorem booleanVisible_of_subtype {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : BC.Subtype D Δ Γ Α τ τ') :
    booleanVisible τ' → booleanVisible τ := by
  apply BC.Subtype.rec
    (motive_1 := fun _ _ v v' _ => booleanVisible v' → booleanVisible v)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True) (t := h)
  case refl =>
    intros
    subst_vars
    assumption
  case transRule =>
    intro Γ Α v₀ v₁ v₂ h₀ h₁ ih₀ ih₁
    exact fun hv => ih₀ (ih₁ hv)
  case mutBorrow =>
    intro Γ Α v₀ v₁ α β τ_p τ'_p τ_c τ'_c h₀ h₁ hl hp hc ihp ihc
    simp [h₁, booleanVisible]
  case shrBorrow =>
    intro Γ Α v₀ v₁ α β τ τ' h₀ h₁ hl hs
    simp [h₁, booleanVisible]
  case mutLoan =>
    intro Γ Α v₀ v₁ α β τ τ' h₀ h₁ hl hs ih
    simpa [h₀, h₁, booleanVisible] using ih
  case shrLoan =>
    intro Γ Α v₀ v₁ α β τ τ' h₀ h₁ hl hs ih
    simpa [h₀, h₁, booleanVisible] using ih
  case shrLoanSubsumed =>
    intro Γ Α v₀ v₁ α β τ τ' h₀ h₁ hm hl hs ih
    simpa [h₀, h₁, booleanVisible] using ih
  case box =>
    intro Γ Α v₀ v₁ τ τ' h₀ h₁ hs ih
    simp [h₁, booleanVisible]
  case tuple =>
    intro Γ Α v₀ v₁ τs τs' h₀ h₁ hlen hs ih
    simp [h₁, booleanVisible]
  case bot =>
    intro Γ Α v₀ v₁ τ τ_b h₀ h₁ hf hc ih
    simp [h₁, booleanVisible]
  case mutBorrowDeadRight =>
    intro Γ Α v₀ v₁ α τ_p τ_c h₁ hd hf hc hc' ih
    simp [h₁, booleanVisible]
  case shrBorrowDeadRight =>
    intro Γ Α v₀ v₁ α τ h₁ hd hf hc ih
    simp [h₁, booleanVisible]
  case mutLoanDeadLeft =>
    intro Γ Α v₀ v₁ α τ τ' h₀ h₁ hd hs ih
    simpa [h₀, h₁, booleanVisible] using ih
  case shrLoanDeadLeft =>
    intro Γ Α v₀ v₁ α τ τ' h₀ h₁ hd hs ih
    simpa [h₀, h₁, booleanVisible] using ih
  case mutLoanRight =>
    intro Γ Α v₀ v₁ α τ τ' h₀ h₁ hs hf ih hfih
    simpa [h₀, h₁, booleanVisible] using ih
  case mutLoanSame =>
    intro Γ Α v₀ v₁ α τ τ' h₀ h₁ hs ih
    simpa [h₀, h₁, booleanVisible] using ih
  case shrLoanRight =>
    intro Γ Α v₀ v₁ α τ τ' h₀ h₁ hs ih
    simpa [h₀, h₁, booleanVisible] using ih
  case adt =>
    intro Γ Α v₀ v₁ T T_d αs αs' τs τs' h₀ h₁ hD hlenα hl hlenτ hs ih
    simp [h₁, booleanVisible]
  case cons =>
    intro Γ Α v₀ v₁ T n αs αs' τs τs' υs υs' h₀ h₁ ha hlen hs iha ih
    simp [h₁, booleanVisible]
  case consAdt =>
    intro Γ Α v₀ v₁ T T_d n αs αs' τs τs' υs τf h₀ h₁ hD ha hn hf hlen hs iha ih
    simp [h₁, booleanVisible]
  case adtStruct =>
    intro Γ Α v₀ v₁ T T_d αs αs' τs τs' υs τf h₀ h₁ hD hn ha hf hlen hs iha ih
    simp [h₁, booleanVisible]
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case var => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case lit => intros; trivial
  case mutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case shrLoan => intros; trivial
  case adt => intros; trivial
  case cons => intros; trivial
  case struct => intros; trivial
  case bot => intros; trivial

theorem bottom_bool_not_subtype_bool (D : BC.DeclCtx) (Δ : BC.TyVarCtx)
    (Γ : BC.LftCtx) :
    ¬ BC.Subtype D Δ Γ ∅ (.bot (.lit .bool)) (.lit .bool) :=
  fun h => booleanVisible_of_subtype h trivial

/-- A failed intermediate inference, not a counterexample to CALL simulation:
    WF/live actual types need not satisfy the empty-seed Endable gate. -/
def argument : BC.Value :=
  .box (.mutBorrow none (.lit .bool) (.bot (.lit .bool)))

def value : Value :=
  .box (.deadMutBorrow none (.lit .bool) (.bot (.lit .bool)) none)

theorem argument_wellFormed (D : BC.DeclCtx) (Δ : BC.TyVarCtx) :
    argument.WellFormed D Δ := by
  simp only [argument, BC.Value.WellFormed.box_iff, BC.Value.WellFormed.mutBorrow_iff,
    BC.Value.WellFormed.bot_iff, BC.Value.WellFormed.lit_iff, and_true]
  exact .symm (.bot rfl (.refl rfl))

theorem argument_allLive (Γ : BC.LftCtx) : argument.AllValidLifetimes Γ := by
  simp [argument, BC.Value.AllValidLifetimes, BC.LftLiveOpt]

theorem argument_not_endable (D : BC.DeclCtx) (Δ : BC.TyVarCtx)
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime) :
    ¬ argument.Endable D Δ Γ Alpha := by
  intro h
  simp only [argument, BC.Value.Endable] at h
  exact bottom_bool_not_subtype_bool D Δ (Γ.killSet Alpha) (h.1 .empty)

theorem argument_not_forgettable (D : BC.DeclCtx) (Δ : BC.TyVarCtx)
    (Γ : BC.LftCtx) (Α : BC.LftSet) (inside : Bool) :
    ¬ BC.Forgettable D Δ Γ Α inside argument := by
  intro h
  cases h with
  | box heq hinner =>
      cases heq
      cases hinner with
      | mutBorrow heq hsub hforget =>
          cases heq
          exact bottom_bool_not_subtype_bool D Δ _ hsub
      | _ => simp only [reduceCtorEq] at *
  | _ => simp only [argument, reduceCtorEq] at *

theorem value_wellFormed (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    value.WellFormed D Δ Γ ∅ := by
  simp only [value, Value.WellFormed, BC.Value.WellFormed, and_true]
  exact ⟨.symm (.bot rfl (.refl rfl)), .empty⟩

theorem value_allLive (Γ : BC.LftCtx) : value.AllValidLifetimes Γ := by
  simp [value, Value.AllValidLifetimes, BC.Value.AllValidLifetimes, BC.LftLiveOpt]

theorem value_clean (Γ : BC.LftCtx) : value.noLifetimeFor Γ := by
  simp [value, Value.noLifetimeFor, BC.LftLiveOpt]

theorem value_image : value.toBC = argument := by
  simp [value, argument, Value.toBC]

theorem value_hasType (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    HasType D Δ Γ ∅ value argument :=
  ⟨argument, .box rfl (.deadMutBorrow rfl rfl) rfl, .refl rfl⟩

theorem value_not_endable (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime) :
    ¬ value.Endable D Δ Γ Alpha := by
  simpa only [value, argument, Value.Endable, BC.Value.Endable] using
    argument_not_endable D Δ.toBC Γ Alpha

theorem opaque_endable (D : BC.DeclCtx) (Δ : BC.TyVarCtx)
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime) :
    (BC.Value.var "T").Endable D Δ Γ Alpha := by
  simp [BC.Value.Endable]

theorem subst_not_endable (D : BC.DeclCtx) (Δ : BC.TyVarCtx)
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime) (σ : BC.Subst)
    (hσ : σ.applyTy "T" = argument) :
    ¬ ((BC.Value.var "T").subst σ).Endable D Δ Γ Alpha := by
  simp only [BC.Subst.applyTy] at hσ
  simpa only [BC.Value.subst, hσ] using
    argument_not_endable D Δ Γ Alpha

theorem named_value_not_endable (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime) {Ω : Env} {x : String}
    (hmem : (.named x, value) ∈ Ω.curFrame.bindings) :
    ¬ Endable D Δ Γ Alpha Ω :=
  fun h => value_not_endable D Δ Γ Alpha (h hmem)

private def blockedBorrow (Γ : BC.LftCtx) : Value → Prop
  | .deadMutBorrow α τ_p τ_c _ =>
      BC.LftDead Γ α ∧ booleanVisible τ_p ∧ ¬ booleanVisible τ_c
  | .box v => blockedBorrow Γ v
  | .fakeMutLoan _ v => blockedBorrow Γ v
  | .shrLoan _ _ _ v => blockedBorrow Γ v
  | _ => False

private theorem blockedBorrow_not_forgettable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool} {v : Value}
    (hb : blockedBorrow Γ₀ v) (hf : Forgettable D Δ Γ Α inside v) : False := by
  generalize hn : sizeOf v = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    cases hf with
    | deadMutBorrow heq hf =>
        simp only [heq, blockedBorrow] at hb
        cases hf with
        | mutBorrow heq hs hf =>
            cases heq
            exact hb.2.2 (booleanVisible_of_subtype hs hb.2.1)
        | _ => simp only [reduceCtorEq] at *
    | box heq hf =>
        subst v
        simp only [blockedBorrow] at hb
        apply ih (sizeOf _) ?_ hb hf rfl
        simp only [Value.box.sizeOf_spec] at hn
        omega
    | fakeMutLoan heq hl hf =>
        subst v
        simp only [blockedBorrow] at hb
        apply ih (sizeOf _) ?_ hb hf rfl
        simp only [Value.fakeMutLoan.sizeOf_spec] at hn
        omega
    | shrLoan heq hl hf =>
        subst v
        simp only [blockedBorrow] at hb
        apply ih (sizeOf _) ?_ hb hf rfl
        simp only [Value.shrLoan.sizeOf_spec] at hn
        omega
    | var heq ht hi => simp only [heq, blockedBorrow] at hb
    | lit heq => simp only [heq, blockedBorrow] at hb
    | tuple heq hf => simp only [heq, blockedBorrow] at hb
    | mutBorrow heq ht hs hf => simp only [heq, blockedBorrow] at hb
    | mutLoan heq hf => simp only [heq, blockedBorrow] at hb
    | cyclicMutLoan heq hf => simp only [heq, blockedBorrow] at hb
    | cyclicMutBorrow heq hs hf => simp only [heq, blockedBorrow] at hb
    | virtualMutLoan heq hf hi => simp only [heq, blockedBorrow] at hb
    | shrBorrow heq => simp only [heq, blockedBorrow] at hb
    | deadShrBorrow heq => simp only [heq, blockedBorrow] at hb
    | adt heq hd hc ha ht hl hf hs => simp only [heq, blockedBorrow] at hb
    | bot heq => simp only [heq, blockedBorrow] at hb

private theorem blockedBorrow_subtype {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hs : Subtype D Δ Γ Α Λ v v') :
    blockedBorrow Γ v → blockedBorrow Γ v' := by
  apply Subtype.rec (t := hs)
    (motive_1 := fun _ _ v v' _ => blockedBorrow Γ v → blockedBorrow Γ v')
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intro Α Λ v v' heq hb
    exact heq ▸ hb
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hb
    exact ih₁ (ih₀ hb)
  case mutBorrow => intros; subst_vars; simp only [blockedBorrow] at *
  case cyclicMutBorrow => intros; subst_vars; simp only [blockedBorrow] at *
  case deadMutBorrow =>
    intro Α Λ v v' α β τ_p τ'_p τ_c τ'_c inner h₀ h₁ hl hp hc hb
    simp only [h₀, blockedBorrow] at hb
    simp only [h₁, blockedBorrow]
    exact ⟨hb.1.leDead hl, booleanVisible_of_subtype hp hb.2.1,
      fun hv => hb.2.2 (booleanVisible_of_subtype hc hv)⟩
  case shrBorrow => intros; subst_vars; simp only [blockedBorrow] at *
  case deadShrBorrow => intros; subst_vars; simp only [blockedBorrow] at *
  case mutLoan => intros; subst_vars; simp only [blockedBorrow] at *
  case cyclicMutLoan => intros; subst_vars; simp only [blockedBorrow] at *
  case virtualMutLoan => intros; subst_vars; simp only [blockedBorrow] at *
  case fakeMutLoan =>
    intro Α Λ v v' inner inner' α β h₀ h₁ hl hs ih hb
    subst v v'
    exact ih hb
  case virtualMutLoanDeadLeft => intros; subst_vars; simp only [blockedBorrow] at *
  case fakeMutLoanDeadLeft =>
    intro Α Λ v v' inner α h₀ hl hs ih hb
    subst v
    exact ih hb
  case shrLoan =>
    intro Α Λ v v' inner inner' vis vis' ℓ α β h₀ h₁ hl hv hs ih hb
    subst v v'
    exact ih hb
  case shrLoanDeadLeft =>
    intro Α Λ v v' inner vis ℓ α h₀ hl hs ih hb
    subst v
    exact ih hb
  case box =>
    intro Α Λ v v' inner inner' h₀ h₁ hs ih hb
    subst v v'
    exact ih hb
  case tuple => intros; subst_vars; simp only [blockedBorrow] at *
  case adt => intros; subst_vars; simp only [blockedBorrow] at *
  case bot =>
    intro Α Λ v v' inner inner' τ h₀ h₁ hs hf hc ih ihf hb
    subst v
    exact (blockedBorrow_not_forgettable (ih hb) hf).elim
  case botBotEmpty => intros; subst_vars; simp only [blockedBorrow] at *
  case botBotValue => intros; subst_vars; simp only [blockedBorrow] at *
  case mutBorrowDeadRight =>
    intro Α Λ v v' α τ_p τ_c h₁ hl hf hc ht ihf hb
    exact (blockedBorrow_not_forgettable hb hf).elim
  case shrBorrowDeadRight =>
    intro Α Λ v v' α τ h₁ hl hf ht ihf hb
    exact (blockedBorrow_not_forgettable hb hf).elim
  case virtualMutLoanRight =>
    intro Α Λ v v' inner inner' α τ_f τ_v τs h₀ h₁ hl hs hf ht hst hseq ih ihf hb
    subst v
    exact (blockedBorrow_not_forgettable (ih hb) hf).elim
  case fakeMutLoanRight =>
    intro Α Λ v v' inner inner' α h₀ h₁ hs ih hb
    subst v v'
    exact ih hb
  case shrLoanRight =>
    intro Α Λ v v' inner inner' vis ℓ α h₀ h₁ hΛ hv hc hs ih hb
    subst v v'
    exact ih hb
  case var => intros; trivial
  case lit => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case adt => intros; trivial
  case bot => intros; trivial

private theorem blockedBorrow_not_endable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {v : Value}
    (hb : blockedBorrow Γ v) (he : v.Endable D Δ Γ Alpha) : False := by
  generalize hn : sizeOf v = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    cases v with
    | deadMutBorrow α τ_p τ_c inner =>
        simp only [blockedBorrow] at hb
        simp only [Value.Endable, BC.Value.Endable] at he
        have hd : BC.LftDead (Γ.killSet Alpha) α := by
          classical
          cases hb.1 with
          | empty => exact .empty
          | mem hα =>
              exact .mem (fun hl => hα (Finset.mem_filter.mp hl).1)
        exact hb.2.2 (booleanVisible_of_subtype (he.1 hd) hb.2.1)
    | box w =>
        simp only [blockedBorrow] at hb
        simp only [Value.Endable] at he
        apply ih (sizeOf w) ?_ hb he rfl
        simp only [Value.box.sizeOf_spec] at hn
        omega
    | fakeMutLoan α w =>
        simp only [blockedBorrow] at hb
        simp only [Value.Endable] at he
        apply ih (sizeOf w) ?_ hb he rfl
        simp only [Value.fakeMutLoan.sizeOf_spec] at hn
        omega
    | shrLoan vis ℓ α w =>
        simp only [blockedBorrow] at hb
        simp only [Value.Endable] at he
        apply ih (sizeOf w) ?_ hb he rfl
        simp only [Value.shrLoan.sizeOf_spec] at hn
        omega
    | lit l => simp only [blockedBorrow] at hb
    | var a w => simp only [blockedBorrow] at hb
    | tuple vs => simp only [blockedBorrow] at hb
    | mutBorrow ℓ α₀ α τ_p w => simp only [blockedBorrow] at hb
    | cyclicMutBorrow ℓ α τ_p τ_c w => simp only [blockedBorrow] at hb
    | shrBorrow ℓ P α₀ τ₀ α τ => simp only [blockedBorrow] at hb
    | deadShrBorrow α τ w => simp only [blockedBorrow] at hb
    | mutLoan vis ℓ α₀ α τ_f τs => simp only [blockedBorrow] at hb
    | cyclicMutLoan vis ℓ α τ_f τs => simp only [blockedBorrow] at hb
    | virtualMutLoan α₀ α w τ_f τs => simp only [blockedBorrow] at hb
    | adt T n c αs τs vs => simp only [blockedBorrow] at hb
    | bot w τ => simp only [blockedBorrow] at hb

/-- Ordinary subtyping cannot repair this input's Endable obligation,
    even with arbitrary accumulated loan and shared-loan indices. -/
theorem subtype_value_not_endable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
    (hs : Subtype D Δ Γ Α Λ value v) (Alpha : Finset Lifetime) :
    ¬ v.Endable D Δ Γ Alpha := by
  have hb : blockedBorrow Γ value := ⟨.empty, trivial, not_false⟩
  exact blockedBorrow_not_endable (blockedBorrow_subtype hs hb)

theorem subtype_value_not_forgettable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
    (hs : Subtype D Δ Γ Α Λ value v)
    (Γ' : BC.LftCtx) (Α' : BC.LftSet) (inside : Bool) :
    ¬ Forgettable D Δ Γ' Α' inside v := by
  have hb : blockedBorrow Γ value := ⟨.empty, trivial, not_false⟩
  exact blockedBorrow_not_forgettable (blockedBorrow_subtype hs hb)

/-- The fixed-context obstruction must not be mistaken for closure under
    arbitrary context changes: an unchecked dead annotation can be revived. -/
theorem subtype_then_fresh_endable (D : BC.DeclCtx) (Δ : TyVarCtx) (β : Lifetime) :
    Subtype D Δ BC.LftCtx.empty ∅ ∅ value
      (.box (.deadMutBorrow (some β) (.lit .bool) (.bot (.lit .bool)) none)) ∧
    (Value.box (.deadMutBorrow (some β) (.lit .bool) (.bot (.lit .bool)) none)).Endable
      D Δ (BC.LftCtx.empty.addLive β) ∅ := by
  constructor
  · apply Subtype.box rfl rfl
    apply Subtype.deadMutBorrow rfl rfl
    · exact .deadLe (.mem (by simp [BC.LftCtx.empty]))
    · exact .refl rfl
    · exact .refl rfl
  · simp only [Value.Endable, BC.Value.Endable]
    constructor
    · intro hd
      apply (hd.not_live ?_).elim
      simp [BC.LftLive, BC.LftCtx.killSet, BC.LftCtx.addLive]
    · trivial

end BorrowCheck.LLBCA.Call.EndableInstantiation

end
