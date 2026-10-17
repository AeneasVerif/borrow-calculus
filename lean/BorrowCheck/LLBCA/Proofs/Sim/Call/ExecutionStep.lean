module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.LayoutBoundary
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.ArgumentsFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceArguments
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceReturn
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.EntryFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.OutputFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.ReturnFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Destination
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Normalize
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.InputTyping
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Instantiation

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem instantiateValue_id (σ : BC.Subst) (τ : BC.Value) :
    instantiateValueWithSymbols id σ τ = τ.subst σ := by
  revert σ
  apply BC.Value.rec
    (motive_1 := fun τ => ∀ σ : BC.Subst, instantiateValueWithSymbols id σ τ = τ.subst σ)
    (motive_2 := fun τs => ∀ σ : BC.Subst,
      τs.map (instantiateValueWithSymbols id σ) = τs.map (BC.Value.subst σ))
    (t := τ)
  case lit | bot | symbolic =>
    intros
    simp only [instantiateValueWithSymbols, BC.Value.subst]
  case var =>
    intro a σ
    simpa only [instantiateValueWithSymbols, BC.Value.subst, BC.Subst.applyTy] using
      BC.Value.substSymbols_id (σ.applyTy a)
  case tuple =>
    intro τs ih σ
    simp only [instantiateValueWithSymbols, BC.Value.subst, ih σ]
  case fnPtr =>
    intro n C τs τ ihs ih σ
    simp only [instantiateValueWithSymbols, BC.Value.subst, ihs σ.shift, ih σ.shift]
    rfl
  case mutBorrow =>
    intro α τp τc ihp ihc σ
    simp only [instantiateValueWithSymbols, BC.Value.subst, ihp σ, ihc σ]
    rfl
  case shrBorrow | mutLoan | shrLoan =>
    intro α τ ih σ
    simp only [instantiateValueWithSymbols, BC.Value.subst, ih σ]
    rfl
  case resBorrow =>
    intro α τp β τf ihp ihf σ
    simp only [instantiateValueWithSymbols, BC.Value.subst, ihp σ, ihf σ]
    rfl
  case resLoan =>
    intro α τp τc β τf ihp ihc ihf σ
    simp only [instantiateValueWithSymbols, BC.Value.subst, ihp σ, ihc σ, ihf σ]
    rfl
  case box =>
    intro τ ih σ
    simp only [instantiateValueWithSymbols, BC.Value.subst, ih σ]
  case adt =>
    intro T αs τs ih σ
    simp only [instantiateValueWithSymbols, BC.Value.subst, ih σ]
    rfl
  case cons =>
    intro T c τs υs iht ihv σ
    simp only [instantiateValueWithSymbols, BC.Value.subst, ihv σ]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ σ
    simp only [instantiateValueWithSymbols, BC.Value.subst, ih₀ σ, ih₁ σ]
  case nil => intro σ; rfl
  case cons =>
    intro τ τs ih ihs σ
    simp only [List.map_cons, ih σ, ihs σ]

private theorem lftVar_LC_map_rename {A : List Nat} {f : Lifetime → Lifetime}
    {a : Option BC.LftVar} (ha : BC.LftVar.ClosedIn A a) : BC.LftVar.ClosedIn A (a.map (BC.LftVar.rename f)) := by
  rcases a with _ | ⟨α⟩ | b
  · trivial
  · trivial
  · exact ha


/-- Instantiating with locally closed types preserves `LCv` (closedness outside layout positions). -/
private theorem instantiateValue_LCv (ν : SymbolId → SymbolId) (τ : BC.Value) :
    ∀ (A : List Nat) (σ : BC.Subst), (∀ a, (σ.applyTy a).ClosedIn A) → τ.LCv A →
      (instantiateValueWithSymbols ν σ τ).LCv A := by
  apply BC.Value.rec
    (motive_1 := fun τ => ∀ (A : List Nat) (σ : BC.Subst), (∀ a, (σ.applyTy a).ClosedIn A) →
      τ.LCv A → (instantiateValueWithSymbols ν σ τ).LCv A)
    (motive_2 := fun τs => ∀ (A : List Nat) (σ : BC.Subst), (∀ a, (σ.applyTy a).ClosedIn A) →
      BC.Values.LCv A τs → BC.Values.LCv A (τs.map (instantiateValueWithSymbols ν σ)))
    (t := τ)
  case lit | symbolic =>
    intros
    simp only [instantiateValueWithSymbols, BC.Value.LCv]
  case var =>
    intro a A σ hσ _
    simp only [instantiateValueWithSymbols]
    exact BC.Value.ClosedIn.toLCvIn _ A ((hσ a).substSymbols ν)
  case tuple =>
    intro τs ih A σ hσ h
    simp only [instantiateValueWithSymbols, BC.Value.LCv]
    exact ih A σ hσ h
  case mutBorrow =>
    intro α τp τc ihp ihc A σ hσ h
    simp only [instantiateValueWithSymbols, BC.Value.LCv]
    exact ⟨lftVar_LC_map_rename h.1, ihp A σ hσ h.2.1, ihc A σ hσ h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intro α τ ih A σ hσ h
    simp only [instantiateValueWithSymbols, BC.Value.LCv]
    exact ⟨lftVar_LC_map_rename h.1, ih A σ hσ h.2⟩
  case resBorrow =>
    intro α τp β τf ihp ihf A σ hσ h
    simp only [instantiateValueWithSymbols, BC.Value.LCv]
    exact ⟨lftVar_LC_map_rename h.1, ihp A σ hσ h.2.1,
      lftVar_LC_map_rename h.2.2.1, ihf A σ hσ h.2.2.2⟩
  case resLoan =>
    intro α τp τc β τf ihp ihc ihf A σ hσ h
    simp only [instantiateValueWithSymbols, BC.Value.LCv]
    exact ⟨lftVar_LC_map_rename h.1, ihp A σ hσ h.2.1, ihc A σ hσ h.2.2.1,
      lftVar_LC_map_rename h.2.2.2.1, ihf A σ hσ h.2.2.2.2⟩
  case box =>
    intro τ ih A σ hσ h
    simp only [instantiateValueWithSymbols, BC.Value.LCv]
    exact ih A σ hσ h
  case bot =>
    intros
    simp only [instantiateValueWithSymbols, BC.Value.LCv]
  case adt =>
    intro T αs τs ih A σ hσ h
    simp only [instantiateValueWithSymbols, BC.Value.LCv, List.mem_map]
    refine ⟨?_, ih A σ hσ h.2⟩
    rintro _ ⟨b, hb, rfl⟩
    exact lftVar_LC_map_rename (h.1 b hb)
  case cons =>
    intro T c τs υs _ ihv A σ hσ h
    simp only [instantiateValueWithSymbols, BC.Value.LCv]
    exact ihv A σ hσ h
  case fnPtr =>
    intro n C τs τ ihs ih A σ hσ h
    have hσ' : ∀ a, (σ.shift.applyTy a).ClosedIn (n :: A) := fun a =>
      BC.Value.LC_shiftLft (σ.applyTy a) A 0 n (hσ a)
    simp only [instantiateValueWithSymbols, BC.Value.LCv, List.mem_map]
    refine ⟨?_, ihs (n :: A) σ.shift hσ' h.2.1, ih (n :: A) σ.shift hσ' h.2.2⟩
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨lftVar_LC_map_rename (h.1 c hc).1, lftVar_LC_map_rename (h.1 c hc).2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A σ hσ h
    simp only [instantiateValueWithSymbols, BC.Value.LCv]
    exact ⟨ih₀ A σ hσ h.1, ih₁ A σ hσ h.2⟩
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A σ hσ h
    simp only [List.map_cons, BC.Values.LCv]
    exact ⟨ih A σ hσ h.1, ihs A σ hσ h.2⟩

private theorem instantiateEnv_id (σ : BC.Subst) (Ω : BC.Env) :
    instantiateEnvWithSymbols id σ Ω = substEnv σ Ω := by
  unfold instantiateEnvWithSymbols substEnv
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p.1) (instantiateValue_id σ p.2)

private theorem operandWithSymbols_identity (op : BC.Operand) :
    operandWithSymbols id op = op := by
  apply BC.Operand.rec
    (motive_1 := fun op => operandWithSymbols id op = op)
    (motive_2 := fun ops => ops.map (operandWithSymbols id) = ops)
    (t := op)
  case move | copy | lit => intros; simp only [operandWithSymbols]
  case tuple =>
    intro ops ih
    simp only [operandWithSymbols, ih]
  case cons =>
    intro T c αs τs ops ih
    simp only [operandWithSymbols, ih]
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simp only [List.map_cons, ih, ihs]

private theorem rvalueWithSymbols_identity (rv : BC.Rvalue) :
    rvalueWithSymbols id rv = rv := by
  cases rv with
  | op op | new op | unOp op a | binOp op a b | fnPtr op =>
      simp only [rvalueWithSymbols, operandWithSymbols_identity]
  | mutBorrow | shrBorrow | resBorrow => rfl

mutual
private theorem statementWithSymbols_identity (s : BC.Statement) :
    statementWithSymbols id s = s := by
  cases s with
  | assign p rv => simp only [statementWithSymbols, rvalueWithSymbols_identity]
  | abort | free | «return» | «break» | «continue» | nop => rfl
  | call p f αs τs ops =>
      have htypes : BC.Value.substSymbols id = id := funext BC.Value.substSymbols_id
      have hops : operandWithSymbols id = id := funext operandWithSymbols_identity
      simp only [statementWithSymbols, htypes, hops, List.map_id]
  | callPtr p op ops =>
      have hops : operandWithSymbols id = id := funext operandWithSymbols_identity
      simp only [statementWithSymbols, hops, List.map_id, id_eq]
  | switch p bs fallback =>
      rw [statementWithSymbols, literalBranchesWithSymbols_identity bs,
        fallbackWithSymbols_identity fallback]
  | «match» p bs => rw [statementWithSymbols, constructorBranchesWithSymbols_identity bs]
  | loop b => rw [statementWithSymbols, blockWithSymbols_identity b]
termination_by BC.Statement.rank s
decreasing_by
  all_goals statement_rank_decreasing

private theorem blockWithSymbols_identity (b : BC.Block) :
    blockWithSymbols id b = b := by
  cases b with
  | nil => rfl
  | cons s b =>
      rw [blockWithSymbols, statementWithSymbols_identity s, blockWithSymbols_identity b]
termination_by BC.Statement.blockRank b
decreasing_by
  all_goals statement_rank_decreasing

private theorem literalBranchesWithSymbols_identity (bs : BC.PartialMap BC.Literal.Val BC.Block) :
    literalBranchesWithSymbols id bs = bs := by
  cases bs with
  | mk dom get =>
      rw [literalBranchesWithSymbols]
      congr
      funext k h
      exact blockWithSymbols_identity (get k h)
termination_by BC.Statement.litBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem constructorBranchesWithSymbols_identity (bs : BC.PartialMap Nat BC.Block) :
    constructorBranchesWithSymbols id bs = bs := by
  cases bs with
  | mk dom get =>
      rw [constructorBranchesWithSymbols]
      congr
      funext k h
      exact blockWithSymbols_identity (get k h)
termination_by BC.Statement.ctorBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem fallbackWithSymbols_identity (fallback : Option BC.Block) :
    fallbackWithSymbols id fallback = fallback := by
  cases fallback with
  | none => rfl
  | some b => rw [fallbackWithSymbols, blockWithSymbols_identity b]
termination_by BC.Statement.fallbackRank fallback
decreasing_by statement_rank_decreasing
end

/-- Live lifetimes do not depend on symbol names. -/
private theorem allLiveLifetimes_of_substSymbols (ρ : SymbolId → SymbolId) :
    ∀ (τ : BC.Value) {Γ : BC.LftCtx}, (τ.substSymbols ρ).AllLiveLifetimes Γ →
      τ.AllLiveLifetimes Γ := by
  intro τ
  induction τ using BC.Value.induct_open with
  | lit => intro _ _; exact .lit rfl
  | var => intro _ _; exact .var rfl
  | tuple τs ih =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | tuple he h =>
          injection he with he; subst he
          exact .tuple rfl fun i hi => ih _ (List.getElem_mem (by simpa using hi))
            (by have h' := h i (by simpa using hi); rwa [List.getElem_map] at h')
      | _ => cases ‹_ = _›
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | mutBorrow he hα hp hc =>
          injection he with hα' hp' hc'; subst hα' hp' hc'
          exact .mutBorrow rfl hα (ihp hp) (ihc hc)
      | _ => cases ‹_ = _›
  | shrBorrow α τ ih =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | shrBorrow he hα h =>
          injection he with hα' h'; subst hα' h'
          exact .shrBorrow rfl hα (ih h)
      | _ => cases ‹_ = _›
  | mutLoan α τ ih =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | mutLoan he hα h =>
          injection he with hα' h'; subst hα' h'
          exact .mutLoan rfl hα (ih h)
      | _ => cases ‹_ = _›
  | shrLoan α τ ih =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | shrLoan he hα h =>
          injection he with hα' h'; subst hα' h'
          exact .shrLoan rfl hα (ih h)
      | _ => cases ‹_ = _›
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | resLoan he hα hβ hp hc hf =>
          injection he with hα' hp' hc' hβ' hf'; subst hα' hp' hc' hβ' hf'
          exact .resLoan rfl hα hβ (ihp hp) (ihc hc) (ihf hf)
      | _ => cases ‹_ = _›
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | resBorrow he hα hβ hp hf =>
          injection he with hα' hp' hβ' hf'; subst hα' hp' hβ' hf'
          exact .resBorrow rfl hα hβ (ihp hp) (ihf hf)
      | _ => cases ‹_ = _›
  | box τ ih =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | box he h =>
          injection he with h'; subst h'
          exact .box rfl (ih h)
      | _ => cases ‹_ = _›
  | adt T αs τs ih =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | adt he hα h =>
          injection he with hT hα' hτ; subst hT hα' hτ
          exact .adt rfl hα fun j hj => ih _ (List.getElem_mem (by simpa using hj))
            (by have h' := h j (by simpa using hj); rwa [List.getElem_map] at h')
      | _ => cases ‹_ = _›
  | cons T n τs υs _ ihυ =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | cons he h =>
          injection he with hT hn hτ hυ; subst hT hn hτ hυ
          exact .cons rfl fun k hk => ihυ _ (List.getElem_mem (by simpa using hk))
            (by have h' := h k (by simpa using hk); rwa [List.getElem_map] at h')
      | _ => cases ‹_ = _›
  | bot τ _ => intro _ _; exact .bot rfl
  | fnPtr n C τs τ _ _ ihopen =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | fnPtr he hfr hC hτs hτ =>
          injection he with hn hC' hτs' hτ'; subst hn hC' hτs' hτ'
          rename_i βs
          have hfr' : BC.Fresh n βs (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes) := by
            have h := BC.Value.allLifetimes_substSymbols ρ (BC.Value.fnPtr n C τs τ)
            simp only [BC.Value.substSymbols] at h
            rwa [h] at hfr
          obtain ⟨ihs, ih⟩ := ihopen 0 (βs.map some)
          refine .fnPtr rfl hfr' hC (fun i hi => ?_) (ih ?_)
          · refine ihs _ (List.getElem_mem hi) ?_
            have := hτs i (by simpa using hi)
            simpa only [List.getElem_map, BC.Value.openBody, ← BC.Value.substSymbols_openLft]
              using this
          · simpa only [BC.Value.openBody, ← BC.Value.substSymbols_openLft] using hτ
      | _ => cases ‹_ = _›
  | symbolic => intro _ _; exact .symbolic rfl
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | ifThenElse he h₀ h₁ =>
          injection he with hs h₀' h₁'; subst hs h₀' h₁'
          exact .ifThenElse rfl (ih₀ h₀) (ih₁ h₁)
      | _ => cases ‹_ = _›

/-- Callability does not depend on symbol names. -/
private theorem callableAt_of_substSymbols {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {live : BC.LftCtx → Option BC.Lifetime → Prop} (ρ : SymbolId → SymbolId) :
    ∀ (τ : BC.Value) {Γ : BC.LftCtx}, (τ.substSymbols ρ).CallableAt D Δ (live := live) Γ →
      τ.CallableAt D Δ (live := live) Γ := by
  intro τ
  induction τ using BC.Value.induct_open with
  | lit => intro _ _; exact .lit rfl
  | var a =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | var he hv => injection he with he; subst he; exact .var rfl hv
      | _ => cases ‹_ = _›
  | tuple τs ih =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | tuple he h =>
          injection he with he; subst he
          exact .tuple rfl fun i hi => ih _ (List.getElem_mem (by simpa using hi))
            (by have h' := h i (by simpa using hi); rwa [List.getElem_map] at h')
      | _ => cases ‹_ = _›
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | mutBorrow he hα hp hc =>
          injection he with hα' hp' hc'; subst hα' hp' hc'
          exact .mutBorrow rfl hα (ihp hp) (ihc hc)
      | _ => cases ‹_ = _›
  | shrBorrow α τ ih =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | shrBorrow he hα h =>
          injection he with hα' h'; subst hα' h'
          exact .shrBorrow rfl hα (ih h)
      | _ => cases ‹_ = _›
  | mutLoan => intro Γ h; simp only [BC.Value.substSymbols] at h; cases h <;> cases ‹_ = _›
  | shrLoan => intro Γ h; simp only [BC.Value.substSymbols] at h; cases h <;> cases ‹_ = _›
  | resLoan => intro Γ h; simp only [BC.Value.substSymbols] at h; cases h <;> cases ‹_ = _›
  | resBorrow => intro Γ h; simp only [BC.Value.substSymbols] at h; cases h <;> cases ‹_ = _›
  | box τ ih =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | box he h =>
          injection he with h'; subst h'
          exact .box rfl (ih h)
      | _ => cases ‹_ = _›
  | adt T αs τs ih =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | adt he hT hcal hα h =>
          injection he with hT' hα' hτ; subst hT' hα' hτ
          exact .adt rfl hT hcal hα fun j hj => ih _ (List.getElem_mem (by simpa using hj))
            (by have h' := h j (by simpa using hj); rwa [List.getElem_map] at h')
      | _ => cases ‹_ = _›
  | cons T n τs υs _ ihυ =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | cons he h =>
          injection he with hT hn hτ hυ; subst hT hn hτ hυ
          exact .cons rfl fun k hk => ihυ _ (List.getElem_mem (by simpa using hk))
            (by have h' := h k (by simpa using hk); rwa [List.getElem_map] at h')
      | _ => cases ‹_ = _›
  | bot => intro Γ h; simp only [BC.Value.substSymbols] at h; cases h <;> cases ‹_ = _›
  | fnPtr n C τs τ _ _ ihopen =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | fnPtr he hfr hτs hτ =>
          injection he with hn hC' hτs' hτ'; subst hn hC' hτs' hτ'
          rename_i βs
          have hfr' : BC.Fresh n βs (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes) := by
            have h := BC.Value.allLifetimes_substSymbols ρ (BC.Value.fnPtr n C τs τ)
            simp only [BC.Value.substSymbols] at h
            rwa [h] at hfr
          obtain ⟨ihs, ih⟩ := ihopen 0 (βs.map some)
          refine .fnPtr rfl hfr' (fun i hi => ?_) (ih ?_)
          · refine ihs _ (List.getElem_mem hi) ?_
            have := hτs i (by simpa using hi)
            simpa only [List.getElem_map, BC.Value.openBody, ← BC.Value.substSymbols_openLft]
              using this
          · simpa only [BC.Value.openBody, ← BC.Value.substSymbols_openLft] using hτ
      | _ => cases ‹_ = _›
  | symbolic => intro Γ h; simp only [BC.Value.substSymbols] at h; cases h <;> cases ‹_ = _›
  | ifThenElse => intro Γ h; simp only [BC.Value.substSymbols] at h; cases h <;> cases ‹_ = _›

theorem call_frozen_induction_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed)
    (hbchk : ∀ f f_d, D.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) :
    CallFrozenInductionStep D Δ Γ₀ := by
  /- TODO(closed-world, Addendum 4 A): proof quarantined in session 5 — it relied on
     lemmas that are false for non-closed values (`Subtype/Compat.wellFormedL_iff`,
     `WellFormedL.fnPtr_open`, `openLft_congr`, `LayoutEquivalent.subtypeRecV` over
     `LCv`, …), now restated over closed values. Thread `Closed` (instead of `LCv []`
     or nothing) into this statement's callers and restore the proof (git history:
     commit ee33eda2). -/
  sorry

end BorrowCheck.LLBCA.Call
