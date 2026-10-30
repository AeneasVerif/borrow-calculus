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

theorem call_frozen_induction_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed)
    (hbchk : D.BorrowChecks) :
    CallFrozenInductionStep D Δ Γ₀ := by
  intro n hLower Γ Ω p f αs τs ops ν protectedSymbols Out hinj hτsym hty hf hc hi hsat hv hbc
  cases n with
  | zero =>
      exact ⟨.outOfFuel, .callOutOfFuel rfl rfl rfl, trivial, trivial, trivial, trivial⟩
  | succ n =>
      have hopid : operandWithSymbols ν = id := funext (operandWithSymbols_eq_self ν)
      simp only [statementWithSymbols, hopid, List.map_id] at hbc
      cases hbc with
      | call he hdecl hlenα hlenτ hmops hminputs hαs hτs hwargs hconstraints
          hmove hforget hstart hops hargs hout hacc hdrop hcompat hwrite hOut =>
          injection he with hp hf' hα ht' hop
          subst hp
          subst hf'
          subst hα
          subst ht'
          subst hop
          rename_i f_d m τ_out τ_dest π_dest Ω' Ωs υs
          -- The BC premises hold in `toBC(Γ)`; the LLBCα call rules read them in `Γ`.
          have hαsΓ : ∀ α ∈ αs, BC.LftLive Γ α :=
            fun α hα => LftCtx.live_of_toBC_live (hαs α hα)
          have hτsΓ : ∀ τ ∈ τs.map (BC.Value.substSymbols ν), BC.Value.AllLiveLifetimes Γ τ :=
            fun τ hτ => (hτs τ hτ).mono (fun _ h => LftCtx.live_of_toBC_live h)
          have hsteps : ∀ k < ops.length, ∀ op, ops[k]? = some op →
              BC.EvalOp D Δ.toBC Γ.toBC (Ωs k) (operandWithSymbols ν op) (υs k) (Ωs (k + 1)) := by
            simpa only [hmops, operandWithSymbols_eq_self] using hops
          obtain ⟨Ωls, values, hlstart, hchain, hstages, htypes⟩ :=
            arguments_sim_framed_namespace hinj hf
              (fun c hc' => .assum (Finset.mem_filter.mp (hc hc')).1)
              hty hstart hsteps hi hv hsat
          have hwf := hD.2 f f_d hdecl
          have hlenτraw : τs.length = f_d.typeVars.length := by
            simpa only [List.length_map] using hlenτ
          have hwargsRaw : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC := by
            intro τ hτ
            exact wellFormed_of_namespace hinj
              (hwargs _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩))
          obtain ⟨σ, hσlft, hσty, hfresh, hfallback⟩ :=
            exists_freshSubst_with_type_fallback f_d Γ αs τs (Ωls ops.length)
              hwf.1 hwf.2.1 hlenα hlenτraw
          obtain ⟨hresidual, hargInv, hargFrame, hargVars, -⟩ :=
            hstages ops.length (Nat.le_refl _)
          have hwvalues (k : Nat) (hk : k < ops.length) :
              (values k).WellFormed D Δ Γ ∅ := by
            apply held_value_wellFormed hargInv
            exact List.mem_reverse.mpr
              (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
          have hinputPlainCaller : ∀ k < ops.length, ∀ x τ,
              f_d.inputs[k]? = some (x, τ) →
                BC.Subtype D Δ.toBC Γ ∅ (values k).toBC (τ.subst σ) := by
            intro k hk x τ hget
            have hmem : (x, τ) ∈ f_d.inputs := List.mem_of_getElem? hget
            have hwτ : τ.WellFormed D f_d.tyVarCtx := by
              obtain ⟨_, _, _, _, _, _, _, _, _, hwdecl, _⟩ := hwf
              apply hwdecl
              exact List.mem_append_left _ (List.mem_map.mpr
                ⟨(x, τ), List.mem_append_left _ hmem, rfl⟩)
            have hsτ : τ.symbols = ∅ := by
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hsymbols, _⟩ := hwf
              exact hsymbols _ (List.mem_append_left _
                (List.mem_map.mpr ⟨(x, τ), hmem, rfl⟩))
            rw [subst_eq_substFunDecl_of_signature hwf hσlft hσty
              (List.mem_append_left _ (List.mem_map.mpr ⟨(x, τ), hmem, rfl⟩))]
            apply subtype_of_namespace_layout hD hinj (hwvalues k hk)
              (substFunDecl_wellFormed hD hlenτraw hwargsRaw hwτ)
              (substFunDecl_substSymbols_layout ν hD hlenτraw.symm hwargsRaw hwτ hsτ).symm
            -- `hargs` read in `Γ`: the argument is the result of a BC operand evaluated in
            -- `toBC(Γ)` from a valid environment, and the instantiated input type has its
            -- lifetimes valid in `toBC(Γ)`; neither mentions a hidden lifetime.
            have hmemIn : τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output] :=
              List.mem_append_left _ (List.mem_map.mpr ⟨(x, τ), hmem, rfl⟩)
            have hTvalid : (τ.substFunDecl f_d αs
                (τs.map (BC.Value.substSymbols ν))).AllValidLifetimes Γ.toBC := by
              have h1 := signature_subst_allValid hwf hσlft hσty hαs
                (fun τ' hτ' => (allLiveLifetimes_of_substSymbols ν τ'
                  (hτs _ (List.mem_map.mpr ⟨τ', hτ', rfl⟩))).allValid)
                (fun τ' hτ' => (hwargsRaw τ' hτ').closed) hmemIn
              rw [subst_eq_substFunDecl_of_signature hwf hσlft hσty hmemIn] at h1
              exact (BC.Value.LayoutEquivalent.allValid_iff
                (substFunDecl_substSymbols_layout ν hD hlenτraw.symm hwargsRaw hwτ hsτ)
                Γ.toBC).mp ((allValidLifetimes_substSymbols ν Γ.toBC _).mpr h1)
            obtain ⟨himg_k, hinv_k, -, -, -⟩ := hstages k (Nat.le_of_lt hk)
            have hυvalid : (υs k).AllValidLifetimes Γ.toBC := by
              have hΩk := hinv_k.image_allValid_toBC_held ν
              rw [himg_k] at hΩk
              exact Call.evalOp_value_allValid
                (hsteps k hk ops[k] (List.getElem?_eq_getElem hk)) hΩk
            have hcv := ((hwvalues k hk).weak hD).toBC_closed
            have hcs := BC.Value.ClosedIn.substSymbols ν hcv
            have hsub := hargs k (by simpa only [hmops] using hk) x τ hget
            rw [← htypes k hk] at hυvalid hsub
            exact LftCtx.subtype_of_toBC hD (LftCtx.not_hidden_of_toBC_allValid hυvalid)
              (LftCtx.not_hidden_of_toBC_allValid hTvalid)
              ((hwvalues k hk).toBC.substSymbols hcv.toLCv ν) hcs
              ((hsub.closed_iff hD).mp hcs) hsub
          have hinputTypesCaller : ∀ k < ops.length, ∀ x τ,
              f_d.inputs[k]? = some (x, τ) →
                HasType D Δ Γ ∅ (values k) (τ.subst σ) :=
            fun k hk x τ hget => .of_subtype (hinputPlainCaller k hk x τ hget)
          have hlargsLive : ∀ τ ∈ τs, τ.AllLiveLifetimes Γ := by
            intro τ hτ
            exact allLiveLifetimes_of_substSymbols ν τ
              (hτsΓ _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩))
          have hlargsLiveBC : ∀ τ ∈ τs, τ.AllLiveLifetimes Γ.toBC := by
            intro τ hτ
            exact allLiveLifetimes_of_substSymbols ν τ
              (hτs _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩))
          have hlargsRaw : ∀ τ ∈ τs, τ.AllValidLifetimes Γ :=
            fun τ hτ => (hlargsLive τ hτ).allValid
          have hlargsRawBC : ∀ τ ∈ τs, τ.AllValidLifetimes Γ.toBC :=
            fun τ hτ => (hlargsLiveBC τ hτ).allValid
          have heargsRaw : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ.toBC :=
            BC.Values.AllLiveLifetimes.endable hwargsRaw hlargsLiveBC
          have hmoveRaw : ∀ j τ, τs[j]? = some τ → f_d.moveClause j = true →
              τ.isMoveable D Δ.toBC := by
            intro j τ hget hclause
            apply (BC.Value.isMoveable_substSymbols τ ν).mp
            exact hmove j _ (by rw [List.getElem?_map, hget]; rfl) hclause
          have hforgetRaw : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
              BC.Forgettable D Δ.toBC Γ.toBC ∅ false τ := by
            intro j τ hget hclause
            apply forgettable_of_namespace hD hinj (hwargsRaw τ (List.mem_of_getElem? hget))
            exact hforget j _ (by rw [List.getElem?_map, hget]; rfl) hclause
          have hleninputs : ops.length = f_d.inputs.length := hmops.symm.trans hminputs
          have hcontext := callee_context_morphism (Γ := Γ.toBC) hwf hσlft hconstraints
            (fun β hβ hl => (hfresh.2 β hβ).1 (LftCtx.live_of_toBC_live hl))
          have hcontextEq := callee_liftContext_equiv hwf hσlft hαs hcontext
          have hdeclared := declared_types_subst_wellFormed hD hwf hlenτraw hσty hwargsRaw
          have hentrySource : Env.SimInvariant D Δ Γ
              ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length) := by
            simpa only [hleninputs] using hargInv
          have hentryVars : ∀ b ∈ (Env.consAnonList
              ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)).bindings,
              ∀ {P name w}, Read b.2 P (.var name w) →
                w.Frozen (payloadBase Γ₀ Γ.hidden) := by
            simpa only [hleninputs] using hargVars
          have hargsFree : ∀ k < f_d.inputs.length, ∀ x ∈ (values k).toBC.lifetimes,
              x ∉ Γ.hidden := by
            intro k hk' x hx
            have hk : k < ops.length := by omega
            obtain ⟨himg_k, hinv_k, -, -, -⟩ := hstages k (Nat.le_of_lt hk)
            have hυvalid : (υs k).AllValidLifetimes Γ.toBC := by
              have hΩk := hinv_k.image_allValid_toBC_held ν
              rw [himg_k] at hΩk
              exact Call.evalOp_value_allValid
                (hsteps k hk ops[k] (List.getElem?_eq_getElem hk)) hΩk
            rw [← htypes k hk] at hυvalid
            exact LftCtx.not_hidden_of_toBC_allValid hυvalid x (by
              rw [Value.toBCWithSymbols, BC.Value.lifetimes_substSymbols]
              exact hx)
          have hentry := callee_entry (f_d := f_d) (σ := σ) hentrySource hdeclared hargsFree
          have hinputDeclared : ∀ k < f_d.inputs.length, ∀ x τ,
              f_d.inputs[k]? = some (x, τ) →
                BC.Subtype D Δ.toBC Γ.freeze ∅ (values k).toBC (τ.subst σ) := by
            intro k hk x τ hget
            have hk' : k < ops.length := by omega
            exact BC.SubtypeM.mono
              (show BC.Ctx.Le Γ Γ.freeze from ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩)
              (hinputPlainCaller k hk' x τ hget)
          have hsignatureLive : ∀ τ ∈ f_d.inputs.map Prod.snd,
              (τ.subst σ).AllValidLifetimes Γ.freeze := by
            intro τ hτ
            exact BC.Value.AllValidLifetimes.monoLive
              (Γ := Γ) (Γ' := Γ.freeze) (fun _ hα => hα)
              (signature_subst_allValid hwf hσlft hσty hαsΓ hlargsRaw
                (fun τ hτ => (hwargsRaw τ hτ).closed) (List.mem_append_left _ hτ))
          obtain ⟨Ω_c, Ω_e, hentrySubtype, hentryFrame, hi_e, hb_e, hf_e, hv_e⟩ :=
            declared_entry_framed hentry (callee_entry_held_var_frozen hentryVars)
              hinputDeclared hsignatureLive (fun τ hτ =>
                LftCtx.not_hidden_of_toBC_allValid (Γ := Γ)
                  (signature_subst_allValid hwf hσlft hσty hαs hlargsRawBC
                    (fun τ hτ => (hwargsRaw τ hτ).closed) (List.mem_append_left _ hτ)))
          have hentryImage : Ω_e.toBC = substEnv σ f_d.env :=
            hb_e.trans (declaredEnv_eq_substEnv f_d σ)
          have hΓ₀ : Γ₀.frozen ⊆ Γ.toBC.live := fun α hα =>
            Finset.mem_sdiff.mpr ⟨Γ.frozenLive (hf hα), fun hh => by
              have hm := Finset.mem_inter.mpr ⟨hh, hf hα⟩
              rw [Γ.hiddenFrozen] at hm
              exact Finset.notMem_empty _ hm⟩
          have hcBC : Γ₀.constraints ⊆ Γ.toBC.constraints := hc
          have hfreshBC : SubstFresh σ f_d (.ofBC Γ.toBC) αs τs (Ωls ops.length) :=
            ⟨hfresh.1, fun β hβ => ⟨fun hl => (hfresh.2 β hβ).1 (LftCtx.live_of_toBC_live hl),
              (hfresh.2 β hβ).2⟩⟩
          have htransport := callee_sourceTransport hD hwf hlenτraw.symm hσlft hσty hfallback
            hfreshBC (fun _ _ x _ hx => hαs x hx) hwargsRaw hτsym hlargsLiveBC heargsRaw hmoveRaw hforgetRaw hΓ₀
          have hsig : ∀ α ∈ f_d.lifetimes,
              α ∈ (f_d.lftCtx hwf.validLftCtx).frozen :=
            fun α hα => List.mem_toFinset.mpr hα
          obtain ⟨Γc, hΓc, hcle, hcge, hi_lift⟩ : ∃ Γc : LftCtx,
              Γc.toBC = liftContext Γ.toBC (f_d.lftCtx hwf.validLftCtx) σ.applyLft ∧
              Γ.freeze.Le Γc ∧ Γc.Le Γ.freeze ∧ Env.SimInvariant D Δ Γc [] Ω_e := by
            -- `Reorg-Equiv` read back in LLBCα at `freeze(Γ)`: `hcontextEq` relates
            -- `toBC(freeze(Γ)) = freeze(toBC(Γ))` and the lifted context.
            obtain ⟨Γc, hΓc, hcle, hcge, hi_lift⟩ := hi_e.equiv_of_toBC
              (by rw [LftCtx.toBC_freeze]; exact hcontextEq.1)
              (by rw [LftCtx.toBC_freeze]; exact hcontextEq.2)
            exact ⟨Γc, hΓc, hcle, hcge, hi_lift⟩
          have hsaved : HFrameTransport Γ.hidden Γc.hidden (Ωls ops.length) Ω_e.outFrames := by
            rw [hf_e]
            exact HFrameTransport.of_plain (FrameTransport.refl _) hcle.2.subset
          obtain ⟨Out_b, hbodyBC, hbodyOut⟩ := hbchk f f_d hdecl hwf
          have hprepared := htransport.entry ν Ω_e protectedSymbols
          have himported : sourceCallerSymbols f_d σ (Ωls ops.length) ⊆
              sourceEntryImportedSymbols f_d σ (Ωls ops.length) Ω_e protectedSymbols := by
            intro symbol hs
            exact Finset.mem_union_left _ (Finset.mem_union_left _ hs)
          have hentryPrepared : Ω_e.toBCWithSymbols ν =
              instantiateEnvWithSymbols ν σ f_d.env := by
            rw [Env.toBCWithSymbols, hentryImage, callee_env_namespace hwf]
          have hbodyFixed : blockWithSymbols ν f_d.body = f_d.body := by
            apply checking_block_fixed
            intro s hs
            have he := callee_source_symbols_empty hwf
            have hm : s ∈ blockSymbols f_d.body ∪ f_d.output.symbols :=
              Finset.mem_union_left _ hs
            rw [he] at hm
            exact (Finset.notMem_empty s hm).elim
          have hbodyPrepared : BC.EvalBlock D f_d.tyVarCtx
              (f_d.lftCtx hwf.validLftCtx) f_d.env (blockWithSymbols ν f_d.body) Out_b := by
            rw [hbodyFixed]
            exact hbodyBC
          obtain ⟨o_b, hbodyLift, hbodyResult⟩ :=
            hLower n (Nat.lt_succ_self _) hinj hinj
              (fun _ _ => rfl) himported Finset.subset_union_left
              (callee_source_symbols_empty hwf) hprepared
              htransport hty hΓ₀ hcBC hsig
              (fun p hp => (funDecl_env_wellFormed hwf p hp).toV)
              (BC.FunDecl.env_allValid hwf hwf.validLftCtx) hi_lift hΓc hentryPrepared
              (payloads_frozen_hidden_mono hcle.2.subset hv_e) hsaved hbodyPrepared
          have hprefix : Reorg D Δ Γ.freeze Ω_e Γc Ω_e :=
            Reorg.single (.equiv hcle hcge rfl)
          have hbodyExec := hbodyLift.reorg_prefix hprefix
          cases o_b with
          | outOfFuel =>
              exact ⟨.outOfFuel,
                .callBodyStop (σ := σ) (Ωs := Ωls) (υs := values) (m := ops.length)
                  (Ω_c := Ω_c) (Ω_e := Ω_e)
                  rfl rfl hdecl hlenα hlenτraw hwargsRaw rfl hleninputs
                  hσlft hσty hlstart hchain hinputTypesCaller hfresh rfl
                  hentrySubtype hentryFrame hbodyExec
                  (Or.inr (by simp only [Outcome.isOutOfFuel])), trivial, trivial, trivial, trivial⟩
          | abort =>
              exact ⟨.abort,
                .callBodyStop (σ := σ) (Ωs := Ωls) (υs := values) (m := ops.length)
                  (Ω_c := Ω_c) (Ω_e := Ω_e)
                  rfl rfl hdecl hlenα hlenτraw hwargsRaw rfl hleninputs
                  hσlft hσty hlstart hchain hinputTypesCaller hfresh rfl
                  hentrySubtype hentryFrame hbodyExec
                  (Or.inl (by simp only [Outcome.isAbort])), trivial, trivial, trivial, trivial⟩
          | state r Γ_b Ω_b =>
              classical
              obtain ⟨ρ, hρ, hsim_b, hnamespace_b, hf_b, hv_b⟩ := hbodyResult
              have hi_b := hsim_b.1
              obtain ⟨ν_b, hinj_b, hagree_b, hsource_b⟩ := hnamespace_b
              obtain ⟨Ξ_b, Ω_s, hmem_b, hcontext_b, hlayout_b, hsig_b, hw_s, hprepared_b, -⟩ :=
                SourceOutcomeWithSymbols.preimage hsource_b
              obtain ⟨Ξ, Ω', he, hbottoms, houtput, hle⟩ := hbodyOut _ hmem_b
              cases he
              obtain ⟨τ_s, hlookup_s, hsub_s⟩ := houtput
              have hwτ_s := lookupVar_wellFormed hw_s hlookup_s
              have houtputSymbols : f_d.output.symbols = ∅ := by
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hsymbols, _⟩ := hwf
                exact hsymbols _ (List.mem_append_right _ (List.mem_singleton_self _))
              have houtputFixed : f_d.output.substSymbols ρ = f_d.output := by
                calc
                  f_d.output.substSymbols ρ = f_d.output.substSymbols id :=
                    BC.Value.substSymbols_congr _ (by simp [houtputSymbols])
                  _ = f_d.output := BC.Value.substSymbols_id _
              have hwout_s : f_d.output.WellFormed D f_d.tyVarCtx := by
                obtain ⟨_, _, _, _, _, _, _, _, _, hwty, _⟩ := hwf
                exact hwty _ (List.mem_append_right _ (List.mem_singleton_self _))
              have hsub_ρ := hsub_s.substSymbols_of_compatRec hD
                (fun hw hl => hw.compat_substSymbols hl ρ) hwτ_s.toL hwτ_s.1
                (BC.Value.WellFormed.closed _ hwout_s)
              rw [houtputFixed] at hsub_ρ
              have houtputNS : instantiateValueWithSymbols ν σ f_d.output =
                  (f_d.output.subst σ).substSymbols ν :=
                instantiate_source_value_namespace σ ν ν (fun _ _ => rfl)
                  f_d.output hwout_s.toL houtputSymbols
              have hsub_inst : BC.Subtype D Δ.toBC Γ_b.toBC ∅
                  (instantiateValueWithSymbols ν σ (τ_s.substSymbols ρ))
                  ((f_d.output.subst σ).substSymbols ν) := by
                rw [hcontext_b, ← houtputNS]
                exact callee_subtype_namespace ν hinj hD hwf hlenτraw hσlft hσty hfreshBC
                  (fun α ha => Ξ_b.frozenLive (hsig_b α ha))
                  hwargsRaw hlargsRawBC hforgetRaw
                  (hwτ_s.substSymbols ρ) hwout_s hsub_ρ
              have hlookup_inst :
                  (instantiateEnvWithSymbols ν σ (Ω_s.substSymbols ρ)).lookupVar BC.outVar =
                    some (instantiateValueWithSymbols ν σ (τ_s.substSymbols ρ)) := by
                rw [instantiate_lookupVar, lookupVar_substSymbols, hlookup_s]
                rfl
              obtain ⟨τ_actual, hlookup_actual, hlayout_out⟩ :=
                layout_lookupVar hlayout_b hlookup_inst
              have hw_actual := lookupVar_wellFormed
                (actual_source_wellFormed hi_b ν_b) hlookup_actual
              have hσLC : ∀ a, (σ.applyTy a).ClosedIn [] := by
                intro a
                by_cases ha : a ∈ f_d.typeVars
                · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ha
                  exact BC.Value.WellFormed.closed _
                    (hwargsRaw _ (List.mem_of_getElem? (hσty j a hj)))
                · rw [hfallback a ha]
                  simp [BC.Value.ClosedIn]
              have hsub_actual : BC.Subtype D Δ.toBC Γ_b.toBC ∅ τ_actual
                  ((f_d.output.subst σ).substSymbols ν) :=
                .trans (hlayout_out.symm.subtypeV hD Δ.toBC Γ_b.toBC ∅
                  (callee_instantiate_wellFormedV ν hinj hD hwf hlenτraw hσty hwargsRaw
                    (hwτ_s.substSymbols ρ))
                  hw_actual).2 hsub_inst
              have hsupport : (f_d.output.subst σ).symbols ⊆
                  sourceEntryImportedSymbols f_d σ (Ωls ops.length) Ω_e protectedSymbols ∪
                    (blockSymbols f_d.body ∪ f_d.output.symbols) := by
                intro symbol hs
                exact Finset.mem_union_left _
                  (himported (declared_subst_symbols (Ωls ops.length) hfallback houtputSymbols hs))
              obtain ⟨τ_raw, hlookup_raw, hsub_raw⟩ :=
                return_bound_pullback_namespace hD hi_b hinj_b hagree_b hsupport
                  (BC.Value.WellFormed.closed _
                    (callee_wellFormed_subst hD hwf.2.1 hlenτraw hσty hwargsRaw
                hwout_s))
                  hlookup_actual hsub_actual
              obtain ⟨χ, hχ⟩ := hinj.hasLeftInverse
              have hid : χ ∘ ν = id := funext hχ
              have hdecl_out : f_d.output.subst σ = f_d.output.substFunDecl f_d αs τs :=
                subst_eq_substFunDecl_of_signature hwf hσlft hσty
                  (List.mem_append_right _ (List.mem_singleton_self _))
              have houtputLayout : BC.Value.LayoutEquivalent D
                  ((f_d.output.subst σ).substSymbols ν) τ_out := by
                rw [hdecl_out, hout]
                exact substFunDecl_substSymbols_layout ν hD hlenτraw.symm hwargsRaw
                  hwout_s houtputSymbols
              have hrawLayout := houtputLayout.substSymbols χ
              simp only [BC.Value.substSymbols_comp, hid, BC.Value.substSymbols_id] at hrawLayout
              have hwraw := callee_wellFormed_subst hD hwf.2.1 hlenτraw hσty hwargsRaw
                hwout_s
              have hwdesired := layout_wellFormed hD hrawLayout hwraw.toL
                (BC.Value.WellFormed.closed _ hwraw)
              have hsub_desired : BC.Subtype D Δ.toBC Γ_b.toBC ∅ τ_raw (τ_out.substSymbols χ) :=
                .trans hsub_raw (hrawLayout.subtypeRecCS hD .regular Δ.toBC Γ_b.toBC ∅
                  (BC.Value.WellFormed.closed _ hwraw)
                  ((hrawLayout.closed_iff hD).mp (BC.Value.WellFormed.closed _ hwraw)) hwraw.toL
                  hwdesired).1
              have hvalid_out : (f_d.output.subst σ).AllValidLifetimes Γ_b.toBC := by
                rw [hcontext_b]
                exact BC.Value.AllValidLifetimes.monoLive
                  (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inl ha))
                  (signature_subst_allValid hwf hσlft hσty hαs hlargsRawBC
                    (fun τ hτ => (hwargsRaw τ hτ).closed)
                    (List.mem_append_right _ (List.mem_singleton_self _)))
              have hmove_out : (f_d.output.subst σ).isMoveable D Δ.toBC := by
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmove_s, _⟩ := hwf
                exact callee_moveable_subst hσty hmoveRaw hmove_s
              have hvalid_desired := (hrawLayout.allValidLifetimes Γ_b.toBC).mp hvalid_out
              have hmove_desired := (hrawLayout.isMoveable Δ.toBC).mp hmove_out
              have hvalid_desiredΓ : (τ_out.substSymbols χ).AllValidLifetimes Γ_b :=
                hvalid_desired.mono (fun _ h => LftCtx.live_of_toBC_live h)
              have hsub_desiredΓ : BC.Subtype D Δ.toBC Γ_b ∅ τ_raw (τ_out.substSymbols χ) := by
                -- `hsub_desired` read in `Γ_b`: `τ_raw` is the BC image of the named binding
                -- `@out` (no hidden lifetime by `hidden_wf` of `hi_b`) and the target has its
                -- lifetimes valid in `toBC(Γ_b)` (`hvalid_desired`).
                have hrawFree : ∀ x ∈ τ_raw.lifetimes, x ∉ Γ_b.hidden := by
                  intro x hx hh
                  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hlookup_raw
                  obtain ⟨⟨b, v⟩, hm, hb⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hq)
                  cases b with
                  | anon => simp at hb
                  | named y =>
                      simp only [Option.some.injEq] at hb
                      subst hb
                      have h3 := hi_b.hiddenWf.2.2.1 y v
                        (mem_consAnonList_of_mem (Env.mem_bindings_of_mem_curFrame hm))
                      rw [← hqe] at hx
                      exact (Finset.eq_empty_iff_forall_notMem.mp h3) x
                        (Finset.mem_inter.mpr ⟨hx, hh⟩)
                have hcout : (τ_out.substSymbols χ).Closed :=
                  (hrawLayout.closed_iff hD).mp (BC.Value.WellFormed.closed _ hwraw)
                have hcraw : τ_raw.Closed := (hsub_desired.closed_iff hD).mpr hcout
                exact LftCtx.subtype_of_toBC hD hrawFree
                  (LftCtx.not_hidden_of_toBC_allValid hvalid_desired)
                  ((hsub_desired.wellFormedL_iff hD hcraw).mpr hwdesired) hcraw hcout hsub_desired
              obtain ⟨i_o, j_o, old_out, v_out, Ω_w, Ω_r,
                hget_out, hplace_out, hwiden_out, htype_out, hwrite_out,
                hmove_out_rt, hi_r, himage_r, hframes_r, hv_r, hi_w, hlook_w, hΩ_r⟩ :=
                widen_move_named_root_framed hi_b hv_b hlookup_raw hsub_desiredΓ
                  hvalid_desiredΓ (LftCtx.not_hidden_of_toBC_allValid hvalid_desired)
                  hmove_desired
              have htype_m : v_out.unghost.toBC = τ_out.substSymbols χ :=
                (Value.toBC_unghost v_out).trans htype_out
              have hreturned : v_out.unghost.toBCWithSymbols ν = τ_out := by
                rw [Value.toBCWithSymbols, htype_m]
                exact namespace_image_of_layout hχ houtputLayout
              have hbottoms_raw : ∀ x τ, (x, τ) ∈ f_d.inputs ++ f_d.locals →
                  ∃ τ', Ω_b.toBC.lookupVar x = some (.bot τ') := by
                intro x τ hmem
                obtain ⟨τ', hl⟩ := hbottoms x τ hmem
                exact return_bottom_lookup_namespace hlayout_b hl
              obtain ⟨hd_r, hi_pop, hpop_image, hpop_values, hpop_scope⟩ :=
                return_frame_cleanup_held hwf hentrySubtype hbodyExec hwrite_out
                  hmove_out_rt hi_r hbottoms_raw hget_out himage_r
              have hover_frame : ∀ bv ∈ Ω_w.curFrame.bindings, Overwritable Ω_w bv.2 :=
                hi_w.curFrame_overwritable_of_move hlook_w
                  (Moveable.of_unghost hmove_out_rt.moveable_of_move)
                  (by rw [← hΩ_r]; exact hd_r)
              have hle_b : Γ_b.toBC.Le Γ.toBC.freeze := by
                rw [hcontext_b]
                have hlift := liftContext_le hσlft hfreshBC
                  (fun α ha => (f_d.lftCtx hwf.validLftCtx).frozenLive (hsig α ha)) hle
                exact ⟨fun α ha => hcontextEq.2.1 α (hlift.1 α ha),
                  fun α ha => hcontextEq.2.2.1 α (hlift.2.1 α ha),
                  fun α β hab => hcontextEq.2.2.2 α β (hlift.2.2 α β hab)⟩
              have hle_bR : Γ_b.toBC.Le Γ.freeze.toBC := hle_b
              have hfr_b : Γ.toBC.live ⊆ Γ_b.frozen := by
                intro α hα
                have h : α ∈ Γ_b.toBC.frozen := by
                  rw [hcontext_b]
                  exact Finset.mem_union_left _ hα
                exact h
              have hcon_b : ∀ c ∈ Γ.toBC.constraints,
                  BC.LftLe Γ_b.toBC (some c.shorter) (some c.longer) := by
                rw [hcontext_b]
                exact fun c hc => liftContext_caller_constraint hc
              have hframe_r : HFrameTransport Γ.hidden Γ_b.hidden (Ωls ops.length)
                  Ω_r.outFrames := by
                rw [hframes_r]
                exact hsaved.trans hf_b
              obtain ⟨Γ_r, hΓ_r, hΓ_rBC, hi_return, hreturn_image, hreturn_frame, hv_return⟩ :=
                restore_call_return_withHidden hle_b hfr_b hcon_b hf
                  hi.core.wellFormedAndLive.tyVarsWf
                  hv_r hframe_r hargInv.core.outerFrozen hi_r hd_r
              have hcaller_image : Ω_r.popFrame.toBCWithSymbols ν = Ωs m := by
                rw [Env.toBCWithSymbols, hreturn_image]
                simpa only [Env.toBCWithSymbols, hmops] using hresidual
              have hacc_return : BC.EnvAccess Γ_r.toBC (Ω_r.popFrame.toBCWithSymbols ν)
                  p .mut τ_dest π_dest := by
                rw [hcaller_image, hΓ_rBC]
                exact hacc
              have hdrop_return : BC.Forgettable D Δ.toBC Γ_r.toBC ∅ false τ_dest := by
                rw [hΓ_rBC]
                exact hdrop
              have hwrite_return : BC.EnvWrite (Ω_r.popFrame.toBCWithSymbols ν)
                  π_dest τ_out Ω' := by
                rw [hcaller_image]
                exact hwrite
              have hmoved : v_out.unghost.toBC.isMoveable D Δ.toBC := by
                rw [htype_m]
                exact hmove_desired
              have hvh_out : v_out.unghost.toBC.lifetimes ∩ Γ_r.hidden = ∅ := by
                apply Finset.eq_empty_of_forall_notMem
                intro a ha
                obtain ⟨hl, hh⟩ := Finset.mem_inter.mp ha
                rw [htype_m] at hl
                rw [hΓ_r.2.2.2] at hh
                exact LftCtx.not_hidden_of_toBC_live
                  (BC.Value.lifetimes_allLive hvalid_desired a hl) hh
              obtain ⟨v_dest, π_runtime, Ω_dest, hplace_dest, hforget_dest,
                hcompat_dest, hwrite_dest, hi_final, himage_final, hframes_final, hv_final⟩ :=
                store_held_result_namespace hinj hi_return hv_return hreturned hvh_out hmoved
                  hacc_return hdrop_return hcompat hwrite_return
              have hover_dest := hi_return.overwritable_held_place hplace_dest hforget_dest
              have hmember : BC.Outcome.state .unit Γ_r.toBC
                  ((Ω_dest.pushAnon v_dest).toBCWithSymbols ν) ∈ Out := by
                rw [himage_final, hOut, hΓ_rBC]
                exact Set.mem_singleton _
              refine ⟨.state .unit Γ_r (Ω_dest.pushAnon v_dest),
                .callBodyReturn (σ := σ) (Ωs := Ωls) (υs := values) (m := ops.length)
                  (Ω_c := Ω_c) (Ω_e := Ω_e)
                  rfl rfl hdecl hlenα hlenτraw hwargsRaw rfl hleninputs hσlft hσty hlstart
                  hchain hinputTypesCaller hfresh rfl hentrySubtype hentryFrame hbodyExec
                  hle_bR hplace_out hwiden_out hwrite_out hover_frame hmove_out_rt hd_r rfl hΓ_r
                  hplace_dest hcompat_dest hforget_dest hover_dest hwrite_dest rfl rfl,
                ⟨hi_final, ν, hinj, hmember⟩,
                ⟨ν, hinj, fun _ _ => rfl, hmember⟩, ⟨?_, hv_final⟩, ?_⟩
              · rw [hframes_final]
                simpa only [hargFrame] using hreturn_frame
              · have hargsCaller : CallerTransport Ω (Ωls ops.length) := by
                  rw [← hlstart]
                  exact CallerTransport.of_chain (fun k hk =>
                    EvalOp.callerTransport (hchain k hk ops[k] (List.getElem?_eq_getElem hk)))
                have hout_mem : (BC.Binder.anon, v_out.unghost) ∈
                    (Env.consAnonList [v_out.unghost] Ω_r.popFrame).bindings := by
                  rw [Env.bindings_consAnonList]
                  exact List.mem_append_left _ (by simp)
                have hPv : CallOutputValue D Δ Γ ν f αs τs v_out.unghost := by
                  refine ⟨Γ_r, hΓ_rBC, held_value_wellFormed hi_return (List.mem_singleton_self _),
                    hi_return.core.wellFormedAndLive.allLive _ hout_mem, ?_⟩
                  intro f_d' hdecl'
                  obtain rfl := hdecl.unique hdecl'
                  rw [hreturned, hout]
                intro x u' hmem
                exact OutcomeCallerFrame.of_return_mem hargsCaller
                  (hframe_r.trans (HFrameTransport.of_plain (FrameTransport.refl _)
                    hΓ_r.2.2.2.symm.subset)) hwrite_dest hPv hmem
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | free he | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he
      | callPtr he =>
          cases he

end BorrowCheck.LLBCA.Call
