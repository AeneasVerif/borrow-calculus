module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
public import BorrowCheck.LLBCA.Proofs.Sim.Core.RvalueNamespace
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FreshBelow
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceArguments
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.ReorgFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrReduction
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrNoHard

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The frozen-induction interface of a call through a function pointer, the
    exact analogue of `CallFrozenInductionStep` for `Eval-CallPtr`. -/
def CallPtrFrozenInductionStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) : Prop :=
  ∀ {n : Nat},
    (∀ m, m < n → SourceBlockAt D Δ Γ₀ m) →
    ∀ {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place} {op : BC.Operand} {ops : List BC.Operand}
      {ν : SymbolId → SymbolId} {protectedSymbols : Finset SymbolId} {Out : Set BC.Outcome},
    Function.Injective ν →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.frozen →
    Γ₀.constraints ⊆ Γ.constraints →
    Env.SimInvariant D Δ Γ [] Ω →
    (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    BC.EvalStmt D Δ.toBC Γ (Ω.toBCWithSymbols ν) (.callPtr p op ops) Out →
    ∃ out, EvalStmt D Δ Γ Ω n (.callPtr p op ops) out ∧
      Outcome.Sim D Δ Out out ∧ Outcome.NamespaceResult ν protectedSymbols Out out ∧
      OutcomeFrame Γ₀ Ω out

/-- Dropping a held function pointer: it owns no loan. -/
theorem Env.SimInvariant.drop_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {f : String} {αs : List (Option Lifetime)} {τs : List BC.Value} {τ_fn : BC.Value}
    (h : Env.SimInvariant D Δ Γ [.fnPtr f αs τs τ_fn] Ω) :
    Env.SimInvariant D Δ Γ [] Ω := by
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc⟩ := h
  refine ⟨⟨?_, hanon, hfrozen⟩, ?_, hacyc.tail_consAnonList⟩
  · simpa [Env.consAnonList] using
      wf_tail_loanFree hwf (by simp [Value.loans])
  · exact Env.ClosedCycles.tail_consAnonList (held := [Value.fnPtr f αs τs τ_fn]) hclosed

/-- The BC image of an environment satisfying the invariant has valid lifetimes. -/
theorem Env.SimInvariant.image_allValid {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hi : Env.SimInvariant D Δ Γ [] Ω) (ν : SymbolId → SymbolId) :
    BC.Env.AllValidLifetimes Γ (Ω.toBCWithSymbols ν) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hmem := Env.mem_bindings_of_mem_curFrame hm
  have hw := hi.core.wellFormedAndLive.bindingsWf (b, v) hmem
  have hl := hi.core.wellFormedAndLive.allLive (b, v) hmem
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact (allValidLifetimes_substSymbols ν Γ v.toBC).mpr
        (toBC_allLive (hw.weak hi.core.wellFormedAndLive.declsWf) hl rfl)

/-- The operand evaluation of `Eval-CallPtr` carries over to `Γ.freshBelow γ`. -/
theorem callPtr_bc_op_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γ : Lifetime} {ν : SymbolId → SymbolId} {Ω : Env} {op : BC.Operand}
    {Ω_r Ω_r' : BC.Env} {τ : BC.Value}
    (hi : Env.SimInvariant D Δ Γ [] Ω)
    (hstart : Ω_r = Ω.toBCWithSymbols ν)
    (hop : BC.EvalOp D Δ.toBC Γ Ω_r op τ Ω_r') :
    BC.EvalOp D Δ.toBC (Γ.freshBelow γ) Ω_r op τ Ω_r' :=
  (BC.EvalOp.freshBelow hop (hstart ▸ Env.SimInvariant.image_allValid hi ν)).1

private theorem BC.Value.substSymbols_eq_fnPtr {ν : SymbolId → SymbolId} {X : BC.Value}
    {τs : List BC.Value} {τ : BC.Value} (h : X.substSymbols ν = .fnPtr τs τ) :
    ∃ τs' τ', X = .fnPtr τs' τ' := by
  cases X with
  | fnPtr τs' τ' => exact ⟨τs', τ', rfl⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
  | box | adt | cons | bot | symbolic | ifThenElse =>
      simp [BC.Value.substSymbols] at h

/-- The LLBCα values whose BC view is a function-pointer type: function pointers
    and hidden loans. -/
private theorem Value.toBC_eq_fnPtr :
    ∀ {v : Value} {τs : List BC.Value} {τ : BC.Value}, v.toBC = .fnPtr τs τ →
      (∃ f αs τs_v τ_fn, v = .fnPtr f αs τs_v τ_fn) ∨
      (∃ ℓ α₀ α τ_f ts, v = .mutLoan false ℓ α₀ α τ_f ts) ∨
      (∃ ℓ Α_c α τ_f ts, v = .cyclicMutLoan false ℓ Α_c α τ_f ts) ∨
      (∃ ℓ α w, v = .shrLoan false ℓ α w) ∨
      (∃ ℓ α₀ α τ_p w β₀ β τ_f ts, v = .resLoan false ℓ α₀ α τ_p w false β₀ β τ_f ts) ∨
      (∃ ℓ Α_c β₀ β τ_f ts w, v = .cyclicResLoan false ℓ Α_c β₀ β τ_f ts w)
  | .fnPtr .., _, _, _ => Or.inl ⟨_, _, _, _, rfl⟩
  | .mutLoan false .., _, _, _ => Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)
  | .cyclicMutLoan false .., _, _, _ => Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))
  | .shrLoan false .., _, _, _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩)))
  | .resLoan false _ _ _ _ _ false .., _, _, _ =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, rfl⟩))))
  | .cyclicResLoan false .., _, _, _ =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, _, rfl⟩))))
  | .lit none _, _, _, h | .lit (some (_, false)) _, _, _, h | .lit (some (_, true)) _, _, _, h
  | .var .., _, _, h | .tuple _, _, _, h | .mutLoan true .., _, _, h | .mutBorrow .., _, _, h
  | .deadMutBorrow .., _, _, h | .cyclicMutLoan true .., _, _, h
  | .cyclicMutBorrow .., _, _, h | .virtualMutLoan .., _, _, h | .fakeMutLoan .., _, _, h
  | .shrLoan true .., _, _, h | .shrBorrow .., _, _, h | .deadShrBorrow .., _, _, h
  | .resBorrow true .., _, _, h | .resBorrow false .., _, _, h
  | .activatedResBorrow .., _, _, h | .cyclicResBorrow .., _, _, h
  | .resLoan true .., _, _, h | .resLoan false _ _ _ _ _ true .., _, _, h
  | .activatedResLoan .., _, _, h | .cyclicResLoan true .., _, _, h | .box _, _, _, h
  | .adt _ _ true .., _, _, h | .adt _ _ false (some _) .., _, _, h
  | .adt _ _ false none .., _, _, h | .bot .., _, _, h
  | .ifThenElse _ true .., _, _, h | .ifThenElse _ false .., _, _, h => by
      simp [Value.toBC] at h

/-- A copy is never a loan. -/
private theorem Copy.not_loan {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (hc : Copy D Δ Γ v v') :
    (∀ vis ℓ α₀ α τ_f ts, v' ≠ .mutLoan vis ℓ α₀ α τ_f ts) ∧
    (∀ vis ℓ Α_c α τ_f ts, v' ≠ .cyclicMutLoan vis ℓ Α_c α τ_f ts) ∧
    (∀ vis ℓ α w, v' ≠ .shrLoan vis ℓ α w) ∧
    (∀ res ℓ α₀ α τ_p w vis β₀ β τ_f ts, v' ≠ .resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f ts) ∧
    (∀ vis ℓ Α_c β₀ β τ_f ts w, v' ≠ .cyclicResLoan vis ℓ Α_c β₀ β τ_f ts w) := by
  induction hc with
  | var _ hv' _ _ => subst hv'; simp
  | lit _ hv' => subst hv'; simp
  | literalValue _ hv' => subst hv'; simp
  | shrBorrow _ hv' => subst hv'; simp
  | tuple _ hv' => subst hv'; simp
  | shrLoan _ _ ih | virtualMutLoanSkip _ _ ih | fakeMutLoanSkip _ _ ih
  | activatedResBorrowSkip _ _ ih | activatedResLoanSkip _ _ ih | botSkip _ _ ih
  | ifThenElseSkip _ _ ih => exact ih
  | symbolicElim _ hv' => subst hv'; simp
  | ifThenElse _ ht => subst ht; simp
  | fnPtr _ hv' => subst hv'; simp

/-- The value of the function-pointer operand is a function pointer: copies
    produce no loan, and a moved value is not a hidden loan (a hidden ML or CRL
    has a dead concrete current lifetime, a hidden SL is not well formed at the
    root, RLs are not moveable, and a cyclic mutable loan lies inside its borrow,
    out of reach of a mutable place, `Place.mutable_no_cycle`). -/
theorem callPtr_operand_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {ν : SymbolId → SymbolId} {Ω Ω₁ : Env} {op : BC.Operand} {v : Value}
    {τs : List BC.Value} {τ_out : BC.Value}
    (heop : EvalOp D Δ Γ Ω op v Ω₁) (hclosed : Ω.ClosedCycles)
    (hwf : v.WellFormed D Δ Γ ∅) (hvalid : v.AllValidLifetimes Γ)
    (hto : v.toBCWithSymbols ν = .fnPtr τs τ_out) :
    ∃ f αs τs_v τ_fn, v = .fnPtr f αs τs_v τ_fn ∧ τ_fn.substSymbols ν = .fnPtr τs τ_out := by
  obtain ⟨τs', τ', hX⟩ := BC.Value.substSymbols_eq_fnPtr hto
  have hcopy : ∀ {v₀ : Value}, Copy D Δ Γ v₀ v → ∃ f αs τs_v τ_fn, v = .fnPtr f αs τs_v τ_fn := by
    intro v₀ hc
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := Copy.not_loan hc
    rcases Value.toBC_eq_fnPtr hX with hfn | ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, _, he⟩ |
      ⟨_, _, _, he⟩ | ⟨_, _, _, _, _, _, _, _, _, he⟩ | ⟨_, _, _, _, _, _, _, he⟩
    · exact hfn
    · exact (h₁ _ _ _ _ _ _ he).elim
    · exact (h₂ _ _ _ _ _ _ he).elim
    · exact (h₃ _ _ _ _ he).elim
    · exact (h₄ _ _ _ _ _ _ _ _ _ _ _ he).elim
    · exact (h₅ _ _ _ _ _ _ _ _ he).elim
  have hfn : ∃ f αs τs_v τ_fn, v = .fnPtr f αs τs_v τ_fn := by
    rcases Value.toBC_eq_fnPtr hX with hfn | ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, _, he⟩ |
      ⟨_, _, _, he⟩ | ⟨_, _, _, _, _, _, _, _, _, he⟩ | ⟨_, _, _, _, _, _, _, he⟩
    · exact hfn
    · subst he
      exact absurd hvalid.2.1 (hwf.2.1 rfl).not_live
    · subst he
      cases heop with
      | move _ hplace _ _ _ =>
          exact absurd (hclosed.cml_has_cycle hplace.read_at_output)
            (hplace.mutable_no_cycle hclosed)
      | copy _ _ hc _ => exact hcopy hc
      | lit _ hv _ | literalValue _ hv _ | tuple _ hv | cons _ hv => cases hv
    · subst he
      rcases hwf.1 rfl with ⟨hd, -⟩ | ⟨_, hmem, -⟩
      · exact absurd hd (by simp)
      · simp at hmem
    · subst he
      cases heop with
      | move _ _ hmov _ _ =>
          cases hmov with
          | lit hv | var hv | tuple hv | adt hv | mutBorrow hv | deadMutBorrow hv
          | cyclicMutBorrow hv | shrBorrow hv | deadShrBorrow hv | resBorrow hv
          | activatedResBorrow hv | cyclicResBorrow hv | activatedResLoan hv | box hv | bot hv
          | fakeMutLoan hv | cyclicMutLoan hv | shrLoan hv | ifThenElse hv | fnPtr hv => cases hv
      | copy _ _ hc _ => exact hcopy hc
      | lit _ hv _ | literalValue _ hv _ | tuple _ hv | cons _ hv => cases hv
    · subst he
      exact absurd hvalid.2.1 (hwf.2.1 rfl).not_live
  obtain ⟨f, αs, τs_v, τ_fn, rfl⟩ := hfn
  exact ⟨f, αs, τs_v, τ_fn, rfl, by simpa [Value.toBCWithSymbols, Value.toBC] using hto⟩

/-- The instantiation equations of `Eval-Call` for `αs[∅ ↦ γ]`, `τs[∅ ↦ γ]`, in the
    form of `Eval-CallPtr`. -/
theorem callPtr_inst_facts {f_d : BC.FunDecl} {σ : BC.Subst} {γ : Lifetime}
    {αs : List (Option Lifetime)} {τs_v : List BC.Value}
    (hlenα : (αs.map γ.substEmpty).length = f_d.lifetimes.length)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α →
      (αs.map γ.substEmpty)[i]? = some (σ.applyLft α))
    (hlenτ : (τs_v.map (BC.Value.substEmpty γ)).length = f_d.typeVars.length)
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a →
      (τs_v.map (BC.Value.substEmpty γ))[j]? = some (σ.applyTy a)) :
    αs.length = f_d.lifetimes.length ∧ τs_v.length = f_d.typeVars.length ∧
    (∀ (i : Nat) α α?, f_d.lifetimes[i]? = some α → αs[i]? = some α? →
      σ.applyLft α = γ.substEmpty α?) ∧
    (∀ (j : Nat) a τ, f_d.typeVars[j]? = some a → τs_v[j]? = some τ →
      σ.applyTy a = BC.Value.substEmpty γ τ) ∧
    f_d.lifetimes.map σ.applyLft = αs.map γ.substEmpty ∧
    f_d.typeVars.map σ.applyTy = τs_v.map (BC.Value.substEmpty γ) := by
  refine ⟨by simpa using hlenα, by simpa using hlenτ, ?_, ?_, ?_, ?_⟩
  · intro i α α? h₁ h₂
    have h := hσlft i α h₁
    rw [List.getElem?_map, h₂] at h
    exact (Option.some.inj h).symm
  · intro j a τ h₁ h₂
    have h := hσty j a h₁
    rw [List.getElem?_map, h₂] at h
    exact (Option.some.inj h).symm
  · apply List.ext_getElem?
    intro i
    rw [List.getElem?_map]
    cases h : f_d.lifetimes[i]? with
    | none =>
        have hi : f_d.lifetimes.length ≤ i := List.getElem?_eq_none_iff.mp h
        exact (List.getElem?_eq_none_iff.mpr (by omega)).symm
    | some α => exact (hσlft i α h).symm
  · apply List.ext_getElem?
    intro j
    rw [List.getElem?_map]
    cases h : f_d.typeVars[j]? with
    | none =>
        have hj : f_d.typeVars.length ≤ j := List.getElem?_eq_none_iff.mp h
        exact (List.getElem?_eq_none_iff.mpr (by omega)).symm
    | some a => exact (hσty j a h).symm

/-- **The BC side of the reduction of `Eval-CallPtr` to `Eval-Call`** (in the
    context `Γ.freshBelow γ`): the arguments evaluated by BC `Eval-CallPtr` in
    `Γ` also evaluate in the extended context, and they are typed against the
    signature instantiated with `∅ ↦ γ`, so BC `Eval-Call` applies to the
    instantiated function. The final BC environment, where the output has the
    instantiated signature's type, widens to the one of `Eval-CallPtr`, where
    it has the visible output type. The `∅ ↦ γ` instantiation of the signature
    comes from `callPtr_substEmpty_signature`; the move and forget clauses come
    from the last (*) condition of the function-pointer well-formedness
    (`callPtr_substEmpty_clauses`). -/
theorem callPtr_bc_reduction {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γ : Lifetime}
    {ν : SymbolId → SymbolId} {Ω Ω₁ : Env} {p : BC.Place} {op : BC.Operand}
    {ops : List BC.Operand}
    {m : Nat} {τ_out τ_dest : BC.Value} {π_dest : BC.Path} {Ω' : BC.Env}
    {τs : List BC.Value} {Ωs : Nat → BC.Env} {υs : Nat → BC.Value}
    {f : String} {αs : List (Option Lifetime)} {τs_v : List BC.Value} {τ_fn : BC.Value}
    (hi : Env.SimInvariant D Δ Γ [] Ω)
    (hwfv : (Value.fnPtr f αs τs_v τ_fn).WellFormed D Δ (Γ.freshBelow γ) ∅)
    (hvalidv : (Value.fnPtr f αs τs_v τ_fn).AllValidLifetimes (Γ.freshBelow γ))
    (hτfn : τ_fn.substSymbols ν = .fnPtr τs τ_out)
    (hstart : Ωs 0 = Ω.toBCWithSymbols ν)
    (hstart₁ : Ω₁.toBCWithSymbols ν = Ωs 1)
    (hop : BC.EvalOp D Δ.toBC Γ (Ωs 0) op (.fnPtr τs τ_out) (Ωs 1))
    (hmτs : m = τs.length) (hcompat : BC.Compat D τ_out τ_dest)
    (hwrite : BC.EnvWrite (Ωs (m + 1)) π_dest τ_out Ω')
    (hcallable : BC.Value.Callable D Δ.toBC Γ (BC.Value.fnPtr τs τ_out))
    (hargs : ∀ k < m, ∀ (τ_k : BC.Value), τs[k]? = some τ_k →
      BC.Subtype D Δ.toBC Γ ∅ (υs k) τ_k)
    (hforget : BC.Forgettable D Δ.toBC Γ ∅ false τ_dest)
    (hacc : BC.EnvAccess Γ (Ωs (m + 1)) p BC.Capa.mut τ_dest π_dest)
    (hmops : m = ops.length)
    (hops : ∀ k < m, ∀ (op_k : BC.Operand), ops[k]? = some op_k →
      BC.EvalOp D Δ.toBC Γ (Ωs (k + 1)) op_k (υs k) (Ωs (k + 2))) :
    ∃ Ω''_bc : BC.Env,
      BC.EvalStmt D Δ.toBC (Γ.freshBelow γ) (Ω₁.toBCWithSymbols ν)
        (statementWithSymbols ν (.call p f (αs.map (BC.Lifetime.substEmpty γ))
          (τs_v.map (BC.Value.substEmpty γ)) ops))
        {.abort, .state .unit (Γ.freshBelow γ) Ω''_bc} ∧
      (∀ f_d, D.HasFunDecl f f_d → ∀ σ : BC.Subst,
        (∀ (i : Nat) α, f_d.lifetimes[i]? = some α →
          (αs.map (BC.Lifetime.substEmpty γ))[i]? = some (σ.applyLft α)) →
        ∀ c ∈ f_d.lifetimeConstraints,
          BC.LftLe (Γ.freshBelow γ) (some (σ.applyLft c.shorter)) (some (σ.applyLft c.longer))) ∧
      ((∀ q ∈ Ω''_bc.bindings, q.2.WellFormed D Δ.toBC) →
        BC.EnvSubtype D Δ.toBC (Γ.freshBelow γ) Ω''_bc Ω') ∧
      BC.Env.AllValidLifetimes Γ Ω' ∧
      (∀ f_d, D.HasFunDecl f f_d →
        (BC.Value.substFunDecl f_d (αs.map (BC.Lifetime.substEmpty γ))
          (τs_v.map (BC.Value.substEmpty γ)) f_d.output).WellFormed D Δ.toBC ∧
        BC.Subtype D Δ.toBC (Γ.freshBelow γ) ∅
          (BC.Value.substFunDecl f_d (αs.map (BC.Lifetime.substEmpty γ))
            (τs_v.map (BC.Value.substEmpty γ)) f_d.output) τ_out) := by
  have hD : D.WellFormed := hi.core.wellFormedAndLive.declsWf
  have hγlive : BC.LftLive (Γ.freshBelow γ) γ := Finset.mem_insert_self _ _
  obtain ⟨f_d, hdecl, hlenα, hlenτ, -, hwτfn, -, -, -, hwτs, hsym, -, -, -, hcl, -⟩ := id hwfv
  have hwf := hD.2 f f_d hdecl
  have hsubγ := callPtr_substEmpty_signature hD hwfv hτfn hcallable hdecl
  obtain ⟨hmoveγ, hforgetγ⟩ := callPtr_substEmpty_clauses hD hwfv hvalidv hdecl
  -- the instantiated arguments
  have hwτsγ : ∀ τ ∈ τs_v.map (BC.Value.substEmpty γ), τ.WellFormed D Δ.toBC := by
    intro τ hτ
    obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
    exact Value.wellFormed_substEmpty hD (hwτs τ₀ h₀)
  have hsymγ : ∀ τ ∈ τs_v.map (BC.Value.substEmpty γ), τ.symbols = ∅ := by
    intro τ hτ
    obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
    rw [BC.Value.substEmpty, BC.Value.symbols_mapOptLifetimes]
    exact hsym τ₀ h₀
  have hwsig := BC.FunDecl.sig_wellFormed hD hdecl
    (αs := (αs.map (BC.Lifetime.substEmpty γ)).map some)
    (by simp only [List.length_map]; exact hlenτ) hwτsγ
  obtain ⟨hlenin, hin, hout⟩ := Subtype.fnPtr_inv hD hsubγ hwsig
  have hleninputs : f_d.inputs.length = τs.length := by simpa only [List.length_map] using hlenin
  -- validity of the BC environments, in `Γ`
  have hvalid0 : BC.Env.AllValidLifetimes Γ (Ωs 0) :=
    hstart ▸ Env.SimInvariant.image_allValid hi ν
  have hop₀ := BC.EvalOp.freshBelow (γ := γ) hop hvalid0
  have hopk : ∀ k < m, ∃ op_k, ops[k]? = some op_k := by
    intro k hk
    exact ⟨ops[k], List.getElem?_eq_getElem (by omega)⟩
  have hvalid : ∀ k ≤ m, BC.Env.AllValidLifetimes Γ (Ωs (k + 1)) := by
    intro k
    induction k with
    | zero => intro _; exact hop₀.2
    | succ k ih =>
        intro hk
        obtain ⟨op_k, hget⟩ := hopk k (by omega)
        exact (BC.EvalOp.freshBelow (γ := γ) (hops k (by omega) op_k hget) (ih (by omega))).2
  -- `τ_out` and the visible parameter types
  have hwfn : (BC.Value.fnPtr τs τ_out).WellFormed D Δ.toBC := by
    rw [← hτfn]
    exact hwτfn.substSymbols ν
  have hvfn : (BC.Value.fnPtr τs τ_out).AllValidLifetimes Γ := Value.Callable.allValid hcallable
  rw [BC.Value.AllValidLifetimes, BC.Values.allValid_iff] at hvfn
  simp only [BC.Value.WellFormed] at hwfn
  -- the BC write of the instantiated output
  set αsγ := αs.map (BC.Lifetime.substEmpty γ) with hαsγ
  set τsγ := τs_v.map (BC.Value.substEmpty γ) with hτsγ
  set τ_outγ := BC.Value.substFunDecl f_d αsγ τsγ f_d.output with hτ_outγ
  obtain ⟨Ω''_bc, hwriteγ⟩ := envWrite_exists τ_outγ hwrite
  have hwoutγ : τ_outγ.WellFormed D Δ.toBC := by
    have h := hwsig
    simp only [BC.FunDecl.sig, BC.Value.WellFormed] at h
    exact h.2
  have hcompatγ : BC.Compat D τ_outγ τ_dest :=
    .trans (BC.Subtype.toCompat hD hout hwoutγ) hcompat
  refine ⟨Ω''_bc, ?_, ?_, ?_, ?_, ?_⟩
  · -- BC `Eval-Call` of the instantiated function in `Γ.freshBelow γ`
    have hstmt : statementWithSymbols ν (.call p f αsγ τsγ ops) = .call p f αsγ τsγ ops := by
      simp only [statementWithSymbols]
      congr 1
      · exact (List.map_congr_left (fun τ hτ =>
          BC.Value.substSymbols_eq_self_of_symbols τ (hsymγ τ hτ))).trans (List.map_id _)
      · exact (List.map_congr_left (fun o _ => operandWithSymbols_eq_self ν o)).trans
          (List.map_id _)
    rw [hstmt]
    have hvτ : ∀ k (hk : k < m), (υs k).AllValidLifetimes Γ ∧ (υs k).WellFormed D Δ.toBC := by
      intro k hk
      obtain ⟨op_k, hget⟩ := hopk k hk
      have hτk : k < τs.length := by omega
      refine ⟨evalOp_value_allValid (hops k hk op_k hget) (hvalid k (by omega)), ?_⟩
      exact ((hargs k hk τs[k] (List.getElem?_eq_getElem hτk)).wellFormed_iff hD).mpr
        (hwfn.1 _ (List.getElem_mem hτk))
    refine .call (f_d := f_d) (m := m) (τ_out := τ_outγ) (τ_dest := τ_dest)
      (π_dest := π_dest) (Ω' := Ω''_bc) (Ωs := fun k => Ωs (k + 1)) (υs := υs)
      rfl hdecl (by simp only [hαsγ, List.length_map]; exact hlenα)
      (by simp only [hτsγ, List.length_map]; exact hlenτ) hmops (hmτs.trans hleninputs.symm) ?_ ?_
      hwτsγ (callPtr_constraints hwfv hvalidv hdecl hwf) hmoveγ hforgetγ ?_ hstart₁.symm
      (fun k hk op_k hget =>
        (BC.EvalOp.freshBelow (γ := γ) (hops k hk op_k hget) (hvalid k (by omega))).1)
      ?_ rfl (BC.EnvAccess.freshBelow (Or.inl rfl) hacc (hvalid m le_rfl))
      (Forgettable.freshBelow hD hforget ((BC.Compat.wellFormed_iff hD hcompat).mp hwfn.2)
        (envAccess_allValid (hvalid m le_rfl) hacc))
      hcompatγ hwriteγ rfl
    · intro α hα
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
      cases a with
      | none => exact hγlive
      | some l => exact hvalidv.1 _ ha
    · intro τ hτ
      obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
      exact Value.allLive_substEmpty hγlive (hvalidv.2.1 τ₀ h₀)
    · rintro j τ_j hget hcj
      obtain ⟨τ₀, h₀, rfl⟩ : ∃ τ₀, τs_v[j]? = some τ₀ ∧ BC.Value.substEmpty γ τ₀ = τ_j := by
        simpa only [hτsγ, List.getElem?_map, Option.map_eq_some_iff] using hget
      exact Value.callable_substEmpty hγlive (hcl j τ₀ h₀ hcj)
    · intro k hk x τ_k hget
      have hτk : k < τs.length := by omega
      have hin_k := hin k (by simpa only [List.length_map] using (show k < f_d.inputs.length by omega))
      have hsubk := Subtype.freshBelow (γ := γ) hD (hargs k hk τs[k] (List.getElem?_eq_getElem hτk))
        (hvτ k hk).2 (hwfn.1 _ (List.getElem_mem hτk)) (hvτ k hk).1 (hvfn.1 _ (List.getElem_mem hτk))
      have hinput : (f_d.inputs.map (fun p => p.2.substDecl f_d.binders (αsγ.map some) τsγ))[k]'(by
            simp only [List.length_map]; omega) = BC.Value.substFunDecl f_d αsγ τsγ τ_k := by
        simp only [List.getElem_map]
        obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hget
        rw [heq]
        rfl
      rw [← hinput]
      exact .transRule hsubk (by simpa only [List.getElem_map] using hin_k)
  · intro f_d' hdecl' σ hσ c hc
    obtain rfl := hdecl.unique hdecl'
    have h := callPtr_constraints hwfv hvalidv hdecl hwf c hc
    have hs : ∀ x ∈ f_d.lifetimes, f_d.lftSubst αsγ x = some (σ.applyLft x) := by
      intro x hx
      unfold BC.FunDecl.lftSubst
      cases hidx : f_d.lifetimes.findIdx? (fun β => decide (β = x)) with
      | none => exact absurd (List.findIdx?_eq_none_iff.mp hidx x hx) (by simp)
      | some i =>
          obtain ⟨hi, hix, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx
          exact hσ i x (List.getElem?_eq_some_iff.mpr ⟨hi, by simpa using hix⟩)
    have hbound := hwf.validLftCtx c hc
    rw [hs _ hbound.1, hs _ hbound.2] at h
    exact h
  · intro hwΩ
    exact envWrite_subtype_congr hD
      (fun Α => BC.Subtype.mono_alpha hout (Finset.empty_subset Α)) hwriteγ hwrite hwΩ
  · exact BC.EnvWrite.allValid hwrite (hvalid m le_rfl) hvfn.2
  · intro f_d' hdecl'
    obtain rfl := hdecl.unique hdecl'
    exact ⟨hwoutγ, hout⟩

private theorem image_bindings_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolId → SymbolId) :
    ∀ q ∈ (Ω.toBCWithSymbols σ).bindings, q.2.WellFormed D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hv := hw.bindingsWf (b, v) (Env.mem_bindings_of_mem_curFrame hm)
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact ((hv.weak hw.declsWf).toBC).substSymbols σ

private theorem envSubtype_substSymbols' {D : BC.DeclCtx}
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : BC.Env}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (hsub : BC.EnvSubtype D Δ Γ Ω Ω') :
    BC.EnvSubtype D Δ Γ (Ω.substSymbols ρ) (Ω'.substSymbols ρ) := by
  unfold BC.EnvSubtype BC.Env.substSymbols at *
  generalize Ω.bindings = ps at *
  generalize Ω'.bindings = qs at *
  induction hsub with
  | nil => exact .nil
  | @cons p q ps qs hp hs ih =>
      exact .cons ⟨hp.1, hp.2.substSymbols_of_compat hD
        (fun hw => hw.compat_substSymbols ρ) (hw p (List.mem_cons_self ..))⟩
        (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp)))

/-- Every BC environment has an ending image. -/
private theorem bcEnv_exists_endLifetimes {D : BC.DeclCtx} (Ξ : BC.LftCtx) (Ω : BC.Env) :
    ∃ Ω', BC.Env.EndLifetimes D Ξ Ω Ω' := by
  cases Ω with
  | mk bs =>
      induction bs with
      | nil => exact ⟨⟨[]⟩, .nil⟩
      | cons p ps ih =>
          obtain ⟨⟨qs⟩, hqs⟩ := ih
          obtain ⟨τ', hτ'⟩ := BC.Value.existsEndLifetimes (D := D) Ξ p.2
          exact ⟨⟨(p.1, τ') :: qs⟩, .cons ⟨rfl, hτ'⟩ hqs⟩

/-- Ending the lifetimes of `Ξ` transports an environment widening whose target
    mentions none of them. -/
private theorem envSubtype_endLifetimes {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ₀ Ξ : BC.LftCtx} (hD : D.WellFormed) (hctx : BC.EndCtx Γ₀ Ξ Ξ)
    {Ω Ω' Ω_e : BC.Env}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (hsub : BC.EnvSubtype D Δ Γ₀ Ω Ω')
    (hend : BC.Env.EndLifetimes D Ξ Ω Ω_e)
    (hnone : ∀ p ∈ Ω'.bindings, p.2.noLifetimeFor Ξ) :
    BC.EnvSubtype D Δ Ξ Ω_e Ω' := by
  unfold BC.EnvSubtype BC.Env.EndLifetimes at *
  generalize Ω.bindings = ps at *
  generalize Ω'.bindings = qs at *
  generalize Ω_e.bindings = rs at *
  induction hsub generalizing rs with
  | nil =>
      cases hend
      exact .nil
  | @cons p q ps qs hp _ ih =>
      cases hend with
      | cons hr hrs =>
          have h := BC.Subtype.endLifetimesCtx_image hD hctx hp.2
            (hw p (List.mem_cons_self ..)) hr.2
            (BC.Value.EndLifetimes.refl_of_noLifetime (hnone q (List.mem_cons_self ..)))
          rw [Finset.image_empty] at h
          exact .cons ⟨hr.1.symm.trans hp.1, h⟩
            (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
              (fun q hq => hnone q (List.mem_cons_of_mem _ hq)) _ hrs)

/-- **The reorganization after `Eval-CallPtr`**: end `γ`, then widen the
    written output to the visible output type at `Γ`. The widening is given on
    the BC image, at `Γ.freshBelow γ`, under an injective symbol map `ν'`; the
    final image is taken under a permutation agreeing with `ν'` on the symbols
    of `S`. Ending `γ` before widening means that the endability premise
    concerns the environment produced by the call itself. -/
theorem callPtr_return {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ : BC.LftCtx} {γ : Lifetime}
    {Ω'' : Env} {ν' : SymbolId → SymbolId} {Ω' : BC.Env} (S : Finset SymbolId)
    (hinj' : Function.Injective ν')
    (hfresh : Γ.fresh γ) (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hi : Env.SimInvariant D Δ (Γ.freshBelow γ) [] Ω'')
    (hwiden : BC.EnvSubtype D Δ.toBC (Γ.freshBelow γ) (Ω''.toBCWithSymbols ν') Ω')
    (hvalid : BC.Env.AllValidLifetimes Γ Ω')
    (hv : ∀ q ∈ Ω''.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hL1 : Env.EndableOrNoHard D Δ Γ Ω'') :
    ∃ Ω_fin, Reorg D Δ (Γ.freshBelow γ) Ω'' Γ Ω_fin ∧ Env.SimInvariant D Δ Γ [] Ω_fin ∧
      (∃ η : Equiv.Perm SymbolId, (∀ s ∈ S, η s = ν' s) ∧ Ω_fin.toBCWithSymbols η = Ω') ∧
      FrameTransport Ω''.outFrames Ω_fin.outFrames ∧
      ∀ q ∈ Ω_fin.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀ := by
  have hD := hi.core.wellFormedAndLive.declsWf
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinj' (Ω''.symbols ∪ S)
  have hinput : Ω''.toBCWithSymbols η = Ω''.toBCWithSymbols ν' :=
    Ω''.toBCWithSymbols_congr_of_symbols (fun s hs => hη s (Finset.mem_union_left _ hs))
  rw [← hinput] at hwiden
  have hwiden₀ := envSubtype_substSymbols' η.symm hD
    (image_bindings_wellFormed hi.core.wellFormedAndLive η) hwiden
  rw [toBCWithSymbols_perm_pullback] at hwiden₀
  have hvalidΓ : BC.Env.AllValidLifetimes Γ (Ω'.substSymbols η.symm) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (allValidLifetimes_substSymbols η.symm Γ q.2).mpr (hvalid q hq)
  have hk := BC.LftCtx.killSet_freshBelow hfresh.1
  obtain ⟨Ω_end, hend⟩ :=
    bcEnv_exists_endLifetimes (D := D) ((Γ.freshBelow γ).killSet {γ}) Ω''.toBC
  obtain ⟨Ω_e, hre, hie, htoe, hve, hfe⟩ :=
    reorganization_endLifetimes_frameTransport_of (Γ₀ := Γ₀) (Γ := Γ.freshBelow γ) hf hi
      (BC.LftCtx.endableLifetimeCtx_freshBelow hfresh.1) (by rw [hk]; exact hL1) hend hv
  have hctx : (Γ.freshBelow γ).endLifetimes {γ} = Γ := hk
  rw [hctx] at hre hie
  have hsubΓ : BC.EnvSubtype D Δ.toBC Γ Ω_e.toBC (Ω'.substSymbols η.symm) := by
    rw [htoe, ← hk]
    refine envSubtype_endLifetimes hD (BC.EndCtx.of_killSet _ _) ?_ hwiden₀ hend ?_
    · simpa only [Env.toBCWithSymbols_id] using
        image_bindings_wellFormed hi.core.wellFormedAndLive id
    · intro q hq
      rw [hk]
      exact BC.Value.AllValidLifetimes.noLifetimeFor (hvalidΓ q hq)
  obtain ⟨bs, -, hs, hiw, hb⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hie hsubΓ hvalidΓ hD
  have hout : (Ω_e.withCurFrame bs).outFrames = Ω_e.outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1)) (Env.afterCurFrame_withCurFrame Ω_e bs)
  have hrw : Reorg D Δ Γ Ω_e Γ (Ω_e.withCurFrame bs) :=
    Reorg.single (.subtype rfl hs hiw.core.wellFormedAndLive.allLive)
  refine ⟨Ω_e.withCurFrame bs, hre.trans hrw, hiw,
    ⟨η, fun s hs => hη s (Finset.mem_union_right _ hs), ?_⟩, ?_,
    envSubtype_preserves_var_frozen hs hve⟩
  · simp only [Env.toBCWithSymbols, hb, env_substSymbols_perm_symm]
  · rw [hout]
    exact hfe

/-- **BC→LLBCα simulation of `Eval-CallPtr`**, reduced to the simulation of
    `Eval-Call`. -/
theorem callPtr_frozen_induction_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hcall : CallFrozenInductionStep D Δ Γ₀) :
    CallPtrFrozenInductionStep D Δ Γ₀ := by
  intro n hLower Γ Ω p op ops ν protectedSymbols Out hinj hty hf hc hi hv hbc
  cases hbc with
  | callPtr he hstart hop hcallable hmops hmτs hops hargs hacc hforget hcompat hwrite hOut =>
      injection he with hp hop' hops'
      subst hp
      subst hop'
      subst hops'
      rename_i m τ_out τ_dest π_dest Ω' τs Ωs υs
      cases n with
      | zero => exact ⟨.outOfFuel, .callPtrOutOfFuel rfl rfl rfl, trivial, trivial, trivial⟩
      | succ n' =>
          obtain ⟨γ, hfresh⟩ := Γ.exists_fresh
          obtain ⟨hpre, hiγ⟩ := reorganization_freshBelow_sim hfresh hi
          have hopγ := callPtr_bc_op_transfer (γ := γ) hi hstart hop
          obtain ⟨Ωl, vl, hl0, hchain, hstages, htypes⟩ :=
            arguments_sim_framed_namespace (Γ := Γ.freshBelow γ) (ops := [op]) (Ωr := Ωs)
              (υr := fun _ => BC.Value.fnPtr τs τ_out)
              hinj hf (fun c hc' => .assum (Finset.mem_union_left _ (hc hc'))) hty hstart
              (by
                intro k hk op' hget
                have hk0 : k = 0 := by simpa using hk
                subst hk0
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
                subst hget
                simpa only [operandWithSymbols_eq_self] using hopγ)
              hiγ hv
          obtain ⟨himg₁, hinv₁, hframes₁, hvars₁⟩ := hstages 1 (by simp)
          have heop := hchain 0 (by simp) op rfl
          simp only [List.range_zero, List.map_nil, List.reverse_nil, Env.consAnonList_nil,
            hl0, zero_add] at heop
          simp only [List.range_one, List.map_cons, List.map_nil, List.reverse_cons,
            List.reverse_nil, List.nil_append] at hinv₁ hvars₁
          have hwfv : (vl 0).WellFormed D Δ (Γ.freshBelow γ) ∅ :=
            held_value_wellFormed hinv₁ (List.mem_singleton_self _)
          have hvalidv : (vl 0).AllValidLifetimes (Γ.freshBelow γ) :=
            hinv₁.core.wellFormedAndLive.allLive (.anon, vl 0)
              (by rw [Env.bindings_consAnonList]; exact List.mem_append_left _ (by simp))
          obtain ⟨f, αs, τs_v, τ_fn, hvl, hτfn⟩ :=
            callPtr_operand_fnPtr heop
              (by simpa only [Env.consAnonList_nil] using hiγ.closedCycles) hwfv hvalidv
              (htypes 0 (by simp))
          rw [hvl] at hwfv hvalidv hinv₁ heop
          have hi₁ := Env.SimInvariant.drop_fnPtr hinv₁
          have hv₁ : ∀ q ∈ (Ωl 1).bindings, ∀ {P name w}, Read q.2 P (.var name w) →
              w.Frozen Γ₀ := by
            intro q hq P name w hr
            apply hvars₁ q _ hr
            rw [Env.bindings_consAnonList]
            exact List.mem_append_right _ hq
          obtain ⟨Ω''_bc, hbcCall, hcons, hwidenFn, hvalΩ', hsig⟩ :=
            callPtr_bc_reduction hi hwfv hvalidv hτfn hstart himg₁ hop hmτs hcompat hwrite
              hcallable hargs hforget hacc hmops hops
          have hτsym : ∀ τ ∈ τs_v.map (BC.Value.substEmpty γ), τ.symbols = ∅ := by
            intro τ hτ
            obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
            rw [BC.Value.substEmpty, BC.Value.symbols_mapOptLifetimes]
            obtain ⟨_, _, _, _, _, _, _, _, _, _, hsym, _⟩ := hwfv
            exact hsym τ₀ h₀
          obtain ⟨out, he_c, ho_c, hn_c, hframe_c, hcaller_c⟩ :=
            hcall hLower (Γ := Γ.freshBelow γ) (protectedSymbols := protectedSymbols) hinj hτsym hty hf
              (fun c hc' => Finset.mem_union_left _ (hc hc')) hi₁ hv₁ hbcCall
          have hγlive : BC.LftLive (Γ.freshBelow γ) γ := Finset.mem_insert_self _ _
          cases he_c with
          | callOutOfFuel hs hn ho => exact absurd hn (by omega)
          | callBodyStop hs hn hdecl hlenα hlenτ hwargs hm hminputs hσlft hσty hstartC hchainC
              htypesC hfreshC hΓ₁ hentry hΩe hbody hstop =>
              injection hs with hp' hf' hα' hτ' hops'
              subst hp' hf' hα' hτ' hops'
              rename_i f_d n'' σ Γ₁ mC Ω_c Ω_e ΩsC υsC
              obtain rfl : n' = n'' := Nat.succ.inj hn
              obtain ⟨hlenαP, hlenτP, hσlftP, hσtyP, hαsEq, hτsEq⟩ :=
                callPtr_inst_facts hlenα hσlft hlenτ hσty
              have hwargsP : ∀ a ∈ f_d.typeVars, BC.Value.WellFormed D Δ.toBC (σ.applyTy a) := by
                intro a ha
                apply hwargs
                rw [← hτsEq]
                exact List.mem_map.mpr ⟨a, ha, rfl⟩
              let ΩsP : Nat → Env := fun k => match k with
                | 0 => Ω
                | k + 1 => ΩsC k
              have heopP : EvalOp D Δ (Γ.freshBelow γ) Ω op (Value.fnPtr f αs τs_v τ_fn) (ΩsP 1) := by
                change EvalOp D Δ (Γ.freshBelow γ) Ω op (Value.fnPtr f αs τs_v τ_fn) (ΩsC 0)
                rw [hstartC]
                exact heop
              have hfreshP : SubstFresh σ f_d (Γ.freshBelow γ) (f_d.lifetimes.map σ.applyLft)
                  (f_d.typeVars.map σ.applyTy) (ΩsP (mC + 1)) := by
                rw [hαsEq, hτsEq]
                exact hfreshC
              have hrule : EvalStmt D Δ Γ Ω (n' + 1) (.callPtr p op ops) out :=
                .callPtrBodyStop (σ := σ) (Ωs := ΩsP) (υs := υsC) (m := mC) (Ω_c := Ω_c)
                  (Ω_e := Ω_e) (γ := γ) rfl rfl hpre heopP hγlive hdecl hm hminputs hlenαP hlenτP
                  hσlftP hσtyP (fun k hk op_k h => hchainC k hk op_k h) htypesC hwargsP
                  (hcons f_d hdecl σ hσlft) hfreshP hΓ₁ hentry hΩe hbody hstop
              refine ⟨out, hrule, ?_, ?_, ?_⟩
              · cases out with
                | outOfFuel => trivial
                | abort =>
                    rw [hOut]
                    exact Set.mem_insert _ _
                | state r Γ' Ω' => simp [Outcome.isAbort, Outcome.isOutOfFuel] at hstop
              · cases out with
                | outOfFuel => trivial
                | abort =>
                    rw [hOut]
                    exact Set.mem_insert _ _
                | state r Γ' Ω' => simp [Outcome.isAbort, Outcome.isOutOfFuel] at hstop
              · cases out with
                | outOfFuel => trivial
                | abort => trivial
                | state r Γ' Ω' => simp [Outcome.isAbort, Outcome.isOutOfFuel] at hstop
          | callBodyReturn hs hn hdecl hlenα hlenτ hwargs hm hminputs hσlft hσty hstartC hchainC
              htypesC hfreshC hΓ₁ hentry hΩe hbody hle hplace hwiden hwriteO hover hmove hforgetF
              hpop hdest hcompatD hforgetD hoverD hwriteD hΩ'' ho =>
              injection hs with hp' hf' hα' hτ' hops'
              subst hp' hf' hα' hτ' hops'
              rename_i f_d n'' σ Γ₁ Γ' Ω'₁ v_o π_o Ω'₂ Ω'₃ Ω'₄ v_out v_dest π_destR Ω'₅ Ωr mC Ω_c
                Ω_e ΩsC υsC
              obtain rfl : n' = n'' := Nat.succ.inj hn
              subst ho
              obtain ⟨hlenαP, hlenτP, hσlftP, hσtyP, hαsEq, hτsEq⟩ :=
                callPtr_inst_facts hlenα hσlft hlenτ hσty
              have hwargsP : ∀ a ∈ f_d.typeVars, BC.Value.WellFormed D Δ.toBC (σ.applyTy a) := by
                intro a ha
                apply hwargs
                rw [← hτsEq]
                exact List.mem_map.mpr ⟨a, ha, rfl⟩
              let ΩsP : Nat → Env := fun k => match k with
                | 0 => Ω
                | k + 1 => ΩsC k
              have heopP : EvalOp D Δ (Γ.freshBelow γ) Ω op (Value.fnPtr f αs τs_v τ_fn) (ΩsP 1) := by
                change EvalOp D Δ (Γ.freshBelow γ) Ω op (Value.fnPtr f αs τs_v τ_fn) (ΩsC 0)
                rw [hstartC]
                exact heop
              have hfreshP : SubstFresh σ f_d (Γ.freshBelow γ) (f_d.lifetimes.map σ.applyLft)
                  (f_d.typeVars.map σ.applyTy) (ΩsP (mC + 1)) := by
                rw [hαsEq, hτsEq]
                exact hfreshC
              obtain ⟨hir, -⟩ := ho_c
              obtain ⟨ν', hinj', hagree', hmem'⟩ := hn_c
              have himgr : Ωr.toBCWithSymbols ν' = Ω''_bc := by
                simpa using hmem'
              have hsubX : BC.EnvSubtype D Δ.toBC (Γ.freshBelow γ) (Ωr.toBCWithSymbols ν') Ω' := by
                rw [himgr]
                exact hwidenFn (himgr ▸ image_bindings_wellFormed hir.core.wellFormedAndLive ν')
              obtain ⟨hframeR, hvarsR⟩ := hframe_c
              obtain ⟨Ω_fin, hpost, hifin, ⟨η, hηagree, himgfin⟩, hframefin, hvarsfin⟩ :=
                callPtr_return protectedSymbols hinj' hfresh hf hir hsubX hvalΩ' hvarsR
                  (by
                    /- every named binding of the caller's frame keeps erased validity at
                       `Γ` (`OutcomeCallerFrame`), except for the written output, which has
                       no hard `γ` (`Value.noHard_of_callable_bound`) -/
                    intro x u' hmem
                    refine Or.inr ?_
                    have hcallerΩ : CallerTransport Ω (Ωl 1) := EvalOp.callerTransport heop
                    have hvalidCaller : ∀ {y : String} {u : Value},
                        (.named y, u) ∈ (Ωl 1).curFrame.bindings →
                          u.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γ := by
                      intro y u hu
                      obtain ⟨u₀, hu₀, ht₀⟩ := hcallerΩ hu
                      apply ht₀ Γ
                      apply Value.AllValidLifetimes.eraseHidden_ecs
                      apply Value.AllValidLifetimes.eraseCyclicSets
                      exact hi.core.wellFormedAndLive.allLive _
                        (by simpa only [Env.consAnonList_nil] using
                          Env.mem_bindings_of_mem_curFrame hu₀)
                    obtain ⟨u, hu, hcase⟩ := hcaller_c hmem
                    rcases hcase with ht | ⟨u_mid, P, w, ht, hPv, hwr⟩
                    · exact ErasedValid.noHardPendingIn (ht Γ (hvalidCaller hu))
                    · refine Value.NoHardPendingIn.write
                        (ErasedValid.noHardPendingIn (ht Γ (hvalidCaller hu))) ?_ hwr
                      have hD : D.WellFormed := hi.core.wellFormedAndLive.declsWf
                      obtain ⟨hwS, hsubS⟩ := hsig f_d hdecl
                      have hcalOut : τ_out.CallableAt D Δ.toBC (BC.LftLiveNonempty Γ) := by
                        simp only [BC.Value.Callable, BC.Value.CallableAt] at hcallable
                        exact hcallable.2
                      obtain ⟨χ, hχ⟩ := hinj.hasLeftInverse
                      have hid : χ ∘ ν = id := funext hχ
                      have hτsγ : (τs_v.map (BC.Value.substEmpty γ)).map (BC.Value.substSymbols ν) =
                          τs_v.map (BC.Value.substEmpty γ) :=
                        (List.map_congr_left (fun τ hτ =>
                          BC.Value.substSymbols_eq_self_of_symbols τ (hτsym τ hτ))).trans
                          (List.map_id _)
                      have heq := hPv.2.2 f_d hdecl
                      rw [hτsγ, Value.toBCWithSymbols] at heq
                      have hsubχ := hsubS.substSymbols_of_compat hD
                        (fun hw => hw.compat_substSymbols χ) hwS
                      rw [← heq, BC.Value.substSymbols_comp, hid, BC.Value.substSymbols_id] at hsubχ
                      exact Value.noHard_of_callable_bound hD hfresh.1 hPv.1 hPv.2.1 hsubχ
                        (callableAt_substSymbols χ τ_out hcalOut))
              have hrule : EvalStmt D Δ Γ Ω (n' + 1) (.callPtr p op ops)
                  (.state .unit Γ Ω_fin) :=
                .callPtrBodyReturn (σ := σ) (Ωs := ΩsP) (υs := υsC) (m := mC) (Ω_c := Ω_c)
                  (Ω_e := Ω_e) (γ := γ) rfl rfl hpre heopP hγlive hdecl hm hminputs hlenαP hlenτP
                  hσlftP hσtyP (fun k hk op_k h => hchainC k hk op_k h) htypesC hwargsP
                  (hcons f_d hdecl σ hσlft) hfreshP hΓ₁ hentry hΩe hbody hle hplace hwiden hwriteO
                  hover hmove hforgetF hpop hdest hcompatD hforgetD hoverD hwriteD hΩ'' hpost rfl
              have hmemOut : BC.Outcome.state .unit Γ (Ω_fin.toBCWithSymbols η) ∈ Out := by
                rw [hOut, himgfin]
                exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
              refine ⟨.state .unit Γ Ω_fin, hrule, ⟨hifin, η, η.injective, hmemOut⟩,
                ⟨η, η.injective, fun s hs => (hηagree s hs).trans (hagree' s hs), hmemOut⟩,
                ⟨?_, hvarsfin⟩⟩
              rw [← hframes₁]
              exact hframeR.trans hframefin
          | abort hs | nop hs | «return» hs | «break» hs | «continue» hs | assign hs | free hs
          | switchBranch hs | switchFallback hs | «match» hs | loopOutOfFuel hs | loopContinue hs
          | loopExit hs | callPtrOutOfFuel hs | callPtrBodyReturn hs | callPtrBodyStop hs
          | switchSymbolic hs => cases hs
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he | free he
  | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he =>
      cases he

end BorrowCheck.LLBCA.Call

end
