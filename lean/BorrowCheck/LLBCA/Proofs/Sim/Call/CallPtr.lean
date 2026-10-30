module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
public import BorrowCheck.LLBCA.Proofs.Sim.Core.RvalueNamespace
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FreshBelow
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Saturate
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceArguments
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.ReorgFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrReduction
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.LLBCA.Proofs.Sim.Call.FieldLive
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.BC.Proofs.ReplaceDeadLifetimes
public import BorrowCheck.BC.Proofs.StrongEnd.TrivEq
public import BorrowCheck.BC.Proofs.HR.CallPtrInst

@[expose] public section

namespace BorrowCheck.LLBCA.Call


/-- The frozen-induction interface of a call through a function pointer, the
    exact analogue of `CallFrozenInductionStep` for `Eval-CallPtr`. -/
def CallPtrFrozenInductionStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) : Prop :=
  ∀ {n : Nat},
    (∀ m, m < n → SourceBlockAt D Δ Γ₀ m) →
    ∀ {Γ : LftCtx} {Ω : Env} {p : BC.Place} {op : BC.Operand}
      {αs : List Lifetime} {ops : List BC.Operand} {ν : SymbolId → SymbolId}
      {protectedSymbols : Finset SymbolId} {Out : Set BC.Outcome},
    Function.Injective ν →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.frozen →
    Γ₀.constraints ⊆ Γ.toBC.constraints →
    Env.SimInvariant D Δ Γ [] Ω → HiddenSaturated Γ Ω →
    (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden)) →
    BC.EvalStmt D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) (.callPtr p op αs ops) Out →
    ∃ out, EvalStmt D Δ Γ Ω n (.callPtr p op αs ops) out ∧
      Outcome.Sim D Δ Out out ∧ Outcome.NamespaceResult ν protectedSymbols Out out ∧
      OutcomeFrame Γ₀ Γ.hidden Ω out

/-- A function pointer reads only itself. -/
private theorem Read.fnPtr_eq {f : String} {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    {P : PathElems} {w : Value} (h : Read (.fnPtr f τs τ_fn τ_fn_0) P w) :
    w = .fnPtr f τs τ_fn τ_fn_0 := by
  cases h with
  | base _ he => exact he
  | var he0 _ _ => simp at he0
  | derefBox he0 _ _ => simp at he0
  | derefMutBorrow he0 _ _ => simp at he0
  | cyclicMutBorrow he0 _ _ => simp at he0
  | virtualMutLoan he0 _ _ => simp at he0
  | fakeMutLoan he0 _ _ => simp at he0
  | bot he0 _ _ => simp at he0
  | shrLoan he0 _ _ => simp at he0
  | fieldTuple he0 _ _ _ => simp at he0
  | fieldAdt he0 _ _ _ => simp at he0
  | resLoan he0 | activatedResLoan he0 | activatedResBorrow he0 | cyclicResLoan he0 => cases he0
  | ifThenElse he0 | ghost he0 => cases he0

/-- Dropping a held function pointer: it owns no loan. -/
theorem Env.SimInvariant.drop_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {f : String} {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : Env.SimInvariant D Δ Γ [.fnPtr f τs τ_fn τ_fn_0] Ω) :
    Env.SimInvariant D Δ Γ [] Ω := by
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc, hhwf, hhcv, hcsc, hshc⟩ := h
  refine ⟨⟨?_, hanon, hfrozen⟩, ?_, hacyc.tail_consAnonList, ?_, ?_, ?_, ?_⟩
  · simpa [Env.consAnonList] using
      wf_tail_loanFree hwf (by simp [Value.loans])
  · exact Env.ClosedCycles.tail_consAnonList (held := [Value.fnPtr f τs τ_fn τ_fn_0]) hclosed
  · exact HiddenWf.of_consAnon (by simpa [Env.consAnonList] using hhwf)
  · exact HiddenConstraintsValid.of_consAnon (v := .fnPtr f τs τ_fn τ_fn_0)
      (fun _ _ _ _ _ hr => by cases Read.fnPtr_eq hr)
      (fun _ _ _ _ _ _ _ _ _ hr => by cases Read.fnPtr_eq hr)
      (fun _ _ _ _ _ _ _ _ _ hr => by cases Read.fnPtr_eq hr)
      (fun _ _ hr hh => by rw [Read.fnPtr_eq hr] at hh; exact hh)
      (by simpa [Env.consAnonList] using hhcv)
  · exact CyclicSetsCovered.of_consAnon (v := .fnPtr f τs τ_fn τ_fn_0)
      (fun _ _ hr hc => by rw [Read.fnPtr_eq hr] at hc; exact hc)
      (by simpa [Env.consAnonList] using hcsc)
  · exact ShcClosed.of_consAnon (v := .fnPtr f τs τ_fn τ_fn_0)
      (by simpa [Env.consAnonList] using hshc)

/-- The BC image of an environment satisfying the invariant has valid lifetimes. -/
theorem Env.SimInvariant.image_allValid {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
    {γ : Lifetime} {op : BC.Operand} {Ω_r Ω_r' : BC.Env} {τ : BC.Value}
    (hvalid : BC.Env.AllValidLifetimes Γ Ω_r)
    (hop : BC.EvalOp D Δ.toBC Γ Ω_r op τ Ω_r') :
    BC.EvalOp D Δ.toBC (Γ.freshBelow γ) Ω_r op τ Ω_r' :=
  (BC.EvalOp.freshBelow hop hvalid).1

private theorem BC.Value.substSymbols_eq_fnPtr {ν : SymbolId → SymbolId} {X : BC.Value}
    {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ : BC.Value}
    (h : X.substSymbols ν = .fnPtr n C τs τ) :
    ∃ n' C' τs' τ', X = .fnPtr n' C' τs' τ' := by
  cases X with
  | fnPtr n' C' τs' τ' => exact ⟨n', C', τs', τ', rfl⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
  | box | adt | cons | bot | symbolic | ifThenElse =>
      simp [BC.Value.substSymbols] at h

/-- The LLBCα values whose BC view is a function-pointer type: function pointers,
    hidden loans and ghost holders. -/
private theorem Value.toBC_eq_fnPtr :
    ∀ {v : Value} {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value}
      {τ : BC.Value}, v.toBC = .fnPtr n C τs τ →
      (∃ f τs_v τ_fn τ_fn_0, v = .fnPtr f τs_v τ_fn τ_fn_0) ∨
      (∃ ℓ α₀ α τ_f ts, v = .mutLoan false ℓ α₀ α τ_f ts) ∨
      (∃ ℓ Α_c α τ_f ts, v = .cyclicMutLoan false ℓ Α_c α τ_f ts) ∨
      (∃ ℓ α w, v = .shrLoan false ℓ α w) ∨
      (∃ ℓ α₀ α τ_p w β₀ β τ_f ts, v = .resLoan false ℓ α₀ α τ_p w false β₀ β τ_f ts) ∨
      (∃ ℓ Α_c β₀ β τ_f ts w, v = .cyclicResLoan false ℓ Α_c β₀ β τ_f ts w) ∨
      (∃ w ηs, v = .ghost w ηs)
  | .fnPtr .., _, _, _, _, _ => Or.inl ⟨_, _, _, _, rfl⟩
  | .mutLoan false .., _, _, _, _, _ => Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)
  | .cyclicMutLoan false .., _, _, _, _, _ => Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))
  | .shrLoan false .., _, _, _, _, _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩)))
  | .resLoan false _ _ _ _ _ false .., _, _, _, _, _ =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, rfl⟩))))
  | .cyclicResLoan false .., _, _, _, _, _ =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, rfl⟩)))))
  | .ghost .., _, _, _, _, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))))
  | .lit none _, _, _, _, _, h | .lit (some (_, false)) _, _, _, _, _, h | .lit (some (_, true)) _, _, _, _, _, h
  | .var .., _, _, _, _, h | .tuple _, _, _, _, _, h | .mutLoan true .., _, _, _, _, h | .mutBorrow .., _, _, _, _, h
  | .deadMutBorrow .., _, _, _, _, h | .cyclicMutLoan true .., _, _, _, _, h
  | .cyclicMutBorrow .., _, _, _, _, h | .virtualMutLoan .., _, _, _, _, h | .fakeMutLoan .., _, _, _, _, h
  | .shrLoan true .., _, _, _, _, h | .shrBorrow .., _, _, _, _, h | .deadShrBorrow .., _, _, _, _, h
  | .resBorrow true .., _, _, _, _, h | .resBorrow false .., _, _, _, _, h
  | .activatedResBorrow .., _, _, _, _, h | .cyclicResBorrow .., _, _, _, _, h
  | .resLoan true .., _, _, _, _, h | .resLoan false _ _ _ _ _ true .., _, _, _, _, h
  | .activatedResLoan .., _, _, _, _, h | .cyclicResLoan true .., _, _, _, _, h | .box _, _, _, _, _, h
  | .adt _ _ true .., _, _, _, _, h | .adt _ _ false (some _) .., _, _, _, _, h
  | .adt _ _ false none .., _, _, _, _, h | .bot .., _, _, _, _, h
  | .ifThenElse _ true .., _, _, _, _, h | .ifThenElse _ false .., _, _, _, _, h => by
      simp [Value.toBC] at h

/-- A copy is never a loan. -/
private theorem Copy.not_loan {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
  | ghost _ hv' _ _ => subst hv'; simp

/-- A copy whose BC image is a function-pointer type is, under its ghost holders, a function
    pointer (copies produce no loan). -/
private theorem Copy.unghost_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {y v : Value}
    (hc : Copy D Δ Γ y v) :
    ∀ {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ : BC.Value},
      v.toBC = .fnPtr n C τs τ → ∃ f τs_v τ_fn τ_fn_0, v.unghost = .fnPtr f τs_v τ_fn τ_fn_0 := by
  induction hc with
  | fnPtr _ hv' =>
      intro n C τs τ h
      subst hv'
      exact ⟨_, _, _, _, rfl⟩
  | ghost _ hv' _ ih =>
      intro n C τs τ h
      subst hv'
      obtain ⟨f, τs_v, τ_fn, τ_fn_0, hu⟩ := ih (by simpa only [Value.toBC] using h)
      exact ⟨f, τs_v, τ_fn, τ_fn_0, by
        rw [Value.unghost_ghost_of_scalar (by rw [hu]; exact trivial), hu]⟩
  | shrLoan _ _ ih | virtualMutLoanSkip _ _ ih | fakeMutLoanSkip _ _ ih
  | activatedResBorrowSkip _ _ ih | activatedResLoanSkip _ _ ih | botSkip _ _ ih
  | ifThenElseSkip _ _ ih => exact ih
  | var _ hv' | lit _ hv' | literalValue _ hv' | shrBorrow _ hv' | tuple _ hv'
  | symbolicElim _ hv' | ifThenElse _ hv' =>
      intro n C τs τ h
      subst hv'
      rcases Value.toBC_eq_fnPtr h with ⟨_, _, _, _, ⟨⟩⟩ | ⟨_, _, _, _, _, ⟨⟩⟩ |
        ⟨_, _, _, _, _, ⟨⟩⟩ | ⟨_, _, _, ⟨⟩⟩ | ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩ |
        ⟨_, _, _, _, _, _, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩

/-- A moveable value read at a `cycle`-free path whose BC image is a function-pointer type is,
    under its ghost holders, a function pointer: a hidden ML or CRL has a dead concrete current
    lifetime, a hidden SL is not well formed at the root, RLs are not moveable, and a cyclic
    mutable loan lies inside its borrow. -/
private theorem read_fnPtr_unghost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hclosed : Ω.ClosedCycles) :
    ∀ (x : Value) (π : Path), EnvRead Ω π x → PathElem.cycle ∉ π.projs →
      x.WellFormed D Δ Γ ∅ → x.AllValidLifetimes Γ → Moveable D Δ Ω x →
      ∀ {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ : BC.Value},
        x.toBC = .fnPtr n C τs τ → ∃ f τs_v τ_fn τ_fn_0, x.unghost = .fnPtr f τs_v τ_fn τ_fn_0
  | x, π, hr, hnc, hwf, hvalid, hmov, n, C, τs, τ, hX => by
      rcases Value.toBC_eq_fnPtr hX with ⟨f, τs_v, τ_fn, τ_fn_0, rfl⟩ | ⟨_, _, _, _, _, he⟩ |
        ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, _, _, _, _, _, _, he⟩ |
        ⟨_, _, _, _, _, _, _, he⟩ | ⟨w, ηs, he⟩
      · exact ⟨f, τs_v, τ_fn, τ_fn_0, rfl⟩
      · subst he
        exact absurd hvalid.2.1 (hwf.2.1 rfl).not_live
      · subst he
        exact (hclosed.cyclicMutLoan_absurd hnc hr).elim
      · subst he
        rcases hwf.1 rfl with ⟨hd, -⟩ | ⟨_, hmem, -⟩
        · exact absurd hd (by simp)
        · simp at hmem
      · subst he
        cases hmov with
        | lit hv | var hv | tuple hv | adt hv | mutBorrow hv | deadMutBorrow hv
        | cyclicMutBorrow hv | shrBorrow hv | deadShrBorrow hv | resBorrow hv
        | activatedResBorrow hv | cyclicResBorrow hv | activatedResLoan hv | box hv | bot hv
        | fakeMutLoan hv | cyclicMutLoan hv | shrLoan hv | ifThenElse hv | fnPtr hv
        | ghost hv => cases hv
      · subst he
        exact absurd hvalid.2.1 (hwf.2.1 rfl).not_live
      · subst he
        have hmov' : Moveable D Δ Ω w := by
          cases hmov with
          | ghost hv hm =>
              cases hv
              exact hm
          | lit hv | var hv | tuple hv | adt hv | mutBorrow hv | deadMutBorrow hv
          | cyclicMutBorrow hv | shrBorrow hv | deadShrBorrow hv | resBorrow hv
          | activatedResBorrow hv | cyclicResBorrow hv | activatedResLoan hv | box hv | bot hv
          | fakeMutLoan hv | cyclicMutLoan hv | shrLoan hv | ifThenElse hv | fnPtr hv => cases hv
        obtain ⟨π_pos, Q⟩ := π
        obtain ⟨f, τs_v, τ_fn, τ_fn_0, hu⟩ :=
          read_fnPtr_unghost hclosed w ⟨π_pos, Q ++ [PathElem.loan]⟩
            (hr.append (.ghost rfl rfl (.base rfl rfl))) (by simpa using hnc)
            (by simpa only [Value.WellFormed] using hwf)
            (by simpa only [Value.AllValidLifetimes] using hvalid) hmov'
            (by simpa only [Value.toBC] using hX)
        exact ⟨f, τs_v, τ_fn, τ_fn_0, by
          rw [Value.unghost_ghost_of_scalar (by rw [hu]; exact trivial), hu]⟩
termination_by x => sizeOf x
decreasing_by
  all_goals
    subst_vars
    simp only [Value.ghost.sizeOf_spec]
    omega

/-- The value of the function-pointer operand is, under its ghost holders, a function pointer
    (`EvalOp.unghost` then evaluates the operand to that function pointer). -/
theorem callPtr_operand_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ν : SymbolId → SymbolId} {Ω Ω₁ : Env} {op : BC.Operand} {v : Value}
    {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ_out : BC.Value}
    (heop : EvalOp D Δ Γ Ω op v Ω₁) (hclosed : Ω.ClosedCycles)
    (hwf : v.WellFormed D Δ Γ ∅) (hvalid : v.AllValidLifetimes Γ)
    (hto : v.toBCWithSymbols ν = .fnPtr n C τs τ_out) :
    ∃ f τs_v τ_fn τ_fn_0, v.unghost = .fnPtr f τs_v τ_fn τ_fn_0 ∧
      τ_fn.substSymbols ν = .fnPtr n C τs τ_out := by
  obtain ⟨n', C', τs', τ', hX⟩ := BC.Value.substSymbols_eq_fnPtr hto
  have hfn : ∃ f τs_v τ_fn τ_fn_0, v.unghost = .fnPtr f τs_v τ_fn τ_fn_0 := by
    cases heop with
    | @move _ _ u _ _ _ _ _ _ hplace hmov _ _ hv' =>
        subst hv'
        rw [Value.unghost_unghost]
        rcases Value.unghost_cases u with hu | ⟨q, l, hu⟩ | ⟨f, τs_v, τ_fn, τ_fn_0, hu⟩
        · rw [hu] at hwf hvalid hX
          exact read_fnPtr_unghost hclosed u _ hplace.read_at_output
            (hplace.mutable_no_cycle hclosed) hwf hvalid hmov hX
        · rw [hu] at hX
          rcases Value.toBC_eq_fnPtr hX with ⟨_, _, _, _, ⟨⟩⟩ | ⟨_, _, _, _, _, ⟨⟩⟩ |
            ⟨_, _, _, _, _, ⟨⟩⟩ | ⟨_, _, _, ⟨⟩⟩ | ⟨_, _, _, _, _, _, _, _, _, ⟨⟩⟩ |
            ⟨_, _, _, _, _, _, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩
        · exact ⟨f, τs_v, τ_fn, τ_fn_0, hu⟩
    | copy _ _ hc hshc _ => exact Copy.unghost_fnPtr hc hX
    | lit _ hv _ | literalValue _ hv _ =>
        subst hv
        simp [Value.toBC, Literal.toBC] at hX
    | tuple _ hv | cons _ hv =>
        subst hv
        simp [Value.toBC] at hX
  obtain ⟨f, τs_v, τ_fn, τ_fn_0, hu⟩ := hfn
  have hto' := (congrArg (BC.Value.substSymbols ν) (Value.toBC_unghost v)).trans hto
  rw [hu] at hto'
  exact ⟨f, τs_v, τ_fn, τ_fn_0, hu, by simpa [Value.toBC] using hto'⟩

/-- The instantiation equations of `Eval-Call` for the live lifetimes `lγ` and
    the `replace_dead` instances `τs_i` of the type arguments `τs_v`, in the form of
    `Eval-CallPtr`. -/
theorem callPtr_inst_facts {f_d : BC.FunDecl} {σ : BC.Subst} {γ : Lifetime}
    {Γ₀ : BC.LftCtx} {lγ : List Lifetime} {τs_v τs_i : List BC.Value}
    (hinst : τs_i = τs_v.map (BC.Value.replaceDead Γ₀ γ))
    (hlive : ∀ α ∈ lγ, BC.LftLive Γ₀ α)
    (hlenα : lγ.length = f_d.lifetimes.length)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → lγ[i]? = some (σ.applyLft α))
    (hlenτ : τs_i.length = f_d.typeVars.length)
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs_i[j]? = some (σ.applyTy a)) :
    τs_v.length = f_d.typeVars.length ∧
    (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → BC.LftLive Γ₀ (σ.applyLft α)) ∧
    (∀ (j : Nat) a τ, f_d.typeVars[j]? = some a → τs_v[j]? = some τ →
      σ.applyTy a = BC.Value.replaceDead Γ₀ γ τ) ∧
    f_d.lifetimes.map σ.applyLft = lγ ∧
    f_d.typeVars.map σ.applyTy = τs_i := by
  refine ⟨by rw [← hlenτ, hinst, List.length_map], ?_, ?_, ?_, ?_⟩
  · intro i α h₁
    exact hlive _ (List.mem_of_getElem? (hσlft i α h₁))
  · intro j a τ h₁ h₂
    have h := hσty j a h₁
    rw [hinst, List.getElem?_map, h₂, Option.map_some, Option.some.injEq] at h
    exact h.symm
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
    context `Γ.freshBelow γ`, `γ` fresh for `Γ`, where the function-pointer value
    `fnPtr(f, τ⃗_v, τ_fn, τ_fn,0)` is well formed): the arguments evaluated by BC
    `Eval-CallPtr` in `Γ` (from `Ωs 1`, the image of `Ω₁`, the environment after the
    evaluation of the pointer operand) also evaluate in the extended context, and they
    are typed against the signature of `f` instantiated with some lifetimes `lγ` live
    in `Γ.freshBelow γ` and with the `replace_dead` instances
    `τs_i = replace_dead(Γ.freshBelow γ, γ, τ⃗_v)` of the type arguments (LLBCα change
    G-2), so BC `Eval-Call` applies to the instantiated function. The final BC
    environment, where the output has the instantiated signature's type, widens to the
    one of `Eval-CallPtr`, where it has the visible output type. The lifetimes `lγ` are
    the arguments `κ^?⃗` of the function-pointer well-formedness opened at the lifetimes
    `α⃗` of the statement, their dead lifetimes (in particular `∅`) replaced with `γ`.
    `γ` is also chosen fresh for the argument values, the visible input types and the
    destination type, which thus keep their subtyping and forgettability in
    `Γ.freshBelow γ`. Proof: the pin `sig ≤ τ_fn,0 ≤ τ_fn` collapsed at `α⃗`
    (`BC.FunDecl.callPtr_collapse`), the constraints of `τ_fn,0` (its dead lifetimes
    replaced with a fresh `γ₂`) at some lifetimes `ζ⃗` live in
    `(Γ.freshBelow γ).freshBelow γ₂` (`BC.SharedSubtype.callPtr_satisfies_source`) and the
    forget clause of the function-pointer invariant collapsed at `ζ⃗`
    (`BC.Forgettable.callPtr_inst`). -/
theorem callPtr_bc_reduction {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γ : Lifetime}
    {ν : SymbolId → SymbolId} {Ω Ω₁ : Env} {p : BC.Place} {op : BC.Operand}
    {ops : List BC.Operand}
    {m : Nat} {τ_out τ_fnout τ_dest : BC.Value} {π_dest : BC.Path} {Ω' : BC.Env}
    {n : Nat} {C : List BC.LftVarConstraint} {αs : List Lifetime}
    {τs τs' : List BC.Value} {Ωs : Nat → BC.Env} {υs : Nat → BC.Value}
    {f : String} {τs_v : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    {Γw : LftCtx} (hD : D.WellFormed)
    (hvalidΩ : BC.Env.AllValidLifetimes Γ (Ω.toBCWithSymbols ν))
    (hfresh : Γ.fresh γ) (hΓw : Γw.toLftCtx = Γ.freshBelow γ)
    (hwfv : (Value.fnPtr f τs_v τ_fn τ_fn_0).WellFormed D Δ Γw ∅)
    (hvalidv : (Value.fnPtr f τs_v τ_fn τ_fn_0).AllValidLifetimes Γw)
    (hτfn : τ_fn.substSymbols ν = .fnPtr n C τs τ_fnout)
    (hstart : Ωs 0 = Ω.toBCWithSymbols ν)
    (hstart₁ : Ω₁.toBCWithSymbols ν = Ωs 1)
    (hop : BC.EvalOp D Δ.toBC Γ (Ωs 0) op (.fnPtr n C τs τ_fnout) (Ωs 1))
    (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, BC.LftLive Γ α)
    (hτs' : ∀ (k : Nat) (τ_k : BC.Value), τs[k]? = some τ_k →
      τs'[k]? = some (BC.Value.openBody (αs.map some) τ_k))
    (hτout : τ_out = τ_fnout.openBody (αs.map some))
    (hclosed : BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody (αs.map some) C))
    (hsat : Γ.SatisfiesList (BC.LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ'_k ∈ τs', BC.Value.AllLiveLifetimes Γ τ'_k)
    (hliveout : BC.Value.AllLiveLifetimes Γ τ_out)
    (hmτs : m = τs.length) (hmops : m = ops.length)
    (hops : ∀ k < m, ∀ (op_k : BC.Operand), ops[k]? = some op_k →
      BC.EvalOp D Δ.toBC Γ (Ωs (k + 1)) op_k (υs k) (Ωs (k + 2)))
    (hargs : ∀ k < m, ∀ (τ_k : BC.Value), τs'[k]? = some τ_k →
      BC.Subtype D Δ.toBC Γ ∅ (υs k) τ_k)
    (hacc : BC.EnvAccess Γ (Ωs (m + 1)) p BC.Capa.mut τ_dest π_dest)
    (hforget : BC.Forgettable D Δ.toBC Γ ∅ false τ_dest)
    (hcompat : BC.Compat D τ_out τ_dest)
    (hwrite : BC.EnvWrite (Ωs (m + 1)) π_dest τ_out Ω')
    (hγυ : ∀ k < m, γ ∉ (υs k).allLifetimes) (hγτ' : ∀ τ ∈ τs', γ ∉ τ.allLifetimes)
    (hγdest : γ ∉ τ_dest.allLifetimes) :
    ∃ (lγ : List Lifetime) (τs_i : List BC.Value) (Ω''_bc : BC.Env),
      τs_i = τs_v.map (BC.Value.replaceDead (Γ.freshBelow γ) γ) ∧
      (∀ α ∈ lγ, BC.LftLive (Γ.freshBelow γ) α) ∧
      BC.EvalStmt D Δ.toBC (Γ.freshBelow γ) (Ω₁.toBCWithSymbols ν)
        (statementWithSymbols ν (.call p f lγ τs_i ops))
        {.state .unit (Γ.freshBelow γ) Ω''_bc} ∧
      (∀ f_d, D.HasFunDecl f f_d → ∀ σ : BC.Subst,
        (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → lγ[i]? = some (σ.applyLft α)) →
        ∀ c ∈ f_d.lifetimeConstraints,
          BC.LftLe (Γ.freshBelow γ) (some (σ.applyLft c.shorter)) (some (σ.applyLft c.longer))) ∧
      ((∀ q ∈ Ω''_bc.bindings, q.2.WellFormed D Δ.toBC) →
        BC.EnvSubtype D Δ.toBC (Γ.freshBelow γ) Ω''_bc Ω') ∧
      BC.Env.AllValidLifetimes Γ Ω' ∧
      (∀ f_d, D.HasFunDecl f f_d →
        (BC.Value.substFunDecl f_d lγ τs_i f_d.output).WellFormed D Δ.toBC ∧
        BC.Subtype D Δ.toBC (Γ.freshBelow γ) ∅
          (BC.Value.substFunDecl f_d lγ τs_i f_d.output) τ_out) ∧
      BC.CallWF D Δ.toBC Γ τ_out := by
  have hγΓ : γ ∉ Γ.live := hfresh.1
  rw [hΓw] at hvalidv
  obtain ⟨f_d, hdecl, hlenτ, n₀, C₀, τs_fn, τ₀', hτ0, ⟨βs, κs, hβfr, hκlen, hpin0, -⟩,
    hwτfn, hwτs, hsym, hvτs, hmove, -, hstar, hpin1ext, hwτ0, hshapefn⟩ := hwfv
  simp only [LftCtx.lifetimes, hΓw] at hβfr hpin0 hpin1ext hstar hvτs hmove
  simp only [Bool.false_eq_true, ↓reduceIte] at hvτs hstar
  -- the visible type is a `shared-strict` view of the pinned type, i.e. a shared subtype
  have hpin1 : BC.SharedSubtype D Δ.toBC (Γ.freshBelow γ) τ_fn_0 τ_fn := by
    obtain ⟨nf, Cf, τsf, τf, hτf⟩ := hshapefn
    rw [hτ0, hτf] at hpin1ext ⊢
    exact BC.ExtSubtype.fnPtr_toShared (fun _ h => by cases h) hpin1ext
  have hwf := hD.2 f f_d hdecl
  -- validity of the BC environments, in `Γ`
  have hvalid0 : BC.Env.AllValidLifetimes Γ (Ωs 0) :=
    hstart ▸ hvalidΩ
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
  -- the pins, seen through the symbol map `ν` of BC's view; the signature is symbol free
  have hwsig := BC.FunDecl.sig_wellFormed hD hdecl βs κs hlenτ hwτs
  have hsigν : (f_d.sig βs κs τs_v).substSymbols ν = f_d.sig βs κs τs_v :=
    BC.Value.substSymbols_eq_self_of_symbols _ (BC.FunDecl.sig_symbols_empty hwf hsym)
  have hcompatν : ∀ {Δ' : BC.TyVarCtx} {τ : BC.Value}, τ.WellFormedL D Δ' → τ.LCv [] →
      BC.Compat D τ (τ.substSymbols ν) := fun hw hl => hw.compat_substSymbols hl ν
  have hpin0ν := hpin0.substSymbols_of_compatRec hD hcompatν hwsig.toL hwsig.closed
    hwτ0.closed
  rw [hsigν] at hpin0ν
  have hpin1ν := hpin1.substSymbols_of_compatRec hD hcompatν hwτ0.toL hwτ0.closed
    hwτfn.closed
  rw [hτfn] at hpin1ν
  have hwV : (BC.Value.fnPtr n C τs τ_fnout).WellFormed D Δ.toBC :=
    hτfn ▸ hwτfn.substSymbols ν
  subst hτ0
  have hvV : (BC.Value.fnPtr n C τs τ_fnout).AllValidLifetimes Γ :=
    evalOp_value_allValid hop hvalid0
  have hCγ : γ ∉ BC.LftVarConstraint.lifetimes C := fun hm =>
    hγΓ (BC.Value.lifetimes_allLive hvV γ (by
      simp only [BC.Value.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hm)))
  obtain ⟨-, hwτs', hwτout'⟩ := hwV.fnPtr_at hD hαlen
  have hwτout : τ_out.WellFormed D Δ.toBC := hτout ▸ hwτout'
  have hτs'mem : ∀ k (hk : k < τs.length), τs'[k]? = some (τs[k].openBody (αs.map some)) :=
    fun k hk => hτs' k τs[k] (List.getElem?_eq_getElem hk)
  have hlivek' : ∀ τ ∈ τs, (τ.openBody (αs.map some)).AllLiveLifetimes Γ := by
    intro τ hτ
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
    exact hlivek _ (List.mem_of_getElem? (hτs'mem k hk))
  -- the pin `sig ≤ τ_fn,0 ≤ τ_fn`
  have hpin : BC.SharedSubtype D Δ.toBC (Γ.freshBelow γ) (f_d.sig βs κs τs_v)
      (.fnPtr n C τs τ_fnout) := .transRule hpin0ν hpin1ν
  have hCv : ∀ x ∈ BC.LftVarConstraint.lifetimes C₀, x ∈ (Γ.freshBelow γ).live := fun x hx =>
    BC.Value.lifetimes_allLive hvalidv.2.2 x (by
      simp only [BC.Value.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hx))
  -- the collapse at `α⃗`
  obtain ⟨lγ, hlγlen, hlγlive, hinlen, hcons, hinputs, hwoutγ, houtput⟩ :=
    BC.FunDecl.callPtr_collapse hD hdecl hγΓ hβfr hκlen hlenτ hwτs hpin hwV hαlen
      hαlive hclosed hsat hlivek' (hτout ▸ hliveout)
  rw [← hτout] at houtput
  set τs_i := τs_v.map (BC.Value.replaceDead (Γ.freshBelow γ) γ) with hτs_i
  have hτs_iget : ∀ (j : Nat) (τ_j : BC.Value), τs_i[j]? = some τ_j →
      ∃ τ₀, τs_v[j]? = some τ₀ ∧ BC.Value.replaceDead (Γ.freshBelow γ) γ τ₀ = τ_j := by
    intro j τ_j h
    simpa only [hτs_i, List.getElem?_map, Option.map_eq_some_iff] using h
  have hsymi : ∀ τ ∈ τs_i, τ.symbols = ∅ := by
    intro τ hτ
    obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
    rw [BC.Value.replaceDead, BC.Value.symbols_mapOptLifetimes]
    exact hsym τ₀ h₀
  -- the BC write of the instantiated output
  set τ_outγ := BC.Value.substFunDecl f_d lγ τs_i f_d.output with hτ_outγ
  obtain ⟨Ω''_bc, hwriteγ⟩ := envWrite_exists τ_outγ hwrite
  have hcompatγ : BC.Compat D τ_outγ τ_dest :=
    .trans (BC.Subtype.toCompat hD houtput hwoutγ) hcompat
  refine ⟨lγ, τs_i, Ω''_bc, rfl, hlγlive, ?_, ?_, ?_, ?_, fun f_d' hdecl' => ?_,
    ⟨hliveout, hwτout⟩⟩
  · -- BC `Eval-Call` of the instantiated function in `Γ.freshBelow γ`
    have hstmt : statementWithSymbols ν (.call p f lγ τs_i ops) = .call p f lγ τs_i ops := by
      simp only [statementWithSymbols]
      congr 1
      · exact (List.map_congr_left (fun τ hτ =>
          BC.Value.substSymbols_eq_self_of_symbols τ (hsymi τ hτ))).trans (List.map_id _)
      · exact (List.map_congr_left (fun o _ => operandWithSymbols_eq_self ν o)).trans
          (List.map_id _)
    rw [hstmt]
    refine .call (f_d := f_d) (m := m) (τ_out := τ_outγ) (τ_dest := τ_dest)
      (π_dest := π_dest) (Ω' := Ω''_bc) (Ωs := fun k => Ωs (k + 1)) (υs := υs)
      rfl hdecl hlγlen (by simp only [hτs_i, List.length_map]; exact hlenτ) hmops
      (hmτs.trans hinlen.symm) hlγlive ?_ ?_ hcons ?_ ?_ hstart₁.symm
      (fun k hk op_k hget =>
        (BC.EvalOp.freshBelow (γ := γ) (hops k hk op_k hget) (hvalid k (by omega))).1)
      ?_ rfl (BC.EnvAccess.freshBelow (Or.inl rfl) hacc (hvalid m le_rfl))
      (BC.Forgettable.freshBelow_of_not_mem hγΓ hforget hγdest)
      hcompatγ hwriteγ rfl
    · intro τ hτ
      obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
      refine BC.Value.AllValidLifetimes.mapOpt_live (fun a ha => ?_) τ₀ (hvτs τ₀ h₀)
      by_cases hd : BC.LftDead (Γ.freshBelow γ) a
      · rw [BC.LftCtx.substDead_of_dead hd]
        exact Finset.mem_insert_self _ _
      · rw [BC.LftCtx.substDead_of_not_dead hd]
        rcases a with _ | x
        · exact absurd .empty hd
        · exact ha
    · intro τ hτ
      obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
      exact BC.Value.wellFormed_mapOptLifetimes hD _ (hwτs τ₀ h₀)
    · intro j τ_j hget hmc
      obtain ⟨τ₀, h₀, rfl⟩ := hτs_iget j τ_j hget
      obtain ⟨γ'', hγ''⟩ := BC.Lifetime.exists_fresh (Γ.freshBelow γ).lifetimes
      have hfr'' : (Γ.freshBelow γ).fresh γ'' := BC.LftCtx.fresh_iff.mpr (fun hl =>
        hγ'' (by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hl)))
      obtain ⟨βs', τ'_j, -, hτ'eq, -, hmv, -⟩ := hstar γ'' hfr'' j τ₀ h₀
      subst hτ'eq
      exact isMoveable_replaceDead_transfer (hmv hmc)
    · intro j τ_j hget hfc
      obtain ⟨τ₀, h₀, rfl⟩ := hτs_iget j τ_j hget
      obtain ⟨γ'', hγ''⟩ := BC.Lifetime.exists_fresh
        ((Γ.freshBelow γ).lifetimes ∪ τ₀.allLifetimes)
      simp only [Finset.mem_union, not_or] at hγ''
      have hfr'' : (Γ.freshBelow γ).fresh γ'' := BC.LftCtx.fresh_iff.mpr (fun hl =>
        hγ''.1 (by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hl)))
      obtain ⟨βs', τ'_j, hβ', hτ'eq, -, -, hforg⟩ := hstar γ'' hfr'' j τ₀ h₀
      subst hτ'eq
      obtain ⟨γ₂, hγ₂⟩ := BC.Lifetime.exists_fresh
        ((Γ.freshBelow γ).lifetimes ∪ (BC.Value.fnPtr n₀ C₀ τs_fn τ₀').allLifetimes ∪
          (BC.Value.fnPtr n C τs τ_fnout).allLifetimes ∪ αs.toFinset ∪ βs'.toFinset)
      have hγ₂' := hγ₂
      simp only [Finset.mem_union, List.mem_toFinset, not_or] at hγ₂'
      have hγ₂s : γ₂ ∉ (Γ.freshBelow γ).lifetimes ∪
          (BC.Value.fnPtr n₀ C₀ (τs_fn.map (BC.Value.substSymbols ν))
            (τ₀'.substSymbols ν)).allLifetimes ∪
          (BC.Value.fnPtr n C τs τ_fnout).allLifetimes ∪ αs.toFinset := by
        rw [show BC.Value.fnPtr n₀ C₀ (τs_fn.map (BC.Value.substSymbols ν))
            (τ₀'.substSymbols ν) = (BC.Value.fnPtr n₀ C₀ τs_fn τ₀').substSymbols ν by
            simp only [BC.Value.substSymbols],
          BC.Value.allLifetimes_substSymbols]
        exact fun hm => hγ₂ (Finset.mem_union_left _ hm)
      have hpin1ν' := hpin1ν
      simp only [BC.Value.substSymbols] at hpin1ν'
      obtain ⟨ζs, hζlen, hζlive, hsat₀⟩ := BC.SharedSubtype.callPtr_satisfies_source hγΓ hpin1ν'
        hwV hαlen hαlive hclosed hsat hCγ (γ₂ := γ₂) hγ₂s
      refine BC.Forgettable.callPtr_inst hζlen hγ₂'.1.1.1.1 hζlive hsat₀ hCv hγ''.1 hγ''.2
        (hβ'.mono ?_) hγ₂'.2 (hwτ0.fnPtr_at hD hβ'.1).1 (hforg hfc)
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · refine Or.inl (Or.inr ?_)
        simp only [BC.Value.allLifetimes, Finset.mem_union]
        exact Or.inl (Or.inl h)
      · exact Or.inr h
    · intro k hk x τ_k hget
      have hk' : k < τs.length := by omega
      obtain ⟨op_k, hgetop⟩ := hopk k hk
      have hτk := hτs'mem k hk'
      have hsubk₀ := BC.Subtype.freshBelow_of_not_mem hγΓ (hargs k hk _ hτk) (hγυ k hk)
        (hγτ' _ (List.mem_of_getElem? hτk))
      exact .transRule hsubk₀ (hinputs k hk' x τ_k hget)
  · intro f_d' hdecl' σ hσ c hc
    obtain rfl := hdecl.unique hdecl'
    have h := hcons c hc
    have hs : ∀ x ∈ f_d.lifetimes, f_d.lftSubst lγ x = some (σ.applyLft x) := by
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
    exact envWrite_subtype_congr
      (fun Α => BC.Subtype.mono_alpha houtput (Finset.empty_subset Α)) hwriteγ hwrite hwΩ
  · exact BC.EnvWrite.allValid hwrite (hvalid m le_rfl) hliveout.allValid
  · obtain rfl := hdecl.unique hdecl'
    exact ⟨hwoutγ, houtput⟩

private theorem image_bindings_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolId → SymbolId) :
    ∀ q ∈ (Ω.toBCWithSymbols σ).bindings, q.2.WellFormedL D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hv := hw.bindingsWf (b, v) (Env.mem_bindings_of_mem_curFrame hm)
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact ((hv.weak hw.declsWf).toBC (hD := hw.declsWf)).substSymbols
        (BC.Value.ClosedIn.toLCv (hv.weak hw.declsWf).toBC_closed) σ

private theorem image_bindings_wellFormedF {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
      exact ((hv.weak hw.declsWf).toBCWF (hD := hw.declsWf)).substSymbols σ

private theorem image_bindings_lcv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolId → SymbolId) :
    ∀ q ∈ (Ω.toBCWithSymbols σ).bindings, q.2.LCv [] := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hmem := Env.mem_bindings_of_mem_curFrame hm
  have hv := (toBC_allLive ((hw.bindingsWf _ hmem).weak hw.declsWf) (hw.allLive _ hmem) rfl).toLCv
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact hv.substSymbols σ

private theorem image_bindings_closed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolId → SymbolId) :
    ∀ q ∈ (Ω.toBCWithSymbols σ).bindings, q.2.ClosedIn [] := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hv := hw.bindingsWf (b, v) (Env.mem_bindings_of_mem_curFrame hm)
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact (hv.weak hw.declsWf).toBC_closed.substSymbols σ

private theorem envSubtype_substSymbols' {D : BC.DeclCtx}
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : BC.Env}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ)
    (hc : ∀ p ∈ Ω.bindings, p.2.Closed)
    (hsub : BC.EnvSubtype D Δ Γ Ω Ω') :
    BC.EnvSubtype D Δ Γ (Ω.substSymbols ρ) (Ω'.substSymbols ρ) := by
  unfold BC.EnvSubtype BC.Env.substSymbols at *
  generalize Ω.bindings = ps at *
  generalize Ω'.bindings = qs at *
  induction hsub with
  | nil => exact .nil
  | @cons p q ps qs hp hs ih =>
      exact .cons ⟨hp.1, hp.2.substSymbols_of_compatRec hD
        (fun hw hl => hw.compat_substSymbols hl ρ) (hw p (List.mem_cons_self ..))
        (hc p (List.mem_cons_self ..))
        ((hp.2.closed_iff hD).mp (hc p (List.mem_cons_self ..)))⟩
        (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
          (fun p hp => hc p (List.mem_cons_of_mem _ hp)))

/-- Every BC environment has an ending image. -/
private theorem bcEnv_exists_endLifetimes {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    (Ξ : BC.LftCtx) (Ω : BC.Env)
    (hl : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) :
    ∃ Ω', BC.Env.EndLifetimes D Ξ Ω Ω' := by
  cases Ω with
  | mk bs =>
      induction bs with
      | nil => exact ⟨⟨[]⟩, .nil⟩
      | cons p ps ih =>
          obtain ⟨⟨qs⟩, hqs⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
          obtain ⟨τ', hτ'⟩ := BorrowCheck.BC.Value.exists_endLifetimes hD Ξ p.2
            (hl p (List.mem_cons_self ..))
          exact ⟨⟨(p.1, τ') :: qs⟩, .cons ⟨rfl, hτ'⟩ hqs⟩

/-- Ending the lifetimes of `Ξ` transports an environment widening whose target
    mentions none of them. -/
private theorem envSubtype_endLifetimes {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ₀ Ξ : BC.LftCtx} (hD : D.WellFormed) (hctx : BC.EndCtx Γ₀ Ξ Ξ)
    {Ω Ω' Ω_e : BC.Env}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (hl : ∀ p ∈ Ω.bindings, p.2.ClosedIn [])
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
          /- `q.2` mentions no lifetime of `Ξ`, so its ending only changes layout
             annotations and is a subtyping equivalent of it. -/
          have hcq : q.2.ClosedIn [] :=
            (hp.2.closed_iff hD).mp (hl p (List.mem_cons_self ..))
          have hwqF := hp.2.wf_fwd hD (hw p (List.mem_cons_self ..))
          obtain ⟨q', hq⟩ := BorrowCheck.BC.Value.exists_endLifetimes hD Ξ q.2 hwqF
          have h := BC.Subtype.endLifetimesCtx_imageRec hD hctx hp.2
            (hw p (List.mem_cons_self ..)).toL hr.2 hq
            (hl p (List.mem_cons_self ..)) hcq
          rw [Finset.image_empty] at h
          have hback := BC.Value.EndLifetimes.subtype_of_noLifetime hD hq
            (hnone q (List.mem_cons_self ..)) hwqF Ξ
          exact .cons ⟨hr.1.symm.trans hp.1, BC.SubtypeM.transRule h hback⟩
            (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
              (fun p hp => hl p (List.mem_cons_of_mem _ hp))
              (fun q hq => hnone q (List.mem_cons_of_mem _ hq)) _ hrs)

/-- One step of `Value.HardCovered.of_write_noHard`. -/
private theorem Value.HardCovered.noHard_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {n n' c c' : Value} {e : PathElem}
    (hn : n.NoHardPendingIn Γ) (hhead : n.HardHeadLive Γ → n'.HardHeadLive Γ)
    (hchild : n.childAt e = some c) (hchild' : n'.childAt e = some c')
    (hother : ∀ e' c'', n'.childAt e' = some c'' → e' ≠ e → n.childAt e' = some c'')
    (hc : c.NoHardPendingIn Γ → c'.HardCovered D Δ Γ) : n'.HardCovered D Δ Γ := by
  refine .node (hhead hn.hardHeadLive) fun e' c'' h => ?_
  by_cases he : e' = e
  · subst he
    rw [hchild'] at h
    cases h
    exact hc (hn.childAt hchild)
  · exact (hn.childAt (hother e' c'' h he)).hardCovered

/-- Writing a value covered by endable sources into a value without hard head gives a
    value covered by endable sources. -/
private theorem Value.HardCovered.of_write_noHard {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} :
    ∀ {u w u' : Value} {P : PathElems}, Write u P w u' → w.HardCovered D Δ Γ →
      u.NoHardPendingIn Γ → u'.HardCovered D Δ Γ := by
  intro u w u' P hwrite
  induction hwrite with
  | base hP hout =>
      intro hw' _
      subst hP hout
      exact hw'
  | var hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | var => exact absurd rfl he
          | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | derefBox hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | deref => exact absurd rfl he
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | derefMutBorrow hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | deref => exact absurd rfl he
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | cyclicMutBorrow hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | cycle => exact absurd rfl he
          | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | virtualMutLoan hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | fakeMutLoan hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | bot hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | bot => exact absurd rfl he
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | shrLoan hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | activatedResBorrow hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | ghost hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | resLoan hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | activatedResLoan hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | cyclicResLoan hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | ifThenElse hv hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      exact Value.HardCovered.noHard_step hn id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | ifThenElse => exact absurd rfl he
          | var | deref | loan | cycle | bot | field => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | @fieldTuple _ _ _ _ _ _ i _ _ hv hi hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      exact Value.HardCovered.noHard_step hn id (e := .field i) hi
        (by simp only [Value.childAt, List.getElem?_set_self hlt])
        (fun e' c'' h he => by
          cases e' with
          | field j =>
              have hji : i ≠ j := fun hij => he (by rw [hij])
              simpa only [Value.childAt, List.getElem?_set_ne hji] using h
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)
  | @fieldAdt _ _ _ _ _ _ _ _ _ _ _ _ i _ _ hv hi hP hout hw ih =>
      intro hw' hn
      subst hv hP hout
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      exact Value.HardCovered.noHard_step hn id (e := .field i) hi
        (by simp only [Value.childAt, List.getElem?_set_self hlt])
        (fun e' c'' h he => by
          cases e' with
          | field j =>
              have hji : i ≠ j := fun hij => he (by rw [hij])
              simpa only [Value.childAt, List.getElem?_set_ne hji] using h
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hw' hc)

/-- **The reorganization after `Eval-CallPtr`**: from the context `Γ_r` reached after the
    call of `f` (BC sees `Γ.freshBelow γ` in it), end `γ`, then widen the written output to
    the visible output type, reaching a context `Γ''` in which BC sees `Γ`. The widening is
    given on the BC image under an injective symbol map `ν'`; the final image is taken under
    a permutation agreeing with `ν'` on the symbols of `S`. -/
theorem callPtr_return {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_r : LftCtx} {Γ₀ : BC.LftCtx}
    {γ : Lifetime} {Ω'' : Env} {ν' : SymbolId → SymbolId} {Ω' : BC.Env} (S : Finset SymbolId)
    (hinj' : Function.Injective ν')
    (hγl : γ ∉ Γ.live) (hγ : γ ∉ Γ.hidden) (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hΓr : Γ_r.toBC = (Γ.freshBelow γ hγ).toBC)
    (hi : Env.SimInvariant D Δ Γ_r [] Ω'')
    (hwiden : BC.EnvSubtype D Δ.toBC Γ_r.toBC (Ω''.toBCWithSymbols ν') Ω')
    (hvalid : BC.Env.AllValidLifetimes Γ.toBC Ω')
    (hv : ∀ q ∈ Ω''.bindings, ∀ {P name w}, Read q.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ_r.hidden))
    (hL1 : Env.EndableOrNoHard D Δ (Γ_r.killSet {γ}) Ω'') :
    ∃ Γ'' Ω_fin, Reorg D Δ Γ_r Ω'' Γ'' Ω_fin ∧ Γ''.toBC = Γ.toBC ∧
      Env.SimInvariant D Δ Γ'' [] Ω_fin ∧
      (∃ η : Equiv.Perm SymbolId, (∀ s ∈ S, η s = ν' s) ∧ Ω_fin.toBCWithSymbols η = Ω') ∧
      HFrameTransport Γ_r.hidden Γ''.hidden Ω''.outFrames Ω_fin.outFrames ∧
      ∀ q ∈ Ω_fin.bindings, ∀ {P name w}, Read q.2 P (.var name w) →
        w.Frozen (payloadBase Γ₀ Γ''.hidden) := by
  have hD := hi.core.wellFormedAndLive.declsWf
  have hwal : Env.WellFormedAndLive D Δ Γ_r Ω'' := by
    simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
  have hΓrB : Γ_r.toBC = Γ.toBC.freshBelow γ := hΓr.trans (LftCtx.toBC_freshBelow hγ)
  have hγB : γ ∉ Γ.toBC.live := fun h => hγl (Finset.mem_sdiff.mp h).1
  have hγr : γ ∉ Γ_r.hidden := by
    intro hh
    have hm : γ ∈ Γ_r.toBC.live := by
      rw [hΓrB]
      exact Finset.mem_insert_self _ _
    exact (Finset.mem_sdiff.mp hm).2 hh
  have hsd : ({γ} : Finset Lifetime) \ Γ_r.hidden = {γ} := by
    rw [Finset.sdiff_eq_self_iff_disjoint]
    exact Finset.disjoint_singleton_left.mpr hγr
  have hhid : ({γ} : Finset Lifetime) ∩ Γ_r.hidden = ∅ := by
    simp only [Finset.singleton_inter_of_notMem hγr]
  have hkill₀ : (Γ_r.killSet {γ}).toBC = Γ_r.toBC.killSet {γ} := by
    have h := LftCtx.toBC_killSet_sdiff_hidden Γ_r {γ}
    rwa [hsd] at h
  have hkill : (Γ_r.killSet {γ}).toBC = Γ.toBC := by
    rw [hkill₀, hΓrB]
    exact BC.LftCtx.killSet_freshBelow hγB
  have hgroup : BC.EndableLifetimeCtx Γ_r {γ} := by
    have hgroupB : BC.EndableLifetimeCtx Γ_r.toBC {γ} := by
      rw [hΓrB]
      exact BC.LftCtx.endableLifetimeCtx_freshBelow hγB
    rintro ⟨α, hα, hd⟩
    refine hgroupB ⟨α, hα, ?_⟩
    rw [← hkill₀]
    cases hd with
    | mem hn => exact .mem (fun hl => hn (Finset.mem_sdiff.mp hl).1)
  have hfr : Γ₀.frozen ⊆ Γ_r.frozen := by
    intro x hx
    show x ∈ Γ_r.toBC.frozen
    rw [hΓrB]
    exact hf hx
  have hliveK : ∀ x, BC.LftLive Γ.toBC x → BC.LftLive (Γ_r.killSet {γ}) x := by
    intro x hx
    rw [← hkill] at hx
    exact (Finset.mem_sdiff.mp hx).1
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinj' (Ω''.symbols ∪ S)
  have hinput : Ω''.toBCWithSymbols η = Ω''.toBCWithSymbols ν' :=
    Ω''.toBCWithSymbols_congr_of_symbols (fun s hs => hη s (Finset.mem_union_left _ hs))
  rw [← hinput] at hwiden
  have hvalidr : BC.Env.AllValidLifetimes Γ_r.toBC Ω' := by
    intro p hp
    refine (hvalid p hp).mono (fun x hx => ?_)
    rw [hΓrB]
    exact Finset.mem_insert_of_mem hx
  have hwiden₀ := envSubtype_substSymbols' η.symm hD
    (image_bindings_wellFormed hwal η)
    (image_bindings_closed hwal η) (EnvSubtype.of_toBC hi hvalidr hwiden)
  rw [toBCWithSymbols_perm_pullback] at hwiden₀
  have hvalidΓ : BC.Env.AllValidLifetimes Γ.toBC (Ω'.substSymbols η.symm) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (allValidLifetimes_substSymbols η.symm Γ.toBC q.2).mpr (hvalid q hq)
  obtain ⟨Ω_end, hend⟩ :=
    bcEnv_exists_endLifetimes (D := D) hD (Γ_r.killSet {γ}) Ω''.toBC
      (by simpa only [Env.toBCWithSymbols_id] using
        image_bindings_wellFormedF hwal id)
  obtain ⟨Γ', Ω_e, hext, hre, hie, htoe, hve, hfe⟩ :=
    reorganization_endLifetimes_frameTransport_of (Γ₀ := Γ₀) hfr hi hgroup hhid hL1 hend hv
  have hΓ' : Γ'.toBC = Γ.toBC := hext.toBC_eq.trans hkill
  have hsubK : BC.EnvSubtype D Δ.toBC (Γ_r.killSet {γ}) Ω_e.toBC (Ω'.substSymbols η.symm) := by
    rw [htoe]
    refine envSubtype_endLifetimes hD (BC.EndCtx.of_killSet Γ_r.toLftCtx {γ}) ?_ ?_
      hwiden₀ hend ?_
    · simpa only [Env.toBCWithSymbols_id] using
        image_bindings_wellFormedF hwal id
    · simpa only [Env.toBCWithSymbols_id] using
        image_bindings_closed hwal id
    · intro q hq
      exact BC.Value.AllValidLifetimes.noLifetimeFor ((hvalidΓ q hq).mono hliveK)
  have hsubΓ : BC.EnvSubtype D Δ.toBC Γ' Ω_e.toBC (Ω'.substSymbols η.symm) :=
    List.Forall₂.imp (fun _ _ h => ⟨h.1, h.2.mono hext.ctxLe⟩) hsubK
  have hvalidΓ' : BC.Env.AllValidLifetimes Γ'.toBC (Ω'.substSymbols η.symm) := by
    rw [hΓ']
    exact hvalidΓ
  have hall : BC.Env.AllValidLifetimes Γ' (Ω'.substSymbols η.symm) :=
    fun p hp => (hvalidΓ' p hp).mono (fun x hx => (Finset.mem_sdiff.mp hx).1)
  obtain ⟨bs, -, hs, hiw, hb⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hie hsubΓ hall (BCEnvHiddenFree.of_toBC hvalidΓ')
      hD
  have hout : (Ω_e.withCurFrame bs).outFrames = Ω_e.outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1)) (Env.afterCurFrame_withCurFrame Ω_e bs)
  have hrw : Reorg D Δ Γ' Ω_e Γ' (Ω_e.withCurFrame bs) :=
    Reorg.single (.subtype rfl hs hiw.core.wellFormedAndLive.allLive)
  have hhid' : Γ_r.hidden ⊆ Γ'.hidden := by
    rw [hext.2.2.1]
    exact LftCtx.hidden_subset_killSet hhid
  refine ⟨Γ', Ω_e.withCurFrame bs, hre.trans hrw, hΓ', hiw,
    ⟨η, fun s hs => hη s (Finset.mem_union_right _ hs), ?_⟩, ?_,
    payloads_frozen_hidden_mono hhid' (envSubtype_preserves_var_frozen hs hve)⟩
  · simp only [Env.toBCWithSymbols, hb, env_substSymbols_perm_symm]
  · rw [hout]
    exact HFrameTransport.of_plain hfe hhid'

/-- **BC→LLBCα simulation of `Eval-CallPtr`**, reduced to the simulation of
    `Eval-Call`: the pointer operand is evaluated in `Γ`, a fresh `γ` is put below the
    live lifetimes (`Γ.freshBelow γ`), the call of `f` instantiated with the
    `replace_dead` instances of the stored type arguments is simulated there, and `γ` is
    ended after the call (`callPtr_return`). -/
theorem callPtr_frozen_induction_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hcall : CallFrozenInductionStep D Δ Γ₀) :
    CallPtrFrozenInductionStep D Δ Γ₀ := by
  intro n hLower Γ Ω p op αs ops ν protectedSymbols Out hinj hty hf hc hi hsatH hv hbc
  cases hbc with
  | callPtr he hstart hop hαlen hαlive hlen' hτs' hτout hclosed hsat hlivek
      hliveout hmops hmτs hops hargs hacc hforget hcompat hwrite hOut =>
      injection he with hp hop' hα' hops'
      subst hp
      subst hop'
      subst hα'
      subst hops'
      rename_i m τ_fnout τ_out τ_dest π_dest Ω' nfn C τs τs' Ωs υs
      cases n with
      | zero => exact ⟨.outOfFuel, .callPtrOutOfFuel rfl rfl rfl, trivial, trivial, trivial⟩
      | succ n' =>
          obtain ⟨γ, hγ⟩ := BC.Lifetime.exists_fresh (Γ.live ∪
            (Finset.range m).biUnion (fun k => (υs k).allLifetimes) ∪
            BC.Values.allLifetimes τs' ∪ τ_dest.allLifetimes ∪ Ω.lifetimesNL)
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, not_or,
            not_exists, not_and] at hγ
          obtain ⟨⟨⟨⟨hγΓ, hγυ⟩, hγτ'⟩, hγdest⟩, hγΩ⟩ := hγ
          have hγh : γ ∉ Γ.hidden := fun h => hγΓ (Γ.hiddenLive h)
          have hfresh : Γ.toLftCtx.fresh γ := BC.LftCtx.fresh_iff.mpr hγΓ
          have hfreshB : Γ.toBC.fresh γ :=
            BC.LftCtx.fresh_iff.mpr (fun h => hγΓ (Finset.mem_sdiff.mp h).1)
          have hfb := LftCtx.toBC_freshBelow hγh
          obtain ⟨hpre, hiγ⟩ := reorganization_freshBelow_sim hfresh hγh hγΩ hi
          -- Saturation of the hidden constraints after the fresh lifetime (Lean-only): further
          -- Reorg-AddHiddenConstraint steps in the Reorg prefix of Eval-CallPtr, which BC
          -- does not see.
          obtain ⟨Γs, hrs, hext, hsBC, his, hsatS⟩ := hiγ.saturate
          have hpre' := Reorg.trans hpre hrs
          have hfb' : Γs.toBC = Γ.toBC.freshBelow γ := hsBC.trans hfb
          have hfS : Γ₀.frozen ⊆ Γs.frozen := by
            rw [hext.2.1]
            exact hf
          have hcSBC : Γ₀.constraints ⊆ Γs.toBC.constraints := fun c hc' => by
            rw [hfb']
            exact Finset.mem_union_left _ (hc hc')
          have hcS : ∀ c ∈ Γ₀.constraints, c ∈ Γs.constraints :=
            fun c hc' => (Finset.mem_filter.mp (hcSBC hc')).1
          have hvalidΩ := Env.SimInvariant.image_allValid_toBC hi ν
          have hopγ := callPtr_bc_op_transfer (γ := γ) (hstart ▸ hvalidΩ) hop
          obtain ⟨Ωl, vl, hl0, hchain, hstages, htypes⟩ :=
            arguments_sim_framed_namespace (Γ := Γs) (ops := [op]) (Ωr := Ωs)
              (υr := fun _ => BC.Value.fnPtr nfn C τs τ_fnout)
              hinj hfS (fun c hc' => .assum (hcS c hc')) hty hstart
              (by
                intro k hk op' hget
                have hk0 : k = 0 := by simpa using hk
                subst hk0
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
                subst hget
                rw [hfb']
                simpa only [operandWithSymbols_eq_self] using hopγ)
              his (payloads_frozen_hidden_mono hext.2.2.1.symm.subset hv) hsatS
          obtain ⟨himg₁, hinv₁, hframes₁, hvars₁, hsat₁⟩ := hstages 1 (by simp)
          have heop := hchain 0 (by simp) op rfl
          simp only [List.range_zero, List.map_nil, List.reverse_nil, Env.consAnonList_nil,
            hl0, zero_add] at heop
          simp only [List.range_one, List.map_cons, List.map_nil, List.reverse_cons,
            List.reverse_nil, List.nil_append] at hinv₁ hvars₁ hsat₁
          have hwfv : (vl 0).WellFormed D Δ Γs ∅ :=
            held_value_wellFormed hinv₁ (List.mem_singleton_self _)
          have hvalidv : (vl 0).AllValidLifetimes Γs :=
            hinv₁.core.wellFormedAndLive.allLive (.anon, vl 0)
              (by rw [Env.bindings_consAnonList]; exact List.mem_append_left _ (by simp))
          obtain ⟨f, τs_v, τ_fn, τ_fn_0, hvl, hτfn⟩ :=
            callPtr_operand_fnPtr heop
              (by simpa only [Env.consAnonList_nil] using his.closedCycles) hwfv hvalidv
              (htypes 0 (by simp))
          replace heop := heop.unghost
          replace hinv₁ := hinv₁.unghost_head
          replace hwfv := hwfv.unghost
          replace hvalidv := hvalidv.unghost
          rw [hvl] at hwfv hvalidv hinv₁ heop
          have hi₁ := Env.SimInvariant.drop_fnPtr hinv₁
          have hs₁ : HiddenSaturated Γs (Ωl 1) :=
            hsat₁.of_sharedLoansIn (Env.SharedLoansIn.of_consAnon _ _)
          have hv₁ : ∀ q ∈ (Ωl 1).bindings, ∀ {P name w}, Read q.2 P (.var name w) →
              w.Frozen (payloadBase Γ₀ Γs.hidden) := by
            intro q hq P name w hr
            apply hvars₁ q _ hr
            rw [Env.bindings_consAnonList]
            exact List.mem_append_right _ hq
          have hwfvB : (Value.fnPtr f τs_v τ_fn τ_fn_0).WellFormed D Δ
              (LftCtx.ofBC (Γ.toBC.freshBelow γ)) ∅ := by
            -- TODO(exadt-w3): `hwfv` read in the hidden-free view `ofBC(toBC(Γ).freshBelow γ)`.
            -- Missing: the type arguments `τs_v` and the pinned type `τ_fn_0` mention no hidden
            -- lifetime of `Γs` (orderings between non-hidden lifetimes agree in `Γs` and
            -- `toBC(Γs)`; the visible type `τ_fn` is hidden-free by the operand's provenance).
            -- `τs_v` easily holds hidden lifetimes (`f<T>() -> u32` at `T = &ν u32`, ν hidden by
            -- an unrelated fold), and nothing excludes them from `τ_fn_0`. Design history
            -- (owner decision: keep this TODO under the current rules; reports/exadt-par-w2.md,
            -- sessions 3-9): B (hidden as dead at the call) and A/A2 (hidden-free fn-pointer
            -- annotations, Copy-FnPtr re-instantiation) failed review (A2: re-instantiation not
            -- always buildable, conjunct broken by exposure); F/F2 (fn-pointer facts in `Γ̂`,
            -- `replace_dead(toBC(Γ₀), γ, ·)` at the call) close the three CallPtr obligations but
            -- open Op-Copy completeness through a shared borrow (the shared-view chain is in
            -- `ext(Γ)`); F3/(α) (Γ̂ pins of shared borrows) fails preservation by
            -- Subtype-SharedBorrow at a typed hidden position using a hidden constraint.
            sorry
          have hvalidvB : (Value.fnPtr f τs_v τ_fn τ_fn_0).AllValidLifetimes
              (LftCtx.ofBC (Γ.toBC.freshBelow γ)) := by
            -- TODO(exadt-w3): `hvalidv` in the hidden-free view: needs `τs_v`, `τ_fn`,
            -- `τ_fn_0` free of hidden lifetimes; `τ_fn` follows from the operand's provenance,
            -- `τs_v` and `τ_fn_0` are not covered by any invariant. Kept under the current rules
            -- (owner decision); design history at `hwfvB` and in reports/exadt-par-w2.md.
            sorry
          obtain ⟨lγ, τs_i, Ω''_bc, hinst, hlγ, hbcCall, hcons, hwidenFn, hvalΩ', hsig, hcwf⟩ :=
            callPtr_bc_reduction (Γw := LftCtx.ofBC (Γ.toBC.freshBelow γ))
              hi.core.wellFormedAndLive.declsWf hvalidΩ hfreshB rfl hwfvB hvalidvB hτfn hstart
              himg₁ hop hαlen hαlive
              hτs' hτout hclosed hsat hlivek hliveout hmτs hmops hops
              hargs hacc hforget hcompat hwrite hγυ
              (fun τ hτ hm => hγτ' (BC.Values.mem_foldl_allLifetimes hτ hm)) hγdest
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsymv, -⟩ := hwfv
          have hτsym : ∀ τ ∈ τs_i, τ.symbols = ∅ := by
            intro τ hτ
            rw [hinst] at hτ
            obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
            rw [BC.Value.replaceDead, BC.Value.symbols_mapOptLifetimes]
            exact hsymv τ₀ h₀
          rw [← hfb'] at hbcCall
          obtain ⟨out, he_c, ho_c, hn_c, hframe_c, hcaller_c⟩ :=
            hcall hLower (Γ := Γs) (protectedSymbols := protectedSymbols) hinj
              hτsym hty hfS hcSBC hi₁ hs₁ hv₁ hbcCall
          have hγlive : BC.LftLive Γs γ := by
            show γ ∈ Γs.live
            rw [hext.1]
            exact Finset.mem_insert_self _ _
          have hlγΓ : ∀ α ∈ lγ, BC.LftLive Γs α := by
            intro α hα
            have h := hlγ α hα
            rw [← hfb'] at h
            exact LftCtx.live_of_toBC_live h
          have hinstΓ : τs_i = τs_v.map (BC.Value.replaceDead Γs γ) := by
            -- TODO(exadt-w3): `replace_dead` of the stored type arguments agrees in
            -- `toBC(Γ).freshBelow γ` and in `Γs`: on non-hidden lifetimes the two contexts have
            -- the same dead lifetimes, but a hidden lifetime is dead in the former (replaced by
            -- `γ`) and live in the latter (kept). Missing: `τs_v` mentions no hidden lifetime.
            -- Kept under the current rules (owner decision); design history at `hwfvB` and in
            -- reports/exadt-par-w2.md (F/F2 would change Eval-CallPtr to
            -- `replace_dead(toBC(Γ₀), γ, τ_j)`, closing this case, but break Op-Copy).
            sorry
          have hconsΓ : ∀ f_d, D.HasFunDecl f f_d → ∀ σ : BC.Subst,
              (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → lγ[i]? = some (σ.applyLft α)) →
              ∀ c ∈ f_d.lifetimeConstraints, BC.LftLe Γs
                (some (σ.applyLft c.shorter)) (some (σ.applyLft c.longer)) := by
            -- `hcons` read in `Γ.freshBelow γ`: the shorter endpoint is in `lγ`, live in
            -- `toBC(Γ.freshBelow γ)`, and an ordering of `toBC(Γ')` from a lifetime which is
            -- not dead there holds in `Γ'`.
            have key : ∀ {Γ' : LftCtx} {x z : Option Lifetime}, BC.LftLe Γ'.toBC x z →
                ¬ BC.LftDead Γ'.toBC x → BC.LftLe Γ' x z := by
              intro Γ' x z h hx
              induction h with
              | refl he => exact .refl he
              | assum hc => exact .assum (Finset.mem_filter.mp hc).1
              | trans h₁ _ ih₁ ih₂ =>
                  exact .trans (ih₁ hx) (ih₂ (fun hd => hx (hd.leDead h₁)))
              | deadLe hd => exact absurd hd hx
            intro f_d hdecl σ hσ c hc
            have hle := hcons f_d hdecl σ hσ c hc
            rw [← hfb'] at hle
            obtain ⟨hs, -⟩ :=
              (hi.core.wellFormedAndLive.declsWf.2 f f_d hdecl).validLftCtx c hc
            obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.mp hs
            have hlive := hlγ _ (List.mem_of_getElem? (hσ i _ hi'))
            rw [← hfb'] at hlive
            exact key hle (fun hd => BC.LftDead.some_iff.mp hd hlive)
          cases he_c with
          | callOutOfFuel hs hn ho => exact absurd hn (by omega)
          | callBodyStop hs hn hdecl hlenα hlenτ hwargs hm hminputs hσlft hσty hstartC
              hchainC htypesC hfreshC hΓ₁ hentry hΩe hbody hstop =>
              injection hs with hp' hf' hα' hτ' hops'
              subst hp' hf' hα' hτ' hops'
              rename_i f_d n'' σ Γ₁ mC Ω_c Ω_e ΩsC υsC
              obtain rfl : n' = n'' := Nat.succ.inj hn
              obtain ⟨hlenτP, hσlftP, hσtyP, hαsEq, hτsEq⟩ :=
                callPtr_inst_facts hinstΓ hlγΓ hlenα hσlft hlenτ hσty
              have hwargsP : ∀ a ∈ f_d.typeVars, BC.Value.WellFormed D Δ.toBC (σ.applyTy a) := by
                intro a ha
                apply hwargs
                rw [← hτsEq]
                exact List.mem_map.mpr ⟨a, ha, rfl⟩
              let ΩsP : Nat → Env := fun k => match k with
                | 0 => Ω
                | k + 1 => ΩsC k
              have heopP : EvalOp D Δ Γs Ω op
                  (Value.fnPtr f τs_v τ_fn τ_fn_0) (ΩsP 1) := by
                change EvalOp D Δ Γs Ω op (Value.fnPtr f τs_v τ_fn τ_fn_0)
                  (ΩsC 0)
                rw [hstartC]
                exact heop
              have hfreshP : SubstFresh σ f_d Γs
                  (f_d.lifetimes.map σ.applyLft)
                  (f_d.typeVars.map σ.applyTy) (ΩsP (mC + 1)) := by
                rw [hαsEq, hτsEq]
                exact hfreshC
              have hrule : EvalStmt D Δ Γ Ω (n' + 1) (.callPtr p op αs ops) out :=
                .callPtrBodyStop (σ := σ) (Ωs := ΩsP) (υs := υsC) (m := mC) (Ω_c := Ω_c)
                  (Ω_e := Ω_e) (γ := γ) rfl rfl hpre' heopP hγlive hdecl hm hminputs hlenτP
                  hσlftP hσtyP (fun k hk op_k h => hchainC k hk op_k h) htypesC hwargsP
                  (hconsΓ f_d hdecl σ hσlft) hfreshP hΓ₁ hentry hΩe hbody hstop
              refine ⟨out, hrule, ?_, ?_, ?_⟩
              · cases out with
                | outOfFuel => trivial
                | abort => trivial
                | state r Γ' Ω' => simp [Outcome.isAbort, Outcome.isOutOfFuel] at hstop
              · cases out with
                | outOfFuel => trivial
                | abort => trivial
                | state r Γ' Ω' => simp [Outcome.isAbort, Outcome.isOutOfFuel] at hstop
              · cases out with
                | outOfFuel => trivial
                | abort => trivial
                | state r Γ' Ω' => simp [Outcome.isAbort, Outcome.isOutOfFuel] at hstop
          | callBodyReturn hs hn hdecl hlenα hlenτ hwargs hm hminputs hσlft hσty hstartC
              hchainC htypesC hfreshC hΓ₁ hentry hΩe hbody hle hplace hwiden hwriteO hover hmove
              hforgetF hpop hwh hdest hcompatD hforgetD hoverD hwriteD hΩ'' ho =>
              injection hs with hp' hf' hα' hτ' hops'
              subst hp' hf' hα' hτ' hops'
              rename_i f_d n'' σ Γ₁ Γ' Ω'₁ v_o π_o Ω'₂ Ω'₃ Ω'₄ Γ_r v_out v_m v_dest π_destR
                Ω'₅ Ωr mC Ω_c Ω_e ΩsC υsC
              obtain rfl : n' = n'' := Nat.succ.inj hn
              subst ho
              obtain ⟨hlenτP, hσlftP, hσtyP, hαsEq, hτsEq⟩ :=
                callPtr_inst_facts hinstΓ hlγΓ hlenα hσlft hlenτ hσty
              have hwargsP : ∀ a ∈ f_d.typeVars, BC.Value.WellFormed D Δ.toBC (σ.applyTy a) := by
                intro a ha
                apply hwargs
                rw [← hτsEq]
                exact List.mem_map.mpr ⟨a, ha, rfl⟩
              let ΩsP : Nat → Env := fun k => match k with
                | 0 => Ω
                | k + 1 => ΩsC k
              have heopP : EvalOp D Δ Γs Ω op
                  (Value.fnPtr f τs_v τ_fn τ_fn_0) (ΩsP 1) := by
                change EvalOp D Δ Γs Ω op (Value.fnPtr f τs_v τ_fn τ_fn_0)
                  (ΩsC 0)
                rw [hstartC]
                exact heop
              have hfreshP : SubstFresh σ f_d Γs
                  (f_d.lifetimes.map σ.applyLft)
                  (f_d.typeVars.map σ.applyTy) (ΩsP (mC + 1)) := by
                rw [hαsEq, hτsEq]
                exact hfreshC
              obtain ⟨hir, -⟩ := ho_c
              obtain ⟨ν', hinj', hagree', hmem'⟩ := hn_c
              obtain ⟨hΓrBC, himgr⟩ : Γ_r.toBC = Γs.toBC ∧
                  Ωr.toBCWithSymbols ν' = Ω''_bc := by
                have h := Set.mem_singleton_iff.mp hmem'
                injection h with _ h₁ h₂
                exact ⟨h₁, h₂⟩
              have hsubX : BC.EnvSubtype D Δ.toBC Γ_r.toBC (Ωr.toBCWithSymbols ν') Ω' := by
                rw [himgr, hΓrBC, hfb']
                exact hwidenFn (himgr ▸ image_bindings_wellFormedF hir.core.wellFormedAndLive ν')
              obtain ⟨hframeR, hvarsR⟩ := hframe_c
              have hL1 : Env.EndableOrNoHard D Δ (Γ_r.killSet {γ}) Ωr := by
                -- TODO(exadt-w3): the caller-frame argument of the former proof (git `HEAD`,
                -- `.exadt/CallPtr_HEAD.lean`, the `hL1` argument of `callPtr_return`) at
                -- `Γ_r.killSet {γ}`: every named binding of the caller frame keeps erased
                -- validity (`hcaller_c`, `CallerTransport` of the operand step) and so has no
                -- hard pending head, except the binding receiving the output, which is
                -- covered (`Value.HardCovered.of_write_noHard`) by the visible output type
                -- (`hsig`, `hcwf`; all its lifetimes live in `toBC(Γ)`); the facts are
                -- established in `toBC(Γ_r.killSet {γ}) = toBC(Γ)` and read in
                -- `Γ_r.killSet {γ}` (`hidden_wf`: the caller's named bindings mention no hidden
                -- lifetime).
                -- The untouched bindings port directly (erased validity in `Γ` through
                -- `CallerTransport` and `ErasedValidTransportH` at `liveWith (Γ_r.killSet {γ})`,
                -- whose live set contains `Γ_r.hidden`). The output binding does not: its
                -- `HardCovered.source` step needs `BC.Subtype` of `v.toBC` below the visible output
                -- type in `Γ_r.killSet {γ}`, read from `toBC(Γ)` by `LftCtx.subtype_of_toBC`,
                -- which needs `v.toBC` free of `Γ_r.hidden`. `v.toBC` is the output of `f`
                -- instantiated at `τs_i = replace_dead(τs_v)`, so this is the missing fact of
                -- `hinstΓ` (`τs_v` mentions no hidden lifetime).
                sorry
              obtain ⟨Γ'', Ω_fin, hpost, hΓ''BC, hifin, ⟨η, hηagree, himgfin⟩, hframefin,
                  hvarsfin⟩ :=
                callPtr_return protectedSymbols hinj' hγΓ hγh hf (hΓrBC.trans hsBC) hir hsubX hvalΩ' hvarsR
                  hL1
              have hrule : EvalStmt D Δ Γ Ω (n' + 1) (.callPtr p op αs ops)
                  (.state .unit Γ'' Ω_fin) :=
                .callPtrBodyReturn (σ := σ) (Ωs := ΩsP) (υs := υsC) (m := mC) (Ω_c := Ω_c)
                  (Ω_e := Ω_e) (γ := γ) rfl rfl hpre' heopP hγlive hdecl hm hminputs hlenτP
                  hσlftP hσtyP (fun k hk op_k h => hchainC k hk op_k h) htypesC hwargsP
                  (hconsΓ f_d hdecl σ hσlft) hfreshP hΓ₁ hentry hΩe hbody hle hplace hwiden
                  hwriteO hover hmove hforgetF hpop hwh hdest hcompatD hforgetD hoverD hwriteD
                  hΩ'' hpost hΓ''BC rfl
              have hmemOut : BC.Outcome.state .unit Γ''.toBC (Ω_fin.toBCWithSymbols η) ∈ Out := by
                rw [hOut, himgfin, hΓ''BC]
                exact Set.mem_singleton _
              refine ⟨.state .unit Γ'' Ω_fin, hrule, ⟨hifin, η, η.injective, hmemOut⟩,
                ⟨η, η.injective, fun s hs => (hηagree s hs).trans (hagree' s hs), hmemOut⟩,
                ⟨?_, hvarsfin⟩⟩
              rw [← hframes₁]
              exact (HFrameTransport.of_plain (FrameTransport.refl _)
                hext.2.2.1.symm.subset).trans (hframeR.trans hframefin)
          | abort hs | nop hs | «return» hs | «break» hs | «continue» hs | assign hs | free hs
          | switchBranch hs | switchFallback hs | «match» hs | loopOutOfFuel hs | loopContinue hs
          | loopExit hs | callPtrOutOfFuel hs | callPtrBodyReturn hs | callPtrBodyStop hs
          | switchSymbolic hs | assignAbort hs => cases hs
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he | free he
  | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he =>
      cases he

end BorrowCheck.LLBCA.Call

end
