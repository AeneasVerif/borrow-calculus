module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FreshCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
public import BorrowCheck.LLBCA.Proofs.Sim.Core.RvalueNamespace
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FreshBelow
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceArguments
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.ReorgFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrReduction
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.LLBCA.Proofs.Sim.Call.FieldLive
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallCarry
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.BC.Proofs.FreshBelowKill
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.BC.Proofs.ReplaceDeadLifetimes
public import BorrowCheck.BC.Proofs.StrongEnd.TrivEq
public import BorrowCheck.BC.Proofs.HR.CallPtrInst
public import BorrowCheck.LLBCA.Proofs.Sim.Call.FnPtrCollapseHctx
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.Stage7Fields

@[expose] public section

namespace BorrowCheck.LLBCA.Call


/-- The frozen-induction interface of a call through a function pointer, the
    exact analogue of `CallFrozenInductionStep` for `Eval-CallPtr`. -/
def CallPtrFrozenInductionStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) : Prop :=
  ∀ {n : Nat},
    (∀ m, m < n → SourceBlockAt D Δ Γ₀ m) →
    ∀ {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env} {p : BC.Place} {op : BC.Operand}
      {αs : List Lifetime} {ops : List BC.Operand} {ν : SymbolId → SymbolId}
      {protectedSymbols : Finset SymbolId} {Out : Set BC.Outcome},
    Function.Injective ν →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.frozen →
    Γ₀.constraints ⊆ Γ.constraints →
    Env.SimInvariant D Δ Γ [] Ω →
    (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    BC.EvalStmt D Δ.toBC Γ (Ω.toBCWithSymbols ν) (.callPtr p op αs ops) Out →
    ∃ out, EvalStmt D Δ Γ Ω n (.callPtr p op αs ops) out ∧
      Outcome.Sim D Δ Out out ∧ Outcome.NamespaceResult ν protectedSymbols Out out ∧
      OutcomeFrame D Δ Γ.frozen Γ₀ Φ Γ Ω out

/-- Dropping a held function pointer: it owns no loan. -/
theorem Env.SimInvariant.drop_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {f : String} {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : Env.SimInvariant D Δ Γ [.fnPtr f τs τ_fn τ_fn_0] Ω) :
    Env.SimInvariant D Δ Γ [] Ω := by
  have hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList [] Ω) := by
    simpa only [Env.consAnonList_nil] using h.varFrozen.of_consAnonList
  have hhid : (Env.consAnonList [Value.fnPtr f τs τ_fn τ_fn_0] Ω).hidden =
      (Env.consAnonList [] Ω).hidden := by
    simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden]
  have hanc7 : ∀ p, p ∈ (Env.consAnonList [] Ω).anchors ↔
      p ∈ (Env.consAnonList [Value.fnPtr f τs τ_fn τ_fn_0] Ω).anchors := fun p => by
    simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds]
  have hp2 := h.hiddenPinned2.stack (fun a => by rw [hhid]) hanc7
  have hacy := h.anchorsAcyclic.stack hanc7
  have hfks2 : Env.FrozenKillStepsHeld2 D Δ Γ 0 (Env.consAnonList [] Ω) := by
    rw [Env.consAnonList_nil]
    exact Env.FrozenKillStepsHeld2.of_consAnon (w := .fnPtr f τs τ_fn τ_fn_0)
      (by simp [Value.hidden]) h.fks2
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc, hhw, hpin, hlinks, hfks, horc, hac⟩ := h
  obtain ⟨hpin', hlinks', hfks'⟩ :=
    Env.selfrefFields_tail (by simp [Value.loans]) (by simp [Value.hidden]) ⟨hpin, hlinks, hfks⟩
  refine Env.SimInvariant.PreFlip.toSimV (hvf := hvf) ?_
  have hK : Env.hctx Γ (Env.consAnonList [] Ω) =
      Env.hctx Γ (Env.consAnonList [Value.fnPtr f τs τ_fn τ_fn_0] Ω) := by
    rw [Env.consAnonList_nil, show Env.consAnonList [Value.fnPtr f τs τ_fn τ_fn_0] Ω =
        Env.consAnon (.fnPtr f τs τ_fn τ_fn_0) Ω from rfl,
      Env.hctx_consAnon_of_hidden_nil (by simp [Value.hidden])]
  refine ⟨⟨?_, by simp only [hK]; exact hanon, ?_⟩, ?_,
    hacyc.tail_consAnonList, ?_,
    hpin', hlinks', hfks',
    horc.consAnonList (held' := []) (Ω' := Ω) (fun _ hp => hp) (fun a => by rw [hhid])
      (by
        rw [Env.consAnonList_nil, show Env.consAnonList [Value.fnPtr f τs τ_fn τ_fn_0] Ω =
            Env.consAnon (.fnPtr f τs τ_fn τ_fn_0) Ω from rfl]
        simp only [Env.hctx_consAnon_of_hidden_nil (by simp [Value.hidden] : (Value.fnPtr f τs τ_fn τ_fn_0).hidden = [])]),
    Env.AnchorsContained.of_subset hac (fun a => by rw [hhid])
      (fun p hp => by
        simpa [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds] using hp)
      (fun b v hm => ⟨b, by
        simp only [Env.consAnonList, Env.bindings_consAnon]
        exact List.mem_cons_of_mem _ hm⟩), hp2, hacy, Env.FrozenKillSteps2W.ofReal hfks2⟩
  · simpa [Env.consAnonList] using
      wf_tail_loanFree hwf (by simp [Value.loans]) (by simp [Value.hidden])
  · exact (hfrozen.stored.consAnonList (held' := []) (Ω' := Ω) (fun _ hp => hp)).toOuterFrozen
      (Env.hctx_frozen_le_of_eq (Env.hctx_consAnon_of_hidden_nil (v := .fnPtr f τs τ_fn τ_fn_0)
        rfl).symm)
  · exact Env.ClosedCycles.tail_consAnonList (held := [Value.fnPtr f τs τ_fn τ_fn_0]) hclosed
  · exact Env.HiddenWf.tail_consAnon (v := .fnPtr f τs τ_fn τ_fn_0) hhw (by simp [Value.hidden])

/-- Mapping the lifetimes without the layout annotations first is absorbed by a lifetime map
    that factors through it. -/
private theorem mapOptLifetimes_noLayout_absorb (g₁ g₂ : Option Lifetime → Option Lifetime)
    (h : (fun α => g₂ (g₁ α)) = g₂) :
    ∀ τ : BC.Value, (τ.mapOptLifetimesNoLayout g₁).mapOptLifetimes g₂ = τ.mapOptLifetimes g₂ := by
  have hv : ∀ α : Option BC.LftVar,
      BC.LftVar.mapFree g₂ (BC.LftVar.mapFree g₁ α) = BC.LftVar.mapFree g₂ α := by
    intro α
    rw [BC.LftVar.mapFree_mapFree]
    exact congrArg (BC.LftVar.mapFree · α) h
  have hC : ∀ C : List BC.LftVarConstraint,
      BC.LftVarConstraint.mapFree g₂ (BC.LftVarConstraint.mapFree g₁ C) =
        BC.LftVarConstraint.mapFree g₂ C := by
    intro C
    rw [BC.LftVarConstraint.mapFree_comp, h]
  intro τ
  induction τ using BC.Value.induct with
  | lit | var | symbolic => simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes]
  | tuple τs ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, hv, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, hv, ih]
  | box τ ih => simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, ih]
  | bot τ _ => simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, hv, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, hv, ihp, ihf]
  | adt T αs τs ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, List.map_map,
        Function.comp_def, hv]
      rw [List.map_congr_left ih]
  | cons T n τs υs _ ihυ =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, List.map_map,
        Function.comp_def]
      rw [List.map_congr_left ihυ]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, List.map_map,
        Function.comp_def, ih, hC]
      rw [List.map_congr_left ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes, ih₀, ih₁]

/-- `replace_dead(Γ, γ, ·)` absorbs EndValue-FnPtr's `{β ↦ ∅ | Γ ⊢ dead(β)}`: both map the
    dead lifetimes of `Γ`, and `replace_dead` also maps `∅`, to `γ`. -/
private theorem replaceDead_endDead (Γ : BC.LftCtx) (γ : Lifetime) (τ : BC.Value) :
    (τ.endDeadLifetimes Γ).replaceDead Γ γ = τ.replaceDead Γ γ := by
  unfold BC.Value.endDeadLifetimes BC.Value.replaceDead
  refine mapOptLifetimes_noLayout_absorb _ _ (funext fun α => ?_) τ
  by_cases h : BC.LftDead Γ α
  · simp only [BC.LftCtx.substDead, h, if_true, BC.LftDead.empty]
  · simp only [h, if_false]

/-- The erased value of a named binding is valid in `Γ ∪ {hidden(Ω), ∅}`. -/
private theorem named_erasedValid {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {y : String} {u : Value} (hi : Env.SimInvariant D Δ Γ [] Ω)
    (hu : (BC.Binder.named y, u) ∈ Ω.bindings) :
    u.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes (Γ.extend Ω.hidden []) := by
  have h := Value.AllValidLifetimes.hctx_iff.mp <| hi.core.wellFormedAndLive.allLive (.named y, u)
    (by simpa only [Env.consAnonList] using hu)
  simpa only [Env.consAnonList] using h.eraseHidden.eraseCyclicSets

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
    {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ : BC.Value}
    (h : X.substSymbols ν = .fnPtr n C τs τ) :
    ∃ n' C' τs' τ', X = .fnPtr n' C' τs' τ' := by
  cases X with
  | fnPtr n' C' τs' τ' => exact ⟨n', C', τs', τ', rfl⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
  | box | adt | cons | bot | symbolic | ifThenElse =>
      simp [BC.Value.substSymbols] at h

/-- The LLBCα values whose BC view is a function-pointer type: function pointers
    and hidden loans. -/
private theorem Value.toBC_eq_fnPtr :
    ∀ {v : Value} {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value}
      {τ : BC.Value}, v.toBC = .fnPtr n C τs τ →
      (∃ f τs_v τ_fn τ_fn_0, v = .fnPtr f τs_v τ_fn τ_fn_0) ∨
      (∃ ℓ α₀ α τ_f ts, v = .mutLoan false ℓ α₀ α τ_f ts) ∨
      (∃ ℓ Α_c α τ_f ts, v = .cyclicMutLoan false ℓ Α_c α τ_f ts) ∨
      (∃ ℓ α w, v = .shrLoan false ℓ α w) ∨
      (∃ ℓ α₀ α τ_p w β₀ β τ_f ts, v = .resLoan false ℓ α₀ α τ_p w false β₀ β τ_f ts) ∨
      (∃ ℓ Α_c β₀ β τ_f ts w, v = .cyclicResLoan false ℓ Α_c β₀ β τ_f ts w)
  | .fnPtr .., _, _, _, _, _ => Or.inl ⟨_, _, _, _, rfl⟩
  | .mutLoan false .., _, _, _, _, _ => Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)
  | .cyclicMutLoan false .., _, _, _, _, _ => Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))
  | .shrLoan false .., _, _, _, _, _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩)))
  | .resLoan false _ _ _ _ _ false .., _, _, _, _, _ =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, rfl⟩))))
  | .cyclicResLoan false .., _, _, _, _, _ =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, _, rfl⟩))))
  | .lit none _, _, _, _, _, h | .lit (some (_, false)) _, _, _, _, _, h | .lit (some (_, true)) _, _, _, _, _, h
  | .var .., _, _, _, _, h | .tuple _, _, _, _, _, h | .mutLoan true .., _, _, _, _, h | .mutBorrow .., _, _, _, _, h
  | .deadMutBorrow .., _, _, _, _, h | .cyclicMutLoan true .., _, _, _, _, h
  | .cyclicMutBorrow .., _, _, _, _, h | .virtualMutLoan .., _, _, _, _, h | .fakeMutLoan .., _, _, _, _, h
  | .pinnedMutBorrow .., _, _, _, _, h
  | .shrLoan true .., _, _, _, _, h | .shrBorrow .., _, _, _, _, h | .deadShrBorrow .., _, _, _, _, h
  | .resBorrow true .., _, _, _, _, h | .resBorrow false .., _, _, _, _, h
  | .activatedResBorrow .., _, _, _, _, h | .cyclicResBorrow .., _, _, _, _, h
  | .resLoan true .., _, _, _, _, h | .resLoan false _ _ _ _ _ true .., _, _, _, _, h
  | .activatedResLoan .., _, _, _, _, h | .cyclicResLoan true .., _, _, _, _, h | .box _, _, _, _, _, h
  | .adt _ _ true .., _, _, _, _, h | .adt _ _ false (some (_, _)) .., _, _, _, _, h
  | .adt _ _ false none .., _, _, _, _, h | .bot .., _, _, _, _, h
  | .ifThenElse _ true .., _, _, _, _, h | .ifThenElse _ false .., _, _, _, _, h => by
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
  | adt _ hv' _ _ _ => subst hv'; simp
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
theorem callPtr_operand_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γw : BC.LftCtx}
    {ν : SymbolId → SymbolId} {Ω Ω₁ : Env} {op : BC.Operand} {v : Value}
    {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ_out : BC.Value}
    (heop : EvalOp D Δ Γ Ω op v Ω₁) (hclosed : Ω.ClosedCycles)
    (hwf : v.WellFormed D Δ Γw ∅) (hvalid : v.AllValidLifetimes Γw)
    (hto : v.toBCWithSymbols ν = .fnPtr n C τs τ_out) :
    ∃ f τs_v τ_fn τ_fn_0, v = .fnPtr f τs_v τ_fn τ_fn_0 ∧ τ_fn.substSymbols ν = .fnPtr n C τs τ_out := by
  obtain ⟨n', C', τs', τ', hX⟩ := BC.Value.substSymbols_eq_fnPtr hto
  have hcopy : ∀ {Ξ : BC.LftCtx} {v₀ : Value}, Copy D Δ Ξ v₀ v →
      ∃ f τs_v τ_fn τ_fn_0, v = .fnPtr f τs_v τ_fn τ_fn_0 := by
    intro Ξ v₀ hc
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := Copy.not_loan hc
    rcases Value.toBC_eq_fnPtr hX with hfn | ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, _, he⟩ |
      ⟨_, _, _, he⟩ | ⟨_, _, _, _, _, _, _, _, _, he⟩ | ⟨_, _, _, _, _, _, _, he⟩
    · exact hfn
    · exact (h₁ _ _ _ _ _ _ he).elim
    · exact (h₂ _ _ _ _ _ _ he).elim
    · exact (h₃ _ _ _ _ he).elim
    · exact (h₄ _ _ _ _ _ _ _ _ _ _ _ he).elim
    · exact (h₅ _ _ _ _ _ _ _ _ he).elim
  have hfn : ∃ f τs_v τ_fn τ_fn_0, v = .fnPtr f τs_v τ_fn τ_fn_0 := by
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
          | cyclicMutBorrow hv | pinnedMutBorrow hv | shrBorrow hv | deadShrBorrow hv | resBorrow hv
          | activatedResBorrow hv | cyclicResBorrow hv | activatedResLoan hv | box hv | bot hv
          | fakeMutLoan hv | cyclicMutLoan hv | shrLoan hv | ifThenElse hv | fnPtr hv => cases hv
      | copy _ _ hc _ => exact hcopy hc
      | lit _ hv _ | literalValue _ hv _ | tuple _ hv | cons _ hv => cases hv
    · subst he
      exact absurd hvalid.2.1 (hwf.2.1 rfl).not_live
  obtain ⟨f, τs_v, τ_fn, τ_fn_0, rfl⟩ := hfn
  exact ⟨f, τs_v, τ_fn, τ_fn_0, rfl, by simpa [Value.toBCWithSymbols, Value.toBC] using hto⟩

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
    G-2; the simulation passes the pointer collapsed along a visible-anchor collapse `ρ`,
    `Value.WellFormed.fnPtr_collapse_hctx`, so that `τs_i` is Eval-CallPtr's
    `replace_dead(Γ.freshBelow γ, γ, ρ(τ⃗_v))`, LLBCα change L6), so BC `Eval-Call` applies to the instantiated function. The final BC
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
    (hi : Env.SimInvariant D Δ Γ [] Ω)
    (hfresh : Γ.fresh γ)
    (hwfv : (Value.fnPtr f τs_v τ_fn τ_fn_0).WellFormed D Δ (Γ.freshBelow γ) ∅)
    (hvalidv : (Value.fnPtr f τs_v τ_fn τ_fn_0).AllValidLifetimes (Γ.freshBelow γ))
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
  have hD : D.WellFormed := hi.core.wellFormedAndLive.declsWf
  have hγΓ : γ ∉ Γ.live := hfresh.1
  obtain ⟨f_d, hdecl, hlenτ, n₀, C₀, τs_fn, τ₀', hτ0, ⟨βs, κs, hβfr, hκlen, hpin0, -⟩,
    hwτfn, hwτs, hsym, hvτs, hmove, -, hstar, hpin1, hwτ0, -⟩ := hwfv
  simp only [Bool.false_eq_true, ↓reduceIte] at hvτs hstar
  have hwf := hD.funDecl hdecl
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
      (hmτs.trans hinlen.symm) hlγlive ?_ ?_ hcons ?_ ?_ ?_ hstart₁.symm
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
      obtain ⟨βs', τ'_j, -, hτ'eq, -, hmv, -, -⟩ := hstar γ'' hfr'' j τ₀ h₀
      subst hτ'eq
      exact isMoveable_replaceDead_transfer (hmv hmc)
    · intro j τ_j hget hcc
      obtain ⟨τ₀, h₀, rfl⟩ := hτs_iget j τ_j hget
      obtain ⟨γ'', hγ''⟩ := BC.Lifetime.exists_fresh (Γ.freshBelow γ).lifetimes
      have hfr'' : (Γ.freshBelow γ).fresh γ'' := BC.LftCtx.fresh_iff.mpr (fun hl =>
        hγ'' (by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hl)))
      obtain ⟨βs', τ'_j, -, hτ'eq, -, -, hcp, -⟩ := hstar γ'' hfr'' j τ₀ h₀
      subst hτ'eq
      exact copyable_replaceDead_transfer (hcp hcc)
    · intro j τ_j hget hfc
      obtain ⟨τ₀, h₀, rfl⟩ := hτs_iget j τ_j hget
      obtain ⟨γ'', hγ''⟩ := BC.Lifetime.exists_fresh
        ((Γ.freshBelow γ).lifetimes ∪ τ₀.allLifetimes)
      simp only [Finset.mem_union, not_or] at hγ''
      have hfr'' : (Γ.freshBelow γ).fresh γ'' := BC.LftCtx.fresh_iff.mpr (fun hl =>
        hγ''.1 (by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hl)))
      obtain ⟨βs', τ'_j, hβ', hτ'eq, -, -, -, hforg⟩ := hstar γ'' hfr'' j τ₀ h₀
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

private theorem image_bindings_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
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
      exact ((hv.weak hw.declsWf).toBC).substSymbols
        (BC.Value.ClosedIn.toLCv (hv.weak hw.declsWf).toBC_closed) σ

private theorem image_bindings_wellFormedF {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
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
      exact ((hv.weak hw.declsWf).toBCWF).substSymbols σ

private theorem image_bindings_lcv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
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

private theorem image_bindings_closed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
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
          obtain ⟨τ', hτ'⟩ := BC.Value.existsEndLifetimes hD Ξ p.2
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
          obtain ⟨q', hq⟩ := BC.Value.existsEndLifetimes hD Ξ q.2 hwqF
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

/-- **The reorganization after `Eval-CallPtr`**: end `γ`, then widen the
    written output to the visible output type at `Γ`. The widening is given on
    the BC image, at `Γ.freshBelow γ`, under an injective symbol map `ν'`; the
    final image is taken under a permutation agreeing with `ν'` on the symbols
    of `S`. Ending `γ` before widening means that the endability premise
    concerns the environment produced by the call itself, and so does R1′ under a non-endable
    root (`hR1'`, `Env.VisibleHiddenProtIfHard`), which the pin premises of the End need. -/
theorem callPtr_return {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {γ : Lifetime}
    {Ω'' : Env} {ν' : SymbolId → SymbolId} {Ω' : BC.Env} (S : Finset SymbolId)
    (hinj' : Function.Injective ν')
    (hfresh : Γ.fresh γ) (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hi : Env.SimInvariant D Δ (Γ.freshBelow γ) [] Ω'')
    (hwiden : BC.EnvSubtype D Δ.toBC (Γ.freshBelow γ) (Ω''.toBCWithSymbols ν') Ω')
    (hvalid : BC.Env.AllValidLifetimes Γ Ω')
    (hv : ∀ q ∈ Ω''.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hL1 : Env.EndableOrNoHard D Δ Γ (Env.hctx Γ Ω'') Ω'')
    (hR1' : Env.VisibleHiddenProtIfHard D Δ Γ Ω'') :
    ∃ Ω_fin, Reorg D Δ (Γ.freshBelow γ) Ω'' Γ Ω_fin ∧ Env.SimInvariant D Δ Γ [] Ω_fin ∧
      (∃ η : Equiv.Perm SymbolId, (∀ s ∈ S, η s = ν' s) ∧ Ω_fin.toBCWithSymbols η = Ω') ∧
      FrameTransport Ω''.outFrames Ω_fin.outFrames ∧
      (∀ q ∈ Ω_fin.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) ∧
      ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ (Γ.freshBelow γ).frozen) →
          (∀ k, Γ₀.frozen ⊆ Φ k) → Env.KillCarry D Δ L Φ (Γ.freshBelow γ) Ω'' Γ Ω_fin := by
  have hD := hi.core.wellFormedAndLive.declsWf
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinj' (Ω''.symbols ∪ S)
  have hinput : Ω''.toBCWithSymbols η = Ω''.toBCWithSymbols ν' :=
    Ω''.toBCWithSymbols_congr_of_symbols (fun s hs => hη s (Finset.mem_union_left _ hs))
  rw [← hinput] at hwiden
  have hwiden₀ := envSubtype_substSymbols' η.symm hD
    (image_bindings_wellFormed hi.core.wellFormedAndLive η)
    (image_bindings_closed hi.core.wellFormedAndLive η) hwiden
  rw [toBCWithSymbols_perm_pullback] at hwiden₀
  have hvalidΓ : BC.Env.AllValidLifetimes Γ (Ω'.substSymbols η.symm) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (allValidLifetimes_substSymbols η.symm Γ q.2).mpr (hvalid q hq)
  have hk := BC.LftCtx.killSet_freshBelow hfresh.1
  obtain ⟨Ω_end, hend⟩ :=
    bcEnv_exists_endLifetimes (D := D) hD ((Γ.freshBelow γ).killSet {γ}) Ω''.toBC
      (by simpa only [Env.toBCWithSymbols_id, Env.consAnonList_nil] using
        image_bindings_wellFormedF hi.core.wellFormedAndLive id)
  obtain ⟨Ω_e, hre, hie, htoe, hve, hfe, hke⟩ :=
    reorganization_endLifetimes_frameTransport_of (Γ₀ := Γ₀) (Γ := Γ.freshBelow γ) hf hi
      (BC.LftCtx.noOutliveFrozen_freshBelow hfresh.1) (by rw [hk]; exact hL1) hend hv
      (by rw [hk]; exact hR1')
  have hctx : (Γ.freshBelow γ).endLifetimes {γ} = Γ := hk
  rw [hctx] at hre hie hke
  have hsubΓ : BC.EnvSubtype D Δ.toBC Γ Ω_e.toBC (Ω'.substSymbols η.symm) := by
    rw [htoe, ← hk]
    refine envSubtype_endLifetimes hD (BC.EndCtx.of_killSet _ _) ?_ ?_
      hwiden₀ hend ?_
    · simpa only [Env.toBCWithSymbols_id] using
        image_bindings_wellFormedF hi.core.wellFormedAndLive id
    · simpa only [Env.toBCWithSymbols_id] using
        image_bindings_closed hi.core.wellFormedAndLive id
    · intro q hq
      rw [hk]
      exact BC.Value.AllValidLifetimes.noLifetimeFor (hvalidΓ q hq)
  obtain ⟨bs, hrb, hs, hiw, hb⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hie hsubΓ hvalidΓ hD
  have hout : (Ω_e.withCurFrame bs).outFrames = Ω_e.outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1)) (Env.afterCurFrame_withCurFrame Ω_e bs)
  have hrw : Reorg D Δ Γ Ω_e Γ (Ω_e.withCurFrame bs) :=
    Reorg.single (.subtype rfl hs hiw.core.wellFormedAndLive.allLive)
  refine ⟨Ω_e.withCurFrame bs, hre.trans hrw, hiw,
    ⟨η, fun s hs => hη s (Finset.mem_union_right _ hs), ?_⟩, ?_,
    envSubtype_preserves_var_frozen hs hve, fun L hL hΦ => ?_⟩
  · simp only [Env.toBCWithSymbols, hb, env_substSymbols_perm_symm]
  · rw [hout]
    exact hfe
  · exact (hke L hL hΦ).trans (Env.KillCarry.of_outFrames_eq hout (fun a ha => by
      rwa [EnvSubtype.hidden_eq hs] at ha) fun q hq => by rwa [RetargetedBindings.anchors_eq hrb])


/-- `Value.NoHardPendingIn` in the intersection of two contexts. -/
private theorem Value.NoHardPendingIn.inter {A B C : BC.LftCtx}
    (hl : ∀ a, BC.LftLive A a → BC.LftLive B a → BC.LftLive C a) {v : Value}
    (h₁ : v.NoHardPendingIn A) (h₂ : v.NoHardPendingIn B) : v.NoHardPendingIn C := by
  rw [← Value.hardCountIn_eq_zero_iff_noHard, Value.hardCountIn_eq_zero] at h₁ h₂ ⊢
  exact fun a ha => hl a (h₁ a ha) (h₂ a ha)

/-- Proof-only: every hard head of `v`, at every position, is live in `Γ`, as checked by
    `Value.HardHeadLive`: the initial lifetime of a pinned mutable borrow is exempt, since
    ReorgEnd-PinnedMutableBorrow-Kill ends such a borrow through its pinned link. -/
def _root_.BorrowCheck.LLBCA.Value.HardHeadsLive (Γ : BC.LftCtx) (v : Value) : Prop :=
  ∀ P c, Read v P c → c.HardHeadLive Γ

theorem _root_.BorrowCheck.LLBCA.Value.HardHeadsLive.hardHeadLive {Γ : BC.LftCtx} {v : Value}
    (h : v.HardHeadsLive Γ) : v.HardHeadLive Γ :=
  h [] v (.base rfl rfl)

theorem _root_.BorrowCheck.LLBCA.Value.HardHeadsLive.childAt {Γ : BC.LftCtx} {v c : Value}
    {e : PathElem}
    (h : v.HardHeadsLive Γ) (hc : v.childAt e = some c) : c.HardHeadsLive Γ :=
  fun P d hr => h (e :: P) d (Read.cons_iff.mpr ⟨c, hc, hr⟩)

theorem _root_.BorrowCheck.LLBCA.Value.NoHardPendingIn.hardHeadsLive {Γ : BC.LftCtx} {v : Value}
    (h : v.NoHardPendingIn Γ) : v.HardHeadsLive Γ :=
  fun _ _ hr => (h.read hr).hardHeadLive

/-- A mutable borrow whose kill-step holds in `C`: its content is to be covered on its own. -/
private def _root_.BorrowCheck.LLBCA.Value.KillHead (D : BC.DeclCtx) (Δ : TyVarCtx) (C : BC.LftCtx) (c : Value) : Prop :=
  ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
    c = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∧ BC.Subtype D Δ.toBC (C.kill (some α₀)) ∅ w.toBC τ_p

/-- Covered by endable sources node by node: a node whose BC view is forgettable is covered by it;
    every other node read along a path crossing no forgettability source, below no node whose BC
    view is forgettable, has its hard head live, is covered, or is a mutable borrow covered by its
    kill-step, but at and below `S` (if any), where the node at `S` is covered; the content of every
    forgettability source is covered. -/
private theorem Value.HardCovered.of_nodes {D : BC.DeclCtx} {Δ : TyVarCtx} {C : BC.LftCtx}
    {v : Value} (S : Option PathElems)
    (hS : ∀ T c, S = some T → Read v T c → c.HardCovered D Δ C)
    (hF : ∀ P c e d, Read v P c → c.forgetSourceAt e = some d → d.HardCovered D Δ C)
    (h : ∀ P c, Read v P c → v.ForgetFreeAlong P → (∀ T, S = some T → ¬ T <+: P) →
      (∀ P₁ P₂ d, P = P₁ ++ P₂ → P₂ ≠ [] → Read v P₁ d →
        ¬ ∃ Α inside, BC.Forgettable D Δ.toBC C Α inside d.toBC) →
      c.HardHeadLive C ∨ c.HardCovered D Δ C ∨ c.KillHead D Δ C) :
    v.HardCovered D Δ C := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v S with
  | h n ih =>
      subst hsize
      by_cases hfv : ∃ Α inside, BC.Forgettable D Δ.toBC C Α inside v.toBC
      · obtain ⟨Α, inside, hf⟩ := hfv
        exact .forgettable hf
      have hcons : ∀ {e : PathElem} {c : Value} {P : PathElems} {d : Value}, v.childAt e = some c →
          Read c P d → Read v (e :: P) d := fun hc hr => Read.cons_iff.mpr ⟨_, hc, hr⟩
      have hnf0 : ∀ P₁ P₂ d, ([] : PathElems) = P₁ ++ P₂ → P₂ ≠ [] → Read v P₁ d →
          ¬ ∃ Α inside, BC.Forgettable D Δ.toBC C Α inside d.toBC := by
        intro P₁ P₂ d hP hne
        exact absurd (List.append_eq_nil_iff.mp hP.symm).2 hne
      /- a child: the content of a forgettability source, or covered by induction -/
      have hchild : ∀ {e : PathElem} {c : Value} (S' : Option PathElems), v.childAt e = some c →
          (∀ T d, S' = some T → Read c T d → d.HardCovered D Δ C) →
          (∀ P d, Read c P d → (∀ T, S' = some T → ¬ T <+: P) →
            ∀ T, S = some T → ¬ T <+: e :: P) →
          c.HardCovered D Δ C := by
        intro e c S' hc hS' hT
        cases hs : v.forgetSourceAt e with
        | some d =>
            obtain rfl : d = c :=
              Option.some.inj ((Value.childAt_of_forgetSourceAt hs).symm.trans hc)
            exact hF [] v e d (.base rfl rfl) hs
        | none =>
            refine ih (sizeOf c) (Value.sizeOf_childAt hc) S' hS'
              (fun P c' e' d' hr hs' => hF (e :: P) c' e' d' (hcons hc hr) hs')
              (fun P d hr hfr hn hnf => h (e :: P) d (hcons hc hr)
                ⟨hs, fun c' hc' => by rw [hc] at hc'; cases hc'; exact hfr⟩ (hT P d hr hn)
                ?_) rfl
            intro P₁ P₂ d' hP hne hr₁
            cases P₁ with
            | nil =>
                obtain rfl : d' = v := Read.det hr₁ (.base rfl rfl)
                exact hfv
            | cons e₁ P₁ =>
                simp only [List.cons_append, List.cons.injEq] at hP
                obtain ⟨rfl, hP⟩ := hP
                obtain ⟨c₁, hc₁, hr₁'⟩ := Read.cons_iff.mp hr₁
                obtain rfl : c₁ = c := Option.some.inj (hc₁.symm.trans hc)
                exact hnf P₁ P₂ d' hP hne hr₁'
      cases S with
      | none =>
          rcases h [] v (.base rfl rfl) trivial (fun _ h => by cases h) hnf0 with hh | hc |
              ⟨ℓ, α₀, α, τ_p_0, τ_p, w, rfl, hk⟩
          · exact .node hh fun e c hc =>
              hchild none hc (fun _ _ h => by cases h) fun _ _ _ _ _ h => by cases h
          · exact hc
          · exact .killStep rfl hk
              (hchild (e := .deref) none rfl (fun _ _ h => by cases h) fun _ _ _ _ _ h => by cases h)
      | some T =>
          cases T with
          | nil => exact hS [] v rfl (.base rfl rfl)
          | cons e₀ T =>
              have hroot : ∀ T', some (e₀ :: T) = some T' → ¬ T' <+: [] := fun T' hT' hp => by
                cases hT'
                exact List.cons_ne_nil _ _ (List.prefix_nil.mp hp)
              rcases h [] v (.base rfl rfl) trivial hroot hnf0 with hh | hc | ⟨ℓ, α₀, α, τ_p_0,
                  τ_p, w, rfl, hk⟩
              · refine .node hh fun e c hc => ?_
                by_cases he : e = e₀
                · subst he
                  exact hchild (some T) hc
                    (fun T' d hT' hr => hS (e :: T') d (by cases hT'; rfl) (hcons hc hr))
                    fun P d hr hn T' hT' hp => by
                      cases hT'
                      exact hn T rfl (List.cons_prefix_cons.mp hp).2
                · exact hchild none hc (fun _ _ h => by cases h)
                    fun P d hr _ T' hT' hp => by
                      cases hT'
                      exact he (List.cons_prefix_cons.mp hp).1.symm
              · exact hc
              · refine .killStep rfl hk ?_
                by_cases he : PathElem.deref = e₀
                · subst he
                  exact hchild (e := .deref) (some T) rfl
                    (fun T' d hT' hr => hS (.deref :: T') d (by cases hT'; rfl) (hcons rfl hr))
                    fun P d hr hn T' hT' hp => by
                      cases hT'
                      exact hn T rfl (List.cons_prefix_cons.mp hp).2
                · exact hchild (e := .deref) none rfl (fun _ _ h => by cases h)
                    fun P d hr _ T' hT' hp => by
                      cases hT'
                      exact he (List.cons_prefix_cons.mp hp).1.symm

/-- A typed container blocking a child `toBC` does not convert is a content container: an
    unfolded ADT value converts its fields. -/
private theorem Value.IsTypedContainer.isContentContainer_of_blocked {y c : Value} {e : PathElem}
    (h : y.IsTypedContainer) (hc : y.childAt e = some c) (hv : y.visibleChildAt e = none) :
    y.IsContentContainer := by
  cases y with
  | adt T n cons =>
      cases cons with
      | false => trivial
      | true => cases e <;> simp_all [Value.childAt, Value.visibleChildAt]
  | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow => trivial
  | _ => simp [Value.IsTypedContainer] at h

/-- A path visible all along enters, at each of its nodes, a child that `toBC` converts. -/
private theorem Value.VisibleAlong.visibleChildAt_of_read {v y : Value} :
    ∀ {Q : PathElems} {e : PathElem} {R : PathElems}, v.VisibleAlong (Q ++ e :: R) →
      Read v Q y → ∃ c, y.visibleChildAt e = some c
  | [], e, R, hv, hr => by
      obtain rfl : y = v := Read.det hr (.base rfl rfl)
      obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hv
      exact ⟨c, hc⟩
  | e' :: Q, e, R, hv, hr => by
      obtain ⟨c, hc, hv'⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      obtain rfl : c' = c :=
        Option.some.inj (hc'.symm.trans (Value.childAt_of_visibleChildAt hc))
      exact Value.VisibleAlong.visibleChildAt_of_read hv' hr'

/-- A path crossing no forgettability source enters no forgettability source on the way. -/
private theorem Value.ForgetFreeAlong.forgetSourceAt_none :
    ∀ {v y : Value} {Q R : PathElems} {e : PathElem},
      v.ForgetFreeAlong (Q ++ e :: R) → Read v Q y → y.forgetSourceAt e = none
  | v, y, [], R, e, hf, hr => by
      obtain rfl : y = v := Read.det hr (.base rfl rfl)
      exact hf.1
  | v, y, e' :: Q, R, e, hf, hr => by
      obtain ⟨c, hc, hrest⟩ := Read.cons_iff.mp hr
      exact Value.ForgetFreeAlong.forgetSourceAt_none (hf.2 c hc) hrest

/-- The hard heads of a value frozen in `Γ₀` are live in a context where `Γ₀`'s frozen
    lifetimes are. -/
private theorem Value.Frozen.hardHeadLive_of {Γ₀ Γh : BC.LftCtx} {u : Value} (h : u.Frozen Γ₀)
    (hl : ∀ a ∈ Γ₀.frozen, BC.LftLive Γh a) : u.HardHeadLive Γh := by
  cases u with
  | mutLoan => exact hl _ h.1
  | mutBorrow => exact hl _ h.1
  | resLoan => exact ⟨fun _ => hl _ h.1, hl _ h.2.2.1⟩
  | resBorrow => exact ⟨hl _ h.1, hl _ h.2.2.1⟩
  | cyclicResLoan => exact hl _ h.1
  | cyclicResBorrow => exact hl _ h.1
  | lit | var | tuple | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResLoan | activatedResBorrow | box | adt | bot | fnPtr | ifThenElse => trivial

/-- **BC→LLBCα simulation of `Eval-CallPtr`**, reduced to the simulation of
    `Eval-Call`: the pointer operand is evaluated in `Γ`, a fresh `γ` is put below the
    live lifetimes (`Γ.freshBelow γ`), the call of `f` instantiated with the
    `replace_dead` instances of the stored type arguments, collapsed along a visible-anchor
    collapse `ρ` (LLBCα change L6; lemma FPB, `Value.WellFormed.fnPtr_collapse_hctx`), is
    simulated there, and `γ` is ended after the call (`callPtr_return`). -/
theorem callPtr_frozen_induction_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hcall : CallFrozenInductionStep D Δ Γ₀) :
    CallPtrFrozenInductionStep D Δ Γ₀ := by
  intro n hLower Γ Φ Ω p op αs ops ν protectedSymbols Out hinj hty hf hc hi hv hbc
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
            BC.Values.allLifetimes τs' ∪ τ_dest.allLifetimes ∪ Ω.hidden.toFinset)
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, not_or,
            not_exists, not_and, List.mem_toFinset] at hγ
          obtain ⟨⟨⟨⟨hγΓ, hγυ⟩, hγτ'⟩, hγdest⟩, hγX⟩ := hγ
          have hfresh : Γ.fresh γ := BC.LftCtx.fresh_iff.mpr hγΓ
          obtain ⟨hpre, hiγ⟩ := reorganization_freshBelow_sim hfresh hγX hi
          have hopγ := callPtr_bc_op_transfer (γ := γ) hi hstart hop
          obtain ⟨Ωl, vl, hl0, hchain, hstages, htypes, -⟩ :=
            arguments_sim_framed_namespace (Γ := Γ.freshBelow γ) (ops := [op]) (Ωr := Ωs)
              (υr := fun _ => BC.Value.fnPtr nfn C τs τ_fnout)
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
          have hwfv : (vl 0).WellFormed D Δ
              (Env.hctx (Γ.freshBelow γ) (Env.consAnonList [vl 0] (Ωl 1))) ∅ :=
            held_value_wellFormed hinv₁ (List.mem_singleton_self _)
          have hvalidv : (vl 0).AllValidLifetimes
              ((Γ.freshBelow γ).extend (Env.consAnonList [vl 0] (Ωl 1)).hidden []) :=
            Value.AllValidLifetimes.hctx_iff.mp <| hinv₁.core.wellFormedAndLive.allLive (.anon, vl 0)
              (by rw [Env.bindings_consAnonList]; exact List.mem_append_left _ (by simp))
          obtain ⟨f, τs_v, τ_fn, τ_fn_0, hvl, hτfn⟩ :=
            callPtr_operand_fnPtr heop
              (by simpa only [Env.consAnonList_nil] using hiγ.closedCycles) hwfv
              (Value.AllValidLifetimes.hctx_iff.mpr hvalidv)
              (htypes 0 (by simp))
          rw [hvl] at hwfv hvalidv hinv₁ heop
          have hD : D.WellFormed := hi.core.wellFormedAndLive.declsWf
          have hτfnv : τ_fn.AllValidLifetimes (Γ.freshBelow γ) :=
            BC.Value.AllValidLifetimes.monoLive (fun _ h => Finset.mem_insert_of_mem h)
              ((allValidLifetimes_substSymbols ν Γ τ_fn).mp (hτfn ▸ evalOp_value_allValid hop
                (hstart ▸ Env.SimInvariant.image_allValid hi ν)))
          -- L6: the type arguments are read through a visible-anchor collapse `ρ` of `Ω`
          obtain ⟨ρ, hρ, -, -⟩ := Env.visibleAnchorCollapse_exists
            (Γ := Γ.freshBelow γ) (Ω := Ω) (fun x hx hxh => by
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact hγX hxh
              · exact hi.hiddenWf.not_live x hxh hx)
          have hAP := EvalOp.anchorPair_iff_fnPtr heop rfl hD
            (by simpa only [Env.consAnonList_nil] using hiγ.core.wellFormedAndLive.bindingsWf)
          obtain ⟨hwfE, hvalidE⟩ := Value.WellFormed.fnPtr_collapse_hctx hD hρ hAP
            hinv₁.hiddenWf.1 (fun x hx hxh => hinv₁.hiddenWf.not_live x hxh hx) hwfv hvalidv
            hτfnv
          have hi₁ := Env.SimInvariant.drop_fnPtr hinv₁
          have hv₁ : ∀ q ∈ (Ωl 1).bindings, ∀ {P name w}, Read q.2 P (.var name w) →
              w.Frozen Γ₀ := by
            intro q hq P name w hr
            apply hvars₁ q _ hr
            rw [Env.bindings_consAnonList]
            exact List.mem_append_right _ hq
          obtain ⟨lγ, τs_i, Ω''_bc, hinst, hlγ, hbcCall, hcons, hwidenFn, hvalΩ', hsig, hcwf⟩ :=
            callPtr_bc_reduction hi hfresh hwfE hvalidE hτfn hstart himg₁ hop hαlen hαlive
              hτs' hτout hclosed hsat hlivek hliveout hmτs hmops hops
              hargs hacc hforget hcompat hwrite hγυ
              (fun τ hτ hm => hγτ' (BC.Values.mem_foldl_allLifetimes hτ hm)) hγdest
          simp only [List.map_map, Function.comp_def, replaceDead_endDead] at hinst
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsymv, -⟩ := hwfv
          have hτsym : ∀ τ ∈ τs_i, τ.symbols = ∅ := by
            intro τ hτ
            rw [hinst] at hτ
            obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
            rw [BC.Value.replaceDead, BC.Value.symbols_mapOptLifetimes,
              BC.Value.substLifetimes_eq_mapOpt, BC.Value.symbols_mapOptLifetimes]
            exact hsymv τ₀ h₀
          have hinstρ : τs_i = (τs_v.map (BC.Value.substLifetimes ρ)).map
              (BC.Value.replaceDead (Γ.freshBelow γ) γ) := by
            rw [hinst, List.map_map]
            rfl
          have hρget : ∀ (j : Nat) (τ : BC.Value), τs_v[j]? = some τ →
              (τs_v.map (BC.Value.substLifetimes ρ))[j]? = some (τ.substLifetimes ρ) :=
            fun j τ h => by rw [List.getElem?_map, h]; rfl
          obtain ⟨out, he_c, ho_c, hn_c, hframe_c, hcaller_c⟩ :=
            hcall hLower (Γ := Γ.freshBelow γ) (Φ := Φ) (protectedSymbols := protectedSymbols) hinj
              hτsym hty hf (fun c hc' => Finset.mem_union_left _ (hc hc')) hi₁ hv₁ hbcCall
          have hγlive : BC.LftLive (Γ.freshBelow γ) γ := Finset.mem_insert_self _ _
          cases he_c with
          | callOutOfFuel hs hn ho => exact absurd hn (by omega)
          | callBodyStop hs hn hdecl hlenα hlenτ hwargs hm hminputs hσlft hσty hstartC
              hchainC htypesC hfreshC hΓ₁ hentry hΩe hbody hstop =>
              injection hs with hp' hf' hα' hτ' hops'
              subst hp' hf' hα' hτ' hops'
              rename_i f_d n'' σ Γ₁ mC Ω_c Ω_e ΩsC υsC
              obtain rfl : n' = n'' := Nat.succ.inj hn
              obtain ⟨hlenτP, hσlftP, hσtyP, hαsEq, hτsEq⟩ :=
                callPtr_inst_facts hinstρ hlγ hlenα hσlft hlenτ hσty
              have hwargsP : ∀ a ∈ f_d.typeVars, BC.Value.WellFormed D Δ.toBC (σ.applyTy a) := by
                intro a ha
                apply hwargs
                rw [← hτsEq]
                exact List.mem_map.mpr ⟨a, ha, rfl⟩
              let ΩsP : Nat → Env := fun k => match k with
                | 0 => Ω
                | k + 1 => ΩsC k
              have heopP : EvalOp D Δ (Γ.freshBelow γ) Ω op (Value.fnPtr f τs_v τ_fn τ_fn_0)
                  (ΩsP 1) := by
                change EvalOp D Δ (Γ.freshBelow γ) Ω op (Value.fnPtr f τs_v τ_fn τ_fn_0) (ΩsC 0)
                rw [hstartC]
                exact heop
              have hfreshP : SubstFresh σ f_d (Γ.freshBelow γ) (f_d.lifetimes.map σ.applyLft)
                  (f_d.typeVars.map σ.applyTy) (ΩsP (mC + 1)) := by
                rw [hαsEq, hτsEq]
                exact hfreshC
              have hrule : EvalStmt D Δ Γ Ω (n' + 1) (.callPtr p op αs ops) out :=
                .callPtrBodyStop (σ := σ) (ρ := ρ) (Ωs := ΩsP) (υs := υsC) (m := mC) (Ω_c := Ω_c)
                  (Ω_e := Ω_e) (γ := γ) rfl rfl hpre heopP hγlive hdecl hm hminputs
                  (by simpa using hlenτP)
                  hσlftP hρ
                  (fun j a τ h₁ h₂ => hσtyP j a _ h₁ (hρget j τ h₂))
                  (fun k hk op_k h => hchainC k hk op_k h) htypesC hwargsP
                  (hcons f_d hdecl σ hσlft) hfreshP hΓ₁ hentry hΩe hbody hstop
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
              hforgetF hpop hdest hcompatD hforgetD hoverD hwriteD hΩ'' ho =>
              injection hs with hp' hf' hα' hτ' hops'
              subst hp' hf' hα' hτ' hops'
              rename_i f_d n'' σ Γ₁ Γ' Ω'₁ v_o π_o Ω'₂ Ω'₃ Ω'₄ v_out v_dest π_destR Ω'₅ Ωr mC Ω_c
                Ω_e ΩsC υsC
              obtain rfl : n' = n'' := Nat.succ.inj hn
              subst ho
              obtain ⟨hlenτP, hσlftP, hσtyP, hαsEq, hτsEq⟩ :=
                callPtr_inst_facts hinstρ hlγ hlenα hσlft hlenτ hσty
              have hwargsP : ∀ a ∈ f_d.typeVars, BC.Value.WellFormed D Δ.toBC (σ.applyTy a) := by
                intro a ha
                apply hwargs
                rw [← hτsEq]
                exact List.mem_map.mpr ⟨a, ha, rfl⟩
              let ΩsP : Nat → Env := fun k => match k with
                | 0 => Ω
                | k + 1 => ΩsC k
              have heopP : EvalOp D Δ (Γ.freshBelow γ) Ω op (Value.fnPtr f τs_v τ_fn τ_fn_0)
                  (ΩsP 1) := by
                change EvalOp D Δ (Γ.freshBelow γ) Ω op (Value.fnPtr f τs_v τ_fn τ_fn_0) (ΩsC 0)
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
                exact hwidenFn (himgr ▸ image_bindings_wellFormedF hir.core.wellFormedAndLive ν')
              obtain ⟨hframeR, hvarsR, hkc_c⟩ := hframe_c
              obtain ⟨Ω_fin, hpost, hifin, ⟨η, hηagree, himgfin⟩, hframefin, hvarsfin, hkfin⟩ :=
                callPtr_return (Φ := Φ) protectedSymbols hinj' hfresh hf hir hsubX hvalΩ' hvarsR
                  (by
                    /- every named binding of the caller's frame has no hard head dead in `Γ`,
                       except for the binding receiving the output, which is covered by the
                       output's BC supertype, the visible output type (all its lifetimes live) -/
                    intro x u' hmem
                    /- after the call, `u'` has no hard head dead in
                       `Γ.freshBelow γ ∪ hidden(Ωr)`: a hard head dead in `Γ ∪ hidden(Ωr)` is `γ` -/
                    have hmemR : (BC.Binder.named x, u') ∈
                        (Env.consAnonList [] Ωr).bindings := by
                      simpa only [Env.consAnonList] using Env.mem_bindings_of_mem_curFrame hmem
                    have hu'V := hir.core.wellFormedAndLive.allLive _ hmemR
                    simp only [Env.consAnonList] at hu'V
                    have hu'B : u'.NoHardPendingIn (Env.hctx (Γ.freshBelow γ) Ωr) :=
                      Value.AllValidLifetimes.noHardPendingIn (Value.AllValidLifetimes.hctx_iff.mpr
                        (Value.AllValidLifetimes.hctx_iff.mp hu'V))
                    obtain ⟨u, hu, u_m, htu, hcase⟩ := hcaller_c hmem
                    have hmemΩ : (BC.Binder.named x, u') ∈ Ωr.bindings :=
                      Env.mem_bindings_of_mem_curFrame hmem
                    have hu'W := hir.core.wellFormedAndLive.bindingsWf _ hmemR
                    simp only [Env.consAnonList] at hu'W
                    have hXnl' : ∀ x ∈ Ωr.hidden, x ∉ (Γ.freshBelow γ).live := fun x hx =>
                      hir.hiddenWf.not_live x (by simpa [Env.consAnonList] using hx)
                    /- ending `γ` weakens the context -/
                    have hle : BC.Ctx.Le (Env.hctx (Γ.freshBelow γ) Ωr)
                        (Env.hctx Γ Ωr) := by
                      have h := BC.Ctx.Le.killSet_self (Γ.freshBelow γ) {γ}
                      rw [BC.LftCtx.killSet_freshBelow hfresh.1] at h
                      exact Env.hctx_le (BC.Ctx.Le.extend_nil_mono h hXnl'
                        fun x hx hl => hXnl' x hx (Finset.mem_insert_of_mem hl))
                        fun _ _ h _ => .inl h
                    have hlΓ : ∀ a, BC.LftLive (Env.hctx (Γ.freshBelow γ) Ωr) a →
                        a ≠ γ → BC.LftLive (Env.hctx Γ Ωr) a := by
                      intro a ha hne
                      rcases (Env.hctx_live_mem_iff _ _ a).1 ha with h | h
                      · rcases Finset.mem_insert.mp h with h | h
                        · exact absurd h hne
                        · exact (Env.hctx_live_mem_iff _ _ a).2 (.inl h)
                      · exact (Env.hctx_live_mem_iff _ _ a).2 (.inr h)
                    /- `γ` is fresh for the caller: it is no initial lifetime of `u_m` -/
                    have hγm : γ ∉ u_m.initLfts := by
                      obtain ⟨u₀, hu₀, ht₀⟩ := EvalOp.callerTransport heop hu
                      have hval := htu _ (ht₀ _ (named_erasedValid hi
                        (Env.mem_bindings_of_mem_curFrame hu₀)))
                      intro hm
                      have hl := Value.initLfts_live _ hval γ (by
                        rwa [Value.initLfts_eraseCyclicSets,
                          Value.initLfts_eraseHiddenLoanLifetimes])
                      rcases (BC.LftCtx.extend_nil_live Γ Ω.hidden γ).1 hl with h | h
                      · exact hγΓ h
                      · exact hγX h
                    /- a node visible in `u'`, outside the write, has its own initial lifetimes in
                       those of `u_m` -/
                    have hown : ∀ {Pc : PathElems} {c : Value}, Read u' Pc c →
                        u'.VisibleAlong Pc →
                        (NamedView (Γ.freshBelow γ).live u_m u' ∨
                          ∃ u_c P w, NamedView (Γ.freshBelow γ).live u_m u_c ∧ Write u_c P w u' ∧
                            ¬ P <+: Pc) →
                        γ ∉ c.ownInitLfts := by
                      intro Pc c hr hvis hcase' hm
                      rcases hcase' with hv | ⟨u_c, P, w, hv, hwr, hn⟩
                      · exact hv.not_mem_initLfts hγlive hγm
                          (Read.initLfts_subset hr hvis (Value.ownInitLfts_subset_initLfts c hm))
                      · have hvis_c : u_c.VisibleAlong Pc :=
                          (hwr.visibleAlong_iff Pc fun e S h => hn ⟨e :: S, h.symm⟩).mp hvis
                        apply hv.not_mem_initLfts hγlive hγm
                        rcases hwr.read_cases hr with ⟨-, hs⟩ | ⟨S, hS, -⟩ |
                            ⟨S, -, hne, old, hold, hwo⟩
                        · exact Read.initLfts_subset hs hvis_c
                            (Value.ownInitLfts_subset_initLfts c hm)
                        · exact absurd ⟨S, hS.symm⟩ hn
                        · obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hne
                          rw [hwo.ownInitLfts_cons] at hm
                          exact Read.initLfts_subset hold hvis_c
                            (Value.ownInitLfts_subset_initLfts old hm)
                    have hcc : Ωr.ClosedCycles := by
                      simpa only [Env.consAnonList_nil] using hir.closedCycles
                    /- a node visible in `u'`, outside the write, has its hard head live in
                       `Γ ∪ hidden(Ωr)`: its own initial lifetimes are not `γ`, the `β₀ ≥ α₀` of a
                       reserved borrow is live with `α₀`, and no cyclic reserved borrow is visible
                       (it lies in the loan of its cyclic reserved loan, `closed_cycles`) -/
                    have hvisLive : ∀ {Pc : PathElems} {c : Value}, Read u' Pc c →
                        u'.VisibleAlong Pc →
                        (NamedView (Γ.freshBelow γ).live u_m u' ∨
                          ∃ u_c P w, NamedView (Γ.freshBelow γ).live u_m u_c ∧ Write u_c P w u' ∧
                            ¬ P <+: Pc) →
                        c.HardHeadLive (Env.hctx Γ Ωr) := by
                      intro Pc c hr hvis hcase'
                      have hne : ∀ a ∈ c.ownInitLfts, a ≠ γ := fun a ha h =>
                        hown hr hvis hcase' (h ▸ ha)
                      have hh' := (hu'B.read hr).hardHeadLive
                      obtain ⟨Αc, hwc⟩ := hu'W.read hr hD
                      cases c with
                      | mutLoan => exact hlΓ _ hh' (hne _ (by simp [Value.ownInitLfts]))
                      | mutBorrow => exact hlΓ _ hh' (hne _ (by simp [Value.ownInitLfts]))
                      | resLoan =>
                          exact ⟨fun hr' => hlΓ _ (hh'.1 hr') (hne _ (by simp [Value.ownInitLfts])),
                            hlΓ _ hh'.2 (hne _ (by simp [Value.ownInitLfts]))⟩
                      | resBorrow =>
                          have hα₀ := hlΓ _ hh'.1 (hne _ (by simp [Value.ownInitLfts]))
                          exact ⟨hα₀, (hle.lftLe hwc.2.2.1).live hα₀⟩
                      | cyclicResLoan => exact hlΓ _ hh' (hne _ (by simp [Value.ownInitLfts]))
                      | cyclicResBorrow =>
                          exfalso
                          obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hmem
                          have hget : Ωr.bindings[i]? = some (BC.Binder.named x, u') := by
                            rw [← Env.curFrame_bindings_getElem? hi_lt, List.getElem?_eq_getElem hi_lt,
                              hi_eq]
                          have hlook : Ωr.lookup i = some u' := by
                            simp only [Env.lookup, hget, Option.map_some]
                          obtain ⟨π_l, vis, β', τ_f', τs', v_c, hrl, hpos, R, hR⟩ :=
                            hcc.2 (EnvRead.base (π := ⟨i, Pc⟩) hlook hr)
                          cases hrl with
                          | base hl hrd =>
                              change π_l.pos = i at hpos
                              rw [hpos, hlook] at hl
                              cases hl
                              change (π_l.projs ++ [PathElem.loan]) ++ R = Pc at hR
                              subst hR
                              rw [List.append_assoc, List.singleton_append] at hvis
                              obtain ⟨_, hc⟩ := Value.VisibleAlong.visibleChildAt_of_read hvis hrd
                              simp [Value.visibleChildAt] at hc
                      | lit | var | tuple | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
                      | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
                      | deadShrBorrow | activatedResLoan | activatedResBorrow | box | adt | bot
                      | fnPtr | ifThenElse => trivial
                    /- the content of a forgettability source is covered by its forgettability -/
                    have hF : ∀ P c e d, Read u' P c → c.forgetSourceAt e = some d →
                        d.HardCovered D Δ (Env.hctx Γ Ωr) := by
                      intro P c e d hr hs
                      obtain ⟨Αc, hwc⟩ := hu'W.read hr hD
                      obtain ⟨Αd, inside, hfd⟩ := hwc.forgetSource hs
                      obtain ⟨Αd', hwd⟩ := hwc.read
                        (Read.cons_iff.mpr ⟨d, Value.childAt_of_forgetSourceAt hs, .base rfl rfl⟩) hD
                      exact .forgettable ((hfd.toBC hwd).mono hle)
                    /- `γ` is no hard head of the caller's environment at the call -/
                    have havγ : ∀ a ∈ ({γ} : Finset Lifetime), (Ωl 1).AvoidsHard a := by
                      intro a ha
                      obtain rfl := Finset.mem_singleton.mp ha
                      have hΩ : Ω.AvoidsHard a := by
                        intro b hb
                        have hv := hi.core.wellFormedAndLive.allLive b
                          (by simpa only [Env.consAnonList] using hb)
                        simp only [Env.consAnonList] at hv
                        refine Value.AvoidsHard.of_noHardPendingIn
                          (Value.AllValidLifetimes.noHardPendingIn
                            (Value.AllValidLifetimes.hctx_iff.mp hv)) fun hl => ?_
                        rcases (BC.LftCtx.extend_nil_live Γ Ω.hidden a).1 hl with h | h
                        · exact hγΓ h
                        · exact hγX h
                      exact (EvalOp.avoidsHard heop hΩ).2
                    have hγF : ({γ} : Finset Lifetime) ⊆ (Γ.freshBelow γ).live :=
                      Finset.singleton_subset_iff.mpr hγlive
                    have hγZ : Disjoint ({γ} : Finset Lifetime) (Γ.freshBelow γ).frozen :=
                      Finset.disjoint_singleton_left.mpr fun h => hγΓ (Γ.frozenLive h)
                    /- **The residual nodes below a typed container** (Q6): a node `c` of a named
                       caller binding `u'` after the call, outside the output written at the
                       destination, whose hard head is dead in `Γ ∪ hidden(Ωr)` but live in
                       `Γ.freshBelow γ ∪ hidden(Ωr)`, i.e. is `γ` (the hidden lifetime `h` of a
                       caller folded value, revealed by the callee and collapsed into `γ`), read
                       along a path crossing no forgettability source below a typed container at a
                       visible path, and below no node whose BC view is forgettable. The callee
                       body's depth-0 carry with the tracked set `{γ}` (`CallerFreshFacts`, through
                       `CallInductionStep`) gives a mutable borrow its kill-step and another node
                       a forgettable ancestor-or-self below the container, which is the node
                       itself; the visible store never enters the container's content
                       (`Value.FreshCovered.write_beside`). -/
                    have hres : ∀ {Pc Q₀ R : PathElems} {e : PathElem} {y d c : Value},
                        Pc = Q₀ ++ e :: R → u'.VisibleAlong Q₀ → Read u' Q₀ y →
                        y.IsContentContainer → y.childAt e = some d → Read d R c →
                        u'.ForgetFreeAlong Pc →
                        ¬ c.HardHeadLive (Env.hctx Γ Ωr) →
                        c.HardHeadLive (Env.hctx (Γ.freshBelow γ) Ωr) →
                        (∀ P₁ P₂ d', Pc = P₁ ++ P₂ → P₂ ≠ [] → Read u' P₁ d' →
                          ¬ ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx Γ Ωr) Α
                            inside d'.toBC) →
                        (u'.FreshCovered D Δ (Env.hctx (Γ.freshBelow γ) Ωr) {γ} ∨
                          ∃ u_c P w, u_c.FreshCovered D Δ (Env.hctx (Γ.freshBelow γ) Ωr)
                            {γ} ∧ u_c.VisibleAlong P ∧ Write u_c P w u' ∧ ¬ P <+: Pc) →
                        c.HardCovered D Δ (Env.hctx Γ Ωr) ∨
                          c.KillHead D Δ (Env.hctx Γ Ωr) := by
                      intro Pc Q₀ R e y d c hPc hQv hy hct hyd hdR hfree hh hh' hnf hfc
                      subst hPc
                      obtain ⟨hK, hC⟩ : (∀ ℓ α₀ α τ_p_0 τ_p w,
                            Read d R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → α₀ ∈ ({γ} : Finset Lifetime) →
                            HasType D Δ ((Env.hctx (Γ.freshBelow γ) Ωr).kill (some α₀)) ∅
                              w τ_p) ∧
                          (∀ u, Read d R u → u'.ForgetFreeAlong (Q₀ ++ e :: R) →
                            (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
                            (∃ a ∈ u.hardInitLfts, a ∈ ({γ} : Finset Lifetime)) →
                            ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read d R₁ w ∧ ∃ Α inside,
                              BC.Forgettable D Δ.toBC (Env.hctx (Γ.freshBelow γ) Ωr) Α
                                inside w.toBC) := by
                        rcases hfc with hfc | ⟨u_c, P, w, hfc, hvisP, hwr, hn⟩
                        · exact ⟨fun ℓ α₀ α τ_p_0 τ_p w hr hF =>
                            hfc.1 Q₀ e R y d ℓ α₀ α τ_p_0 τ_p w hQv hy hct hyd hr hF,
                            fun u hu hfr hmb hob => hfc.2 Q₀ e R y d u hQv hy hct hyd hu hfr hmb hob⟩
                        · exact hfc.write_beside hvisP hwr hQv hy hct hyd hn
                      by_cases hmb : ∃ ℓ α₀ α τ_p_0 τ_p w, c = .mutBorrow ℓ α₀ α τ_p_0 τ_p w
                      · obtain ⟨ℓ, α₀, α, τ_p_0, τ_p, w, rfl⟩ := hmb
                        have hα : α₀ = γ := by
                          by_contra hne
                          exact hh (hlΓ _ hh' hne)
                        subst hα
                        exact .inr ⟨ℓ, α₀, α, τ_p_0, τ_p, w, rfl,
                          HasType.mono (hle.kill (some α₀))
                            (hK ℓ α₀ α τ_p_0 τ_p w hdR (Finset.mem_singleton_self _))⟩
                      simp only [not_exists] at hmb
                      have hγ : γ ∈ c.hardInitLfts := by
                        by_contra hγ
                        apply hh
                        have hne : ∀ a ∈ c.hardInitLfts, a ≠ γ := fun a ha h => hγ (h ▸ ha)
                        cases c with
                        | mutLoan => exact hlΓ _ hh' (hne _ (by simp [Value.hardInitLfts]))
                        | mutBorrow => exact absurd rfl (hmb _ _ _ _ _ _)
                        | resLoan res =>
                            refine ⟨fun hr' => hlΓ _ (hh'.1 hr') (hne _ ?_),
                              hlΓ _ hh'.2 (hne _ (by cases res <;> simp [Value.hardInitLfts]))⟩
                            subst hr'
                            simp [Value.hardInitLfts]
                        | resBorrow =>
                            exact ⟨hlΓ _ hh'.1 (hne _ (by simp [Value.hardInitLfts])),
                              hlΓ _ hh'.2 (hne _ (by simp [Value.hardInitLfts]))⟩
                        | cyclicResLoan => exact hlΓ _ hh' (hne _ (by simp [Value.hardInitLfts]))
                        | cyclicResBorrow => exact hlΓ _ hh' (hne _ (by simp [Value.hardInitLfts]))
                        | lit | var | tuple | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
                        | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
                        | deadShrBorrow | activatedResLoan | activatedResBorrow | box | adt | bot
                        | fnPtr | ifThenElse => trivial
                      obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ :=
                        hC c hdR hfree hmb ⟨γ, hγ, Finset.mem_singleton_self _⟩
                      have hf' := hf.mono hle
                      by_cases hR₂ : R₂ = []
                      · subst hR₂
                        rw [List.append_nil] at hR
                        subst hR
                        obtain rfl := Read.det hw hdR
                        exact .inl (.forgettable hf')
                      · exact absurd ⟨Α, inside, hf'⟩ (hnf (Q₀ ++ e :: R₁) R₂ w
                          (by rw [hR]; simp) hR₂ (hy.append (Read.cons_iff.mpr ⟨d, hyd, hw⟩)))
                    /- every node along a path crossing no forgettability source, outside the
                       write: its hard head is live, or it lies below a typed container -/
                    have hnode : ∀ {Pc : PathElems} {c : Value}, Read u' Pc c →
                        u'.ForgetFreeAlong Pc →
                        (NamedView (Γ.freshBelow γ).live u_m u' ∨
                          ∃ u_c P w, NamedView (Γ.freshBelow γ).live u_m u_c ∧ Write u_c P w u' ∧
                            ¬ P <+: Pc) →
                        (u'.FreshCovered D Δ (Env.hctx (Γ.freshBelow γ) Ωr) {γ} ∨
                          ∃ u_c P w, u_c.FreshCovered D Δ (Env.hctx (Γ.freshBelow γ) Ωr)
                            {γ} ∧ u_c.VisibleAlong P ∧ Write u_c P w u' ∧ ¬ P <+: Pc) →
                        (∀ P₁ P₂ d', Pc = P₁ ++ P₂ → P₂ ≠ [] → Read u' P₁ d' →
                          ¬ ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx Γ Ωr) Α
                            inside d'.toBC) →
                        c.HardHeadLive (Env.hctx Γ Ωr) ∨
                          c.HardCovered D Δ (Env.hctx Γ Ωr) ∨
                            c.KillHead D Δ (Env.hctx Γ Ωr) := by
                      intro Pc c hr hfree hcase' hfc hnf
                      by_cases hh : c.HardHeadLive (Env.hctx Γ Ωr)
                      · exact .inl hh
                      have hh' := (hu'B.read hr).hardHeadLive
                      rcases Read.visibleAlong_cover' hr with hvis |
                          ⟨Q₀, e, R, y, d, rfl, hQv, hy, hyd, hyv, hdR⟩
                      · exact absurd (hvisLive hr hvis hcase') hh
                      have hfe := Value.ForgetFreeAlong.forgetSourceAt_none hfree hy
                      rcases Value.visibleBlocked_cases hyd hyv with ⟨name, rfl⟩ | htc |
                          ⟨α₀, α, τ_f, τs, rfl⟩ | ⟨ℓ, α₀, α, τ_p, vis, β₀, β, τ_f, τs, rfl⟩ |
                          ⟨vis, ℓ, Α_c, β₀, β, τ_f, τs, rfl⟩ | ⟨τ, rfl⟩
                      · exact absurd (Value.Frozen.hardHeadLive_of ((hvarsR _ hmemΩ hy).read hdR)
                          fun a ha => (Env.hctx_live_mem_iff _ _ a).2
                            (.inl (Γ.frozenLive (hf ha)))) hh
                      · exact .inr (hres rfl hQv hy (Value.IsTypedContainer.isContentContainer_of_blocked htc hyd hyv)
                          hyd hdR hfree hh hh' hnf hfc)
                      · cases e with
                        | loan => simp [Value.forgetSourceAt] at hfe
                        | var | deref | cycle | bot | field | ifThenElse =>
                            simp [Value.childAt] at hyd
                      · cases e with
                        | loan => simp [Value.forgetSourceAt] at hfe
                        | var | deref | cycle | bot | field | ifThenElse =>
                            simp [Value.childAt] at hyd
                      · cases e with
                        | loan => simp [Value.forgetSourceAt] at hfe
                        | var | deref | cycle | bot | field | ifThenElse =>
                            simp [Value.childAt] at hyd
                      · cases e with
                        | bot => simp [Value.forgetSourceAt] at hfe
                        | var | deref | loan | cycle | field | ifThenElse =>
                            simp [Value.childAt] at hyd
                    rcases hcase with ⟨hv, hPb⟩ | ⟨u_c, P, w, hv, hPb, hPv, hvisP, hwr⟩
                    · exact Or.inr (Or.inr (Value.HardCovered.of_nodes none
                        (fun _ _ h => by cases h) hF fun Pc c hr hfree _ hnf =>
                          hnode hr hfree (.inl hv) (.inl (hPb {γ} hγF hγZ havγ)) hnf))
                    · have hwcov : w.HardCovered D Δ (Env.hctx Γ Ωr) := by
                        have hD : D.WellFormed := hi.core.wellFormedAndLive.declsWf
                        obtain ⟨hwS, hsubS⟩ := hsig f_d hdecl
                        obtain ⟨χ, hχ⟩ := hinj.hasLeftInverse
                        have hid : χ ∘ ν = id := funext hχ
                        have hτsγ : τs_i.map (BC.Value.substSymbols ν) = τs_i :=
                          (List.map_congr_left (fun τ hτ =>
                            BC.Value.substSymbols_eq_self_of_symbols τ (hτsym τ hτ))).trans
                            (List.map_id _)
                        have heq := hPv.2 f_d hdecl
                        rw [hτsγ, Value.toBCWithSymbols] at heq
                        have hsubχ := hsubS.substSymbols_of_compatRec hD
                          (fun hw hl => hw.compat_substSymbols hl χ) hwS.toL hwS.closed
                          hcwf.2.closed
                        rw [← heq, BC.Value.substSymbols_comp, hid, BC.Value.substSymbols_id]
                          at hsubχ
                        have hlT := BC.Value.allLive_substSymbols χ _ hcwf.1
                        have hsubΓ : BC.Subtype D Δ.toBC Γ ∅ w.toBC (τ_out.substSymbols χ) := by
                          have h := BC.Subtype.mono
                            (BC.Ctx.Le.killSet_self (Γ.freshBelow γ) {γ}) hsubχ
                          rwa [BC.LftCtx.killSet_freshBelow hfresh.1] at h
                        /- the cover is stated in `Γ ∪ {hidden(Ωr), ∅}`: neither side mentions a
                           hidden lifetime, all their lifetimes being live in `Γ.freshBelow γ` -/
                        have hXnl : ∀ x ∈ Ωr.hidden, x ∉ (Γ.freshBelow γ).live := fun x hx =>
                          hir.hiddenWf.not_live x (by simpa [Env.consAnonList] using hx)
                        have hfree : ∀ x ∈ Ωr.hidden, x ∉ w.toBC.lifetimes := by
                          intro x hx hm
                          rw [← value_lifetimes_substSymbols ν, heq] at hm
                          rcases BC.Value.mem_substDecl_lifetimes _ hm with h | ⟨τ, hτ, hmτ⟩
                          · obtain ⟨α, hα, hαx⟩ := List.mem_map.mp h
                            cases hαx
                            exact hXnl x hx (hlγ x hα)
                          · rw [hinst] at hτ
                            obtain ⟨τ₀, -, rfl⟩ := List.mem_map.mp hτ
                            rcases BC.allLifetimes_replaceDead
                                (BC.Value.lifetimes_subset_allLifetimes _ hmτ) with h | ⟨-, hnd⟩
                            · subst h
                              exact hXnl _ hx hγlive
                            · exact hXnl x hx (by_contra fun hn => hnd (BC.LftDead.mem hn))
                        have hTfree : ∀ x ∈ Ωr.hidden, x ∉ (τ_out.substSymbols χ).lifetimes :=
                          fun x hx hm => hXnl x hx (Finset.mem_insert_of_mem
                            (BC.Value.lifetimes_allLive hlT.allValid x hm))
                        obtain ⟨⟨Xw, hwW, -⟩, -⟩ := hPv
                        have hwL := (hwW.weak hD).toBCWF.toL
                        have hcw := (hwW.weak hD).toBC_closed
                        have hlTX : (τ_out.substSymbols χ).AllLiveLifetimes
                            (Env.hctx Γ Ωr) :=
                          hlT.mono fun _ h => (Env.hctx_live_mem_iff _ _ _).2 (.inl h)
                        exact .source
                          (BC.Subtype.hctx_of_not_mem hD hfree hTfree hwL hcw
                            ((hsubΓ.closed_iff hD).mp hcw) hsubΓ)
                          (BC.Value.AllLiveLifetimes.endable _ (hcwf.2.substSymbols χ) hlTX)
                          hlTX.allValid
                      refine Or.inr (Or.inr (Value.HardCovered.of_nodes (some P)
                        (fun T c hT hr => ?_) hF fun Pc c hr hfree hn hnf =>
                          hnode hr hfree (.inr ⟨u_c, P, w, hv, hwr, hn P rfl⟩)
                            (.inr ⟨u_c, P, w, hPb {γ} hγF hγZ havγ, hvisP, hwr, hn P rfl⟩) hnf))
                      cases hT
                      obtain rfl := Read.det hr hwr.readback
                      exact hwcov)
                  (by
                    /- TODO(selfref): G-19 (`reports/bc3-assess-g19.md` §3,
                       `reports/bc3-audit-r1.md` §2.4). R1′ at the fresh-lifetime End when a named
                       root of the caller's frame is not endable: every mutable borrow at a
                       visible path of a named caller binding with a hidden initial lifetime has
                       it protected in `Γ = kill(Γ.freshBelow γ, {γ})`. TRUE, argued (g19 §3):
                       (a) a leaving hidden `η` is callee-born; (b) callee-born mutable borrows
                       reach caller named memory only through the output, and pre-call caller
                       borrows keep a frozen witness (`Env.outerProt_persist`); (c) output
                       borrows are protected without `γ` (the all-live `τ_out`, `freshBelow`'s
                       orientation). Missing: the carry of (b) through the callee run (of the
                       `KillCarry` kind); `sim_inv` alone does not give it
                       (`reports/bc3-migrate-P3.md` Round 86). -/
                    sorry)
              have hrule : EvalStmt D Δ Γ Ω (n' + 1) (.callPtr p op αs ops)
                  (.state .unit Γ Ω_fin) :=
                .callPtrBodyReturn (σ := σ) (ρ := ρ) (Ωs := ΩsP) (υs := υsC) (m := mC) (Ω_c := Ω_c)
                  (Ω_e := Ω_e) (γ := γ) rfl rfl hpre heopP hγlive hdecl hm hminputs
                  (by simpa using hlenτP)
                  hσlftP hρ
                  (fun j a τ h₁ h₂ => hσtyP j a _ h₁ (hρget j τ h₂))
                  (fun k hk op_k h => hchainC k hk op_k h) htypesC hwargsP
                  (hcons f_d hdecl σ hσlft) hfreshP hΓ₁ hentry hΩe hbody hle hplace hwiden
                  hwriteO hover hmove hforgetF hpop hdest hcompatD hforgetD hoverD hwriteD hΩ''
                  hpost rfl
              have hmemOut : BC.Outcome.state .unit Γ (Ω_fin.toBCWithSymbols η) ∈ Out := by
                rw [hOut, himgfin]
                exact Set.mem_singleton _
              refine ⟨.state .unit Γ Ω_fin, hrule, ⟨hifin, η, η.injective, hmemOut⟩,
                ⟨η, η.injective, fun s hs => (hηagree s hs).trans (hagree' s hs), hmemOut⟩,
                ⟨?_, hvarsfin, ?_⟩⟩
              swap
              · /- the operand keeps the frames below the caller and adds no hidden lifetime;
                   the call through the pointer carries as the inner call; the end of `γ`
                   afterwards carries by `callPtr_return` -/
                have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := by
                  simpa only [Env.consAnonList_nil] using hi.hiddenWf.not_live
                have hX' : ∀ x ∈ Ω.hidden, x ∉ (Γ.addLive γ).live := fun x hx hl => by
                  rcases Finset.mem_insert.mp hl with rfl | hl
                  · exact hγX hx
                  · exact hX x hx hl
                have hpre_k : Env.KillCarry D Δ (fun _ => Γ.frozen) Φ Γ Ω (Γ.freshBelow γ) (Ωl 1) :=
                  ((Env.KillCarry.addLive hi hfresh hγX).trans
                    (Env.KillCarry.of_ctxLe (Ξ := Γ.addLive γ) (Ξ' := Γ.freshBelow γ)
                      ⟨fun _ hc => .assum (Finset.mem_union_left _ hc), fun _ hx => .mem hx⟩
                      hX' hX')).trans
                  (Env.KillCarry.of_outFrames_eq hframes₁ (fun a ha =>
                    EvalOp.hidden_mem heop (fun _ h => h) a
                      (by rw [Env.hidden_consAnon]; exact List.mem_append_right _ ha))
                    (Env.anchors_mem_of_folds fun f hf => by
                      simpa only [Env.folds_consAnon, Value.folds, List.nil_append] using
                        EvalOp.folds_mem heop f hf))
                exact fun hΦ => (hpre_k.trans (hkc_c hΦ)).trans
                  (hkfin _ (fun _ => Finset.Subset.refl _) hΦ)
              rw [← hframes₁]
              exact hframeR.trans (hframefin.toOn _)
          | abort hs | nop hs | «return» hs | «break» hs | «continue» hs | assign hs | free hs
          | switchBranch hs | switchFallback hs | «match» hs | loopOutOfFuel hs | loopContinue hs
          | loopExit hs | callPtrOutOfFuel hs | callPtrBodyReturn hs | callPtrBodyStop hs
          | switchSymbolic hs | assignAbort hs => cases hs
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he | free he
  | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he =>
      cases he

/-- Proof-only (design v17.8 R8.2, G-9): **outer validity** at one point. Every binding outside
    the current frame is weakly well formed and valid in the hidden extension of `Γ₀`. Not
    carried through a callee body (Reorg-Unfold's global rename breaks it, Round 52); design
    v17.10 R10.2 carries `Env.OuterAvoids` instead and reads validity off `SimInvariant`. -/
def Env.OuterValidIn (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.afterCurFrame.bindings,
    p.2.WeakWellFormed D Δ ∧ p.2.AllValidLifetimes (Env.hctx Γ₀ Ω)

/-- **Outer validity at entry** (design v17.8 R8.2, "Entry"): the simulation invariant at the
    caller context `Γ₀` gives every binding, outer ones included, weak well-formedness and
    validity in `Γ₀^Ω`. -/
theorem Env.OuterValidIn.of_simInvariant {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Ω : Env} (hi : Env.SimInvariant D Δ Γ₀ [] Ω) : Env.OuterValidIn D Δ Γ₀ Ω := by
  have hwf := hi.core.wellFormedAndLive
  simp only [Env.consAnonList_nil] at hwf
  intro p hp
  have hmem : p ∈ Ω.bindings := by
    rw [Env.bindings_eq_curFrame_append]
    exact List.mem_append_right _ hp
  exact ⟨(hwf.bindingsWf p hmem).weak hwf.declsWf, hwf.allLive p hmem⟩

end BorrowCheck.LLBCA.Call

end
