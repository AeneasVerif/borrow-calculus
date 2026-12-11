module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterLandingTransport98
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FreshCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.HeldKits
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
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.InitProtCallPtr
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.DyingLoansCallPtr
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19CallPtr384
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PinEntry447
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.NfSynKit537
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.AnchCallPtr
public import BorrowCheck.LLBCA.Proofs.Sim.Call.R2cKitB

@[expose] public section

namespace BorrowCheck.LLBCA.Call


/-- The frozen-induction interface of a call through a function pointer, the
    exact analogue of `CallFrozenInductionStep` for `Eval-CallPtr`. -/
def CallPtrFrozenInductionStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) : Prop :=
  ∀ {n : Nat},
    (∀ m, m < n → SourceBlockAt D Δ Γ₀ m) →
    ∀ {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env} {p : BC.Place} {op : BC.Operand}
      {αs : List Lifetime} {ops : List BC.Operand} {ν : SymbolicId → SymbolicId}
      {protectedSymbols : Finset SymbolicId} {Out : Set BC.Outcome},
    Function.Injective ν →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.frozen →
    Γ₀.constraints ⊆ Γ.constraints →
    Env.SimInvariant D Δ Γ [] Ω →
    Env.LoansLanded D Γ Ω ∧ Env.PromiseLandedInv D Γ Ω ∧ Env.CallReady D Γ Ω →
    (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    BC.EvalStmt D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) (.callPtr p op αs ops) Out →
    (∀ k, Γ₀.frozen ⊆ Φ k) →
    Env.TrackedUnexposed D (fun _ => Γ.frozen) Φ Ω →
    ∃ out, EvalStmt D Δ Γ Ω n (.callPtr p op αs ops) out ∧
      Outcome.Sim D Δ Out out ∧ Outcome.NamespaceResult ν protectedSymbols Out out ∧
      OutcomeFrame D Δ Γ.frozen Γ₀ Φ Γ Ω out

/-- **FKS-VA below a pushed anonymous value with no hidden lifetime and no anchor pair** (round
    m26, w3): the named positions shift by one, and visibility, the hiding chains and `Γ^Ω` are
    kept (`consAnon_envRead_succ`, `Env.visiblePath_consAnon_succ`,
    `Env.insideFoldedHidingChain_consAnon_succ`). -/
theorem Env.FksViewAll.of_consAnon_m26w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} {Ω : Env} (h : Env.FksViewAll D Δ Γ (Env.consAnon v Ω))
    (hH : (Env.consAnon v Ω).hidden = Ω.hidden) (hA : (Env.consAnon v Ω).anchors = Ω.anchors)
    (hK : Env.hctx Γ (Env.consAnon v Ω) = Env.hctx Γ Ω) : Env.FksViewAll D Δ Γ Ω := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hnc
  obtain ⟨k, P⟩ := π
  have hC : Env.chain (Env.consAnon v Ω) α₀ = Env.chain Ω α₀ := Env.chain_congr hH hA α₀
  have h' := h ⟨k + 1, P⟩ ℓ α₀ a τ_p_0 τ_p w (consAnon_envRead_succ.mpr hr)
    (fun hv => hnv (Env.visiblePath_consAnon_succ.mp hv)) (by rw [hH]; exact hh) hne
    (fun hc => hnc ((Env.insideFoldedHidingChain_consAnon_succ hC).mp hc))
  rwa [hK] at h'

/- `Env.FksViewHidUnprot_m112D.of_consAnon_m114D` is in `Environment/KillStepTransports.lean`
   (round m203A: moved, unchanged, so the literal pops of `Rvalue/` can use it). -/

/-- Dropping a held function pointer: it owns no loan. -/
theorem Env.SimInvariant.drop_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {f : String} {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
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
  have hkS : Env.SimKitH D Δ Γ [.fnPtr f τs τ_fn τ_fn_0] Ω := h.kitH
  /- The stored landing clauses (round m98I): the pop keeps the frames below the current one. -/
  obtain ⟨hlo, hplo⟩ := h.outerPopPlain_m98I rfl
  have hks : Env.SimKitKS D Δ Γ [] Ω := h.kitKS_tuD.shift_tuD (fun a => by rw [hhid]) hanc7
  /- round m248B: `outer_unexposed` across the pop of the function pointer -/
  have hou : Env.MembersUnexposed_m210C D Γ (Env.consAnonList [] Ω) :=
    h.outerUnexposed.heldSwap_m248B hanc7
  /- round m354A: `outer_nf_syn` likewise -/
  have hnf : Env.OuterNFSyn_m349I Γ (Env.consAnonList [] Ω) :=
    h.outerNFSyn.heldSwap_m354A (fun a => by rw [hhid]) hanc7
  have hmb : Env.OuterMbSyn_m353I Γ (Env.consAnonList [] Ω) :=
    h.outerMbSyn.heldSwap_m367B (fun a => by rw [hhid]) hanc7
  have hfva : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [] Ω) := by
    rw [Env.consAnonList_nil]
    refine Env.FksViewHidUnprot_m112D.of_consAnon_m114D (v := .fnPtr f τs τ_fn τ_fn_0)
      h.fksViewHidUnprot
      (by simp [Env.hidden_consAnon, Value.hidden]) (by simp [Env.anchors_consAnon,
        Value.anchorList, Value.folds]) (Env.hctx_consAnon_of_hidden_nil (by simp [Value.hidden]))
  /- round m418B: `rb_hidden_eq` across the pop of the function pointer -/
  have hrb : Env.RbHiddenEq (Env.consAnonList [] Ω) := by
    rw [Env.consAnonList_nil]
    exact Env.RbHiddenEq.popAnon (v := .fnPtr f τs τ_fn τ_fn_0) h.rbHiddenEq
  obtain ⟨⟨hwf, hanon, hfrozen, hanch⟩, hclosed, hacyc, hhw, hpin, hlinks, hfks, horc, hac⟩ := h
  obtain ⟨hpin', hlinks', hfks'⟩ :=
    Env.selfrefFields_tail (by simp [Value.loans]) (by simp [Value.hidden]) ⟨hpin, hlinks, hfks⟩
  -- route (K): the function pointer is popped
  have hkT : Env.SimKitH D Δ Γ [] Ω := hkS.popPlain rfl
  refine Env.SimInvariant.PreFlip.toSimHO_m90I (hvf := hvf) (hkh := hkT) (hlo := hlo) (hplo := hplo)
    (hks := hks) (hfva := hfva) (hou := hou) (hnf := hnf) (hrb := hrb) (hmb := hmb) ?_
  have hK : Env.hctx Γ (Env.consAnonList [] Ω) =
      Env.hctx Γ (Env.consAnonList [Value.fnPtr f τs τ_fn τ_fn_0] Ω) := by
    rw [Env.consAnonList_nil, show Env.consAnonList [Value.fnPtr f τs τ_fn τ_fn_0] Ω =
        Env.consAnon (.fnPtr f τs τ_fn τ_fn_0) Ω from rfl,
      Env.hctx_consAnon_of_hidden_nil (by simp [Value.hidden])]
  refine ⟨⟨?_, by simp only [hK]; exact hanon, ?_, ?_⟩, ?_,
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
  · exact (hanch.stored.consAnonList (held' := []) (Ω' := Ω) (fun _ hp => hp)).toStored
      (Env.hctx_frozen_le_of_eq (Env.hctx_consAnon_of_hidden_nil (v := .fnPtr f τs τ_fn τ_fn_0)
        rfl).symm)
  · exact Env.ClosedCycles.tail_consAnonList (held := [Value.fnPtr f τs τ_fn τ_fn_0]) hclosed
  · exact Env.HiddenWf.tail_consAnon (v := .fnPtr f τs τ_fn τ_fn_0) hhw (by simp [Value.hidden])

/-- Mapping the lifetimes without the layout annotations first is absorbed by a lifetime map
    that factors through it. -/
private theorem mapOptLifetimes_noLayout_absorb (g₁ g₂ : Option Lifetime → Option Lifetime)
    (h : (fun α => g₂ (g₁ α)) = g₂) :
    ∀ τ : BC.Ty, (τ.mapOptLifetimesNoLayout g₁).mapOptLifetimes g₂ = τ.mapOptLifetimes g₂ := by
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
  induction τ using BC.Ty.induct with
  | lit | var | symbolic => simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.mapOptLifetimes]
  | tuple τs ih =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.mapOptLifetimes, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.mapOptLifetimes, hv, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.mapOptLifetimes, hv, ih]
  | box τ ih => simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.mapOptLifetimes, ih]
  | bot τ _ => simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.mapOptLifetimes]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.mapOptLifetimes, hv, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.mapOptLifetimes, hv, ihp, ihf]
  | adt T αs τs ih =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.mapOptLifetimes, List.map_map,
        Function.comp_def, hv]
      rw [List.map_congr_left ih]
  | cons T n τs υs _ ihυ =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.mapOptLifetimes, List.map_map,
        Function.comp_def]
      rw [List.map_congr_left ihυ]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.mapOptLifetimes, List.map_map,
        Function.comp_def, ih, hC]
      rw [List.map_congr_left ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.mapOptLifetimes, ih₀, ih₁]
  | variants T τs V _ ihV =>
      rw [BC.Ty.mapOptLifetimesNoLayout_variants, BC.Ty.mapOptLifetimes_variants,
        BC.Ty.mapOptLifetimes_variants, BC.Variants.map_optMap_map]
      congr 1
      apply BC.Variants.map_optMap_congr
      intro υs hυs
      exact List.map_congr_left (ihV υs hυs)

/-- `replace_dead(Γ, γ, ·)` absorbs EndValue-FnPtr's `{β ↦ ∅ | Γ ⊢ dead(β)}`: both map the
    dead lifetimes of `Γ`, and `replace_dead` also maps `∅`, to `γ`. -/
private theorem replaceDead_endDead (Γ : BC.LftCtx) (γ : Lifetime) (τ : BC.Ty) :
    (τ.endDeadLifetimes Γ).replaceDead Γ γ = τ.replaceDead Γ γ := by
  unfold BC.Ty.endDeadLifetimes BC.Ty.replaceDead
  refine mapOptLifetimes_noLayout_absorb _ _ (funext fun α => ?_) τ
  by_cases h : BC.LftDead Γ α
  · simp only [BC.LftCtx.replaceDead, h, if_true, BC.LftDead.emptyDead rfl]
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
    {γ : Lifetime} {ν : SymbolicId → SymbolicId} {Ω : Env} {op : BC.Operand}
    {Ω_r Ω_r' : BC.Env} {τ : BC.Ty}
    (hi : Env.SimInvariant D Δ Γ [] Ω)
    (hstart : Ω_r = Ω.toBCWithSymbolicIds ν)
    (hop : BC.EvalOp D Δ.toBC Γ Ω_r op τ Ω_r') :
    BC.EvalOp D Δ.toBC (Γ.freshBelow γ) Ω_r op τ Ω_r' :=
  (BC.EvalOp.freshBelow hop (hstart ▸ Env.SimInvariant.image_allValid hi ν)).1

/-- Renaming symbolic ids does not change the lifetimes of a value, layout annotations
    included. -/
private theorem BC.Ty.fullLifetimes_substSymbolicIds (σ : SymbolicId → SymbolicId) (v : BC.Ty) :
    (v.substSymbolicIds σ).fullLifetimes = v.fullLifetimes := by
  have hlist : ∀ τs : List BC.Ty,
      (∀ τ ∈ τs, (τ.substSymbolicIds σ).fullLifetimes = τ.fullLifetimes) →
      (τs.map (BC.Ty.substSymbolicIds σ)).foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ =
        τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ := by
    intro τs ih
    rw [List.foldl_map]
    exact List.foldl_ext _ _ _ (fun acc τ hτ => by rw [ih τ hτ])
  induction v using BC.Ty.induct with
  | lit => simp only [BC.Ty.substSymbolicIds]
  | var => simp only [BC.Ty.substSymbolicIds]
  | tuple vs ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, hlist vs ih]
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, ihp, ihc]
  | shrBorrow α v ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, ih]
  | mutLoan α v ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, ih]
  | shrLoan α v ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, ih]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, ihp, ihc, ihf]
  | box v ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, ih]
  | adt T αs vs ih => simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, hlist vs ih]
  | cons T n ts vs iht ihv =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, hlist vs ihv]
  | bot v _ => simp only [BC.Ty.substSymbolicIds]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, hlist τs ihs, ih]
  | symbolic s l => simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes]
  | ifThenElse s a b iha ihb =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.fullLifetimes, iha, ihb]
  | variants T τs V _ ihV =>
      rw [BC.Ty.substSymbolicIds_variants, BC.Ty.fullLifetimes_variants,
        BC.Ty.fullLifetimes_variants, BC.Variants.unionMap_map_optMap]
      congr 1
      exact BC.Variants.unionMap_congr (fun υs hυs => hlist υs (ihV υs hυs))

private theorem BC.Ty.substSymbolicIds_eq_fnPtr {ν : SymbolicId → SymbolicId} {X : BC.Ty}
    {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Ty} {τ : BC.Ty}
    (h : X.substSymbolicIds ν = .fnPtr n C τs τ) :
    ∃ n' C' τs' τ', X = .fnPtr n' C' τs' τ' := by
  cases X with
  | fnPtr n' C' τs' τ' => exact ⟨n', C', τs', τ', rfl⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
  | box | adt | cons | bot | symbolic | ifThenElse | variants =>
      simp [BC.Ty.substSymbolicIds] at h

/-- The LLBCα values whose BC view is a function-pointer type: function pointers
    and hidden loans. -/
private theorem Value.toBC_eq_fnPtr :
    ∀ {v : Value} {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Ty}
      {τ : BC.Ty}, v.toBC = .fnPtr n C τs τ →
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
  | .ifThenElse _ true .., _, _, _, _, h | .ifThenElse _ false .., _, _, _, _, h
  | .variants .., _, _, _, _, h => by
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
  | adtVariants _ hv' => subst hv'; simp
  | shrLoan _ _ ih | variantsSkip _ _ ih | virtualMutLoanSkip _ _ ih | fakeMutLoanSkip _ _ ih
  | activatedResBorrowSkip _ _ ih | activatedResLoanSkip _ _ ih | botSkip _ _ ih
  | deadMutBorrowSkip _ _ ih | deadShrBorrowSkip _ _ ih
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
    {ν : SymbolicId → SymbolicId} {Ω Ω₁ : Env} {op : BC.Operand} {v : Value}
    {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Ty} {τ_out : BC.Ty}
    (heop : EvalOp D Δ Γ Ω op v Ω₁) (hclosed : Ω.ClosedCycles)
    (hwf : v.WellFormed D Δ Γw ∅) (hvalid : v.AllValidLifetimes Γw)
    (hto : v.toBCWithSymbolicIds ν = .fnPtr n C τs τ_out) :
    ∃ f τs_v τ_fn τ_fn_0, v = .fnPtr f τs_v τ_fn τ_fn_0 ∧ τ_fn.substSymbolicIds ν = .fnPtr n C τs τ_out := by
  obtain ⟨n', C', τs', τ', hX⟩ := BC.Ty.substSymbolicIds_eq_fnPtr hto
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
          | fakeMutLoan hv | cyclicMutLoan hv | shrLoan hv | ifThenElse hv | fnPtr hv
          | variants hv => cases hv
      | copy _ _ hc _ => exact hcopy hc
      | lit _ hv _ | literalValue _ hv _ | tuple _ hv | cons _ hv => cases hv
    · subst he
      exact absurd hvalid.2.1 (hwf.2.1 rfl).not_live
  obtain ⟨f, τs_v, τ_fn, τ_fn_0, rfl⟩ := hfn
  exact ⟨f, τs_v, τ_fn, τ_fn_0, rfl, by simpa [Value.toBCWithSymbolicIds, Value.toBC] using hto⟩

/-- The instantiation equations of `Eval-Call` for the live lifetimes `lγ` and
    the `replace_dead` instances `τs_i` of the type arguments `τs_v`, in the form of
    `Eval-CallPtr`. -/
theorem callPtr_inst_facts {f_d : BC.FunDecl} {σ : BC.RenSubst} {γ : Lifetime}
    {Γ₀ : BC.LftCtx} {lγ : List Lifetime} {τs_v τs_i : List BC.Ty}
    (hinst : τs_i = τs_v.map (BC.Ty.replaceDead Γ₀ γ))
    (hlive : ∀ α ∈ lγ, BC.LftLive Γ₀ α)
    (hlenα : lγ.length = f_d.lifetimes.length)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → lγ[i]? = some (σ.applyLft α))
    (hlenτ : τs_i.length = f_d.typeVars.length)
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs_i[j]? = some (σ.applyTy a)) :
    τs_v.length = f_d.typeVars.length ∧
    (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → BC.LftLive Γ₀ (σ.applyLft α)) ∧
    (∀ (j : Nat) a τ, f_d.typeVars[j]? = some a → τs_v[j]? = some τ →
      σ.applyTy a = BC.Ty.replaceDead Γ₀ γ τ) ∧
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
    {ν : SymbolicId → SymbolicId} {Ω Ω₁ : Env} {p : BC.Place} {op : BC.Operand}
    {ops : List BC.Operand}
    {m : Nat} {τ_out τ_fnout τ_dest : BC.Ty} {π_dest : BC.Path} {Ω' : BC.Env}
    {n : Nat} {C : List BC.LftVarConstraint} {αs : List Lifetime}
    {τs τs' : List BC.Ty} {Ωs : Nat → BC.Env} {υs : Nat → BC.Ty}
    {f : String} {τs_v : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (hi : Env.SimInvariant D Δ Γ [] Ω)
    (hfresh : Γ.fresh γ)
    (hwfv : (Value.fnPtr f τs_v τ_fn τ_fn_0).WellFormed D Δ (Γ.freshBelow γ) ∅)
    (hvalidv : (Value.fnPtr f τs_v τ_fn τ_fn_0).AllValidLifetimes (Γ.freshBelow γ))
    (hτfn : τ_fn.substSymbolicIds ν = .fnPtr n C τs τ_fnout)
    (hstart : Ωs 0 = Ω.toBCWithSymbolicIds ν)
    (hstart₁ : Ω₁.toBCWithSymbolicIds ν = Ωs 1)
    (hop : BC.EvalOp D Δ.toBC Γ (Ωs 0) op (.fnPtr n C τs τ_fnout) (Ωs 1))
    (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, BC.LftLive Γ α)
    (hτs' : ∀ (k : Nat) (τ_k : BC.Ty), τs[k]? = some τ_k →
      τs'[k]? = some (BC.Ty.open (αs.map some) 0 τ_k))
    (hτout : τ_out = τ_fnout.open (αs.map some))
    (hclosed : BC.LftVarConstraint.Closed (BC.LftVarConstraint.open (αs.map some) 0 C))
    (hsat : Γ.SatisfiesList (BC.LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ'_k ∈ τs', BC.Ty.LiveLifetimes Γ τ'_k)
    (hliveout : BC.Ty.LiveLifetimes Γ τ_out)
    (hmτs : m = τs.length) (hmops : m = ops.length)
    (hops : ∀ k < m, ∀ (op_k : BC.Operand), ops[k]? = some op_k →
      BC.EvalOp D Δ.toBC Γ (Ωs (k + 1)) op_k (υs k) (Ωs (k + 2)))
    (hargs : ∀ k < m, ∀ (τ_k : BC.Ty), τs'[k]? = some τ_k →
      BC.Subtype D Δ.toBC Γ ∅ (υs k) τ_k)
    (hacc : BC.Env.PlaceProj Γ (Ωs (m + 1)) p BC.Capa.mut τ_dest π_dest)
    (hforget : BC.Forgettable D Δ.toBC Γ ∅ false τ_dest)
    (hcompat : BC.Compat D τ_out τ_dest)
    (hwrite : BC.Env.Write (Ωs (m + 1)) π_dest τ_out Ω')
    (hγυ : ∀ k < m, γ ∉ (υs k).fullLifetimes) (hγτ' : ∀ τ ∈ τs', γ ∉ τ.fullLifetimes)
    (hγdest : γ ∉ τ_dest.fullLifetimes) :
    ∃ (lγ : List Lifetime) (τs_i : List BC.Ty) (Ω''_bc : BC.Env),
      τs_i = τs_v.map (BC.Ty.replaceDead (Γ.freshBelow γ) γ) ∧
      (∀ α ∈ lγ, BC.LftLive (Γ.freshBelow γ) α) ∧
      BC.EvalStmt D Δ.toBC (Γ.freshBelow γ) (Ω₁.toBCWithSymbolicIds ν)
        (statementWithSymbolicIds ν (.call p f lγ τs_i ops))
        {.state .unit (Γ.freshBelow γ) Ω''_bc} ∧
      (∀ f_d, D.HasFunDecl f f_d → ∀ σ : BC.RenSubst,
        (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → lγ[i]? = some (σ.applyLft α)) →
        ∀ c ∈ f_d.lifetimeConstraints,
          BC.LftLe (Γ.freshBelow γ) (some (σ.applyLft c.shorter)) (some (σ.applyLft c.longer))) ∧
      ((∀ q ∈ Ω''_bc.bindings, q.2.WellFormed D Δ.toBC) →
        BC.Env.Subtype D Δ.toBC (Γ.freshBelow γ) Ω''_bc Ω') ∧
      BC.Env.ValidLifetimes Γ Ω' ∧
      (∀ f_d, D.HasFunDecl f f_d →
        (BC.Ty.substFunDecl f_d lγ τs_i f_d.output).WellFormed D Δ.toBC ∧
        BC.Subtype D Δ.toBC (Γ.freshBelow γ) ∅
          (BC.Ty.substFunDecl f_d lγ τs_i f_d.output) τ_out ∧
        BC.SubtypeM D Δ.toBC (Γ.freshBelow γ) ∅ .fnptr
          (BC.Ty.substFunDecl f_d lγ τs_i f_d.output) τ_out) ∧
      BC.CallWF D Δ.toBC Γ τ_out := by
  have hD : D.WellFormed := hi.core.wellFormedAndLive.declsWf
  have hγΓ : γ ∉ Γ.live := hfresh.1
  obtain ⟨f_d, hdecl, hlenτ, n₀, C₀, τs_fn, τ₀', hτ0, -,
    hwτfn, hwτs, hsym, hvτs, hmove, -, hstar, hpin1, hwτ0, -⟩ := id hwfv
  -- the lifetimes bound by the signature, re-chosen fresh for every lifetime of the type
  -- arguments (layout annotations included)
  obtain ⟨n₁, C₁, τs₁, τ₁, heq₁, βs, κs, hβfrF, hκlen, hpin0, -⟩ :=
    FnPtrSig.rechoose hD hdecl hlenτ hwτs ∅ (hwfv.fnPtr_sig0 hdecl)
  rw [hτ0] at heq₁
  obtain ⟨rfl, rfl, rfl, rfl⟩ := BC.Ty.fnPtr.inj heq₁
  simp only [Bool.false_eq_true, ↓reduceIte] at hvτs hstar
  have hwf := hD.funDecl hdecl
  -- validity of the BC environments, in `Γ`
  have hvalid0 : BC.Env.ValidLifetimes Γ (Ωs 0) :=
    hstart ▸ Env.SimInvariant.image_allValid hi ν
  have hop₀ := BC.EvalOp.freshBelow (γ := γ) hop hvalid0
  have hopk : ∀ k < m, ∃ op_k, ops[k]? = some op_k := by
    intro k hk
    exact ⟨ops[k], List.getElem?_eq_getElem (by omega)⟩
  have hvalid : ∀ k ≤ m, BC.Env.ValidLifetimes Γ (Ωs (k + 1)) := by
    intro k
    induction k with
    | zero => intro _; exact hop₀.2
    | succ k ih =>
        intro hk
        obtain ⟨op_k, hget⟩ := hopk k (by omega)
        exact (BC.EvalOp.freshBelow (γ := γ) (hops k (by omega) op_k hget) (ih (by omega))).2
  -- the pins, seen through the symbol map `ν` of BC's view; the signature is symbol free
  have hwsig := BC.FunDecl.sig_wellFormed hD hdecl βs κs hlenτ hwτs
  have hsigν : (f_d.sig βs κs τs_v).substSymbolicIds ν = f_d.sig βs κs τs_v :=
    BC.Ty.substSymbolicIds_eq_self_of_symbolicIds _ (BC.FunDecl.sig_symbolicIds_empty hwf hsym)
  have hcompatν : ∀ {Δ' : BC.TyVarCtx} {τ : BC.Ty}, τ.WellFormedL D Δ' → τ.LCv [] →
      BC.Compat D τ (τ.substSymbolicIds ν) := fun hw hl => hw.compat_substSymbolicIds hl ν
  have hpin0ν := hpin0.substSymbolicIds_of_compatRec hD hcompatν hwsig.toL hwsig.closed
    hwτ0.closed
  rw [hsigν] at hpin0ν
  have hpin1ν := hpin1.substSymbolicIds_of_compatRec hD hcompatν hwτ0.toL hwτ0.closed
    hwτfn.closed
  rw [hτfn] at hpin1ν
  have hwV : (BC.Ty.fnPtr n C τs τ_fnout).WellFormed D Δ.toBC :=
    hτfn ▸ hwτfn.substSymbolicIds ν
  subst hτ0
  have hvV : (BC.Ty.fnPtr n C τs τ_fnout).ValidLifetimes Γ :=
    evalOp_value_allValid hop hvalid0
  have hCγ : γ ∉ BC.LftVarConstraint.lifetimes C := fun hm =>
    hγΓ (BC.Ty.lifetimes_allLive hvV γ (by
      simp only [BC.Ty.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hm)))
  obtain ⟨-, hwτs', hwτout'⟩ := hwV.fnPtr_at hD hαlen
  have hwτout : τ_out.WellFormed D Δ.toBC := hτout ▸ hwτout'
  have hτs'mem : ∀ k (hk : k < τs.length), τs'[k]? = some (τs[k].open (αs.map some)) :=
    fun k hk => hτs' k τs[k] (List.getElem?_eq_getElem hk)
  have hlivek' : ∀ τ ∈ τs, (τ.open (αs.map some)).LiveLifetimes Γ := by
    intro τ hτ
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
    exact hlivek _ (List.mem_of_getElem? (hτs'mem k hk))
  -- the pin `sig ≤ τ_fn,0 ≤ τ_fn`
  have hpin : BC.SharedSubtype D Δ.toBC (Γ.freshBelow γ) (f_d.sig βs κs τs_v)
      (.fnPtr n C τs τ_fnout) := BC.SubtypeM.trans hpin0ν hpin1ν
  have hCv : ∀ x ∈ BC.LftVarConstraint.lifetimes C₀, x ∈ (Γ.freshBelow γ).live := fun x hx =>
    BC.Ty.lifetimes_allLive hvalidv.2.2 x (by
      simp only [BC.Ty.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hx))
  have hβfrF : BC.Fresh n₀ βs ((Γ.freshBelow γ).lifetimes ∪ BC.Tys.fullLifetimes τs_v) :=
    hβfrF.mono Finset.subset_union_left
  -- the collapse at `α⃗`
  obtain ⟨lγ, hlγlen, hlγlive, hinlen, hcons, hinputs, hwoutγ, houtput, houtputF⟩ :=
    BC.FunDecl.callPtr_collapse hD hdecl hγΓ hβfrF hκlen hlenτ hwτs hpin hwV hαlen
      hαlive hclosed hsat hlivek' (hτout ▸ hliveout)
  rw [← hτout] at houtput houtputF
  set τs_i := τs_v.map (BC.Ty.replaceDead (Γ.freshBelow γ) γ) with hτs_i
  have hτs_iget : ∀ (j : Nat) (τ_j : BC.Ty), τs_i[j]? = some τ_j →
      ∃ τ₀, τs_v[j]? = some τ₀ ∧ BC.Ty.replaceDead (Γ.freshBelow γ) γ τ₀ = τ_j := by
    intro j τ_j h
    simpa only [hτs_i, List.getElem?_map, Option.map_eq_some_iff] using h
  have hsymi : ∀ τ ∈ τs_i, τ.symbolicIds = ∅ := by
    intro τ hτ
    obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
    rw [BC.Ty.replaceDead, BC.Ty.symbolicIds_mapOptLifetimes]
    exact hsym τ₀ h₀
  -- the BC write of the instantiated output
  set τ_outγ := BC.Ty.substFunDecl f_d lγ τs_i f_d.output with hτ_outγ
  obtain ⟨Ω''_bc, hwriteγ⟩ := envWrite_exists τ_outγ hwrite
  have hcompatγ : BC.Compat D τ_outγ τ_dest :=
    .trans (BC.Subtype.toCompat hD houtput hwoutγ) hcompat
  refine ⟨lγ, τs_i, Ω''_bc, rfl, hlγlive, ?_, ?_, ?_, ?_, fun f_d' hdecl' => ?_,
    ⟨hliveout, hwτout⟩⟩
  · -- BC `Eval-Call` of the instantiated function in `Γ.freshBelow γ`
    have hstmt : statementWithSymbolicIds ν (.call p f lγ τs_i ops) = .call p f lγ τs_i ops := by
      simp only [statementWithSymbolicIds]
      congr 1
      · exact (List.map_congr_left (fun τ hτ =>
          BC.Ty.substSymbolicIds_eq_self_of_symbolicIds τ (hsymi τ hτ))).trans (List.map_id _)
      · exact (List.map_congr_left (fun o _ => operandWithSymbolicIds_eq_self ν o)).trans
          (List.map_id _)
    rw [hstmt]
    let ΩL : List BC.Env := List.ofFn fun k : Fin (m + 1) => Ωs (k.val + 1)
    let υL : List BC.Ty := List.ofFn fun k : Fin m => υs k.val
    have hΩL : ∀ k (hk : k < ΩL.length), ΩL[k] = Ωs (k + 1) := by
      intro k hk
      simp only [ΩL, List.getElem_ofFn]
    have hΩLm : ΩL[m]'(by simp [ΩL]) = Ωs (m + 1) := hΩL m _
    refine .call (f_d := f_d) (m := m) (τ_out := τ_outγ) (τ_dest := τ_dest)
      (π_dest := π_dest) (Ω' := Ω''_bc) (Ωs := ΩL) (υs := υL)
      rfl hdecl hlγlen (by simp only [hτs_i, List.length_map]; exact hlenτ) hmops
      (hmops.symm.trans (hmτs.trans hinlen.symm)) rfl
      (fun i hi => hlγlive _ (List.getElem_mem hi)) ?_ ?_
      (fun c hc => by
        rw [BC.FunDecl.substParams_lft, BC.FunDecl.substParams_lft]
        exact hcons c hc) ?_ ?_ ?_
      (by simp [ΩL]) (by rw [hΩL 0 (by simp [ΩL])]; exact hstart₁.symm) (by simp [υL])
      (fun k hk => by
        rw [hΩL k (by simp [ΩL]; omega), hΩL (k + 1) (by simp [ΩL]; omega)]
        simp only [υL, List.getElem_ofFn]
        exact (BC.EvalOp.freshBelow (γ := γ) (hops k (by omega) ops[k]
          (List.getElem?_eq_getElem hk)) (hvalid k (by omega))).1)
      ?_ (BC.Ty.subst_funSubstParams f_d lγ τs_i f_d.output).symm
      (by rw [hΩLm]; exact BC.Env.PlaceProj.freshBelow (Or.inl rfl) hacc (hvalid m le_rfl))
      (BC.Forgettable.freshBelow_of_not_mem hγΓ hforget hγdest)
      hcompatγ (by rw [hΩLm]; exact hwriteγ) rfl
    · intro j hj
      have hτ := List.getElem_mem hj
      generalize τs_i[j] = τ at hτ ⊢
      obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
      refine BC.Ty.ValidLifetimes.mapOpt_live (fun a ha => ?_) τ₀ (hvτs τ₀ h₀)
      by_cases hd : BC.LftDead (Γ.freshBelow γ) a
      · rw [BC.LftCtx.substDead_of_dead hd]
        exact Finset.mem_insert_self _ _
      · rw [BC.LftCtx.substDead_of_not_dead hd]
        rcases a with _ | x
        · exact absurd (.emptyDead rfl) hd
        · exact ha.resolve_left (by simp)
    · intro j hj
      have hτ := List.getElem_mem hj
      generalize τs_i[j] = τ at hτ ⊢
      obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
      exact BC.Ty.wellFormed_mapOptLifetimes hD _ (hwτs τ₀ h₀)
    · intro j hj hmc
      obtain ⟨τ₀, h₀, he⟩ := hτs_iget j _ (List.getElem?_eq_getElem hj)
      rw [← he]
      obtain ⟨γ'', hγ''⟩ := BC.Lifetime.exists_fresh (Γ.freshBelow γ).lifetimes
      have hfr'' : γ'' ∉ Γ.freshBelow γ := fun hl =>
        hγ'' (by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hl)
      obtain ⟨βs', τ'_j, -, hτ'eq, -, hmv, -, -⟩ := hstar γ'' hfr'' j τ₀ h₀
      subst hτ'eq
      exact isMoveable_replaceDead_transfer (hmv hmc)
    · intro j hj hcc
      obtain ⟨τ₀, h₀, he⟩ := hτs_iget j _ (List.getElem?_eq_getElem hj)
      rw [← he]
      obtain ⟨γ'', hγ''⟩ := BC.Lifetime.exists_fresh (Γ.freshBelow γ).lifetimes
      have hfr'' : γ'' ∉ Γ.freshBelow γ := fun hl =>
        hγ'' (by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hl)
      obtain ⟨βs', τ'_j, -, hτ'eq, -, -, hcp, -⟩ := hstar γ'' hfr'' j τ₀ h₀
      subst hτ'eq
      exact copyable_replaceDead_transfer (hcp hcc)
    · intro j hj hfc
      obtain ⟨τ₀, h₀, he⟩ := hτs_iget j _ (List.getElem?_eq_getElem hj)
      rw [← he]
      obtain ⟨γ'', hγ''⟩ := BC.Lifetime.exists_fresh
        ((Γ.freshBelow γ).lifetimes ∪ τ₀.fullLifetimes)
      simp only [Finset.mem_union, not_or] at hγ''
      have hfr'' : γ'' ∉ Γ.freshBelow γ := fun hl =>
        hγ''.1 (by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hl)
      obtain ⟨βs₀', τ'_j₀, hβ₀', hτ'eq₀, hw'₀, hmv₀, hcp₀, hforg₀⟩ := hstar γ'' hfr'' j τ₀ h₀
      -- re-choose the opened lifetimes fresh for every lifetime of the type argument
      obtain ⟨βs', τ'_j, hβ', hτ'eq, -, -, -, -, hforg⟩ := gammaClause_rechoose hD
        (Δ := Δ.toBC) (Γ := Γ.freshBelow γ) (γ := γ'')
        (X := (BC.Ty.fnPtr n₀ C₀ τs_fn τ₀').lifetimes ∪ τ'_j₀.lifetimes) τ₀.fullLifetimes
        (P := f_d.varIsForget j = true) (Pm := f_d.varIsMove j = true)
        (Pc := f_d.varIsCopy j = true)
        (fun x hx => Finset.mem_union_right _ hx)
        (fun x hx => Finset.mem_union_left _ (by
          simp only [BC.Ty.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hx)))
        (by rwa [← Finset.union_assoc]) hτ'eq₀ hw'₀ hmv₀ hcp₀ hforg₀
      subst hτ'eq
      obtain ⟨γ₂, hγ₂⟩ := BC.Lifetime.exists_fresh
        ((Γ.freshBelow γ).lifetimes ∪ (BC.Ty.fnPtr n₀ C₀ τs_fn τ₀').fullLifetimes ∪
          (BC.Ty.fnPtr n C τs τ_fnout).fullLifetimes ∪ αs.toFinset ∪ βs'.toFinset)
      have hγ₂' := hγ₂
      simp only [Finset.mem_union, List.mem_toFinset, not_or] at hγ₂'
      have hγ₂s : γ₂ ∉ (Γ.freshBelow γ).lifetimes ∪
          (BC.Ty.fnPtr n₀ C₀ (τs_fn.map (BC.Ty.substSymbolicIds ν))
            (τ₀'.substSymbolicIds ν)).fullLifetimes ∪
          (BC.Ty.fnPtr n C τs τ_fnout).fullLifetimes ∪ αs.toFinset := by
        rw [show BC.Ty.fnPtr n₀ C₀ (τs_fn.map (BC.Ty.substSymbolicIds ν))
            (τ₀'.substSymbolicIds ν) = (BC.Ty.fnPtr n₀ C₀ τs_fn τ₀').substSymbolicIds ν by
            simp only [BC.Ty.substSymbolicIds],
          BC.Ty.fullLifetimes_substSymbolicIds]
        exact fun hm => hγ₂ (Finset.mem_union_left _ hm)
      have hpin1ν' := hpin1ν
      simp only [BC.Ty.substSymbolicIds] at hpin1ν'
      obtain ⟨ζs, hζlen, hζlive, hsat₀⟩ := BC.SharedSubtype.callPtr_satisfies_source hγΓ hpin1ν'
        hwV hαlen hαlive hclosed hsat hCγ (γ₂ := γ₂) hγ₂s
      refine BC.Forgettable.callPtr_inst hζlen hγ₂'.1.1.1.1 hζlive hsat₀ hCv hγ''.1 hγ''.2
        (hβ'.mono ?_) hγ₂'.2 (hwτ0.fnPtr_at hD hβ'.1).1 (hforg hfc)
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · refine Or.inl (Or.inr (Or.inl ?_))
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact Or.inl (Or.inl h)
      · rw [BC.Ty.replaceDead] at h
        rcases Finset.mem_insert.mp
          (BC.Ty.fullLifetimes_mapOpt_substDead_subset _ γ'' τ₀ h) with h | h
        · exact Or.inl (Or.inl (Or.inr (Finset.mem_singleton.mpr h)))
        · exact Or.inr h
    · intro k hk'
      have hk : k < m := by omega
      have hk₁ : k < τs.length := by omega
      have hτk := hτs'mem k hk₁
      have hsubk₀ := BC.Subtype.freshBelow_of_not_mem hγΓ (hargs k hk _ hτk) (hγυ k hk)
        (hγτ' _ (List.mem_of_getElem? hτk))
      rw [BC.Ty.subst_funSubstParams]
      simp only [υL, List.getElem_ofFn]
      exact BC.SubtypeM.trans hsubk₀ (hinputs k hk₁ _ _ (List.getElem?_eq_getElem (by omega)))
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
  · exact BC.Env.Write.allValid hwrite (hvalid m le_rfl) hliveout.allValid
  · obtain rfl := hdecl.unique hdecl'
    exact ⟨hwoutγ, houtput, houtputF⟩

private theorem image_bindings_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolicId → SymbolicId) :
    ∀ q ∈ (Ω.toBCWithSymbolicIds σ).bindings, q.2.WellFormedL D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hv := hw.bindingsWf (b, v) (Env.mem_bindings_of_mem_curFrame hm)
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact ((hv.weak hw.declsWf).toBC).substSymbolicIds
        (BC.Ty.ClosedIn.toLCv (hv.weak hw.declsWf).toBC_closed) σ

private theorem image_bindings_wellFormedF {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolicId → SymbolicId) :
    ∀ q ∈ (Ω.toBCWithSymbolicIds σ).bindings, q.2.WellFormed D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hv := hw.bindingsWf (b, v) (Env.mem_bindings_of_mem_curFrame hm)
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact ((hv.weak hw.declsWf).toBCWF).substSymbolicIds σ

private theorem image_bindings_lcv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolicId → SymbolicId) :
    ∀ q ∈ (Ω.toBCWithSymbolicIds σ).bindings, q.2.LCv [] := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hmem := Env.mem_bindings_of_mem_curFrame hm
  have hv := BC.Ty.ClosedIn.toLCv (A := []) ((hw.bindingsWf _ hmem).weak hw.declsWf).toBC_closed
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact hv.substSymbolicIds σ

private theorem image_bindings_closed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolicId → SymbolicId) :
    ∀ q ∈ (Ω.toBCWithSymbolicIds σ).bindings, q.2.ClosedIn [] := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hv := hw.bindingsWf (b, v) (Env.mem_bindings_of_mem_curFrame hm)
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact (hv.weak hw.declsWf).toBC_closed.substSymbolicIds σ

private theorem envSubtype_substSymbolicIds' {D : BC.DeclCtx}
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : BC.Env}
    (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ)
    (hc : ∀ p ∈ Ω.bindings, p.2.Closed)
    (hsub : BC.Env.Subtype D Δ Γ Ω Ω') :
    BC.Env.Subtype D Δ Γ (Ω.substSymbolicIds ρ) (Ω'.substSymbolicIds ρ) := by
  rw [BC.Env.Subtype.iff_forall₂] at hsub ⊢
  unfold BC.Env.substSymbolicIds at *
  generalize Ω.bindings = ps at *
  generalize Ω'.bindings = qs at *
  induction hsub with
  | nil => exact .nil
  | @cons p q ps qs hp hs ih =>
      exact .cons ⟨hp.1, hp.2.substSymbolicIds_of_compatRec hD
        (fun hw hl => hw.compat_substSymbolicIds hl ρ) (hw p (List.mem_cons_self ..))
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
          obtain ⟨τ', hτ'⟩ := BC.Ty.existsEndLifetimes hD Ξ p.2
            (hl p (List.mem_cons_self ..))
          exact ⟨⟨(p.1, τ') :: qs⟩, .cons ⟨rfl, hτ'⟩ hqs⟩

/-- A closed type whose lifetimes are valid has no lifetime ending in `Γ`:
    `no_lifetime_for` has the rules of the former inductive `valid`, whose
    lifetime metavariables are optional free lifetimes. -/
private theorem allValid_noLifetimeFor :
    ∀ (τ : BC.Ty) {Γ : BC.LftCtx}, τ.ValidLifetimes Γ → τ.ClosedIn [] →
      τ.NoLifetimeFor Γ := by
  have hlft : ∀ {Γ : BC.LftCtx} {α : Option BC.LftVar}, BC.LftVar.ClosedIn [] α →
      BC.LftValidV Γ α → ∃ a : Option Lifetime,
        α = (a >>= fun x => pure (BC.LftVar.free x)) ∧ BC.LftValid Γ a := by
    intro Γ α hc hv
    obtain ⟨a, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hc
    refine ⟨a, rfl, BC.LftValidV_ofOpt.mp ?_⟩
    simpa only [BC.LftVar.monadLift_eq_ofOpt] using hv
  refine BC.Ty.induct_open (motive := fun τ => ∀ {Γ : BC.LftCtx},
      τ.ValidLifetimes Γ → τ.ClosedIn [] → τ.NoLifetimeFor Γ) ?lit ?var ?mutBorrow
    ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan ?box ?tuple ?adt ?cons ?bot ?fnPtr
    ?symbolic ?ifThenElse ?variants
  case variants =>
    intro T τs V _ ihV Γ hv hc
    simp only [BC.Ty.ClosedIn] at hc
    exact .variants rfl fun n υs hn k hk =>
      ihV υs (BC.Variants.lookup_mem hn) _ (List.getElem_mem hk)
        (BC.Ty.ValidLifetimes_variants.mp hv υs (BC.Variants.lookup_mem hn) _
          (List.getElem_mem hk))
        (BC.Variants.LC_iff.mp hc.2 υs (BC.Variants.lookup_mem hn) _ (List.getElem_mem hk))
  case lit => intro _ _ _ _; exact .lit rfl
  case var => intro _ _ _ _; exact .var rfl
  case bot => intro _ _ _ _ _; exact .bot rfl
  case symbolic => intro _ _ _ _ _; exact .symbolic rfl
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ hv hc
    obtain ⟨hα, hp, hcv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp hv
    obtain ⟨a, rfl, ha⟩ := hlft hc.1 hα
    exact .mutBorrow rfl ha (ihp hp hc.2.1) (ihc hcv hc.2.2)
  case mutLoan =>
    intro α τ ih Γ hv hc
    obtain ⟨hα, hτ⟩ := BC.Ty.ValidLifetimes_mutLoan.mp hv
    obtain ⟨a, rfl, ha⟩ := hlft hc.1 hα
    exact .mutLoan rfl ha (ih hτ hc.2)
  case shrBorrow =>
    intro α τ ih Γ hv hc
    obtain ⟨hα, hτ⟩ := BC.Ty.ValidLifetimes_shrBorrow.mp hv
    obtain ⟨a, rfl, ha⟩ := hlft hc.1 hα
    exact .shrBorrow rfl ha (ih hτ hc.2)
  case shrLoan =>
    intro α τ ih Γ hv hc
    obtain ⟨hα, hτ⟩ := BC.Ty.ValidLifetimes_shrLoan.mp hv
    obtain ⟨a, rfl, ha⟩ := hlft hc.1 hα
    exact .shrLoan rfl ha (ih hτ hc.2)
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ hv hc
    obtain ⟨hα, hβ, hp, hf⟩ := BC.Ty.ValidLifetimes_resBorrow.mp hv
    obtain ⟨a, rfl, ha⟩ := hlft hc.1 hα
    obtain ⟨b, rfl, hb⟩ := hlft hc.2.2.1 hβ
    exact .resBorrow rfl ha hb (ihp hp hc.2.1) (ihf hf hc.2.2.2)
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ hv hc
    obtain ⟨hα, hβ, hp, hcv, hf⟩ := BC.Ty.ValidLifetimes_resLoan.mp hv
    obtain ⟨a, rfl, ha⟩ := hlft hc.1 hα
    obtain ⟨b, rfl, hb⟩ := hlft hc.2.2.2.1 hβ
    exact .resLoan rfl ha hb (ihp hp hc.2.1) (ihc hcv hc.2.2.1) (ihf hf hc.2.2.2.2)
  case box =>
    intro τ ih Γ hv hc
    exact .box rfl (ih (BC.Ty.ValidLifetimes_box.mp hv) hc)
  case tuple =>
    intro τs ih Γ hv hc
    exact .tuple rfl fun i hi => ih _ (List.getElem_mem hi)
      (BC.Ty.ValidLifetimes_tuple.mp hv _ (List.getElem_mem hi))
      (BC.Tys.LC_iff.mp hc _ (List.getElem_mem hi))
  case adt =>
    intro T αs τs ih Γ hv hc
    obtain ⟨hαs, hτs⟩ := BC.Ty.ValidLifetimes_adt.mp hv
    obtain ⟨αs', rfl⟩ := BC.LftVar.exists_map_ofOpt_of_closed hc.1
    refine .adt rfl (fun i hi => ?_) (fun j hj => ih _ (List.getElem_mem hj)
      (hτs _ (List.getElem_mem hj)) (BC.Tys.LC_iff.mp hc.2 _ (List.getElem_mem hj)))
    exact BC.LftValidV_ofOpt.mp (hαs _ (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩))
  case cons =>
    intro T n τs υs _ ihυ Γ hv hc
    exact .cons rfl fun k hk => ihυ _ (List.getElem_mem hk)
      (BC.Ty.ValidLifetimes_cons.mp hv _ (List.getElem_mem hk))
      (BC.Tys.LC_iff.mp hc.2 _ (List.getElem_mem hk))
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ hv hc
    obtain ⟨h₀, h₁⟩ := BC.Ty.ValidLifetimes_ifThenElse.mp hv
    exact .ifThenElse rfl (ih₀ h₀ hc.1) (ih₁ h₁ hc.2)
  case fnPtr =>
    intro n C τs τ _ _ hopen Γ hv hc
    obtain ⟨hCv, hτsv, hτv⟩ := BC.Ty.ValidLifetimes_fnPtr.mp hv
    obtain ⟨hCc, hτsc, hτc⟩ := hc
    obtain ⟨βs, hβ⟩ := BC.Fresh.exists (Γ.lifetimes ∪ (BC.Ty.fnPtr n C τs τ).lifetimes) n
    have hlen : βs.length = n := hβ.1
    have hmono : ∀ α, BC.LftValidV Γ α → BC.LftValidV (Γ.addLives βs) α := by
      intro α h
      rcases α with _ | (a | b)
      · exact BC.LftValidV_none
      · exact BC.LftValidV_free.mpr
          (BC.LftLive.addLives_iff.mpr (Or.inl (BC.LftValidV_free.mp h)))
      · exact BC.LftValidV_bound
    have hβlive : ∀ β ∈ βs.map some, BC.LftValidV (Γ.addLives βs) (BC.LftVar.ofOpt β) := by
      intro β hβm
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hβm
      exact BC.LftValidV_free.mpr (BC.LftLive.addLives_iff.mpr (Or.inr hb))
    have hopenV : ∀ x : BC.Ty, x.ValidLifetimes Γ →
        (x.open (βs.map some)).ValidLifetimes (Γ.addLives βs) :=
      fun x hx => BC.Ty.allLifetimes_openLft hmono hβlive x hx 0
    have hopenC : ∀ x : Option BC.LftVar, BC.LftVar.ClosedIn [n] x → BC.LftValidV Γ x →
        ∃ a : Option Lifetime, x.bind (BC.LftVar.open (βs.map some) 0) =
          (a >>= fun y => pure (BC.LftVar.free y)) ∧ BC.LftValid (Γ.addLives βs) a := by
      intro x hx hxv
      have hcl : BC.LftVar.ClosedIn [] (x.bind (BC.LftVar.open (βs.map some) 0)) :=
        BC.LftVar.LC_openLft (A := []) (by simpa using hlen) hx
      have hv' : BC.LftValidV (Γ.addLives βs) (x.bind (BC.LftVar.open (βs.map some) 0)) := by
        rcases BC.LftVar.bind_openLft_cases 0 (βs.map some) x with he | ⟨β, hβm, he⟩
        · rw [he]
          exact hmono x hxv
        · rw [he]
          exact hβlive β hβm
      exact hlft hcl hv'
    refine .fnPtr (βs := βs) rfl hβ ?_ (fun k hk => ?_) ?_
    · intro c hc'
      simp only [BC.LftVarConstraint.open, List.mem_map] at hc'
      obtain ⟨c₀, hc₀, rfl⟩ := hc'
      obtain ⟨a, ha, hav⟩ := hopenC _ (hCc c₀ hc₀).1 (hCv c₀ hc₀).1
      obtain ⟨b, hb, hbv⟩ := hopenC _ (hCc c₀ hc₀).2 (hCv c₀ hc₀).2
      exact ⟨a, b, by rw [ha, hb], hav, hbv⟩
    · have hmem := List.getElem_mem hk
      exact (hopen 0 (βs.map some)).1 τs[k] hmem (hopenV _ (hτsv _ hmem))
        ((BC.Ty.closedIn_iff_openBody hlen τs[k]).mp (BC.Tys.LC_iff.mp hτsc _ hmem))
    · exact (hopen 0 (βs.map some)).2 (hopenV τ hτv)
        ((BC.Ty.closedIn_iff_openBody hlen τ).mp hτc)

/-- Ending the lifetimes of `Ξ` transports an environment widening whose target
    mentions none of them. -/
private theorem envSubtype_endLifetimes {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ₀ Ξ : BC.LftCtx} (hD : D.WellFormed) (hctx : BC.EndCtx Γ₀ Ξ Ξ)
    {Ω Ω' Ω_e : BC.Env}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (hl : ∀ p ∈ Ω.bindings, p.2.ClosedIn [])
    (hsub : BC.Env.Subtype D Δ Γ₀ Ω Ω')
    (hend : BC.Env.EndLifetimes D Ξ Ω Ω_e)
    (hnone : ∀ p ∈ Ω'.bindings, p.2.NoLifetimeFor Ξ) :
    BC.Env.Subtype D Δ Ξ Ω_e Ω' := by
  rw [BC.Env.Subtype.iff_forall₂] at hsub ⊢
  unfold BC.Env.EndLifetimes at *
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
          obtain ⟨q', hq⟩ := BC.Ty.existsEndLifetimes hD Ξ q.2 hwqF
          have h := BC.Subtype.endLifetimesCtx_imageRec hD hctx hp.2
            (hw p (List.mem_cons_self ..)).toL hr.2 hq
            (hl p (List.mem_cons_self ..)) hcq
          rw [Finset.image_empty] at h
          have hback := BC.Ty.EndLifetimes.subtype_of_noLifetime hD hq
            (hnone q (List.mem_cons_self ..)) hwqF Ξ
          exact .cons ⟨hr.1.symm.trans hp.1, BC.SubtypeM.trans h hback⟩
            (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
              (fun p hp => hl p (List.mem_cons_of_mem _ hp))
              (fun q hq => hnone q (List.mem_cons_of_mem _ hq)) _ hrs)

/-- **The reorganization after `Eval-CallPtr`**: end `γ`, then widen the
    written output to the visible output type at `Γ`. The widening is given on
    the BC image, at `Γ.freshBelow γ`, under an injective symbol map `ν'`; the
    final image is taken under a permutation agreeing with `ν'` on the symbolic ids
    of `S`. Ending `γ` before widening means that the endability premise
    concerns the environment produced by the call itself, and so do R1′ and `hdying` under a
    non-endable root (`hR1'`, `Env.VisibleHiddenProtIfHard`; `hdying`, `Env.DyingLoansIfHard`),
    which the pin premises of the End need, and the current frame's anchor form (`hca`,
    `Env.CurAnchIfHard_m201I`, round m205B), which the walk of its exit pass reads. -/
theorem callPtr_return {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {γ : Lifetime}
    {Ω'' : Env} {ν' : SymbolicId → SymbolicId} {Ω' : BC.Env} (S : Finset SymbolicId)
    (hinj' : Function.Injective ν')
    (hfresh : Γ.fresh γ) (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hi : Env.SimInvariant D Δ (Γ.freshBelow γ) [] Ω'')
    (hwiden : BC.Env.Subtype D Δ.toBC (Γ.freshBelow γ) (Ω''.toBCWithSymbolicIds ν') Ω')
    (hvalid : BC.Env.ValidLifetimes Γ Ω')
    (hv : ∀ q ∈ Ω''.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hL1 : Env.EndableOrNoHard D Δ Γ (Env.hctx Γ Ω'') Ω'')
    (hR1' : Env.VisibleHiddenProtIfHard D Δ Γ Ω'') (hdying : Env.DyingLoansIfHard D Δ Γ Ω'')
    (hca : Env.CurAnchIfHard_m201I D Δ Γ Ω'')
    (hG19 : ReorgEnd.G19RunIfHard_m384A D Δ (Γ.freshBelow γ) {γ} Ω'')
    (hPin : ReorgEnd.PinIfHard_m447A D Δ (Γ.freshBelow γ) {γ} Ω'') :
    ∃ Ω_fin, Reorg D Δ (Γ.freshBelow γ) Ω'' Γ Ω_fin ∧ Env.SimInvariant D Δ Γ [] Ω_fin ∧
      (∃ η : Equiv.Perm SymbolicId, (∀ s ∈ S, η s = ν' s) ∧ Ω_fin.toBCWithSymbolicIds η = Ω') ∧
      FrameTransport Ω''.outFrames Ω_fin.outFrames ∧
      (∀ q ∈ Ω_fin.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) ∧
      (∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ (Γ.freshBelow γ).frozen) →
          (∀ k, Γ₀.frozen ⊆ Φ k) → Env.TrackedUnexposed D L Φ Ω'' →
          Env.KillCarry D Δ L Φ (Γ.freshBelow γ) Ω'' Γ Ω_fin ∧
            Env.TrackedUnexposed D L Φ Ω_fin) ∧
      Env.NCarryR_m262B D (Γ.freshBelow γ).frozen Ω'' Ω_fin ∧
      Env.RCarryB_m342 D Δ (Γ.freshBelow γ).frozen (Γ.freshBelow γ) Ω'' Γ Ω_fin ∧
      Env.SynCarry_m372B (Γ.freshBelow γ).frozen Ω'' Ω_fin := by
  have hD := hi.core.wellFormedAndLive.declsWf
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinj' (Ω''.symbolicIds ∪ S)
  have hinput : Ω''.toBCWithSymbolicIds η = Ω''.toBCWithSymbolicIds ν' :=
    Ω''.toBCWithSymbolicIds_congr_of_symbolicIds (fun s hs => hη s (Finset.mem_union_left _ hs))
  rw [← hinput] at hwiden
  have hwiden₀ := envSubtype_substSymbolicIds' η.symm hD
    (image_bindings_wellFormed hi.core.wellFormedAndLive η)
    (image_bindings_closed hi.core.wellFormedAndLive η) hwiden
  rw [toBCWithSymbolicIds_perm_pullback] at hwiden₀
  have hvalidΓ : BC.Env.ValidLifetimes Γ (Ω'.substSymbolicIds η.symm) := by
    intro x τ hp
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
    exact (allValidLifetimes_substSymbolicIds η.symm Γ q.2).mpr (hvalid q.1 q.2 hq)
  have hk := BC.LftCtx.killSet_freshBelow hfresh.1
  obtain ⟨Ω_end, hend⟩ :=
    bcEnv_exists_endLifetimes (D := D) hD ((Γ.freshBelow γ).kill {γ}) Ω''.toBC
      (by simpa only [Env.toBCWithSymbolicIds_id, Env.consAnonList_nil] using
        image_bindings_wellFormedF hi.core.wellFormedAndLive id)
  obtain ⟨Ω_e, hre, hie, htoe, hve, hfe, hke, hkeN, hHe, hRGe⟩ :=
    reorganization_endLifetimes_frameTransport_of (Γ₀ := Γ₀) (Γ := Γ.freshBelow γ) hf hi
      (BC.LftCtx.noOutliveFrozen_freshBelow hfresh.1) (by rw [hk]; exact hL1) hend hv
      (by rw [hk]; exact hR1') (by rw [hk]; exact hdying) (by rw [hk]; exact hca) hG19 hPin
  have hctx : (Γ.freshBelow γ).endLifetimes {γ} = Γ := hk
  rw [hctx] at hre hie hke hRGe
  have hsubΓ : BC.Env.Subtype D Δ.toBC Γ Ω_e.toBC (Ω'.substSymbolicIds η.symm) := by
    rw [htoe, ← hk]
    refine envSubtype_endLifetimes hD (BC.EndCtx.of_killSet _ _) ?_ ?_
      hwiden₀ hend ?_
    · simpa only [Env.toBCWithSymbolicIds_id] using
        image_bindings_wellFormedF hi.core.wellFormedAndLive id
    · simpa only [Env.toBCWithSymbolicIds_id] using
        image_bindings_closed hi.core.wellFormedAndLive id
    · intro q hq
      rw [hk]
      have hrel := BC.Env.Subtype.iff_forall₂.mp hwiden₀
      have hcl₀ : ∀ q ∈ (Env.consAnonList [] Ω'').toBC.bindings, q.2.ClosedIn [] := by
        simpa only [Env.consAnonList_nil, Env.toBCWithSymbolicIds_id] using
          image_bindings_closed hi.core.wellFormedAndLive id
      obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hrel
      obtain ⟨k, hkq, rfl⟩ := List.getElem_of_mem hq
      have hkl : k < (Env.consAnonList [] Ω'').toBC.bindings.length := by omega
      exact allValid_noLifetimeFor _ (hvalidΓ _ _ (List.getElem_mem hkq))
        (((hget k hkl hkq).2.closed_iff hD).mp (hcl₀ _ (List.getElem_mem hkl)))
  obtain ⟨bs, hrb, hs, hiw, hb⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hie hsubΓ hvalidΓ hD
  have hout : (Ω_e.withCurFrame bs).outFrames = Ω_e.outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1)) (Env.afterCurFrame_withCurFrame Ω_e bs)
  have hrw : Reorg D Δ Γ Ω_e Γ (Ω_e.withCurFrame bs) :=
    Reorg.single (.subtype rfl hs hiw.core.wellFormedAndLive.allLive
      (Env.VariantsValid.of_hidden hiw.core.wellFormedAndLive.allLive hiw.hiddenWf.2.2.1))
  refine ⟨Ω_e.withCurFrame bs, hre.trans hrw, hiw,
    ⟨η, fun s hs => hη s (Finset.mem_union_right _ hs), ?_⟩, ?_,
    envSubtype_preserves_var_frozen hs hve, fun L hL hΦ hP3 => ?_,
    /- round m262B: the End of `γ`, then the retargeting of the current frame -/
    hkeN.trans (Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hout)
      fun p => by rw [RetargetedBindings.anchors_eq hrb]),
    /- round m342B: the End of `γ` (B8's gated carry, the gate removed), then the retargeting -/
    fun L hL => ((hRGe.1 L hL).toR_m342 hie hHe fun a ha => Γ.frozenLive (hL ha)).trans
      (hkeN.mono hL) (Env.RCarryF_m297A.of_hidAnc_m342 hout
        (fun a => by rw [EnvSubtype.hidden_eq hs])
        fun p => by rw [RetargetedBindings.anchors_eq hrb]).toR,
    /- round m372B: the End of `γ` (B8's per-depth carry), then the retargeting -/
    hRGe.2.trans (Env.SynCarry_m372B.of_outFramesIff_m372B hout
      (fun a => by rw [EnvSubtype.hidden_eq hs])
      fun p => by rw [RetargetedBindings.anchors_eq hrb])⟩
  · simp only [Env.toBCWithSymbolicIds, hb, env_substSymbolicIds_perm_symm]
  · rw [hout]
    exact hfe
  · obtain ⟨hke₁, hP3e⟩ := hke L hL hΦ hP3
    exact ⟨hke₁.trans (Env.KillCarry.of_outFrames_eq hout (fun a ha => by
      rwa [EnvSubtype.hidden_eq hs] at ha) fun q hq => by rwa [RetargetedBindings.anchors_eq hrb]),
      hP3e.of_outFrames_eq hout⟩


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
  ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    c = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∧ BC.Subtype D Δ.toBC (C.killOpt (some α₀)) ∅ w.toBC τ_p

/-- Covered by endable sources node by node: a node whose BC view is forgettable is covered by it;
    every other node read along a path crossing no forgettability source, below no node whose BC
    view is forgettable, has its hard head live, is covered, or is a mutable borrow covered by its
    kill-step, but at and below `S` (if any), where the node at `S` is covered. -/
private theorem Value.HardCovered.of_nodes {D : BC.DeclCtx} {Δ : TyVarCtx} {C : BC.LftCtx}
    {v : Value} (S : Option PathElems)
    (hS : ∀ T c, S = some T → Read v T c → c.HardCovered D Δ C)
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
      /- a child that is no forgettability-source content is covered by induction -/
      have hchild : ∀ {e : PathElem} {c : Value} (S' : Option PathElems), v.childAt e = some c →
          v.forgetSourceAt e = none →
          (∀ T d, S' = some T → Read c T d → d.HardCovered D Δ C) →
          (∀ P d, Read c P d → (∀ T, S' = some T → ¬ T <+: P) →
            ∀ T, S = some T → ¬ T <+: e :: P) →
          c.HardCovered D Δ C := by
        intro e c S' hc hs hS' hT
        refine ih (sizeOf c) (Value.sizeOf_childAt hc) S' hS'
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
          · exact .node hh fun e c hc hs =>
              hchild none hc hs (fun _ _ h => by cases h) fun _ _ _ _ _ h => by cases h
          · exact hc
          · exact .killStep rfl hk
              (hchild (e := .deref) none rfl rfl (fun _ _ h => by cases h)
                fun _ _ _ _ _ h => by cases h)
      | some T =>
          cases T with
          | nil => exact hS [] v rfl (.base rfl rfl)
          | cons e₀ T =>
              have hroot : ∀ T', some (e₀ :: T) = some T' → ¬ T' <+: [] := fun T' hT' hp => by
                cases hT'
                exact List.cons_ne_nil _ _ (List.prefix_nil.mp hp)
              rcases h [] v (.base rfl rfl) trivial hroot hnf0 with hh | hc | ⟨ℓ, α₀, α, τ_p_0,
                  τ_p, w, rfl, hk⟩
              · refine .node hh fun e c hc hs => ?_
                by_cases he : e = e₀
                · subst he
                  exact hchild (some T) hc hs
                    (fun T' d hT' hr => hS (e :: T') d (by cases hT'; rfl) (hcons hc hr))
                    fun P d hr hn T' hT' hp => by
                      cases hT'
                      exact hn T rfl (List.cons_prefix_cons.mp hp).2
                · exact hchild none hc hs (fun _ _ h => by cases h)
                    fun P d hr _ T' hT' hp => by
                      cases hT'
                      exact he (List.cons_prefix_cons.mp hp).1.symm
              · exact hc
              · refine .killStep rfl hk ?_
                by_cases he : PathElem.deref = e₀
                · subst he
                  exact hchild (e := .deref) (some T) rfl rfl
                    (fun T' d hT' hr => hS (.deref :: T') d (by cases hT'; rfl) (hcons rfl hr))
                    fun P d hr hn T' hT' hp => by
                      cases hT'
                      exact hn T rfl (List.cons_prefix_cons.mp hp).2
                · exact hchild (e := .deref) none rfl rfl (fun _ _ h => by cases h)
                    fun P d hr _ T' hT' hp => by
                      cases hT'
                      exact he (List.cons_prefix_cons.mp hp).1.symm

/-- A well-formed typed container blocking a child `toBC` does not convert is a content
    container: an unfolded ADT value converts its fields, and well-formedness excludes a set of
    variants whose actual constructor has no entry. -/
private theorem Value.IsTypedContainer.isContentContainer_of_blocked {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {y c : Value} {e : PathElem}
    (h : y.IsTypedContainer) (hc : y.childAt e = some c) (hv : y.visibleChildAt e = none)
    (hwfy : ∃ Α, y.WellFormed D Δ Γ Α true) :
    y.IsContentContainer := by
  cases y with
  | variants T n τs vs V =>
      obtain ⟨Α, hw⟩ := hwfy
      have hn : n < V.length := hw.variants_lt_length_ksb
      simp only [Value.IsTypedContainer] at h
      omega
  | adt T n cons =>
      cases cons with
      | false => trivial
      | true => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp_all [Value.childAt, Value.visibleChildAt]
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
  | lit | var | tuple | variants | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResLoan | activatedResBorrow | box | adt | bot | fnPtr | ifThenElse => trivial

/-- **`promise_landed` (old clause) after adding a fresh live lifetime** (round m106I; the
    full-clause twin of the `hplo` step of `Env.SimInvariant.addLive`): the fresh `α` is neither
    the initial lifetime nor the view of a mutable borrow of `Ω`, and the frozen set is kept. -/
theorem Env.PromiseLandedInv.freshLive_m106I {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω : Env} {α : Lifetime}
    (hw : Env.WellFormedAndLive D Δ Γ Ω) (hfresh : Γ.fresh α) (hαX : α ∉ Ω.hidden)
    (hlive : Γ'.live = insert α Γ.live) (hfr : Γ'.frozen = Γ.frozen)
    (h : Env.PromiseLandedInv D Γ Ω) : Env.PromiseLandedInv D Γ' Ω := by
  have hanch := Env.AllValidLifetimes.anchor_ne hw.allLive hfresh.1 hαX
  have hfreshH : (Env.hctx Γ Ω).fresh α := Env.hctx_fresh hfresh hαX hanch
  intro i x root S ℓ α₀ α' τ_p_0 τ_p w X a hb hr hsub hexp hl ha
  have hlb := (hw.allLive _ (List.mem_of_getElem? hb)).read hr
  have ha' : a ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ i ∧ a ∉ Γ.frozen) := by
    rwa [hfr] at ha
  refine h i x root S ℓ α₀ α' τ_p_0 τ_p w X a hb hr ?_ hexp hl ha'
  rcases hsub with hh | ⟨hi, ⟨h₁, h₂⟩ | ⟨b, rfl, h₁, h₂⟩⟩
  · exact .inl hh
  · rw [hlive] at h₁
    rw [hfr] at h₂
    refine .inr ⟨hi, .inl ⟨(Finset.mem_insert.mp h₁).resolve_left fun he => ?_, h₂⟩⟩
    subst he
    exact hfreshH.1 hlb.1
  · rw [hlive] at h₁
    rw [hfr] at h₂
    refine .inr ⟨hi, .inr ⟨b, rfl, (Finset.mem_insert.mp h₁).resolve_left fun he => ?_, h₂⟩⟩
    subst he
    exact hfreshH.1 (BC.LftValid_some.mp hlb.2.1)

/-- **The old landing kits after dropping the held function pointer** (round m106I; the old-clause
    twin of `Env.SimInvariant.drop_fnPtr`): the named clauses at no held value. -/
theorem Env.OldKits_m106I.dropFnPtr_m106I {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env}
    {f : String} {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (h : Env.OldKits_m106I D Γ [.fnPtr f τs τ_fn τ_fn_0] Ω) :
    Env.LoansLanded D Γ Ω ∧ Env.PromiseLandedInv D Γ Ω := by
  have hH : ∀ a, a ∈ (Env.consAnonList [] Ω).hidden ↔
      a ∈ (Env.consAnonList [Value.fnPtr f τs τ_fn τ_fn_0] Ω).hidden := fun a => by
    simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden]
  have hA : ∀ p, p ∈ (Env.consAnonList [] Ω).anchors ↔
      p ∈ (Env.consAnonList [Value.fnPtr f τs τ_fn τ_fn_0] Ω).anchors := fun p => by
    simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds]
  exact ⟨h.1.loansLanded.heldShift_m11 hH hA, h.2.1.promiseLanded.swapHeld hH hA⟩

/-- **The caller's readiness across a move-out** (round m407B): a `⊥` leaf (no landing subject)
    written at a place keeps the two syntactic disjuncts (V1, round m411A) of every other subject
    (`Value.synLanded_write_m354A`), when the hidden lifetimes and the anchor pairs are kept; the
    source subjects are landed by the old `loans_landed`. -/
theorem Env.CallReady.moveOut_m407B {D : BC.DeclCtx} {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {old : Value} {τ : BC.Ty} (h : Env.CallReady D Γ Ω) (hL : Env.LoansLanded D Γ Ω)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π (.bot none τ) Ω')
    (hH : ∀ a, a ∈ Ω.hidden ↔ a ∈ Ω'.hidden) (hA : ∀ p, p ∈ Ω.anchors ↔ p ∈ Ω'.anchors)
    (hfr : Γ'.frozen = Γ.frozen) : Env.CallReady D Γ' Ω' := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain Ω' a := fun a =>
    (Env.chain_congr_perm hH hA a).subset
  obtain ⟨hl, hwr, rfl⟩ := hw
  obtain ⟨hl', hrd⟩ := hr
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  simp only at hr₀
  subst hr₀
  have hlt := (List.getElem?_eq_some_iff.mp hget).1
  intro j x root P α₀ hj hb hs ha hf _
  rw [Env.curFrame_bindings_length_update] at hj
  rw [Env.bindings_update Ω _ _ hget] at hb
  have ha₀ : α₀ ∈ Ω.hidden := (hH α₀).mpr ha
  have hf₀ : α₀ ∉ Γ.frozen := by rwa [hfr] at hf
  by_cases hji : j = π.pos
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    by_cases hWP : π.projs <+: P
    · obtain ⟨Y, rfl⟩ := hWP
      obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hs
      obtain ⟨w, hrw, hwn⟩ := Read.split hrn
      obtain rfl := Read.det hrw hwr.readback
      exact absurd (Value.LandSubjectAt.of_read_tuD hwn hn) Value.bot_none_not_landSubjectAt_tuD
    · have hs₀ : r₀.LandSubjectAt P α₀ :=
        Value.LandSubjectAt.write_tuD hs (Write.reverse_tuD hwr hrd) hWP
      rcases Value.synLanded_write_m354A hwr hrd hWP
          (h _ x r₀ P α₀ hj hget hs₀ ha₀ hf₀ (hL _ x r₀ P α₀ hget hs₀ (.inl ha₀))) with h1 | h3
      · exact .inl h1
      · exact .inr (h3.of_chain_m354A hC)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    rcases h j x root P α₀ hj hb hs ha₀ hf₀ (hL j x root P α₀ hb hs (.inl ha₀)) with h1 | h3
    · exact .inl h1
    · exact .inr (h3.of_chain_m354A hC)

/-- **The caller's readiness after the function-pointer operand** (round m407B): evaluating an
    operand to a function pointer keeps the folds (`EvalOp.folds_perm_fnPtr`), hence the hidden
    lifetimes and the anchor pairs; a copy changes nothing, a move writes a `⊥` leaf over the
    pointer (`Env.CallReady.moveOut_m407B`). The frozen lifetimes are the same (the fresh `γ` of
    `Eval-CallPtr` is live). -/
theorem Env.CallReady.evalOpFnPtr_m407B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' Γw : BC.LftCtx}
    {Ω Ω' : Env} {op : BC.Operand} {f : String} {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (h : Env.CallReady D Γ Ω) (hL : Env.LoansLanded D Γ Ω)
    (he : EvalOp D Δ Γw Ω op (.fnPtr f τs τ_fn τ_fn_0) Ω') (hfr : Γ'.frozen = Γ.frozen) :
    Env.CallReady D Γ' Ω' := by
  have hF := EvalOp.folds_perm_fnPtr he rfl
  have hH : ∀ a, a ∈ Ω.hidden ↔ a ∈ Ω'.hidden := fun a => by
    have hp := (hF.flatMap_right (·.1)).mem_iff (a := a)
    rw [← Env.hidden_eq_folds, ← Env.hidden_eq_folds] at hp
    simpa [Env.hidden_consAnon, Value.hidden] using hp.symm
  have hA : ∀ p, p ∈ Ω.anchors ↔ p ∈ Ω'.anchors := fun p => by
    have hp : ((Env.consAnon (.fnPtr f τs τ_fn τ_fn_0) Ω').anchors).Perm Ω.anchors :=
      hF.flatMap_right foldAnchors
    rw [← hp.mem_iff]
    simp [Env.anchors_consAnon, Value.anchorList, Value.folds]
  cases he with
  | copy _ _ _ hout =>
      subst hout
      intro j x root P α₀ hj hb hs ha hf hl
      exact h j x root P α₀ hj hb hs ha (by rwa [hfr] at hf) hl
  | lit _ hv => cases hv
  | literalValue _ hv => cases hv
  | tuple _ hv => cases hv
  | cons _ hv => cases hv
  | move _ hp _ _ hw => exact Env.CallReady.moveOut_m407B h hL (place_envRead hp) hw hH hA hfr

/-- **BC→LLBCα simulation of `Eval-CallPtr`**, reduced to the simulation of
    `Eval-Call`: the pointer operand is evaluated in `Γ`, a fresh `γ` is put below the
    live lifetimes (`Γ.freshBelow γ`), the call of `f` instantiated with the
    `replace_dead` instances of the stored type arguments, collapsed along a visible-anchor
    collapse `ρ` (LLBCα change L6; lemma FPB, `Value.WellFormed.fnPtr_collapse_hctx`), is
    simulated there, and `γ` is ended after the call (`callPtr_return`). -/
theorem callPtr_frozen_induction_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hcall : CallFrozenInductionStepProt D Δ Γ₀) :
    CallPtrFrozenInductionStep D Δ Γ₀ := by
  intro n hLower Γ Φ Ω p op αs ops ν protectedSymbols Out hinj hty hf hc hi hold hv hbc hΦ hP3
  cases hbc with
  | callPtr he hΩs0 hop0 hαlen hαlive0 hτs'0 hτout hC hsat hlivek0 hliveout hmops hmτs0
      hlenτs' hυs0 hops0 hargs0 hacc0 hforget hcompat hwrite0 hOut =>
      injection he with hp hop' hα' hops'
      subst hp
      subst hop'
      subst hα'
      subst hops'
      rename_i m τ_fnout τ_out τ_dest π_dest Ω' nfn C C_o τs τs' ΩsL υsL
      obtain ⟨hclosed, hCo'⟩ := BC.LftVarConstraint.openFree_of_openBody_eq hC
      subst hCo'
      let Ωs : Nat → BC.Env := fun k =>
        if k = 0 then Ω.toBCWithSymbolicIds ν else (ΩsL[k - 1]?).getD ⟨[]⟩
      let υs : Nat → BC.Ty := fun k => (υsL[k]?).getD (.var "")
      have hΩs : ∀ k (hk : k < ΩsL.length), Ωs (k + 1) = ΩsL[k] := by
        intro k hk
        simp [Ωs, List.getElem?_eq_getElem hk]
      have hυs : ∀ k (hk : k < υsL.length), υs k = υsL[k] := by
        intro k hk
        simp [υs, List.getElem?_eq_getElem hk]
      have hstart : Ωs 0 = Ω.toBCWithSymbolicIds ν := by simp [Ωs]
      have hop : BC.EvalOp D Δ.toBC Γ (Ωs 0) op (.fnPtr nfn C τs τ_fnout) (Ωs 1) := by
        rw [hstart, hΩs 0 (by omega)]
        exact hop0
      have hαlive : ∀ α ∈ αs, BC.LftLive Γ α := by
        intro α hα
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hα
        exact hαlive0 i hi
      have hτs' : ∀ (k : Nat) (τ_k : BC.Ty), τs[k]? = some τ_k →
          τs'[k]? = some (τ_k.open (αs.map some)) := by
        intro k τ_k hk
        obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hk
        exact hτs'0 k hk'
      have hlivek : ∀ τ'_k ∈ τs', BC.Ty.LiveLifetimes Γ τ'_k := by
        intro τ hτ
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
        exact hlivek0 k hk
      have hmτs : m = τs.length := hmops.trans hmτs0
      have hops : ∀ k < m, ∀ (op_k : BC.Operand), ops[k]? = some op_k →
          BC.EvalOp D Δ.toBC Γ (Ωs (k + 1)) op_k (υs k) (Ωs (k + 2)) := by
        intro k hk op_k hget
        obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hget
        rw [hΩs k (by omega), hΩs (k + 1) (by omega), hυs k (by omega)]
        exact hops0 k hk'
      have hargs : ∀ k < m, ∀ (τ_k : BC.Ty), τs'[k]? = some τ_k →
          BC.Subtype D Δ.toBC Γ ∅ (υs k) τ_k := by
        intro k hk τ_k hget
        obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hget
        rw [hυs k (by omega)]
        exact hargs0 k (by omega)
      have hacc : BC.Env.PlaceProj Γ (Ωs (m + 1)) p BC.Capa.mut τ_dest π_dest := by
        rw [hΩs m (by omega)]
        exact hacc0
      have hwrite : BC.Env.Write (Ωs (m + 1)) π_dest τ_out Ω' := by
        rw [hΩs m (by omega)]
        exact hwrite0
      clear_value Ωs υs
      cases n with
      | zero => exact ⟨.outOfFuel, .callPtrOutOfFuel rfl rfl rfl, trivial, trivial, trivial⟩
      | succ n' =>
          obtain ⟨γ, hγ⟩ := BC.Lifetime.exists_fresh (Γ.live ∪
            (Finset.range m).biUnion (fun k => (υs k).fullLifetimes) ∪
            BC.Tys.fullLifetimes τs' ∪ τ_dest.fullLifetimes ∪ Ω.hidden.toFinset ∪
            (Ω.anchors.map Prod.fst).toFinset)
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, not_or,
            not_exists, not_and, List.mem_toFinset] at hγ
          obtain ⟨⟨⟨⟨⟨hγΓ, hγυ⟩, hγτ'⟩, hγdest⟩, hγX⟩, hγA⟩ := hγ
          have hfresh : Γ.fresh γ := BC.LftCtx.fresh_iff.mpr hγΓ
          obtain ⟨hpre, hiγ⟩ := reorganization_freshBelow_sim hfresh hγX hi
          have hopγ := callPtr_bc_op_transfer (γ := γ) hi hstart hop
          obtain ⟨Ωl, vl, hl0, hchain, hstages, htypes, -, hkitArgs⟩ :=
            arguments_sim_framed_namespace (Γ := Γ.freshBelow γ) (ops := [op]) (Ωr := Ωs)
              (υr := fun _ => BC.Ty.fnPtr nfn C τs τ_fnout)
              hinj hf (fun c hc' => .assum (Finset.mem_union_left _ (hc hc'))) hty hstart
              (by
                intro k hk op' hget
                have hk0 : k = 0 := by simpa using hk
                subst hk0
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
                subst hget
                simpa only [operandWithSymbolicIds_eq_self] using hopγ)
              hiγ hv
          obtain ⟨himg₁, hinv₁, hframes₁, hvars₁⟩ := hstages 1 (by simp)
          /- The old landing kits (round m106I, plan item C): from the realized pre-state (`hold`)
             across the fresh lifetime and the pointer operand. -/
          have hkit₁ := hkitArgs (Env.OldKits_m106I.of_named (Γ := Γ.freshBelow γ) hold.1
            (Env.PromiseLandedInv.freshLive_m106I hi.core.wellFormedAndLive hfresh hγX rfl rfl
              hold.2.1) ((Env.CallReady.toSyn_m411A hold.2.2 hold.1).mono_m411A subset_rfl))
            1 (by simp)
          have heop := hchain 0 (by simp) op rfl
          simp only [List.range_zero, List.map_nil, List.reverse_nil, Env.consAnonList_nil,
            hl0, zero_add] at heop
          simp only [List.range_one, List.map_cons, List.map_nil, List.reverse_cons,
            List.reverse_nil, List.nil_append] at hinv₁ hvars₁ hkit₁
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
          rw [hvl] at hwfv hvalidv hinv₁ heop hkit₁
          have hD : D.WellFormed := hi.core.wellFormedAndLive.declsWf
          /- round m395A: no anchor pair of the caller's state starts at `γ` (`γ` is chosen fresh
             for the anchor pairs of `Ω`, which the pointer operand keeps) -/
          have hanγ : ∀ p ∈ (Ωl 1).anchors, p.1 ∉ ({γ} : Finset Lifetime) := by
            intro p hp hpγ
            rw [Finset.mem_singleton] at hpγ
            have hf₁ : ∀ g ∈ (Ωl 1).folds, g ∈ Ω.folds := fun g hg =>
              (EvalOp.folds_perm_fnPtr heop rfl).mem_iff.mp (by
                rw [Env.folds_consAnon]
                exact List.mem_append_right _ hg)
            exact hγA (List.mem_map.mpr ⟨p, Env.anchors_mem_of_folds hf₁ p hp, hpγ⟩)
          have hτfnv : τ_fn.ValidLifetimes (Γ.freshBelow γ) :=
            BC.Ty.ValidLifetimes.monoLive (fun _ h => Finset.mem_insert_of_mem h)
              ((allValidLifetimes_substSymbolicIds ν Γ τ_fn).mp (hτfn ▸ evalOp_value_allValid hop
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
          obtain ⟨hL₁, hP₁⟩ := Env.OldKits_m106I.dropFnPtr_m106I hkit₁
          /- the caller's readiness (round m407B) across the pointer operand -/
          have hold₁ : Env.LoansLanded D (Γ.freshBelow γ) (Ωl 1) ∧
              Env.PromiseLandedInv D (Γ.freshBelow γ) (Ωl 1) ∧
              Env.CallReady D (Γ.freshBelow γ) (Ωl 1) :=
            ⟨hL₁, hP₁, Env.CallReady.evalOpFnPtr_m407B hold.2.2 hold.1 heop rfl⟩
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
              (fun τ hτ hm => hγτ' (BC.Tys.mem_foldl_fullLifetimes hτ hm)) hγdest
          simp only [List.map_map, Function.comp_def, replaceDead_endDead] at hinst
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsymv, -⟩ := hwfv
          have hτsym : ∀ τ ∈ τs_i, τ.symbolicIds = ∅ := by
            intro τ hτ
            rw [hinst] at hτ
            obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
            rw [BC.Ty.replaceDead, BC.Ty.symbolicIds_mapOptLifetimes,
              BC.Ty.substLifetimes_eq_mapOpt, BC.Ty.symbolicIds_mapOptLifetimes]
            exact hsymv τ₀ h₀
          have hinstρ : τs_i = (τs_v.map (BC.Ty.substLifetimes ρ)).map
              (BC.Ty.replaceDead (Γ.freshBelow γ) γ) := by
            rw [hinst, List.map_map]
            rfl
          have hρget : ∀ (j : Nat) (τ : BC.Ty), τs_v[j]? = some τ →
              (τs_v.map (BC.Ty.substLifetimes ρ))[j]? = some (τ.substLifetimes ρ) :=
            fun j τ h => by rw [List.getElem?_map, h]; rfl
          obtain ⟨out, he_c, ho_c, hn_c, hframe_c, hcaller_c⟩ :=
            hcall hLower (Γ := Γ.freshBelow γ) (Φ := Φ) (protectedSymbols := protectedSymbols) hinj
              hτsym hty hf (fun c hc' => Finset.mem_union_left _ (hc hc')) hi₁ hold₁ hv₁ hbcCall hΦ
              (hP3.of_outFrames_eq hframes₁)
          have hγlive : BC.LftLive (Γ.freshBelow γ) γ := Finset.mem_insert_self _ _
          cases he_c with
          | callOutOfFuel hs hn ho => exact absurd hn (by omega)
          | callBodyStop hs hn hdecl hlenα hlenτ hwargs hm hminputs hσ hσlft hσty hstartC
              hchainC htypesC hfreshC hΓ₁ hentry hΩe hbody hstop hVV =>
              injection hs with hp' hf' hα' hτ' hops'
              subst hp' hf' hα' hτ' hops'
              rename_i f_d n'' σ₀ Γ₁ mC Ω_c Ω_e ρc θ ΩsC υsC
              subst hσ
              set σ : BC.RenSubst := ⟨ρc, θ⟩ with hσdef
              obtain rfl : n' = n'' := Nat.succ.inj hn
              obtain ⟨hlenτP, hσlftP, hσtyP, hαsEq, hτsEq⟩ :=
                callPtr_inst_facts (σ := σ) hinstρ hlγ hlenα hσlft hlenτ hσty
              have hwargsP : ∀ a ∈ f_d.typeVars, BC.Ty.WellFormed D Δ.toBC (σ.applyTy a) := by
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
              have hfreshP : SubstFresh σ.applyLft f_d (Γ.freshBelow γ) (f_d.lifetimes.map σ.applyLft)
                  (f_d.typeVars.map σ.applyTy) (ΩsP (mC + 1)) := by
                rw [hαsEq, hτsEq]
                exact hfreshC
              have hrule : EvalStmt D Δ Γ Ω (n' + 1) (.callPtr p op αs ops) out :=
                .callPtrBodyStop (σ := BC.Subst.ofRenaming ρc θ) (ρ_σ := ρc) (θ := θ) (ρ := ρ)
                  (Ωs := ΩsP) (υs := υsC) (m := mC) (Ω_c := Ω_c)
                  (Ω_e := Ω_e) (γ := γ) rfl rfl hpre heopP hγlive hdecl hm hminputs
                  (by simpa using hlenτP) rfl
                  hσlftP hρ
                  (fun j a τ h₁ h₂ => hσtyP j a _ h₁ (hρget j τ h₂))
                  (fun k hk op_k h => hchainC k hk op_k h) htypesC hwargsP
                  (hcons f_d hdecl σ hσlft) hfreshP hΓ₁ hentry hΩe hbody hstop hVV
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
          | callBodyReturn hs hn hdecl hlenα hlenτ hwargs hm hminputs hσ hσlft hσty hstartC
              hchainC htypesC hfreshC hΓ₁ hentry hΩe hbody hle hplace hwiden hwriteO hover hmove
              hforgetF hpop hdest hcompatD hforgetD hoverD hwriteD hΩ'' ho hVV hVout =>
              injection hs with hp' hf' hα' hτ' hops'
              subst hp' hf' hα' hτ' hops'
              rename_i f_d n'' σ₀ Γ₁ Γ' Ω'₁ v_o π_o Ω'₂ Ω'₃ Ω'₄ v_out v_dest π_destR Ω'₅ Ωr mC Ω_c
                Ω_e ρc θ ΩsC υsC
              subst hσ
              set σ : BC.RenSubst := ⟨ρc, θ⟩ with hσdef
              obtain rfl : n' = n'' := Nat.succ.inj hn
              subst ho
              obtain ⟨hlenτP, hσlftP, hσtyP, hαsEq, hτsEq⟩ :=
                callPtr_inst_facts (σ := σ) hinstρ hlγ hlenα hσlft hlenτ hσty
              have hwargsP : ∀ a ∈ f_d.typeVars, BC.Ty.WellFormed D Δ.toBC (σ.applyTy a) := by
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
              have hfreshP : SubstFresh σ.applyLft f_d (Γ.freshBelow γ) (f_d.lifetimes.map σ.applyLft)
                  (f_d.typeVars.map σ.applyTy) (ΩsP (mC + 1)) := by
                rw [hαsEq, hτsEq]
                exact hfreshC
              obtain ⟨hir, -⟩ := ho_c
              obtain ⟨ν', hinj', hagree', hmem'⟩ := hn_c
              have himgr : Ωr.toBCWithSymbolicIds ν' = Ω''_bc := by
                simpa using hmem'
              have hsubX : BC.Env.Subtype D Δ.toBC (Γ.freshBelow γ) (Ωr.toBCWithSymbolicIds ν') Ω' := by
                rw [himgr]
                exact hwidenFn (himgr ▸ image_bindings_wellFormedF hir.core.wellFormedAndLive ν')
              obtain ⟨hframeR, hvarsR, hkc_c⟩ := hframe_c
              /- round m395A: `hidden_pinned` through the call (a visible borrow of a named caller
                 binding with a hidden initial lifetime has it protected in `Γ`) -/
              have hVHP : Env.VisibleHiddenProt Γ Ωr :=
                callPtr_visibleHiddenProtAll_m395A (Ξ := Γ.freshBelow γ) hD hi hfresh heop hcaller_c
                  hir hdecl hlγ hτsym hinst (hsig f_d hdecl).2.2 hcwf.2 hcwf.1
              /- round m391A: the facts of every named caller binding at `Ωr`, for `hL1` (first
                 half) and for the landing cover of DF′ at the CallPtr `End {γ}` (second half,
                 `Call.callPtr_g19RunForms_m388A`) -/
              /- round m447A: stage (S) at every caller fact (the gate of the `End {γ}`) -/
              have hfacts447 := callerFacts_mbSyn_m447A (Ωr := Ωr) hi hγΓ hγX heop hanγ
              /- round m537A: its loan twin, the seventh caller fact (R-COV P1) -/
              have hfacts537 := callerFacts_nfSyn_m537 (Ωr := Ωr) hi hγΓ hγX heop
              have hblk : ∀ {x : String} {u' : Value},
                  (BC.Binder.named x, u') ∈ Ωr.curFrame.bindings →
                  (u'.Endable D Δ Γ ∨ u'.NoHardPendingIn (Env.hctx Γ Ωr) ∨
                    u'.HardCovered D Δ (Env.hctx Γ Ωr)) ∧
                    (∀ {pos : Nat}, Ωr.curFrame.bindings[pos]? = some (.named x, u') →
                      ∀ {Pc : PathElems} {c : Value}, Read u' Pc c → u'.ForgetFreeAlong Pc →
                      (∃ a, BC.LftDead (Env.hctx ((Γ.freshBelow γ).kill {γ}) Ωr) (some a) ∧
                        a ∈ c.hardInitLfts ∧ a ∈ c.ownInitLfts) →
                      (∀ ℓ α₀ α τ_p_0 τ_p w, c ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
                      ReorgEnd.EntryCovered_m380A D Δ (Γ.freshBelow γ) {γ} Ωr ⟨pos, Pc⟩ ∨
                        ∃ P₁ P₂ d, Pc = P₁ ++ P₂ ∧ Read u' P₁ d ∧
                          ∃ Α inside, BC.Forgettable D Δ.toBC
                            (Env.hctx ((Γ.freshBelow γ).kill {γ}) Ωr) Α inside d.toBC) ∧
                    (∀ {pos : Nat}, Ωr.curFrame.bindings[pos]? = some (.named x, u') →
                      ∀ {P : PathElems} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
                        {w : Value}, Read u' P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
                      ¬ ReorgEnd.EntryCovered_m380A D Δ (Γ.freshBelow γ) {γ} Ωr ⟨pos, P⟩ →
                      α₀ ∈ Ωr.hidden → α₀ ∈ Ωr.reach {γ} → α₀ ∉ Env.prot Γ Ωr →
                      HasType D Δ ((Env.hctx Γ Ωr).killOpt (some a)) ∅ w τ_p) ∧
                    (∀ {pos : Nat}, Ωr.curFrame.bindings[pos]? = some (.named x, u') →
                      ∀ {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty}
                        {w : Value}, Read u' P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
                      ¬ ReorgEnd.EntryCovered_m380A D Δ (Γ.freshBelow γ) {γ} Ωr ⟨pos, P⟩ →
                      α₀ ∈ Ωr.hidden → α₀ ∉ Env.prot Γ Ωr →
                      ¬ Ωr.InsideFoldedHidingChain ⟨pos, P⟩ α₀ →
                      HasType D Δ (Env.hctx Γ Ωr) ∅ w τ_p) ∧
                    (∀ {pos : Nat}, Ωr.curFrame.bindings[pos]? = some (.named x, u') →
                      u'.MbSynV_m443A (fun a => a ∉ Γ.live ∧ a ∉ Ωr.reach Γ.live) Ωr ∨
                        ∃ (u_c : Value) (P : PathElems) (v : Value),
                          u_c.MbSynV_m443A (fun a => a ∉ Γ.live ∧ a ∉ Ωr.reach Γ.live) Ωr ∧
                          Write u_c P v u' ∧ ∀ T, ReorgEnd.EntryCovered_m380A D Δ
                            (Γ.freshBelow γ) {γ} Ωr ⟨pos, P ++ T⟩) ∧
                    (∀ {pos : Nat}, Ωr.curFrame.bindings[pos]? = some (.named x, u') →
                      Value.SynV_m537 Value.SubjA_m402A (· ∉ Γ.live) Ωr u' ∨
                        ∃ (u_c : Value) (P : PathElems) (v : Value),
                          Value.SynV_m537 Value.SubjA_m402A (· ∉ Γ.live) Ωr u_c ∧
                          Write u_c P v u' ∧ ∀ T, ReorgEnd.EntryCovered_m380A D Δ
                            (Γ.freshBelow γ) {γ} Ωr ⟨pos, P ++ T⟩) := by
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
                      | lit | var | tuple | variants | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
                      | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
                      | deadShrBorrow | activatedResLoan | activatedResBorrow | box | adt | bot
                      | fnPtr | ifThenElse => trivial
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
                    /- nor a view of a mutable borrow there (round m39, w3) -/
                    have havVγ : ∀ a ∈ ({γ} : Finset Lifetime), (Ωl 1).AvoidsViewB a := by
                      intro a ha
                      obtain rfl := Finset.mem_singleton.mp ha
                      refine (EvalOp.avoidsView heop (Env.AvoidsViewB.of_allValid
                        (Ξ := Γ.extend Ω.hidden []) (fun b hb => ?_) fun hl => ?_)).2
                      · have hv := hi.core.wellFormedAndLive.allLive b
                          (by simpa only [Env.consAnonList] using hb)
                        simp only [Env.consAnonList] at hv
                        exact Value.AllValidLifetimes.hctx_iff.mp hv
                      · rcases (BC.LftCtx.extend_nil_live Γ Ω.hidden a).1 hl with h | h
                        · exact hγΓ h
                        · exact hγX h
                    /- nor a lifetime named by a fold header of a named binding there (round
                       m304A, fix C of `reports/bc3-wC-m300.md`): `γ` is fresh at the call -/
                    have hfrγ : ∀ a ∈ ({γ} : Finset Lifetime), Env.FreshAtCall_m304A a (Ωl 1) := by
                      intro a ha
                      refine ⟨havγ a ha, havVγ a ha, ?_⟩
                      obtain rfl := Finset.mem_singleton.mp ha
                      refine EvalOp.avoidsHdr_m304A heop (Env.AvoidsHdr_m304A.of_allValid
                        (Ξ := Γ.extend Ω.hidden []) (fun b hb => ?_) fun hl => ?_)
                      · have hv := hi.core.wellFormedAndLive.allLive b
                          (by simpa only [Env.consAnonList] using hb)
                        simp only [Env.consAnonList] at hv
                        exact Value.AllValidLifetimes.hctx_iff.mp hv
                      · rcases (BC.LftCtx.extend_nil_live Γ Ω.hidden a).1 hl with h | h
                        · exact hγΓ h
                        · exact hγX h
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
                            HasType D Δ ((Env.hctx (Γ.freshBelow γ) Ωr).killOpt (some α₀)) ∅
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
                              hlΓ _ hh'.2 (hne _ (by cases res with | false | true => simp [Value.hardInitLfts]))⟩
                            subst hr'
                            simp [Value.hardInitLfts]
                        | resBorrow =>
                            exact ⟨hlΓ _ hh'.1 (hne _ (by simp [Value.hardInitLfts])),
                              hlΓ _ hh'.2 (hne _ (by simp [Value.hardInitLfts]))⟩
                        | cyclicResLoan => exact hlΓ _ hh' (hne _ (by simp [Value.hardInitLfts]))
                        | cyclicResBorrow => exact hlΓ _ hh' (hne _ (by simp [Value.hardInitLfts]))
                        | lit | var | tuple | variants | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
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
                          ⟨vis, ℓ, Α_c, β₀, β, τ_f, τs, rfl⟩ | ⟨τ, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
                      · exact absurd (Value.Frozen.hardHeadLive_of ((hvarsR _ hmemΩ hy).read hdR)
                          fun a ha => (Env.hctx_live_mem_iff _ _ a).2
                            (.inl (Γ.frozenLive (hf ha)))) hh
                      · exact .inr (hres rfl hQv hy (Value.IsTypedContainer.isContentContainer_of_blocked htc hyd hyv
                            (hu'W.read hy))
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
                      · cases e with
                        | bot => simp [Value.forgetSourceAt] at hfe
                        | var | deref | loan | cycle | field | ifThenElse =>
                            simp [Value.childAt] at hyd
                      · cases e with
                        | bot => simp [Value.forgetSourceAt] at hfe
                        | var | deref | loan | cycle | field | ifThenElse =>
                            simp [Value.childAt] at hyd
                    /- round m391A: a dying node (a hard initial lifetime dead in `Γ ∪ hidden(Ωr)`) of
                       `u'`, other than a mutable borrow, along a path crossing no forgettability
                       source, outside the write: it is not visible (its own initial lifetime is
                       `γ`, `hown`), so it lies below a typed container, where the callee's
                       `FreshCovered` carry of `{γ}` gives it a forgettable ancestor-or-self -/
                    have hdeadγ : ∀ {Pc : PathElems} {c : Value} {a : Lifetime}, Read u' Pc c →
                        BC.LftDead (Env.hctx ((Γ.freshBelow γ).kill {γ}) Ωr) (some a) →
                        a ∈ c.hardInitLfts → a = γ := by
                      intro Pc c a hr hda hah
                      by_contra hne
                      have hla := (hu'B.read hr).hardInit_live_m391A hah
                      rw [BC.LftCtx.killSet_freshBelow hfresh.1] at hda
                      exact hda.not_live (hlΓ a hla hne)
                    have hnew : ∀ {Pc : PathElems} {c : Value}, Read u' Pc c →
                        u'.ForgetFreeAlong Pc →
                        (NamedView (Γ.freshBelow γ).live u_m u' ∨
                          ∃ u_c P w, NamedView (Γ.freshBelow γ).live u_m u_c ∧ Write u_c P w u' ∧
                            ¬ P <+: Pc) →
                        (u'.FreshCovered D Δ (Env.hctx (Γ.freshBelow γ) Ωr) {γ} ∨
                          ∃ u_c P w, u_c.FreshCovered D Δ (Env.hctx (Γ.freshBelow γ) Ωr)
                            {γ} ∧ u_c.VisibleAlong P ∧ Write u_c P w u' ∧ ¬ P <+: Pc) →
                        γ ∈ c.hardInitLfts → γ ∈ c.ownInitLfts →
                        (∀ ℓ α₀ α τ_p_0 τ_p w, c ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
                        ∃ P₁ P₂ d, Pc = P₁ ++ P₂ ∧ Read u' P₁ d ∧
                          ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx Γ Ωr) Α inside d.toBC := by
                      intro Pc c hr hfree hcase' hfc hγh hγo hnmb
                      rcases Read.visibleAlong_cover' hr with hvis |
                          ⟨Q₀, e, R, y, d, rfl, hQv, hy, hyd, hyv, hdR⟩
                      · exact absurd hγo (hown hr hvis hcase')
                      have hfe := Value.ForgetFreeAlong.forgetSourceAt_none hfree hy
                      rcases Value.visibleBlocked_cases hyd hyv with ⟨name, rfl⟩ | htc |
                          ⟨α₀, α, τ_f, τs, rfl⟩ | ⟨ℓ, α₀, α, τ_p, vis, β₀, β, τ_f, τs, rfl⟩ |
                          ⟨vis, ℓ, Α_c, β₀, β, τ_f, τs, rfl⟩ | ⟨τ, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
                          ⟨_, _, _, rfl⟩
                      · exfalso
                        exact hγΓ (Γ.frozenLive (hf
                          (((hvarsR _ hmemΩ hy).read hdR).hardInit_m391A hγh)))
                      · have hct := Value.IsTypedContainer.isContentContainer_of_blocked htc hyd hyv
                          (hu'W.read hy)
                        obtain ⟨-, hC⟩ : (∀ ℓ α₀ α τ_p_0 τ_p w,
                              Read d R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
                              α₀ ∈ ({γ} : Finset Lifetime) →
                              HasType D Δ ((Env.hctx (Γ.freshBelow γ) Ωr).killOpt (some α₀)) ∅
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
                              fun u hu hfr hmb hob =>
                                hfc.2 Q₀ e R y d u hQv hy hct hyd hu hfr hmb hob⟩
                          · exact hfc.write_beside hvisP hwr hQv hy hct hyd hn
                        obtain ⟨R₁, R₂, w', hR, hw', Α, inside, hf'⟩ :=
                          hC c hdR hfree hnmb ⟨γ, hγh, Finset.mem_singleton_self _⟩
                        exact ⟨Q₀ ++ e :: R₁, R₂, w', by rw [hR]; simp,
                          hy.append (Read.cons_iff.mpr ⟨d, hyd, hw'⟩), Α, inside, hf'.mono hle⟩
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
                      · cases e with
                        | bot => simp [Value.forgetSourceAt] at hfe
                        | var | deref | loan | cycle | field | ifThenElse =>
                            simp [Value.childAt] at hyd
                      · cases e with
                        | bot => simp [Value.forgetSourceAt] at hfe
                        | var | deref | loan | cycle | field | ifThenElse =>
                            simp [Value.childAt] at hyd
                    /- round m395A: E1 at the borrows of `u'` with a view, from the depth-0 view
                       kill-steps of the call at `{γ}` (`Call.g19SomeView_m395A`) -/
                    have hwfR : Env.WellFormed D Δ (Γ.freshBelow γ) Ωr false := by
                      simpa only [Env.consAnonList_nil] using hir.core.wellFormedAndLive.toWellFormed
                    have hhwR : Env.HiddenWf (Γ.freshBelow γ) Ωr := by
                      simpa [Env.consAnonList] using hir.hiddenWf
                    have hval' := Value.AllValidLifetimes.hctx_iff.mp hu'V
                    rcases hcase with ⟨hv, hPb⟩ | ⟨u_c, P, w, hv, hPb, hPv, hvisP, hwr⟩
                    · refine ⟨Or.inr (Or.inr (Value.HardCovered.of_nodes none
                        (fun _ _ h => by cases h) fun Pc c hr hfree _ hnf =>
                          hnode hr hfree (.inl hv) (.inl (hPb.1 {γ} hγF hγZ hfrγ)) hnf)), ?_,
                        fun {_} hget => g19SomeView_m395A hγΓ hwfR hhwR hle hVHP hget hval'
                          (fun hrv => hvarsR _ hmemΩ hrv) (fun _ h => Γ.frozenLive (hf h))
                          (fun hQv hy hct hyd _ ℓ α₀ a τ_p_0 τ_p w hdR hP =>
                            (hPb.2.2.2.1 {γ} hγF hγZ hfrγ hanγ) _ _ _ _ _ ℓ α₀ a τ_p_0 τ_p w hQv hy
                              hct hyd hdR hP),
                        fun {_} hget => g19NoneView_m401 hwfR hhwR hle hVHP hget
                          (fun hrv => hvarsR _ hmemΩ hrv) (fun _ h => Γ.frozenLive (hf h))
                          (fun hQv hy hct hyd _ ℓ α₀ τ_p_0 τ_p w hdR hnh hh =>
                            (hPb.2.2.2.2.1 {γ} hanγ) _ _ _ _ _ ℓ α₀ τ_p_0 τ_p w hQv hy hct hyd hdR
                              hnh hh),
                        fun {_} _ => .inl (hfacts447 u' hPb),
                        fun {_} _ => .inl (hfacts537 u' hPb)⟩
                      intro pos _ Pc c hr hfree ⟨a, hda, hah, hao⟩ hnmb
                      have hγa := hdeadγ hr hda hah
                      rw [hγa] at hah hao
                      rw [BC.LftCtx.killSet_freshBelow hfresh.1]
                      exact .inr (hnew hr hfree (.inl hv) (.inl (hPb.1 {γ} hγF hγZ hfrγ)) hah hao
                        hnmb)
                    · have hwsrc : ∃ T : BC.Ty, BC.Subtype D Δ.toBC (Env.hctx Γ Ωr) ∅ w.toBC T ∧
                          T.Endable D Δ.toBC (Env.hctx Γ Ωr) ∧ T.ValidLifetimes (Env.hctx Γ Ωr) ∧
                          T.ValidLifetimes (Γ.freshBelow γ) ∧ T.LiveLifetimes (Env.hctx Γ Ωr) ∧
                          T.WellFormed D Δ.toBC := by
                        have hD : D.WellFormed := hi.core.wellFormedAndLive.declsWf
                        obtain ⟨hwS, hsubS, -⟩ := hsig f_d hdecl
                        obtain ⟨χ, hχ⟩ := hinj.hasLeftInverse
                        have hid : χ ∘ ν = id := funext hχ
                        have hτsγ : τs_i.map (BC.Ty.substSymbolicIds ν) = τs_i :=
                          (List.map_congr_left (fun τ hτ =>
                            BC.Ty.substSymbolicIds_eq_self_of_symbolicIds τ (hτsym τ hτ))).trans
                            (List.map_id _)
                        have heq := hPv.2 f_d hdecl
                        rw [hτsγ, Value.toBCWithSymbolicIds] at heq
                        have hsubχ := hsubS.substSymbolicIds_of_compatRec hD
                          (fun hw hl => hw.compat_substSymbolicIds hl χ) hwS.toL hwS.closed
                          hcwf.2.closed
                        rw [← heq, BC.Ty.substSymbolicIds_comp, hid, BC.Ty.substSymbolicIds_id]
                          at hsubχ
                        have hlT := BC.Ty.allLive_substSymbolicIds χ _ hcwf.1
                        have hsubΓ : BC.Subtype D Δ.toBC Γ ∅ w.toBC (τ_out.substSymbolicIds χ) := by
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
                          rcases BC.Ty.mem_substDecl_lifetimes _ hm with h | ⟨τ, hτ, hmτ⟩
                          · obtain ⟨α, hα, hαx⟩ := List.mem_map.mp h
                            cases hαx
                            exact hXnl x hx (hlγ x hα)
                          · rw [hinst] at hτ
                            obtain ⟨τ₀, -, rfl⟩ := List.mem_map.mp hτ
                            rcases BC.lifetimes_replaceDead hmτ with h | ⟨-, hnd⟩
                            · subst h
                              exact hXnl _ hx hγlive
                            · exact hXnl x hx (by_contra fun hn => hnd (BC.LftDead.dead rfl hn))
                        have hTfree : ∀ x ∈ Ωr.hidden, x ∉ (τ_out.substSymbolicIds χ).lifetimes :=
                          fun x hx hm => hXnl x hx (Finset.mem_insert_of_mem
                            (BC.Ty.lifetimes_allLive hlT.allValid x hm))
                        obtain ⟨⟨Xw, hwW, -⟩, -⟩ := hPv
                        have hwL := (hwW.weak hD).toBCWF.toL
                        have hcw := (hwW.weak hD).toBC_closed
                        have hlTX : (τ_out.substSymbolicIds χ).LiveLifetimes
                            (Env.hctx Γ Ωr) :=
                          hlT.mono fun _ h => (Env.hctx_live_mem_iff _ _ _).2 (.inl h)
                        exact ⟨_, BC.Subtype.hctx_of_not_mem hD hfree hTfree hwL hcw
                            ((hsubΓ.closed_iff hD).mp hcw) hsubΓ,
                          BC.Ty.LiveLifetimes.endable _ (hcwf.2.substSymbolicIds χ) hlTX,
                          hlTX.allValid,
                          (hlT.mono fun _ h => Finset.mem_insert_of_mem h).allValid, hlTX,
                          hcwf.2.substSymbolicIds χ⟩
                      have hwcov : w.HardCovered D Δ (Env.hctx Γ Ωr) :=
                        let ⟨_, h₁, h₂, h₃, _⟩ := hwsrc
                        .source h₁ h₂ h₃
                      /- below the destination: an entry cover (the output's endable source, the
                         nodes above it visible with live hard heads) -/
                      have hcovP : ∀ {pos : Nat}, Ωr.curFrame.bindings[pos]? = some (.named x, u') →
                          ∀ T, ReorgEnd.EntryCovered_m380A D Δ (Γ.freshBelow γ) {γ} Ωr
                            ⟨pos, P ++ T⟩ := by
                        intro pos hget T
                        have hlt : pos < Ωr.curFrame.bindings.length :=
                          (List.getElem?_eq_some_iff.mp hget).1
                        have hgetR : Ωr.bindings[pos]? = some (.named x, u') := by
                          rw [← Env.curFrame_bindings_getElem? hlt]
                          exact hget
                        have hl : Ωr.lookup pos = some u' := by simp [Env.lookup, hgetR]
                        have hvisP' : u'.VisibleAlong P :=
                          (hwr.visibleAlong_iff P fun e S h => by
                            have := congrArg List.length h
                            simp at this).mpr hvisP
                        obtain ⟨Tw, hsubw, hendw, -, hvalw, hliveW, hwfW⟩ := hwsrc
                        have hK : (Env.hctx (Γ.freshBelow γ) Ωr).kill
                            (({γ} : Finset Lifetime).filter (· ∉ Ωr.hidden)) = Env.hctx Γ Ωr := by
                          rw [Env.hctx_killSet_filter hXnl'
                            (BC.LftCtx.noOutliveFrozen_freshBelow hfresh.1),
                            BC.LftCtx.killSet_freshBelow hfresh.1]
                        /- round m463B: and the destination's visible, all-live-bounded form
                           (`ReorgEnd.EntryVis_m463B`) -/
                        refine ⟨P, T, rfl, ⟨fun Q₁ e Q₂ hQ => ?_, w, .base hl hwr.readback, .inl
                          ⟨∅, Tw, by rw [hK]; exact hsubw, by rw [hK]; exact hendw, hvalw⟩⟩,
                          u', w, Tw, hl, hvisP', hwr.readback,
                          by rw [BC.LftCtx.killSet_freshBelow hfresh.1]; exact hsubw,
                          by rw [BC.LftCtx.killSet_freshBelow hfresh.1]; exact hliveW, hwfW⟩
                        have hrP := hwr.readback
                        rw [hQ] at hrP
                        obtain ⟨n, hn, -⟩ := Read.split hrP
                        have hvQ : u'.VisibleAlong (Q₁ ++ e :: Q₂) := hQ ▸ hvisP'
                        obtain ⟨_, hvc⟩ := Value.VisibleAlong.visibleChildAt_of_read hvQ hn
                        have hnP : ¬ P <+: Q₁ := fun ⟨Z, hZ⟩ => by
                          have h1 := congrArg List.length hZ
                          have h2 := congrArg List.length hQ
                          simp at h1 h2
                          omega
                        have hhh := hvisLive hn (hvQ.prefix (B := e :: Q₂))
                          (.inr ⟨u_c, P, w, hv, hwr, hnP⟩)
                        refine ⟨n, .base hl hn, ?_⟩
                        rw [BC.LftCtx.killSet_freshBelow hfresh.1]
                        exact Value.coverNode_of_visible_m380A hvc hhh
                      refine ⟨Or.inr (Or.inr (Value.HardCovered.of_nodes (some P)
                        (fun T c hT hr => ?_) fun Pc c hr hfree hn hnf =>
                          hnode hr hfree (.inr ⟨u_c, P, w, hv, hwr, hn P rfl⟩)
                            (.inr ⟨u_c, P, w, hPb.1 {γ} hγF hγZ hfrγ, hvisP, hwr, hn P rfl⟩) hnf)),
                        ?_, fun {_} hget => g19SomeView_m395A hγΓ hwfR hhwR hle hVHP hget hval'
                          (fun hrv => hvarsR _ hmemΩ hrv) (fun _ h => Γ.frozenLive (hf h))
                          (fun {Q₀ e R y d} hQv hy hct hyd hnce ℓ α₀ a τ_p_0 τ_p w' hdR hP => by
                            by_cases hPw : P <+: Q₀ ++ e :: R
                            · obtain ⟨T, hT⟩ := hPw
                              rw [← hT] at hnce
                              exact absurd (hcovP hget T) hnce
                            · exact (hPb.2.2.2.1 {γ} hγF hγZ hfrγ hanγ).write_beside hvisP hwr hQv
                                hy hct hyd hPw ℓ α₀ a τ_p_0 τ_p w' hdR hP),
                        fun {_} hget => g19NoneView_m401 hwfR hhwR hle hVHP hget
                          (fun hrv => hvarsR _ hmemΩ hrv) (fun _ h => Γ.frozenLive (hf h))
                          (fun {Q₀ e R y d} hQv hy hct hyd hnce ℓ α₀ τ_p_0 τ_p w' hdR hnh hh => by
                            by_cases hPw : P <+: Q₀ ++ e :: R
                            · obtain ⟨T, hT⟩ := hPw
                              rw [← hT] at hnce
                              exact absurd (hcovP hget T) hnce
                            · exact (hPb.2.2.2.2.1 {γ} hanγ).write_beside hvisP hwr hQv hy hct hyd
                                hPw ℓ α₀ τ_p_0 τ_p w' hdR hnh hh),
                        fun {_} hget => .inr ⟨u_c, P, w, hfacts447 u_c hPb, hwr, hcovP hget⟩,
                        fun {_} hget => .inr ⟨u_c, P, w, hfacts537 u_c hPb, hwr, hcovP hget⟩⟩
                      · cases hT
                        obtain rfl := Read.det hr hwr.readback
                        exact hwcov
                      intro pos hget Pc c hr hfree ⟨a, hda, hah, hao⟩ hnmb
                      have hγa := hdeadγ hr hda hah
                      rw [hγa] at hah hao
                      by_cases hP : P <+: Pc
                      · /- below the destination: an entry cover (the output's endable source, the
                           nodes above it visible with live hard heads) -/
                        left
                        obtain ⟨T, rfl⟩ := hP
                        exact hcovP hget T
                      · rw [BC.LftCtx.killSet_freshBelow hfresh.1]
                        exact .inr (hnew hr hfree (.inr ⟨u_c, P, w, hv, hwr, hP⟩)
                          (.inr ⟨u_c, P, w, hPb.1 {γ} hγF hγZ hfrγ, hvisP, hwr, hP⟩) hah hao hnmb)
              have hccR : Ωr.ClosedCycles := by
                simpa only [Env.consAnonList_nil] using hir.closedCycles
              /- round m395A: E1 at the borrows with a view (third half of `hblk`) -/
              have hsomeR : ∀ a, ReorgEnd.G19EntryAt_m395A D Δ (Γ.freshBelow γ) {γ} Ωr (some a) := by
                rintro a π ℓ α₀ τ_p_0 τ_p w hr hlt ⟨x, r, hget, -⟩ hnce hh hp hnp -
                rw [BC.LftCtx.killSet_freshBelow hfresh.1] at hnp ⊢
                have hγr : α₀ ∈ Ωr.reach {γ} := by
                  obtain ⟨ζ, hζ, ht⟩ := Env.mem_reach.mp hp
                  rcases Finset.mem_insert.mp hζ with rfl | hζ
                  · exact Env.mem_reach.mpr ⟨_, Finset.mem_singleton_self _, ht⟩
                  · exact absurd (Env.mem_reach.mpr ⟨ζ, hζ, ht⟩) hnp
                have hgetR : Ωr.bindings[π.pos]? = some (.named x, r) := by
                  rw [← Env.curFrame_bindings_getElem? hlt]
                  exact hget
                obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
                rw [hgetR] at hb
                cases hb
                exact (hblk (List.mem_of_getElem? hget)).2.2.1 hget hrd hnce hh hγr hnp
              /- round m401B: E1 at the borrows with no view (fourth part of `hblk`; the former
                 residue `Call.callPtr_g19EntryNone_TODO`) -/
              have hnoneR : ReorgEnd.G19EntryAt_m395A D Δ (Γ.freshBelow γ) {γ} Ωr none := by
                rintro π ℓ α₀ τ_p_0 τ_p w hr hlt ⟨x, r, hget, -⟩ hnce hh - hnp hifc
                rw [BC.LftCtx.killSet_freshBelow hfresh.1] at hnp ⊢
                have hgetR : Ωr.bindings[π.pos]? = some (.named x, r) := by
                  rw [← Env.curFrame_bindings_getElem? hlt]
                  exact hget
                obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
                rw [hgetR] at hb
                cases hb
                exact (hblk (List.mem_of_getElem? hget)).2.2.2.1 hget hrd hnce hh hnp hifc
              obtain ⟨Ω_fin, hpost, hifin, ⟨η, hηagree, himgfin⟩, hframefin, hvarsfin, hkfin,
                hkfinN, hkfinR, hkfinS⟩ :=
                callPtr_return (Φ := Φ) protectedSymbols hinj' hfresh hf hir hsubX hvalΩ' hvarsR
                  (fun hmem => (hblk hmem).1)
                  (by
                    /- G-19 (R1′ at the fresh-lifetime End), from the `InitProtAt` carry
                       (`Frame/InitProtCallPtr.lean`). -/
                    exact callPtr_visibleHiddenProtIfHard (Ξ := Γ.freshBelow γ) hD hi hfresh heop
                      hcaller_c hir hdecl hlγ hτsym hinst (hsig f_d hdecl).2.2 hcwf.2 hcwf.1)
                  /- `hdying` at the fresh-lifetime End (V9), from the same carry and the
                     `fnptr`-mode output subtyping (`Frame/DyingLoansCallPtr.lean`). -/
                  (callPtr_dyingLoansIfHard (Ξ := Γ.freshBelow γ) hD hi hfresh heop hcaller_c hdecl
                    hτsym (hsig f_d hdecl).2.2 hcwf.2 hcwf.1)
                  /- the current frame's anchor form at the fresh-lifetime End (round m205B, plan
                     7c′ step D), from the anchor half of the same carry and R2
                     (`Frame/AnchCallPtr.lean`) -/
                  (callPtr_curAnchIfHard_m205B (Ξ := Γ.freshBelow γ) hD hi hfresh heop hcaller_c
                    hdecl hτsym (hsig f_d hdecl).2.2 hcwf.2 hcwf.1)
                  /- round m384A: the G19 forms at the fresh-lifetime End (the former residue
                     `ReorgEnd.tckResidual_open_TODO`, `Frame/G19CallPtr384.lean`); round m388A:
                     from the two entry facts E1 and DF (`Frame/G19Run388.lean`); round m391A: DF
                     from the closed cycles and the landing cover of `hblk` -/
                  (callPtr_g19RunForms_m388A hsomeR hnoneR hccR
                    fun {_} {_} {_} hget _ {_} {_} hr hff ha hnmb =>
                      (hblk (List.mem_of_getElem? hget)).2.1 hget hr hff ha hnmb)
                  /- round m447A: stage (E)'s phase-start facts at the fresh-lifetime End, from
                     the same landing cover (DF′) and stage (S) (`hblk`'s fifth part) -/
                  (callPtr_pinIfHard_m447A (BC.LftCtx.killSet_freshBelow hfresh.1)
                    (fun x hx hl => hir.hiddenWf.not_live x (by simpa [Env.consAnonList] using hx)
                      (Finset.mem_insert_of_mem hl))
                    hccR
                    (fun {_} {_} {_} hget _ {_} {_} hr hff ha hnmb =>
                      (hblk (List.mem_of_getElem? hget)).2.1 hget hr hff ha hnmb)
                    (fun {_} {_} {_} hget => (hblk (List.mem_of_getElem? hget)).2.2.2.2.1 hget)
                    fun {_} {_} {_} hget => (hblk (List.mem_of_getElem? hget)).2.2.2.2.2 hget)
              have hrule : EvalStmt D Δ Γ Ω (n' + 1) (.callPtr p op αs ops)
                  (.state .unit Γ Ω_fin) :=
                .callPtrBodyReturn (σ := BC.Subst.ofRenaming ρc θ) (ρ_σ := ρc) (θ := θ) (ρ := ρ)
                  (Ωs := ΩsP) (υs := υsC) (m := mC) (Ω_c := Ω_c)
                  (Ω_e := Ω_e) (γ := γ) rfl rfl hpre heopP hγlive hdecl hm hminputs
                  (by simpa using hlenτP) rfl
                  hσlftP hρ
                  (fun j a τ h₁ h₂ => hσtyP j a _ h₁ (hρget j τ h₂))
                  (fun k hk op_k h => hchainC k hk op_k h) htypesC hwargsP
                  (hcons f_d hdecl σ hσlft) hfreshP hΓ₁ hentry hΩe hbody hle hplace hwiden
                  hwriteO hover hmove hforgetF hpop hdest hcompatD hforgetD hoverD hwriteD hΩ''
                  hpost rfl hVV hVout
              have hmemOut : BC.Outcome.state .unit Γ (Ω_fin.toBCWithSymbolicIds η) ∈ Out := by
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
                      ⟨fun _ hc => .assum (Finset.mem_union_left _ hc), fun _ hx => .dead rfl hx⟩
                      hX' hX')).trans
                  (Env.KillCarry.of_outFrames_eq hframes₁ (fun a ha =>
                    EvalOp.hidden_mem heop (fun _ h => h) a
                      (by rw [Env.hidden_consAnon]; exact List.mem_append_right _ ha))
                    (Env.anchors_mem_of_folds fun f hf => by
                      simpa only [Env.folds_consAnon, Value.folds, List.nil_append] using
                        EvalOp.folds_mem heop f hf))
                /- round m262B: the N half of the operand step (the anchor pairs only shrink) -/
                have hpre_N : Env.NCarryR_m262B D Γ.frozen Ω (Ωl 1) :=
                  Env.NCarryR_m262B.of_anchorsSub_m262B (Γ := Γ) subset_rfl
                    (by simpa only [Env.consAnonList_nil] using hi.outerUnexposed)
                    (by simpa only [Env.consAnonList_nil] using hi.hiddenWf)
                    (fun _ _ h => h.of_outFrames_eq hframes₁)
                    (Env.anchors_sub_of_folds_m262B
                      (by simpa only [Env.consAnonList_nil] using hi₁.hiddenWf.1)
                      (fun f hf => by
                        simpa only [Env.folds_consAnon, Value.folds, List.nil_append] using
                          EvalOp.folds_mem heop f hf)
                      fun a ha => EvalOp.hidden_mem heop (fun _ h => h) a
                        (by rw [Env.hidden_consAnon]; exact List.mem_append_right _ ha))
                /- round m342B: the reach-tracked carry of the operand step: the fresh lifetime
                   (`addLive_m342`), the context made `Γ.freshBelow γ`, the operand's write -/
                have hpre_R : Env.RCarryB_m342 D Δ Γ.frozen Γ Ω (Γ.freshBelow γ) (Ωl 1) :=
                  .ofF_m342 fun _ => ((Env.RCarryF_m297A.addLive_m342 hi hfresh hγX).trans
                    (Env.RCarryF_m297A.of_ctxLe_m342 (Ξ := Γ.addLive γ) (Ξ' := Γ.freshBelow γ)
                      ⟨fun _ hc => .assum (Finset.mem_union_left _ hc), fun _ hx => .dead rfl hx⟩
                      hX' hX')).trans
                  (Env.RCarryF_m297A.of_outFrames hframes₁
                    (Env.anchors_sub_of_folds_m262B
                      (by simpa only [Env.consAnonList_nil] using hi₁.hiddenWf.1)
                      (fun f hf => by
                        simpa only [Env.folds_consAnon, Value.folds, List.nil_append] using
                          EvalOp.folds_mem heop f hf)
                      fun a ha => EvalOp.hidden_mem heop (fun _ h => h) a
                        (by rw [Env.hidden_consAnon]; exact List.mem_append_right _ ha))
                    (fun a ha => EvalOp.hidden_mem heop (fun _ h => h) a
                      (by rw [Env.hidden_consAnon]; exact List.mem_append_right _ ha))
                    (Env.hctx_le_of_anchors (fun a ha => EvalOp.hidden_mem heop (fun _ h => h) a
                        (by rw [Env.hidden_consAnon]; exact List.mem_append_right _ ha))
                      (Env.anchors_mem_of_folds fun f hf => by
                        simpa only [Env.folds_consAnon, Value.folds, List.nil_append] using
                          EvalOp.folds_mem heop f hf)))
                /- round m372B: the per-depth syntactic clauses of the operand step -/
                have hpre_S : Env.SynCarry_m372B Γ.frozen Ω (Ωl 1) :=
                  Env.SynCarry_m372B.of_outFramesAnc_m372B hframes₁
                    (Env.anchors_mem_of_folds fun f hf => by
                      simpa only [Env.folds_consAnon, Value.folds, List.nil_append] using
                        EvalOp.folds_mem heop f hf)
                exact ((OutcomeCarry.of_outFrames (fun _ => hpre_k) hframes₁ hpre_N hpre_R
                  hpre_S).trans hkc_c).trans
                  ⟨fun hΦ hP3 => hkfin _ (fun _ => Finset.Subset.refl _) hΦ hP3,
                    hkfinN.mono (Finset.Subset.refl _), hkfinR.mono_m342 (Finset.Subset.refl _),
                    hkfinS.mono (Finset.Subset.refl _)⟩
              rw [← hframes₁]
              exact hframeR.trans (hframefin.toOn _)
          | abort hs | nop hs | «return» hs | «break» hs | «continue» hs | assign hs | free hs
          | switchBranch hs | switchFallback hs | «match» hs | matchVariants hs | loopOutOfFuel hs
          | loopContinue hs
          | loopExit hs | callPtrOutOfFuel hs | callPtrBodyReturn hs | callPtrBodyStop hs
          | switchSymbolic hs | assignAbort hs => cases hs
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he | free he
  | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
  | call he =>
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
