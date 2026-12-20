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
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatements
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.RvalueR342

@[expose] public section

open scoped Classical

namespace BorrowCheck.LLBCA.Call


/-- The frozen-induction interface of a call through a function pointer, decoupled into
    `(Γ_bc, Γ_l)`, the exact analogue of `CallFrozenInductionStep` for `Eval-CallPtr`. -/
def CallPtrFrozenInductionStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) : Prop :=
  ∀ {n : Nat},
    (∀ m, m < n → SourceBlockAt D Δ Γ₀ m) →
    ∀ {Γ_bc Γ_l : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env} {p : BC.Place} {op : BC.Operand}
      {αs : List Lifetime} {ops : List BC.Operand} {ν : SymbolicId → SymbolicId}
      {protectedSymbols : Finset SymbolicId} {Out : Set BC.Outcome},
    Function.Injective ν →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ_l.frozen →
    Γ₀.live ⊆ Γ_l.live →
    (∀ c ∈ Γ₀.constraints, BC.LftLe Γ_l (some c.shorter) (some c.longer)) →
    BC.LftCtx.ConservativeExt Γ_bc Γ_l →
    Env.UpIsolated Γ_bc Γ_l Ω →
    BC.Env.ValidLifetimes Γ_bc (Ω.toBCWithSymbolicIds ν) →
    (∀ x v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live) →
    Env.SimInvariant D Δ Γ_l [] Ω →
    Env.LoansLanded D Γ_l Ω ∧ Env.PromiseLandedInv D Γ_l Ω ∧ Env.CallReady D Γ_l Ω ∧
      Env.RbCallReady Ω →
    (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    BC.EvalStmt D Δ.toBC Γ_bc (Ω.toBCWithSymbolicIds ν) (.callPtr p op αs ops) Out →
    (∀ k, Γ₀.frozen ⊆ Φ k) →
    Env.TrackedUnexposed D (fun _ => Γ_l.frozen) Φ Ω →
    ∃ out, EvalStmt D Δ Γ_l Ω n (.callPtr p op αs ops) out ∧
      Outcome.CallSimResult D Δ Γ_bc Γ_l ν protectedSymbols Out out ∧
      OutcomeFrame D Δ Γ_l.frozen Γ₀ Φ Γ_l Ω out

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
  have hup_orig : Env.UpWf Γ (Env.consAnon (.fnPtr f τs τ_fn τ_fn_0) Ω) := h.upWf
  have hup_pop : Env.UpWf Γ (Env.consAnonList [] Ω) := by
    rw [Env.consAnonList_nil]
    refine ⟨fun c hc => ?_, fun c hc β hle x u hm => ?_, fun β hβ c hc hr => ?_⟩
    · have hc' : c ∈ (Env.consAnon (.fnPtr f τs τ_fn τ_fn_0) Ω).upConstraints := hc
      obtain ⟨h1, h2⟩ := hup_orig.1 c hc'
      exact ⟨List.mem_toFinset.mpr (by simpa [Env.consAnonList] using hhid ▸ List.mem_toFinset.mp h1),
        h2⟩
    · exact hup_orig.2.1 c hc β hle x u (by simp [Env.bindings_consAnon, hm])
    · exact hup_orig.2.2 β hβ c hc
        (Env.reach_mono_of_anchors subset_rfl (fun p hp => (hanc7 p).mp hp) hr)
  have hpin2V_pop : Env.CurHiddenPinned2V Γ (Env.consAnonList [] Ω) := by
    have horig : Env.CurHiddenPinned2V Γ (Env.consAnon (.fnPtr f τs τ_fn τ_fn_0) Ω) :=
      h.curHiddenPinned2V
    rw [Env.consAnonList_nil]
    intro π ℓ α₀ a τ_p_0 τ_p w hr hnotcur ⟨x, root, hb, hpin⟩ ha
    have hC : ∀ b, Env.chain Ω b = Env.chain (Env.consAnon (.fnPtr f τs τ_fn τ_fn_0) Ω) b :=
      fun b => Env.chain_congr (by simpa [Env.consAnonList] using hhid.symm)
        (by simp [Env.anchors_consAnon, Value.anchorList, Value.folds]) b
    have hprot := horig ⟨π.pos + 1, π.projs⟩ ℓ α₀ a τ_p_0 τ_p w
      (consAnon_envRead_succ.mpr hr)
      (by
        intro hout
        apply hnotcur
        unfold Env.OutsideCurFrame at hout ⊢
        simp [Env.curFrame_consAnon] at hout
        omega)
      ⟨x, root, by simpa [Env.bindings_consAnon] using hb,
        Value.PinnableAlong.mono (fun η hη => hη.imp id fun hc => hC a ▸ hc) hpin⟩
      (by simpa [Env.consAnonList] using hhid.symm ▸ ha)
    exact Env.reach_mono_of_anchors subset_rfl (fun p hp => (hanc7 p).mpr hp) hprot
  obtain ⟨⟨hwf, hanon, hfrozen, hanch⟩, hclosed, hacyc, hhw, hpin, hlinks, hfks, horc, hac⟩ := h
  obtain ⟨hpin', hlinks', hfks'⟩ :=
    Env.selfrefFields_tail (by simp [Value.loans]) (by simp [Value.hidden]) ⟨hpin, hlinks, hfks⟩
  -- route (K): the function pointer is popped
  have hkT : Env.SimKitH D Δ Γ [] Ω := hkS.popPlain rfl
  refine Env.SimInvariant.PreFlip.toSimHO_m90I (hvf := hvf) (hkh := hkT) (hlo := hlo) (hplo := hplo)
    (hks := hks) (hfva := hfva) (hou := hou) (hnf := hnf) (hrb := hrb) (hmb := hmb)
    (hpin2V := hpin2V_pop) ?_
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
        exact List.mem_cons_of_mem _ hm⟩), hp2, hacy, Env.FrozenKillSteps2W.ofReal hfks2, hup_pop⟩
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


/-! ### Fresh-Clone Amalgamation `ψ` (`CE-CallPtr-Up`) -/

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

private def pairSwap : List (Lifetime × Lifetime) → Lifetime → Lifetime
  | [], x => x
  | (a, b) :: ps, x =>
      if x = a then b else if x = b then a else pairSwap ps x

private theorem pairSwap_involutive :
    ∀ {ps : List (Lifetime × Lifetime)},
      (ps.map Prod.fst).Nodup → (ps.map Prod.snd).Nodup →
      List.Disjoint (ps.map Prod.fst) (ps.map Prod.snd) →
      Function.Involutive (pairSwap ps)
  | [], _, _, _, _ => rfl
  | (a, b) :: ps, h1, h2, hdis, x => by
      simp only [List.map_cons, List.nodup_cons] at h1 h2
      have hab : a ≠ b := fun he =>
        hdis (List.mem_cons_self ..) (by rw [he]; exact List.mem_cons_self ..)
      have hdis' : List.Disjoint (ps.map Prod.fst) (ps.map Prod.snd) := fun u hu hv =>
        hdis (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hv)
      have hne_rec : ∀ y, y ≠ a → y ≠ b → pairSwap ps y ≠ a ∧ pairSwap ps y ≠ b := by
        intro y hya hyb
        suffices ∀ (qs : List (Lifetime × Lifetime)) (z : Lifetime),
            a ∉ qs.map Prod.fst → a ∉ qs.map Prod.snd →
            b ∉ qs.map Prod.fst → b ∉ qs.map Prod.snd →
            z ≠ a → z ≠ b → pairSwap qs z ≠ a ∧ pairSwap qs z ≠ b from
          this ps y h1.1 (fun hm => hdis (List.mem_cons_self ..) (List.mem_cons_of_mem _ hm))
            (fun hm => hdis (List.mem_cons_of_mem _ hm) (List.mem_cons_self ..)) h2.1 hya hyb
        intro qs
        induction qs with
        | nil => intro z _ _ _ _ hza hzb; exact ⟨hza, hzb⟩
        | cons q qs ih =>
            intro z ha1 ha2 hb1 hb2 hza hzb
            simp only [List.map_cons, List.mem_cons, not_or] at ha1 ha2 hb1 hb2
            simp only [pairSwap]
            by_cases hz1 : z = q.1
            · rw [if_pos hz1]; exact ⟨Ne.symm ha2.1, Ne.symm hb2.1⟩
            · rw [if_neg hz1]
              by_cases hz2 : z = q.2
              · rw [if_pos hz2]; exact ⟨Ne.symm ha1.1, Ne.symm hb1.1⟩
              · rw [if_neg hz2]; exact ih z ha1.2 ha2.2 hb1.2 hb2.2 hza hzb
      by_cases hxa : x = a
      · subst hxa; simp [pairSwap, hab.symm]
      · by_cases hxb : x = b
        · subst hxb; simp [pairSwap]
        · have ⟨hpa, hpb⟩ := hne_rec x hxa hxb
          simp only [pairSwap, if_neg hxa, if_neg hxb, if_neg hpa, if_neg hpb]
          exact pairSwap_involutive h1.2 h2.2 hdis' x

private theorem pairSwap_fst_mem :
    ∀ {ps : List (Lifetime × Lifetime)},
      (ps.map Prod.fst).Nodup → (ps.map Prod.snd).Nodup →
      List.Disjoint (ps.map Prod.fst) (ps.map Prod.snd) →
      ∀ x ∈ ps.map Prod.fst, pairSwap ps x ∈ ps.map Prod.snd
  | [], _, _, _, _, hx => by simp at hx
  | (a, b) :: ps, h1, h2, hdis, x, hx => by
      simp only [List.map_cons, List.nodup_cons] at h1 h2
      simp only [List.map_cons, List.mem_cons] at hx ⊢
      rcases hx with rfl | hx
      · simp only [pairSwap]; exact .inl rfl
      · have hxa : x ≠ a := fun he => h1.1 (he ▸ hx)
        have hxb : x ≠ b := fun he =>
          hdis (List.mem_cons_of_mem _ hx) (by rw [he]; exact List.mem_cons_self ..)
        simp only [pairSwap, if_neg hxa, if_neg hxb]
        exact .inr (pairSwap_fst_mem h1.2 h2.2 (fun u hu hv =>
          hdis (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hv)) x hx)

private theorem pairSwap_fix_outside :
    ∀ {ps : List (Lifetime × Lifetime)} {x : Lifetime},
      x ∉ ps.map Prod.fst → x ∉ ps.map Prod.snd → pairSwap ps x = x
  | [], _, _, _ => rfl
  | (a, b) :: ps, x, h1, h2 => by
      simp only [List.map_cons, List.mem_cons, not_or] at h1 h2
      simp only [pairSwap, if_neg h1.1, if_neg h2.1]
      exact pairSwap_fix_outside h1.2 h2.2

/-- Choose an involutive swap bijection `ψ` cloning `E` to fresh `E_new = E.image ψ` disjoint from
    `avoid`, fixing every lifetime outside `E ∪ E_new`. -/
private theorem exists_fresh_clone_swap (E avoid : Finset Lifetime) :
    ∃ (ψ : Lifetime → Lifetime) (E_new : Finset Lifetime),
      Function.Involutive ψ ∧
      E_new = E.image ψ ∧
      Disjoint E_new (E ∪ avoid) ∧
      ∀ x, x ∉ E → x ∉ E_new → ψ x = x := by
  classical
  obtain ⟨fs, hfresh⟩ := BC.Fresh.exists (E ∪ avoid) E.toList.length
  let ps := E.toList.zip fs
  have hlen : E.toList.length = fs.length := hfresh.1.symm
  have hfst : ps.map Prod.fst = E.toList := List.map_fst_zip (by omega)
  have hsnd : ps.map Prod.snd = fs := List.map_snd_zip (by omega)
  have hnd1 : (ps.map Prod.fst).Nodup := hfst ▸ E.nodup_toList
  have hnd2 : (ps.map Prod.snd).Nodup := hsnd ▸ hfresh.2.1
  have hdis_fs : ∀ y ∈ fs, y ∉ E ∪ avoid := fun y hy hm => by
    have hmem : y ∈ fs.toFinset ∩ (E ∪ avoid) := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hy, hm⟩
    rw [hfresh.2.2] at hmem
    exact Finset.notMem_empty y hmem
  have hdis : List.Disjoint (ps.map Prod.fst) (ps.map Prod.snd) := by
    rw [hfst, hsnd]
    intro y hy1 hy2
    exact hdis_fs y hy2 (Finset.mem_union_left _ (Finset.mem_toList.mp hy1))
  let ψ := pairSwap ps
  have hinv : Function.Involutive ψ := pairSwap_involutive hnd1 hnd2 hdis
  refine ⟨ψ, E.image ψ, hinv, rfl, ?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun y hy hm => ?_
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    have hmem : ψ e ∈ fs := by
      rw [← hsnd]
      exact pairSwap_fst_mem hnd1 hnd2 hdis e (hfst.symm ▸ Finset.mem_toList.mpr he)
    exact hdis_fs (ψ e) hmem hm
  · intro x hxE hxN
    refine pairSwap_fix_outside (by rw [hfst]; simpa using hxE) fun hxs => hxN ?_
    rw [hsnd] at hxs
    have hmem_fst : ψ x ∈ E.toList := by
      rw [← hfst]
      have hmem_pair : ∃ a, (a, x) ∈ ps := by
        rw [← hsnd, List.mem_map] at hxs
        obtain ⟨⟨a, b⟩, hp, rfl⟩ := hxs
        exact ⟨a, hp⟩
      obtain ⟨a, ha⟩ := hmem_pair
      have ha_fst : a ∈ ps.map Prod.fst := List.mem_map.mpr ⟨(a, x), ha, rfl⟩
      have hψa : ψ a = x := by
        have key : ∀ (qs : List (Lifetime × Lifetime)),
            (qs.map Prod.fst).Nodup → (qs.map Prod.snd).Nodup →
            List.Disjoint (qs.map Prod.fst) (qs.map Prod.snd) →
            ∀ p ∈ qs, pairSwap qs p.1 = p.2 := by
          intro qs
          induction qs with
          | nil => intro _ _ _ p hp; cases hp
          | cons q qs ih =>
              intro hn1 hn2 hd p hp
              simp only [List.map_cons, List.nodup_cons] at hn1 hn2
              rcases List.mem_cons.mp hp with rfl | hp
              · simp [pairSwap]
              · have hne1 : p.1 ≠ q.1 := fun he => hn1.1 (he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
                have hne2 : p.1 ≠ q.2 := fun he =>
                  hd (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
                    (by rw [he]; exact List.mem_cons_self ..)
                simp only [pairSwap, if_neg hne1, if_neg hne2]
                exact ih hn1.2 hn2.2 (fun u hu hv =>
                  hd (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hv)) p hp
        exact key ps hnd1 hnd2 hdis (a, x) ha
      have : ψ x = a := by rw [← hψa, hinv a]
      rw [this]
      exact ha_fst
    exact Finset.mem_image.mpr ⟨ψ x, Finset.mem_toList.mp hmem_fst, hinv x⟩

/-- Cloned BC context `Γ_bc_ext` in Fresh-Clone Amalgamation (`CE-CallPtr-Up`). -/
private def amalgBC (Γ_bc Γ_l : BC.LftCtx) (ψ : Lifetime → Lifetime)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hfix : ∀ x ∈ Γ_bc.live, ψ x = x) : BC.LftCtx where
  live := Γ_bc.live ∪ (Γ_l.live \ Γ_bc.live).image ψ
  frozen := Γ_bc.frozen
  constraints := Γ_l.constraints.image (BC.LftConstraint.substLifetimes ψ)
  frozenLive := fun x hx => Finset.mem_union_left _ (Γ_bc.frozenLive hx)
  liveValid := by
    have hlive_eq : Γ_l.live.image ψ = Γ_bc.live ∪ (Γ_l.live \ Γ_bc.live).image ψ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hbc : x ∈ Γ_bc.live
        · exact .inl (by rw [hfix x hbc]; exact hbc)
        · exact .inr ⟨x, ⟨hx, hbc⟩, rfl⟩
      · rintro (hy | ⟨x, ⟨hx, -⟩, rfl⟩)
        · exact ⟨y, hcons.live_sub hy, hfix y hy⟩
        · exact ⟨x, hx, rfl⟩
    intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    rw [← hlive_eq]
    exact ⟨Finset.mem_image_of_mem ψ (Γ_l.liveValid d hd).1,
      Finset.mem_image_of_mem ψ (Γ_l.liveValid d hd).2⟩

/-- Amalgamated runtime context `Γ_l_ext` in Fresh-Clone Amalgamation (`CE-CallPtr-Up`). -/
private def amalgL (Γ_bc Γ_l : BC.LftCtx) (ψ : Lifetime → Lifetime)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hfix : ∀ x ∈ Γ_bc.live, ψ x = x) : BC.LftCtx where
  live := Γ_l.live ∪ (Γ_l.live \ Γ_bc.live).image ψ
  frozen := Γ_l.frozen
  constraints := Γ_l.constraints ∪ Γ_l.constraints.image (BC.LftConstraint.substLifetimes ψ)
  frozenLive := fun x hx => Finset.mem_union_left _ (Γ_l.frozenLive hx)
  liveValid := by
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact ⟨Finset.mem_union_left _ (Γ_l.liveValid c hc).1,
        Finset.mem_union_left _ (Γ_l.liveValid c hc).2⟩
    · have hv := (amalgBC Γ_bc Γ_l ψ hcons hfix).liveValid c hc
      exact ⟨Finset.union_subset_union hcons.live_sub subset_rfl hv.1,
        Finset.union_subset_union hcons.live_sub subset_rfl hv.2⟩

private theorem amalgBC_live_eq_subst (Γ_bc Γ_l : BC.LftCtx) (ψ : Lifetime → Lifetime)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l) (hfix : ∀ x ∈ Γ_bc.live, ψ x = x) :
    (amalgBC Γ_bc Γ_l ψ hcons hfix).live = (Γ_l.substLifetimes ψ).live := by
  ext y
  simp only [amalgBC, BC.LftCtx.substLifetimes, Finset.mem_union, Finset.mem_image,
    Finset.mem_sdiff]
  constructor
  · rintro (hy | ⟨x, ⟨hx, -⟩, rfl⟩)
    · exact ⟨y, hcons.live_sub hy, hfix y hy⟩
    · exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    by_cases hbc : x ∈ Γ_bc.live
    · exact .inl (by rw [hfix x hbc]; exact hbc)
    · exact .inr ⟨x, ⟨hx, hbc⟩, rfl⟩

/-- Projection `proj(x) = if x ∈ E_new then ψ x else x` maps `LftLe (amalgL ...)` to `LftLe Γ_l`. -/
private theorem amalgL_proj_lftLe {Γ_bc Γ_l : BC.LftCtx} {ψ : Lifetime → Lifetime}
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hinv : Function.Involutive ψ)
    (hfix : ∀ x ∈ Γ_bc.live, ψ x = x)
    (hdis : Disjoint ((Γ_l.live \ Γ_bc.live).image ψ) Γ_l.live)
    {a b : Option Lifetime} (h : BC.LftLe (amalgL Γ_bc Γ_l ψ hcons hfix) a b) :
    let proj : Lifetime → Lifetime := fun x =>
      if x ∈ (Γ_l.live \ Γ_bc.live).image ψ then ψ x else x
    ∀ x y, a = some x → b = some y → x ∈ (amalgL Γ_bc Γ_l ψ hcons hfix).live →
      BC.LftLe Γ_l (some (proj x)) (some (proj y)) := by
  classical
  intro proj
  have hproj_l : ∀ z ∈ Γ_l.live, proj z = z := fun z hz =>
    if_neg (Finset.disjoint_right.mp hdis hz)
  have hproj_bc : ∀ z ∈ (amalgBC Γ_bc Γ_l ψ hcons hfix).live, proj z = ψ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rw [hproj_l z (hcons.live_sub hz), hfix z hz]
    · exact if_pos hz
  induction h with
  | refl he =>
      intro x y hx hy _
      rw [hx, hy] at he
      exact .reflOld (congrArg (Option.map proj) he)
  | assum hc =>
      intro x y hx hy _
      cases hx; cases hy
      rcases Finset.mem_union.mp hc with hc | hc
      · rw [hproj_l _ (Γ_l.liveValid _ hc).1, hproj_l _ (Γ_l.liveValid _ hc).2]
        exact .assum hc
      · obtain ⟨d, hd, hde⟩ := Finset.mem_image.mp hc
        rcases d with ⟨d₁, d₂⟩
        simp only [BC.LftConstraint.substLifetimes, BC.LftConstraint.mk.injEq] at hde
        obtain ⟨rfl, rfl⟩ := hde
        have hv1 : ψ d₁ ∈ (amalgBC Γ_bc Γ_l ψ hcons hfix).live := by
          rw [amalgBC_live_eq_subst]; exact Finset.mem_image_of_mem ψ (Γ_l.liveValid _ hd).1
        have hv2 : ψ d₂ ∈ (amalgBC Γ_bc Γ_l ψ hcons hfix).live := by
          rw [amalgBC_live_eq_subst]; exact Finset.mem_image_of_mem ψ (Γ_l.liveValid _ hd).2
        rw [hproj_bc _ hv1, hproj_bc _ hv2, hinv d₁, hinv d₂]
        exact .assum hd
  | trans h₁ _ ih₁ ih₂ =>
      intro x y hx hy hxl
      obtain ⟨m, hm, hml⟩ := h₁.live_right x hx hxl
      exact .trans (ih₁ x m hx hm hxl) (ih₂ m y hm hy hml)
  | deadLe hd =>
      intro x _ hx _ hxl
      subst hx
      exact absurd hxl (BC.LftDead.not_live hd)

private theorem amalgL_lftLe_iff_l {Γ_bc Γ_l : BC.LftCtx} {ψ : Lifetime → Lifetime}
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hinv : Function.Involutive ψ)
    (hfix : ∀ x ∈ Γ_bc.live, ψ x = x)
    (hdis : Disjoint ((Γ_l.live \ Γ_bc.live).image ψ) Γ_l.live)
    {x y : Lifetime} (hx : x ∈ Γ_l.live) (hy : y ∈ Γ_l.live) :
    BC.LftLe (amalgL Γ_bc Γ_l ψ hcons hfix) (some x) (some y) ↔ BC.LftLe Γ_l (some x) (some y) := by
  constructor
  · intro h
    have h' := amalgL_proj_lftLe hcons hinv hfix hdis h x y rfl rfl (Finset.mem_union_left _ hx)
    simpa only [if_neg (Finset.disjoint_right.mp hdis hx),
      if_neg (Finset.disjoint_right.mp hdis hy)] using h'
  · intro h
    exact BC.LftLe.of_constraints_live Finset.subset_union_left h x rfl hx

private theorem amalgL_lftLe_iff_bc_ext {Γ_bc Γ_l : BC.LftCtx} {ψ : Lifetime → Lifetime}
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hinv : Function.Involutive ψ)
    (hfix : ∀ x ∈ Γ_bc.live, ψ x = x)
    (hdis : Disjoint ((Γ_l.live \ Γ_bc.live).image ψ) Γ_l.live)
    {x y : Lifetime}
    (hx : x ∈ (amalgBC Γ_bc Γ_l ψ hcons hfix).live)
    (hy : y ∈ (amalgBC Γ_bc Γ_l ψ hcons hfix).live) :
    BC.LftLe (amalgL Γ_bc Γ_l ψ hcons hfix) (some x) (some y) ↔
      BC.LftLe (amalgBC Γ_bc Γ_l ψ hcons hfix) (some x) (some y) := by
  have hsub_live : (amalgBC Γ_bc Γ_l ψ hcons hfix).live ⊆ (amalgL Γ_bc Γ_l ψ hcons hfix).live :=
    Finset.union_subset_union hcons.live_sub subset_rfl
  constructor
  · intro h
    have hproj : ∀ z ∈ (amalgBC Γ_bc Γ_l ψ hcons hfix).live,
        (if z ∈ (Γ_l.live \ Γ_bc.live).image ψ then ψ z else z) = ψ z := fun z hz => by
      rcases Finset.mem_union.mp hz with hz | hz
      · rw [if_neg (Finset.disjoint_right.mp hdis (hcons.live_sub hz)), hfix z hz]
      · exact if_pos hz
    have hl := amalgL_proj_lftLe hcons hinv hfix hdis h x y rfl rfl (hsub_live hx)
    dsimp only at hl
    rw [hproj x hx, hproj y hy] at hl
    have hψx : ψ x ∈ Γ_l.live := by
      rw [amalgBC_live_eq_subst] at hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      rwa [hinv u]
    have hmap : BC.LftLe (Γ_l.substLifetimes ψ) (some (ψ (ψ x))) (some (ψ (ψ y))) := by
      have key : ∀ {a b : Option Lifetime}, BC.LftLe Γ_l a b →
          ∀ u v, a = some u → b = some v → u ∈ Γ_l.live →
            BC.LftLe (Γ_l.substLifetimes ψ) (some (ψ u)) (some (ψ v)) := by
        intro a b hle
        induction hle with
        | refl he => intro u v hu hv _; rw [hu, hv] at he; cases he; exact .reflOld rfl
        | assum hc => intro u v hu hv _; cases hu; cases hv; exact .assum (Finset.mem_image_of_mem _ hc)
        | trans h₁ _ ih₁ ih₂ =>
            intro u v hu hv hul
            obtain ⟨m, hm, hml⟩ := h₁.live_right u hu hul
            exact .trans (ih₁ u m hu hm hul) (ih₂ m v hm hv hml)
        | deadLe hd => intro u _ hu _ hul; subst hu; exact absurd hul (BC.LftDead.not_live hd)
      exact key hl (ψ x) (ψ y) rfl rfl hψx
    rw [hinv x, hinv y] at hmap
    exact BC.LftLe.of_live_constraints_eq (amalgBC_live_eq_subst Γ_bc Γ_l ψ hcons hfix).symm rfl hmap
  · intro h
    exact BC.LftLe.of_constraints_live Finset.subset_union_right h x rfl hx

/-- Any path in `amalgL` from `E = Γ_l.live \ Γ_bc.live` to `E_new` must cross `Γ_bc.live`. -/
private theorem amalgL_cross_bc {Γ_bc Γ_l : BC.LftCtx} {ψ : Lifetime → Lifetime}
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hinv : Function.Involutive ψ)
    (hfix : ∀ x ∈ Γ_bc.live, ψ x = x)
    (hdis : Disjoint ((Γ_l.live \ Γ_bc.live).image ψ) Γ_l.live)
    {a b : Option Lifetime} (h : BC.LftLe (amalgL Γ_bc Γ_l ψ hcons hfix) a b) :
    ∀ x y, a = some x → b = some y → x ∈ Γ_l.live \ Γ_bc.live →
      y ∈ (Γ_l.live \ Γ_bc.live).image ψ →
      ∃ m ∈ Γ_bc.live, BC.LftLe Γ_l (some x) (some m) ∧
        BC.LftLe (amalgBC Γ_bc Γ_l ψ hcons hfix) (some m) (some y) := by
  induction h with
  | refl he =>
      intro x y hx hy hxE hyN
      rw [hx, hy] at he
      cases he
      exact absurd (Finset.mem_sdiff.mp hxE).1 (Finset.disjoint_left.mp hdis hyN)
  | @assum c₁ c₂ hc =>
      intro x y hx hy hxE hyN
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hy
      rcases Finset.mem_union.mp hc with hc | hc
      · exact absurd (Γ_l.liveValid _ hc).2 (Finset.disjoint_left.mp hdis hyN)
      · have hxbc : c₁ ∈ (amalgBC Γ_bc Γ_l ψ hcons hfix).live :=
          (amalgBC Γ_bc Γ_l ψ hcons hfix).liveValid _ hc |>.1
        rcases Finset.mem_union.mp hxbc with h1 | h2
        · exact absurd h1 (Finset.mem_sdiff.mp hxE).2
        · exact absurd (Finset.mem_sdiff.mp hxE).1 (Finset.disjoint_left.mp hdis h2)
  | trans h₁ h₂ ih₁ ih₂ =>
      intro x y hx hy hxE hyN
      have hxl : x ∈ (amalgL Γ_bc Γ_l ψ hcons hfix).live :=
        Finset.mem_union_left _ (Finset.mem_sdiff.mp hxE).1
      obtain ⟨m, hm, hml⟩ := h₁.live_right x hx hxl
      by_cases hmbc : m ∈ Γ_bc.live
      · refine ⟨m, hmbc, (amalgL_lftLe_iff_l hcons hinv hfix hdis
            (Finset.mem_sdiff.mp hxE).1 (hcons.live_sub hmbc)).mp (hx ▸ hm ▸ h₁),
          (amalgL_lftLe_iff_bc_ext hcons hinv hfix hdis
            (Finset.mem_union_left _ hmbc) (Finset.mem_union_right _ hyN)).mp (hm ▸ hy ▸ h₂)⟩
      · rcases Finset.mem_union.mp hml with hml | hmN
        · obtain ⟨m', hm'bc, hm1, hm2⟩ := ih₂ m y hm hy (Finset.mem_sdiff.mpr ⟨hml, hmbc⟩) hyN
          have hx_m : BC.LftLe Γ_l (some x) (some m) :=
            (amalgL_lftLe_iff_l hcons hinv hfix hdis (Finset.mem_sdiff.mp hxE).1 hml).mp
              (hx ▸ hm ▸ h₁)
          exact ⟨m', hm'bc, hx_m.trans hm1, hm2⟩
        · obtain ⟨m', hm'bc, hm1, hm2⟩ := ih₁ x m hx hm hxE hmN
          have hm_y : BC.LftLe (amalgBC Γ_bc Γ_l ψ hcons hfix) (some m) (some y) :=
            (amalgL_lftLe_iff_bc_ext hcons hinv hfix hdis
              (Finset.mem_union_right _ hmN) (Finset.mem_union_right _ hyN)).mp (hm ▸ hy ▸ h₂)
          exact ⟨m', hm'bc, hm1, hm2.trans hm_y⟩
  | deadLe hd =>
      intro x _ hx _ hxE _
      subst hx
      exact absurd (Finset.mem_union_left _ (Finset.mem_sdiff.mp hxE).1) (BC.LftDead.not_live hd)

private theorem amalg_cons_bc_ext {Γ_bc Γ_l : BC.LftCtx} {ψ : Lifetime → Lifetime}
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hinv : Function.Involutive ψ)
    (hfix : ∀ x ∈ Γ_bc.live, ψ x = x)
    (hdis : Disjoint ((Γ_l.live \ Γ_bc.live).image ψ) Γ_l.live) :
    BC.LftCtx.ConservativeExt Γ_bc (amalgBC Γ_bc Γ_l ψ hcons hfix) := by
  refine ⟨Finset.subset_union_left, ?_, ?_, ?_⟩
  · exact (Finset.inter_eq_left.mpr Γ_bc.frozenLive).symm
  · intro α hα β hβ hle
    have hαl := Γ_bc.frozenLive hα
    have hle_l : BC.LftLe Γ_l (some α) (some β) :=
      (amalgL_lftLe_iff_l hcons hinv hfix hdis (hcons.live_sub hαl) (hcons.live_sub hβ)).mp
        ((amalgL_lftLe_iff_bc_ext hcons hinv hfix hdis
          (Finset.mem_union_left _ hαl) (Finset.mem_union_left _ hβ)).mpr hle)
    exact ⟨α, hα, (hcons.lftLe_iff_of_live hαl hβ).mpr hle_l⟩
  · intro α β hα hβ
    by_cases hαbc : α ∈ Γ_bc.live
    · constructor
      · intro hle
        have hβbc := hle.live hαbc
        exact (amalgL_lftLe_iff_bc_ext hcons hinv hfix hdis
          (Finset.mem_union_left _ hαbc) (Finset.mem_union_left _ hβbc)).mp
          ((amalgL_lftLe_iff_l hcons hinv hfix hdis (hcons.live_sub hαbc) (hcons.live_sub hβbc)).mpr
            (hcons.lftLe_of_live hαbc hle))
      · intro hle
        have hβext := hle.live (Finset.mem_union_left _ hαbc)
        have hβbc : β ∈ Γ_bc.live := by
          by_contra hn
          exact hβ (Finset.mem_sdiff.mpr ⟨hβext, hn⟩)
        exact (hcons.lftLe_iff_of_live hαbc hβbc).mpr
          ((amalgL_lftLe_iff_l hcons hinv hfix hdis (hcons.live_sub hαbc) (hcons.live_sub hβbc)).mp
            ((amalgL_lftLe_iff_bc_ext hcons hinv hfix hdis
              (Finset.mem_union_left _ hαbc) (Finset.mem_union_left _ hβbc)).mpr hle))
    · have hαext : α ∉ (amalgBC Γ_bc Γ_l ψ hcons hfix).live := fun hl =>
        hα (Finset.mem_sdiff.mpr ⟨hl, hαbc⟩)
      exact ⟨fun _ => .deadLe (.dead rfl hαext), fun _ => .deadLe (.dead rfl hαbc)⟩

private theorem amalg_cons_l_ext {Γ_bc Γ_l : BC.LftCtx} {ψ : Lifetime → Lifetime}
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hinv : Function.Involutive ψ)
    (hfix : ∀ x ∈ Γ_bc.live, ψ x = x)
    (hdis : Disjoint ((Γ_l.live \ Γ_bc.live).image ψ) Γ_l.live) :
    BC.LftCtx.ConservativeExt (amalgBC Γ_bc Γ_l ψ hcons hfix) (amalgL Γ_bc Γ_l ψ hcons hfix) := by
  have hbc_ext := amalg_cons_bc_ext hcons hinv hfix hdis
  refine ⟨Finset.union_subset_union hcons.live_sub subset_rfl, ?_, ?_, ?_⟩
  · ext x
    simp only [amalgBC, amalgL, Finset.mem_inter, Finset.mem_union]
    rw [hcons.frozen_eq, Finset.mem_inter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, .inl h2⟩
    · rintro ⟨h1, h2 | h2⟩
      · exact ⟨h1, h2⟩
      · exact absurd (Γ_l.frozenLive h1) (Finset.disjoint_left.mp hdis h2)
  · intro α hα β hβ hle
    rcases Finset.mem_union.mp hβ with hβbc | hβN
    · have hle_l := (amalgL_lftLe_iff_l hcons hinv hfix hdis
        (Γ_l.frozenLive hα) (hcons.live_sub hβbc)).mp hle
      obtain ⟨δ, hδ, hδβ⟩ := hcons.frozen_below α hα β hβbc hle_l
      exact ⟨δ, hδ, hbc_ext.lftLe_of_live (Γ_bc.frozenLive hδ) hδβ⟩
    · by_cases hαbc : α ∈ Γ_bc.live
      · have hαf : α ∈ Γ_bc.frozen := by rw [hcons.frozen_eq]; exact Finset.mem_inter.mpr ⟨hα, hαbc⟩
        exact ⟨α, hαf, (amalgL_lftLe_iff_bc_ext hcons hinv hfix hdis
          (Finset.mem_union_left _ hαbc) (Finset.mem_union_right _ hβN)).mp hle⟩
      · obtain ⟨m, hmbc, hαm, hmβ⟩ := amalgL_cross_bc hcons hinv hfix hdis hle α β rfl rfl
          (Finset.mem_sdiff.mpr ⟨Γ_l.frozenLive hα, hαbc⟩) hβN
        obtain ⟨δ, hδ, hδm⟩ := hcons.frozen_below α hα m hmbc hαm
        exact ⟨δ, hδ, (hbc_ext.lftLe_of_live (Γ_bc.frozenLive hδ) hδm).trans hmβ⟩
  · intro α β hα hβ
    by_cases hαext : α ∈ (amalgBC Γ_bc Γ_l ψ hcons hfix).live
    · constructor
      · intro hle
        exact (amalgL_lftLe_iff_bc_ext hcons hinv hfix hdis hαext (hle.live hαext)).mpr hle
      · intro hle
        have hβl := hle.live (Finset.union_subset_union hcons.live_sub subset_rfl hαext)
        have hβext : β ∈ (amalgBC Γ_bc Γ_l ψ hcons hfix).live := by
          by_contra hn
          exact hβ (Finset.mem_sdiff.mpr ⟨hβl, hn⟩)
        exact (amalgL_lftLe_iff_bc_ext hcons hinv hfix hdis hαext hβext).mp hle
    · have hαl : α ∉ (amalgL Γ_bc Γ_l ψ hcons hfix).live := fun hl =>
        hα (Finset.mem_sdiff.mpr ⟨hl, hαext⟩)
      exact ⟨fun _ => .deadLe (.dead rfl hαl), fun _ => .deadLe (.dead rfl hαext)⟩

private theorem amalg_upIsolated {Γ_bc Γ_l : BC.LftCtx} {ψ : Lifetime → Lifetime} {Ω : Env}
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hinv : Function.Involutive ψ)
    (hfix : ∀ x ∈ Γ_bc.live, ψ x = x)
    (hdis : Disjoint ((Γ_l.live \ Γ_bc.live).image ψ) Γ_l.live)
    (hiso : Env.UpIsolated Γ_bc Γ_l Ω) :
    Env.UpIsolated (amalgBC Γ_bc Γ_l ψ hcons hfix) (amalgL Γ_bc Γ_l ψ hcons hfix) Ω := by
  refine ⟨fun c hc => Finset.mem_union_left _ (hiso.target_live c hc), fun c hc y hy hle => ?_,
    fun β hβ c hc hr => ?_⟩
  · rcases Finset.mem_union.mp hy with hybc | hyN
    · exact hiso.target_isolated c hc y hybc
        ((amalgL_lftLe_iff_l hcons hinv hfix hdis (hiso.target_live c hc) (hcons.live_sub hybc)).mp hle)
    · have hcn : c.longer ∉ Γ_bc.live := fun h => hiso.target_isolated c hc c.longer h .refl
      obtain ⟨m, hmbc, hcm, -⟩ := amalgL_cross_bc hcons hinv hfix hdis hle c.longer y rfl rfl
        (Finset.mem_sdiff.mpr ⟨hiso.target_live c hc, hcn⟩) hyN
      exact hiso.target_isolated c hc m hmbc hcm
  · obtain ⟨α, hα, hle⟩ := hiso.hid_shortcut β hβ c hc hr
    exact ⟨α, hα, BC.LftLe.of_constraints_live Finset.subset_union_left hle α rfl
      (hiso.target_live ⟨β, α⟩ hα)⟩

private theorem amalg_fep {Γ_bc Γ_l : BC.LftCtx} {ψ : Lifetime → Lifetime}
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hinv : Function.Involutive ψ)
    (hfix : ∀ x ∈ Γ_bc.live, ψ x = x)
    (hdis : Disjoint ((Γ_l.live \ Γ_bc.live).image ψ) Γ_l.live) :
    BC.LftCtx.FrozenElimPreserved Γ_bc.freeze Γ_l.freeze
      (amalgBC Γ_bc Γ_l ψ hcons hfix).freeze (amalgL Γ_bc Γ_l ψ hcons hfix).freeze := by
  have hbc_ext := amalg_cons_bc_ext hcons hinv hfix hdis
  intro F G hF hG h0 α hα β hβ hle
  have hα_l : α ∈ Γ_l.live \ Γ_bc.live := by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp (hF hα)
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp h1).elim id fun h => Γ_l.frozenLive h, h2⟩
  have hle' := lftLe_freeze_iff.mp hle
  rcases Finset.mem_union.mp hβ with hβbc | hβN
  · have hle_l := (amalgL_lftLe_iff_l hcons hinv hfix hdis
      (Finset.mem_sdiff.mp hα_l).1 (hcons.live_sub hβbc)).mp hle'
    obtain ⟨δ, hδ, hδβ⟩ := h0 α hα β hβbc (lftLe_freeze_iff.mpr hle_l)
    have hδl : δ ∈ Γ_bc.live := (Finset.mem_union.mp (hG hδ)).elim id fun h => Γ_bc.frozenLive h
    exact ⟨δ, hδ, lftLe_freeze_iff.mpr
      (hbc_ext.lftLe_of_live hδl (lftLe_freeze_iff.mp hδβ))⟩
  · obtain ⟨m, hmbc, hαm, hmβ⟩ := amalgL_cross_bc hcons hinv hfix hdis hle' α β rfl rfl hα_l hβN
    obtain ⟨δ, hδ, hδm⟩ := h0 α hα m hmbc (lftLe_freeze_iff.mpr hαm)
    have hδl : δ ∈ Γ_bc.live := (Finset.mem_union.mp (hG hδ)).elim id fun h => Γ_bc.frozenLive h
    exact ⟨δ, hδ, lftLe_freeze_iff.mpr
      ((hbc_ext.lftLe_of_live hδl (lftLe_freeze_iff.mp hδm)).trans hmβ)⟩

/-- Pre-`Reorg` for Fresh-Clone Amalgamation: add `E_new` via `freshLifetime`, then add
    `Γ_l.constraints.image ψ` via `addConstraint`, preserving `SimInvariant`, `PromiseLandedInv`,
    and all caller carries. -/
private theorem reorganization_amalg_sim {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_bc Γ_l : BC.LftCtx} {ψ : Lifetime → Lifetime} {Ω : Env}
    {L : Finset Lifetime} {Φ : Nat → Finset Lifetime}
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hinv_ψ : Function.Involutive ψ)
    (hfix : ∀ x ∈ Γ_bc.live, ψ x = x)
    (hdis_l : Disjoint ((Γ_l.live \ Γ_bc.live).image ψ) Γ_l.live)
    (hdis_h : Disjoint ((Γ_l.live \ Γ_bc.live).image ψ) Ω.hidden.toFinset)
    (hiso : Env.UpIsolated Γ_bc Γ_l Ω)
    (hi : Env.SimInvariant D Δ Γ_l [] Ω)
    (hP : Env.PromiseLandedInv D Γ_l Ω) :
    let Γ_l_ext := amalgL Γ_bc Γ_l ψ hcons hfix
    Reorg D Δ Γ_l Ω Γ_l_ext Ω ∧
      Env.SimInvariant D Δ Γ_l_ext [] Ω ∧
      Env.PromiseLandedInv D Γ_l_ext Ω ∧
      Env.KillCarry D Δ (fun _ => L) Φ Γ_l Ω Γ_l_ext Ω ∧
      Env.RCarryB_m342 D Δ L Γ_l Ω Γ_l_ext Ω := by
  classical
  intro Γ_l_ext
  set E_new := (Γ_l.live \ Γ_bc.live).image ψ
  have hiso_ext := amalg_upIsolated hcons hinv_ψ hfix hdis_l hiso
  have hup_orig : Env.UpWf Γ_l Ω := by simpa only [Env.consAnonList_nil] using hi.upWf
  -- Phase 1: add each `e ∈ E_new` via `freshLifetime`
  have haddLives : ∀ S : Finset Lifetime, S ⊆ E_new →
      ∃ Γ_S : BC.LftCtx,
        Γ_S.live = Γ_l.live ∪ S ∧ Γ_S.frozen = Γ_l.frozen ∧ Γ_S.constraints = Γ_l.constraints ∧
        Reorg D Δ Γ_l Ω Γ_S Ω ∧ Env.SimInvariant D Δ Γ_S [] Ω ∧
        Env.PromiseLandedInv D Γ_S Ω ∧
        Env.KillCarry D Δ (fun _ => L) Φ Γ_l Ω Γ_S Ω ∧
        Env.RCarryB_m342 D Δ L Γ_l Ω Γ_S Ω := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _
        exact ⟨Γ_l, by simp, rfl, rfl, .refl, hi, hP, .refl _ _, .refl _ _⟩
    | @insert a S haS ih =>
        intro hsub
        have haN : a ∈ E_new := hsub (Finset.mem_insert_self _ _)
        obtain ⟨Γ_S, hlS, hfS, hcS, hrS, hiS, hPS, hkS, hRS⟩ :=
          ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
        have ha_nl : a ∉ Γ_S.live := by
          rw [hlS, Finset.mem_union]
          rintro (h | h)
          · exact Finset.disjoint_left.mp hdis_l haN h
          · exact haS h
        have ha_nh : a ∉ Ω.hidden := fun hh =>
          Finset.disjoint_left.mp hdis_h haN (List.mem_toFinset.mpr hh)
        have hfrS : Γ_S.fresh a := BC.LftCtx.fresh_iff.mpr ha_nl
        have hup_ne : ∀ c ∈ Ω.upConstraints, c.longer ≠ a := fun c hc he =>
          Finset.disjoint_left.mp hdis_l haN (he ▸ (hup_orig.1 c hc).2)
        refine ⟨Γ_S.addLive a, by simp [BC.LftCtx.addLive, hlS, Finset.union_insert],
          by simp [BC.LftCtx.addLive, hfS], by simp [BC.LftCtx.addLive, hcS],
          hrS.trans (Reorg.single (DirectReorg.freshLifetime hfrS rfl rfl)),
          Env.SimInvariant.addLive hfrS ha_nh hup_ne hiS,
          Env.PromiseLandedInv.freshLive_m106I hiS.core.wellFormedAndLive hfrS ha_nh rfl rfl hPS,
          hkS.trans (Env.KillCarry.addLive hiS hfrS ha_nh),
          hRS.trans_m342 (.refl _ _) (.ofF_m342 fun _ => Env.RCarryF_m297A.addLive_m342 hiS hfrS ha_nh)⟩
  obtain ⟨Γ_mid, hlM, hfM, hcM, hrM, hiM, hPM, hkM, hRM⟩ := haddLives E_new subset_rfl
  -- Phase 2: add each `c ∈ Γ_l.constraints.image ψ` via `addConstraint`
  have haddCons : ∀ C : Finset BC.LftConstraint,
      C ⊆ Γ_l.constraints.image (BC.LftConstraint.substLifetimes ψ) →
      ∃ Γ_C : BC.LftCtx,
        Γ_C.live = Γ_l_ext.live ∧ Γ_C.frozen = Γ_l_ext.frozen ∧
        Γ_C.constraints = Γ_l.constraints ∪ C ∧
        Reorg D Δ Γ_mid Ω Γ_C Ω ∧ Env.SimInvariant D Δ Γ_C [] Ω := by
    intro C
    induction C using Finset.induction_on with
    | empty =>
        intro _
        exact ⟨Γ_mid, hlM, hfM, by simp [hcM], .refl, hiM⟩
    | @insert c C hcC ih =>
        intro hsub
        have hcI := hsub (Finset.mem_insert_self _ _)
        obtain ⟨Γ_C, hlC, hfC, hcC', hrC, hiC⟩ :=
          ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
        have hvc := (amalgBC Γ_bc Γ_l ψ hcons hfix).liveValid c hcI
        have hsub_ext : (amalgBC Γ_bc Γ_l ψ hcons hfix).live ⊆ Γ_l_ext.live :=
          Finset.union_subset_union hcons.live_sub subset_rfl
        have hcs_live : BC.LftLive Γ_C c.shorter := by
          change c.shorter ∈ Γ_C.live; rw [hlC]; exact hsub_ext hvc.1
        have hcl_live : BC.LftLive Γ_C c.longer := by
          change c.longer ∈ Γ_C.live; rw [hlC]; exact hsub_ext hvc.2
        have hguard : ∀ d ∈ Ω.upConstraints, ¬ BC.LftLe Γ_C (some d.longer) (some c.shorter) := by
          intro d hd hle
          have hsub_cons : Γ_C.constraints ⊆ Γ_l_ext.constraints := by
            rw [hcC']
            exact Finset.union_subset Finset.subset_union_left
              (Finset.Subset.trans (fun x hx => hsub (Finset.mem_insert_of_mem hx))
                Finset.subset_union_right)
          have hle_ext : BC.LftLe Γ_l_ext (some d.longer) (some c.shorter) :=
            BC.LftLe.of_constraints_live hsub_cons hle d.longer rfl
              (by rw [hlC]; exact Finset.mem_union_left _ (hiso.target_live d hd))
          exact hiso_ext.target_isolated d hd c.shorter hvc.1 hle_ext
        refine ⟨Γ_C.addConstraint c, by simp [BC.LftCtx.addConstraint, hlC],
          by simp [BC.LftCtx.addConstraint, hfC],
          by simp [BC.LftCtx.addConstraint, hcC', Finset.union_insert],
          hrC.trans (Reorg.single (DirectReorg.addConstraint hcs_live hcl_live rfl rfl)),
          hiC.addConstraint hcs_live hcl_live (.inl hguard)⟩
  obtain ⟨Γ_fin, hlF, hfF, hcF, hrF, hiF⟩ :=
    haddCons (Γ_l.constraints.image (BC.LftConstraint.substLifetimes ψ)) subset_rfl
  have hEq : Γ_fin = Γ_l_ext := BC.LftCtx.ext hlF hfF hcF
  subst hEq
  have hle_mid : BC.Ctx.Le Γ_mid Γ_l_ext :=
    ⟨fun c hc => .assum (Finset.mem_union_left _ (hcM ▸ hc)),
     fun x hx => .dead rfl (by change x ∉ Γ_l.live ∪ E_new; rwa [← hlM])⟩
  have hX_mid : ∀ x ∈ Ω.hidden, x ∉ Γ_mid.live := by
    simpa only [Env.consAnonList_nil] using hiM.hiddenWf.not_live
  have hX_ext : ∀ x ∈ Ω.hidden, x ∉ Γ_l_ext.live := fun x hx => by
    change x ∉ Γ_l.live ∪ E_new; rw [← hlM]; exact hX_mid x hx
  have hup_mid : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ_mid.live → c.longer ∈ Γ_l_ext.live :=
    fun _ _ h => by change _ ∈ Γ_l.live ∪ E_new; rwa [← hlM]
  refine ⟨hrM.trans hrF, hiF, ?_,
    hkM.trans (Env.KillCarry.of_ctxLe hle_mid hX_mid hX_ext hup_mid),
    hRM.trans_m342 (.refl _ _)
      (.ofF_m342 fun _ => Env.RCarryF_m297A.of_ctxLe_m342 hle_mid hX_mid hX_ext hup_mid)⟩
  intro i x root S ℓ α₀ α' τ_p_0 τ_p w X a hb hr hsub hexp hl ha
  have hsub' : Env.PromiseSubject Γ_mid Ω i α₀ α' := by
    rcases hsub with hh | ⟨hi', h⟩
    · exact .inl hh
    · refine .inr ⟨hi', ?_⟩
      change (α₀ ∈ Γ_l.live ∪ E_new ∧ α₀ ∉ Γ_l.frozen ∨
        ∃ b, α' = some b ∧ b ∈ Γ_l.live ∪ E_new ∧ b ∉ Γ_l.frozen) at h
      rwa [← hlM, ← hfM] at h
  have ha' : a ∈ Ω.hidden ∨ Ω.curFrame.bindings.length ≤ i ∧ a ∉ Γ_mid.frozen := by
    rwa [hfM]
  exact hPM i x root S ℓ α₀ α' τ_p_0 τ_p w X a hb hr hsub' hexp hl ha'

/-- Transport `fnPtr` well-formedness and validity from `Γ_l₀ = Γ_l_ext.freshBelow γ` to
    `Γ_bc₀ = Γ_bc_ext.freshBelow γ` along `φ(x) = if x ∈ E then ψ x else x`. -/
private theorem fnPtr_amalg_to_bc₀ {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_bc Γ_l : BC.LftCtx} {ψ : Lifetime → Lifetime} {γ : Lifetime}
    {f : String} {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (hD : D.WellFormed)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hfix : ∀ x ∈ Γ_bc.live, ψ x = x)
    (hdis : Disjoint ((Γ_l.live \ Γ_bc.live).image ψ) Γ_l.live)
    (hγ_l : γ ∉ (amalgL Γ_bc Γ_l ψ hcons hfix).live)
    (hwf : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ ((amalgL Γ_bc Γ_l ψ hcons hfix).freshBelow γ) ∅)
    (hvalid : (Value.fnPtr f τs τ_fn τ_fn_0).AllValidLifetimes ((amalgL Γ_bc Γ_l ψ hcons hfix).freshBelow γ))
    (hτfn : τ_fn.ValidLifetimes Γ_bc) :
    let φ : Lifetime → Lifetime := fun x => if x ∈ Γ_l.live \ Γ_bc.live then ψ x else x
    (Value.fnPtr f (τs.map (BC.Ty.substLifetimes φ)) τ_fn (τ_fn_0.substLifetimes φ)).WellFormed
        D Δ ((amalgBC Γ_bc Γ_l ψ hcons hfix).freshBelow γ) ∅ ∧
      (Value.fnPtr f (τs.map (BC.Ty.substLifetimes φ)) τ_fn (τ_fn_0.substLifetimes φ)).AllValidLifetimes
        ((amalgBC Γ_bc Γ_l ψ hcons hfix).freshBelow γ) := by
  classical
  intro φ
  set E := Γ_l.live \ Γ_bc.live
  set Γ_bc_ext := amalgBC Γ_bc Γ_l ψ hcons hfix
  set Γ_l_ext := amalgL Γ_bc Γ_l ψ hcons hfix
  set Γ_l₀ := Γ_l_ext.freshBelow γ
  set Γ_bc₀ := Γ_bc_ext.freshBelow γ
  have hmv : ∀ η, φ η ≠ η → η ∈ E.toList := fun η hne => by
    by_contra hm
    rw [Finset.mem_toList] at hm
    exact hne (if_neg hm)
  have hEl : ∀ η ∈ E.toList, φ η ≠ η → η ∈ Γ_l₀.live := fun η hη _ =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_sdiff.mp (Finset.mem_toList.mp hη)).1)
  have hφl : ∀ η ∈ E.toList, φ η ≠ η → φ η ∈ Γ_l₀.live := fun η hη _ => by
    have hηE := Finset.mem_toList.mp hη
    have hφe : φ η = ψ η := if_pos hηE
    rw [hφe]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem ψ hηE))
  set Ξ := BC.LftCtx.withCollapse Γ_l₀ E.toList φ hEl hφl
  have hc : LftSubstCompat φ Ξ := BC.LftCtx.withCollapse_compat hmv
  have hle_Ξ : BC.Ctx.Le Γ_l₀ Ξ :=
    ⟨fun c hc' => .assum (Finset.mem_union_left _ hc'), fun _ hx => .dead rfl hx⟩
  have hwfΞ : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Ξ ∅ :=
    Value.WellFormed.fnPtr_mono hD hle_Ξ (fun _ α hd => by
      cases hd with
      | dead he hn => cases he; exact .dead rfl hn
      | emptyDead he => cases he; exact .emptyDead rfl) hwf
  have hwfφ := Value.WellFormed.fnPtr_substLifetimes hD φ hc hwfΞ hvalid
  rw [hc.tight_eq, Finset.image_empty] at hwfφ
  simp only [Value.substLifetimes] at hwfφ
  have hfix_bc : ∀ x ∈ Γ_bc.live, φ x = x := fun x hx =>
    if_neg (fun hm => (Finset.mem_sdiff.mp hm).2 hx)
  have hfix_bc_ext : ∀ x ∈ Γ_bc_ext.live, φ x = x := fun x hx => by
    rcases Finset.mem_union.mp hx with h | h
    · exact hfix_bc x h
    · exact if_neg (fun hm => Finset.disjoint_left.mp hdis h (Finset.mem_sdiff.mp hm).1)
  have hφ_γ : φ γ = γ := if_neg (fun hm => hγ_l (Finset.mem_union_left _ (Finset.mem_sdiff.mp hm).1))
  have hφ_l : ∀ x ∈ Γ_l.live, φ x = ψ x := fun x hx => by
    by_cases hbc : x ∈ Γ_bc.live
    · rw [hfix_bc x hbc, hfix x hbc]
    · exact if_pos (Finset.mem_sdiff.mpr ⟨hx, hbc⟩)
  have hlive_eq : (Ξ.substLifetimes φ).live = Γ_bc₀.live := by
    ext y
    simp only [Ξ, BC.LftCtx.substLifetimes, BC.LftCtx.withCollapse, Γ_l₀, Γ_bc₀,
      BC.LftCtx.freshBelow, Finset.mem_image, Finset.mem_insert, Γ_l_ext, Γ_bc_ext, amalgL, amalgBC,
      Finset.mem_union]
    constructor
    · rintro ⟨x, hxγ | (hx | hx), rfl⟩
      · exact .inl (by rw [hxγ, hφ_γ])
      · by_cases hbc : x ∈ Γ_bc.live
        · exact .inr (.inl (by rw [hfix_bc x hbc]; exact hbc))
        · rw [hφ_l x hx]
          exact .inr (.inr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hbc⟩, rfl⟩)
      · rw [hfix_bc_ext x (Finset.mem_union_right _ (Finset.mem_image.mpr hx))]
        exact .inr (.inr hx)
    · rintro (hyγ | (hy | hy))
      · exact ⟨γ, .inl rfl, by rw [hφ_γ, hyγ]⟩
      · exact ⟨y, .inr (.inl (hcons.live_sub hy)), hfix_bc y hy⟩
      · exact ⟨y, .inr (.inr hy),
          hfix_bc_ext y (Finset.mem_union_right _ (Finset.mem_image.mpr hy))⟩
  have hle_bc₀ : BC.Ctx.Le (Ξ.substLifetimes φ) Γ_bc₀ := by
    refine ⟨fun c hc' => ?_, fun x hx => .dead rfl (by rwa [← hlive_eq])⟩
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc'
    rcases Finset.mem_union.mp hc₀ with hc₀ | hc₀
    · rcases Finset.mem_union.mp hc₀ with hc₁ | hc₁
      · rcases Finset.mem_union.mp hc₁ with hc₂ | hc₂
        · simp only [BC.LftConstraint.substLifetimes, hφ_l _ (Γ_l.liveValid _ hc₂).1,
            hφ_l _ (Γ_l.liveValid _ hc₂).2]
          exact .assum (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc₂))
        · have hv := Γ_bc_ext.liveValid c₀ hc₂
          simp only [BC.LftConstraint.substLifetimes, hfix_bc_ext _ hv.1, hfix_bc_ext _ hv.2]
          exact .assum (Finset.mem_union_left _ hc₂)
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc₁
        simp only [BC.LftConstraint.substLifetimes, hφ_γ]
        have hφl' : φ l ∈ Γ_bc_ext.live := by
          rcases Finset.mem_union.mp hl with hl | hl
          · rw [hφ_l l hl, amalgBC_live_eq_subst]
            exact Finset.mem_image_of_mem ψ hl
          · rw [hfix_bc_ext l (Finset.mem_union_right _ hl)]
            exact Finset.mem_union_right _ hl
        exact .assum (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hφl'))
    · obtain ⟨η, hη, hc₁⟩ := Finset.mem_biUnion.mp hc₀
      have hηE : η ∈ E := Finset.mem_toList.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hη).1)
      have hφφ : φ (φ η) = φ η := by
        have h1 : φ η = ψ η := if_pos hηE
        rw [h1]
        exact if_neg (fun hm => Finset.disjoint_left.mp hdis (Finset.mem_image_of_mem ψ hηE)
          (Finset.mem_sdiff.mp hm).1)
      rcases Finset.mem_insert.mp hc₁ with rfl | hc₁
      · simp only [BC.LftConstraint.substLifetimes, hφφ]; exact .reflOld rfl
      · rw [Finset.mem_singleton.mp hc₁]; simp only [BC.LftConstraint.substLifetimes, hφφ]
        exact .reflOld rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, hwτfn, -, -, -, -, -, -, -, hshape⟩ := id hwf
  have hτρ : BC.Ty.LayoutEquivalent D τ_fn (τ_fn.substLifetimes φ) := by
    rw [BC.Ty.substLifetimes_eq_mapOpt]
    exact BC.Ty.layoutEquivalent_mapOptLifetimes hD rfl τ_fn hwτfn.toL hwτfn.closed
      fun x hx => by simp [hfix_bc x (BC.Ty.lifetimes_allLive hτfn x hx)]
  obtain ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ', heq, hsigP, -, hwfs, hsym, hvalidS, hmove, hforget,
    hγ, hpin, hw₀, -⟩ := hwfφ
  have hwφ : (τ_fn.substLifetimes φ).WellFormed D Δ.toBC := by
    rw [BC.Ty.substLifetimes_eq_mapOpt]
    exact BC.Ty.wellFormed_mapOptLifetimes hD _ hwτfn
  have hback : BC.SharedSubtype D Δ.toBC (Ξ.substLifetimes φ) (τ_fn.substLifetimes φ) τ_fn :=
    (hτρ.subtypeRecCS hD .shared Δ.toBC _ ∅ hwτfn.closed hwφ.closed hwτfn.toL hwφ.toL).2
  have hT : (Value.fnPtr f (τs.map (BC.Ty.substLifetimes φ)) τ_fn
      (τ_fn_0.substLifetimes φ)).WellFormed D Δ (Ξ.substLifetimes φ) ∅ :=
    ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ', heq, hsigP, hwτfn, hwfs, hsym, hvalidS, hmove, hforget,
      hγ, BC.SubtypeM.trans hpin hback, hw₀, hshape.2⟩
  have hwf_bc₀ := Value.WellFormed.fnPtr_mono hD hle_bc₀ (fun _ α hd => by
    cases hd with
    | dead he hn => cases he; exact .dead rfl (by rwa [hlive_eq])
    | emptyDead he => cases he; exact .emptyDead rfl) hT
  have hvalid_map : ∀ τ : BC.Ty, τ.ValidLifetimes Γ_l₀ →
      (τ.substLifetimes φ).ValidLifetimes Γ_bc₀ := fun τ hτ => by
    rw [BC.Ty.allValidLifetimes_iff_lifetimes]
    intro a ha
    rw [BC.Ty.lifetimes_substLifetimes] at ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    change φ x ∈ Γ_bc₀.live
    rw [← hlive_eq]
    exact Finset.mem_image_of_mem φ (BC.Ty.lifetimes_allLive hτ x hx)
  refine ⟨hwf_bc₀, ?_, BC.Ty.ValidLifetimes.monoLive (fun _ h =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ h)) hτfn, hvalid_map τ_fn_0 hvalid.2.2⟩
  intro τ hτm
  obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτm
  exact hvalid_map τ₀ (hvalid.1 τ₀ hτ₀)

/-- `replaceDead Γ_bc₀ γ` absorbs `endDeadLifetimes Γ_l₀` and agrees with `replaceDead Γ_l₀ γ`
    on the image of `φ ∘ ρ`. -/
private theorem replaceDead_endDead_amalg {Γ_bc Γ_l : BC.LftCtx} {ψ ρ : Lifetime → Lifetime}
    {γ : Lifetime}
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hfix : ∀ x ∈ Γ_bc.live, ψ x = x)
    (hdis : Disjoint ((Γ_l.live \ Γ_bc.live).image ψ) Γ_l.live)
    (hγ_l : γ ∉ (amalgL Γ_bc Γ_l ψ hcons hfix).live) (τ : BC.Ty) :
    let φ : Lifetime → Lifetime := fun x => if x ∈ Γ_l.live \ Γ_bc.live then ψ x else x
    let Γ_bc₀ := (amalgBC Γ_bc Γ_l ψ hcons hfix).freshBelow γ
    let Γ_l₀ := (amalgL Γ_bc Γ_l ψ hcons hfix).freshBelow γ
    (((τ.substLifetimes ρ).endDeadLifetimes Γ_l₀).substLifetimes φ).replaceDead Γ_bc₀ γ =
      (τ.substLifetimes (φ ∘ ρ)).replaceDead Γ_l₀ γ := by
  classical
  intro φ Γ_bc₀ Γ_l₀
  have hφ_ne_E : ∀ z, φ z ∉ Γ_l.live \ Γ_bc.live := by
    intro z hm
    by_cases hz : z ∈ Γ_l.live \ Γ_bc.live
    · simp only [φ, if_pos hz] at hm
      exact Finset.disjoint_left.mp hdis (Finset.mem_image_of_mem ψ hz) (Finset.mem_sdiff.mp hm).1
    · simp only [φ, if_neg hz] at hm
      exact hz hm
  have hφ_live_iff : ∀ z, φ z ∈ Γ_bc₀.live ↔ z ∈ Γ_l₀.live := by
    intro z
    constructor
    · intro h
      by_cases hz : z ∈ Γ_l.live \ Γ_bc.live
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_sdiff.mp hz).1)
      · simp only [φ, if_neg hz] at h
        rcases Finset.mem_insert.mp h with rfl | h
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.union_subset_union hcons.live_sub subset_rfl h)
    · intro h
      rcases Finset.mem_insert.mp h with hzγ | h
      · subst hzγ
        have hne : z ∉ Γ_l.live \ Γ_bc.live := fun hm =>
          hγ_l (Finset.mem_union_left _ (Finset.mem_sdiff.mp hm).1)
        have hφz : φ z = z := if_neg hne
        rw [hφz]
        exact Finset.mem_insert_self _ _
      · rcases Finset.mem_union.mp h with h | h
        · by_cases hbc : z ∈ Γ_bc.live
          · have hne : z ∉ Γ_l.live \ Γ_bc.live := fun hm => (Finset.mem_sdiff.mp hm).2 hbc
            simp only [φ, if_neg hne]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hbc)
          · have hE : z ∈ Γ_l.live \ Γ_bc.live := Finset.mem_sdiff.mpr ⟨h, hbc⟩
            simp only [φ, if_pos hE]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem ψ hE))
        · have hne : z ∉ Γ_l.live \ Γ_bc.live := fun hm =>
            Finset.disjoint_left.mp hdis h (Finset.mem_sdiff.mp hm).1
          simp only [φ, if_neg hne]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
  have hφ_l0_iff : ∀ z, φ z ∈ Γ_l₀.live ↔ φ z ∈ Γ_bc₀.live := fun z => by
    constructor
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact h ▸ Finset.mem_insert_self _ _
      · rcases Finset.mem_union.mp h with h | h
        · by_cases hbc : φ z ∈ Γ_bc.live
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hbc)
          · exact absurd (Finset.mem_sdiff.mpr ⟨h, hbc⟩) (hφ_ne_E z)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact h ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.union_subset_union hcons.live_sub subset_rfl h)
  rw [BC.Ty.replaceDead, BC.Ty.substLifetimes_eq_mapOpt, BC.Ty.mapOptLifetimes_comp]
  unfold BC.Ty.endDeadLifetimes
  rw [mapOptLifetimes_noLayout_absorb _ (fun a => BC.LftCtx.replaceDead Γ_bc₀ γ (Option.map φ a))
    (funext fun a => by
      by_cases hd : BC.LftDead Γ_l₀ a
      · simp only [hd, if_true]
        cases a with
        | none =>
            simp only [Option.map_none, BC.LftCtx.replaceDead, BC.LftDead.emptyDead rfl, ↓reduceIte]
        | some z =>
            have hnz : z ∉ Γ_l₀.live := BC.LftDead.not_live hd
            have hdz : BC.LftDead Γ_bc₀ (some (φ z)) :=
              .dead rfl fun hm => hnz ((hφ_live_iff z).mp hm)
            simp [Option.map_some, BC.LftCtx.replaceDead, BC.LftDead.emptyDead rfl, hdz]
      · simp only [hd, if_false])]
  rw [BC.Ty.substLifetimes_eq_mapOpt, BC.Ty.mapOptLifetimes_comp,
    BC.Ty.replaceDead, BC.Ty.substLifetimes_eq_mapOpt, BC.Ty.mapOptLifetimes_comp]
  congr 1
  funext a
  cases a with
  | none => simp [BC.LftCtx.replaceDead, BC.LftDead.emptyDead rfl]
  | some z =>
      simp only [Function.comp_apply, Option.map_some, BC.LftCtx.replaceDead]
      have hdead_iff : BC.LftDead Γ_bc₀ (some (φ (ρ z))) ↔ BC.LftDead Γ_l₀ (some (φ (ρ z))) := by
        constructor
        · intro hd; exact .dead rfl fun hm => BC.LftDead.not_live hd ((hφ_l0_iff (ρ z)).mp hm)
        · intro hd; exact .dead rfl fun hm => BC.LftDead.not_live hd ((hφ_l0_iff (ρ z)).mpr hm)
      by_cases hd : BC.LftDead Γ_bc₀ (some (φ (ρ z)))
      · rw [if_pos hd, if_pos (hdead_iff.mp hd)]
      · rw [if_neg hd, if_neg (fun h => hd (hdead_iff.mpr h))]

theorem callPtr_bc_reduction {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γ : Lifetime}
    {ν : SymbolicId → SymbolicId} {Ω₁ : Env} {p : BC.Place} {op : BC.Operand}
    {ops : List BC.Operand}
    {m : Nat} {τ_out τ_fnout τ_dest : BC.Ty} {π_dest : BC.Path} {Ω' : BC.Env}
    {n : Nat} {C : List BC.LftVarConstraint} {αs : List Lifetime}
    {τs τs' : List BC.Ty} {Ωs : Nat → BC.Env} {υs : Nat → BC.Ty}
    {f : String} {τs_v : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (hD : D.WellFormed)
    (hvalid0 : BC.Env.ValidLifetimes Γ (Ωs 0))
    (hfresh : Γ.fresh γ)
    (hwfv : (Value.fnPtr f τs_v τ_fn τ_fn_0).WellFormed D Δ (Γ.freshBelow γ) ∅)
    (hvalidv : (Value.fnPtr f τs_v τ_fn τ_fn_0).AllValidLifetimes (Γ.freshBelow γ))
    (hτfn : τ_fn.substSymbolicIds ν = .fnPtr n C τs τ_fnout)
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

/-- **The reorganization after `Eval-CallPtr`**, generalized from `(Γ.freshBelow γ, Γ)` to
    `(Γ_out, Γ_out.kill {γ})`: end `{γ}`, then widen the written output to the visible output type
    at `Γ_kill = Γ_out.kill {γ}`. -/
theorem callPtr_return {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_out Γ₀ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {γ : Lifetime}
    {Ω'' : Env} {ν' : SymbolicId → SymbolicId} {Ω' : BC.Env} (S : Finset SymbolicId)
    (hinj' : Function.Injective ν')
    (hno : BC.NoOutliveFrozen Γ_out {γ}) (hf : Γ₀.frozen ⊆ Γ_out.frozen)
    (hi : Env.SimInvariant D Δ Γ_out [] Ω'')
    (hup_live : ∀ c ∈ Ω''.upConstraints, c.longer ∈ (Γ_out.kill {γ}).live)
    (hup_r' : ∀ c ∈ Ω''.upConstraints, ∀ β,
      BC.LftLe (Γ_out.kill {γ}) (some c.longer) (some β) →
      ∀ x τ, (x, τ) ∈ Ω'.bindings → β ∉ τ.lifetimes)
    (hwiden : BC.Env.Subtype D Δ.toBC Γ_out (Ω''.toBCWithSymbolicIds ν') Ω')
    (hvalid : BC.Env.ValidLifetimes (Γ_out.kill {γ}) Ω')
    (hv : ∀ q ∈ Ω''.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hL1 : Env.EndableOrNoHard D Δ (Γ_out.kill {γ}) (Env.hctx (Γ_out.kill {γ}) Ω'') Ω'')
    (hR1' : Env.VisibleHiddenProtIfHard D Δ (Γ_out.kill {γ}) Ω'')
    (hdying : Env.DyingLoansIfHard D Δ (Γ_out.kill {γ}) Ω'')
    (hca : Env.CurAnchIfHard_m201I D Δ (Γ_out.kill {γ}) Ω'')
    (hG19 : ReorgEnd.G19RunIfHard_m384A D Δ Γ_out {γ} Ω'')
    (hPin : ReorgEnd.PinIfHard_m447A D Δ Γ_out {γ} Ω'') :
    let Γ_kill := Γ_out.kill {γ}
    ∃ Ω_fin, Reorg D Δ Γ_out Ω'' Γ_kill Ω_fin ∧ Env.SimInvariant D Δ Γ_kill [] Ω_fin ∧
      (∃ η : Equiv.Perm SymbolicId, (∀ s ∈ S, η s = ν' s) ∧ Ω_fin.toBCWithSymbolicIds η = Ω') ∧
      FrameTransport Ω''.outFrames Ω_fin.outFrames ∧
      (∀ q ∈ Ω_fin.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) ∧
      (∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ_out.frozen) →
          (∀ k, Γ₀.frozen ⊆ Φ k) → Env.TrackedUnexposed D L Φ Ω'' →
          Env.KillCarry D Δ L Φ Γ_out Ω'' Γ_kill Ω_fin ∧
            Env.TrackedUnexposed D L Φ Ω_fin) ∧
      Env.NCarryR_m262B D Γ_out.frozen Ω'' Ω_fin ∧
      Env.RCarryB_m342 D Δ Γ_out.frozen Γ_out Ω'' Γ_kill Ω_fin ∧
      Env.SynCarry_m372B Γ_out.frozen Ω'' Ω_fin ∧
      Ω_fin.upConstraints = Ω''.upConstraints ∧
      (∀ a, a ∈ Ω_fin.hidden ↔ a ∈ Ω''.hidden) ∧
      (∀ p ∈ Ω_fin.anchors, p ∈ Ω''.anchors) := by
  intro Γ_kill
  have hD := hi.core.wellFormedAndLive.declsWf
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinj' (Ω''.symbolicIds ∪ S)
  have hinput : Ω''.toBCWithSymbolicIds η = Ω''.toBCWithSymbolicIds ν' :=
    Ω''.toBCWithSymbolicIds_congr_of_symbolicIds (fun s hs => hη s (Finset.mem_union_left _ hs))
  rw [← hinput] at hwiden
  have hwiden₀ := envSubtype_substSymbolicIds' η.symm hD
    (image_bindings_wellFormed hi.core.wellFormedAndLive η)
    (image_bindings_closed hi.core.wellFormedAndLive η) hwiden
  rw [toBCWithSymbolicIds_perm_pullback] at hwiden₀
  have hvalidΓ : BC.Env.ValidLifetimes Γ_kill (Ω'.substSymbolicIds η.symm) := by
    intro x τ hp
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
    exact (allValidLifetimes_substSymbolicIds η.symm Γ_kill q.2).mpr (hvalid q.1 q.2 hq)
  obtain ⟨Ω_end, hend⟩ :=
    bcEnv_exists_endLifetimes (D := D) hD Γ_kill Ω''.toBC
      (by simpa only [Env.toBCWithSymbolicIds_id, Env.consAnonList_nil] using
        image_bindings_wellFormedF hi.core.wellFormedAndLive id)
  obtain ⟨Ω_e, hre, hie, htoe, hve, hfe, hke, hkeN, hHe, hRGe, hSyE, hupe, hance⟩ :=
    reorganization_endLifetimes_frameTransport_of (Γ₀ := Γ₀) (Γ := Γ_out) hf hi
      hno hup_live hL1 hend hv hR1' hdying hca hG19 hPin
  have hsubΓ : BC.Env.Subtype D Δ.toBC Γ_kill Ω_e.toBC (Ω'.substSymbolicIds η.symm) := by
    rw [htoe]
    refine envSubtype_endLifetimes hD (BC.EndCtx.of_killSet _ _) ?_ ?_
      hwiden₀ hend ?_
    · simpa only [Env.toBCWithSymbolicIds_id] using
        image_bindings_wellFormedF hi.core.wellFormedAndLive id
    · simpa only [Env.toBCWithSymbolicIds_id] using
        image_bindings_closed hi.core.wellFormedAndLive id
    · intro q hq
      have hrel := BC.Env.Subtype.iff_forall₂.mp hwiden₀
      have hcl₀ : ∀ q ∈ (Env.consAnonList [] Ω'').toBC.bindings, q.2.ClosedIn [] := by
        simpa only [Env.consAnonList_nil, Env.toBCWithSymbolicIds_id] using
          image_bindings_closed hi.core.wellFormedAndLive id
      obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hrel
      obtain ⟨k, hkq, rfl⟩ := List.getElem_of_mem hq
      have hkl : k < (Env.consAnonList [] Ω'').toBC.bindings.length := by omega
      exact allValid_noLifetimeFor _ (hvalidΓ _ _ (List.getElem_mem hkq))
        (((hget k hkl hkq).2.closed_iff hD).mp (hcl₀ _ (List.getElem_mem hkl)))
  have hup_e' : ∀ c ∈ Ω_e.upConstraints, ∀ β,
      BC.LftLe Γ_kill (some c.longer) (some β) →
      ∀ x τ, (x, τ) ∈ (Ω'.substSymbolicIds η.symm).bindings → β ∉ τ.lifetimes := by
    intro c hc β hle x τ hm
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
    rw [BC.Ty.lifetimes_substSymbolicIds]
    exact hup_r' c (hupe ▸ hc) β hle q.1 q.2 hq
  obtain ⟨bs, hrb, hs, hiw, hb⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hie hsubΓ hvalidΓ hD hup_e'
  have hout : (Ω_e.withCurFrame bs).outFrames = Ω_e.outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1) ∅) (Env.afterCurFrame_withCurFrame Ω_e bs)
  have hrw : Reorg D Δ Γ_kill Ω_e Γ_kill (Ω_e.withCurFrame bs) :=
    Reorg.single (.subtype rfl hs hiw.core.wellFormedAndLive.allLive
      (Env.VariantsValid.of_hidden hiw.core.wellFormedAndLive.allLive hiw.hiddenWf.2.2.1))
  have hfrz_kill : Γ_kill.frozen = Γ_out.frozen := hno.killSet_frozen
  refine ⟨Ω_e.withCurFrame bs, hre.trans hrw, hiw,
    ⟨η, fun s hs => hη s (Finset.mem_union_right _ hs), ?_⟩, ?_,
    envSubtype_preserves_var_frozen hs hve, fun L hL hΦ hP3 => ?_,
    hkeN.trans (Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hout)
      fun p => by rw [RetargetedBindings.anchors_eq hrb]),
    fun L hL => ((hRGe L hL).toR_m342 hie hHe fun a ha =>
        Γ_kill.frozenLive (hfrz_kill.symm ▸ hL ha)).trans
      (hkeN.mono hL) (Env.RCarryF_m297A.of_hidAnc_m342 hout
        (fun a => by rw [EnvSubtype.hidden_eq hs])
        fun p => by rw [RetargetedBindings.anchors_eq hrb]).toR,
    hSyE.trans (Env.SynCarry_m372B.of_outFramesIff_m372B hout
      (fun a => by rw [EnvSubtype.hidden_eq hs])
      fun p => by rw [RetargetedBindings.anchors_eq hrb]),
    by simpa [Env.withCurFrame] using hupe,
    fun a => by rw [EnvSubtype.hidden_eq hs, hHe],
    fun p hp => hance p (by rwa [RetargetedBindings.anchors_eq hrb] at hp)⟩
  · simp only [Env.toBCWithSymbolicIds, hb, env_substSymbolicIds_perm_symm]
  · rw [hout]
    exact hfe
  · obtain ⟨hke₁, hP3e⟩ := hke L hL hΦ hP3
    exact ⟨hke₁.trans (Env.KillCarry.of_outFrames_eq hout (fun a ha => by
      rwa [EnvSubtype.hidden_eq hs] at ha) (fun q hq => by rwa [RetargetedBindings.anchors_eq hrb])
      (Env.hctx_up_of_sub subset_rfl
        (fun x hx => .inl (by rwa [EnvSubtype.hidden_eq hs]))
        (fun _ _ hl hnh => ⟨hl, fun h => hnh (by rwa [EnvSubtype.hidden_eq hs] at h)⟩))),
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
  intro n hLower Γ_bc Γ_l Φ Ω p op αs ops ν protectedSymbols Out hinj hty hf hf_live hc
    hcons_c hiso_c hval_c hout_c hi hold hv hbc hΦ hP3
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
      have hop : BC.EvalOp D Δ.toBC Γ_bc (Ωs 0) op (.fnPtr nfn C τs τ_fnout) (Ωs 1) := by
        rw [hstart, hΩs 0 (by omega)]
        exact hop0
      have hαlive : ∀ α ∈ αs, BC.LftLive Γ_bc α := by
        intro α hα
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hα
        exact hαlive0 i hi
      have hτs' : ∀ (k : Nat) (τ_k : BC.Ty), τs[k]? = some τ_k →
          τs'[k]? = some (τ_k.open (αs.map some)) := by
        intro k τ_k hk
        obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hk
        exact hτs'0 k hk'
      have hlivek : ∀ τ'_k ∈ τs', BC.Ty.LiveLifetimes Γ_bc τ'_k := by
        intro τ hτ
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
        exact hlivek0 k hk
      have hmτs : m = τs.length := hmops.trans hmτs0
      have hops : ∀ k < m, ∀ (op_k : BC.Operand), ops[k]? = some op_k →
          BC.EvalOp D Δ.toBC Γ_bc (Ωs (k + 1)) op_k (υs k) (Ωs (k + 2)) := by
        intro k hk op_k hget
        obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hget
        rw [hΩs k (by omega), hΩs (k + 1) (by omega), hυs k (by omega)]
        exact hops0 k hk'
      have hargs : ∀ k < m, ∀ (τ_k : BC.Ty), τs'[k]? = some τ_k →
          BC.Subtype D Δ.toBC Γ_bc ∅ (υs k) τ_k := by
        intro k hk τ_k hget
        obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hget
        rw [hυs k (by omega)]
        exact hargs0 k (by omega)
      have hacc : BC.Env.PlaceProj Γ_bc (Ωs (m + 1)) p BC.Capa.mut τ_dest π_dest := by
        rw [hΩs m (by omega)]
        exact hacc0
      have hwrite : BC.Env.Write (Ωs (m + 1)) π_dest τ_out Ω' := by
        rw [hΩs m (by omega)]
        exact hwrite0
      clear_value Ωs υs
      cases n with
      | zero => exact ⟨.outOfFuel, .callPtrOutOfFuel rfl rfl rfl, trivial, trivial⟩
      | succ n' =>
          have hD : D.WellFormed := hi.core.wellFormedAndLive.declsWf
          have hvalid0_bc : BC.Env.ValidLifetimes Γ_bc (Ωs 0) := hstart ▸ hval_c
          have hvalid_bc : ∀ k ≤ m, BC.Env.ValidLifetimes Γ_bc (Ωs (k + 1)) := by
            intro k
            induction k with
            | zero => intro _; exact (BC.EvalOp.freshBelow (γ := default) hop hvalid0_bc).2
            | succ k ih =>
                intro hk
                exact (BC.EvalOp.freshBelow (γ := default)
                  (hops k (by omega) ops[k] (List.getElem?_eq_getElem (by omega)))
                  (ih (by omega))).2
          -- CE-CallPtr-Up: Fresh-Clone Amalgamation `ψ`
          let E := Γ_l.live \ Γ_bc.live
          obtain ⟨ψ, E_new, hinv_ψ, hE_new_eq, hdis_E, hfix_ψ⟩ :=
            exists_fresh_clone_swap E (Γ_l.live ∪ Ω.hidden.toFinset ∪
              (Ω.anchors.map Prod.fst).toFinset ∪
              (Finset.range m).biUnion (fun k => (υs k).fullLifetimes) ∪
              BC.Tys.fullLifetimes τs' ∪ τ_dest.fullLifetimes)
          have hdis_l : Disjoint ((Γ_l.live \ Γ_bc.live).image ψ) Γ_l.live := by
            rw [← hE_new_eq]
            exact Finset.disjoint_right.mpr fun x hx hm =>
              Finset.disjoint_left.mp hdis_E hm
                (Finset.mem_union_right _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_left _ (Finset.mem_union_left _ hx))))))
          have hdis_h : Disjoint ((Γ_l.live \ Γ_bc.live).image ψ) Ω.hidden.toFinset := by
            rw [← hE_new_eq]
            exact Finset.disjoint_right.mpr fun x hx hm =>
              Finset.disjoint_left.mp hdis_E hm
                (Finset.mem_union_right _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_left _ (Finset.mem_union_right _ hx))))))
          have hfix_bc : ∀ x ∈ Γ_bc.live, ψ x = x := fun x hx =>
            hfix_ψ x (fun hm => (Finset.mem_sdiff.mp hm).2 hx)
              (fun hm => Finset.disjoint_left.mp hdis_l (hE_new_eq ▸ hm) (hcons_c.live_sub hx))
          set Γ_bc_ext := amalgBC Γ_bc Γ_l ψ hcons_c hfix_bc
          set Γ_l_ext := amalgL Γ_bc Γ_l ψ hcons_c hfix_bc
          have hcons_bc_ext : BC.LftCtx.ConservativeExt Γ_bc Γ_bc_ext :=
            amalg_cons_bc_ext hcons_c hinv_ψ hfix_bc hdis_l
          have hcons_l_ext : BC.LftCtx.ConservativeExt Γ_bc_ext Γ_l_ext :=
            amalg_cons_l_ext hcons_c hinv_ψ hfix_bc hdis_l
          have hiso_ext : Env.UpIsolated Γ_bc_ext Γ_l_ext Ω :=
            amalg_upIsolated hcons_c hinv_ψ hfix_bc hdis_l hiso_c
          have hfep_ext : BC.LftCtx.FrozenElimPreserved Γ_bc.freeze Γ_l.freeze
              Γ_bc_ext.freeze Γ_l_ext.freeze :=
            amalg_fep hcons_c hinv_ψ hfix_bc hdis_l
          obtain ⟨hpre_amalg, hi_ext, hP_ext, hk_amalg, hR_amalg⟩ :=
            reorganization_amalg_sim (L := Γ_l.frozen) (Φ := Φ) hcons_c hinv_ψ hfix_bc
              hdis_l hdis_h hiso_c hi hold.2.1
          obtain ⟨γ, hγ⟩ := BC.Lifetime.exists_fresh (Γ_l_ext.live ∪
            (Finset.range m).biUnion (fun k => (υs k).fullLifetimes) ∪
            BC.Tys.fullLifetimes τs' ∪ τ_dest.fullLifetimes ∪ Ω.hidden.toFinset ∪
            (Ω.anchors.map Prod.fst).toFinset)
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, not_or,
            not_exists, not_and, List.mem_toFinset] at hγ
          obtain ⟨⟨⟨⟨⟨hγΓ_ext, hγυ⟩, hγτ'⟩, hγdest⟩, hγX⟩, hγA⟩ := hγ
          have hγ_bc_ext : γ ∉ Γ_bc_ext.live := fun hm => hγΓ_ext (hcons_l_ext.live_sub hm)
          have hfresh_l : Γ_l_ext.fresh γ := BC.LftCtx.fresh_iff.mpr hγΓ_ext
          have hfresh_bc : Γ_bc_ext.fresh γ := BC.LftCtx.fresh_iff.mpr hγ_bc_ext
          obtain ⟨hpre_fb, hiγ⟩ := reorganization_freshBelow_sim hfresh_l hγX hi_ext
          have hpre : Reorg D Δ Γ_l Ω (Γ_l_ext.freshBelow γ) Ω := hpre_amalg.trans hpre_fb
          set Γ_bc₀ := Γ_bc_ext.freshBelow γ
          set Γ_l₀ := Γ_l_ext.freshBelow γ
          have hcons₀ : BC.LftCtx.ConservativeExt Γ_bc₀ Γ_l₀ :=
            hcons_l_ext.freshBelow hγΓ_ext
          have hiso₀ : Env.UpIsolated Γ_bc₀ Γ_l₀ Ω :=
            hiso_ext.freshBelow hγΓ_ext
          -- Forward-transfer BC `EvalOp` for `op_f` from `Γ_bc` to `Γ_bc_ext`, then `Γ_bc₀`, then `Γ_l₀`
          have hval0_not_diff : ∀ {Ξ : BC.LftCtx}, BC.LftCtx.ConservativeExt Γ_bc Ξ →
              ∀ k ≤ m + 1, ∀ z ∈ Ξ.live \ Γ_bc.live, z ∉ (Ωs k).lifetimes := by
            intro Ξ _ k hk z hz hm
            obtain ⟨q, hq, hzq⟩ := BC.Env.mem_lifetimes_iff.mp hm
            have hvk : BC.Env.ValidLifetimes Γ_bc (Ωs k) := by
              cases k with
              | zero => exact hvalid0_bc
              | succ k' => exact hvalid_bc k' (by omega)
            exact (Finset.mem_sdiff.mp hz).2
              (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvk q.1 q.2 hq) z hzq)
          have hop_bc_ext : BC.EvalOp D Δ.toBC Γ_bc_ext (Ωs 0) op (.fnPtr nfn C τs τ_fnout) (Ωs 1) :=
            (hcons_bc_ext.evalOp_forward hop (hval0_not_diff hcons_bc_ext 0 (Nat.zero_le _))).1
          have hvalid0_bc_ext : BC.Env.ValidLifetimes Γ_bc_ext (Ωs 0) :=
            hcons_bc_ext.validLifetimes_env hvalid0_bc
          have hop_bc₀ : BC.EvalOp D Δ.toBC Γ_bc₀ (Ωs 0) op (.fnPtr nfn C τs τ_fnout) (Ωs 1) :=
            (BC.EvalOp.freshBelow (γ := γ) hop_bc_ext hvalid0_bc_ext).1
          have hopγ : BC.EvalOp D Δ.toBC Γ_l₀ (Ωs 0) op (.fnPtr nfn C τs τ_fnout) (Ωs 1) := by
            refine (hcons₀.evalOp_forward hop_bc₀ fun z hz hm => ?_).1
            obtain ⟨q, hq, hzq⟩ := BC.Env.mem_lifetimes_iff.mp hm
            exact (Finset.mem_sdiff.mp hz).2
              (Finset.mem_insert_of_mem (BC.Ty.allValidLifetimes_iff_lifetimes.mp
                (hvalid0_bc_ext q.1 q.2 hq) z hzq))
          have hf_live_l0 : Γ₀.live ⊆ Γ_l₀.live := fun a ha =>
            Finset.mem_insert_of_mem (Finset.mem_union_left _ (hf_live ha))
          have hcs_l0 : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ_l₀ (some c.shorter) (some c.longer) :=
            fun c hc' => BC.LftCtx.ConservativeExt.lftLe_freshBelow_of_live
              ((amalgL_lftLe_iff_l hcons_c hinv_ψ hfix_bc hdis_l
                (hf_live (Γ₀.liveValid c hc').1) (hf_live (Γ₀.liveValid c hc').2)).mpr (hc c hc'))
              c.shorter rfl (Finset.mem_union_left _ (hf_live (Γ₀.liveValid c hc').1))
          obtain ⟨Ωl, vl, hl0, hchain, hstages, htypes, -, hkitArgs⟩ :=
            arguments_sim_framed_namespace (Γ := Γ_l₀) (ops := [op]) (Ωr := Ωs)
              (υr := fun _ => BC.Ty.fnPtr nfn C τs τ_fnout)
              hinj hf hcs_l0 hty hstart
              (by
                intro k hk op' hget
                have hk0 : k = 0 := by simpa using hk
                subst hk0
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
                subst hget
                simpa only [operandWithSymbolicIds_eq_self] using hopγ)
              hiγ hv
          obtain ⟨himg₁, hinv₁, hframes₁, hvars₁⟩ := hstages 1 (by simp)
          have hkit₁ := hkitArgs (Env.OldKits_m106I.of_named (Γ := Γ_l₀) hold.1
            (Env.PromiseLandedInv.freshLive_m106I hi_ext.core.wellFormedAndLive hfresh_l hγX rfl rfl
              hP_ext) ((Env.CallReady.toSyn_m411A hold.2.2.1 hold.1).mono_m411A subset_rfl)
            hold.2.2.2) 1 (by simp)
          have heop := hchain 0 (by simp) op rfl
          simp only [List.range_zero, List.map_nil, List.reverse_nil, Env.consAnonList_nil,
            hl0, zero_add] at heop
          simp only [List.range_one, List.map_cons, List.map_nil, List.reverse_cons,
            List.reverse_nil, List.nil_append] at hinv₁ hvars₁ hkit₁
          have hwfv : (vl 0).WellFormed D Δ (Env.hctx Γ_l₀ (Env.consAnonList [vl 0] (Ωl 1))) ∅ :=
            held_value_wellFormed hinv₁ (List.mem_singleton_self _)
          have hvalidv : (vl 0).AllValidLifetimes
              (Γ_l₀.extend (Env.consAnonList [vl 0] (Ωl 1)).hidden []) :=
            Value.AllValidLifetimes.hctx_iff.mp <| hinv₁.core.wellFormedAndLive.allLive (.anon, vl 0)
              (by rw [Env.bindings_consAnonList]; exact List.mem_append_left _ (by simp))
          obtain ⟨f, τs_v, τ_fn, τ_fn_0, hvl, hτfn⟩ :=
            callPtr_operand_fnPtr heop
              (by simpa only [Env.consAnonList_nil] using hiγ.closedCycles) hwfv
              (Value.AllValidLifetimes.hctx_iff.mpr hvalidv)
              (htypes 0 (by simp))
          rw [hvl] at hwfv hvalidv hinv₁ heop hkit₁
          have hanγ : ∀ p ∈ (Ωl 1).anchors, p.1 ∉ ({γ} : Finset Lifetime) := by
            intro p hp hpγ
            rw [Finset.mem_singleton] at hpγ
            have hf₁ : ∀ g ∈ (Ωl 1).folds, g ∈ Ω.folds := fun g hg =>
              (EvalOp.folds_perm_fnPtr heop rfl).mem_iff.mp (by
                rw [Env.folds_consAnon]
                exact List.mem_append_right _ hg)
            exact hγA (List.mem_map.mpr ⟨p, Env.anchors_mem_of_folds hf₁ p hp, hpγ⟩)
          have hτfnv_bc : τ_fn.ValidLifetimes Γ_bc :=
            (allValidLifetimes_substSymbolicIds ν Γ_bc τ_fn).mp
              (hτfn ▸ evalOp_value_allValid hop hvalid0_bc)
          have hτfnv_l₀ : τ_fn.ValidLifetimes Γ_l₀ :=
            BC.Ty.ValidLifetimes.monoLive (fun _ h =>
              Finset.mem_insert_of_mem (Finset.mem_union_left _ (hcons_c.live_sub h))) hτfnv_bc
          -- L6: collapse hidden lifetimes via `ρ_vac` in `Γ_l₀`, then amalgamate to `Γ_bc₀` via `φ`
          obtain ⟨ρ_vac, hρ_vac, -, -⟩ := Env.visibleAnchorCollapse_exists
            (Γ := Γ_l₀) (Ω := Ω) (fun x hx hxh => by
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact hγX hxh
              · exact hi_ext.hiddenWf.not_live x (by simpa only [Env.consAnonList_nil] using hxh) hx)
          have hAP := EvalOp.anchorPair_iff_fnPtr heop rfl hD
            (by simpa only [Env.consAnonList_nil] using hiγ.core.wellFormedAndLive.bindingsWf)
          obtain ⟨hwfE_l₀, hvalidE_l₀⟩ := Value.WellFormed.fnPtr_collapse_hctx hD hρ_vac hAP
            hinv₁.hiddenWf.1 (fun x hx hxh => hinv₁.hiddenWf.not_live x hxh hx)
            hinv₁.upWf hwfv hvalidv hτfnv_l₀
          let φ : Lifetime → Lifetime := fun x => if x ∈ Γ_l.live \ Γ_bc.live then ψ x else x
          let ρ_call : Lifetime → Lifetime := φ ∘ ρ_vac
          obtain ⟨hwfE_bc₀, hvalidE_bc₀⟩ := fnPtr_amalg_to_bc₀ hD hcons_c hfix_bc hdis_l
            hγΓ_ext hwfE_l₀ hvalidE_l₀ hτfnv_bc
          have hi₁ := Env.SimInvariant.drop_fnPtr hinv₁
          obtain ⟨hL₁, hP₁⟩ := Env.OldKits_m106I.dropFnPtr_m106I hkit₁
          have hold₁ : Env.LoansLanded D Γ_l₀ (Ωl 1) ∧ Env.PromiseLandedInv D Γ_l₀ (Ωl 1) ∧
              Env.CallReady D Γ_l₀ (Ωl 1) ∧ Env.RbCallReady (Ωl 1) :=
            ⟨hL₁, hP₁, Env.CallReady.evalOpFnPtr_m407B hold.2.2.1 hold.1 heop rfl,
              hold.2.2.2.evalOpFnPtr heop⟩
          have hv₁ : ∀ q ∈ (Ωl 1).bindings, ∀ {P name w}, Read q.2 P (.var name w) →
              w.Frozen Γ₀ := by
            intro q hq P name w hr
            apply hvars₁ q _ hr
            rw [Env.bindings_consAnonList]
            exact List.mem_append_right _ hq
          have hup₁ : (Ωl 1).upConstraints = Ω.upConstraints := EvalOp.upConstraints_eq heop
          have hhid₁_sub : ∀ a ∈ (Ωl 1).hidden, a ∈ Ω.hidden := fun a ha =>
            EvalOp.hidden_mem heop (fun _ h => h) a
              (by rw [Env.hidden_consAnon]; exact List.mem_append_right _ ha)
          have hanc₁_sub : ∀ q ∈ (Ωl 1).anchors, q ∈ Ω.anchors := fun q hq =>
            Env.anchors_mem_of_folds (fun g hg =>
              (EvalOp.folds_perm_fnPtr heop rfl).mem_iff.mp (by
                rw [Env.folds_consAnon]; exact List.mem_append_right _ hg)) q hq
          have hiso₁ : Env.UpIsolated Γ_bc₀ Γ_l₀ (Ωl 1) :=
            hiso₀.of_anchors_hidden hup₁ hhid₁_sub hanc₁_sub
          have hval₁_bc₀ : BC.Env.ValidLifetimes Γ_bc₀ ((Ωl 1).toBCWithSymbolicIds ν) := by
            rw [himg₁]
            intro x τ hm
            exact BC.Ty.ValidLifetimes.monoLive (fun _ h => Finset.mem_insert_of_mem h)
              ((BC.EvalOp.freshBelow (γ := γ) hop_bc_ext hvalid0_bc_ext).2 x τ hm)
          have hout₁_bc₀ : ∀ x v, (BC.Binder.named x, v) ∈ (Ωl 1).outFrames.bindings →
              ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc₀.live := by
            intro x v hm a ha
            rw [hframes₁] at hm
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hout_c x v hm a ha))
          -- Forward-transfer remaining BC `Eval-CallPtr` premises from `Γ_bc` to `Γ_bc_ext`
          have hαlive_ext : ∀ α ∈ αs, BC.LftLive Γ_bc_ext α := fun α hα =>
            hcons_bc_ext.live_sub (hαlive α hα)
          have hsat_ext : Γ_bc_ext.SatisfiesList (BC.LftVarConstraint.openFree (αs.map some) C) := by
            intro c hc'
            have hc_bc := hsat c hc'
            have hv_fn := evalOp_value_allValid hop hvalid0_bc
            have hcs_valid : ∀ c₀ ∈ BC.LftVarConstraint.openFree (αs.map some) C,
                BC.LftValid Γ_bc c₀.shorter ∧ BC.LftValid Γ_bc c₀.longer := by
              intro c₀ hc₀
              have hvalidC := (BC.Ty.ValidLifetimes_fnPtr.mp hv_fn).1
              have hval_opt : ∀ a : Option BC.LftVar, BC.LftValidV Γ_bc a →
                  BC.LftValidV Γ_bc (a.bind (BC.LftVar.open (αs.map some) 0)) := fun a ha => by
                rcases BC.LftVar.bind_openLft_cases 0 (αs.map some) a with he | ⟨β, hβm, he⟩
                · rw [he]; exact ha
                · rw [he]
                  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hβm
                  exact BC.LftValidV_free.mpr (hαlive b hb)
              have hc₀_var : c₀.toVar ∈ BC.LftVarConstraint.open (αs.map some) 0 C := by
                rw [hC]
                exact List.mem_map_of_mem hc₀
              simp only [BC.LftVarConstraint.open, List.mem_map] at hc₀_var
              obtain ⟨d₀, hd₀, hde⟩ := hc₀_var
              have h1 := hval_opt d₀.shorter (hvalidC d₀ hd₀).1
              have h2 := hval_opt d₀.longer (hvalidC d₀ hd₀).2
              have hsh : d₀.shorter.bind (BC.LftVar.open (αs.map some) 0) =
                  BC.LftVar.ofOpt c₀.shorter := congrArg BC.LftVarConstraint.shorter hde
              have hlg : d₀.longer.bind (BC.LftVar.open (αs.map some) 0) =
                  BC.LftVar.ofOpt c₀.longer := congrArg BC.LftVarConstraint.longer hde
              rw [hsh] at h1
              rw [hlg] at h2
              exact ⟨BC.LftValidV_ofOpt.mp h1, BC.LftValidV_ofOpt.mp h2⟩
            exact (hcons_bc_ext.lftLe_opt_iff (hcs_valid c hc').1 (hcs_valid c hc').2).mp hc_bc
          have hlivek_ext : ∀ τ'_k ∈ τs', BC.Ty.LiveLifetimes Γ_bc_ext τ'_k := fun τ hτ =>
            (hlivek τ hτ).mono fun _ h => hcons_bc_ext.live_sub h
          have hliveout_ext : BC.Ty.LiveLifetimes Γ_bc_ext τ_out :=
            hliveout.mono fun _ h => hcons_bc_ext.live_sub h
          have hops_ext : ∀ k < m, ∀ (op_k : BC.Operand), ops[k]? = some op_k →
              BC.EvalOp D Δ.toBC Γ_bc_ext (Ωs (k + 1)) op_k (υs k) (Ωs (k + 2)) := by
            intro k hk op_k hget
            exact (hcons_bc_ext.evalOp_forward (hops k hk op_k hget)
              (hval0_not_diff hcons_bc_ext (k + 1) (by omega))).1
          have hargs_ext : ∀ k < m, ∀ (τ_k : BC.Ty), τs'[k]? = some τ_k →
              BC.Subtype D Δ.toBC Γ_bc_ext ∅ (υs k) τ_k := by
            intro k hk τ_k hget
            have hv_k := evalOp_value_allValid
              (hops k hk ops[k] (List.getElem?_eq_getElem (by omega))) (hvalid_bc k (by omega))
            have hv_τk := (hlivek τ_k (List.mem_of_getElem? hget)).allValid
            have hsub := hargs k hk τ_k hget
            have hw_bc := actual_source_wellFormed hi ν
            have hw_Ωs : ∀ j ≤ m, ∀ q ∈ (Ωs (j + 1)).bindings, q.2.WellFormedV D Δ.toBC := by
              intro j
              induction j with
              | zero =>
                  intro _
                  exact (evalOp_wellFormed hD hop (hstart ▸ hw_bc)).2
              | succ j ih =>
                  intro hj
                  exact (evalOp_wellFormed hD
                    (hops j (by omega) ops[j] (List.getElem?_eq_getElem (by omega)))
                    (ih (by omega))).2
            have hw_υk : (υs k).WellFormed D Δ.toBC :=
              (evalOp_wellFormed hD (hops k hk ops[k] (List.getElem?_eq_getElem (by omega)))
                (hw_Ωs k (by omega))).1.toWF
            have hw_fn : (BC.Ty.fnPtr nfn C τs τ_fnout).WellFormed D Δ.toBC :=
              (evalOp_wellFormed hD hop (hstart ▸ hw_bc)).1.toWF
            have hw_τk : τ_k.WellFormed D Δ.toBC := by
              have hlen_τs : k < τs.length := by omega
              obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hget
              have hτk_eq := hτs' k τs[k] (List.getElem?_eq_getElem hlen_τs)
              rw [List.getElem?_eq_getElem hk', Option.some.injEq] at hτk_eq
              rw [hτk_eq]
              exact (hw_fn.fnPtr_at hD hαlen).2.1 τs[k] (List.getElem_mem hlen_τs)
            exact hcons_bc_ext.subtype_forward hD hw_υk.toL hw_υk.closed hw_τk.toL hw_τk.closed
              hsub
              (fun z hz hm => (Finset.mem_sdiff.mp hz).2 (BC.Ty.lifetimes_allLive hv_k z hm))
              (fun z hz hm => (Finset.mem_sdiff.mp hz).2 (BC.Ty.lifetimes_allLive hv_τk z hm))
              (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)
          have hacc_ext_pair := hcons_bc_ext.placeProj_env_forward hacc
            (hval0_not_diff hcons_bc_ext (m + 1) (by omega)) (fun _ hc => by cases hc)
          have hacc_ext : BC.Env.PlaceProj Γ_bc_ext (Ωs (m + 1)) p BC.Capa.mut τ_dest π_dest :=
            hacc_ext_pair.1
          have hforget_ext : BC.Forgettable D Δ.toBC Γ_bc_ext ∅ false τ_dest := by
            have hw_bc := actual_source_wellFormed hi ν
            have hw_Ωs : ∀ j ≤ m, ∀ q ∈ (Ωs (j + 1)).bindings, q.2.WellFormedV D Δ.toBC := by
              intro j
              induction j with
              | zero => intro _; exact (evalOp_wellFormed hD hop (hstart ▸ hw_bc)).2
              | succ j ih =>
                  intro hj
                  exact (evalOp_wellFormed hD
                    (hops j (by omega) ops[j] (List.getElem?_eq_getElem (by omega)))
                    (ih (by omega))).2
            have hw_dest : τ_dest.WellFormed D Δ.toBC :=
              (envAccess_wellFormed (hw_Ωs m le_rfl) hacc).toWF
            exact hcons_bc_ext.forgettable_forward hD hw_dest.toL hw_dest.closed hforget
              (fun z hz hm => hval0_not_diff hcons_bc_ext (m + 1) (by omega) z hz
                (hacc_ext_pair.2 hm))
              (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)
          obtain ⟨lγ, τs_i, Ω''_bc, hinst, hlγ, hbcCall, hcons_f, hwidenFn, hvalΩ'_ext, hsig, hcwf⟩ :=
            callPtr_bc_reduction hD hvalid0_bc_ext hfresh_bc hwfE_bc₀ hvalidE_bc₀ hτfn himg₁
              hop_bc_ext hαlen hαlive_ext hτs' hτout hclosed hsat_ext hlivek_ext hliveout_ext
              hmτs hmops hops_ext hargs_ext hacc_ext hforget_ext hcompat hwrite hγυ
              (fun τ hτ hm => hγτ' (BC.Tys.mem_foldl_fullLifetimes hτ hm)) hγdest
          have hvalΩ'_bc : BC.Env.ValidLifetimes Γ_bc Ω' :=
            BC.Env.Write.allValid hwrite (hvalid_bc m le_rfl) hliveout.allValid
          have hinst_l₀ : τs_i = τs_v.map
              (fun τ => BC.Ty.replaceDead Γ_l₀ γ (BC.Ty.substLifetimes ρ_call τ)) := by
            rw [hinst, List.map_map, List.map_map, List.map_map]
            apply List.map_congr_left
            intro τ _
            exact replaceDead_endDead_amalg hcons_c hfix_bc hdis_l hγΓ_ext τ
          have hinst_bc₀ : τs_i = τs_v.map
              (fun τ => BC.Ty.replaceDead Γ_bc₀ γ (BC.Ty.substLifetimes ρ_call τ)) := by
            rw [hinst_l₀]
            apply List.map_congr_left
            intro τ _
            -- Both sides equal `replaceDead Γ_bc₀ γ (τ.substLifetimes ρ_call)` since `φ` avoids `E`
            have hφ_ne_E : ∀ z, φ z ∉ Γ_l.live \ Γ_bc.live := fun z hm => by
              by_cases hz : z ∈ Γ_l.live \ Γ_bc.live
              · simp only [φ, if_pos hz] at hm
                exact Finset.disjoint_left.mp hdis_l (Finset.mem_image_of_mem ψ hz)
                  (Finset.mem_sdiff.mp hm).1
              · simp only [φ, if_neg hz] at hm
                exact hz hm
            rw [BC.Ty.replaceDead, BC.Ty.replaceDead, BC.Ty.substLifetimes_eq_mapOpt,
              BC.Ty.mapOptLifetimes_comp, BC.Ty.mapOptLifetimes_comp]
            congr 1
            funext a
            cases a with
            | none => simp [BC.LftCtx.replaceDead, BC.LftDead.emptyDead rfl]
            | some z =>
                simp only [Option.map_some, BC.LftCtx.replaceDead]
                have hiff : BC.LftDead Γ_l₀ (some (ρ_call z)) ↔ BC.LftDead Γ_bc₀ (some (ρ_call z)) := by
                  constructor
                  · intro hd; exact .dead rfl fun hm => BC.LftDead.not_live hd (hcons₀.live_sub hm)
                  · intro hd
                    refine .dead rfl fun hm => BC.LftDead.not_live hd ?_
                    rcases Finset.mem_insert.mp hm with h | h
                    · exact h ▸ Finset.mem_insert_self _ _
                    · rcases Finset.mem_union.mp h with h | h
                      · by_cases hbc : ρ_call z ∈ Γ_bc.live
                        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hbc)
                        · exact absurd (Finset.mem_sdiff.mpr ⟨h, hbc⟩) (hφ_ne_E (ρ_vac z))
                      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
                by_cases hd : BC.LftDead Γ_l₀ (some (ρ_call z))
                · rw [if_pos hd, if_pos (hiff.mp hd)]
                · rw [if_neg hd, if_neg (fun h => hd (hiff.mpr h))]
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsymv, -⟩ := hwfv
          have hτsym : ∀ τ ∈ τs_i, τ.symbolicIds = ∅ := by
            intro τ hτ
            rw [hinst_l₀] at hτ
            obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
            rw [BC.Ty.replaceDead, BC.Ty.symbolicIds_mapOptLifetimes,
              BC.Ty.substLifetimes_eq_mapOpt, BC.Ty.symbolicIds_mapOptLifetimes]
            exact hsymv τ₀ h₀
          have hinstρ : τs_i = (τs_v.map (BC.Ty.substLifetimes ρ_call)).map
              (BC.Ty.replaceDead Γ_l₀ γ) := by
            rw [hinst_l₀, List.map_map]
            rfl
          have hρget : ∀ (j : Nat) (τ : BC.Ty), τs_v[j]? = some τ →
              (τs_v.map (BC.Ty.substLifetimes ρ_call))[j]? = some (τ.substLifetimes ρ_call) :=
            fun j τ h => by rw [List.getElem?_map, h]; rfl
          obtain ⟨out, he_c, ho_c, hframe_c, hcaller_c⟩ :=
            hcall hLower (Γ_bc := Γ_bc₀) (Γ_l := Γ_l₀) (Φ := Φ)
              (protectedSymbols := protectedSymbols) hinj hτsym hty hf hf_live_l0 hcs_l0
              hcons₀ hiso₁ hval₁_bc₀ hout₁_bc₀ hi₁ hold₁ hv₁ hbcCall hΦ
              (hP3.of_outFrames_eq hframes₁)
          have hγlive_l₀ : BC.LftLive Γ_l₀ γ := Finset.mem_insert_self _ _
          have hcons_f_l₀ : ∀ f_d, D.HasFunDecl f f_d → ∀ σ : BC.RenSubst,
              (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → lγ[i]? = some (σ.applyLft α)) →
              ∀ c ∈ f_d.lifetimeConstraints,
                BC.LftLe Γ_l₀ (some (σ.applyLft c.shorter)) (some (σ.applyLft c.longer)) := by
            intro f_d hdecl σ hσ c hc'
            have hwf_f := hD.funDecl hdecl
            have hsh := hσ _ _ (List.getElem?_eq_getElem
              (List.mem_iff_getElem.mp (hwf_f.validLftCtx c hc').1).choose_spec.1)
            have hlive_sh : σ.applyLft c.shorter ∈ Γ_bc₀.live := by
              obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp (hwf_f.validLftCtx c hc').1
              exact hlγ _ (List.mem_of_getElem? (hσ i c.shorter (by rw [List.getElem?_eq_getElem hi_lt, hi_eq])))
            exact hcons₀.lftLe_of_live hlive_sh (hcons_f f_d hdecl σ hσ c hc')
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
                callPtr_inst_facts (σ := σ) hinstρ (fun α hα => hcons₀.live_sub (hlγ α hα))
                  hlenα hσlft hlenτ hσty
              have hwargsP : ∀ a ∈ f_d.typeVars, BC.Ty.WellFormed D Δ.toBC (σ.applyTy a) := by
                intro a ha
                apply hwargs
                rw [← hτsEq]
                exact List.mem_map.mpr ⟨a, ha, rfl⟩
              let ΩsP : Nat → Env := fun k => match k with
                | 0 => Ω
                | k + 1 => ΩsC k
              have heopP : EvalOp D Δ Γ_l₀ Ω op (Value.fnPtr f τs_v τ_fn τ_fn_0) (ΩsP 1) := by
                change EvalOp D Δ Γ_l₀ Ω op (Value.fnPtr f τs_v τ_fn τ_fn_0) (ΩsC 0)
                rw [hstartC]
                exact heop
              have hfreshP : SubstFresh σ.applyLft f_d Γ_l₀ (f_d.lifetimes.map σ.applyLft)
                  (f_d.typeVars.map σ.applyTy) (ΩsP (mC + 1)) := by
                rw [hαsEq, hτsEq]
                exact hfreshC
              have hrule : EvalStmt D Δ Γ_l Ω (n' + 1) (.callPtr p op αs ops) out :=
                .callPtrBodyStop (σ := BC.Subst.ofRenaming ρc θ) (ρ_σ := ρc) (θ := θ) (ρ := ρ_call)
                  (Ωs := ΩsP) (υs := υsC) (m := mC) (Ω_c := Ω_c)
                  (Ω_e := Ω_e) (γ := γ) rfl rfl hpre heopP hγlive_l₀ hdecl hm hminputs
                  (by simpa using hlenτP) rfl
                  hσlftP
                  (fun j a τ h₁ h₂ => hσtyP j a _ h₁ (hρget j τ h₂))
                  (fun k hk op_k h => hchainC k hk op_k h) htypesC hwargsP
                  (hcons_f_l₀ f_d hdecl σ hσlft) hfreshP hΓ₁ hentry hΩe hbody hstop hVV
              refine ⟨out, hrule, ?_, ?_⟩
              · cases out with
                | outOfFuel => trivial
                | abort => trivial
                | state r Γ' Ω' => simp [Outcome.isAbort, Outcome.isOutOfFuel] at hstop
              · cases out with
                | outOfFuel => trivial
                | abort => trivial
                | state r Γ' Ω' => simp [Outcome.isAbort, Outcome.isOutOfFuel] at hstop
          | callBodyReturn hs hn hdecl hlenα hlenτ hwargs hm hminputs hσ hσlft hσty hstartC
              hchainC htypesC hfreshC hΓ₁ hentry hΩe hbody hΓlive hΓfrz hΓmono hΓout hplace
              hwiden hwriteO hover hmove hforgetF hpop hdest hcompatD hforgetD hoverD hwriteD
              hΩ'' ho hVV hVout =>
              injection hs with hp' hf' hα' hτ' hops'
              subst hp' hf' hα' hτ' hops'
              rename_i f_d n'' σ₀ Γ₁ Γ' Γ_out_0 Ω'₁ v_o π_o Ω'₂ Ω'₃ Ω'₄ v_out v_dest π_destR
                Ω'₅ Ωr mC Ω_c Ω_e ρc θ ΩsC υsC
              subst hσ
              set σ : BC.RenSubst := ⟨ρc, θ⟩ with hσdef
              obtain rfl : n' = n'' := Nat.succ.inj hn
              subst ho
              obtain ⟨hlenτP, hσlftP, hσtyP, hαsEq, hτsEq⟩ :=
                callPtr_inst_facts (σ := σ) hinstρ (fun α hα => hcons₀.live_sub (hlγ α hα))
                  hlenα hσlft hlenτ hσty
              have hwargsP : ∀ a ∈ f_d.typeVars, BC.Ty.WellFormed D Δ.toBC (σ.applyTy a) := by
                intro a ha
                apply hwargs
                rw [← hτsEq]
                exact List.mem_map.mpr ⟨a, ha, rfl⟩
              let ΩsP : Nat → Env := fun k => match k with
                | 0 => Ω
                | k + 1 => ΩsC k
              have heopP : EvalOp D Δ Γ_l₀ Ω op (Value.fnPtr f τs_v τ_fn τ_fn_0) (ΩsP 1) := by
                change EvalOp D Δ Γ_l₀ Ω op (Value.fnPtr f τs_v τ_fn τ_fn_0) (ΩsC 0)
                rw [hstartC]
                exact heop
              have hfreshP : SubstFresh σ.applyLft f_d Γ_l₀ (f_d.lifetimes.map σ.applyLft)
                  (f_d.typeVars.map σ.applyTy) (ΩsP (mC + 1)) := by
                rw [hαsEq, hτsEq]
                exact hfreshC
              obtain ⟨hir, hcons_r, hfrz_r, hfep_r, hiso_r, ν', hval_r_bc, hinj', hagree', hmem'⟩ :=
                ho_c
              have himgr : Ωr.toBCWithSymbolicIds ν' = Ω''_bc := by
                simp only [Set.mem_singleton_iff, BC.Outcome.state.injEq] at hmem'
                exact hmem'.2.2
              set Γ_kill := Γ_out_0.kill {γ} with hΓ_kill_def
              -- TRAP #4B (6-line proof): `Γ_l_ext.live ⊆ Γ_kill.live`
              have h_l_ext_kill : Γ_l_ext.live ⊆ Γ_kill.live := by
                intro α hα
                have hα_out : α ∈ Γ_out_0.live := by
                  rw [hΓout]
                  exact hΓlive (hΓ₁ ▸ Finset.mem_insert_of_mem hα)
                refine Finset.mem_filter.mpr ⟨hα_out, ?_⟩
                rintro ⟨g, hg, hle_g⟩
                rw [Finset.mem_singleton.mp hg] at hle_g
                by_cases hbc : α ∈ Γ_bc_ext.live
                · have hle_bc₀ := (hcons_r.lftLe_iff_of_live (Finset.mem_insert_of_mem hbc)
                    (Finset.mem_insert_self _ _)).mpr hle_g
                  exact BC.LftLe.freshBelow_live_not_le hγ_bc_ext hbc (.inr rfl) hle_bc₀
                · have hFsub : Γ_l_ext.live \ Γ_bc_ext.live ⊆ Γ_l₀.freeze.frozen \ Γ_bc₀.freeze.live := by
                    intro x hx
                    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
                    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_insert_of_mem hx1), ?_⟩
                    intro hm
                    rcases Finset.mem_insert.mp hm with hxγ | hm
                    · exact hγΓ_ext (hxγ ▸ hx1)
                    · exact hx2 hm
                  have hGsub : Γ_bc_ext.live ⊆ Γ_bc₀.freeze.frozen := fun x hx =>
                    Finset.mem_union_left _ (Finset.mem_insert_of_mem hx)
                  have h0_fep : ∀ a ∈ Γ_l_ext.live \ Γ_bc_ext.live, ∀ b ∈ Γ_bc₀.freeze.live,
                      BC.LftLe Γ_l₀.freeze (some a) (some b) →
                      ∃ δ ∈ Γ_bc_ext.live, BC.LftLe Γ_bc₀.freeze (some δ) (some b) := by
                    intro a ha b hb hlab
                    obtain ⟨-, hbl⟩ := BC.LftCtx.ConservativeExt.lftLe_freshBelow_inv hγΓ_ext
                      (lftLe_freeze_iff.mp hlab) a rfl
                      (Finset.mem_sdiff.mp ha).1
                    have hb_ext : b ∈ Γ_bc_ext.live := by
                      rcases Finset.mem_insert.mp hb with hbγ | hb
                      · exact absurd (hbl b rfl) (hbγ ▸ hγΓ_ext)
                      · exact hb
                    exact ⟨b, hb_ext, .reflOld rfl⟩
                  obtain ⟨δ, hδ, hδγ⟩ := hfep_r (Γ_l_ext.live \ Γ_bc_ext.live) Γ_bc_ext.live
                    hFsub hGsub h0_fep α (Finset.mem_sdiff.mpr ⟨hα, hbc⟩) γ
                    (Finset.mem_insert_self _ _) hle_g
                  exact BC.LftLe.freshBelow_live_not_le hγ_bc_ext hδ (.inr rfl) hδγ
              have h_bc_ext_kill : Γ_bc_ext.live ⊆ Γ_kill.live :=
                hcons_l_ext.live_sub.trans h_l_ext_kill
              have h_bc_kill : Γ_bc.live ⊆ Γ_kill.live :=
                hcons_bc_ext.live_sub.trans h_bc_ext_kill
              have h_no_out : BC.NoOutliveFrozen Γ_out_0 {γ} := by
                have hfilt : ({γ} : Finset Lifetime).filter (· ∈ Γ_bc₀.live) = {γ} := by
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_singleton]
                  exact ⟨And.left, fun h => ⟨h, h ▸ Finset.mem_insert_self _ _⟩⟩
                rw [← hfilt]
                exact hcons_r.noOutliveFrozen (BC.LftCtx.noOutliveFrozen_freshBelow hγ_bc_ext)
              have h_frz_kill : Γ_kill.frozen = Γ_l.frozen := by
                rw [h_no_out.killSet_frozen, hfrz_r]
                rfl
              have h_cons_kill_ext : BC.LftCtx.ConservativeExt Γ_bc_ext Γ_kill := by
                have hk_bc : Γ_bc₀.kill {γ} = Γ_bc_ext :=
                  BC.LftCtx.killSet_freshBelow hγ_bc_ext
                have hfilt : ({γ} : Finset Lifetime).filter (· ∈ Γ_bc₀.live) = {γ} := by
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_singleton]
                  exact ⟨And.left, fun h => ⟨h, h ▸ Finset.mem_insert_self _ _⟩⟩
                have hk := hcons_r.kill (BC.LftCtx.noOutliveFrozen_freshBelow hγ_bc_ext)
                rwa [hk_bc, hfilt] at hk
              have h_cons_kill : BC.LftCtx.ConservativeExt Γ_bc Γ_kill :=
                hcons_bc_ext.trans h_cons_kill_ext
              have hup_kill : ∀ c ∈ Ωr.upConstraints, c.longer ∈ Γ_kill.live := by
                intro c hc
                refine Finset.mem_filter.mpr ⟨hiso_r.target_live c hc, ?_⟩
                rintro ⟨g, hg, hle⟩
                have hge := Finset.mem_singleton.mp hg
                exact hiso_r.target_isolated c hc g (hge ▸ Finset.mem_insert_self _ _) hle
              have hiso_kill_r : Env.UpIsolated Γ_bc_ext Γ_kill Ωr := by
                have hk_bc : Γ_bc₀.kill {γ} = Γ_bc_ext :=
                  BC.LftCtx.killSet_freshBelow hγ_bc_ext
                have hfilt : ({γ} : Finset Lifetime).filter (· ∈ Γ_bc₀.live) = {γ} := by
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_singleton]
                  exact ⟨And.left, fun h => ⟨h, h ▸ Finset.mem_insert_self _ _⟩⟩
                have hk := hiso_r.kill (Α := {γ})
                rwa [hk_bc, hfilt] at hk
              have hsubX_bc₀ : BC.Env.Subtype D Δ.toBC Γ_bc₀ (Ωr.toBCWithSymbolicIds ν') Ω' := by
                rw [himgr]
                exact hwidenFn (himgr ▸ image_bindings_wellFormedF hir.core.wellFormedAndLive ν')
              have hsubX : BC.Env.Subtype D Δ.toBC Γ_out_0 (Ωr.toBCWithSymbolicIds ν') Ω' := by
                rw [BC.Env.Subtype.iff_forall₂] at hsubX_bc₀ ⊢
                have hw_r := image_bindings_wellFormed hir.core.wellFormedAndLive ν'
                have hc_r := image_bindings_closed hir.core.wellFormedAndLive ν'
                have hval_Ω'_bc₀ : BC.Env.ValidLifetimes Γ_bc₀ Ω' := fun x τ hm =>
                  BC.Ty.ValidLifetimes.monoLive (fun _ h => Finset.mem_insert_of_mem h)
                    (hvalΩ'_ext x τ hm)
                apply List.forall₂_iff_get.mpr
                obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hsubX_bc₀
                refine ⟨hlen, fun k hk1 hk2 => ?_⟩
                obtain ⟨hname, hsub_k⟩ := hget k hk1 hk2
                have hw1 := hw_r _ (List.getElem_mem hk1)
                have hc1 := hc_r _ (List.getElem_mem hk1)
                have hw2 := (hsub_k.wellFormedL_iff hD hc1).mp hw1
                have hc2 := (hsub_k.closed_iff hD).mp hc1
                have hv1 := hval_r_bc _ _ (List.getElem_mem hk1)
                have hv2 := hval_Ω'_bc₀ _ _ (List.getElem_mem hk2)
                exact ⟨hname, hcons_r.subtype_forward hD hw1 hc1 hw2 hc2 hsub_k
                  (fun z hz hm => (Finset.mem_sdiff.mp hz).2 (BC.Ty.lifetimes_allLive hv1 z hm))
                  (fun z hz hm => (Finset.mem_sdiff.mp hz).2 (BC.Ty.lifetimes_allLive hv2 z hm))
                  (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)⟩
              have hvalΩ'_kill : BC.Env.ValidLifetimes Γ_kill Ω' := fun x τ hm =>
                BC.Ty.ValidLifetimes.monoLive (fun _ h => h_bc_kill h) (hvalΩ'_bc x τ hm)
              have hup_r'_kill : ∀ c ∈ Ωr.upConstraints, ∀ β,
                  BC.LftLe Γ_kill (some c.longer) (some β) →
                  ∀ x τ, (x, τ) ∈ Ω'.bindings → β ∉ τ.lifetimes :=
                hiso_kill_r.hup_r' hvalΩ'_ext
              obtain ⟨hframeR, hvarsR, hkc_c⟩ := hframe_c
              have hVHP : Env.VisibleHiddenProt Γ_kill Ωr :=
                callPtr_visibleHiddenProtAll_m395A hD hi_ext hγ_bc_ext h_bc_ext_kill h_l_ext_kill
                  heop hcaller_c hir hdecl hlγ hτsym hinst_bc₀ (hsig f_d hdecl).2.2 hcwf.2 hcwf.1
                  hup_kill
              have hfacts447 := callerFacts_mbSyn_m447A (Ξ' := Γ_out_0) (Ωr := Ωr) hi_ext
                hγΓ_ext hγX heop hanγ
              have hfacts537 := callerFacts_nfSyn_m537 (Ξ' := Γ_out_0) (Ωr := Ωr) hi_ext
                hγΓ_ext hγX heop hanγ
              have hblk : ∀ {x : String} {u' : Value},
                  (BC.Binder.named x, u') ∈ Ωr.curFrame.bindings →
                  (u'.Endable D Δ Γ_kill ∨ u'.NoHardPendingIn (Env.hctx Γ_kill Ωr) ∨
                    u'.HardCovered D Δ (Env.hctx Γ_kill Ωr)) ∧
                    (∀ {pos : Nat}, Ωr.curFrame.bindings[pos]? = some (.named x, u') →
                      ∀ {Pc : PathElems} {c : Value}, Read u' Pc c → u'.ForgetFreeAlong Pc →
                      (∃ a, BC.LftDead (Env.hctx Γ_kill Ωr) (some a) ∧
                        a ∈ c.hardInitLfts ∧ a ∈ c.ownInitLfts) →
                      (∀ ℓ α₀ α τ_p_0 τ_p w, c ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
                      ReorgEnd.EntryCovered_m380A D Δ Γ_out_0 {γ} Ωr ⟨pos, Pc⟩ ∨
                        ∃ P₁ P₂ d, Pc = P₁ ++ P₂ ∧ Read u' P₁ d ∧
                          ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx Γ_kill Ωr) Α
                            inside d.toBC) ∧
                    (∀ {pos : Nat}, Ωr.curFrame.bindings[pos]? = some (.named x, u') →
                      ∀ {P : PathElems} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
                        {w : Value}, Read u' P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
                      ¬ ReorgEnd.EntryCovered_m380A D Δ Γ_out_0 {γ} Ωr ⟨pos, P⟩ →
                      α₀ ∈ Ωr.hidden → α₀ ∈ Env.prot Γ_out_0 Ωr → α₀ ∉ Env.prot Γ_kill Ωr →
                      ¬ Ωr.InsideFoldedHidingChain ⟨pos, P⟩ α₀ →
                      HasType D Δ ((Env.hctx Γ_kill Ωr).killOpt (some a)) ∅ w τ_p) ∧
                    (∀ {pos : Nat}, Ωr.curFrame.bindings[pos]? = some (.named x, u') →
                      ∀ {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty}
                        {w : Value}, Read u' P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
                      ¬ ReorgEnd.EntryCovered_m380A D Δ Γ_out_0 {γ} Ωr ⟨pos, P⟩ →
                      α₀ ∈ Ωr.hidden → α₀ ∉ Env.prot Γ_kill Ωr →
                      ¬ Ωr.InsideFoldedHidingChain ⟨pos, P⟩ α₀ →
                      HasType D Δ (Env.hctx Γ_kill Ωr) ∅ w τ_p) ∧
                    (∀ {pos : Nat}, Ωr.curFrame.bindings[pos]? = some (.named x, u') →
                      ∀ {P : PathElems} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
                        {w : Value}, Read u' P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
                      ¬ ReorgEnd.EntryCovered_m380A D Δ Γ_out_0 {γ} Ωr ⟨pos, P⟩ →
                      a ∈ Ωr.hidden → a ∈ Env.prot Γ_out_0 Ωr → a ∉ Env.prot Γ_kill Ωr →
                      ¬ Ωr.InsideFoldedHidingChain ⟨pos, P⟩ a →
                      HasType D Δ ((Env.hctx Γ_kill Ωr).killOpt (some a)) ∅ w τ_p) ∧
                    (∀ {pos : Nat}, Ωr.curFrame.bindings[pos]? = some (.named x, u') →
                      u'.MbSynV_m443A (fun a => a ∉ Γ_l_ext.live ∧ a ∉ Ωr.reach Γ_l_ext.live) Ωr ∨
                        ∃ (u_c : Value) (P : PathElems) (v : Value),
                          u_c.MbSynV_m443A (fun a => a ∉ Γ_l_ext.live ∧ a ∉ Ωr.reach Γ_l_ext.live) Ωr ∧
                          Write u_c P v u' ∧ ∀ T, ReorgEnd.EntryCovered_m380A D Δ
                            Γ_out_0 {γ} Ωr ⟨pos, P ++ T⟩) ∧
                    (∀ {pos : Nat}, Ωr.curFrame.bindings[pos]? = some (.named x, u') →
                      Value.SynV_m537 Value.SubjA_m402A
                          (fun a => a ∉ Γ_l_ext.live ∧ a ∉ Ωr.reach Γ_l_ext.live) Ωr u' ∨
                        ∃ (u_c : Value) (P : PathElems) (v : Value),
                          Value.SynV_m537 Value.SubjA_m402A
                            (fun a => a ∉ Γ_l_ext.live ∧ a ∉ Ωr.reach Γ_l_ext.live) Ωr u_c ∧
                          Write u_c P v u' ∧ ∀ T, ReorgEnd.EntryCovered_m380A D Δ
                            Γ_out_0 {γ} Ωr ⟨pos, P ++ T⟩) := by
                    intro x u' hmem
                    have hmemR : (BC.Binder.named x, u') ∈
                        (Env.consAnonList [] Ωr).bindings := by
                      simpa only [Env.consAnonList] using Env.mem_bindings_of_mem_curFrame hmem
                    have hu'V := hir.core.wellFormedAndLive.allLive _ hmemR
                    simp only [Env.consAnonList] at hu'V
                    have hu'B : u'.NoHardPendingIn (Env.hctx Γ_out_0 Ωr) :=
                      Value.AllValidLifetimes.noHardPendingIn (Value.AllValidLifetimes.hctx_iff.mpr
                        (Value.AllValidLifetimes.hctx_iff.mp hu'V))
                    obtain ⟨u, hu, u_m, htu, hcase⟩ := hcaller_c hmem
                    have hmemΩ : (BC.Binder.named x, u') ∈ Ωr.bindings :=
                      Env.mem_bindings_of_mem_curFrame hmem
                    have hu'W := hir.core.wellFormedAndLive.bindingsWf _ hmemR
                    simp only [Env.consAnonList] at hu'W
                    have hXnl' : ∀ x ∈ Ωr.hidden, x ∉ Γ_out_0.live := fun x hx =>
                      hir.hiddenWf.not_live x (by simpa [Env.consAnonList] using hx)
                    have hkill_sub_out : Γ_kill.live ⊆ Γ_out_0.live := fun _ h =>
                      (Finset.mem_filter.mp h).1
                    have hle : BC.Ctx.Le (Env.hctx Γ_out_0 Ωr) (Env.hctx Γ_kill Ωr) :=
                      Env.hctx_le (BC.Ctx.Le.extend_nil_mono (BC.Ctx.Le.killSet_self Γ_out_0 {γ})
                        hXnl' fun x hx hl => hXnl' x hx (hkill_sub_out hl))
                        (fun _ _ h _ => .inl h)
                        (Env.hctx_up_of_sub subset_rfl (fun _ hx => .inl hx)
                          (fun c hc _ hcnh => ⟨hup_kill c hc, hcnh⟩))
                    have hroot_ext := Env.NamedInitRooted.of_fnPtr_operand hi_ext heop
                    have hlive_ext_l₀ : Γ_l_ext.live ⊆ Γ_l₀.live := fun _ h =>
                      Finset.mem_insert_of_mem h
                    /- Every dying lifetime `a ∈ Γ_out_0.live \ Γ_kill.live` is in `{γ} ∪ (Γ_out_0.live \ Γ_l₀.live)`. -/
                    have hdead_cases : ∀ a, BC.LftLive (Env.hctx Γ_out_0 Ωr) a →
                        ¬ BC.LftLive (Env.hctx Γ_kill Ωr) a →
                        a = γ ∨ a ∈ Γ_out_0.live \ Γ_l₀.live := by
                      intro a ha hna
                      rcases (Env.hctx_live_mem_iff _ _ a).1 ha with h | h
                      · have hnk : a ∉ Γ_kill.live := fun hm =>
                          hna ((Env.hctx_live_mem_iff _ _ a).2 (.inl hm))
                        by_cases haγ : a = γ
                        · exact .inl haγ
                        · refine .inr (Finset.mem_sdiff.mpr ⟨h, fun hm => ?_⟩)
                          rcases Finset.mem_insert.mp hm with rfl | hm
                          · exact haγ rfl
                          · exact hnk (h_l_ext_kill hm)
                      · exact absurd ((Env.hctx_live_mem_iff _ _ a).2 (.inr h)) hna
                    /- Using `CallerInitProt` at `Z = Γ_l_ext.live ⊆ Γ_kill.live`, NO visible node
                       outside the write has an own initial lifetime dead in `Env.hctx Γ_kill Ωr`! -/
                    have hown_live : ∀ {Pc : PathElems} {c : Value}, Read u' Pc c →
                        u'.VisibleAlong Pc →
                        (CallerInitProt Γ_l₀ (Ωl 1) Ωr u' ∨
                          ∃ u_c P w, CallerInitProt Γ_l₀ (Ωl 1) Ωr u_c ∧ Write u_c P w u' ∧
                            ¬ P <+: Pc) →
                        ∀ a ∈ c.ownInitLfts, BC.LftLive (Env.hctx Γ_kill Ωr) a := by
                      intro Pc c hr hvis hcase' a hm
                      have ha_in : ∀ w, CallerInitProt Γ_l₀ (Ωl 1) Ωr w → a ∈ w.initLfts →
                          BC.LftLive (Env.hctx Γ_kill Ωr) a := by
                        intro w hw hain
                        rcases Finset.mem_union.mp (hw Γ_l_ext.live hlive_ext_l₀ hroot_ext hain) with hz | hr'
                        · exact (Env.hctx_live_mem_iff _ _ a).2 (.inl (h_l_ext_kill hz))
                        · exact (Env.hctx_live_mem_iff _ _ a).2
                            (.inr (List.mem_toFinset.mp (Env.reach_subset_hidden Ωr _ hr')))
                      rcases hcase' with hi' | ⟨u_c, P, w, hi', hwr, hn⟩
                      · exact ha_in u' hi'
                          (Read.initLfts_subset hr hvis (Value.ownInitLfts_subset_initLfts c hm))
                      · have hvis_c : u_c.VisibleAlong Pc :=
                          (hwr.visibleAlong_iff Pc fun e S h => hn ⟨e :: S, h.symm⟩).mp hvis
                        apply ha_in u_c hi'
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
                    have hvisLive : ∀ {Pc : PathElems} {c : Value}, Read u' Pc c →
                        u'.VisibleAlong Pc →
                        (CallerInitProt Γ_l₀ (Ωl 1) Ωr u' ∨
                          ∃ u_c P w, CallerInitProt Γ_l₀ (Ωl 1) Ωr u_c ∧ Write u_c P w u' ∧
                            ¬ P <+: Pc) →
                        c.HardHeadLive (Env.hctx Γ_kill Ωr) := by
                      intro Pc c hr hvis hcase'
                      have hl_own := hown_live hr hvis hcase'
                      obtain ⟨Αc, hwc⟩ := hu'W.read hr hD
                      cases c with
                      | mutLoan => exact hl_own _ (by simp [Value.ownInitLfts])
                      | mutBorrow => exact hl_own _ (by simp [Value.ownInitLfts])
                      | resLoan =>
                          exact ⟨fun _ => hl_own _ (by simp [Value.ownInitLfts]),
                            hl_own _ (by simp [Value.ownInitLfts])⟩
                      | resBorrow _ _ α₀ _ _ _ _ _ _ _ =>
                          have hα₀ := hl_own α₀ (by simp [Value.ownInitLfts])
                          exact ⟨hα₀, (hle.lftLe hwc.2.2.1).live hα₀⟩
                      | cyclicResLoan => exact hl_own _ (by simp [Value.ownInitLfts])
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
                    have havγ : ∀ a ∈ ({γ} : Finset Lifetime), (Ωl 1).AvoidsHard a := by
                      intro a ha
                      obtain rfl := Finset.mem_singleton.mp ha
                      have hΩ : Ω.AvoidsHard a := by
                        intro b hb
                        have hv := hi_ext.core.wellFormedAndLive.allLive b
                          (by simpa only [Env.consAnonList] using hb)
                        simp only [Env.consAnonList] at hv
                        refine Value.AvoidsHard.of_noHardPendingIn
                          (Value.AllValidLifetimes.noHardPendingIn
                            (Value.AllValidLifetimes.hctx_iff.mp hv)) fun hl => ?_
                        rcases (BC.LftCtx.extend_nil_live Γ_l_ext Ω.hidden a).1 hl with h | h
                        · exact hγΓ_ext h
                        · exact hγX h
                      exact (EvalOp.avoidsHard heop hΩ).2
                    have havVγ : ∀ a ∈ ({γ} : Finset Lifetime), (Ωl 1).AvoidsViewB a := by
                      intro a ha
                      obtain rfl := Finset.mem_singleton.mp ha
                      refine (EvalOp.avoidsView heop (Env.AvoidsViewB.of_allValid
                        (Ξ := Γ_l_ext.extend Ω.hidden []) (fun b hb => ?_) fun hl => ?_)).2
                      · have hv := hi_ext.core.wellFormedAndLive.allLive b
                          (by simpa only [Env.consAnonList] using hb)
                        simp only [Env.consAnonList] at hv
                        exact Value.AllValidLifetimes.hctx_iff.mp hv
                      · rcases (BC.LftCtx.extend_nil_live Γ_l_ext Ω.hidden a).1 hl with h | h
                        · exact hγΓ_ext h
                        · exact hγX h
                    have hfrγ : ∀ a ∈ ({γ} : Finset Lifetime), Env.FreshAtCall_m304A a (Ωl 1) := by
                      intro a ha
                      refine ⟨havγ a ha, havVγ a ha, ?_⟩
                      obtain rfl := Finset.mem_singleton.mp ha
                      refine EvalOp.avoidsHdr_m304A heop (Env.AvoidsHdr_m304A.of_allValid
                        (Ξ := Γ_l_ext.extend Ω.hidden []) (fun b hb => ?_) fun hl => ?_)
                      · have hv := hi_ext.core.wellFormedAndLive.allLive b
                          (by simpa only [Env.consAnonList] using hb)
                        simp only [Env.consAnonList] at hv
                        exact Value.AllValidLifetimes.hctx_iff.mp hv
                      · rcases (BC.LftCtx.extend_nil_live Γ_l_ext Ω.hidden a).1 hl with h | h
                        · exact hγΓ_ext h
                        · exact hγX h
                    have hγF : ({γ} : Finset Lifetime) ⊆ Γ_l₀.live :=
                      Finset.singleton_subset_iff.mpr hγlive_l₀
                    have hγZ : Disjoint ({γ} : Finset Lifetime) Γ_l₀.frozen :=
                      Finset.disjoint_singleton_left.mpr fun h =>
                        hγΓ_ext (Finset.mem_union_left _ (Γ_l.frozenLive h))
                    /- Combined `FreshCovered` on `{γ} ∪ (Γ_out_0.live \ Γ_l₀.live)` from
                       `CallerFreshFacts {γ}` + `CallerElimFacts.1`! -/
                    have hfc_union : ∀ w, CallerFacts D Δ Γ_l₀ (Ωl 1) Γ_out_0 Ωr w →
                        w.FreshCovered D Δ (Env.hctx Γ_out_0 Ωr)
                          ({γ} ∪ (Γ_out_0.live \ Γ_l₀.live)) := by
                      intro w hw
                      have h1 := hw.1 {γ} hγF hγZ hfrγ
                      have h2 := hw.2.2.2.2.2.2.2.1
                      refine ⟨fun Q₀ e R y c ℓ α₀ α τ_p_0 τ_p v hQv hy hct hyc hr hU => ?_,
                        fun Q₀ e R y c u₀ hQv hy hct hyc hr hff hnmb ⟨a, ha_h, ha_U⟩ => ?_⟩
                      · rcases Finset.mem_union.mp hU with h | h
                        · exact h1.1 Q₀ e R y c ℓ α₀ α τ_p_0 τ_p v hQv hy hct hyc hr h
                        · exact h2.1 Q₀ e R y c ℓ α₀ α τ_p_0 τ_p v hQv hy hct hyc hr h
                      · rcases Finset.mem_union.mp ha_U with h | h
                        · exact h1.2 Q₀ e R y c u₀ hQv hy hct hyc hr hff hnmb ⟨a, ha_h, h⟩
                        · exact h2.2 Q₀ e R y c u₀ hQv hy hct hyc hr hff hnmb ⟨a, ha_h, h⟩
                    have hres : ∀ {Pc Q₀ R : PathElems} {e : PathElem} {y d c : Value},
                        Pc = Q₀ ++ e :: R → u'.VisibleAlong Q₀ → Read u' Q₀ y →
                        y.IsContentContainer → y.childAt e = some d → Read d R c →
                        u'.ForgetFreeAlong Pc →
                        ¬ c.HardHeadLive (Env.hctx Γ_kill Ωr) →
                        c.HardHeadLive (Env.hctx Γ_out_0 Ωr) →
                        (∀ P₁ P₂ d', Pc = P₁ ++ P₂ → P₂ ≠ [] → Read u' P₁ d' →
                          ¬ ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx Γ_kill Ωr) Α
                            inside d'.toBC) →
                        (u'.FreshCovered D Δ (Env.hctx Γ_out_0 Ωr)
                            ({γ} ∪ (Γ_out_0.live \ Γ_l₀.live)) ∨
                          ∃ u_c P w, u_c.FreshCovered D Δ (Env.hctx Γ_out_0 Ωr)
                            ({γ} ∪ (Γ_out_0.live \ Γ_l₀.live)) ∧ u_c.VisibleAlong P ∧
                            Write u_c P w u' ∧ ¬ P <+: Pc) →
                        c.HardCovered D Δ (Env.hctx Γ_kill Ωr) ∨
                          c.KillHead D Δ (Env.hctx Γ_kill Ωr) := by
                      intro Pc Q₀ R e y d c hPc hQv hy hct hyd hdR hfree hh hh' hnf hfc
                      subst hPc
                      set F_all : Finset Lifetime := {γ} ∪ (Γ_out_0.live \ Γ_l₀.live)
                      obtain ⟨hK, hC⟩ : (∀ ℓ α₀ α τ_p_0 τ_p w,
                            Read d R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → α₀ ∈ F_all →
                            HasType D Δ ((Env.hctx Γ_out_0 Ωr).killOpt (some α₀)) ∅ w τ_p) ∧
                          (∀ u, Read d R u → u'.ForgetFreeAlong (Q₀ ++ e :: R) →
                            (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
                            (∃ a ∈ u.hardInitLfts, a ∈ F_all) →
                            ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read d R₁ w ∧ ∃ Α inside,
                              BC.Forgettable D Δ.toBC (Env.hctx Γ_out_0 Ωr) Α inside w.toBC) := by
                        rcases hfc with hfc | ⟨u_c, P, w, hfc, hvisP, hwr, hn⟩
                        · exact ⟨fun ℓ α₀ α τ_p_0 τ_p w hr hF =>
                            hfc.1 Q₀ e R y d ℓ α₀ α τ_p_0 τ_p w hQv hy hct hyd hr hF,
                            fun u hu hfr hmb hob => hfc.2 Q₀ e R y d u hQv hy hct hyd hu hfr hmb hob⟩
                        · exact hfc.write_beside hvisP hwr hQv hy hct hyd hn
                      by_cases hmb : ∃ ℓ α₀ α τ_p_0 τ_p w, c = .mutBorrow ℓ α₀ α τ_p_0 τ_p w
                      · obtain ⟨ℓ, α₀, α, τ_p_0, τ_p, w, rfl⟩ := hmb
                        have hα_in : α₀ ∈ F_all := by
                          rcases hdead_cases α₀ hh' hh with rfl | hmem_el
                          · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
                          · exact Finset.mem_union_right _ hmem_el
                        exact .inr ⟨ℓ, α₀, α, τ_p_0, τ_p, w, rfl,
                          HasType.mono (hle.kill (some α₀))
                            (hK ℓ α₀ α τ_p_0 τ_p w hdR hα_in)⟩
                      simp only [not_exists] at hmb
                      have hdead_ex : ∃ a ∈ c.hardInitLfts, a ∈ F_all := by
                        by_contra hno_dead
                        push Not at hno_dead
                        apply hh
                        have hl_of : ∀ a ∈ c.hardInitLfts, BC.LftLive (Env.hctx Γ_out_0 Ωr) a →
                            BC.LftLive (Env.hctx Γ_kill Ωr) a := fun a ha hlo => by
                          by_contra hnk
                          rcases hdead_cases a hlo hnk with rfl | hmem_el
                          · exact hno_dead _ ha (Finset.mem_union_left _ (Finset.mem_singleton_self _))
                          · exact hno_dead _ ha (Finset.mem_union_right _ hmem_el)
                        cases c with
                        | mutLoan => exact hl_of _ (by simp [Value.hardInitLfts]) hh'
                        | mutBorrow => exact absurd rfl (hmb _ _ _ _ _ _)
                        | resLoan res =>
                            refine ⟨fun hr' => hl_of _ ?_ (hh'.1 hr'),
                              hl_of _ (by cases res with | false | true => simp [Value.hardInitLfts]) hh'.2⟩
                            subst hr'; simp [Value.hardInitLfts]
                        | resBorrow =>
                            exact ⟨hl_of _ (by simp [Value.hardInitLfts]) hh'.1,
                              hl_of _ (by simp [Value.hardInitLfts]) hh'.2⟩
                        | cyclicResLoan => exact hl_of _ (by simp [Value.hardInitLfts]) hh'
                        | cyclicResBorrow => exact hl_of _ (by simp [Value.hardInitLfts]) hh'
                        | lit | var | tuple | variants | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
                        | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
                        | deadShrBorrow | activatedResLoan | activatedResBorrow | box | adt | bot
                        | fnPtr | ifThenElse => trivial
                      obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf'⟩ :=
                        hC c hdR hfree hmb hdead_ex
                      have hf'' := hf'.mono hle
                      by_cases hR₂ : R₂ = []
                      · subst hR₂
                        rw [List.append_nil] at hR
                        subst hR
                        obtain rfl := Read.det hw hdR
                        exact .inl (.forgettable hf'')
                      · exact absurd ⟨Α, inside, hf''⟩ (hnf (Q₀ ++ e :: R₁) R₂ w
                          (by rw [hR]; simp) hR₂ (hy.append (Read.cons_iff.mpr ⟨d, hyd, hw⟩)))
                    have hnode : ∀ {Pc : PathElems} {c : Value}, Read u' Pc c →
                        u'.ForgetFreeAlong Pc →
                        (CallerInitProt Γ_l₀ (Ωl 1) Ωr u' ∨
                          ∃ u_c P w, CallerInitProt Γ_l₀ (Ωl 1) Ωr u_c ∧ Write u_c P w u' ∧
                            ¬ P <+: Pc) →
                        (u'.FreshCovered D Δ (Env.hctx Γ_out_0 Ωr)
                            ({γ} ∪ (Γ_out_0.live \ Γ_l₀.live)) ∨
                          ∃ u_c P w, u_c.FreshCovered D Δ (Env.hctx Γ_out_0 Ωr)
                            ({γ} ∪ (Γ_out_0.live \ Γ_l₀.live)) ∧ u_c.VisibleAlong P ∧
                            Write u_c P w u' ∧ ¬ P <+: Pc) →
                        (∀ P₁ P₂ d', Pc = P₁ ++ P₂ → P₂ ≠ [] → Read u' P₁ d' →
                          ¬ ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx Γ_kill Ωr) Α
                            inside d'.toBC) →
                        c.HardHeadLive (Env.hctx Γ_kill Ωr) ∨
                          c.HardCovered D Δ (Env.hctx Γ_kill Ωr) ∨
                            c.KillHead D Δ (Env.hctx Γ_kill Ωr) := by
                      intro Pc c hr hfree hcase' hfc hnf
                      by_cases hh : c.HardHeadLive (Env.hctx Γ_kill Ωr)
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
                            (.inl (h_l_ext_kill (Finset.mem_union_left _ (Γ_l.frozenLive (hf ha)))))) hh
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
                    have hdead_in_Fall : ∀ {Pc : PathElems} {c : Value} {a : Lifetime},
                        Read u' Pc c →
                        BC.LftDead (Env.hctx Γ_kill Ωr) (some a) →
                        a ∈ c.hardInitLfts → a ∈ ({γ} ∪ (Γ_out_0.live \ Γ_l₀.live) : Finset Lifetime) := by
                      intro Pc c a hr hda hah
                      have hla := (hu'B.read hr).hardInit_live_m391A hah
                      rcases hdead_cases a hla (BC.LftDead.not_live hda) with rfl | hmem_el
                      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
                      · exact Finset.mem_union_right _ hmem_el
                    have hnew : ∀ {Pc : PathElems} {c : Value} {a : Lifetime}, Read u' Pc c →
                        u'.ForgetFreeAlong Pc →
                        (CallerInitProt Γ_l₀ (Ωl 1) Ωr u' ∨
                          ∃ u_c P w, CallerInitProt Γ_l₀ (Ωl 1) Ωr u_c ∧ Write u_c P w u' ∧
                            ¬ P <+: Pc) →
                        (u'.FreshCovered D Δ (Env.hctx Γ_out_0 Ωr)
                            ({γ} ∪ (Γ_out_0.live \ Γ_l₀.live)) ∨
                          ∃ u_c P w, u_c.FreshCovered D Δ (Env.hctx Γ_out_0 Ωr)
                            ({γ} ∪ (Γ_out_0.live \ Γ_l₀.live)) ∧ u_c.VisibleAlong P ∧
                            Write u_c P w u' ∧ ¬ P <+: Pc) →
                        BC.LftDead (Env.hctx Γ_kill Ωr) (some a) →
                        a ∈ c.hardInitLfts → a ∈ c.ownInitLfts →
                        (∀ ℓ α₀ α τ_p_0 τ_p w, c ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
                        ∃ P₁ P₂ d, Pc = P₁ ++ P₂ ∧ Read u' P₁ d ∧
                          ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx Γ_kill Ωr) Α inside d.toBC := by
                      intro Pc c a hr hfree hcase' hfc hda hah hao hnmb
                      rcases Read.visibleAlong_cover' hr with hvis |
                          ⟨Q₀, e, R, y, d, rfl, hQv, hy, hyd, hyv, hdR⟩
                      · exact absurd (hown_live hr hvis hcase' a hao) (BC.LftDead.not_live hda)
                      have hfe := Value.ForgetFreeAlong.forgetSourceAt_none hfree hy
                      rcases Value.visibleBlocked_cases hyd hyv with ⟨name, rfl⟩ | htc |
                          ⟨α₀, α, τ_f, τs, rfl⟩ | ⟨ℓ, α₀, α, τ_p, vis, β₀, β, τ_f, τs, rfl⟩ |
                          ⟨vis, ℓ, Α_c, β₀, β, τ_f, τs, rfl⟩ | ⟨τ, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
                          ⟨_, _, _, rfl⟩
                      · exfalso
                        exact BC.LftDead.not_live hda ((Env.hctx_live_mem_iff _ _ a).2
                          (.inl (h_l_ext_kill (Finset.mem_union_left _
                            (Γ_l.frozenLive (hf (((hvarsR _ hmemΩ hy).read hdR).hardInit_m391A hah)))))))
                      · have hct := Value.IsTypedContainer.isContentContainer_of_blocked htc hyd hyv
                          (hu'W.read hy)
                        set F_all : Finset Lifetime := {γ} ∪ (Γ_out_0.live \ Γ_l₀.live)
                        obtain ⟨-, hC⟩ : (∀ ℓ α₀ α τ_p_0 τ_p w,
                              Read d R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → α₀ ∈ F_all →
                              HasType D Δ ((Env.hctx Γ_out_0 Ωr).killOpt (some α₀)) ∅ w τ_p) ∧
                            (∀ u, Read d R u → u'.ForgetFreeAlong (Q₀ ++ e :: R) →
                              (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
                              (∃ a ∈ u.hardInitLfts, a ∈ F_all) →
                              ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read d R₁ w ∧ ∃ Α inside,
                                BC.Forgettable D Δ.toBC (Env.hctx Γ_out_0 Ωr) Α inside w.toBC) := by
                          rcases hfc with hfc | ⟨u_c, P, w, hfc, hvisP, hwr, hn⟩
                          · exact ⟨fun ℓ α₀ α τ_p_0 τ_p w hr hF =>
                              hfc.1 Q₀ e R y d ℓ α₀ α τ_p_0 τ_p w hQv hy hct hyd hr hF,
                              fun u hu hfr hmb hob =>
                                hfc.2 Q₀ e R y d u hQv hy hct hyd hu hfr hmb hob⟩
                          · exact hfc.write_beside hvisP hwr hQv hy hct hyd hn
                        obtain ⟨R₁, R₂, w', hR, hw', Α, inside, hf'⟩ :=
                          hC c hdR hfree hnmb ⟨a, hah, hdead_in_Fall hr hda hah⟩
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
                    have hwfR : Env.WellFormed D Δ Γ_out_0 Ωr false := by
                      simpa only [Env.consAnonList_nil] using hir.core.wellFormedAndLive.toWellFormed
                    have hhwR : Env.HiddenWf Γ_out_0 Ωr := by
                      simpa [Env.consAnonList] using hir.hiddenWf
                    have hfvhR : Env.FksViewHidUnprot_m112D D Δ Γ_out_0 Ωr := by
                      simpa [Env.consAnonList] using hir.fksViewHidUnprot
                    have hval' := Value.AllValidLifetimes.hctx_iff.mp hu'V
                    have hfz_out : Γ₀.frozen ⊆ Γ_out_0.live := fun a ha =>
                      hkill_sub_out (h_l_ext_kill (Finset.mem_union_left _ (Γ_l.frozenLive (hf ha))))
                    /- Combined container view KS from `CallerViewKS_m395A {γ}` + `CallerElimFacts.2`! -/
                    have hvks_union : ∀ w, CallerFacts D Δ Γ_l₀ (Ωl 1) Γ_out_0 Ωr w →
                        w.ContainerViewKS_m395A D Δ (Env.hctx Γ_out_0 Ωr)
                          (fun α₀ a => a ∈ ({γ} : Finset Lifetime) ∨ a ∈ Ωr.reach {γ} ∨
                            a ∈ Γ_out_0.live \ Γ_l₀.live ∨
                            (a ∈ Ωr.hidden ∧ a ∈ Env.prot Γ_out_0 Ωr ∧
                              a ∉ Ωr.reach Γ_l₀.live ∧ a ≠ α₀)) := by
                      intro w hw Q₀ e R y c ℓ α₀ a τ_p_0 τ_p v hQv hy hct hyc hr hP
                      rcases hP with h | h | h | h
                      · exact (hw.2.2.2.1 {γ} hγF hγZ hfrγ hanγ) Q₀ e R y c ℓ α₀ a τ_p_0 τ_p v
                          hQv hy hct hyc hr (.inl h)
                      · exact (hw.2.2.2.1 {γ} hγF hγZ hfrγ hanγ) Q₀ e R y c ℓ α₀ a τ_p_0 τ_p v
                          hQv hy hct hyc hr (.inr h)
                      · exact hw.2.2.2.2.2.2.2.2.1 Q₀ e R y c ℓ α₀ a τ_p_0 τ_p v
                          hQv hy hct hyc hr (.inl h)
                      · exact hw.2.2.2.2.2.2.2.2.1 Q₀ e R y c ℓ α₀ a τ_p_0 τ_p v
                          hQv hy hct hyc hr (.inr h)
                    rcases hcase with ⟨hv, hPb⟩ | ⟨u_c, P, w, hv, hPb, hPv, hvisP, hwr⟩
                    · refine ⟨Or.inr (Or.inr (Value.HardCovered.of_nodes none
                        (fun _ _ h => by cases h) fun Pc c hr hfree _ hnf =>
                          hnode hr hfree (.inl hPb.2.1) (.inl (hfc_union u' hPb)) hnf)), ?_,
                        fun {_} hget => g19SomeView_m395A h_l_ext_kill hup_kill hwfR hhwR hfvhR hle
                          hVHP hget hval' (fun hrv => hvarsR _ hmemΩ hrv) hfz_out
                          (fun hQv hy hct hyd _ ℓ α₀ a τ_p_0 τ_p w' hdR hP =>
                            hvks_union u' hPb _ _ _ _ _ ℓ α₀ a τ_p_0 τ_p w' hQv hy hct hyd hdR hP)
                          (fun hQv hy hct hyd _ ℓ α₀ τ_p_0 τ_p w' hdR hnh hh hp hnf =>
                            hPb.2.2.2.2.2.2.2.2.2 _ _ _ _ _ ℓ α₀ τ_p_0 τ_p w' hQv hy hct hyd hdR
                              hnh hh hp hnf),
                        fun {_} hget => g19NoneView_m401 h_l_ext_kill hwfR hhwR hle hVHP hget
                          (fun hrv => hvarsR _ hmemΩ hrv) hfz_out
                          (fun hQv hy hct hyd _ ℓ α₀ τ_p_0 τ_p w' hdR hnh hh =>
                            (hPb.2.2.2.2.1 {γ} hanγ) _ _ _ _ _ ℓ α₀ τ_p_0 τ_p w' hQv hy hct hyd hdR
                              hnh hh),
                        fun {_} hget => g19ViewEntry_m395A h_l_ext_kill hwfR hhwR hle hget
                          (fun hrv => hvarsR _ hmemΩ hrv) hfz_out
                          (fun hQv hy hct hyd _ ℓ α₀ a τ_p_0 τ_p w' hdR hP =>
                            hvks_union u' hPb _ _ _ _ _ ℓ α₀ a τ_p_0 τ_p w' hQv hy hct hyd hdR hP)
                          (fun hQv hy hct hyd _ ℓ α₀ τ_p_0 τ_p w' hdR hnh hh hp hnf =>
                            hPb.2.2.2.2.2.2.2.2.2 _ _ _ _ _ ℓ α₀ τ_p_0 τ_p w' hQv hy hct hyd hdR
                              hnh hh hp hnf),
                        fun {_} _ => .inl (hfacts447 u' hPb),
                        fun {_} _ => .inl (hfacts537 u' hPb)⟩
                      intro pos _ Pc c hr hfree ⟨a, hda, hah, hao⟩ hnmb
                      exact .inr (hnew hr hfree (.inl hPb.2.1) (.inl (hfc_union u' hPb)) hda hah hao
                        hnmb)
                    · have hwsrc : ∃ T : BC.Ty, BC.Subtype D Δ.toBC (Env.hctx Γ_kill Ωr) ∅ w.toBC T ∧
                          T.Endable D Δ.toBC (Env.hctx Γ_kill Ωr) ∧
                          T.ValidLifetimes (Env.hctx Γ_kill Ωr) ∧
                          T.ValidLifetimes Γ_out_0 ∧ T.LiveLifetimes (Env.hctx Γ_kill Ωr) ∧
                          T.WellFormed D Δ.toBC := by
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
                        have hsubΓ_ext : BC.Subtype D Δ.toBC Γ_bc_ext ∅ w.toBC
                            (τ_out.substSymbolicIds χ) := by
                          have h := BC.Subtype.mono
                            (BC.Ctx.Le.killSet_self Γ_bc₀ {γ}) hsubχ
                          rwa [BC.LftCtx.killSet_freshBelow hγ_bc_ext] at h
                        have hw_val_bc₀ : w.toBC.ValidLifetimes Γ_bc₀ := by
                          rw [BC.Ty.allValidLifetimes_iff_lifetimes]
                          intro a hm
                          rw [← value_lifetimes_substSymbols ν, heq] at hm
                          rcases BC.Ty.mem_substDecl_lifetimes _ hm with h | ⟨τ, hτ, hmτ⟩
                          · obtain ⟨α, hα, hαx⟩ := List.mem_map.mp h
                            cases hαx
                            exact hlγ a hα
                          · rw [hinst_bc₀] at hτ
                            obtain ⟨τ₀, -, rfl⟩ := List.mem_map.mp hτ
                            rcases BC.lifetimes_replaceDead hmτ with h | ⟨-, hnd⟩
                            · subst h
                              exact Finset.mem_insert_self _ _
                            · exact by_contra fun hn => hnd (BC.LftDead.dead rfl hn)
                        have hw_val_kill : ∀ z ∈ Γ_kill.live \ Γ_bc_ext.live,
                            z ∉ w.toBC.lifetimes := by
                          intro z hz hm
                          have hz_bc₀ := BC.Ty.lifetimes_allLive hw_val_bc₀ z hm
                          rcases Finset.mem_insert.mp hz_bc₀ with hzγ | hz_ext
                          · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
                              ⟨γ, Finset.mem_singleton_self _, hzγ ▸ .reflOld rfl⟩
                          · exact (Finset.mem_sdiff.mp hz).2 hz_ext
                        obtain ⟨⟨Xw, Ωw, -, hwW, -⟩, -⟩ := hPv
                        have hwL := (hwW.weak hD).toBCWF.toL
                        have hcw := (hwW.weak hD).toBC_closed
                        have hsub_kill : BC.Subtype D Δ.toBC Γ_kill ∅ w.toBC
                            (τ_out.substSymbolicIds χ) :=
                          h_cons_kill_ext.subtype_forward hD hwL hcw
                            (hcwf.2.substSymbolicIds χ).toL (hcwf.2.substSymbolicIds χ).closed
                            hsubΓ_ext hw_val_kill
                            (fun z hz hm => (Finset.mem_sdiff.mp hz).2
                              (BC.Ty.lifetimes_allLive hlT.allValid z hm))
                            (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)
                        have hfree : ∀ x ∈ Ωr.hidden, x ∉ w.toBC.lifetimes := fun x hx hm =>
                          hXnl' x hx (hcons_r.live_sub (BC.Ty.lifetimes_allLive hw_val_bc₀ x hm))
                        have hTfree : ∀ x ∈ Ωr.hidden, x ∉ (τ_out.substSymbolicIds χ).lifetimes :=
                          fun x hx hm => hXnl' x hx (hkill_sub_out (h_bc_ext_kill
                            (BC.Ty.lifetimes_allLive hlT.allValid x hm)))
                        have hlTX : (τ_out.substSymbolicIds χ).LiveLifetimes
                            (Env.hctx Γ_kill Ωr) :=
                          hlT.mono fun _ h => (Env.hctx_live_mem_iff _ _ _).2 (.inl (h_bc_ext_kill h))
                        exact ⟨_, BC.Subtype.hctx_of_not_mem hD hfree hTfree hwL hcw
                            ((hsub_kill.closed_iff hD).mp hcw) hsub_kill,
                          BC.Ty.LiveLifetimes.endable _ (hcwf.2.substSymbolicIds χ) hlTX,
                          hlTX.allValid,
                          (hlT.mono fun _ h => hkill_sub_out (h_bc_ext_kill h)).allValid, hlTX,
                          hcwf.2.substSymbolicIds χ⟩
                      have hwcov : w.HardCovered D Δ (Env.hctx Γ_kill Ωr) :=
                        let ⟨_, h₁, h₂, h₃, _⟩ := hwsrc
                        .source h₁ h₂ h₃
                      have hcovP : ∀ {pos : Nat}, Ωr.curFrame.bindings[pos]? = some (.named x, u') →
                          ∀ T, ReorgEnd.EntryCovered_m380A D Δ Γ_out_0 {γ} Ωr ⟨pos, P ++ T⟩ := by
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
                        have hK : (Env.hctx Γ_out_0 Ωr).kill
                            (({γ} : Finset Lifetime).filter (· ∉ Ωr.hidden)) = Env.hctx Γ_kill Ωr :=
                          Env.hctx_killSet_filter hXnl' h_no_out
                            (by simpa only [Env.consAnonList_nil] using hir.upWf) hup_kill
                        refine ⟨P, T, rfl, ⟨fun Q₁ e Q₂ hQ => ?_, w, .base hl hwr.readback, .inl
                          ⟨∅, Tw, by rw [hK]; exact hsubw, by rw [hK]; exact hendw, hvalw⟩⟩,
                          u', w, Tw, hl, hvisP', hwr.readback, hsubw, hliveW, hwfW⟩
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
                          (.inr ⟨u_c, P, w, hPb.2.1, hwr, hnP⟩)
                        exact ⟨n, .base hl hn, Value.coverNode_of_visible_m380A hvc hhh⟩
                      refine ⟨Or.inr (Or.inr (Value.HardCovered.of_nodes (some P)
                        (fun T c hT hr => ?_) fun Pc c hr hfree hn hnf =>
                          hnode hr hfree (.inr ⟨u_c, P, w, hPb.2.1, hwr, hn P rfl⟩)
                            (.inr ⟨u_c, P, w, hfc_union u_c hPb, hvisP, hwr, hn P rfl⟩) hnf)),
                        ?_,
                        fun {_} hget => g19SomeView_m395A h_l_ext_kill hup_kill hwfR hhwR hfvhR hle
                          hVHP hget hval' (fun hrv => hvarsR _ hmemΩ hrv) hfz_out
                          (fun {Q₀ e R y d} hQv hy hct hyd hnce ℓ α₀ a τ_p_0 τ_p w' hdR hP => by
                            by_cases hPw : P <+: Q₀ ++ e :: R
                            · obtain ⟨T, hT⟩ := hPw
                              rw [← hT] at hnce
                              exact absurd (hcovP hget T) hnce
                            · exact (hvks_union u_c hPb).write_beside hvisP hwr hQv hy hct hyd hPw
                                ℓ α₀ a τ_p_0 τ_p w' hdR hP)
                          (fun {Q₀ e R y d} hQv hy hct hyd hnce ℓ α₀ τ_p_0 τ_p w' hdR hnh hh hp hnf => by
                            by_cases hPw : P <+: Q₀ ++ e :: R
                            · obtain ⟨T, hT⟩ := hPw
                              rw [← hT] at hnce
                              exact absurd (hcovP hget T) hnce
                            · exact hPb.2.2.2.2.2.2.2.2.2.write_beside hvisP hwr hQv hy hct hyd hPw
                                ℓ α₀ τ_p_0 τ_p w' hdR hnh hh hp hnf),
                        fun {_} hget => g19NoneView_m401 h_l_ext_kill hwfR hhwR hle hVHP hget
                          (fun hrv => hvarsR _ hmemΩ hrv) hfz_out
                          (fun {Q₀ e R y d} hQv hy hct hyd hnce ℓ α₀ τ_p_0 τ_p w' hdR hnh hh => by
                            by_cases hPw : P <+: Q₀ ++ e :: R
                            · obtain ⟨T, hT⟩ := hPw
                              rw [← hT] at hnce
                              exact absurd (hcovP hget T) hnce
                            · exact (hPb.2.2.2.2.1 {γ} hanγ).write_beside hvisP hwr hQv hy hct hyd
                                hPw ℓ α₀ τ_p_0 τ_p w' hdR hnh hh),
                        fun {_} hget => g19ViewEntry_m395A h_l_ext_kill hwfR hhwR hle hget
                          (fun hrv => hvarsR _ hmemΩ hrv) hfz_out
                          (fun {Q₀ e R y d} hQv hy hct hyd hnce ℓ α₀ a τ_p_0 τ_p w' hdR hP => by
                            by_cases hPw : P <+: Q₀ ++ e :: R
                            · obtain ⟨T, hT⟩ := hPw
                              rw [← hT] at hnce
                              exact absurd (hcovP hget T) hnce
                            · exact (hvks_union u_c hPb).write_beside hvisP hwr hQv hy hct hyd hPw
                                ℓ α₀ a τ_p_0 τ_p w' hdR hP)
                          (fun {Q₀ e R y d} hQv hy hct hyd hnce ℓ α₀ τ_p_0 τ_p w' hdR hnh hh hp hnf => by
                            by_cases hPw : P <+: Q₀ ++ e :: R
                            · obtain ⟨T, hT⟩ := hPw
                              rw [← hT] at hnce
                              exact absurd (hcovP hget T) hnce
                            · exact hPb.2.2.2.2.2.2.2.2.2.write_beside hvisP hwr hQv hy hct hyd hPw
                                ℓ α₀ τ_p_0 τ_p w' hdR hnh hh hp hnf),
                        fun {_} hget => .inr ⟨u_c, P, w, hfacts447 u_c hPb, hwr, hcovP hget⟩,
                        fun {_} hget => .inr ⟨u_c, P, w, hfacts537 u_c hPb, hwr, hcovP hget⟩⟩
                      · cases hT
                        obtain rfl := Read.det hr hwr.readback
                        exact hwcov
                      intro pos hget Pc c hr hfree ⟨a, hda, hah, hao⟩ hnmb
                      by_cases hP : P <+: Pc
                      · left
                        obtain ⟨T, rfl⟩ := hP
                        exact hcovP hget T
                      · exact .inr (hnew hr hfree (.inr ⟨u_c, P, w, hPb.2.1, hwr, hP⟩)
                          (.inr ⟨u_c, P, w, hfc_union u_c hPb, hvisP, hwr, hP⟩) hda hah hao hnmb)
              have hccR : Ωr.ClosedCycles := by
                simpa only [Env.consAnonList_nil] using hir.closedCycles
              have hsomeR : ∀ a, ReorgEnd.G19EntryAt_m395A D Δ Γ_out_0 {γ} Ωr (some a) := by
                rintro a π ℓ α₀ τ_p_0 τ_p w hr hlt ⟨x, r, hget, -⟩ hnce hh hp hnp hifc
                have hgetR : Ωr.bindings[π.pos]? = some (.named x, r) := by
                  rw [← Env.curFrame_bindings_getElem? hlt]
                  exact hget
                obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
                rw [hgetR] at hb
                cases hb
                exact (hblk (List.mem_of_getElem? hget)).2.2.1 hget hrd hnce hh hp hnp hifc
              have hnoneR : ReorgEnd.G19EntryAt_m395A D Δ Γ_out_0 {γ} Ωr none := by
                rintro π ℓ α₀ τ_p_0 τ_p w hr hlt ⟨x, r, hget, -⟩ hnce hh - hnp hifc
                have hgetR : Ωr.bindings[π.pos]? = some (.named x, r) := by
                  rw [← Env.curFrame_bindings_getElem? hlt]
                  exact hget
                obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
                rw [hgetR] at hb
                cases hb
                exact (hblk (List.mem_of_getElem? hget)).2.2.2.1 hget hrd hnce hh hnp hifc
              have hviewR : ReorgEnd.G19ViewEntry D Δ Γ_out_0 {γ} Ωr := by
                rintro π ℓ α₀ a τ_p_0 τ_p w hr hlt ⟨x, r, hget, -⟩ hnce ha hp hnp hifc
                have hgetR : Ωr.bindings[π.pos]? = some (.named x, r) := by
                  rw [← Env.curFrame_bindings_getElem? hlt]
                  exact hget
                obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
                rw [hgetR] at hb
                cases hb
                exact (hblk (List.mem_of_getElem? hget)).2.2.2.2.1 hget hrd hnce ha hp hnp hifc
              obtain ⟨Ω_fin, hpost, hifin, ⟨η, hηagree, himgfin⟩, hframefin, hvarsfin, hkfin,
                hkfinN, hkfinR, hkfinS, hupfin, hhidfin, hancfin⟩ :=
                callPtr_return (Γ_out := Γ_out_0) (Φ := Φ) protectedSymbols hinj' h_no_out
                  (hfrz_r.symm ▸ hf) hir hup_kill hup_r'_kill hsubX hvalΩ'_kill hvarsR
                  (fun hmem => (hblk hmem).1)
                  (callPtr_visibleHiddenProtIfHard hD hi_ext hγ_bc_ext h_bc_ext_kill h_l_ext_kill
                    heop hcaller_c hir hdecl hlγ hτsym hinst_bc₀ (hsig f_d hdecl).2.2 hcwf.2 hcwf.1
                    hup_kill)
                  (callPtr_dyingLoansIfHard hD hi_ext hγ_bc_ext h_bc_ext_kill h_l_ext_kill heop
                    hcaller_c hdecl hτsym (hsig f_d hdecl).2.2 hcwf.2 hcwf.1)
                  (callPtr_curAnchIfHard_m205B hD hi_ext hγ_bc_ext hcons_l_ext.live_sub
                    h_bc_ext_kill h_l_ext_kill heop hcaller_c hdecl hτsym (hsig f_d hdecl).2.2
                    hcwf.2 hcwf.1)
                  (callPtr_g19RunForms_m388A hsomeR hnoneR hviewR hccR
                    fun {_} {_} {_} hget _ {_} {_} hr hff ha hnmb =>
                      (hblk (List.mem_of_getElem? hget)).2.1 hget hr hff ha hnmb)
                  (callPtr_pinIfHard_m447A h_l_ext_kill
                    (fun x hx hl => hir.hiddenWf.not_live x (by simpa [Env.consAnonList] using hx)
                      ((Finset.mem_filter.mp (h_l_ext_kill hl)).1))
                    hccR
                    (fun {_} {_} {_} hget _ {_} {_} hr hff ha hnmb =>
                      (hblk (List.mem_of_getElem? hget)).2.1 hget hr hff ha hnmb)
                    (fun {_} {_} {_} hget => (hblk (List.mem_of_getElem? hget)).2.2.2.2.2.1 hget)
                    fun {_} {_} {_} hget => (hblk (List.mem_of_getElem? hget)).2.2.2.2.2.2 hget)
              have hrule : EvalStmt D Δ Γ_l Ω (n' + 1) (.callPtr p op αs ops)
                  (.state .unit Γ_kill Ω_fin) :=
                .callPtrBodyReturn (σ := BC.Subst.ofRenaming ρc θ) (ρ_σ := ρc) (θ := θ) (ρ := ρ_call)
                  (Ωs := ΩsP) (υs := υsC) (m := mC) (Ω_c := Ω_c)
                  (Ω_e := Ω_e) (γ := γ) rfl rfl hpre heopP hγlive_l₀ hdecl hm hminputs
                  (by simpa using hlenτP) rfl
                  hσlftP
                  (fun j a τ h₁ h₂ => hσtyP j a _ h₁ (hρget j τ h₂))
                  (fun k hk op_k h => hchainC k hk op_k h) htypesC hwargsP
                  (hcons_f_l₀ f_d hdecl σ hσlft) hfreshP hΓ₁ hentry hΩe hbody hΓlive hΓfrz hΓmono
                  hΓout hplace hwiden hwriteO hover hmove hforgetF hpop hdest hcompatD hforgetD
                  hoverD hwriteD hΩ'' hpost rfl hVV hVout
              have hmemOut : BC.Outcome.state .unit Γ_bc (Ω_fin.toBCWithSymbolicIds η) ∈ Out := by
                rw [hOut, himgfin]
                exact Set.mem_singleton _
              have hval_fin_bc : BC.Env.ValidLifetimes Γ_bc (Ω_fin.toBCWithSymbolicIds η) := by
                rw [himgfin]
                exact hvalΩ'_bc
              have hiso_fin : Env.UpIsolated Γ_bc Γ_kill Ω_fin := by
                have hiso_ext_fin := hiso_kill_r.of_anchors_hidden hupfin
                  (fun a ha => (hhidfin a).mp ha) hancfin
                exact ⟨hiso_ext_fin.target_live,
                  fun c hc y hy hle => hiso_ext_fin.target_isolated c hc y (hcons_bc_ext.live_sub hy) hle,
                  hiso_ext_fin.hid_shortcut⟩
              have hfep_fin : BC.LftCtx.FrozenElimPreserved Γ_bc.freeze Γ_l.freeze Γ_bc Γ_kill := by
                intro F G hF hG h0 α hα β hβ hle
                have hF_ext : F ⊆ Γ_l_ext.freeze.frozen \ Γ_bc_ext.freeze.live := by
                  intro x hx
                  obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp (hF hx)
                  have hx_l : x ∈ Γ_l.live :=
                    (Finset.mem_union.mp hx1).elim id fun h => Γ_l.frozenLive h
                  refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hx_l), ?_⟩
                  intro hm
                  rcases Finset.mem_union.mp hm with h1 | h2
                  · exact hx2 h1
                  · exact Finset.disjoint_left.mp hdis_l h2 hx_l
                have hG_ext : G ⊆ Γ_bc_ext.freeze.frozen := fun x hx =>
                  Finset.mem_union_left _ (hcons_bc_ext.live_sub
                    ((Finset.mem_union.mp (hG hx)).elim id fun h => Γ_bc.frozenLive h))
                have h0_ext := hfep_ext F G hF hG h0
                have h0_fb : ∀ a ∈ F, ∀ b ∈ Γ_bc₀.freeze.live,
                    BC.LftLe Γ_l₀.freeze (some a) (some b) →
                    ∃ δ ∈ G, BC.LftLe Γ_bc₀.freeze (some δ) (some b) := by
                  intro a ha b hb hlab
                  have hal : a ∈ Γ_l_ext.live :=
                    (Finset.mem_union.mp (Finset.mem_sdiff.mp (hF_ext ha)).1).elim id
                      fun h => Γ_l_ext.frozenLive h
                  obtain ⟨hle_ext, hbl⟩ := BC.LftCtx.ConservativeExt.lftLe_freshBelow_inv hγΓ_ext
                    (lftLe_freeze_iff.mp hlab) a rfl hal
                  have hb_ext : b ∈ Γ_bc_ext.live := by
                    rcases Finset.mem_insert.mp hb with hbγ | hb
                    · exact absurd (hbl b rfl) (hbγ ▸ hγΓ_ext)
                    · exact hb
                  obtain ⟨δ, hδ, hδb⟩ := h0_ext a ha b hb_ext
                    (lftLe_freeze_iff.mpr hle_ext)
                  have hδl : δ ∈ Γ_bc_ext.live :=
                    (Finset.mem_union.mp (hG_ext hδ)).elim id fun h => Γ_bc_ext.frozenLive h
                  exact ⟨δ, hδ, lftLe_freeze_iff.mpr
                    (BC.LftCtx.ConservativeExt.lftLe_freshBelow_of_live
                      (lftLe_freeze_iff.mp hδb) δ rfl hδl)⟩
                have hα_kill : α ∈ Γ_kill.live :=
                  h_l_ext_kill (Finset.mem_union_left _
                    ((Finset.mem_union.mp (Finset.mem_sdiff.mp (hF hα)).1).elim id
                      fun h => Γ_l.frozenLive h))
                have hle_out : BC.LftLe Γ_out_0 (some α) (some β) :=
                  BC.LftLe.killSet_live_inv hle hα_kill
                have hF₀ : F ⊆ Γ_l₀.freeze.frozen \ Γ_bc₀.freeze.live := fun x hx => by
                  obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp (hF_ext hx)
                  have hxl : x ∈ Γ_l_ext.live :=
                    (Finset.mem_union.mp hx1).elim id fun h => Γ_l_ext.frozenLive h
                  refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_insert_of_mem hxl), ?_⟩
                  intro hm
                  rcases Finset.mem_insert.mp hm with rfl | hm
                  · exact hγΓ_ext hxl
                  · exact hx2 hm
                have hG₀ : G ⊆ Γ_bc₀.freeze.frozen := fun x hx =>
                  Finset.mem_union_left _ (Finset.mem_insert_of_mem
                    ((Finset.mem_union.mp (hG_ext hx)).elim id fun h => Γ_bc_ext.frozenLive h))
                obtain ⟨δ, hδ, hδβ⟩ := hfep_r F G hF₀ hG₀ h0_fb α hα β
                  (Finset.mem_insert_of_mem (hcons_bc_ext.live_sub hβ)) hle_out
                have hδ_bc : δ ∈ Γ_bc.live :=
                  (Finset.mem_union.mp (hG hδ)).elim id fun h => Γ_bc.frozenLive h
                obtain ⟨hδβ_ext, -⟩ := BC.LftCtx.ConservativeExt.lftLe_freshBelow_inv hγ_bc_ext
                  hδβ δ rfl (hcons_bc_ext.live_sub hδ_bc)
                exact ⟨δ, hδ, (hcons_bc_ext.lftLe_iff_of_live hδ_bc hβ).mpr hδβ_ext⟩
              refine ⟨.state .unit Γ_kill Ω_fin, hrule,
                ⟨hifin, h_cons_kill, h_frz_kill, hfep_fin, hiso_fin,
                  η, hval_fin_bc, η.injective,
                  fun s hs => (hηagree s hs).trans (hagree' s hs), hmemOut⟩,
                ⟨?_, hvarsfin, ?_⟩⟩
              swap
              · have hX_ext : ∀ x ∈ Ω.hidden, x ∉ Γ_l_ext.live := by
                  simpa only [Env.consAnonList_nil] using hi_ext.hiddenWf.not_live
                have hX' : ∀ x ∈ Ω.hidden, x ∉ (Γ_l_ext.addLive γ).live := fun x hx hl => by
                  rcases Finset.mem_insert.mp hl with rfl | hl
                  · exact hγX hx
                  · exact hX_ext x hx hl
                have hup_ext_fb : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ_l_ext.addLive γ).live →
                    c.longer ∈ Γ_l₀.live := fun _ _ h => h
                have hpre_k : Env.KillCarry D Δ (fun _ => Γ_l.frozen) Φ Γ_l Ω Γ_l₀ (Ωl 1) :=
                  ((hk_amalg.trans (Env.KillCarry.addLive hi_ext hfresh_l hγX)).trans
                    (Env.KillCarry.of_ctxLe (Ξ := Γ_l_ext.addLive γ) (Ξ' := Γ_l₀)
                      ⟨fun _ hc => .assum (Finset.mem_union_left _ hc), fun _ hx => .dead rfl hx⟩
                      hX' hX' hup_ext_fb)).trans
                  (Env.KillCarry.of_outFrames_eq hframes₁ hhid₁_sub
                    (Env.anchors_mem_of_folds fun f hf => by
                      simpa only [Env.folds_consAnon, Value.folds, List.nil_append] using
                        EvalOp.folds_mem heop f hf)
                    (Env.hctx_up_of_sub (by rw [hup₁])
                      (fun x hx => .inl (by
                        rw [Env.hidden_eq_folds] at hx ⊢
                        obtain ⟨g, hg, hgx⟩ := List.mem_flatMap.mp hx
                        exact List.mem_flatMap.mpr ⟨g, by
                          simpa only [Env.folds_consAnon, Value.folds, List.nil_append] using
                            EvalOp.folds_mem heop g hg, hgx⟩))
                      (fun _ _ hcl hcnh => ⟨hcl, fun hx => hcnh (hhid₁_sub _ hx)⟩)))
                have hpre_N : Env.NCarryR_m262B D Γ_l.frozen Ω (Ωl 1) :=
                  Env.NCarryR_m262B.of_anchorsSub_m262B (Γ := Γ_l) subset_rfl
                    (by simpa only [Env.consAnonList_nil] using hi.outerUnexposed)
                    (by simpa only [Env.consAnonList_nil] using hi.hiddenWf)
                    (fun _ _ h => h.of_outFrames_eq hframes₁) hanc₁_sub
                have hpre_R : Env.RCarryB_m342 D Δ Γ_l.frozen Γ_l Ω Γ_l₀ (Ωl 1) :=
                  (hR_amalg.trans_m342 (.refl _ _)
                    (.ofF_m342 fun _ => ((Env.RCarryF_m297A.addLive_m342 hi_ext hfresh_l hγX).trans
                      (Env.RCarryF_m297A.of_ctxLe_m342 (Ξ := Γ_l_ext.addLive γ) (Ξ' := Γ_l₀)
                        ⟨fun _ hc => .assum (Finset.mem_union_left _ hc), fun _ hx => .dead rfl hx⟩
                        hX' hX' hup_ext_fb)))).trans_m342 (.refl _ _)
                    (.ofF_m342 fun _ => Env.RCarryF_m297A.of_outFrames hframes₁ hanc₁_sub hhid₁_sub
                      (Env.hctx_le_of_anchors hhid₁_sub
                        (Env.anchors_mem_of_folds fun f hf => by
                          simpa only [Env.folds_consAnon, Value.folds, List.nil_append] using
                            EvalOp.folds_mem heop f hf)
                        (Env.hctx_up_of_sub (by rw [hup₁])
                          (fun x hx => .inl (by
                            rw [Env.hidden_eq_folds] at hx ⊢
                            obtain ⟨g, hg, hgx⟩ := List.mem_flatMap.mp hx
                            exact List.mem_flatMap.mpr ⟨g, by
                              simpa only [Env.folds_consAnon, Value.folds, List.nil_append] using
                                EvalOp.folds_mem heop g hg, hgx⟩))
                          (fun _ _ hcl hcnh => ⟨hcl, fun hx => hcnh (hhid₁_sub _ hx)⟩))))
                have hpre_S : Env.SynCarry_m372B Γ_l.frozen Ω (Ωl 1) :=
                  Env.SynCarry_m372B.of_outFramesAnc_m372B hframes₁
                    (Env.anchors_mem_of_folds fun f hf => by
                      simpa only [Env.folds_consAnon, Value.folds, List.nil_append] using
                        EvalOp.folds_mem heop f hf)
                exact ((OutcomeCarry.of_outFrames (fun _ => hpre_k) hframes₁ hpre_N hpre_R
                  hpre_S).trans hkc_c).trans
                  ⟨fun hΦ hP3 => hkfin _ (fun _ => hfrz_r.symm ▸ Finset.Subset.refl _) hΦ hP3,
                    hkfinN.mono (hfrz_r.symm ▸ Finset.Subset.refl _),
                    hkfinR.mono_m342 (hfrz_r.symm ▸ Finset.Subset.refl _),
                    hkfinS.mono (hfrz_r.symm ▸ Finset.Subset.refl _)⟩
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
