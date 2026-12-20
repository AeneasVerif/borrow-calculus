module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterLandingTransport98
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.RvalueCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.RvalueCarryN262
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.HeldKits
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.Rvalue
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvalueBorrowSim
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.BorrowFraming
import all BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand
import all BorrowCheck.LLBCA.Proofs.Sim.Rvalue.Rvalue
public import BorrowCheck.LLBCA.Proofs.WfCtxP3
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.Stage7Fields
public import BorrowCheck.LLBCA.Proofs.Sim.Call.R2cKitB
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.KitE2Call
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksCorr208
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.RvalueTF315
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.RvalueR342
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.RvalueSyn372

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private wf_consAnon_scalar from BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand
open private literal_bool_of_type literal_int_of_type toBCWithSymbolicIds_opaque_lit bit_ty shift_ty
  castBool_ty from BorrowCheck.LLBCA.Proofs.Sim.Rvalue.Rvalue

theorem tail_var_frozen {Γ₀ : BC.LftCtx} {Ω : Env} {v : Value}
    (h : ∀ b ∈ (Env.consAnon v Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀ :=
  fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem replace_literal_invariant {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {q : Option (SymbolicId × Bool)} {lv lv' : Literal}
    (h : Env.SimInvariant D Δ Γ [.lit q lv] Ω) :
    Env.SimInvariant D Δ Γ [.lit none lv'] Ω := by
  have hhid : (Env.consAnonList [Value.lit none lv'] Ω).hidden =
      (Env.consAnonList [Value.lit q lv] Ω).hidden := by
    simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden]
  have hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList [Value.lit none lv'] Ω) :=
    h.varFrozen.of_consAnonList.consAnonList fun v hv w hw => by
      simp only [List.mem_singleton] at hv
      subst hv
      simp [Call.varPayloads] at hw
  have hanc7 : ∀ p, p ∈ (Env.consAnonList [Value.lit none lv'] Ω).anchors ↔
      p ∈ (Env.consAnonList [Value.lit q lv] Ω).anchors := fun p => by
    simp only [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds]
  have hp2 := h.hiddenPinned2.stack (fun a => by rw [hhid]) hanc7
  have hacy := h.anchorsAcyclic.stack hanc7
  have hf2 : Env.FrozenKillStepsHeld2 D Δ Γ 1 (Env.consAnon (.lit none lv') Ω) :=
    ((show Env.FrozenKillStepsHeld2 D Δ Γ (0 + 1) (Env.consAnon (.lit q lv) Ω) from
      h.frozenKillSteps2.real).of_consAnon rfl).consAnon_of_noMutBorrow rfl
      fun hr => Value.NoMutOrCyclicBorrow.lit hr rfl
  have hkS : Env.SimKitH D Δ Γ [.lit q lv] Ω := h.kitH
  /- The stored landing clauses (round m98I): replacing the held literal keeps the frames below. -/
  obtain ⟨hlo, hplo⟩ := h.outerHeld_m98I [.lit none lv'] (fun a => by rw [hhid])
    (fun p hp => (hanc7 p).mpr hp)
  /- round m244B (R2 of `reports/bc3-wI-m238.md`): `outer_unexposed` across the replacement of
     the held literal (frames below and anchor pairs unchanged) -/
  have hou : Env.MembersUnexposed_m210C D Γ (Env.consAnonList [Value.lit none lv'] Ω) :=
    h.outerUnexposed.of_outFrames_anchors_m244B
      (by rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]) subset_rfl subset_rfl hanc7
  /- round m354A: `outer_nf_syn` likewise -/
  have hnf : Env.OuterNFSyn_m349I Γ (Env.consAnonList [Value.lit none lv'] Ω) :=
    h.outerNFSyn.heldSwap_m354A (fun a => by rw [hhid]) hanc7
  have hmb : Env.OuterMbSyn_m353I Γ (Env.consAnonList [Value.lit none lv'] Ω) :=
    h.outerMbSyn.heldSwap_m367B (fun a => by rw [hhid]) hanc7
  have hks : Env.SimKitKS D Δ Γ [.lit none lv'] Ω :=
    h.kitKS_tuD.shift_tuD (fun a => by rw [hhid]) hanc7
  /- round m203A (plan K3): F‴ₕ across the pop and the push of a literal, no row
     `Env.SimKitOpen.fksVA` -/
  have hfvaT : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [.lit none lv'] Ω) :=
    (Env.FksViewHidUnprot_m112D.of_consAnon_m114D (v := .lit q lv) h.fksViewHidUnprot
      (by simp [Env.hidden_consAnon, Value.hidden])
      (by simp [Env.anchors_consAnon, Value.anchorList, Value.folds])
      (Env.hctx_consAnon_of_hidden_nil (by simp [Value.hidden]))).consAnon_m114D rfl
      fun _ _ _ _ _ _ _ hr _ _ => (Read.no_mutBorrow_of_leaf
        (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ h => by cases h) _ _ _ _ _ _ _ hr).elim
  have hhidS := h.hiddenWf.2.1
  have hhid0 : (Env.consAnonList [] Ω).hidden = (Env.consAnonList [Value.lit q lv] Ω).hidden := by
    simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden]
  have hanc0 : ∀ p, p ∈ (Env.consAnonList [] Ω).anchors ↔
      p ∈ (Env.consAnonList [Value.lit q lv] Ω).anchors := fun p => by
    simp only [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds]
    simp
  /- round m418B: `rb_hidden_eq` across the replacement of the held literal -/
  have hrbT : Env.RbHiddenEq (Env.consAnonList [Value.lit none lv'] Ω) :=
    (Env.RbHiddenEq.popAnon (v := .lit q lv) h.rbHiddenEq).consAnon .lit fun a ha => by
      simp [Value.hidden] at ha
  have hup := h.upWf
  have hpin2V := h.curHiddenPinned2V
  obtain ⟨⟨hw, hanon, houter, houterA⟩, hc, ha, hhw, hpin, hlinks, hfks, horc, hac⟩ := h
  have hself := Env.selfrefFields_replace_lit (lv' := lv') ⟨hpin, hlinks, hfks⟩
  have hwBase : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using
      wf_tail_loanFree hw (by simp [Value.loans]) (by simp [Value.hidden])
  -- route (K): pop the literal, push the new one (no mutable borrow, no hidden lifetime)
  have hk0 : Env.SimKitH D Δ Γ [] Ω :=
    hkS.popPlain rfl
  have hkT : Env.SimKitH D Δ Γ [Value.lit none lv'] Ω :=
    hk0.pushPlain rfl (fun hr => Value.NoMutOrCyclicBorrow.lit hr rfl)
      (.of_leaf (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ h => by cases h))
      (Value.PmbAnchorsHidden.of_leafNode (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ _ h => by cases h))
  refine Env.SimInvariant.PreFlip.toSimHO_m90I (hvf := hvf) (hkh := hkT) (hlo := hlo) (hplo := hplo)
    (hks := hks) (hfva := hfvaT) (hou := hou) (hnf := hnf)
    (hrb := hrbT) (hmb := hmb)
    (hpin2V := hpin2V.consAnonList_swap (A := [.lit q lv]) (B := [.lit none lv'])
      (fun a => by rw [hhid]) hanc7)
    (hhpin2V := fun u hu => by
      rw [List.mem_singleton.mp hu]
      exact Value.Pinned2VIn.of_noMB (Read.no_mutBorrow_of_leaf
        (fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ h => by cases h)))
    (hhh := (Env.HeldHiddenWf.nil Ω).consLit rfl
      (by simp [Value.toBC, Literal.toBC, BC.Ty.lifetimes])) ?_
  have hW : Env.hctx Γ (Env.consAnonList [Value.lit none lv'] Ω) =
      Env.hctx Γ (Env.consAnonList [Value.lit q lv] Ω) :=
    id (Env.hctx_consAnon_congr Γ (by simp [Value.folds]))
  refine ⟨⟨?_, by simp only [hW]; exact hanon,
      (houter.stored.consAnonList (held' := [.lit none lv']) (fun _ hp => hp)).toOuterFrozen
        (Env.hctx_frozen_le_of_eq ((Env.hctx_consAnon_of_hidden_nil rfl).trans
          (Env.hctx_consAnon_of_hidden_nil rfl).symm)), (houterA.stored.consAnonList (held' := [.lit none lv']) (fun _ hp => hp)).toStored
        (Env.hctx_frozen_le_of_eq ((Env.hctx_consAnon_of_hidden_nil rfl).trans
          (Env.hctx_consAnon_of_hidden_nil rfl).symm))⟩,
      ?_,
    Env.BorrowDepAcyclic.consAnon_noMutOrCyclicBorrow
      ha.tail_consAnonList Value.NoMutOrCyclicBorrow.lit, ?_, hself.1, hself.2.1, hself.2.2,
    horc.consAnonList (held' := [.lit none lv']) (fun _ hp => hp) (fun a => by rw [hhid]) hW,
    Env.AnchorsContained.consAnon_stack (vals := [.lit q lv])
      (show Env.AnchorsContained Γ (Env.consAnonList [Value.lit q lv].reverse Ω) from hac)
      (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
      (fun p ⟨u, hu, hp⟩ => by
        simp only [List.mem_singleton] at hu
        subst hu
        simp [Value.anchorList, Value.folds] at hp)
      (fun _ _ => trivial), hp2, hacy, Env.FrozenKillSteps2W.ofReal hf2,
    hup.congr (by simp)
      (fun a ha => by rwa [← hhid] at ha)
      (fun p hp => (hanc7 p).mp hp)
      (fun x w hb _ hβ => by
        simp only [Env.consAnonList, Env.bindings_consAnon, List.mem_cons] at hb
        rcases hb with hne | hb
        · cases hne
        · exact ⟨x, w, by simp only [Env.consAnonList, Env.bindings_consAnon, List.mem_cons]; exact .inr hb, hβ⟩)⟩
  · simpa [Env.consAnonList] using
      wf_consAnon_scalar (head := Value.lit none lv') hwBase (Or.inl ⟨lv', rfl⟩)
  · exact Env.ClosedCycles.consAnon hc.tail_consAnonList Value.ClosedCycles.lit
  · simpa [Env.consAnonList] using
      Env.HiddenWf.consAnon_congr (w := .lit none lv')
        (by simpa [Env.consAnonList] using hhw) (by simp [Value.hidden]) (fun _ => by simp [Value.AnchorsHidden])

theorem rvOp_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {op : BC.Operand} {τ : BC.Ty} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) op τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.op op) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = τ ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧ Env.HeldPinned Γ [v] Ω' ∧
        Env.HeldPinned2 Γ [v] Ω' := by
  have ho' : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν)
      (operandWithSymbolicIds ν op) τ Ω_r' := by
    simpa only [operandWithSymbolicIds_eq_self] using ho
  obtain ⟨Ω', v, he, hi, hb, ht, hout, hv, hp, hp2⟩ :=
    operand_sim_held_framed_pinned_of_namespace hinj hf hcs hty ho' hinv hvars
      (fun _ h => by cases h) (fun _ h => by cases h)
  exact ⟨Ω', v, .op rfl he, hi, hb, ht, hout, hv, hp, hp2⟩

theorem rvBoolNot_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {op : BC.Operand} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) op (.lit .bool) Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.unOp .not op) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = .lit .bool ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have ho' : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν)
      (operandWithSymbolicIds ν op) (.lit .bool) Ω_r' := by
    simpa only [operandWithSymbolicIds_eq_self] using ho
  obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
    operand_sim_held_framed_of_namespace hinj hf hcs hty ho' hinv hvars
  have hraw := Value.toBC_lit_of_toBCWithSymbolicIds hinj ht
  obtain ⟨q, lv, heq, htype⟩ := hi.head_lit_inv hraw
  subst v
  obtain ⟨b, rfl⟩ := literal_bool_of_type htype
  exact ⟨Ω', .lit none ⟨false, .bool (!b)⟩, .boolNot rfl he hraw rfl,
    replace_literal_invariant hi, hb,
    by simp [Value.toBCWithSymbolicIds, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Ty.substSymbolicIds], hout,
    consAnon_var_frozen (empty_payloads_var_frozen (by simp [varPayloads]))
      (tail_var_frozen hv)⟩

theorem rvBinOpArith_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {op₁ op₂ : BC.Operand} {«⊙_arith» : BC.ArithOp}
    {τ_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) op₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ op₂ (.lit (.int τ_int)) Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    (∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.arith «⊙_arith») op₁ op₂) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = .lit (.int τ_int) ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀)) ∨
      EvalRvAbort D Δ Γ Ω (.binOp (.arith «⊙_arith») op₁ op₂) := by
  have ho₁' : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν)
      (operandWithSymbolicIds ν op₁) (.lit (.int τ_int)) Ω_r₁ := by
    simpa only [operandWithSymbolicIds_eq_self] using ho₁
  obtain ⟨Ω₁, v₁, he₁, hi₁, hb₁, ht₁, hout₁, hv₁⟩ :=
    operand_sim_held_framed_of_namespace hinj hf hcs hty ho₁' hinv hvars
  have hraw₁ := Value.toBC_lit_of_toBCWithSymbolicIds hinj ht₁
  obtain ⟨q₁, lv₁, heq₁, htype₁⟩ := hi₁.head_lit_inv hraw₁
  subst v₁
  obtain ⟨n, rfl⟩ := literal_int_of_type htype₁
  have hi₁' := simInvariant_tail_lit hi₁
  have ho₂' : BC.EvalOp D Δ.toBC Γ (Ω₁.toBCWithSymbolicIds ν)
      (operandWithSymbolicIds ν op₂) (.lit (.int τ_int)) Ω_r' := by
    simpa only [operandWithSymbolicIds_eq_self, hb₁] using ho₂
  obtain ⟨Ω₂, v₂, he₂, hi₂, hb₂, ht₂, hout₂, hv₂⟩ :=
    operand_sim_held_framed_of_namespace hinj hf hcs hty ho₂' hi₁'
      (tail_var_frozen hv₁)
  have hraw₂ := Value.toBC_lit_of_toBCWithSymbolicIds hinj ht₂
  obtain ⟨q₂, lv₂, heq₂, htype₂⟩ := hi₂.head_lit_inv hraw₂
  subst v₂
  obtain ⟨m, rfl⟩ := literal_int_of_type htype₂
  by_cases hab : BC.Literal.arithAbort «⊙_arith» τ_int n m
  · exact Or.inr (.binOpAbort rfl he₁ hraw₁ he₂ hraw₂ hab)
  · exact Or.inl ⟨Ω₂, .lit none ⟨false, BC.Literal.arith «⊙_arith» τ_int n m⟩,
      .binOpArith rfl he₁ hraw₁ he₂ hraw₂ hab rfl,
      replace_literal_invariant hi₂, hb₂, Value.toBCWithSymbolicIds_lit_arith ν,
      hout₂.trans hout₁,
      consAnon_var_frozen (empty_payloads_var_frozen (by simp [varPayloads]))
        (tail_var_frozen hv₂)⟩

theorem rvBinOpCmp_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {op₁ op₂ : BC.Operand} {«⊙_cmp» : BC.CmpOp}
    {τ_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) op₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ op₂ (.lit (.int τ_int)) Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.cmp «⊙_cmp») op₁ op₂) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = .lit .bool ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have ho₁' : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν)
      (operandWithSymbolicIds ν op₁) (.lit (.int τ_int)) Ω_r₁ := by
    simpa only [operandWithSymbolicIds_eq_self] using ho₁
  obtain ⟨Ω₁, v₁, he₁, hi₁, hb₁, ht₁, hout₁, hv₁⟩ :=
    operand_sim_held_framed_of_namespace hinj hf hcs hty ho₁' hinv hvars
  have hraw₁ := Value.toBC_lit_of_toBCWithSymbolicIds hinj ht₁
  obtain ⟨q₁, lv₁, heq₁, htype₁⟩ := hi₁.head_lit_inv hraw₁
  subst v₁
  obtain ⟨n, rfl⟩ := literal_int_of_type htype₁
  have hi₁' := simInvariant_tail_lit hi₁
  have ho₂' : BC.EvalOp D Δ.toBC Γ (Ω₁.toBCWithSymbolicIds ν)
      (operandWithSymbolicIds ν op₂) (.lit (.int τ_int)) Ω_r' := by
    simpa only [operandWithSymbolicIds_eq_self, hb₁] using ho₂
  obtain ⟨Ω₂, v₂, he₂, hi₂, hb₂, ht₂, hout₂, hv₂⟩ :=
    operand_sim_held_framed_of_namespace hinj hf hcs hty ho₂' hi₁'
      (tail_var_frozen hv₁)
  have hraw₂ := Value.toBC_lit_of_toBCWithSymbolicIds hinj ht₂
  obtain ⟨q₂, lv₂, heq₂, htype₂⟩ := hi₂.head_lit_inv hraw₂
  subst v₂
  obtain ⟨m, rfl⟩ := literal_int_of_type htype₂
  exact ⟨Ω₂, .lit none ⟨false, BC.Literal.cmp «⊙_cmp» τ_int n m⟩,
    .binOpCmp rfl he₁ hraw₁ he₂ hraw₂ rfl,
    replace_literal_invariant hi₂, hb₂,
    by simp [Value.toBCWithSymbolicIds, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Literal.cmp, BC.Ty.substSymbolicIds], hout₂.trans hout₁,
    consAnon_var_frozen (empty_payloads_var_frozen (by simp [varPayloads]))
      (tail_var_frozen hv₂)⟩

theorem rvBinOpBoolCmp_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {op₁ op₂ : BC.Operand} {«⊙_cmp» : BC.CmpOp} {Ω_r₁ Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) op₁ (.lit .bool) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ op₂ (.lit .bool) Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.cmp «⊙_cmp») op₁ op₂) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = .lit .bool ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have ho₁' : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν)
      (operandWithSymbolicIds ν op₁) (.lit .bool) Ω_r₁ := by
    simpa only [operandWithSymbolicIds_eq_self] using ho₁
  obtain ⟨Ω₁, v₁, he₁, hi₁, hb₁, ht₁, hout₁, hv₁⟩ :=
    operand_sim_held_framed_of_namespace hinj hf hcs hty ho₁' hinv hvars
  have hraw₁ := Value.toBC_lit_of_toBCWithSymbolicIds hinj ht₁
  obtain ⟨q₁, lv₁, heq₁, htype₁⟩ := hi₁.head_lit_inv hraw₁
  subst v₁
  obtain ⟨n, rfl⟩ := literal_bool_of_type htype₁
  have hi₁' := simInvariant_tail_lit hi₁
  have ho₂' : BC.EvalOp D Δ.toBC Γ (Ω₁.toBCWithSymbolicIds ν)
      (operandWithSymbolicIds ν op₂) (.lit .bool) Ω_r' := by
    simpa only [operandWithSymbolicIds_eq_self, hb₁] using ho₂
  obtain ⟨Ω₂, v₂, he₂, hi₂, hb₂, ht₂, hout₂, hv₂⟩ :=
    operand_sim_held_framed_of_namespace hinj hf hcs hty ho₂' hi₁'
      (tail_var_frozen hv₁)
  have hraw₂ := Value.toBC_lit_of_toBCWithSymbolicIds hinj ht₂
  obtain ⟨q₂, lv₂, heq₂, htype₂⟩ := hi₂.head_lit_inv hraw₂
  subst v₂
  obtain ⟨m, rfl⟩ := literal_bool_of_type htype₂
  exact ⟨Ω₂, .lit none ⟨false, BC.Literal.cmpBool «⊙_cmp» n m⟩,
    .binOpBoolCmp rfl he₁ hraw₁ he₂ hraw₂ rfl,
    replace_literal_invariant hi₂, hb₂,
    by simp [Value.toBCWithSymbolicIds, Value.toBC, Literal.toBC,
      BC.Literal.Val.ty, BC.Literal.cmpBool, BC.Ty.substSymbolicIds], hout₂.trans hout₁,
    consAnon_var_frozen (empty_payloads_var_frozen (by simp [varPayloads]))
      (tail_var_frozen hv₂)⟩

theorem rvNew_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {op : BC.Operand} {τ : BC.Ty} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) op τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.new op) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = .box τ ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧ Env.HeldPinned Γ [v] Ω' ∧
        Env.HeldPinned2 Γ [v] Ω' := by
  have ho' : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν)
      (operandWithSymbolicIds ν op) τ Ω_r' := by
    simpa only [operandWithSymbolicIds_eq_self] using ho
  obtain ⟨Ω', v, he, hi, hb, ht, hout, hv, hp, hp2⟩ :=
    operand_sim_held_framed_pinned_of_namespace hinj hf hcs hty ho' hinv hvars
      (fun _ h => by cases h) (fun _ h => by cases h)
  have hheld2 : Env.HeldPinned2 Γ [Value.box v] Ω' := by
    intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    refine Value.Pinned2In.of_children (fun _ _ _ _ _ _ h => by cases h) fun e c hc => ?_
    cases e with
    | deref =>
        simp [Value.childAt] at hc
        subst hc
        exact Value.Pinned2In.congr (hp2 _ (List.mem_singleton_self _))
          (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
          (fun q => by simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds])
    | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt] at hc
  have hheld : Env.HeldPinned Γ [Value.box v] Ω' := by
    have hh : (Env.consAnonList [Value.box v] Ω').hidden = (Env.consAnonList [v] Ω').hidden := by
      simp only [Env.consAnonList, Env.hidden_consAnon, Value.hidden]
    have ha : (Env.consAnonList [Value.box v] Ω').anchors = (Env.consAnonList [v] Ω').anchors := by
      simp only [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds]
    intro u hu a hau hm
    simp only [List.mem_singleton] at hu
    subst hu
    rw [hh] at hm
    rw [Env.prot_congr rfl hh ha]
    exact hp v (List.mem_singleton_self _) a (by simpa only [Value.initLfts] using hau) hm
  have hanc7 : ∀ p, p ∈ (Env.consAnonList [Value.box v] Ω').anchors ↔
      p ∈ (Env.consAnonList [v] Ω').anchors := fun p => by
    simp only [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds]
  have hp2 := hi.hiddenPinned2.stack (fun a => by
    simp only [Env.consAnonList, Env.hidden_consAnon, Value.hidden]) hanc7
  have hacy := hi.anchorsAcyclic.stack hanc7
  have hf2 : Env.FrozenKillStepsHeld2 D Δ Γ 1 (Env.consAnon (.box v) Ω') :=
    (show Env.FrozenKillStepsHeld2 D Δ Γ 1 (Env.consAnon v Ω') from
      hi.frozenKillSteps2.real).consAnon_box
  have hkV : Env.SimKitB D Δ Γ (Env.consAnon v Ω') := hi.kitB
  have hhhV := hi.hiddenWfHeld
  have hkhV : Env.SimKitH D Δ Γ [v] Ω' := hi.kitH
  have hhB : ∀ a, a ∈ (Env.consAnonList [Value.box v] Ω').hidden ↔
      a ∈ (Env.consAnonList [v] Ω').hidden := fun a => by
    simp only [Env.consAnonList, Env.hidden_consAnon, Value.hidden]
  /- The stored landing clauses (round m98I): boxing the held value keeps the frames below. -/
  obtain ⟨hlo, hplo⟩ := hi.outerHeld_m98I [Value.box v] hhB (fun p hp => (hanc7 p).mpr hp)
  have hks : Env.SimKitKS D Δ Γ [Value.box v] Ω' := hi.kitKS_tuD.shift_tuD hhB hanc7
  /- round m248B: `outer_unexposed` across the box of the held value -/
  have houT : Env.MembersUnexposed_m210C D Γ (Env.consAnonList [Value.box v] Ω') :=
    hi.outerUnexposed.heldSwap_m248B hanc7
  /- round m354A: `outer_nf_syn` likewise -/
  have hnfT : Env.OuterNFSyn_m349I Γ (Env.consAnonList [Value.box v] Ω') :=
    hi.outerNFSyn.heldSwap_m354A hhB hanc7
  have hmbT : Env.OuterMbSyn_m353I Γ (Env.consAnonList [Value.box v] Ω') :=
    hi.outerMbSyn.heldSwap_m367B hhB hanc7
  /- F‴ₕ (round m208A): the box wraps the held head (`Env.fksCorr_wrapHead_m208A`). -/
  have hfvaT : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [Value.box v] Ω') :=
    hi.fksViewHidUnprot.of_corr_m208A hi.hiddenPinned hi.hiddenWf hhB hanc7
      (Env.fksCorr_wrapHead_m208A (X := Ω') (u := .box v) (v := v) (e₀ := .deref)
        ⟨fun e c => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt, eq_comm],
          rfl⟩ (fun _ _ _ _ _ _ h => by cases h)
        (Env.chain_congr_perm (fun a => by simp [Env.hidden_consAnon, Value.hidden])
          (fun p => by simp [Env.anchors_consAnon, Value.anchorList, Value.folds]))).toCorr
  /- round m418B: `rb_hidden_eq` (the box wraps the held head) -/
  have hrbT : Env.RbHiddenEq (Env.consAnonList [Value.box v] Ω') := by
    refine Env.RbHiddenEq.pack_m418B (vs := [v]) (held := []) (by simpa using hi.rbHiddenEq)
      (fun _ _ _ _ _ _ _ _ _ _ he => by cases he) (fun e c he => ?_)
      fun a ha => (hhB a).mp ha
    cases e with
    | deref =>
        simp only [Value.childAt, Option.some.injEq] at he
        subst he
        exact List.mem_singleton_self _
    | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at he
  have hupV := hi.upWf
  have hpin2VV := hi.curHiddenPinned2V
  have hhpin2VV := hi.heldHiddenPinned2V
  obtain ⟨⟨hw, hanon, houter, houterA⟩, hc, -, hhw, hpinV, hlinksV, hfksV, horcV, hacV⟩ := hi
  have hself := Env.selfrefFields_consAnon_box ⟨hpinV, hlinksV, hfksV⟩
  have hkT : Env.SimKitB D Δ Γ (Env.consAnonList [Value.box v] Ω') :=
    hkV.wrapTop (e₀ := .deref) ⟨fun e c => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt, eq_comm],
        rfl⟩ (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun a => by simp [Env.hidden_consAnon, Value.hidden])
      (fun p => by simp [Env.anchors_consAnon, Value.anchorList, Value.folds])
  /- The kit of the target (no bridge): the box wraps the held value (`Env.SimKitH.wrapHead_cE2`). -/
  have hkhT : Env.SimKitH D Δ Γ [Value.box v] Ω' :=
    hkhV.wrapHead_cE2 hkT
      (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
      (fun p => by simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds])
  have hhw' : Env.HiddenWf Γ (Env.consAnon (.box v) Ω') :=
    Env.HiddenWf.consAnon_congr (v := v) (by simpa [Env.consAnonList] using hhw)
      (by simp only [Value.hidden]) id
  refine ⟨Ω', .box v, .new rfl he rfl,
    Env.SimInvariant.Base.toSimBO_m98I ⟨⟨?_, by
      have hW : Env.hctx Γ (Env.consAnonList [v.box] Ω') = Env.hctx Γ (Env.consAnonList [v] Ω') :=
        id (Env.hctx_consAnon_congr Γ (by simp [Value.folds]))
      simp only [hW]; exact @hanon,
      (houter.stored.consAnonList (held' := [.box v]) (fun _ hp => hp)).toOuterFrozen
        (Env.hctx_frozen_le_of_eq (Env.hctx_consAnon_congr Γ (by simp [Value.folds]))), (houterA.stored.consAnonList (held' := [.box v]) (fun _ hp => hp)).toStored
        (Env.hctx_frozen_le_of_eq (Env.hctx_consAnon_congr Γ (by simp [Value.folds])))⟩,
      ?_, EvalRv.borrowDepAcyclic hinv.borrowDepAcyclic (.new rfl he rfl)
        (wf_consAnon_box hw).toWellFormed, by simpa [Env.consAnonList] using hhw',
      hself.1, hself.2.1, hself.2.2,
      horcV.consAnonList (held' := [.box v]) (fun _ hp => hp)
        (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
        (id (Env.hctx_consAnon_congr Γ (by simp [Value.folds]))),
      Env.AnchorsContained.consAnon_stack (vals := [v])
        (show Env.AnchorsContained Γ (Env.consAnonList [v].reverse Ω') from hacV)
        (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
        (fun p ⟨u, hu, hpu⟩ => by
          rw [List.mem_singleton.mp hu] at hpu
          simpa [Value.anchorList, Value.folds] using hpu)
        (fun _ h => h.1),
      Env.VarPayloadsFrozen.mono (stack_pack_var_frozen (vals := [v]) (by simp [varPayloads]) hv) hf,
      hp2, hacy, Env.FrozenKillSteps2W.ofReal hf2,
      hupV.congr (by simp)
        (fun a ha => by simpa [Env.consAnonList, Env.hidden_consAnon, Value.hidden] using ha)
        (fun p hp => by
          simpa [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds] using hp)
        (fun x w hb _ hβ => by
          simp only [Env.consAnonList, Env.bindings_consAnon, List.mem_cons] at hb
          rcases hb with hne | hb
          · cases hne
          · exact ⟨x, w, by simp only [Env.consAnonList, Env.bindings_consAnon, List.mem_cons]; exact .inr hb, hβ⟩)⟩
      hkT hkhT (hlo := hlo) (hplo := hplo) (hks := hks) (hfva := hfvaT)
      (hou := houT) (hnf := hnfT) (hrb := hrbT) (hmb := hmbT)
      (hpin2V := hpin2VV.consAnonList_swap (A := [v]) (B := [.box v]) hhB hanc7)
      (hhpin2V := fun u hu => by
        rw [List.mem_singleton.mp hu]
        refine Value.Pinned2VIn.of_children (fun _ _ _ _ _ _ h => by cases h) fun e c hc => ?_
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact Value.Pinned2VIn.congr (hhpin2VV v (List.mem_singleton_self _)) hhB hanc7
        | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
      (hhh := hhhV.of_hidden
        (fun a ha => by simpa [Env.consAnonList, Env.hidden_consAnon, Value.hidden] using ha)
        (fun u hu a ha => ⟨v, List.mem_singleton_self _, by
          simp only [List.mem_singleton] at hu
          subst hu
          simpa only [Value.toBC, BC.Ty.lifetimes] using ha⟩)),
    hb, ?_, hout, ?_, hheld, hheld2⟩
  · simpa [Env.consAnonList] using wf_consAnon_box hw
  · exact Env.ClosedCycles.consAnon hc.tail_consAnonList
      (Value.ClosedCycles.box hc.head_consAnon)
  · simpa only [Value.toBCWithSymbolicIds, Value.toBC, BC.Ty.substSymbolicIds] using
      congrArg BC.Ty.box ht
  · exact stack_pack_var_frozen (vals := [v]) (by simp [varPayloads]) hv

/-- The operand of a unary operation on literals, framed. -/
private theorem unary_lit_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {op : BC.Operand} {ty : BC.Literal.Ty} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) op (.lit ty) Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω' q lv, EvalOp D Δ Γ Ω op (.lit q lv) Ω' ∧
      (Value.lit q lv).toBC = .lit ty ∧ lv.toType = .lit ty ∧
      Env.SimInvariant D Δ Γ [.lit q lv] Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon (.lit q lv) Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have ho' : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν)
      (operandWithSymbolicIds ν op) (.lit ty) Ω_r' := by
    simpa only [operandWithSymbolicIds_eq_self] using ho
  obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
    operand_sim_held_framed_of_namespace hinj hf hcs hty ho' hinv hvars
  have hraw := Value.toBC_lit_of_toBCWithSymbolicIds hinj ht
  obtain ⟨q, lv, heq, htype⟩ := hi.head_lit_inv hraw
  subst v
  exact ⟨Ω', q, lv, he, hraw, htype, hi, hb, hout, hv⟩

/-- The operands of a binary operation on literals, framed. -/
private theorem binary_lit_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {op₁ op₂ : BC.Operand} {ty₁ ty₂ : BC.Literal.Ty} {Ω_r₁ Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) op₁ (.lit ty₁) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ op₂ (.lit ty₂) Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω₁ Ω₂ q₁ lv₁ q₂ lv₂, EvalOp D Δ Γ Ω op₁ (.lit q₁ lv₁) Ω₁ ∧
      (Value.lit q₁ lv₁).toBC = .lit ty₁ ∧ lv₁.toType = .lit ty₁ ∧
      EvalOp D Δ Γ Ω₁ op₂ (.lit q₂ lv₂) Ω₂ ∧
      (Value.lit q₂ lv₂).toBC = .lit ty₂ ∧ lv₂.toType = .lit ty₂ ∧
      Env.SimInvariant D Δ Γ [.lit q₂ lv₂] Ω₂ ∧
      Ω₂.toBCWithSymbolicIds ν = Ω_r' ∧ Ω₂.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon (.lit q₂ lv₂) Ω₂).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨Ω₁, q₁, lv₁, he₁, hraw₁, hty₁, hi₁, hb₁, hout₁, hv₁⟩ :=
    unary_lit_framed hinj hf hcs hty ho₁ hinv hvars
  rw [← hb₁] at ho₂
  obtain ⟨Ω₂, q₂, lv₂, he₂, hraw₂, hty₂, hi₂, hb₂, hout₂, hv₂⟩ :=
    unary_lit_framed hinj hf hcs hty ho₂ (simInvariant_tail_lit hi₁) (tail_var_frozen hv₁)
  exact ⟨Ω₁, Ω₂, q₁, lv₁, q₂, lv₂, he₁, hraw₁, hty₁, he₂, hraw₂, hty₂, hi₂, hb₂,
    hout₂.trans hout₁, hv₂⟩

theorem rvIntNot_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {op : BC.Operand} {τ_int : BC.IntTy} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) op (.lit (.int τ_int)) Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.unOp .not op) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = .lit (.int τ_int) ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨Ω', q, lv, he, hraw, htype, hi, hb, hout, hv⟩ :=
    unary_lit_framed hinj hf hcs hty ho hinv hvars
  obtain ⟨n, rfl⟩ := literal_int_of_type htype
  exact ⟨Ω', .lit none ⟨false, BC.Literal.intNot τ_int n⟩, .intNot rfl he hraw rfl,
    replace_literal_invariant hi, hb, toBCWithSymbolicIds_opaque_lit _ ν, hout,
    consAnon_var_frozen (empty_payloads_var_frozen (by simp [varPayloads]))
      (tail_var_frozen hv)⟩

theorem rvIntNeg_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {op : BC.Operand} {τ_int : BC.IntTy} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) op (.lit (.int τ_int)) Ω_r')
    (hsigned : τ_int.signed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.unOp .neg op) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = .lit (.int τ_int) ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨Ω', q, lv, he, hraw, htype, hi, hb, hout, hv⟩ :=
    unary_lit_framed hinj hf hcs hty ho hinv hvars
  obtain ⟨n, rfl⟩ := literal_int_of_type htype
  exact ⟨Ω', .lit none ⟨false, BC.Literal.neg τ_int n⟩, .intNeg rfl he hraw hsigned rfl,
    replace_literal_invariant hi, hb, toBCWithSymbolicIds_opaque_lit _ ν, hout,
    consAnon_var_frozen (empty_payloads_var_frozen (by simp [varPayloads]))
      (tail_var_frozen hv)⟩

theorem rvIntCast_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {op : BC.Operand} {τ_int τ'_int : BC.IntTy} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) op (.lit (.int τ'_int)) Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.cast op τ_int) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = .lit (.int τ_int) ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨Ω', q, lv, he, hraw, htype, hi, hb, hout, hv⟩ :=
    unary_lit_framed hinj hf hcs hty ho hinv hvars
  obtain ⟨n, rfl⟩ := literal_int_of_type htype
  exact ⟨Ω', .lit none ⟨false, BC.Literal.cast τ_int τ'_int n⟩, .intCast rfl he hraw rfl,
    replace_literal_invariant hi, hb, toBCWithSymbolicIds_opaque_lit _ ν, hout,
    consAnon_var_frozen (empty_payloads_var_frozen (by simp [varPayloads]))
      (tail_var_frozen hv)⟩

theorem rvBoolCast_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {op : BC.Operand} {τ_int : BC.IntTy} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) op (.lit .bool) Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.cast op τ_int) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = .lit (.int τ_int) ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨Ω', q, lv, he, hraw, htype, hi, hb, hout, hv⟩ :=
    unary_lit_framed hinj hf hcs hty ho hinv hvars
  obtain ⟨b, rfl⟩ := literal_bool_of_type htype
  exact ⟨Ω', .lit none ⟨false, BC.Literal.castBool τ_int b⟩, .boolCast rfl he hraw rfl,
    replace_literal_invariant hi, hb, by rw [toBCWithSymbolicIds_opaque_lit, castBool_ty], hout,
    consAnon_var_frozen (empty_payloads_var_frozen (by simp [varPayloads]))
      (tail_var_frozen hv)⟩

theorem rvBinOpBit_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {op₁ op₂ : BC.Operand} {«⊙_bit» : BC.BitOp} {τ_int : BC.IntTy} {Ω_r₁ Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) op₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ op₂ (.lit (.int τ_int)) Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.bit «⊙_bit») op₁ op₂) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = .lit (.int τ_int) ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨Ω₁, Ω₂, q₁, lv₁, q₂, lv₂, he₁, hraw₁, hty₁, he₂, hraw₂, hty₂, hi, hb, hout, hv⟩ :=
    binary_lit_framed hinj hf hcs hty ho₁ ho₂ hinv hvars
  obtain ⟨n, rfl⟩ := literal_int_of_type hty₁
  obtain ⟨m, rfl⟩ := literal_int_of_type hty₂
  exact ⟨Ω₂, .lit none ⟨false, BC.Literal.bit «⊙_bit» τ_int n m⟩,
    .binOpBit rfl he₁ hraw₁ he₂ hraw₂ rfl,
    replace_literal_invariant hi, hb, by rw [toBCWithSymbolicIds_opaque_lit, bit_ty], hout,
    consAnon_var_frozen (empty_payloads_var_frozen (by simp [varPayloads]))
      (tail_var_frozen hv)⟩

theorem rvBinOpBoolBit_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {op₁ op₂ : BC.Operand} {«⊙_bit» : BC.BitOp} {Ω_r₁ Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) op₁ (.lit .bool) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ op₂ (.lit .bool) Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.bit «⊙_bit») op₁ op₂) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = .lit .bool ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨Ω₁, Ω₂, q₁, lv₁, q₂, lv₂, he₁, hraw₁, hty₁, he₂, hraw₂, hty₂, hi, hb, hout, hv⟩ :=
    binary_lit_framed hinj hf hcs hty ho₁ ho₂ hinv hvars
  obtain ⟨b, rfl⟩ := literal_bool_of_type hty₁
  obtain ⟨b', rfl⟩ := literal_bool_of_type hty₂
  exact ⟨Ω₂, .lit none ⟨false, BC.Literal.bitBool «⊙_bit» b b'⟩,
    .binOpBoolBit rfl he₁ hraw₁ he₂ hraw₂ rfl,
    replace_literal_invariant hi, hb, toBCWithSymbolicIds_opaque_lit _ ν, hout,
    consAnon_var_frozen (empty_payloads_var_frozen (by simp [varPayloads]))
      (tail_var_frozen hv)⟩

theorem rvBinOpShift_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {op₁ op₂ : BC.Operand} {«⊙_shift» : BC.ShiftOp} {τ_int τ'_int : BC.IntTy}
    {Ω_r₁ Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (ho₁ : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) op₁ (.lit (.int τ_int)) Ω_r₁)
    (ho₂ : BC.EvalOp D Δ.toBC Γ Ω_r₁ op₂ (.lit (.int τ'_int)) Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.binOp (.shift «⊙_shift») op₁ op₂) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = .lit (.int τ_int) ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨Ω₁, Ω₂, q₁, lv₁, q₂, lv₂, he₁, hraw₁, hty₁, he₂, hraw₂, hty₂, hi, hb, hout, hv⟩ :=
    binary_lit_framed hinj hf hcs hty ho₁ ho₂ hinv hvars
  obtain ⟨n, rfl⟩ := literal_int_of_type hty₁
  obtain ⟨m, rfl⟩ := literal_int_of_type hty₂
  exact ⟨Ω₂, .lit none ⟨false, BC.Literal.shift «⊙_shift» τ_int n τ'_int m⟩,
    .binOpShift rfl he₁ hraw₁ he₂ hraw₂ rfl,
    replace_literal_invariant hi, hb, by rw [toBCWithSymbolicIds_opaque_lit, shift_ty], hout,
    consAnon_var_frozen (empty_payloads_var_frozen (by simp [varPayloads]))
      (tail_var_frozen hv)⟩

/-- Arbitrary rvalues select the original-provenance operand witnesses.
Borrowing uses actual no-var writes; arithmetic discards only literal heads;
allocation retains the selected value inside its actual box. -/
theorem rvalue_sim_framed_of_permutation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {rv : BC.Rvalue} {τ : BC.Ty} {Ω_r' : BC.Env}
    (η : Equiv.Perm SymbolicId)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hbc : BC.EvalRv D Δ.toBC Γ (Ω.toBCWithSymbolicIds η) rv τ Ω_r')
    (hsym : RvalueFnArgsSymbolFree rv)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hup_r' : ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ Ω_r'.bindings → γ ∉ τ'.lifetimes) :
    (∃ Ω' v, EvalRv D Δ Γ Ω rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds η = Ω_r' ∧ v.toBCWithSymbolicIds η = τ ∧
      FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ Ω Ξ (Env.consAnon v Ω')) ∧
      (∀ L Φ, Env.TrackedUncrossableX D L Φ Ω →
        Env.TrackedUncrossableX D L Φ (Env.consAnon v Ω')) ∧
      (∀ L Φ, Env.TrackedUnexposed D L Φ Ω →
        Env.TrackedUnexposed D L Φ (Env.consAnon v Ω')) ∧
      (∀ (L : Finset Lifetime) (Ξ : BC.LftCtx),
        Env.RCarryF_m297A D Δ L Ξ Ω Ξ (Env.consAnon v Ω')) ∧
      Env.SynStep_m372B Ω (Env.consAnon v Ω') ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧ Env.HeldPinned Γ [v] Ω' ∧
        Env.HeldPinned2 Γ [v] Ω') ∨
      EvalRvAbort D Δ Γ Ω rv := by
  have hw : Env.WellFormed D Δ Γ Ω :=
    hinv.core.wellFormedAndLive.toWellFormed
  have hc : Ω.ClosedCycles := hinv.closedCycles
  have hvf : Env.VarPayloadsFrozen Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.varFrozen
  have hbc₀ := hbc
  cases hbc with
  | resBorrow hrv hacc hα hab hpc hpf halp half hwr hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht⟩ :=
        rvResBorrow_sim_of_permutation η hinv hacc hα (BC.LftLe.live hab hα) hab hpc hpf halp
          half hwr hup_r'
      obtain ⟨hout, hv⟩ := reserved_borrow_framed hw hvf hc hvars he
      exact ⟨Ω', v, he, hi, hb, ht, .of_outFrames_eq hout,
        EvalRv.killCarry_of_outFrames hw hc he hout,
        EvalRv.trackedUncrossableX_of_outFrames_m58A hout,
        EvalRv.trackedUnexposed_of_outFrames_m262B hout,
        EvalRv.rCarryF_of_outFrames_m342 hw hc he hout hi.hiddenWf.1,
        EvalRv.synStep_of_outFrames_m372B hw hc he hout, hv,
        ⟨EvalRv.heldPinned_simple he hi.hiddenWf (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h),
          EvalRv.heldPinned2_simple he (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h)⟩⟩
  | op hrv ho =>
      refine Or.inl ?_
      subst hrv
      obtain ⟨Ω', v, he, hi, hb, ht, hout, hv, hp⟩ :=
        rvOp_sim_framed_of_namespace η.injective hf hcs hty ho hinv hvars
      exact ⟨Ω', v, he, hi, hb, ht, .of_outFrames_eq hout,
        EvalRv.killCarry_of_outFrames hw hc he hout,
        EvalRv.trackedUncrossableX_of_outFrames_m58A hout,
        EvalRv.trackedUnexposed_of_outFrames_m262B hout,
        EvalRv.rCarryF_of_outFrames_m342 hw hc he hout hi.hiddenWf.1,
        EvalRv.synStep_of_outFrames_m372B hw hc he hout, hv, hp⟩
  | mutBorrow hrv hacc hcompat hwfτ hβ hαβ hwr hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, hp, hp2⟩ :=
        rvMutBorrow_sim2_of_permutation η hinv hacc hcompat hwfτ hβ hαβ hwr hup_r'
      obtain ⟨hout, hv⟩ := mut_borrow_framed hw hvf hc hvars he
      exact ⟨Ω', v, he, hi, hb, ht, .of_outFrames_eq hout,
        EvalRv.killCarry_of_outFrames hw hc he hout,
        EvalRv.trackedUncrossableX_of_outFrames_m58A hout,
        EvalRv.trackedUnexposed_of_outFrames_m262B hout,
        EvalRv.rCarryF_of_outFrames_m342 hw hc he hout hi.hiddenWf.1,
        EvalRv.synStep_of_outFrames_m372B hw hc he hout, hv, hp, hp2⟩
  | shrBorrowFresh hrv hacc hβ hαβ hal_c hwr hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht⟩ :=
        rvShrBorrowFresh_sim_of_permutation η hinv hacc hβ hαβ (.refl) hal_c hwr hup_r'
      obtain ⟨hout, hv⟩ := shared_borrow_framed hw hvf hc hvars he
      exact ⟨Ω', v, he, hi, hb, ht, hout, EvalRv.killCarry_shrBorrow hw hc he,
        EvalRv.trackedUncrossableX_shrBorrow_m58A hw hc he,
        EvalRv.trackedUnexposed_shrBorrow_m262B hw hc he,
        EvalRv.rCarryF_shrBorrow_m342 hw hc he hi.hiddenWf.1,
        EvalRv.synStep_shrBorrow_m372B hw hc he, hv,
        ⟨EvalRv.heldPinned_simple he hi.hiddenWf (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h),
          EvalRv.heldPinned2_simple he (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h)⟩⟩
  | shrBorrowBorrow hrv hacc hβ hαβ hproj hal_c hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht⟩ :=
        rvShrBorrowBorrow_sim_of_permutation η hinv hacc hβ hαβ hproj .refl hal_c
      obtain ⟨hout, hv⟩ := shared_borrow_framed hw hvf hc hvars he
      exact ⟨Ω', v, he, hi, hb, ht, hout, EvalRv.killCarry_shrBorrow hw hc he,
        EvalRv.trackedUncrossableX_shrBorrow_m58A hw hc he,
        EvalRv.trackedUnexposed_shrBorrow_m262B hw hc he,
        EvalRv.rCarryF_shrBorrow_m342 hw hc he hi.hiddenWf.1,
        EvalRv.synStep_shrBorrow_m372B hw hc he, hv,
        ⟨EvalRv.heldPinned_simple he hi.hiddenWf (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h),
          EvalRv.heldPinned2_simple he (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h)⟩⟩
  | shrBorrowLoan hrv hacc hβ hαβ hproj hal_c hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht⟩ :=
        rvShrBorrowLoan_sim_of_permutation η hinv hacc hβ hαβ hproj .refl hal_c
      obtain ⟨hout, hv⟩ := shared_borrow_framed hw hvf hc hvars he
      exact ⟨Ω', v, he, hi, hb, ht, hout, EvalRv.killCarry_shrBorrow hw hc he,
        EvalRv.trackedUncrossableX_shrBorrow_m58A hw hc he,
        EvalRv.trackedUnexposed_shrBorrow_m262B hw hc he,
        EvalRv.rCarryF_shrBorrow_m342 hw hc he hi.hiddenWf.1,
        EvalRv.synStep_shrBorrow_m372B hw hc he, hv,
        ⟨EvalRv.heldPinned_simple he hi.hiddenWf (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h),
          EvalRv.heldPinned2_simple he (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h)⟩⟩
  | boolNot hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
        rvBoolNot_sim_framed_of_namespace η.injective hf hcs hty ho hinv hvars
      exact ⟨Ω', v, he, hi, hb, ht, .of_outFrames_eq hout,
        EvalRv.killCarry_of_outFrames hw hc he hout,
        EvalRv.trackedUncrossableX_of_outFrames_m58A hout,
        EvalRv.trackedUnexposed_of_outFrames_m262B hout,
        EvalRv.rCarryF_of_outFrames_m342 hw hc he hout hi.hiddenWf.1,
        EvalRv.synStep_of_outFrames_m372B hw hc he hout, hv,
        ⟨EvalRv.heldPinned_simple he hi.hiddenWf (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h),
          EvalRv.heldPinned2_simple he (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h)⟩⟩
  | binOpArith hrv ho₁ ho₂ hτ =>
      subst hrv
      subst hτ
      rcases rvBinOpArith_sim_framed_of_namespace η.injective hf hcs hty ho₁ ho₂ hinv hvars
        with ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ | habort
      · exact Or.inl ⟨Ω', v, he, hi, hb, ht, .of_outFrames_eq hout,
        EvalRv.killCarry_of_outFrames hw hc he hout,
        EvalRv.trackedUncrossableX_of_outFrames_m58A hout,
        EvalRv.trackedUnexposed_of_outFrames_m262B hout,
        EvalRv.rCarryF_of_outFrames_m342 hw hc he hout hi.hiddenWf.1,
        EvalRv.synStep_of_outFrames_m372B hw hc he hout, hv,
          ⟨EvalRv.heldPinned_simple he hi.hiddenWf (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h),
          EvalRv.heldPinned2_simple he (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h)⟩⟩
      · exact Or.inr habort
  | binOpCmp hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
        rvBinOpCmp_sim_framed_of_namespace η.injective hf hcs hty ho₁ ho₂ hinv hvars
      exact ⟨Ω', v, he, hi, hb, ht, .of_outFrames_eq hout,
        EvalRv.killCarry_of_outFrames hw hc he hout,
        EvalRv.trackedUncrossableX_of_outFrames_m58A hout,
        EvalRv.trackedUnexposed_of_outFrames_m262B hout,
        EvalRv.rCarryF_of_outFrames_m342 hw hc he hout hi.hiddenWf.1,
        EvalRv.synStep_of_outFrames_m372B hw hc he hout, hv,
        ⟨EvalRv.heldPinned_simple he hi.hiddenWf (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h),
          EvalRv.heldPinned2_simple he (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h)⟩⟩
  | binOpBoolCmp hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
        rvBinOpBoolCmp_sim_framed_of_namespace η.injective hf hcs hty ho₁ ho₂ hinv hvars
      exact ⟨Ω', v, he, hi, hb, ht, .of_outFrames_eq hout,
        EvalRv.killCarry_of_outFrames hw hc he hout,
        EvalRv.trackedUncrossableX_of_outFrames_m58A hout,
        EvalRv.trackedUnexposed_of_outFrames_m262B hout,
        EvalRv.rCarryF_of_outFrames_m342 hw hc he hout hi.hiddenWf.1,
        EvalRv.synStep_of_outFrames_m372B hw hc he hout, hv,
        ⟨EvalRv.heldPinned_simple he hi.hiddenWf (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h),
          EvalRv.heldPinned2_simple he (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h)⟩⟩
  | intNot hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
        rvIntNot_sim_framed_of_namespace η.injective hf hcs hty ho hinv hvars
      exact ⟨Ω', v, he, hi, hb, ht, .of_outFrames_eq hout,
        EvalRv.killCarry_of_outFrames hw hc he hout,
        EvalRv.trackedUncrossableX_of_outFrames_m58A hout,
        EvalRv.trackedUnexposed_of_outFrames_m262B hout,
        EvalRv.rCarryF_of_outFrames_m342 hw hc he hout hi.hiddenWf.1,
        EvalRv.synStep_of_outFrames_m372B hw hc he hout, hv,
        ⟨EvalRv.heldPinned_simple he hi.hiddenWf (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h),
          EvalRv.heldPinned2_simple he (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h)⟩⟩
  | intNeg hrv ho hsigned hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
        rvIntNeg_sim_framed_of_namespace η.injective hf hcs hty ho hsigned hinv hvars
      exact ⟨Ω', v, he, hi, hb, ht, .of_outFrames_eq hout,
        EvalRv.killCarry_of_outFrames hw hc he hout,
        EvalRv.trackedUncrossableX_of_outFrames_m58A hout,
        EvalRv.trackedUnexposed_of_outFrames_m262B hout,
        EvalRv.rCarryF_of_outFrames_m342 hw hc he hout hi.hiddenWf.1,
        EvalRv.synStep_of_outFrames_m372B hw hc he hout, hv,
        ⟨EvalRv.heldPinned_simple he hi.hiddenWf (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h),
          EvalRv.heldPinned2_simple he (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h)⟩⟩
  | binOpBit hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
        rvBinOpBit_sim_framed_of_namespace η.injective hf hcs hty ho₁ ho₂ hinv hvars
      exact ⟨Ω', v, he, hi, hb, ht, .of_outFrames_eq hout,
        EvalRv.killCarry_of_outFrames hw hc he hout,
        EvalRv.trackedUncrossableX_of_outFrames_m58A hout,
        EvalRv.trackedUnexposed_of_outFrames_m262B hout,
        EvalRv.rCarryF_of_outFrames_m342 hw hc he hout hi.hiddenWf.1,
        EvalRv.synStep_of_outFrames_m372B hw hc he hout, hv,
        ⟨EvalRv.heldPinned_simple he hi.hiddenWf (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h),
          EvalRv.heldPinned2_simple he (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h)⟩⟩
  | binOpBoolBit hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
        rvBinOpBoolBit_sim_framed_of_namespace η.injective hf hcs hty ho₁ ho₂ hinv hvars
      exact ⟨Ω', v, he, hi, hb, ht, .of_outFrames_eq hout,
        EvalRv.killCarry_of_outFrames hw hc he hout,
        EvalRv.trackedUncrossableX_of_outFrames_m58A hout,
        EvalRv.trackedUnexposed_of_outFrames_m262B hout,
        EvalRv.rCarryF_of_outFrames_m342 hw hc he hout hi.hiddenWf.1,
        EvalRv.synStep_of_outFrames_m372B hw hc he hout, hv,
        ⟨EvalRv.heldPinned_simple he hi.hiddenWf (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h),
          EvalRv.heldPinned2_simple he (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h)⟩⟩
  | binOpShift hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
        rvBinOpShift_sim_framed_of_namespace η.injective hf hcs hty ho₁ ho₂ hinv hvars
      exact ⟨Ω', v, he, hi, hb, ht, .of_outFrames_eq hout,
        EvalRv.killCarry_of_outFrames hw hc he hout,
        EvalRv.trackedUncrossableX_of_outFrames_m58A hout,
        EvalRv.trackedUnexposed_of_outFrames_m262B hout,
        EvalRv.rCarryF_of_outFrames_m342 hw hc he hout hi.hiddenWf.1,
        EvalRv.synStep_of_outFrames_m372B hw hc he hout, hv,
        ⟨EvalRv.heldPinned_simple he hi.hiddenWf (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h),
          EvalRv.heldPinned2_simple he (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h)⟩⟩
  | intCast hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
        rvIntCast_sim_framed_of_namespace η.injective hf hcs hty ho hinv hvars
      exact ⟨Ω', v, he, hi, hb, ht, .of_outFrames_eq hout,
        EvalRv.killCarry_of_outFrames hw hc he hout,
        EvalRv.trackedUncrossableX_of_outFrames_m58A hout,
        EvalRv.trackedUnexposed_of_outFrames_m262B hout,
        EvalRv.rCarryF_of_outFrames_m342 hw hc he hout hi.hiddenWf.1,
        EvalRv.synStep_of_outFrames_m372B hw hc he hout, hv,
        ⟨EvalRv.heldPinned_simple he hi.hiddenWf (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h),
          EvalRv.heldPinned2_simple he (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h)⟩⟩
  | boolCast hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
        rvBoolCast_sim_framed_of_namespace η.injective hf hcs hty ho hinv hvars
      exact ⟨Ω', v, he, hi, hb, ht, .of_outFrames_eq hout,
        EvalRv.killCarry_of_outFrames hw hc he hout,
        EvalRv.trackedUncrossableX_of_outFrames_m58A hout,
        EvalRv.trackedUnexposed_of_outFrames_m262B hout,
        EvalRv.rCarryF_of_outFrames_m342 hw hc he hout hi.hiddenWf.1,
        EvalRv.synStep_of_outFrames_m372B hw hc he hout, hv,
        ⟨EvalRv.heldPinned_simple he hi.hiddenWf (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h),
          EvalRv.heldPinned2_simple he (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h)⟩⟩
  | new hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, hout, hv, hp⟩ :=
        rvNew_sim_framed_of_namespace η.injective hf hcs hty ho hinv hvars
      exact ⟨Ω', v, he, hi, hb, ht, .of_outFrames_eq hout,
        EvalRv.killCarry_of_outFrames hw hc he hout,
        EvalRv.trackedUncrossableX_of_outFrames_m58A hout,
        EvalRv.trackedUnexposed_of_outFrames_m262B hout,
        EvalRv.rCarryF_of_outFrames_m342 hw hc he hout hi.hiddenWf.1,
        EvalRv.synStep_of_outFrames_m372B hw hc he hout, hv, hp⟩
  | fnPtr hrv =>
      rcases rvalue_sim_of_permutation η hbc₀ hinv hsym hup_r' with ⟨Ω', v, he, hi, hb, ht⟩ | habort
      · refine Or.inl ?_
        have he₀ := he
        subst hrv
        cases he with
        | fnPtr =>
            rename_i hv' hΩ'
            subst hv'; subst hΩ'
            exact ⟨_, _, he₀, hi, hb, ht, .of_outFrames_eq rfl,
              EvalRv.killCarry_of_outFrames hw hc he₀ rfl,
              EvalRv.trackedUncrossableX_of_outFrames_m58A rfl,
              EvalRv.trackedUnexposed_of_outFrames_m262B rfl,
              EvalRv.rCarryF_of_outFrames_m342 hw hc he₀ rfl hi.hiddenWf.1,
              EvalRv.synStep_of_outFrames_m372B hw hc he₀ rfl,
              consAnon_var_frozen (empty_payloads_var_frozen (by simp [varPayloads])) hvars,
              ⟨EvalRv.heldPinned_simple he₀ hi.hiddenWf (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h),
          EvalRv.heldPinned2_simple he₀ (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h)⟩⟩
        | op he' | mutBorrow he' | resBorrow he' | shrBorrowFresh he' | shrBorrowBorrow he'
        | shrBorrowLoan he' | boolNot he' | binOpArith he' | binOpCmp he' | binOpBoolCmp he'
        | intNot he' | intNeg he' | binOpBit he' | binOpBoolBit he' | binOpShift he'
        | intCast he' | boolCast he' | new he' => cases he'
      · subst hrv
        cases habort with
        | binOpAbort he' => cases he'

theorem rvalue_sim_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {rv : BC.Rvalue} {τ : BC.Ty} {Ω_r' : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hbc : BC.EvalRv D Δ.toBC Γ Ω.toBC rv τ Ω_r')
    (hsym : RvalueFnArgsSymbolFree rv)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hup_r' : ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ Ω_r'.bindings → γ ∉ τ'.lifetimes) :
    (∃ Ω' v, EvalRv D Δ Γ Ω rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBC = Ω_r' ∧ v.toBC = τ ∧ FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ Ω Ξ (Env.consAnon v Ω')) ∧
      (∀ L Φ, Env.TrackedUncrossableX D L Φ Ω →
        Env.TrackedUncrossableX D L Φ (Env.consAnon v Ω')) ∧
      (∀ L Φ, Env.TrackedUnexposed D L Φ Ω →
        Env.TrackedUnexposed D L Φ (Env.consAnon v Ω')) ∧
      (∀ (L : Finset Lifetime) (Ξ : BC.LftCtx),
        Env.RCarryF_m297A D Δ L Ξ Ω Ξ (Env.consAnon v Ω')) ∧
      Env.SynStep_m372B Ω (Env.consAnon v Ω') ∧
      (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧ Env.HeldPinned Γ [v] Ω' ∧
        Env.HeldPinned2 Γ [v] Ω') ∨
      EvalRvAbort D Δ Γ Ω rv := by
  simpa only [Equiv.coe_refl, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
    rvalue_sim_framed_of_permutation (Equiv.refl SymbolicId) hf hcs hty
      (by simpa only [Equiv.coe_refl, Env.toBCWithSymbolicIds_id] using hbc) hsym hinv hvars
      hup_r'

end BorrowCheck.LLBCA.Call
