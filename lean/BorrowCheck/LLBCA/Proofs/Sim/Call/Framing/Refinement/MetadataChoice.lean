module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RbHiddenEqRun418
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterAnchPhase
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealExitCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDrop
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXDrop
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackP3X
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CarryR262
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RunArrival
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RunNodeEq374
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitPhase
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndPhaseChains
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SoftSlots
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedCrossPromiseKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkAL
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkStepQ183
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkCarry191
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkLand285
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndKS294
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndFvh303
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkPromise321
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.OuterViewWalk247
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.CurAnchWalk211
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.CurAnchRun211
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersWalk252
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.WalkCovStart463
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.DestDG463
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SlotSafeEnd328
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PromSafeEnd333
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSyn349
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynEnd360
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynWalk360
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterMbSynEnd366
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.NfSynDepth372
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SlotInvEnd374
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RDepth342
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.P3DClose427
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrigCovStart466
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkRC625
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-! ### Gone at the end (round m49, w3; T3 of `Call.Env.pendingRunLanded_m49w3`) -/

/-- A mutable or virtual mutable loan head of a dropped value is one of the source, below a stack
    of erased hidden shared loans. -/
theorem Value.dropDeadHidden_loanHead_m49w3 :
    ∀ (v : Value) {κ : Lifetime}, v.dropDeadHidden.LoanAt [] κ → ∃ Q, v.LoanAt Q κ
  | .mutLoan _ _ _ _ _ _, _, h => by
      simp only [Value.dropDeadHidden] at h
      exact ⟨[], h⟩
  | .virtualMutLoan _ _ _ _ _, _, h => by
      rcases Value.loanAt_nil_iff_m46w3.mp h with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩
      · simp [Value.dropDeadHidden] at he
      · simp only [Value.dropDeadHidden, Value.virtualMutLoan.injEq] at he
        obtain ⟨rfl, rfl, -, rfl, rfl⟩ := he
        exact ⟨[], .inr ⟨_, _, _, _, .base rfl rfl⟩⟩
  | .shrLoan false _ none w, _, h => by
      obtain ⟨Q, hQ⟩ := Value.dropDeadHidden_loanHead_m49w3 w h
      refine ⟨.loan :: Q, ?_⟩
      rcases hQ with ⟨_, _, _, _, _, hr⟩ | ⟨_, _, _, _, hr⟩
      · exact .inl ⟨_, _, _, _, _, .shrLoan rfl rfl hr⟩
      · exact .inr ⟨_, _, _, _, .shrLoan rfl rfl hr⟩
  | .lit .., _, h | .fnPtr .., _, h | .resLoan .., _, h | .resBorrow .., _, h
  | .activatedResLoan .., _, h | .activatedResBorrow .., _, h | .cyclicResLoan .., _, h
  | .cyclicResBorrow .., _, h | .var .., _, h | .tuple .., _, h | .mutBorrow .., _, h
  | .pinnedMutBorrow .., _, h | .deadMutBorrow _ _ _ _ _ none, _, h
  | .deadMutBorrow _ _ _ _ _ (some _), _, h | .cyclicMutLoan .., _, h
  | .cyclicMutBorrow .., _, h | .fakeMutLoan .., _, h | .shrLoan false _ (some _) _, _, h
  | .shrLoan true _ _ _, _, h | .shrBorrow .., _, h | .deadShrBorrow _ _ _ none, _, h
  | .deadShrBorrow _ _ _ (some _), _, h | .box _, _, h | .adt .., _, h | .bot none _, _, h
  | .bot (some _) _, _, h | .ifThenElse .., _, h | .variants .., _, h => by
      simp [Value.dropDeadHidden, Value.loanAt_nil_iff_m46w3] at h

/-- Round m359B: **a slot head of a dropped value is one of the source** (any slot head,
    `Value.SlotHead_m48w3`), below a stack of erased hidden shared loans: the closing drop keeps
    every slot head's constructor and keys. -/
theorem Value.dropDeadHidden_slotHead_m359B :
    ∀ (v : Value) {κ : Lifetime}, v.dropDeadHidden.SlotHead_m48w3 κ → ∃ Q, v.SlotLoanAt_m47w3 Q κ
  | .mutLoan _ _ _ _ _ _, _, h | .resBorrow .., _, h | .cyclicResLoan .., _, h => by
      simp only [Value.dropDeadHidden] at h
      exact ⟨[], _, .base rfl rfl, h⟩
  | .virtualMutLoan _ _ _ _ _, _, h => by
      simp only [Value.dropDeadHidden] at h
      rcases h.cases_m359B with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, h⟩
      · cases h
      · cases h
        exact ⟨[], _, .base rfl rfl, .inl (.inr ⟨_, _, _, _, .base rfl rfl⟩)⟩
      · cases h
      · cases h
      · cases h
  | .resLoan .., _, h => by
      simp only [Value.dropDeadHidden] at h
      rcases h.cases_m359B with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, h, hκ⟩ | ⟨_, _, _, _, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, h⟩
      · cases h
      · cases h
      · cases h
        exact ⟨[], _, .base rfl rfl, .inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, hκ⟩)⟩
      · cases h
      · cases h
  | .shrLoan false _ none w, _, h => by
      obtain ⟨Q, n, hr, hn⟩ := Value.dropDeadHidden_slotHead_m359B w h
      exact ⟨.loan :: Q, n, .shrLoan rfl rfl hr, hn⟩
  | .lit .., _, h | .fnPtr .., _, h
  | .activatedResLoan .., _, h | .activatedResBorrow .., _, h
  | .cyclicResBorrow .., _, h | .var .., _, h | .tuple .., _, h | .mutBorrow .., _, h
  | .pinnedMutBorrow .., _, h | .deadMutBorrow _ _ _ _ _ none, _, h
  | .deadMutBorrow _ _ _ _ _ (some _), _, h | .cyclicMutLoan .., _, h
  | .cyclicMutBorrow .., _, h | .fakeMutLoan .., _, h | .shrLoan false _ (some _) _, _, h
  | .shrLoan true _ _ _, _, h | .shrBorrow .., _, h | .deadShrBorrow _ _ _ none, _, h
  | .deadShrBorrow _ _ _ (some _), _, h | .box _, _, h | .adt .., _, h | .bot none _, _, h
  | .bot (some _) _, _, h | .ifThenElse .., _, h | .variants .., _, h => by
      simp [Value.dropDeadHidden, Value.SlotHead_m48w3, Value.loanAt_nil_iff_m46w3] at h

/-- The metadata End keeps a mutable or virtual mutable loan head and its initial lifetime. -/
theorem Value.EndLifetimes.loanHead_back_m49w3 {D : BC.DeclCtx} {Γ : BC.LftCtx} {r r' : Value}
    {κ : Lifetime} (h : Value.EndLifetimes D Γ r r') (h' : r'.LoanAt [] κ) : r.LoanAt [] κ := by
  rcases Value.loanAt_nil_iff_m46w3.mp h' with ⟨vis, ℓ, α, τ_f, τs, rfl⟩ | ⟨α, w, τ_f, τs, rfl⟩
  · cases h with
    | mutLoan h₁ h₂ =>
        subst h₁
        simp only [Value.mutLoan.injEq] at h₂
        obtain ⟨rfl, rfl, rfl, rfl, -, -⟩ := h₂
        exact Value.loanAt_nil_iff_m46w3.mpr (.inl ⟨_, _, _, _, _, rfl⟩)
    | _ => contradiction
  · cases h with
    | virtualMutLoan h₁ h₂ =>
        subst h₁
        simp only [Value.virtualMutLoan.injEq] at h₂
        obtain ⟨rfl, rfl, -, -, -⟩ := h₂
        exact Value.loanAt_nil_iff_m46w3.mpr (.inr ⟨_, _, _, _, rfl⟩)
    | _ => contradiction

/-! ### The shape of an End phase (round m49, w3; T1 of `Call.Env.pendingRunLanded_m49w3`) -/

/-- Proof-only (round m49, w3): **same frame layout and binders**. -/
def Env.Shape_m49w3 (Ω Ω' : Env) : Prop :=
  Ω.frames = Ω'.frames ∧ Ω.bindings.map Prod.fst = Ω'.bindings.map Prod.fst

theorem Env.Shape_m49w3.refl (Ω : Env) : Env.Shape_m49w3 Ω Ω := ⟨rfl, rfl⟩

theorem Env.Shape_m49w3.trans {Ω Ω₁ Ω₂ : Env} (h₁ : Env.Shape_m49w3 Ω Ω₁)
    (h₂ : Env.Shape_m49w3 Ω₁ Ω₂) : Env.Shape_m49w3 Ω Ω₂ :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- A write keeps the shape. -/
theorem _root_.BorrowCheck.LLBCA.EnvWrite.shape_m49w3 {Ω Ω' : Env} {π : Path} {v : Value} (hw : EnvWrite Ω π v Ω') :
    Env.Shape_m49w3 Ω Ω' := by
  cases hw with
  | base _ _ hΩ =>
      subst hΩ
      refine ⟨(Env.frames_update _ _ _).symm, ?_⟩
      rcases h : Ω.bindings[π.pos]? with _ | ⟨b, w⟩
      · rw [Env.bindings_update_of_none _ _ _ h]
      · obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp h
        rw [Env.bindings_update _ _ _ h, List.map_set]
        apply List.ext_getElem?
        intro n
        rw [List.getElem?_set]
        split
        · rename_i hn
          subst hn
          rw [List.getElem?_eq_getElem hlt] at h
          simp [hlt, Option.some.inj h]
        · rfl

/-- Enlarging the cyclic sets keeps the shape. -/
theorem _root_.BorrowCheck.LLBCA.EnlargeCyclicSets.shape_m49w3 {Γ : BC.LftCtx} {Ω Ω' : Env} (h : EnlargeCyclicSets Γ Ω Ω') :
    Env.Shape_m49w3 Ω Ω' := by
  induction h with
  | refl => exact .refl _
  | tail _ hlast ih =>
      cases hlast with
      | mutable _ _ _ _ hw₀ hw₁ => exact (ih.trans hw₀.shape_m49w3).trans hw₁.shape_m49w3
      | reserved _ _ _ _ hw₀ hw₁ => exact (ih.trans hw₀.shape_m49w3).trans hw₁.shape_m49w3

/-- **A runtime step of `Reorg-EndLifetimes` keeps the shape.** -/
theorem _root_.BorrowCheck.LLBCA.DirectReorgEnd.shape_m49w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hs : DirectReorgEnd D Δ Ξ Ω Ω') : Env.Shape_m49w3 Ω Ω' := by
  cases hs with
  | deadMutBorrow _ hw => exact hw.shape_m49w3
  | pinnedMutBorrowReset _ _ hw => exact hw.shape_m49w3
  | deadShrBorrow _ hw => exact hw.shape_m49w3
  | shrBorrowKeep _ _ _ hw => exact hw.shape_m49w3
  | shrBorrowKill _ _ hw => exact hw.shape_m49w3
  | shrLoan _ _ hw => exact hw.shape_m49w3
  | mutBorrowKeep _ _ _ hw => exact hw.shape_m49w3
  | mutBorrowKill _ _ _ _ _ hw₀ _ _ _ hw₁ => exact hw₀.shape_m49w3.trans hw₁.shape_m49w3
  | virtualMutLoan _ _ _ _ _ _ hw => exact hw.shape_m49w3
  | fakeMutLoan _ _ hw => exact hw.shape_m49w3
  | cyclicMutBorrowKeep _ hw => exact hw.shape_m49w3
  | cyclicMutLoan _ _ hw => exact hw.shape_m49w3
  | mutBorrowCyclic _ _ _ _ _ hw => exact hw.shape_m49w3
  | pinnedMutBorrowKill _ _ _ _ _ hw₀ _ _ _ hw₁ => exact hw₀.shape_m49w3.trans hw₁.shape_m49w3
  | pinnedMutBorrowCyclic _ _ _ _ _ hw => exact hw.shape_m49w3
  | cyclicMutBorrow _ _ _ hw₀ _ _ _ hw₁ => exact hw₀.shape_m49w3.trans hw₁.shape_m49w3
  | resBorrowKeep _ _ _ hw => exact hw.shape_m49w3
  | resBorrowActivate _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw₀ hw₁ =>
      exact hw₀.shape_m49w3.trans hw₁.shape_m49w3
  | resBorrowCyclic _ _ _ _ _ _ _ _ _ _ _ hw => exact hw.shape_m49w3
  | cyclicResBorrow _ _ _ _ _ _ hw₀ hw₁ => exact hw₀.shape_m49w3.trans hw₁.shape_m49w3
  | cyclicResBorrowMutReturn _ _ _ _ _ _ _ _ _ _ hw => exact hw.shape_m49w3
  | cyclicResBorrowKeep _ _ _ hw => exact hw.shape_m49w3
  | activatedResBorrow _ _ _ hw => exact hw.shape_m49w3
  | resLoanKeep _ _ _ hw => exact hw.shape_m49w3
  | activatedResLoan _ _ _ hw => exact hw.shape_m49w3
  | enlargeCyclicSets h => exact h.shape_m49w3

theorem _root_.BorrowCheck.LLBCA.ReorgEnd.shape_m49w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (h : ReorgEnd D Δ Ξ Ω Ω') : Env.Shape_m49w3 Ω Ω' := by
  induction h with
  | refl => exact .refl _
  | tail _ hlast ih => exact ih.trans hlast.shape_m49w3

theorem _root_.BorrowCheck.LLBCA.ShrEnvEnd.shape_m49w3 {Ξ : BC.LftCtx} {Ω Ω' : Env} (h : ShrEnvEnd Ξ Ω Ω') :
    Env.Shape_m49w3 Ω Ω' := by
  induction h with
  | refl => exact .refl _
  | tail _ hlast ih =>
      cases hlast with
      | kill _ _ hw => exact ih.trans hw.shape_m49w3

/-- The metadata End keeps the shape. -/
theorem _root_.BorrowCheck.LLBCA.Env.EndLifetimes.shape_m49w3 {D : BC.DeclCtx} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Ξ Ω Ω') : Env.Shape_m49w3 Ω Ω' := by
  refine ⟨h.1, ?_⟩
  have key : ∀ {xs ys : List (BC.Binder × Value)},
      List.Forall₂ (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D (Env.hctx Ξ Ω) p.2 p'.2) xs ys →
      xs.map Prod.fst = ys.map Prod.fst := by
    intro xs ys hf
    induction hf with
    | nil => rfl
    | cons hh _ ih => simp only [List.map_cons, hh.1, ih]
  exact key h.2.1

/-- The closing drop keeps the shape. -/
theorem Env.dropDeadHidden_shape_m49w3 (Ω : Env) : Env.Shape_m49w3 Ω Ω.dropDeadHidden :=
  ⟨(Env.frames_dropDeadHidden Ω).symm, by simp [Env.bindings_dropDeadHidden, List.map_map,
    Function.comp_def]⟩

/-- The binders at an index agree between environments of the same shape. -/
theorem Env.Shape_m49w3.binder {Ω Ω' : Env} (h : Env.Shape_m49w3 Ω Ω') {i : Nat} {b b' : BC.Binder}
    {v v' : Value} (hb : Ω.bindings[i]? = some (b, v)) (hb' : Ω'.bindings[i]? = some (b', v')) :
    b = b' := by
  have h₁ : (Ω.bindings.map Prod.fst)[i]? = some b := by simp [List.getElem?_map, hb]
  have h₂ : (Ω'.bindings.map Prod.fst)[i]? = some b' := by simp [List.getElem?_map, hb']
  rw [h.2, h₂] at h₁
  exact (Option.some.inj h₁).symm

/-- Round m359B: **the metadata End keeps a slot head and its key** (every End rule keeps the
    constructor and the initial / reservation lifetimes of a slot node). -/
theorem Value.EndLifetimes.slotHead_back_m359B {D : BC.DeclCtx} {Γ : BC.LftCtx} {r r' : Value}
    {κ : Lifetime} (h : Value.EndLifetimes D Γ r r') (h' : r'.SlotHead_m48w3 κ) :
    r.SlotHead_m48w3 κ := by
  rcases h'.cases_m359B with ⟨vis, ℓ, α, τ_f, τs, rfl⟩ | ⟨α, w, τ_f, τs, rfl⟩ |
    ⟨res, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, hκ⟩ | ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, rfl⟩ |
    ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, rfl⟩
  · exact .inl (Value.EndLifetimes.loanHead_back_m49w3 h
      (Value.loanAt_nil_iff_m46w3.mpr (.inl ⟨_, _, _, _, _, rfl⟩)))
  · exact .inl (Value.EndLifetimes.loanHead_back_m49w3 h
      (Value.loanAt_nil_iff_m46w3.mpr (.inr ⟨_, _, _, _, rfl⟩)))
  · cases h with
    | resLoan h₁ h₂ =>
        subst h₁
        cases h₂
        exact .inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, hκ⟩)
    | _ => contradiction
  · cases h with
    | cyclicResLoan h₁ h₂ =>
        subst h₁
        cases h₂
        exact .inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl⟩))
    | _ => contradiction
  · cases h with
    | resBorrow h₁ h₂ =>
        subst h₁
        cases h₂
        exact .inr (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩))
    | _ => contradiction

/-- **Gone at the end** (T3): after the metadata End and the closing drop of an End phase whose
    run ends with no lifetime of the run context (`hnone`), no slot node (`Value.SlotHead_m48w3`)
    keyed by a dead lifetime is left anywhere (`Value.noLifetimeFor` asks every mutable / virtual
    mutable loan's initial lifetime, every reserved loan's reservation and borrow lifetimes, every
    cyclic reserved loan's and reserved borrow's key live). Round m359B: every slot node, not only
    mutable loans (the tightened "gone" of `Env.LandingSlot`, correction C2). -/
theorem Env.goneAtEnd_m49w3 {D : BC.DeclCtx} {Γk : BC.LftCtx} {Ω_f Ω' : Env}
    (hnone : Ω_f.noLifetimeFor Γk) (hmeta : Env.EndLifetimes D Γk Ω_f Ω') {κ : Lifetime}
    (hdead : BC.LftDead (Env.hctx Γk Ω_f) (some κ)) {i : Nat} {b : BC.Binder} {r : Value}
    (hb : Ω'.dropDeadHidden.bindings[i]? = some (b, r)) (P : PathElems) :
    ¬ r.SlotLoanAt_m47w3 P κ := by
  intro hl
  rw [Env.bindings_dropDeadHidden, List.getElem?_map] at hb
  obtain ⟨⟨b', r'⟩, hb', he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨n, hrn, hn⟩ := hl
  obtain ⟨Q', u', hru, hd⟩ := Read.dropDeadHidden_reflect r' hrn
  have hQ : ∃ Q, r'.SlotLoanAt_m47w3 Q κ := by
    rcases hd with rfl | rfl
    · obtain ⟨Q, m, hm, hm0⟩ := Value.dropDeadHidden_slotHead_m359B u' hn
      exact ⟨Q' ++ Q, m, hru.append hm, hm0⟩
    · exact ⟨Q', _, hru, hn⟩
  obtain ⟨Q, m, hm, hm0⟩ := hQ
  obtain ⟨⟨b₀, r₀⟩, hsrc, -, hR⟩ := List.Forall₂.exists_of_getElem?_right hmeta.2.1 hb'
  obtain ⟨m₀, hm₀, hrel⟩ := Value.EndLifetimes.read_back_tu Q hR hm
  have h0 := Value.EndLifetimes.slotHead_back_m359B hrel hm0
  have hnl := Env.noLifetimeFor_read hnone
    (EnvRead.of_binding_m47w3 (p := ⟨i, Q⟩) hsrc hm₀)
  rcases h0.cases_m359B with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, hκ | hκ⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · simp only [Value.noLifetimeFor] at hnl
    exact hdead.not_live hnl.1
  · simp only [Value.noLifetimeFor] at hnl
    exact hdead.not_live hnl.1
  · subst hκ
    simp only [Value.noLifetimeFor] at hnl
    exact hdead.not_live hnl.1
  · subst hκ
    simp only [Value.noLifetimeFor] at hnl
    exact hdead.not_live hnl.2.2.1
  · simp only [Value.noLifetimeFor] at hnl
    exact hdead.not_live hnl.1
  · simp only [Value.noLifetimeFor] at hnl
    exact hdead.not_live hnl.1

theorem dropDeadHidden_outFrames (Ω : Env) :
    Ω.dropDeadHidden.outFrames = Ω.outFrames.dropDeadHidden := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v => exact ih

theorem dropDeadHidden_outer_frozen {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterFramesFrozen Γ Ω) : Env.OuterFramesFrozen Γ Ω.dropDeadHidden :=
  h.dropDeadHidden

theorem cleanup_caller_provenance {Ω Ω' : Env}
    (h : Ω'.outFrames = Ω.outFrames.dropDeadHidden) :
    Ω'.outFrames.toBC = Ω.outFrames.toBC ∧
      ∀ Γ₀, Env.OuterFramesFrozen Γ₀ Ω.outFrames →
        Env.OuterFramesFrozen Γ₀ Ω'.outFrames := by
  rw [h]
  exact ⟨Env.toBC_dropDeadHidden _, fun _ hf => dropDeadHidden_outer_frozen hf⟩

theorem iterate_outFrames_dropDeadHidden (k : Nat) (Ω : Env) :
    Env.outFrames^[k] Ω.dropDeadHidden = (Env.outFrames^[k] Ω).dropDeadHidden := by
  induction k generalizing Ω with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, dropDeadHidden_outFrames, ih]

/-- The caller kill-steps in a thawed reference context, read as `Env.KillStepsOutside` in the
    thawed typing context (both frozen sets are empty). -/
theorem Env.CallerKillSteps.toOutside {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ Θ : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} (h : Env.CallerKillSteps D Δ Ξ.thaw F Θ Ω) :
    Env.KillStepsOutside D Δ Θ.thaw F [] Ω :=
  h.mono_ctx (by rw [BC.LftCtx.extend_nil_nil]; exact BC.Ctx.Le.thaw_self Θ)
    fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩

/-- The converse of `Env.CallerKillSteps.toOutside`. -/
theorem Env.KillStepsOutside.toCaller {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ Θ : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} (h : Env.KillStepsOutside D Δ Θ.thaw F [] Ω) :
    Env.CallerKillSteps D Δ Ξ.thaw F Θ Ω :=
  Env.CallerKillSteps.mono_ctx (Γ := Θ.thaw) (Θ := Θ.thaw.extend [] [])
    (by rw [BC.LftCtx.extend_nil_nil]; exact BC.Ctx.Le.of_thaw Θ)
    (fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩) h

/-- The outer-view kill-steps across the closing drop of the dead hidden loans (twin of
    `Env.KillStepsOutside.dropDeadHidden`): the drop keeps the mutable borrows and the BC views
    of their contents. -/
theorem Env.CallerKillStepsV.dropDeadHidden {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P : Lifetime → Lifetime → Prop} {Θ : BC.LftCtx} {Ω : Env}
    (h : Env.CallerKillStepsV D Δ P Θ Ω) : Env.CallerKillStepsV D Δ P Θ Ω.dropDeadHidden := by
  refine Env.CallerKillStepsV.transport (fun {π'} {ℓ α₀ a τ_p_0 τ_p c} hr hnv hout _ => ?_) h
  obtain ⟨p, Q⟩ := π'
  obtain ⟨root', hl, hrd⟩ : ∃ r, Ω.dropDeadHidden.lookup p = some r ∧
      Read r Q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p c) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  have hget : ∃ b r, Ω.bindings[p]? = some (b, r) ∧ root' = r.dropDeadHidden := by
    simp only [Env.lookup, Env.bindings_dropDeadHidden, List.getElem?_map] at hl
    obtain ⟨⟨b, r⟩, hbr, hroot⟩ := Option.map_eq_some_iff.mp
      (Option.map_map _ _ _ ▸ hl)
    exact ⟨b, r, hbr, by simpa using hroot.symm⟩
  obtain ⟨b, r, hbr, rfl⟩ := hget
  have hgetD : Ω.dropDeadHidden.bindings[p]? = some (b, r.dropDeadHidden) := by
    simp [Env.bindings_dropDeadHidden, hbr]
  have hlr : Ω.lookup p = some r := by simp [Env.lookup, hbr]
  obtain ⟨Q', u', hr', hcorr, hu⟩ := Read.dropDeadHidden_corr Q hrd
  obtain ⟨c', rfl, hcc⟩ : ∃ c', u' = .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p c' ∧
      c.toBC = c'.toBC := by
    rcases hu with hu | ⟨hu, hx⟩
    · exact ⟨c, hu.symm, rfl⟩
    · cases u' with
      | mutBorrow =>
          simp only [Value.dropDeadHidden, Value.mutBorrow.injEq] at hu
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hu
          exact ⟨_, rfl, Value.toBC_dropDeadHidden _⟩
      | shrLoan vis ℓ' a' w =>
          cases vis with
          | false =>
              cases a' with
              | none => exact absurd rfl (hx ℓ' w)
              | some => simp [Value.dropDeadHidden] at hu
          | true => cases a' with | none | some _ => simp [Value.dropDeadHidden] at hu
      | bot v => cases v with | _ => simp [Value.dropDeadHidden] at hu
      | _ => simp [Value.dropDeadHidden] at hu
  have hout₀ : Ω.OutsideCurFrame ⟨p, Q'⟩ := by
    unfold Env.OutsideCurFrame at hout ⊢
    simpa using hout
  have hnv₀ : ¬ Ω.VisiblePath ⟨p, Q'⟩ := by
    rintro ⟨x, v, hv, hvis⟩
    rw [hbr] at hv
    cases hv
    exact hnv ⟨x, r.dropDeadHidden, hgetD, hcorr.visibleAlong_iff.mp hvis⟩
  exact ⟨⟨p, Q'⟩, c', .base hlr hr', hcc, hnv₀, hout₀⟩

/-- The outer-view kill-steps across the metadata End (twin of `Env.KillStepsOutside.endRel`):
    the mutable borrows keep their current lifetime, and their contents follow the End. -/
theorem Env.CallerKillStepsV.endRel {D : BC.DeclCtx} {Δ : TyVarCtx}
    {P : Lifetime → Lifetime → Prop} {Ξ K : BC.LftCtx} {Ω Ω' : Env} (hD : D.WellFormed)
    (h : Env.CallerKillStepsV D Δ P K Ω) (hend : Env.EndRel D Ξ Ω Ω')
    (hdead : ∀ a, BC.LftDead Ξ (some a) → BC.LftDead K (some a))
    (hsrc : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      w.noLifetimeFor Ξ ∧ w.toBC.WellFormed D Δ.toBC ∧ τ_p.WellFormed D Δ.toBC) :
    Env.CallerKillStepsV D Δ P K Ω' := by
  intro π_b ℓ α₀ a τ_p_0 τ_p w' hr hnv hout hP
  obtain ⟨src, hsrc', hendv⟩ := Env.EndRel.read_right hend hr
  obtain ⟨σ_p_0, σ_p, w, rfl, -, hendp, hendc⟩ := hendv.mutBorrow_right_inv
  have hout₀ : Ω.OutsideCurFrame π_b := by
    unfold Env.OutsideCurFrame at hout ⊢
    rwa [Env.curFrame_bindings_length_of_frames hend.1]
  have h₂ := h π_b ℓ α₀ a σ_p_0 σ_p w hsrc' (fun hv => hnv ((Env.EndRel.visiblePath_iff hend π_b).mpr hv))
    hout₀ hP
  obtain ⟨hnone, hwc, hwp⟩ := hsrc π_b ℓ α₀ (some a) σ_p_0 σ_p w hsrc'
  have hctx := BC.EndCtx.of_dead (K := K) hdead
  have hendw := hendc.toBC_of_noLifetimeFor hnone
  have hk : BC.Ctx.Le (K.killOpt (Ξ.endLft (some a))) (K.killOpt (some a)) := by
    by_cases hd : BC.LftDead Ξ (some a)
    · rw [show Ξ.endLft (some a) = none from if_pos hd]
      exact BC.Ctx.Le.kill_self K (some a)
    · rw [show Ξ.endLft (some a) = some a from if_neg hd]
      exact BC.Ctx.Le.refl _
  unfold HasType
  exact (BC.Subtype.endLifetimesCtx hD (hctx.kill (some a)) h₂ hwc hendw hendp
    hwp.closed).mono hk

/-- **The carry across the closing drop of the dead hidden loans.** -/
theorem Env.KillCarry.dropDeadHidden {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} (Ω : Env) : Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω.dropDeadHidden := by
  refine Env.KillCarry.ofOld ⟨fun k F _ hk => ?_, fun k F _ hk => ?_, ?_,
    .ofReal (Env.KillStepsCarryV.of_pairs_m290B fun k _ _ hk => ?_), ?_⟩
    (Env.OuterFormsCarry.touch_TODO (.dropDeadHidden Ω))
  case refine_5 =>
    /- the anchor carry (round m167B): the drop keeps the BC views and initial lifetimes, and is
       the identity on the peeled roots (`Value.peelW_dropDeadHidden_m155I`) -/
    refine Env.AnchCarryP_m155I.of_bindingsRel_m167B (Env.frames_dropDeadHidden Ω).symm
      (fun i _ => ?_) (fun p hp => by rwa [Env.anchors, Env.folds_dropDeadHidden])
    rw [Env.bindings_dropDeadHidden, List.getElem?_map]
    cases Ω.bindings[i]? with
    | none => exact .none
    | some p =>
        refine .some ⟨rfl, ?_, fun G _ hG => ?_⟩
        · rw [Value.toBC_dropDeadHidden, Value.initLfts_dropDeadHidden]
        · unfold Value.AnchStoredP_m155I at hG ⊢
          rwa [Value.peelW_dropDeadHidden_m155I]
  rotate_right 2
  · refine Env.FrzCarry.of_bindings (Env.frames_dropDeadHidden Ω).symm (fun i => ?_)
      (fun p hp => by rwa [Env.anchors, Env.folds_dropDeadHidden])
    rw [Env.bindings_dropDeadHidden, List.getElem?_map]
    cases Ω.bindings[i]? with
    | none => exact .none
    | some p => exact .some ⟨rfl, (Value.initLfts_dropDeadHidden p.2).le⟩
  · simp only [Env.hctx_dropDeadHidden]
    rw [iterate_outFrames_dropDeadHidden]
    exact hk.dropDeadHidden
  · simp only [Env.hctx_dropDeadHidden]
    rw [iterate_outFrames_dropDeadHidden]
    exact Env.KillStepsOutside.toCaller (Env.KillStepsOutside.dropDeadHidden hk.toOutside)
  · simp only [Env.hctx_dropDeadHidden]
    rw [iterate_outFrames_dropDeadHidden]
    exact hk.dropDeadHidden

theorem Env.EndRel.iterate_outFrames {D : BC.DeclCtx} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndRel D Ξ Ω Ω') (k : Nat) :
    Env.EndRel D Ξ (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω') := by
  induction k generalizing Ω Ω' with
  | zero => exact h
  | succ k ih =>
      simp only [Function.iterate_succ_apply]
      exact ih h.outFrames

/-- **The carry across the metadata End of Reorg-EndLifetimes**, in the context of the run: the
    lifetimes it ends are dead there, and the contents it rewrites store no lifetime it ends. -/
theorem Env.KillCarry.endLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env} {allowDead : Bool} (hD : D.WellFormed)
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Ξ Ω) ∅ allowDead)
    (hnone : Ω.noLifetimeFor Ξ) (hend : Env.EndLifetimes D Ξ Ω Ω') (hL : ∀ k, L k ⊆ Ξ.live) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  have hrel : Env.EndRel D (Env.hctx Ξ Ω) Ω Ω' :=
    ⟨(Env.EndLifetimes.iff_hctx.mp hend).1, (Env.EndLifetimes.iff_hctx.mp hend).2.1⟩
  refine Env.KillCarry.ofOld
    ⟨fun k F _ hk => ?_, fun k F _ hk => ?_, fun k F hF hk x v' hm => ?_,
    .ofReal (Env.KillStepsCarryV.of_pairs_m290B fun k _ _ hk => ?_), fun k F hF hb hA => ?_⟩
    (Env.OuterFormsCarry.touch_TODO (.endLifetimes hD hwf hnone hend hL))
  case refine_5 =>
    /- the anchor carry (round m167B): a root of `Ω'` is the metadata End of one of `Ω`, which
       adds no BC lifetime (`Value.EndLifetimes.outerLifetimes_subset`) and keeps the peeled
       per-root form; the reached lifetimes of a live set are kept -/
    have hreach : Ω'.reach F = Ω.reach F := Env.EndLifetimes.reach_eq hend (hF.trans (hL k))
    have back : ∀ x v', (BC.Binder.named x, v') ∈ (Env.outFrames^[k + 1] Ω').bindings →
        ∃ v, (BC.Binder.named x, v) ∈ (Env.outFrames^[k + 1] Ω).bindings ∧
          v.noLifetimeFor (Env.hctx Ξ Ω) ∧ v.EndLifetimes D (Env.hctx Ξ Ω) v' := by
      intro x v' hm
      obtain ⟨i, hi, hget'⟩ := Env.mem_iterate_outFrames_iff_m167B.mp hm
      rw [← Env.outOffset_of_frames_m167B (k + 1) hend.left] at hi
      have hr := List.Forall₂.getElem?_rel hend.2.1 i
      rw [hget'] at hr
      generalize hg : Ω.bindings[i]? = a at hr
      cases hr with
      | @some p p' hp =>
          obtain ⟨b, v⟩ := p
          obtain ⟨hb', hv⟩ := hp
          simp only at hb' hv
          subst hb'
          exact ⟨v, Env.mem_iterate_outFrames_iff_m167B.mpr ⟨i, hi, hg⟩,
            hnone _ (List.mem_of_getElem? hg), hv⟩
    refine ⟨fun x v' hm => ?_, fun x v' hm => ?_⟩
    · obtain ⟨v, hv, hn, he⟩ := back x v' hm
      rw [hreach]
      exact (he.outerLifetimes_subset hn).trans (hb x v hv)
    · obtain ⟨v, hv, -, he⟩ := back x v' hm
      rw [hreach]
      exact (hA x v hv).endLifetimes_m167B he
  rotate_right 2
  · obtain ⟨-, hb⟩ := Env.EndRel.iterate_outFrames hrel (k + 1)
    obtain ⟨i, hi', hi⟩ := List.getElem_of_mem hm
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hb
    have hi₀ : i < (Env.outFrames^[k + 1] Ω).bindings.length := hlen ▸ hi'
    obtain ⟨hx, hv⟩ := hget i hi₀ hi'
    simp only [List.get_eq_getElem, hi] at hx hv
    rw [Env.EndLifetimes.reach_eq hend (hF.trans (hL k)), hv.initLfts_eq]
    exact hk x _ (by rw [← hx]; exact List.getElem_mem hi₀)
  · simp only [Env.EndLifetimes.hctx_eq_of_live (Γ' := Ξ.thaw) hend rfl]
    refine hk.endRel hD (Env.EndRel.iterate_outFrames hrel k)
      (fun _ hd => (Env.hctx_le_thaw Ξ Ω).lftDead hd) ?_
    intro π_b ℓ α₀ α τ_p_0 τ_p w hr
    obtain ⟨π', hr'⟩ := EnvRead.of_iterate_outFrames k hr
    have hn := Env.noLifetimeFor_read hnone hr'
    simp only [Value.noLifetimeFor] at hn
    have hv := Env.wellFormed_read_at hwf hr'
    exact ⟨hn.2.2, (hv.2.2.2.1.weak hD).toBCWF, hv.2.2.2.2⟩
  swap
  · simp only [Env.EndLifetimes.hctx_eq_of_live (Γ' := Ξ.thaw) hend rfl]
    exact hk.endRel hD (Env.EndRel.iterate_outFrames hrel k)
      (fun p hp => hwf p (Env.mem_bindings_of_mem_iterate_outFrames _ hp))
      (fun p hp => Value.noLifetimeFor.hctx_iff_hctx.mp
        (hnone p (Env.mem_bindings_of_mem_iterate_outFrames _ hp)))
      (Env.hctx_thaw_le Ξ Ω) (Env.hctx_le_thaw Ξ Ω)
  simp only [Env.EndLifetimes.hctx_eq_of_live (Γ' := Ξ.thaw) hend rfl]
  refine Env.KillStepsOutside.toCaller
    (Env.KillStepsOutside.endRel hD hk.toOutside (Env.EndRel.iterate_outFrames hrel k)
    (fun _ hd => ?_) ?_)
  · rw [BC.LftCtx.extend_nil_nil]
    exact ((Env.hctx_le_thaw Ξ Ω).trans (BC.Ctx.Le.thaw_self _)).lftDead hd
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr
  obtain ⟨π', hr'⟩ := EnvRead.of_iterate_outFrames k hr
  have hn := Env.noLifetimeFor_read hnone hr'
  simp only [Value.noLifetimeFor] at hn
  have hv := Env.wellFormed_read_at hwf hr'
  exact ⟨hn.2.2, (hv.2.2.2.1.weak hD).toBCWF, hv.2.2.2.2⟩

/-! ### The pending kill-steps across the metadata End and the closing drop (round m40, w3) -/

/-- **The pending caller kill-steps across the metadata End** (twin of
    `Env.KillStepsOutside.endRel`, round m40): positions are kept, a pending subject stays
    pending. -/
theorem Env.CallerKillStepsQ.endRel_m40w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ Θ : BC.LftCtx}
    {F : Finset Lifetime} {Pd : Path → Prop} {Ω Ω' : Env} (hD : D.WellFormed)
    (h : Env.CallerKillStepsQ D Δ Γ F Θ Pd Ω) (hend : Env.EndRel D Ξ Ω Ω')
    (hdead : ∀ a, BC.LftDead Ξ (some a) → BC.LftDead Θ (some a))
    (hsrc : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      w.noLifetimeFor Ξ ∧ w.toBC.WellFormed D Δ.toBC ∧ τ_p.WellFormed D Δ.toBC) :
    Env.CallerKillStepsQ D Δ Γ F Θ Pd Ω' := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w' hr hnv hout hF hfr hfold
  obtain ⟨src, hsrc', hendv⟩ := hend.read_right hr
  obtain ⟨σ_p_0, σ_p, w, rfl, -, hendp, hendc⟩ := hendv.mutBorrow_right_inv
  have hout₀ : Ω.OutsideCurFrame π_b := by
    unfold Env.OutsideCurFrame at hout ⊢
    rwa [Env.curFrame_bindings_length_of_frames hend.1]
  obtain ⟨h₁, h₂⟩ := h π_b ℓ α₀ α σ_p_0 σ_p w hsrc'
    (fun hv => hnv ((hend.visiblePath_iff π_b).mpr hv)) hout₀ hF hfr
    (hfold.imp_right fun hn hi => hn (hend.insideFoldedHiding hi))
  obtain ⟨hnone, hwc, hwp⟩ := hsrc π_b ℓ α₀ α σ_p_0 σ_p w hsrc'
  have hctx := BC.EndCtx.of_dead (K := Θ) hdead
  have hendw := hendc.toBC_of_noLifetimeFor hnone
  refine ⟨fun ha => (h₁ (ha.imp_right hend.insideFoldedNotHiding)).imp_left fun ht => ?_,
    fun ha => ?_⟩
  · unfold HasType
    exact BC.Subtype.endLifetimesCtx hD hctx ht hwc hendw hendp hwp.closed
  · have hk : BC.Ctx.Le (Θ.killOpt (Ξ.endLft (some α₀))) (Θ.killOpt (some α₀)) := by
      by_cases hd : BC.LftDead Ξ (some α₀)
      · rw [show Ξ.endLft (some α₀) = none from if_pos hd]
        exact BC.Ctx.Le.kill_self Θ (some α₀)
      · rw [show Ξ.endLft (some α₀) = some α₀ from if_neg hd]
        exact BC.Ctx.Le.refl _
    unfold HasType
    exact (BC.Subtype.endLifetimesCtx hD (hctx.kill (some α₀)) (h₂ ha) hwc hendw hendp
      hwp.closed).mono hk

/-- **The pending caller kill-steps across the closing drop** (twin of
    `Env.KillStepsOutside.dropDeadHidden`, round m40). -/
theorem Env.CallerKillStepsQ.dropDeadHidden_m40w3 {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Θ : BC.LftCtx} {F : Finset Lifetime} {Pd : Path → Prop} {Ω : Env}
    (h : Env.CallerKillStepsQ D Δ Γ F Θ Pd Ω) :
    Env.CallerKillStepsQ D Δ Γ F Θ (Env.DropPd_m40w3 Ω Pd) Ω.dropDeadHidden := by
  intro ⟨p, Q⟩ ℓ α₀ α τ_p_0 τ_p c hr hnv hout hF hfr hfold
  obtain ⟨root', hl, hrd⟩ : ∃ r, Ω.dropDeadHidden.lookup p = some r ∧
      Read r Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  have hget : ∃ b r, Ω.bindings[p]? = some (b, r) ∧ root' = r.dropDeadHidden := by
    simp only [Env.lookup, Env.bindings_dropDeadHidden, List.getElem?_map] at hl
    obtain ⟨⟨b, r⟩, hbr, hroot⟩ := Option.map_eq_some_iff.mp
      (Option.map_map _ _ _ ▸ hl)
    exact ⟨b, r, hbr, by simpa using hroot.symm⟩
  obtain ⟨b, r, hbr, rfl⟩ := hget
  have hgetD : Ω.dropDeadHidden.bindings[p]? = some (b, r.dropDeadHidden) := by
    simp [Env.bindings_dropDeadHidden, hbr]
  have hlr : Ω.lookup p = some r := by simp [Env.lookup, hbr]
  obtain ⟨Q', u', hr', hcorr, hu⟩ := Read.dropDeadHidden_corr Q hrd
  obtain ⟨c', rfl, hcc⟩ : ∃ c', u' = .mutBorrow ℓ α₀ α τ_p_0 τ_p c' ∧ c.toBC = c'.toBC := by
    rcases hu with hu | ⟨hu, hx⟩
    · exact ⟨c, hu.symm, rfl⟩
    · cases u' with
      | mutBorrow =>
          simp only [Value.dropDeadHidden, Value.mutBorrow.injEq] at hu
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hu
          exact ⟨_, rfl, Value.toBC_dropDeadHidden _⟩
      | shrLoan vis ℓ' a w =>
          cases vis with
          | false =>
            cases a with
            | none => exact absurd rfl (hx ℓ' w)
            | some => simp [Value.dropDeadHidden] at hu
          | true => cases a with | none | some => simp [Value.dropDeadHidden] at hu
      | bot v =>
          cases v with | none | some => simp [Value.dropDeadHidden] at hu
      | _ => simp [Value.dropDeadHidden] at hu
  have hout₀ : Ω.OutsideCurFrame ⟨p, Q'⟩ := by
    unfold Env.OutsideCurFrame at hout ⊢
    simpa using hout
  have hnv₀ : ¬ Ω.VisiblePath ⟨p, Q'⟩ := by
    rintro ⟨x, v, hv, hvis⟩
    rw [hbr] at hv
    cases hv
    exact hnv ⟨x, r.dropDeadHidden, hgetD, hcorr.visibleAlong_iff.mp hvis⟩
  have hfold₀ : α = none ∨ ¬ Ω.InsideFoldedHiding ⟨p, Q'⟩ α₀ := by
    refine hfold.imp_right fun hn hi => hn ?_
    obtain ⟨v, hv, hiv⟩ := Env.insideFoldedHiding_iff_along_lookup.mp hi
    rw [hlr] at hv
    cases hv
    exact Env.insideFoldedHiding_iff_along_lookup.mpr ⟨_, hl, hcorr.insideFoldedHidingAlong hiv⟩
  obtain ⟨h₁, h₂⟩ := h ⟨p, Q'⟩ ℓ α₀ α τ_p_0 τ_p c' (.base hlr hr') hnv₀ hout₀ hF hfr hfold₀
  have hty : ∀ {K : BC.LftCtx}, HasType D Δ K ∅ c' τ_p → HasType D Δ K ∅ c τ_p := by
    intro K hk
    unfold HasType at hk ⊢
    rwa [hcc]
  refine ⟨fun ha => (h₁ (ha.imp_right fun hi => ?_)).imp hty
    fun ⟨hne, hp⟩ => ⟨hne, Q', r, hlr, hcorr, hp⟩, fun ha => hty (h₂ ha)⟩
  obtain ⟨x, v, hv, hiv⟩ := Env.insideFoldedNotHiding_iff_along.mp hi
  rw [hgetD] at hv
  cases hv
  exact Env.insideFoldedNotHiding_iff_along.mpr ⟨x, r, hbr, hcorr.insideFoldedNotHidingAlong hiv⟩

/-! ### T2: the arrival points through the closing drop (round m49, w3) -/

/-- Only a cyclic mutable borrow has a `cycle` child, and it has no `deref` child. -/
theorem Value.childAt_deref_of_cycle_m49w3 {v c : Value} (h : v.childAt .cycle = some c) :
    v.childAt .deref = none := by
  cases v with
  | cyclicMutBorrow => simp [Value.childAt]
  | _ => simp [Value.childAt] at h

/-- The run coordinates one `keep` step down. -/
theorem Value.SwapCoord_m49w3.inv_keep_m49w3 {v c n : Value} {e : PathElem} {P Q : PathElems}
    (hc : v.childAt e = some c) (h : Value.SwapCoord_m49w3 v P (e :: Q)) (hr : Read v P n) :
    ∃ P', Value.SwapCoord_m49w3 c P' Q ∧ Read c P' n := by
  cases h with
  | @keep _ c' _ P' _ hc' hs =>
      rw [hc] at hc'
      cases hc'
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
      rw [hc] at hd
      cases hd
      exact ⟨P', hs, hdr⟩
  | cycleSwap hc' _ =>
      rw [Value.childAt_deref_of_cycle_m49w3 hc] at hc'
      cases hc'

/-- The run coordinates one `cycleSwap` step down. -/
theorem Value.SwapCoord_m49w3.inv_swap_m49w3 {v c n : Value} {P Q : PathElems}
    (hc : v.childAt .deref = some c) (h : Value.SwapCoord_m49w3 v P (.cycle :: Q))
    (hr : Read v P n) : ∃ P', Value.SwapCoord_m49w3 c P' Q ∧ Read c P' n := by
  cases h with
  | keep hc' _ =>
      rw [Value.childAt_deref_of_cycle_m49w3 hc'] at hc
      cases hc
  | @cycleSwap _ c' P' _ hc' hs =>
      rw [hc] at hc'
      cases hc'
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
      rw [hc] at hd
      cases hd
      exact ⟨P', hs, hdr⟩

/-- **The run coordinates through the closing drop** (T2): if every dead hidden shared loan that
    the drop erases strictly above `Q` (hypothesis `H`) is, at the corresponding place of `v₀`, a
    hidden shared loan of `v₀`, then the dropped image of `Q` is a prefix of the dropped path, in
    `v₀`'s drop-robust coordinates (`Value.HiddenShrErase_m45w3`: an erased loan of the drop is an
    `erase` step). -/
theorem Value.SwapCoord_m49w3.dropLift_m49w3 {v₀ : Value} {P₀ Q : PathElems}
    (hs : Value.SwapCoord_m49w3 v₀ P₀ Q) {v vd : Value} {S Qd : PathElems}
    (hd : DropCorr v vd (Q ++ S) Qd)
    (H : ∀ (Q₂ R : PathElems) (ℓ : LoanId) (w : Value), Q = Q₂ ++ .loan :: R →
      Read v Q₂ (.shrLoan false ℓ none w) →
      ∃ P₂ n₀, Value.SwapCoord_m49w3 v₀ P₂ Q₂ ∧ Read v₀ P₂ n₀ ∧ n₀.hidShr_m49w3 = true) :
    ∃ Qd₁, Qd₁ <+: Qd ∧ Value.HiddenShrErase_m45w3 v₀ P₀ Qd₁ := by
  induction hs generalizing v vd S Qd with
  | nil => exact ⟨[], List.nil_prefix, .nil⟩
  | @keep v₀ c₀ e P₀ Q hc hs ih =>
      have hd' : DropCorr v vd (e :: (Q ++ S)) Qd := hd
      cases hd' with
      | same => exact ⟨e :: Q, List.prefix_append _ _, (Value.SwapCoord_m49w3.keep hc hs).toHSE⟩
      | @erase ℓ w _ _ hdw =>
          obtain ⟨P₂, n₀, h₂, hr₂, hh₂⟩ := H [] Q ℓ w rfl (.base rfl rfl)
          cases h₂
          have hv₀ : n₀ = v₀ := Read.det hr₂ (.base rfl rfl)
          rw [hv₀] at hh₂
          clear hr₂ hv₀ n₀
          cases v₀ with
          | shrLoan vis ℓ' α w₀ =>
              cases vis with
              | true => simp [Value.hidShr_m49w3] at hh₂
              | false =>
                  simp only [Value.childAt, Option.some.injEq] at hc
                  subst hc
                  obtain ⟨Qd₁, hpre, hhse⟩ := ih hdw fun Q₂ R ℓ₂ w₂ hQ hr => by
                    obtain ⟨P₃, n₃, h₃, hr₃, hh₃⟩ := H (.loan :: Q₂) R ℓ₂ w₂ (by rw [hQ]; rfl)
                      (Read.cons_iff.mpr ⟨w, rfl, hr⟩)
                    obtain ⟨P', hP', hr'⟩ :=
                      Value.SwapCoord_m49w3.inv_keep_m49w3 (by rfl) h₃ hr₃
                    exact ⟨P', n₃, hP', hr', hh₃⟩
                  exact ⟨Qd₁, hpre, .erase hhse⟩
          | _ => simp [Value.hidShr_m49w3] at hh₂
      | @step _ c d _ _ Qd' _ hcv _ hdc =>
          obtain ⟨Qd₁, hpre, hhse⟩ := ih hdc fun Q₂ R ℓ₂ w₂ hQ hr => by
            obtain ⟨P₃, n₃, h₃, hr₃, hh₃⟩ := H (e :: Q₂) R ℓ₂ w₂ (by rw [hQ]; rfl)
              (Read.cons_iff.mpr ⟨c, hcv, hr⟩)
            obtain ⟨P', hP', hr'⟩ := Value.SwapCoord_m49w3.inv_keep_m49w3 hc h₃ hr₃
            exact ⟨P', n₃, hP', hr', hh₃⟩
          exact ⟨e :: Qd₁, List.cons_prefix_cons.mpr ⟨rfl, hpre⟩, .keep hc hhse⟩
  | @cycleSwap v₀ c₀ P₀ Q hc hs ih =>
      have hd' : DropCorr v vd (.cycle :: (Q ++ S)) Qd := hd
      cases hd' with
      | same =>
          exact ⟨.cycle :: Q, List.prefix_append _ _,
            (Value.SwapCoord_m49w3.cycleSwap hc hs).toHSE⟩
      | @step _ c d _ _ Qd' _ hcv _ hdc =>
          obtain ⟨Qd₁, hpre, hhse⟩ := ih hdc fun Q₂ R ℓ₂ w₂ hQ hr => by
            obtain ⟨P₃, n₃, h₃, hr₃, hh₃⟩ := H (.cycle :: Q₂) R ℓ₂ w₂ (by rw [hQ]; rfl)
              (Read.cons_iff.mpr ⟨c, hcv, hr⟩)
            obtain ⟨P', hP', hr'⟩ := Value.SwapCoord_m49w3.inv_swap_m49w3 hc h₃ hr₃
            exact ⟨P', n₃, hP', hr', hh₃⟩
          exact ⟨.cycle :: Qd₁, List.cons_prefix_cons.mpr ⟨rfl, hpre⟩, .cycleSwap hc hhse⟩

/-- The metadata End keeps the hidden shared loans (EndValue-SharedLoan keeps the visibility). -/
theorem _root_.BorrowCheck.LLBCA.Value.EndLifetimes.hidShr_back_m49w3 {D : BC.DeclCtx}
    {Γ : BC.LftCtx} {r r' : Value} (h : Value.EndLifetimes D Γ r r')
    (hh : r'.hidShr_m49w3 = true) : r.hidShr_m49w3 = true := by
  cases h with
  | shrLoan h₁ h₂ =>
      subst h₁ h₂
      exact hh
  | _ =>
      subst_vars
      simp [Value.hidShr_m49w3] at hh

/-- **The metadata End keeps the node-level companion** (same places, `Value.EndLifetimes`
    keeps the hidden shared loans). -/
theorem _root_.BorrowCheck.LLBCA.Env.RunNodeCorr_m49w3.endLifetimes_m49w3 {D : BC.DeclCtx}
    {Γk : BC.LftCtx} {Ω₀ Ω_f Ω' : Env} {A : Path → Prop} (h : Env.RunNodeCorr_m49w3 Ω₀ Ω_f A)
    (hmeta : Env.EndLifetimes D Γk Ω_f Ω') : Env.RunNodeCorr_m49w3 Ω₀ Ω' A := by
  intro p n hp hr hh
  obtain ⟨b', r', hb', hrd⟩ := hr.binding_m47w3
  obtain ⟨⟨b₀, r₀⟩, hsrc, -, hR⟩ := List.Forall₂.exists_of_getElem?_right hmeta.2.1 hb'
  obtain ⟨m₀, hm₀, hrel⟩ := Value.EndLifetimes.read_back_tu p.projs hR hrd
  exact h p m₀ hp (.of_binding_m47w3 hsrc hm₀) (hrel.hidShr_back_m49w3 hh)

/-- Proof-only (round m374A, correction C3): **`p` is at or below an arrival point of `A`, in C3's
    coordinates of the walk-start environment `Ωd`** (`Value.DropFaithful_m374A`, faithful to the
    closing drop; m47's drop-robust `Env.BelowArr_m47w3` with the walk-start value). -/
def Env.BelowArrD_m374A (Ω₀ Ωd : Env) (A : Path → Prop) (p : Path) : Prop :=
  ∃ (a : Path) (b : BC.Binder) (r₀ : Value) (b' : BC.Binder) (rd : Value) (Q : PathElems),
    A a ∧ a.pos = p.pos ∧ Ω₀.bindings[a.pos]? = some (b, r₀) ∧
    Ωd.bindings[p.pos]? = some (b', rd) ∧ Value.DropFaithful_m374A r₀ rd a.projs Q ∧
    Q <+: p.projs

/-- A read of a dropped outer frame is a read of the dropped binding value. -/
theorem Env.read_drop_of_lookup_m374A {E : Env} {k j : Nat} {r v : Value} {Qd : PathElems}
    (hl : (Env.outFrames^[k] E).lookup j = some r)
    (hr : EnvRead (Env.outFrames^[k] E.dropDeadHidden) ⟨j, Qd⟩ v) :
    Read r.dropDeadHidden Qd v := by
  rw [iterate_outFrames_dropDeadHidden] at hr
  cases hr with
  | base hl' hrd =>
      simp only [Env.lookup, Env.bindings_dropDeadHidden, List.getElem?_map] at hl' hl
      rw [Option.map_map] at hl'
      obtain ⟨⟨b, r'⟩, hb, rfl⟩ := Option.map_eq_some_iff.mp hl
      rw [hb] at hl'
      simp only [Option.map_some, Function.comp, Option.some.injEq] at hl'
      rw [← hl'] at hrd
      exact hrd

/-- **T2: the pending positions are, after the closing drop, at or below an arrival point**
    (round m49, w3; closes the former residue `Env.ProgressOpen.pendingRunLanded_m41w3`). A
    pending position is at or below an arrival point in the run's coordinates at its landing step
    (`hPdA`, from `Call.Env.RunLandedM33.belowArr_m48w3`), hence in `Ω'`'s (same frames, `hfr`).
    Take its shortest prefix at or below an arrival point. Round m374A (correction C3): the
    coordinates are C3's (`Env.BelowArrD_m374A`): the nodes strictly above that prefix have the
    identifiers of `Ω₀`'s nodes at their run-coordinate preimages (`hcorr`, the identifier
    companion `Env.RunNodeEq_m374A`, by minimality), and the hidden loans of the pre-drop value are
    unique (`hU`, `Env.WellFormed.loanUnique`), so the closing drop's image of the arrival point is
    a C3 image (`Value.dropLiftDF_m374A`, m373C's corrected producer core). No step between the
    End's entry and the walk creates a hidden shared loan above an untouched place or un-hides one
    (`reports/bc3-wC-m373.md` A6): the companion records it. -/
theorem Env.pendingRunLanded_m49w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {Ω₀ Ω_b Ω' : Env} {Pd : Nat → Path → Prop}
    (hfr : ∀ u, ReorgEnd D Δ K Ω_b u → u.frames = Ω'.frames)
    (hcorr : Env.RunNodeEq_m374A Ω₀ Ω' (Env.ArrK_m48w3 K Ω₀))
    (hU : ∀ {q q' : Path} {n n' : Value} {ℓ : LoanId}, EnvRead Ω' q n → EnvRead Ω' q' n' →
      n.loanId = some ℓ → n'.loanId = some ℓ → q' = q)
    (hPdA : ∀ k q, Pd k q → ∃ u : Env, ReorgEnd D Δ K Ω_b u ∧
      (Ω₀.curFrame.bindings.length ≤ Call.Env.outOffset k u + q.pos →
        Env.BelowArrS_m49w3 Ω₀ (Env.ArrK_m48w3 K Ω₀) ⟨Call.Env.outOffset k u + q.pos, q.projs⟩))
    (k j : Nat) (Q' Qd : PathElems) (r : Value) (hP : Pd k ⟨j, Q'⟩)
    (hl : (Env.outFrames^[k] Ω').lookup j = some r) (hc : DropCorr r r.dropDeadHidden Q' Qd)
    (hrd : ∃ n, Read r.dropDeadHidden Qd n)
    (hout : Ω₀.curFrame.bindings.length ≤ Call.Env.outOffset k Ω' + j) :
    Env.BelowArrD_m374A Ω₀ Ω'.dropDeadHidden (Env.ArrK_m48w3 K Ω₀)
      ⟨Call.Env.outOffset k Ω' + j, Qd⟩ := by
  obtain ⟨u, hru, hb⟩ := hPdA k ⟨j, Q'⟩ hP
  have hoff : Call.Env.outOffset k u = Call.Env.outOffset k Ω' :=
    Call.Env.outOffset_of_frames k (hfr u hru).symm
  have hB : Env.BelowArrS_m49w3 Ω₀ (Env.ArrK_m48w3 K Ω₀)
      ⟨Call.Env.outOffset k Ω' + j, Q'⟩ := by
    have h' := hb (by rw [hoff]; exact hout)
    simp only [hoff] at h'
    exact h'
  obtain ⟨⟨b', r'⟩, hbj, hr'⟩ := Option.map_eq_some_iff.mp hl
  change r' = r at hr'
  subst hr'
  rw [BorrowCheck.LLBCA.Env.iterate_outFrames_getElem?] at hbj
  have hbd : Ω'.dropDeadHidden.bindings[Call.Env.outOffset k Ω' + j]? =
      some (b', r'.dropDeadHidden) := by
    simp [Env.bindings_dropDeadHidden, hbj]
  have hu : Value.HidUnique_m374A r' := Value.HidUnique_m374A.of_loanUnique hU hbj
  obtain ⟨n, hrn⟩ := hc.read_back_m374A hrd.choose_spec
  suffices key : ∀ (m : Nat) (Q₁ : PathElems), Q₁.length = m → Q₁ <+: Q' →
      Env.BelowArrS_m49w3 Ω₀ (Env.ArrK_m48w3 K Ω₀) ⟨Call.Env.outOffset k Ω' + j, Q₁⟩ →
      Env.BelowArrD_m374A Ω₀ Ω'.dropDeadHidden (Env.ArrK_m48w3 K Ω₀)
        ⟨Call.Env.outOffset k Ω' + j, Qd⟩ from
    key _ Q' rfl (List.prefix_refl _) hB
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      intro Q₁ hlen hpre hB1
      by_cases hmin : ∃ Q₂ : PathElems, Q₂.length < Q₁.length ∧ Q₂ <+: Q₁ ∧
          Env.BelowArrS_m49w3 Ω₀ (Env.ArrK_m48w3 K Ω₀) ⟨Call.Env.outOffset k Ω' + j, Q₂⟩
      · obtain ⟨Q₂, hlt, hp2, hB2⟩ := hmin
        exact ih Q₂.length (hlen ▸ hlt) Q₂ rfl (hp2.trans hpre) hB2
      · obtain ⟨a', b, r₀, Q₃, ha, hpos, hb0, hsc, hQ₃⟩ := hB1
        have hb₀ : Ω₀.bindings[Call.Env.outOffset k Ω' + j]? = some (b, r₀) := by
          rw [← hb0, hpos]
        obtain ⟨S, hS⟩ := hQ₃.trans hpre
        rw [← hS] at hc hrn
        have heq : Value.HidEqAlong_m374A r₀ r' Q₃ :=
          hcorr.hidEqAlong_m374A hout hbj hb₀ fun Y hY hne hbel => hmin ⟨Y, by
            have h₁ := hY.length_le
            have h₂ : Y.length ≠ Q₃.length := fun h => hne (hY.eq_of_length h)
            have h₃ : Q₃.length ≤ Q₁.length := hQ₃.length_le
            omega, hY.trans hQ₃, hbel⟩
        obtain ⟨Qd₁, hpreQ, hdf⟩ := Value.dropLiftDF_m374A hsc hc hrn heq hu
        exact ⟨a', b, r₀, b', r'.dropDeadHidden, Qd₁, ha, hpos, hb0, hbd, hdf, hpreQ⟩

/-- **The landing invariant at the walk's start, assembled** (round m49, w3): from the shape of
    the phase (T1), gone at the end (T3) and the arrival points in the dropped coordinates (T2,
    `Call.Env.pendingRunLanded_m49w3`). An IFNH pending subject lies in a
    named binding (`Env.insideFoldedNotHiding_iff_along`), outside the current frame; its arrival
    point is a slot of `Ω₀` keyed by a dead lifetime, in the same binding (same binder), gone at
    the end: a landing slot. Round m374A (correction C3): in C3's coordinates
    (`Env.BelowArrD_m374A`). -/
theorem Env.pendingLandedInv_assemble_m49w3 {K : BC.LftCtx} {Ω₀ Ω' : Env}
    {Pd : Nat → Path → Prop} (hshape : Env.Shape_m49w3 Ω₀ Ω'.dropDeadHidden)
    (hgone : ∀ κ, BC.LftDead K (some κ) → ∀ (i : Nat) (b : BC.Binder) (r : Value) (P : PathElems),
      Ω'.dropDeadHidden.bindings[i]? = some (b, r) → ¬ r.SlotLoanAt_m47w3 P κ)
    (hT2 : ∀ (k j : Nat) (Q' Qd : PathElems) (r : Value) (ℓ : LoanId) (α₀ a : Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value),
      Pd k ⟨j, Q'⟩ → (Env.outFrames^[k] Ω').lookup j = some r →
      DropCorr r r.dropDeadHidden Q' Qd →
      Ω₀.curFrame.bindings.length ≤ Call.Env.outOffset k Ω' + j →
      EnvRead (Env.outFrames^[k] Ω'.dropDeadHidden) ⟨j, Qd⟩
        (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      (Env.outFrames^[k] Ω'.dropDeadHidden).InsideFoldedNotHiding ⟨j, Qd⟩ α₀ →
      Env.BelowArrD_m374A Ω₀ Ω'.dropDeadHidden (Env.ArrK_m48w3 K Ω₀)
        ⟨Call.Env.outOffset k Ω' + j, Qd⟩) :
    Env.PendingLandedInv_m41w3 Ω₀ Ω'.dropDeadHidden
      (fun k => Env.DropPd_m40w3 (Env.outFrames^[k] Ω') (Pd k)) := by
  intro k q ℓ α₀ a τ_p_0 τ_p w hP hout hr
  by_cases hI : (Env.outFrames^[k] Ω'.dropDeadHidden).InsideFoldedNotHiding q α₀
  · right
    obtain ⟨Q', r, hl, hc, hpd⟩ := hP
    obtain ⟨j, Qd⟩ := q
    have hoff : Call.Env.outOffset k Ω'.dropDeadHidden = Call.Env.outOffset k Ω' :=
      Call.Env.outOffset_of_frames k (Env.frames_dropDeadHidden Ω').symm
    have hcur : Ω₀.curFrame.bindings.length = Ω'.dropDeadHidden.curFrame.bindings.length :=
      Env.curFrame_bindings_length_of_frames hshape.1
    have hcur' : Ω'.dropDeadHidden.curFrame.bindings.length = Ω'.curFrame.bindings.length :=
      Env.curFrame_bindings_length_of_frames (Env.frames_dropDeadHidden Ω')
    have houter : Ω₀.curFrame.bindings.length ≤ Call.Env.outOffset k Ω' + j := by
      cases k with
      | zero =>
          change Ω'.dropDeadHidden.curFrame.bindings.length ≤ j at hout
          simp only [Call.Env.outOffset]
          omega
      | succ k =>
          have := Env.curFrame_length_le_outOffset_tuD Ω' k
          omega
    obtain ⟨a', b, r₀, b', rd, P, ha, hapos, hb, hbd, hdf, hPpre⟩ :=
      hT2 k j Q' Qd r ℓ α₀ a τ_p_0 τ_p w hpd hl hc houter hr hI
    obtain ⟨π, κ, hdead, hπpos, b'', r₀', hb', hslot, -⟩ := ha
    rw [← hπpos, hb] at hb'
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have hb2 : Ω₀.bindings[Call.Env.outOffset k Ω' + j]? = some (b, r₀) := by
      have h' := hb
      rw [hapos] at h'
      exact h'
    obtain ⟨x, rd', hxd, -⟩ := Env.insideFoldedNotHiding_iff_along.mp hI
    simp only at hxd
    rw [BorrowCheck.LLBCA.Env.iterate_outFrames_getElem?, hoff] at hxd
    have hbx : b = .named x := hshape.binder hb2 hxd
    subst hbx
    change Ω'.dropDeadHidden.bindings[Call.Env.outOffset k Ω' + j]? = some (b', rd) at hbd
    rw [hxd] at hbd
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hbd)
    obtain ⟨S, rfl⟩ := hPpre
    refine ⟨P, S, κ, rfl, ?_⟩
    simp only
    rw [hoff]
    exact ⟨houter, x, r₀, rd', a'.projs, hb2, hxd, hslot, hdf, hgone κ hdead _ _ _ P hxd⟩
  · exact .inl hI

/-- **The release of the pending caller kill-steps** (round m40, w3; the `Env.CallerKillStepsQ`
    twin of `Env.KillStepsOutsideP.plain_of_released`): a pending subject has a view, so its live
    form is asked only inside a folded value not hiding its initial lifetime; when no pending
    position is, the kill-steps are the plain ones. -/
theorem Env.CallerKillStepsQ.plain_of_released_m40w3 {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Θ : BC.LftCtx} {F : Finset Lifetime} {Pd : Path → Prop} {Ω : Env}
    (h : Env.CallerKillStepsQ D Δ Γ F Θ Pd Ω)
    (hrel : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Pd q → Ω.OutsideCurFrame q → EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      ¬ Ω.InsideFoldedNotHiding q α₀) :
    Env.CallerKillSteps D Δ Γ F Θ Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨h₁, h₂⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  refine ⟨fun hc => (h₁ hc).resolve_right fun ⟨hne, hp⟩ => ?_, h₂⟩
  cases α with
  | none => exact hne rfl
  | some a =>
      rcases hc with hc | hc
      · cases hc
      · exact hrel π_b ℓ α₀ a τ_p_0 τ_p w hp hout hr hc

/-- **The pending carry across the metadata End** (round m40, w3): the pending positions kept. -/
theorem Env.KillStepsCarryQ.endLifetimes_m40w3 {D : BC.DeclCtx} {Δ : TyVarCtx}
    {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω' : Env} {allowDead : Bool}
    {Pd : Nat → Path → Prop} (hD : D.WellFormed)
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Ξ Ω) ∅ allowDead)
    (hnone : Ω.noLifetimeFor Ξ) (hend : Env.EndLifetimes D Ξ Ω Ω') :
    Env.KillStepsCarryQ D Δ L Φ Ξ Ω Ξ Ω' Pd Pd := by
  have hrel : Env.EndRel D (Env.hctx Ξ Ω) Ω Ω' :=
    ⟨(Env.EndLifetimes.iff_hctx.mp hend).1, (Env.EndLifetimes.iff_hctx.mp hend).2.1⟩
  intro k F _ hk
  simp only [Env.EndLifetimes.hctx_eq_of_live (Γ' := Ξ.thaw) hend rfl]
  refine hk.endRel_m40w3 hD (Env.EndRel.iterate_outFrames hrel k)
    (fun _ hd => (Env.hctx_le_thaw Ξ Ω).lftDead hd) ?_
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr
  obtain ⟨π', hr'⟩ := EnvRead.of_iterate_outFrames k hr
  have hn := Env.noLifetimeFor_read hnone hr'
  simp only [Value.noLifetimeFor] at hn
  have hv := Env.wellFormed_read_at hwf hr'
  exact ⟨hn.2.2, (hv.2.2.2.1.weak hD).toBCWF, hv.2.2.2.2⟩

/-- **The pending carry across the closing drop** (round m40, w3): the pending positions follow
    the erased hidden shared loans (`Env.DropPd_m40w3`). -/
theorem Env.KillStepsCarryQ.dropDeadHidden_m40w3 {D : BC.DeclCtx} {Δ : TyVarCtx}
    {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Pd : Nat → Path → Prop} (Ω : Env) :
    Env.KillStepsCarryQ D Δ L Φ Ξ Ω Ξ Ω.dropDeadHidden Pd
      (fun k => Env.DropPd_m40w3 (Env.outFrames^[k] Ω) (Pd k)) := by
  intro k F _ hk
  simp only [Env.hctx_dropDeadHidden]
  rw [iterate_outFrames_dropDeadHidden]
  exact hk.dropDeadHidden_m40w3

/-- **Explicit hypothesis: the End-exit pins carry the caller kill steps** (design v17,
    Revision 18: TRUE). Policy P's pins at
    the End exit (`end_pins_exit_carry_of`), from the invariant kit in its exit form
    (`Env.ExitKit`, as `Env.postPhaseWalk_kit` produces it), with, in addition, `Env.KillCarry` of
    the caller frames across them, for every tracked family `L` bounded by `F`, and the transport
    of P3 (`Env.TrackedUncrossable`, every tracked family; round 20). Round 23: BC's `endable`
    of the roots in `E` at the exit (`Env.ExitEndable`, w3's F1 plumbing) and the depth-`1` outer
    forms for the escape `F` at the pass's entry (w3's R-PDF-OUT), so that the final kit needs no
    `kitTODO`. Discharged by `Env.EndPinsExitCarry.of_stepCarry` (`Env.KillCarry.endPinsExitOF`).
    Round m118A (`reports/bc3-wI-m115.md` Checkpoint 3.1): the carry is given for the families
    with ACT-TU⁺ (`Env.TrackedActUnimaged_m96C`) at the pass's entry; round m128C
    (`reports/bc3-wA-m124.md` plan Q1): with its weakening ACT-HF
    (`Env.TrackedActHiddenFree_m124A`) at the pass's entry; round m133A (design KEEP,
    `reports/bc3-wA-m131.md` Checkpoint 5): for the families with P3-X at the pass's entry, no
    fact threaded. Round m146D (round R1 of `reports/bc3-wI-m143.md`): OSV
    (`Env.OuterStructViews_m146D`) at the pass's entry is a premise; B8 supplies it from
    the stored conjunct `outer_anchor` (round m151D; formerly the row `outerStruct_m146D`), the pass
    keeps it at every state. Round m205B (plan 7c′ step E): the current frame's anchor form, read by the
    walk (`Env.WalkViolator.curAnch`); round m207B: at the pass's entry only (`Env.CurAnchHard_m205B`,
    part `mb`), threaded along the pass by its own steps (`Env.CurAnchPassStable_m207B`, the pins'
    `Env.PinStable`); B8 supplies it from the third `…IfHard` premise across the End run and the
    post-phase walk (round m211B: `Env.curAnchStepF_run_m211B`, the walk's steps by
    `Env.PostWalkStep.curAnchHard_m211B`). Round m252B (m238I's R4): the member fact
    `outer_unexposed` (`Env.MembersUnexposed_m210C`) at the pass's entry, which gives `sim_inv`'s
    field `outerUnexposed` at its end; B8 supplies it from the End's entry across the End run
    (`Env.MembersUnexposed_m210C.endExit_m237A`) and the walk (`postWalkStep_m252B`). Round m294A
    (END-KS): the landing half (`Env.LoansLandedOuter`) and the kill-step half (`Env.SimKitKS`) of
    the End kit at the pass's entry, premises: B8 supplies them across the End run and the walk
    (`Env.LoansLandedOuter.walkStart_m285I` / `.postWalkStep_m289A`,
    `ReorgEnd.simKitKS_walkStart_m294A` / `Env.SimKitKS.postWalkStep_m294A`), so the pass no
    longer reads them from the row `Env.SimKitOpen.bridge`. Round m309A (END-FVH-WIRE): F‴ₕ
    (`Env.FksViewHidUnprot_m112D`) at the pass's entry, a premise: B8 supplies it across the End
    run (`ReorgEnd.fksVH_walkStart_m303I`) and the walk
    (`Env.FksViewHidUnprot_m112D.postWalkStep_m303I`); the row `Env.SimKitOpen.fksVA` is deleted.
    Round m315B: the tracked-free fact `Env.TrackedFree_m312A` for every family is returned (removed
    in round m364A, way I: no reader left), and the gated reach-tracked forms `Env.RFormsGE_m315B` for every unexposed hidden selection (R2-rest;
    not yet read by B8: their wiring is round R5 of `reports/bc3-wI-m311.md`).
    Round m321A (EL-5): the promise half (`Env.PromiseLandedOuter`) at the pass's entry, a premise:
    B8 supplies it (`Env.PromiseLandedOuter.walkExit_m321A`'s parts: TCP-S at `(H₀, Γ.frozen)`
    across the End run, `Env.TrackedCrossPromise.walkStart_m316A`, and the walk,
    `Env.TrackedCrossPromise.postWalkStep_m321A`), so the pass no longer reads the row
    `Env.SimKitOpen.bridge`. Round m360A (`reports/bc3-wA-m360.md`): the stored clause
    `outer_nf_syn` (`Env.OuterNFSyn_m349I`) at the pass's entry, a premise (it gives `sim_inv`'s
    field `outerNFSyn` at its end): B8 supplies it from the End's entry across the End run, the
    metadata End and the closing drop (`Env.OuterNFSyn_m349I.walkStart_m360A`) and the walk
    (`Env.OuterNFSyn_m349I.postWalkStep_m360A`). Round m367B (`reports/bc3-wB-m367.md`): the stored
    clause `outer_mb_syn` (`Env.OuterMbSyn_m353I`) at the pass's entry, a premise (it gives
    `sim_inv`'s field `outerMbSyn`; the pass carries it, `Call/Frame/OuterMbSynExit367B.lean`). Round
    m463B (`reports/bc3-wB-m463.md`): the walk's cover (`Env.WalkCov_m437A`) at the pass's entry, a
    premise: B8 builds it at the walk's start (round m628A: `ReorgEnd.walkStartCovG_m628A`) and carries it along
    the walk (`Env.WalkCov_m437A.postWalkStep_m463B`); before, the row `covRest` at the pass. -/
def Env.EndPinsExitCarry (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (F : Finset Lifetime)
    (Γ : BC.LftCtx) (E : String → Prop) : Prop :=
  ∀ Ω : Env, Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω →
    Env.ExitKit D Δ Γ Ω → Env.MembersUnexposed_m210C D Γ Ω → Env.OuterNFSyn_m349I Γ Ω →
    Env.OuterMbSyn_m353I Γ Ω → Env.RbHiddenEq Ω →
    Env.LoansLandedOuter D Γ Ω → Env.PromiseLandedOuter D Γ Ω →
    Env.SimKitKS D Δ Γ [] Ω → Env.FksViewHidUnprot_m112D D Δ Γ Ω → Env.CurHiddenPinned2V Γ Ω →
    Env.ExitEndable D Δ Γ E Ω →
    (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
    Env.OuterFormsF D Δ (Env.hctx Γ.thaw Ω) F 1 Ω →
    ∀ Fz : Finset Lifetime, (∀ a ∈ Fz, a ∈ Ω.hidden → a ∈ Env.prot Γ Ω) →
    Env.OuterStructViews_m146D Γ Ω → Env.CurAnchHard_m205B Γ E Ω →
    Env.WalkCov_m437A D Δ Γ E Ω →
    ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
      FrameTransport Ω.outFrames Ω₁.outFrames ∧ Ω₁.hidden = Ω.hidden ∧
      (∀ b ∈ Ω₁.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ F) → Env.TrackedUncrossableX D L Φ Ω →
        Env.KillCarry D Δ L Φ Γ Ω Γ Ω₁) ∧
      (∀ L Φ : Nat → Finset Lifetime,
        Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω₁) ∧
      Ω₁.anchors.Perm Ω.anchors ∧
      (∀ L Φ : Nat → Finset Lifetime,
        Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω₁) ∧
      (∀ (k : Nat) (S H : Finset Lifetime), (∀ x ∈ S, x ∈ Ω.hidden) →
        Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω →
        Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω →
        Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω₁) ∧
      Env.SynStep_m372B Ω Ω₁ ∧ Ω₁.upConstraints = Ω.upConstraints

/- Round m219A: the former open residue `Env.TrackedUncrossable.endPhase_TODO` ((iii-c): the anchor-chain
   inclusions `∀ k, Env.ChainSubTuD (Env.outFrames^[k] a) (Env.outFrames^[k] b)` across the
   give-backs of the End's runtime cleanup at the depths `k` their moved content leaves,
   `DirectReorgEnd.GiveBackCrossAt`) is DELETED. It was FALSE at its use at `k = 1`: crate KGL
   (`reports/bc3-wI-m214.md` cp. 6, kernel-checked `kgl_wf`, `kgl_bc`, `kgl_chain_shrinks`): a
   loan moved into a callee inside a box (`Moveable-Box` has no premise), the callee's `end` is a
   ReorgEnd-MutableBorrow-Kill giving the caller-era content back across depth 1, and the anchor
   chain of the caller's frame loses the pair `'p ≤ 'j`. Repair (no new fact): every reader of
   the chain inclusion reads it at depth 0 only (the whole environment's chains, Fix B of round
   49: `Value.LandedAt` reads them), so the landing kit, the P3D / TCP-S transports and the users
   below take `Env.ChainSubTuD a b`, and at depth 0 a give-back keeps the chains with no premise
   (no give-back crosses depth 0: `DirectReorgEnd.GiveBackCrossAt.not_zero_m219A`;
   `DirectReorgEnd.GiveBack.chainSub_zero_m219A`, `DirectReorgEnd.chainSub_zero_m219A` in
   `Call/Frame/EndPhaseChains.lean`). The history of the residue's former parts (i), (ii),
   (iii-a), (iii-e), (iii-k) is in the docstrings of `Env.TrackedUncrossable.endPhase`,
   `Env.TrackedUncrossableX.endPhase_giveBack_m50B` and `Env.TrackedCrossPromise.endPhase_iiik_m55A`
   and in the reports cited there (`reports/bc3-w1-r22.md` part 2 onwards). -/

/-- **TCP-S across the give-backs of the End's runtime cleanup** (round m55A; the promise twin of
    `Env.TrackedUncrossableX.endPhase_giveBack_m50B`): the dying outer loans are landed along the
    run (`ReorgEnd.Checked.dyingOuterLanded`, with the whole environment's chain inclusions across
    every step, `DirectReorgEnd.chainSub_zero_m219A`; round m219A: depth 0 only, the former
    all-depth residue `endPhase_TODO` being FALSE at crate KGL), a dying lifetime is not hidden, and a
    give-back keeps TCP-S by `Env.TrackedCrossPromise.giveBack_m55A`, for a frozen family `Φ`
    (frozen lifetimes are live in the End's context, `Env.hctx_frozen_live_tuD`). Round m132D:
    parked with B8's P3DK thread (no caller; the TCP-S rows are the fields of the explicit
    hypothesis `Env.P3DParked_m132D`). Round m132D (plan R3): the soft slots of all five kinds
    landed chain-free (`Env.SoftSlotsLanded`, which `Env.TrackedCrossPromise.giveBack_m55A` reads)
    are now the explicit hypothesis `hslF`: the End run's producer delivers only the borrow-slot
    kinds (round m284A: the run-carried `Env.SoftSlotsC_m210C`, `ReorgEnd.Checked.dyingSoftC_m284A`;
    before, `ReorgEnd.Checked.softSlotsLanded`, `Env.BorrowSlotsLanded_m130I`). -/
theorem Env.TrackedCrossPromise.endPhase_giveBack_m55A {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hpark : Env.P3DParked_m132D D)
    {Γ : BC.LftCtx} {L Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hΦ : ∀ k, Φ k ⊆ Γ.frozen)
    (hslF : ∀ a, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      Env.SoftSlotsLanded D (Env.hctx Γ Ω).frozen a)
    (hS : Env.EndRunSafe_m328B D Δ Γ Alpha Ω) :
    ∀ a b, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      DirectReorgEnd.GiveBack D Δ (Env.hctx (Γ.kill Alpha) Ω) a b →
      Env.TrackedCrossPromise D L Φ a → Env.TrackedCrossPromise D L Φ b := by
  have hC : ∀ a b, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      DirectReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) a b →
      Env.ChainSubTuD a b :=
    fun _ _ _ hs => hs.chainSub_zero_m219A
  have hLL : Env.LoansLandedOuter D Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.loansLandedOuter
  have hshr := Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
    (fun _ hα => BC.LftDead.dead rfl hα) Ω
  have hdl₀ : Env.DyingOuterLanded D (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
    ((Env.P3D.of_landing_tuD (Env.DyingOuterLanded.of_loansLanded hLL hgroup)).shrEnvEnd hshr).2
  intro a b ha hg hP
  /- round m284A: the dying outer loans with the run-carried soft slots
     (`ReorgEnd.Checked.dyingSoftC_m284A`; before, `ReorgEnd.Checked.softSlotsLanded`) -/
  have hdla : Env.DyingOuterLanded D (Env.hctx (Γ.kill Alpha) Ω) a :=
    (ha.dyingSoftC_m284A hC hS ⟨hdl₀, Env.SoftSlotsC_m210C.endEntry_m284A hinv⟩).1
  have hctxa : Env.hctx (Γ.kill Alpha) a = Env.hctx (Γ.kill Alpha) Ω :=
    ReorgEnd.hctx_eq ((ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hshr).trans ha.toReorgEnd)
  have hGh : ∀ α₀, α₀ ∉ (Env.hctx (Γ.kill Alpha) Ω).live → α₀ ∉ a.hidden := fun α₀ hα hh =>
    hα (by
      rw [← hctxa, Env.hctx_live_mem_iff]
      exact .inr hh)
  exact hP.giveBack_m55A hpark hg hdla hGh
    (fun k x hx => Env.hctx_frozen_live_tuD hgroup x (Finset.mem_union_left _ (hΦ k hx)))
    hg.chainSub_zero_m219A (hslF a ha) (hS a ha)

/-- **TCP-S at the start of the post-phase walk** (round m55A; the former part (iii-k) of
    `Env.TrackedUncrossable.endPhase_TODO`): `Env.TrackedCrossPromise` at the walk's families
    (`(Γ.endLifetimes Alpha).live` tracked against `Γ.frozen`), from `promise_landed` at the End's
    entry (`Env.PromiseLandedInv.outer`, at `Γ.live`), carried across the End run
    (`Env.TrackedCrossPromise.endPhase_m55A`, the give-backs by
    `Env.TrackedCrossPromise.endPhase_giveBack_m55A`), for the smaller live family. Round m132D:
    no caller any more (B8's P3DK thread is cut, `reports/bc3-wI-m130.md` F-1); kept, with the
    explicit hypothesis `Env.P3DParked_m132D`, as the TCP-S half of a future per-depth carry
    (m130 B-R4). Round m132D: takes `hslF` (see `endPhase_giveBack_m55A`). -/
theorem Env.TrackedCrossPromise.endPhase_iiik_m55A {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hpark : Env.P3DParked_m132D D)
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hslF : ∀ a, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      Env.SoftSlotsLanded D (Env.hctx Γ Ω).frozen a)
    (hS : Env.EndRunSafe_m328B D Δ Γ Alpha Ω) :
    Env.TrackedCrossPromise D (fun _ => (Γ.endLifetimes Alpha).live) (fun _ => Γ.frozen)
      Ω'.dropDeadHidden := by
  have hP : Env.TrackedCrossPromise D (fun _ => Γ.live) (fun _ => Γ.frozen) Ω :=
    Env.PromiseLandedOuter.outer_m90I
      (by simpa only [Env.consAnonList_nil] using hinv.promiseLandedOuter)
  have hend := Env.TrackedCrossPromise.endPhase_m55A hchecked hmetadata hP
    (Env.TrackedCrossPromise.endPhase_giveBack_m55A hpark hinv hgroup
      (fun _ => subset_rfl) hslF hS)
    (fun _ _ _ hs => hs.chainSub_zero_m219A)
    (hmetadata.chainSub_tuD 0)
  refine hend.mono_m55A (fun _ x hx => ?_) fun _ => subset_rfl
  simp only [BC.LftCtx.endLifetimes, BC.LftCtx.kill, Finset.mem_filter] at hx
  exact hx.1

/- Round m262B (step 5 of `reports/bc3-wB-m258.md`): `Env.TrackedUncrossableX.endPhase_giveBack_m50B`
   (P3-X across the give-backs of the End run, through `Env.TrackedUncrossableX.giveBack_m50B` and
   the row `Env.P3DTransportOpen.p3xSlotCross_m50B`) and `Env.TrackedUncrossable.endPhase` (P3-X at
   the start of the post-phase walk) are DELETED: the carried fact is P3-N, and P3-X at the walk's
   start is P3-N transported across the End run (`Env.TrackedUnexposed.endRun_m229B`, whose
   give-backs are `Env.TrackedUnexposed.giveBack`, no row of its own), the metadata End and the
   closing drop, then `.toX` (`reorganization_endLifetimes_caller_framed_of`). -/

/- Round m211B: the step-F residue `Env.curAnch_stepF_TODO : Env.CurAnchStepF_m207B` (rounds
   m205B–m207B, TODO(selfref) residue CURANCH-ENDEXIT, the former open item #15
   `Env.exitLive_arlOther_TODO`) is closed and deleted: its four fields are theorems —
   `run`: `Env.curAnchStepF_run_m211B` (`Reorg/EndLifetimes/CurAnchRun211.lean`), `walk`:
   `Env.PostWalkStep.curAnchHard_m211B` (`Reorg/EndLifetimes/Cleanup/CurAnchWalk211.lean`),
   `pass`: `Env.curAnchPassStable_m211B` (`Reorg/EndLifetimes/CurAnchStepF.lean`). -/

/-- Actual lifetime-ending realization with caller-image preservation. The BC view and the
initial lifetimes of every named caller binding are kept by the runtime cleanup, by the metadata
ending (chosen to keep them, `select_metadata_named_outer`) and by the functional dead-hidden
cleanup. The caller kill-steps are carried outside the per-depth frozen sets `Φ` of the run
(above the base frozen set). The pin premises need R1′ when a root is not endable (`hR1'`,
`Env.VisibleHiddenProtIfHard`, `reports/bc3-audit-r1.md` §2.4), and `hdying`
(`Env.DyingLoansIfHard`, `reports/bc3-inv-g19.md` §3.2) likewise, and the walk of the exit pass
the current frame's anchor form (`hca`, `Env.CurAnchIfHard_m201I`, round m205B, plan 7c′ step E),
transported to the pass's entry across the End run (`Env.curAnchStepF_run_m211B`) and the walk's
steps (`Env.PostWalkStep.curAnchHard_m211B`; rounds m207B–m211B, plan 7c′ step F). Round m447A
(`reports/bc3-wA-m447.md`): stage (E)'s phase-start facts (`hPin`, `ReorgEnd.PinIfHard_m447A`: DF′
and the pinning invariant at `Ω` when a named current-frame root is not endable; vacuous at a
regular End, `Endable.pinIfHard_m447A`; produced at Eval-CallPtr, `Call.callPtr_pinIfHard_m447A`),
passed to the walk's premises (`Env.ProgressPremises`, read by row `candidateT_m206C` through
`Env.ProgressPremises.pinExit_m447A`). -/
theorem reorganization_endLifetimes_caller_framed_of
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hendable : Env.EndableOrNoHard D Δ (Γ.kill Alpha)
      (Env.hctx (Γ.kill Alpha) Ω) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.kill Alpha) Ω.toBC Ω_r)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hX : ∀ E, Env.EndPinsExitCarry D Δ Γ₀ Γ.frozen (Γ.endLifetimes Alpha) E)
    (hR1' : Env.VisibleHiddenProtIfHard D Δ (Γ.kill Alpha) Ω)
    (hdying : Env.DyingLoansIfHard D Δ (Γ.kill Alpha) Ω)
    (hca : Env.CurAnchIfHard_m201I D Δ (Γ.kill Alpha) Ω)
    (hG19 : ReorgEnd.G19RunIfHard_m384A D Δ Γ Alpha Ω)
    (hPin : ReorgEnd.PinIfHard_m447A D Δ Γ Alpha Ω) :
    ∃ Ω', Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → (∀ k, Γ₀.frozen ⊆ Φ k) →
          Env.TrackedUnexposed D L Φ Ω →
          Env.KillCarry D Δ L Φ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
            Env.TrackedUnexposed D L Φ Ω') ∧
      Env.NCarryR_m262B D Γ.frozen Ω Ω' ∧ (∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) ∧
      (∀ L : Finset Lifetime, L ⊆ Γ.frozen →
        Env.RCarryG_m342 D Δ L Γ Ω (Γ.endLifetimes Alpha) Ω') ∧
      Env.SynCarry_m372B Γ.frozen Ω Ω' ∧
      Ω'.upConstraints = Ω.upConstraints ∧
      (∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) := by
  have hi := hinv.toReorgInvariantOf hgroup hendable hend hup_live
  /- round m328B: the slot fact at every state of the End's checked run, read by every run-level
     arrival transport below (before, each arrival read the row's former first part): carried
     along the run from the End's entry (`Env.EndRunSafe_m328B.of_entry_m328B`, G2); round m333B:
     the run's arrivals are all proved, no open input but the entry fact; round m352A: the entry
     fact is DERIVED from the stored conjunct `outer_nf_syn` (`Env.SimInvariant.outerSlotSafe_m352A`,
     no row; before, the row part `Env.EndSlotSafeRow_m328B`, deleted) -/
  have hOSS : Env.OuterSlotSafeL_m328B D Γ Ω := hinv.outerSlotSafe_m352A
  have hS : Env.EndRunSafe_m328B D Δ Γ Alpha Ω :=
    Env.EndRunSafe_m328B.of_entry_m328B hinv hgroup
      (hOSS.toDying_m328B hgroup hinv.closedCycles)
  have hclosed : Ω.ClosedCycles := hinv.closedCycles
  have houter : Env.OuterFrozen Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen
  obtain ⟨Ω_f, hsteps, hchecked, hif, hnone, hclosedf, hvf, hframe, hkf⟩ :=
    cleanup_run_caller_framed hf hi hinv houter hclosed hvars hG19
  have hof : Env.OuterFrozen Γ Ω_f := Env.OuterFrozen.reorgEnd_exit hgroup houter hclosed hsteps
  obtain ⟨Ω_m, hmetadata₀, hwm, hdm, hcm, -, htom⟩ := hif.finish hnone hclosedf
  have hD : D.WellFormed := hif.wellFormed.declsWf
  have hmemOut : ∀ {b}, b ∈ Ω_f.outFrames.bindings → b ∈ Ω_f.bindings := fun hb => by
    rw [Env.bindings_eq_curFrame_append]
    exact List.mem_append_right _ (by rwa [← Env.outFrames_bindings])
  obtain ⟨Ω', hmetadata', hcur, hmetaFrame⟩ := select_metadata_named_outer hD
    (Env.EndLifetimes.iff_extend.mp hmetadata₀)
    (fun b hb => (hif.wellFormed.bindingsWf b (hmemOut hb)).weak hD)
    (fun b hb => Value.noLifetimeFor.hctx_iff.mp (hnone b (hmemOut hb)))
    (fun x v hm a ha => by
      rcases Finset.mem_union.mp (hof x v hm (Finset.mem_union_left _ ha)) with h | h
      · exact (BC.LftCtx.extend_nil_live _ _ a).2 (Or.inl (hgroup.frozen_live h))
      · exact (BC.LftCtx.extend_nil_live _ _ a).2
          (Or.inr (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω_f h))))
  have hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω' :=
    Env.EndLifetimes.iff_extend.mpr hmetadata'
  have hto' : Ω'.toBC = Ω_r := by
    simpa only [Env.toBC, hcur] using htom
  obtain ⟨hw', hd', hc', hhw'⟩ := hif.finish_chosen hnone hclosedf hmetadata
  have hv' := envEnding_preserves_var_frozen
    (fun _ ha => hgroup.frozen_live (hf ha)) hmetadata hvf
  obtain ⟨hf', hp'⟩ := hinv.outerFrozenPinned_exit hgroup hsteps hnone hmetadata
  have hA' : Env.OuterAnchStoredP_m155I (Γ.endLifetimes Alpha) Ω' :=
    hinv.outerAnch_exit_m151D hgroup hsteps hmetadata
  have hdeadΞ : ∀ α, ¬ BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α →
      BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α) :=
    fun _ hα => BC.LftDead.dead rfl hα
  /- The post-phase walk (`Env.postPhaseWalk_kit`, round 40; its termination rests on w3's
     `Env.postWalk_progress_m7w3` (open cases `Env.ProgressOpen`); round m132D: the P3D thread
     along the walk — `Env.P3DK` at its start from `Env.TrackedCrossPromise.endPhase_iiik_m55A`
     and `Env.P3D.endPhase_dl`, `Env.PostWalkStep.p3DNext` along it — is cut, it fed only a
     hypothesis of the rows of `Env.ProgressOpen`, `reports/bc3-wI-m130.md` F-1), and its kill
     carry for every `L ⊆ Γ.frozen` and every `Φ`
     under P3 at the walk's start (`Env.TrackedUncrossable`): `Env.WalkOpen.walkKillCarry` (round
     m139A: split into `Env.WalkOpen.walkCarry_m139A`, at the walk's own gate tied to the
     family, no P3-X, and P3-X along the walk (round m273A: read off the P3-N carry `hWN`, the row
     `walkP3X_m139A` is deleted); the kit carries properties kept at that
     gate, `Env.WalkStableAt`).
     P3 at the walk's start is `Env.TrackedUncrossable.endPhase` (its former residue
     `Env.TrackedUncrossable.endPhase_TODO` is deleted, round m219A). -/
  have hpl' : Env.PinnedLinks D Δ (Γ.endLifetimes Alpha) Ω' := hif.pinnedLinks_endLifetimes hmetadata
  have horc' : Env.OuterRevealedCovered D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden :=
    (hinv.outerRevealed_endLifetimes hgroup hup_live).2 Ω_f Ω' _ hchecked hif hnone hclosedf
    hmetadata
  have hac' : Env.AnchorsContained (Γ.endLifetimes Alpha) Ω' :=
    hif.anchorsContained_finish hmetadata
  have hacyc' : Ω'.BorrowDepAcyclic := hmetadata.borrowDepAcyclic hif.borrowDepAcyclic
  have hvf' : Env.VarPayloadsFrozen (Γ.endLifetimes Alpha) Ω' :=
    Env.VarPayloadsFrozen.mono hv' (fun a ha => by
      change a ∈ (Γ.kill Alpha).frozen
      rw [hgroup.killSet_frozen]
      exact hf ha)
  have hup' : Env.UpWf (Γ.endLifetimes Alpha) Ω' := by
    refine (hif.upWf.1.killSet Alpha hif.upWf.2).congr (le_of_eq hmetadata.2.2)
      (fun x hx => by rwa [hmetadata.hidden_eq])
      (fun p hp => (hmetadata.mem_anchors.mp hp).1) ?_
    intro x v₂ hb₂ β hβ
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hb₂
    obtain ⟨⟨b₁, v₁⟩, hx, hbeq, hv⟩ :=
      List.Forall₂.exists_of_getElem?_right (Env.EndLifetimes.iff_hctx.mp hmetadata).2.1
        (List.getElem?_eq_some_iff.mpr ⟨hi, hget⟩)
    simp only at hbeq
    subst hbeq
    have hm₁ : (BC.Binder.named x, v₁) ∈ Ω_f.bindings := List.mem_of_getElem? hx
    have hbc := Value.EndLifetimes.toBC hv (Value.noLifetimeFor.hctx_iff_hctx.mp (hnone _ hm₁))
    exact ⟨x, v₁, hm₁, BC.Ty.EndLifetimes.lifetimes_subset hbc hβ⟩
  have hstart : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden ∧
      Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden := by
    have haa : Env.AnchorsAcyclic Ω' :=
      (hif.anchorsAcyclic.mono fun _ hp => (hmetadata.mem_anchors.mp hp).1).real
    have hfks : Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden :=
      Env.FrozenKillStepsPreWrap.reorgEnd_exit hinv (Env.endHardShrBorrows_shr hdeadΞ Ω) hchecked
        hif Env.slotForms_m44 hG19 hmetadata hi.sourceAt_endableRoots_batch (fun hm he => Env.mem_endableRootPos hm he)
        (fun _ h => h)
    obtain ⟨-, hst, -⟩ := Env.dropDeadHidden_simPreWrap hw'.declsWf hw' hd' hc' hacyc' hhw' hf'
      hA' hp' hpl' hfks horc' hac' hvf' haa hup'
    exact ⟨hst.toCore, hst.frozenKillStepsPre.preWrap⟩
  have hΓW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω'.dropDeadHidden Ω₁ →
      Env.hctx (Γ.endLifetimes Alpha) Ω'.dropDeadHidden = Env.hctx (Γ.endLifetimes Alpha) Ω₁ := by
    intro Ω₁ hreach
    obtain ⟨-, -, -, -, hh, ha, -⟩ := Env.postWalk_carry hreach hstart.1 hstart.2
    have hupW : Ω₁.upConstraints = Ω'.dropDeadHidden.upConstraints := by
      clear hh ha
      induction hreach with
      | refl => rfl
      | tail _ hstep ih => exact hstep.upConstraints_eq.trans ih
    exact Env.hctx_congr (fun a => by rw [hh]) (fun p => by rw [ha]) hupW.symm
  /- round m247A (W2 of `reports/bc3-wI-m234.md`): (O) at the unhidden views at every walk state,
     from the End run's exit (`Cleanup/OuterViewWalk247.lean`) -/
  have hUW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω'.dropDeadHidden Ω₁ →
      Env.OuterCurKillStepsU_m234I D Δ (Γ.endLifetimes Alpha) Ω₁ := fun _ hreach =>
    Env.OuterCurKillStepsU_m234I.postWalk_m247A hreach hstart.1 hstart.2
      (ReorgEnd.outerCurKillStepsU_dropExit_m247A hinv hgroup
        (Env.endHardShrBorrows_shr hdeadΞ Ω) hchecked hif hmetadata)
  /- round m366A (round B4 of design D3, `reports/bc3-wA-m366.md`): the stored clause
     `outer_mb_syn` at every walk state, from the End's entry (`sim_inv`'s field) across the End
     run, the metadata End, the closing drop and the walk (`Env.OuterMbSyn_m353I.walkState_m366A`,
     the hidden lifetimes and anchor pairs at the walk state by `Env.postWalk_carry`); read by the
     walk's dispatch (`Env.postWalk_progress_m7w3`) instead of the former row
     `Env.WalkOpen.outerInert_m364A` -/
  have hMbW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω'.dropDeadHidden Ω₁ →
      Env.OuterMbSyn_m353I (Γ.endLifetimes Alpha) Ω₁ := by
    intro Ω₁ hreach
    obtain ⟨-, -, -, -, hh, ha, -⟩ := Env.postWalk_carry hreach hstart.1 hstart.2
    exact Env.OuterMbSyn_m353I.walkState_m366A hinv hgroup hchecked hnone hmetadata hreach hh
      (by rw [ha])
  /- round m374A (rounds C3 and C1, `reports/bc3-wA-m374.md`): the slot burial C1 over C3's
     landing slots at every walk state, from the End's entry across the End run, the metadata End,
     the closing drop (loan uniqueness at the pre-drop state) and the walk
     (`Env.OuterSlotSubjBuried_m355C.walkState_m374A`); read by the walk's dispatch instead of the
     deleted row `Env.WalkOpen.slotBuried_m366A` -/
  have hSbW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω'.dropDeadHidden Ω₁ →
      Env.OuterSlotSubjBuried_m355C Ω Ω₁ := fun _ hreach =>
    Env.OuterSlotSubjBuried_m355C.walkState_m374A hinv hgroup (Env.endHardShrBorrows_shr hdeadΞ Ω)
      hchecked hmetadata hw'.loanUnique hreach
  /- round m386B: the current frame's length at every walk state (`Env.curLen_walkState_m386B`),
     read by the walk's dispatch (row `candidateT_m206C`'s reduced subject) -/
  have hLenW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω'.dropDeadHidden Ω₁ →
      Ω₁.curFrame.bindings.length = Ω.curFrame.bindings.length := fun _ hreach =>
    Env.curLen_walkState_m386B hinv hgroup (Env.endHardShrBorrows_shr hdeadΞ Ω)
      hchecked hmetadata hw'.loanUnique hreach
  /- round m625A (`reports/bc3-wA-m625.md`): the walk is by RC-W (`Env.postPhaseWalk_kit_m625A`); it
     reads the UNRESTRICTED trigger cover at its start (`ReorgEnd.walkStartTrigAll_m620A`) and the
     rest of the End-exit kit at its start (`Env.ExitKitRest.endPhase`); the former walk-state
     hypotheses F‴ₕ, DEAD-GOOD and the ordered-step cover (read only by the deleted dispatch) are
     dropped -/
  have hshape : Env.Shape_m49w3 Ω Ω'.dropDeadHidden :=
    (((Env.endHardShrBorrows_shr hdeadΞ Ω).shape_m49w3.trans
      hchecked.toReorgEnd.shape_m49w3).trans hmetadata.shape_m49w3).trans
      (Env.dropDeadHidden_shape_m49w3 Ω')
  have htc₀ : Env.TrigCovAll_m620A D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden :=
    ReorgEnd.walkStartTrigAll_m620A hinv hgroup hend hchecked hif hmetadata hto' hstart.1 hshape.1
      hshape.2 hPin hnone
  have htcV₀ : Env.TrigCovAllV_m625A D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden :=
    ReorgEnd.walkStartTrigAllV_m625A hinv hgroup hend hchecked hif hmetadata hto' hstart.1 hshape.1
      hshape.2 hPin hnone
  have hkr₀ : Env.ExitKitRest D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden :=
    Env.ExitKitRest.endPhase hinv (Env.endHardShrBorrows_shr hdeadΞ Ω) hchecked hmetadata
  obtain ⟨Ω_w, hdrop, hpend, hbc, hvw, hpreW, hwft, hwh, hwa, hnl, hpin2VW, hkit⟩ :=
    Env.postPhaseWalk_kit_m625A hinv (Env.endHardShrBorrows_shr hdeadΞ Ω) hchecked hif hG19 hPin
      hmetadata hw' hd' hc' hacyc' hhw' hf' hA' hp' hpl' horc' hac' hvf' hgroup
      (by simpa only [Env.consAnonList_nil] using hinv.loansLandedOuter) hΓW
      hi.sourceAt_endableRoots_batch (fun hm he => Env.mem_endableRootPos hm he) (fun _ h => h)
      hUW hMbW hSbW hLenW htc₀ htcV₀ hkr₀ hup'
  have hkw : Env.ExitKit D Δ (Γ.endLifetimes Alpha) Ω_w :=
    (hkit _ ((Env.ExitKitRest.walkStable Δ _).toAt_m139A _) hkr₀).toExitKit
  /- round m139A (`reports/m138D-part-C.md` C2–C3): the walk's kill carry for a family `L`
     tracked against `Φ'`, at the walk's own gate tied to it (`hTr`), without P3-X
     (`Env.PostWalkStep.walkCarry_m163B`; round m191A: the row `Env.WalkOpen.walkCarry_m139A` owes
     only the covers); P3-X along the walk is read off the P3-N carry `hWN` (round m273A: the row
     `walkP3X_m139A` is deleted) -/
  have hfzE : (Γ.endLifetimes Alpha).frozen = Γ.frozen := by
    rw [BC.LftCtx.endLifetimes, hgroup.killSet_frozen]
  /- round m364A (round I2 of way I): the walk reader needs no tracked-free fact (the walk's W /
     AL steps are current-frame updates, `Env.PostWalkStep.walkCarry_m163B`) -/
  have hwc : ∀ L Φ' : Nat → Finset Lifetime,
      (∀ d a, a ∈ L d → a ∉ Φ' d → a ∈ Γ.frozen ∧ a ∉ Φ d) →
      Env.KillCarry D Δ L Φ' (Γ.endLifetimes Alpha) Ω'.dropDeadHidden
        (Γ.endLifetimes Alpha) Ω_w := by
    intro L Φ' hTr
    have hK := hkit
      (fun X => Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) X ∧
        Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) X ∧
        Env.KillCarry D Δ L Φ' (Γ.endLifetimes Alpha) Ω'.dropDeadHidden (Γ.endLifetimes Alpha) X)
      (fun X X' hs hX => by
        obtain ⟨hc₀, hf₀, hk₀⟩ := hX
        obtain ⟨-, hc₁, hf₁, -⟩ := hs.carry hc₀ hf₀
        exact ⟨hc₁, hf₁, hk₀.trans (Env.PostWalkStep.walkCarry_m163B hc₀ hf₀ hs hTr)⟩)
      ⟨hstart.1, hstart.2, Env.KillCarry.refl _ _⟩
    exact hK.2.2
  /- The phase's caller carry from the End's entry to the post-wrap state `Ω_w`, given P3 at the
     walk's start. -/
  have hcarryW : ∀ L Φ' : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) →
      (∀ k, Γ₀.frozen ⊆ Φ' k) → (∀ d a, a ∈ L d → a ∉ Φ' d → a ∈ Γ.frozen ∧ a ∉ Φ d) →
      Env.KillCarry D Δ L Φ' Γ Ω (Γ.endLifetimes Alpha) Ω_w := by
    intro L Φ' hL hΦ hTr
    have hwff : ∀ p ∈ Ω_f.bindings,
        p.2.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω_f) ∅ true :=
      hif.wellFormed.bindingsWf
    have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenWf.not_live
    have hctx : Env.KillCarry D Δ L Φ' Γ Ω (Γ.kill Alpha) Ω :=
      Env.KillCarry.of_ctxLe (BC.Ctx.Le.killSet_self Γ Alpha) hX
        (fun x hx hl => by
          cases (BC.Ctx.Le.killSet_self Γ Alpha).2 x (hX x hx) with
          | emptyDead hα_eq => cases hα_eq
          | dead hα_eq hn => cases hα_eq; exact hn hl)
        (fun c hc _ => hup_live c hc)
    /- round m33 (F-a1): the End run carries the landed live-viewed IFNH subjects pending
       (`Env.KillCarryQ`); the walk's landing wrap releases them (`Env.PostWalkStep.walkStepQ_m163B`,
       round m40; proved m163B / m183A) -/
    obtain ⟨Pd', hQ, hPd⟩ := hkf Φ' hΦ L hL
    have hQ' := (Env.KillCarryQ.ofCarry (Pd := fun _ _ => False) hctx).trans hQ
    have hP : Env.KillCarry D Δ L Φ' (Γ.kill Alpha) Ω_f (Γ.endLifetimes Alpha) Ω_w :=
      (Env.KillCarry.endLifetimes hD hwff hnone hmetadata fun k _ ha =>
        hgroup.frozen_live (hL k ha)).trans
        ((Env.KillCarry.dropDeadHidden Ω').trans
          (hwc L Φ' hTr))
    /- round m40–m41 (w3): the pending carry through the metadata End and the closing drop
       (proved), the landing invariant at the walk's start (`Call.Env.pendingRunLanded_m49w3`), the walk's
       pending carry step by step with the invariant (`Env.PostWalkStep.walkStepQ_m163B`, proved
       m163B / m183A, along the walk as
       `hwc`; round m139A: tied to the gate, `hTr`, no P3-X), and the release at the walk's end
       from `¬ Env.LandingTriggerI_m140D` (round m141A: the restricted trigger) -/
    have hrun₀ : Env.RunInv_m48w3 (Env.hctx (Γ.kill Alpha) Ω) Ω
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
      (Env.endHardShrBorrows_shr hdeadΞ Ω).runInv_m48w3 (.start hclosed)
    have hctxf : Env.hctx (Γ.kill Alpha) Ω_f = Env.hctx (Γ.kill Alpha) Ω :=
      (ReorgEnd.hctx_eq hchecked.toReorgEnd).trans
        (ReorgEnd.hctx_eq (D := D) (Δ := Δ) (ShrEnvEnd.toReorgEnd' (Env.endHardShrBorrows_shr hdeadΞ Ω)))
    have hshape : Env.Shape_m49w3 Ω Ω'.dropDeadHidden :=
      (((Env.endHardShrBorrows_shr hdeadΞ Ω).shape_m49w3.trans
        hchecked.toReorgEnd.shape_m49w3).trans hmetadata.shape_m49w3).trans
        (Env.dropDeadHidden_shape_m49w3 Ω')
    /- round m374A (correction C3): the identifier companion of the run (`Env.RunNodeEq_m374A`)
       in place of m49's kind companion, for C3's coordinates of the walk-start slots -/
    have hcorr : Env.RunNodeEq_m374A Ω Ω'
        (Env.ArrK_m48w3 (Env.hctx (Γ.kill Alpha) Ω) Ω) :=
      (hchecked.nodeEq_m374A hrun₀ ((Env.endHardShrBorrows_shr hdeadΞ Ω).nodeEq_m374A
        (.refl Ω _))).2.endLifetimes_m374A hmetadata
    have hfr : ∀ u, ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) u → u.frames = Ω'.frames :=
      fun u hu => hu.shape_m49w3.1.symm.trans
        (hchecked.toReorgEnd.shape_m49w3.trans hmetadata.shape_m49w3).1
    have hLI₀ := Env.pendingLandedInv_assemble_m49w3 hshape
      (fun κ hd _ _ _ P hb => Env.goneAtEnd_m49w3 hnone hmetadata (by rw [hctxf]; exact hd) hb P)
      fun k j Q' Qd r _ _ _ _ _ _ hP hl hc hout hr _ =>
        Env.pendingRunLanded_m49w3 hfr hcorr hw'.loanUnique
          (fun k q hq => (hPd k q hq).belowArr_m48w3 hrun₀) k j Q' Qd r hP hl hc
          ⟨_, Env.read_drop_of_lookup_m374A hl hr⟩ hout
    obtain ⟨-, -, Pd_w, hW, hrelW⟩ := hkit
      (fun X => Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) X ∧
        Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) X ∧
        ∃ Pd_X : Nat → Path → Prop, Env.KillStepsCarryQ D Δ L Φ' (Γ.endLifetimes Alpha)
          Ω'.dropDeadHidden (Γ.endLifetimes Alpha) X
          (fun k => Env.DropPd_m40w3 (Env.outFrames^[k] Ω') (Pd' k)) Pd_X ∧
          Env.PendingLandedInv_m41w3 Ω X Pd_X)
      (fun X X' hs hX => by
        obtain ⟨hc₀, hf₀, Pd_X, hq₀, hl₀⟩ := hX
        obtain ⟨-, hc₁, hf₁, -⟩ := hs.carry hc₀ hf₀
        obtain ⟨Pd_Y, hq, hl⟩ := Env.PostWalkStep.walkStepQ_m163B hc₀ hf₀ hs hTr hl₀
        exact ⟨hc₁, hf₁, Pd_Y, hq₀.trans hq, hl⟩)
      ⟨hstart.1, hstart.2, _, fun _ _ _ hk => hk, hLI₀⟩
    have hQall := ((hQ'.steps.trans (Env.KillStepsCarryQ.endLifetimes_m40w3 hD hwff hnone
      hmetadata)).trans (Env.KillStepsCarryQ.dropDeadHidden_m40w3 Ω')).trans hW
    have hsteps : Env.KillStepsCarry D Δ L Φ' Γ Ω (Γ.endLifetimes Alpha) Ω_w :=
      fun k F hF hk => (hQall k F hF (Env.CallerKillStepsQ.of_plain hk)).plain_of_released_m40w3
        fun q ℓ α₀ a τ_p_0 τ_p w hp ho hr => by
          rcases hrelW k q ℓ α₀ a τ_p_0 τ_p w hp ho hr with hn | ⟨P, S, α₁, hq, hslot⟩
          · exact hn
          · obtain ⟨p, Q⟩ := q
            simp only at hq
            subst hq
            exact Env.not_ifnh_of_noLandingTriggerI_m140D hnl
              (BorrowCheck.LLBCA.Env.iterate_outFrames_getElem? k Ω_w p) hslot hr α₀
    exact ⟨hsteps,
      hQ'.reveal.trans hP.reveal, hQ'.frz.trans hP.frz,
      Env.KillStepsCarryV.trans hQ'.stepsV hP.stepsV, hQ'.outer.trans hP.outer,
      hQ'.anch.trans hP.anch⟩
  /- The depth-`1` outer forms at the exit pass's entry (w3's R-PDF-OUT): the entry's, carried by
     the `outer` field of the phase's carry for the family `Γ.frozen`, which tracks nothing
     against itself (round m139A: the tie to the walk's gate is vacuous there, `L = Φ'`). -/
  have hof : Env.OuterFormsF D Δ (Env.hctx (Γ.endLifetimes Alpha).thaw Ω_w) Γ.frozen 1 Ω_w :=
    (hcarryW (fun _ => Γ.frozen) (fun _ => Γ.frozen) (fun _ => subset_rfl) (fun _ => hf)
      (fun _ _ ha hn => absurd ha hn)).outer 0 Γ.frozen subset_rfl
      hinv.outerFormsF_thaw
  have hvout := hvw Γ₀ hv'
  /- round m207B (plan 7c′ step F): the current frame's anchor form at the exit pass's entry, from
     the third `…IfHard` premise across the End run (`Env.curAnchStepF_run_m211B`, round m211B)
     and the post-phase walk (`Env.PostWalkStep.curAnchHard_m211B`, round m211B, along the walk's
     kit) -/
  have hcaW : Env.CurAnchHard_m205B (Γ.endLifetimes Alpha)
      (fun x => ∀ v, (BC.Binder.named x, v) ∈ Ω.curFrame.bindings →
        v.Endable D Δ (Γ.kill Alpha)) Ω_w := by
    have hK := hkit
      (fun X => Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) X ∧
        Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) X ∧
        Env.CurAnchHard_m205B (Γ.endLifetimes Alpha)
          (fun x => ∀ v, (BC.Binder.named x, v) ∈ Ω.curFrame.bindings →
            v.Endable D Δ (Γ.kill Alpha)) X)
      (fun X X' hs hX => by
        obtain ⟨hc₀, hf₀, ha₀⟩ := hX
        obtain ⟨-, hc₁, hf₁, -⟩ := hs.carry hc₀ hf₀
        exact ⟨hc₁, hf₁, hs.curAnchHard_m211B hc₀ hf₀ ha₀⟩)
      ⟨hstart.1, hstart.2, Env.curAnchStepF_run_m211B hinv hca hchecked hif hmetadata⟩
    exact hK.2.2
  /- round m252B (m238I's R4): the member fact `outer_unexposed` at the exit pass's entry, from the
     End's entry (`sim_inv`'s field) across the End run, the metadata End and the closing drop
     (`Env.MembersUnexposed_m210C.endExit_m237A`), then the post-phase walk, step by step
     (`Env.MembersUnexposed_m210C.postWalkStep_m252B`; anchors kept by `Env.PostWalkCarry`).
     Round m301B (note): the carried member fact (this tuple's third component, also read by the KS
     carry `postWalkStep_m294A` below) is FALSE at the walk's start at crate KD5/KD8 under the
     current LLBCα choices (`reports/bc3-wC-m296.md` cp. 4, `reports/bc3-wI-m299.md` cp. 3); it is
     reached only through the FALSE-at-use row `Env.P3DTransportOpen.outerSlotRobust` (inside
     `endExit_m237A`; that row is deleted since round m430A, a theorem of `outer_nf_syn`); fix in progress: DR-F at the reveal (m299I). Round m306B (note): DR-F at
     the reveal is now in the simulation for the strict zero-cross class (KD5 / KD8 fixed at the
     values, `Tests/M306BKD58Scratch.lean`); KD7 (crossed caller reservation) still open -/
  have houW : Env.MembersUnexposed_m210C D (Γ.endLifetimes Alpha) Ω_w := by
    have hK := hkit
      (fun X => Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) X ∧
        Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) X ∧
        Env.MembersUnexposed_m210C D (Γ.endLifetimes Alpha) X)
      (fun X X' hs hX => by
        obtain ⟨hc₀, hf₀, hm₀⟩ := hX
        obtain ⟨-, hc₁, hf₁, -, -, ha₁, -⟩ := hs.carry hc₀ hf₀
        exact ⟨hc₁, hf₁, hm₀.postWalkStep_m252B hs ha₁⟩)
      ⟨hstart.1, hstart.2, Env.MembersUnexposed_m210C.endExit_m237A hinv hgroup hchecked hS
        hmetadata (by simpa only [Env.consAnonList_nil] using hinv.outerUnexposed)⟩
    exact hK.2.2
  /- round m360A (`reports/bc3-wA-m360.md`): the stored clause `outer_nf_syn` at the exit pass's
     entry, from the End's entry (`sim_inv`'s field) across the End run, the metadata End and the
     closing drop (`Env.OuterNFSyn_m349I.walkStart_m360A`), then the post-phase walk, step by step
     (`Env.OuterNFSyn_m349I.postWalkStep_m360A`; hidden lifetimes and anchors kept by
     `Env.PostWalkCarry`); no row -/
  have hnfW : Env.OuterNFSyn_m349I (Γ.endLifetimes Alpha) Ω_w := by
    have hK := hkit
      (fun X => Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) X ∧
        Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) X ∧
        Env.OuterNFSyn_m349I (Γ.endLifetimes Alpha) X)
      (fun X X' hs hX => by
        obtain ⟨hc₀, hf₀, hn₀⟩ := hX
        obtain ⟨-, hc₁, hf₁, -, hh₁, ha₁, -⟩ := hs.carry hc₀ hf₀
        exact ⟨hc₁, hf₁, hn₀.postWalkStep_m360A hs hh₁ ha₁⟩)
      ⟨hstart.1, hstart.2,
        Env.OuterNFSyn_m349I.walkStart_m360A hinv hgroup hchecked hnone hmetadata⟩
    exact hK.2.2
  /- round m372B (`reports/bc3-wB-m372.md`): the stored clause `outer_mb_syn` at the exit pass's
     entry (the post-phase walk's end state), from m366A's walk-state carry `hMbW` at the walk's
     reach (the reach itself is walk-stable, so the kit's induction gives it at `Ω_w`); the
     temporary row `outerMbSyn_m364A` (deleted, round m394B) is no longer read in the End -/
  have hmbW : Env.OuterMbSyn_m353I (Γ.endLifetimes Alpha) Ω_w :=
    hMbW Ω_w (hkit (Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω'.dropDeadHidden)
      (fun _ _ hs hX => hX.tail hs) Relation.ReflTransGen.refl)
  /- round m294A (END-KS): the landing and kill-step halves of the End kit at the exit pass's
     entry, from the End's entry across the End run, the metadata End and the closing drop
     (`Env.LoansLandedOuter.walkStart_m285I`, `ReorgEnd.simKitKS_walkStart_m294A`), then the
     post-phase walk step by step (`Env.LoansLandedOuter.postWalkStep_m289A`,
     `Env.SimKitKS.postWalkStep_m294A`, the member fact carried alongside); the exit pass no
     longer reads them from the row `Env.SimKitOpen.bridge`. Round m309A (END-FVH-WIRE): F‴ₕ too,
     from the End's entry across the End run, the metadata End and the closing drop
     (`ReorgEnd.fksVH_walkStart_m303I`), then the walk step by step
     (`Env.FksViewHidUnprot_m112D.postWalkStep_m303I`); the row `Env.SimKitOpen.fksVA` is
     deleted -/
  have hLKW : Env.LoansLandedOuter D (Γ.endLifetimes Alpha) Ω_w ∧
      Env.SimKitKS D Δ (Γ.endLifetimes Alpha) [] Ω_w ∧
      Env.FksViewHidUnprot_m112D D Δ (Γ.endLifetimes Alpha) Ω_w := by
    have hK := hkit
      (fun X => Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) X ∧
        Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) X ∧
        Env.MembersUnexposed_m210C D (Γ.endLifetimes Alpha) X ∧
        Env.LoansLandedOuter D (Γ.endLifetimes Alpha) X ∧
        Env.SimKitKS D Δ (Γ.endLifetimes Alpha) [] X ∧
        Env.FksViewHidUnprot_m112D D Δ (Γ.endLifetimes Alpha) X)
      (fun X X' hs hX => by
        obtain ⟨hc₀, hf₀, hm₀, hl₀, hk₀, hv₀⟩ := hX
        obtain ⟨-, hc₁, hf₁, -, hh₁, ha₁, -⟩ := hs.carry hc₀ hf₀
        exact ⟨hc₁, hf₁, hm₀.postWalkStep_m252B hs ha₁, hl₀.postWalkStep_m289A hs hh₁ ha₁,
          hk₀.postWalkStep_m294A hc₀ hf₀ hm₀ hs, hv₀.postWalkStep_m303I hc₀ hf₀ hs⟩)
      ⟨hstart.1, hstart.2,
        Env.MembersUnexposed_m210C.endExit_m237A hinv hgroup hchecked hS hmetadata
          (by simpa only [Env.consAnonList_nil] using hinv.outerUnexposed),
        Env.LoansLandedOuter.walkStart_m285I hinv hgroup hchecked hmetadata
          hstart.1.hiddenWf.hidden_not_frozen_m147D hS,
        ReorgEnd.simKitKS_walkStart_m294A hinv (Env.endHardShrBorrows_shr hdeadΞ Ω) hchecked hif
          hmetadata,
        ReorgEnd.fksVH_walkStart_m303I hinv (Env.endHardShrBorrows_shr hdeadΞ Ω) hchecked hif
          hG19 hmetadata hi.sourceAt_endableRoots_batch (fun hm he => Env.mem_endableRootPos hm he)
          (fun _ h => h)⟩
    exact hK.2.2.2
  /- round m321A (EL-4 + EL-5): the promise half of the End kit at the exit pass's entry — TCP-S at
     `(H₀, Γ.frozen)` (`H₀` the hidden lifetimes at the End's entry) from the End's entry across the
     End run, the metadata End and the closing drop (`Env.TrackedCrossPromise.walkStartE_m321A`, the
     End run's arrivals reading the promise-slot fact, carried along the run from the End's entry
     (`Env.EndRunPromSafe_m333B.of_entry_m333B`), the entry fact being
     `Env.SimInvariant.endPromSafe_m427I`, a theorem of the stored `outer_nf_syn` and
     `closed_cycles` since round m430A (before: the row `Env.P3DTransportOpen.outerSlotRobust`
     through `Env.endPromSafe_m333B`, both deleted; its promise twins
     `Env.coversHolderLink_m321A`, `Env.tcpSlotLive_m321A` before round m333B), then the post-phase walk
     step by step
     (`Env.TrackedCrossPromise.postWalkStep_m321A`, no row), converted at the walk's exit with the
     member fact (`Env.PromiseLandedOuter.ofWalkTcp_m321A`); the exit pass no longer reads it from
     the row `Env.SimKitOpen.bridge` -/
  have hPLW : Env.PromiseLandedOuter D (Γ.endLifetimes Alpha) Ω_w := by
    have hK := hkit
      (fun X => Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) X ∧
        Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) X ∧
        X.hidden = Ω'.dropDeadHidden.hidden ∧
        Env.TrackedCrossPromise D (fun _ => Ω.hidden.toFinset)
          (fun _ => (Γ.endLifetimes Alpha).frozen) X)
      (fun X X' hs hX => by
        obtain ⟨hc₀, hf₀, hh₀, ht₀⟩ := hX
        obtain ⟨-, hc₁, hf₁, -, hh₁, ha₁, -⟩ := hs.carry hc₀ hf₀
        exact ⟨hc₁, hf₁, hh₁.trans hh₀,
          ht₀.postWalkStep_m321A hs hh₁ ha₁ fun _ => Finset.Subset.refl _⟩)
      ⟨hstart.1, hstart.2, rfl,
        Env.TrackedCrossPromise.walkStartE_m321A hinv hgroup hchecked hmetadata hS
          (Env.EndRunPromSafe_m333B.of_entry_m333B hinv hgroup
            (hOSS.toDying_m328B hgroup hinv.closedCycles)
            (Env.SimInvariant.endPromSafe_m427I hinv hgroup))⟩
    refine Env.PromiseLandedOuter.ofWalkTcp_m321A hK.2.2.2 hK.1 houW fun a ha =>
      Env.walkStart_hidden_m316A hchecked hmetadata a ?_
    rw [← hK.2.2.1]
    exact ha
  have hrun : Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' :=
    Reorg.single (.endLifetimes hgroup (hi.endableDying (hinv.phaseOuterFacts_entry hgroup hup_live)) rfl
      hsteps hnone hclosedf hmetadata)
  /- round m262B: P3-N for every family along the post-phase walk, the anchor pairs kept -/
  have hWN : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω_w ∧
      Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω_w ∧
      (∀ L Φ : Nat → Finset Lifetime, Env.TrackedUnexposed D L Φ Ω'.dropDeadHidden →
        Env.TrackedUnexposed D L Φ Ω_w) ∧ Ω_w.anchors = Ω'.dropDeadHidden.anchors :=
    hkit
      (fun X => Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) X ∧
        Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) X ∧
        (∀ L Φ : Nat → Finset Lifetime, Env.TrackedUnexposed D L Φ Ω'.dropDeadHidden →
          Env.TrackedUnexposed D L Φ X) ∧ X.anchors = Ω'.dropDeadHidden.anchors)
      (fun X X' hs hX => by
        obtain ⟨hc₀, hf₀, ht₀, ha₀⟩ := hX
        obtain ⟨-, hc₁, hf₁, -, -, ha₁, -⟩ := hs.carry hc₀ hf₀
        exact ⟨hc₁, hf₁, fun L Φ h => hs.tuN_m252B L Φ (ht₀ L Φ h), ha₁.trans ha₀⟩)
      ⟨hstart.1, hstart.2, fun _ _ h => h, rfl⟩
  /- round m418B (`reports/bc3-wB-m418.md`): the stored conjunct `rb_hidden_eq` at the exit
     pass's entry (the walk's end), from the End's entry (`sim_inv`'s field) across the hard
     shared-borrow end, the checked run, the metadata End, the closing drop
     (`Call/Frame/RbHiddenEqRun418.lean`) and the walk (walk-stable, `Env.PostWalkStep.rb_m418B`),
     for the entry's hidden lifetimes (kept along the End) -/
  have hrbW : Env.RbHiddenEq Ω_w := by
    have hstartRb : Env.RbOn_m418B Ω.hidden Ω'.dropDeadHidden :=
      ((hchecked.rb_m418B ((Env.endHardShrBorrows_shr hdeadΞ Ω).rb_m418B
        hinv.rbNil_m418B.toOn_m418B)).endLifetimes hmetadata).dropDeadHidden
    refine (hkit _ (fun X X' hs hX => hs.rb_m418B hX) hstartRb).toRb fun a ha => ?_
    rw [hwh, Env.hidden_dropDeadHidden, hmetadata.hidden_eq] at ha
    exact (ReorgEnd.hidden_iff ((ShrEnvEnd.reorgEnd (D := D) (Δ := Δ)
      (Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
        (fun _ hα => BC.LftDead.dead rfl hα) Ω)).trans hchecked.toReorgEnd) a).mp ha
  /- round m463B (`reports/bc3-wB-m463.md`): **the walk's cover at the exit pass's entry**, built at
     the walk's start and carried along the walk step by step (`Env.WalkCov_m437A.postWalkStep_m463B`).
     Round m628A (P5c-H): the widened G_vis-only cover, established by
     `ReorgEnd.walkStartCovG_m628A` (G_vis at every trigger-class subject:
     `ReorgEnd.walkStartGVisAll_m628A`) -/
  have hcovW : Env.WalkCov_m437A D Δ (Γ.endLifetimes Alpha)
      (fun x => ∀ v, (BC.Binder.named x, v) ∈ Ω.curFrame.bindings → v.Endable D Δ (Γ.kill Alpha))
      Ω_w := by
    have hshape : Env.Shape_m49w3 Ω Ω'.dropDeadHidden :=
      (((Env.endHardShrBorrows_shr hdeadΞ Ω).shape_m49w3.trans
        hchecked.toReorgEnd.shape_m49w3).trans hmetadata.shape_m49w3).trans
        (Env.dropDeadHidden_shape_m49w3 Ω')
    have hK := hkit
      (fun X => Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) X ∧
        Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) X ∧
        Env.WalkCov_m437A D Δ (Γ.endLifetimes Alpha)
          (fun x => ∀ v, (BC.Binder.named x, v) ∈ Ω.curFrame.bindings →
            v.Endable D Δ (Γ.kill Alpha)) X)
      (fun X X' hs hX => by
        obtain ⟨hc₀, hf₀, hv₀⟩ := hX
        obtain ⟨-, hc₁, hf₁, -, hh₁, ha₁, -⟩ := hs.carry hc₀ hf₀
        exact ⟨hc₁, hf₁, hv₀.postWalkStep_m463B hs (fun a => by rw [hh₁])
          (fun p => by rw [ha₁])⟩)
      ⟨hstart.1, hstart.2, ReorgEnd.walkStartCovG_m628A _ hinv hgroup hend hchecked hif hmetadata
        hto' hstart.1 hshape.1 hshape.2 hPin hnone⟩
    exact hK.2.2
  obtain ⟨Ω₁, hpins, hsim, hto₁, hout₁, hhid₁, hv₁, hkc₁, -, hanc₁, htuN₁, hrf₁, hS₁, hup₁⟩ :=
    hX _ Ω_w hpend
      (hpreW (Env.EndableOrNoHard.endPinPremises hinv hend hchecked hmetadata hw' hhw' hto'
        hR1' hdying))
      hkw houW hnfW hmbW hrbW hLKW.1 hPLW hLKW.2.1 hLKW.2.2 hpin2VW
      (Env.ExitEndable.of_endableEntryRoots hinv hend (hbc.trans hto'))
      hvout hof
      /- the walk's `Fz`: the hidden lifetimes protected at the entry in the KILLED context
         (round m197A, plan round 7a of `reports/bc3-wI-m194.md`; ⊇ `Env.frz Γ Ω`,
         `Env.frz_subset_protKill_m194I`) -/
      (Env.prot (Γ.kill Alpha) Ω) (fun _ ha _ =>
        Env.protKill_exit_m194I (Env.endHardShrBorrows_shr hdeadΞ Ω) hchecked hmetadata hwa ha)
      /- OSV at the exit pass's start: from the stored conjunct `outer_anchor` (round m151D; the
         residue row `outerStruct_m146D` of round m146D is deleted). -/
      (hpend.toCore.core.outerAnch.views.osv hpend.toCore.hiddenWf.hidden_not_frozen_m147D)
      /- round m205B (plan 7c′ step E): the current frame's anchor form at the pass's entry
         (round m207B: `hcaW`, the step-F residue on the concrete steps) -/
      hcaW hcovW
  /- round m342B (R5 of `reports/bc3-wI-m311.md`): **the reach-tracked carry of the End**, at every
     depth `k`: the clause family of the frames below depth `k`, read in the End's entry at the
     positions below depth `k` (`Env.RFormsS_m297A.toSK_m342`), carried by the checked run (R1,
     `ReorgEnd.rFormsG_runExit_m302A`), the metadata End and the closing drop
     (`Env.RFormsG_m297A.endExit_m297A`), the post-phase walk (step by step,
     `Env.RFormsG_m297A.postWalkStep_m297A`; the DEAD-RIGHT-F selection by the widened gate,
     `Env.drMemberSel_of_frz_m302A`) and the exit pass (the contract's conjunct, `hrf₁`); the gate is
     removed downstream (`Env.RCarryG_m342.toR_m342`, `Call/Frame/RGate342.lean`). The subjects are those reached from `F` at the exit (the anchor pairs only shrink), unexposed at
     depth `k` along the End by P3-NR at the entry (`Env.TrackedUnexposedR_m210C.exAt_m342`, carried
     as P3-N for its family); the hidden lifetimes are kept. -/
  have hshrR := Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
    (fun _ hα => BC.LftDead.dead rfl hα) Ω
  have htrR : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hshrR).trans hchecked.toReorgEnd
  have hHid : ∀ a, a ∈ Ω₁.hidden ↔ a ∈ Ω.hidden := fun a => by
    rw [hhid₁, hwh, Env.hidden_dropDeadHidden, hmetadata.hidden_eq]
    exact ReorgEnd.hidden_iff htrR a
  have hRC : ∀ L : Finset Lifetime, L ⊆ Γ.frozen →
      Env.RCarryG_m342 D Δ L Γ Ω (Γ.endLifetimes Alpha) Ω₁ := by
    intro L hLf Φ hΦL hRL k F hF hx
    classical
    have hhwΩ : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
    have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
      simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
    have hshrN := hshrR
    have htrN := htrR
    /- the anchor pairs only shrink, the hidden lifetimes are kept -/
    have hA₁ : ∀ p ∈ Ω₁.anchors, p ∈ Ω.anchors := fun p hp => by
      have hp₁ : p ∈ Ω'.dropDeadHidden.anchors := by
        rw [← hWN.2.2.2]
        exact hanc₁.mem_iff.mp hp
      rw [Env.anchors_dropDeadHidden] at hp₁
      obtain ⟨ζ, η⟩ := p
      exact (ReorgEnd.anchors_iff htrN _).mp (hmetadata.mem_anchors.mp hp₁).1
    set Ssel := Ω₁.reach F with hSdef
    have hSΩ : Ssel ⊆ Ω.reach F := Env.reach_mono_of_anchors subset_rfl hA₁
    have hShΩ : ∀ x ∈ Ssel, x ∈ Ω.hidden := fun x hx =>
      List.mem_toFinset.mp (Env.reach_subset_hidden Ω F (hSΩ hx))
    have hFfr : F ⊆ Γ.frozen := fun a ha => hLf (Finset.mem_sdiff.mp (hF ha)).1
    /- the frame offsets along the End -/
    have hfΩ : Ω.frames = Ω_f.frames :=
      (hshrN.shape_m49w3.trans hchecked.toReorgEnd.shape_m49w3).1
    have hoff₁ : Call.Env.outOffset (k + 1) Ω_f = Call.Env.outOffset (k + 1) Ω :=
      Call.Env.outOffset_of_frames _ hfΩ
    have hoff₂ : Call.Env.outOffset (k + 1) Ω' = Call.Env.outOffset (k + 1) Ω_f :=
      Call.Env.outOffset_of_frames _ hmetadata.1
    have hoff₃ : Call.Env.outOffset (k + 1) Ω'.dropDeadHidden = Call.Env.outOffset (k + 1) Ω' :=
      Call.Env.outOffset_of_frames _ (Env.frames_dropDeadHidden Ω').symm
    /- P3-N at the subjects, tracked at depth `k`, from P3-NR at the End's entry, to the walk's
       start -/
    have hTU : Env.TrackedUnexposed D (fun _ => Ssel) (Env.exAt_m342 k Ssel) Ω :=
      hRL.exAt_m342 hhwΩ.1 (fun z hz hzh => hhwΩ.not_live z hzh (Γ.frozenLive (hLf hz)))
        hΦL hF hSΩ
    have hTUs : Env.TrackedUnexposed D (fun _ => Ssel) (Env.exAt_m342 k Ssel) Ω'.dropDeadHidden :=
      ((Env.TrackedUnexposed.endRun_m229B hinv hgroup hchecked hS hTU).endLifetimes_m229B
        hmetadata).dropDeadHidden_m237A
    /- the entry: the forms read at the positions below depth `k` -/
    have hvlΩ : ∀ {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
        EnvRead (Env.outFrames^[k] Ω) π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        BC.LftLe (Env.hctx Γ Ω) (some a) (some α₀) :=
      fun hr => Env.viewLe_iterate_m342 (fun hr' => hwfΩ.toWellFormed.viewLe_m107B hr') hr
    have h₀ : Env.RFormsG_m297A D Δ k Ssel Ω.hidden.toFinset (Env.hctx Γ Ω) Ω :=
      ((hx.mono hSΩ subset_rfl (Env.hctx_thaw_le Γ Ω)).toS hvlΩ).toSK_m342.toG
    have hleK : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
      Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhwΩ.not_live
        (fun x hx hl => hhwΩ.not_live x hx (Finset.mem_filter.mp hl).1)
        (fun c hc _ => hup_live c hc)
    have h₁ := ReorgEnd.rFormsG_runExit_m302A hinv hshrN hchecked hif hShΩ hleK hoff₁ h₀
    have h₂ := Env.RFormsG_m297A.endExit_m297A hif hmetadata hoff₂ hoff₃ h₁
    /- the walk -/
    have hSfrz : ∀ X : Env, X.anchors = Ω'.dropDeadHidden.anchors →
        Ssel ⊆ Env.frz (Γ.endLifetimes Alpha) X := fun X hX => by
      refine Env.reach_mono_of_anchors (fun a ha => ?_) (fun p hp => ?_)
      · rw [hfzE]
        exact hFfr ha
      · rw [hX, ← hWN.2.2.2]
        exact hanc₁.mem_iff.mp hp
    have hW := hkit
      (fun X => Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) X ∧
        Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) X ∧
        X.hidden = Ω'.dropDeadHidden.hidden ∧ X.anchors = Ω'.dropDeadHidden.anchors ∧
        X.upConstraints = Ω'.dropDeadHidden.upConstraints ∧
        Env.TrackedUnexposed D (fun _ => Ssel) (Env.exAt_m342 k Ssel) X ∧
        Env.RFormsG_m297A D Δ k Ssel Ω.hidden.toFinset
          (Env.hctx (Γ.endLifetimes Alpha) Ω'.dropDeadHidden) X)
      (fun X X' hs hX => by
        obtain ⟨hc₀, hf₀, hh₀, ha₀, hup₀, hu₀, hr₀⟩ := hX
        obtain ⟨-, hc₁, hf₁, -, hh₁, ha₁, -⟩ := hs.carry hc₀ hf₀
        have hK : Env.hctx (Γ.endLifetimes Alpha) X =
            Env.hctx (Γ.endLifetimes Alpha) Ω'.dropDeadHidden :=
          Env.hctx_congr (fun x => by rw [hh₀]) (fun q => by rw [ha₀]) hup₀
        refine ⟨hc₁, hf₁, hh₁.trans hh₀, ha₁.trans ha₀, hs.upConstraints_eq.trans hup₀,
          hs.tuN_m252B _ _ hu₀, ?_⟩
        exact hr₀.postWalkStep_m297A hc₀ hf₀ hu₀.selUnexposed_m342
          (fun i root Q α₀ a hi _ hα => Env.drMemberSel_of_frz_m302A (hSfrz X ha₀) i root Q α₀ a
            hi hα) hs (by rw [hK]; exact BC.Ctx.Le.refl _))
      ⟨hstart.1, hstart.2, rfl, rfl, rfl, hTUs, h₂⟩
    obtain ⟨-, -, hhw₀, haw₀, hupw₀, hTUw, hRw⟩ := hW
    have hKw : Env.hctx (Γ.endLifetimes Alpha) Ω_w =
        Env.hctx (Γ.endLifetimes Alpha) Ω'.dropDeadHidden :=
      Env.hctx_congr (fun x => by rw [hhw₀]) (fun q => by rw [haw₀]) hupw₀
    /- the exit pass -/
    have hR₁ : Env.RFormsGE_m315B D Δ k Ssel Ω.hidden.toFinset
        (Env.hctx (Γ.endLifetimes Alpha) Ω_w) Ω₁ :=
      hrf₁ k Ssel Ω.hidden.toFinset (fun x hx => by
          rw [hwh, Env.hidden_dropDeadHidden, hmetadata.hidden_eq]
          exact (ReorgEnd.hidden_iff htrN x).mpr (hShΩ x hx))
        hTUw (by rw [hKw]; exact hRw)
    have hK₁ : Env.hctx (Γ.endLifetimes Alpha) Ω₁ = Env.hctx (Γ.endLifetimes Alpha) Ω_w :=
      Env.hctx_congr (fun x => by rw [hhid₁]) (fun q => hanc₁.mem_iff) hup₁
    rw [hK₁]
    exact hR₁
  /- round m372B (`reports/bc3-wB-m372.md`, goal 3): **the per-depth carry of the syntactic
     clauses across the End** — `outer_mb_syn` and `outer_nf_syn` at every frozen set `F ⊆ Γ.frozen`
     in the frames from depth `2` on, in their fixed forms (gate and chains read at the End's entry,
     the offset `Call.Env.outOffset (k + 1) Ω`, round m443A: from depth `1` on) across the hard shared-borrow batch and the checked
     run (round m402A: V1's clauses in the run form with the pending exemption,
     `Env.MbSynN_m372B.endRun_m402A` / `Env.NfSynN_m372B.endRun_m402A`), the metadata End, the
     closing drop and the walk (the frames kept throughout), back to the depth forms at the walk's end (the offsets
     kept, `reach(F)` persisting, `Env.reach_persist_endExit`, the chains growing), then the exit
     pass (the contract's conjunct, `hS₁`) -/
  have hSyn : Env.SynCarry_m372B Γ.frozen Ω Ω₁ := by
    have hshrS := Env.endHardShrBorrows_shr hdeadΞ Ω
    have hfrA : ∀ a, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a → a.frames = Ω.frames := fun a ha =>
      (hshrS.shape_m49w3.trans ha.toReorgEnd.shape_m49w3).1.symm
    have hfr' : Ω'.dropDeadHidden.frames = Ω.frames :=
      (Env.frames_dropDeadHidden Ω').trans (hmetadata.1.symm.trans (hfrA _ hchecked))
    have hwalkF : Ω_w.frames = Ω'.dropDeadHidden.frames :=
      hkit (fun X => X.frames = Ω'.dropDeadHidden.frames) (fun _ _ hs hX => hs.frames_m372B.trans hX)
        rfl
    have hoffw : ∀ d, Call.Env.outOffset d Ω_w = Call.Env.outOffset d Ω := fun d =>
      Call.Env.outOffset_of_frames d (hwalkF.trans hfr').symm
    have hcl : ∀ (k : Nat) (X : Env), X.frames = Ω.frames →
        X.curFrame.bindings.length ≤ Call.Env.outOffset (k + 1) Ω := fun k X hX => by
      rw [Env.curLen_of_frames_m372B hX.symm]
      exact Env.curLen_le_outOffset_m372B k Ω
    have hfrL : Γ.frozen ⊆ (Γ.kill Alpha).live := by
      rw [← hgroup.killSet_frozen]
      exact (Γ.kill Alpha).frozenLive
    have hC₀ : Env.ChainSubTuD Ω Ω'.dropDeadHidden := fun x _ hx =>
      Env.chainSub_dropDeadHidden_tuD Ω' 0 x (hmetadata.chainSub_tuD 0 x
        (hchecked.chainSub_m360A x (hshrS.chainSub_m360A x hx)))
    have hC : ∀ a, Env.chain Ω a ⊆ Env.chain Ω_w a := fun a =>
      (hC₀ a).trans (Env.chain_sub_of_iff_m354A (fun x => by rw [hwh]) (fun p => hwa.mem_iff) a)
    refine ⟨fun F hF k hK => hS₁.1 F k ?_, fun F hF k hK => hS₁.2 F k ?_⟩
    · have hM₂ := (Env.MbSynN_m372B.endRun_m402A hinv hgroup hchecked hnone (hcl k Ω rfl) hK).1
      have hM₃ := (hM₂.endLifetimes_m372B hmetadata).dropDeadHidden_m372B
      have hM₄ := hkit (fun X => X.frames = Ω'.dropDeadHidden.frames ∧
          Env.MbSynN_m372B (Call.Env.outOffset (k + 1) Ω) (fun a => a ∉ F ∧ a ∉ Ω.reach F) Ω X)
        (fun X _ hs hX => ⟨hs.frames_m372B.trans hX.1,
          hX.2.postWalkStep_m372B hs (hcl k X (hX.1.trans hfr'))⟩) ⟨rfl, hM₃⟩
      exact Env.MbSynK_m372B.of_N'_m372B hM₄.2 (hoffw _)
        (Env.reach_persist_endExit hshrS hchecked hmetadata (hF.trans hfrL) hwa) hC
    · have hN₂ := (Env.NfSynN_m372B.endRun_m402A hinv hgroup hchecked hnone (hcl k Ω rfl) hK).1
      have hN₃ := (hN₂.endLifetimes_m372B hmetadata).dropDeadHidden_m372B
      have hN₄ := hkit (fun X => X.frames = Ω'.dropDeadHidden.frames ∧
          Env.NfSynN_m372B (Call.Env.outOffset (k + 1) Ω) (fun a => a ∉ F)
            (fun a => a ∉ F ∧ a ∉ Ω.reach F) Ω X)
        (fun X _ hs hX => ⟨hs.frames_m372B.trans hX.1,
          hX.2.postWalkStep_m372B hs (hcl k X (hX.1.trans hfr'))⟩) ⟨rfl, hN₃⟩
      exact Env.NfSynK_m372B.of_N'_m372B hN₄.2 (hoffw _)
        (Env.reach_persist_endExit hshrS hchecked hmetadata (hF.trans hfrL) hwa) hC
  have hUpEq : Ω₁.upConstraints = Ω.upConstraints := by
    have hwalkU : Ω_w.upConstraints = Ω'.dropDeadHidden.upConstraints :=
      hkit (fun X => X.upConstraints = Ω'.dropDeadHidden.upConstraints)
        (fun _ _ hs hX => hs.upConstraints_eq.trans hX) rfl
    exact hup₁.trans (hwalkU.trans ((Env.upConstraints_dropDeadHidden Ω').trans
      (hmetadata.2.2.trans (ReorgEnd.upConstraints_eq htrR))))
  have hAnchSub : ∀ p ∈ Ω₁.anchors, p ∈ Ω.anchors := fun p hp => by
    have hp₁ : p ∈ Ω'.dropDeadHidden.anchors := by
      rw [← hWN.2.2.2]
      exact hanc₁.mem_iff.mp hp
    rw [Env.anchors_dropDeadHidden] at hp₁
    obtain ⟨ζ, η⟩ := p
    exact (ReorgEnd.anchors_iff htrR _).mp (hmetadata.mem_anchors.mp hp₁).1
  refine ⟨Ω₁, (hrun.trans hdrop).trans hpins, hsim, hto₁.trans (hbc.trans hto'), hv₁,
    (hframe.trans hmetaFrame).trans ?_, fun L hL hΦ hP3 => ?_, ?_, hHid, hRC, hSyn, hUpEq,
    hAnchSub⟩
  rotate_right
  · /- round m262B: the N half — P3-N for every family across the End run
       (`Env.TrackedUnexposed.endRun_m229B`), the metadata End, the closing drop, the walk and the
       exit pass; the anchor pairs only shrink (the metadata End keeps those with a live anchor) -/
    have hshrN := Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
      (fun _ hα => BC.LftDead.dead rfl hα) Ω
    have htrN : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
      (ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hshrN).trans hchecked.toReorgEnd
    refine Env.NCarryR_m262B.of_anchorsSub_m262B (Γ := Γ) subset_rfl
      (by simpa only [Env.consAnonList_nil] using hinv.outerUnexposed)
      (by simpa only [Env.consAnonList_nil] using hinv.hiddenWf)
      (fun L Φ' h => htuN₁ L Φ' (hWN.2.2.1 L Φ'
        (((Env.TrackedUnexposed.endRun_m229B hinv hgroup hchecked hS h).endLifetimes_m229B
          hmetadata).dropDeadHidden_m237A))) fun p hp => ?_
    have hp₁ : p ∈ Ω'.dropDeadHidden.anchors := by
      rw [← hWN.2.2.2]
      exact hanc₁.mem_iff.mp hp
    rw [Env.anchors_dropDeadHidden] at hp₁
    obtain ⟨ζ, η⟩ := p
    exact (ReorgEnd.anchors_iff htrN _).mp (hmetadata.mem_anchors.mp hp₁).1
  · refine FrameTransport.trans ?_ hout₁
    refine FrameTransport.trans ?_ hwft
    rw [dropDeadHidden_outFrames Ω']
    exact FrameTransport.dropDeadHidden Ω'.outFrames
  · /- round m262B: the carried fact is P3-N; at the walk's start it is P3-N across the End run
       (`Env.TrackedUnexposed.endRun_m229B`), the metadata End and the closing drop; P3-X for the
       walk and the exit pass's kill carry is read off it (`.toX`) -/
    have hP3w : Env.TrackedUnexposed D L Φ Ω'.dropDeadHidden :=
      ((Env.TrackedUnexposed.endRun_m229B hinv hgroup hchecked hS hP3).endLifetimes_m229B
        hmetadata).dropDeadHidden_m237A
    /- round m133A (design KEEP, `reports/bc3-wA-m131.md` Checkpoint 5): the exit pass's carry
       needs no threaded fact, only P3-X at its entry `Ω_w` (the ACT-HF thread of rounds
       m118A–m128C and its bridging row `actTuEndRun_m122A` are deleted) -/
    have hP3x := (hWN.2.2.1 L Φ hP3w).toX
    exact ⟨(hcarryW L Φ hL hΦ (fun d _ ha hn => ⟨hL d ha, hn⟩)).trans (hkc₁ L Φ hL hP3x),
      htuN₁ L Φ (hWN.2.2.1 L Φ hP3w)⟩

end BorrowCheck.LLBCA.Call
