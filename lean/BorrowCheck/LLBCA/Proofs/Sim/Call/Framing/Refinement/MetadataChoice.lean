module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterAnchPhase
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealExitCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDrop
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXDrop
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackP3X
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RunArrival
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitPhase
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndPhaseChains
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SoftSlots
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedCrossPromiseKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkAL
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkStepQ183
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkCarry191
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
  | .bot (some _) _, _, h | .ifThenElse .., _, h => by
      simp [Value.dropDeadHidden, Value.loanAt_nil_iff_m46w3] at h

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
  exact key h.2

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

/-- **Gone at the end** (T3): after the metadata End and the closing drop of an End phase whose
    run ends with no lifetime of the run context (`hnone`), no mutable or virtual mutable loan of a
    dead lifetime is left anywhere (`Value.noLifetimeFor` asks every such loan's initial lifetime
    live). -/
theorem Env.goneAtEnd_m49w3 {D : BC.DeclCtx} {Γk : BC.LftCtx} {Ω_f Ω' : Env}
    (hnone : Ω_f.noLifetimeFor Γk) (hmeta : Env.EndLifetimes D Γk Ω_f Ω') {κ : Lifetime}
    (hdead : BC.LftDead (Env.hctx Γk Ω_f) (some κ)) {i : Nat} {b : BC.Binder} {r : Value}
    (hb : Ω'.dropDeadHidden.bindings[i]? = some (b, r)) (P : PathElems) : ¬ r.LoanAt P κ := by
  intro hl
  rw [Env.bindings_dropDeadHidden, List.getElem?_map] at hb
  obtain ⟨⟨b', r'⟩, hb', he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨n, hrn, hn⟩ := Value.loanAt_iff_read_m46w3.mp hl
  obtain ⟨Q', u', hru, hd⟩ := Read.dropDeadHidden_reflect r' hrn
  have hQ : ∃ Q, r'.LoanAt Q κ := by
    rcases hd with rfl | rfl
    · obtain ⟨Q, hQ⟩ := Value.dropDeadHidden_loanHead_m49w3 u' hn
      obtain ⟨m, hm, hm0⟩ := Value.loanAt_iff_read_m46w3.mp hQ
      exact ⟨Q' ++ Q, Value.loanAt_iff_read_m46w3.mpr ⟨m, hru.append hm, hm0⟩⟩
    · exact ⟨Q', Value.loanAt_iff_read_m46w3.mpr ⟨_, hru, hn⟩⟩
  obtain ⟨Q, hQ⟩ := hQ
  obtain ⟨m, hm, hm0⟩ := Value.loanAt_iff_read_m46w3.mp hQ
  obtain ⟨⟨b₀, r₀⟩, hsrc, -, hR⟩ := List.Forall₂.exists_of_getElem?_right hmeta.2 hb'
  obtain ⟨m₀, hm₀, hrel⟩ := Value.EndLifetimes.read_back_tu Q hR hm
  have h0 := Value.EndLifetimes.loanHead_back_m49w3 hrel hm0
  have hnl := Env.noLifetimeFor_read hnone
    (EnvRead.of_binding_m47w3 (p := ⟨i, Q⟩) hsrc hm₀)
  rcases Value.loanAt_nil_iff_m46w3.mp h0 with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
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
    .ofReal fun k _ _ _ _ hk => ?_, ?_⟩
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
  have hrel : Env.EndRel D (Env.hctx Ξ Ω) Ω Ω' := Env.EndLifetimes.iff_hctx.mp hend
  refine Env.KillCarry.ofOld
    ⟨fun k F _ hk => ?_, fun k F _ hk => ?_, fun k F hF hk x v' hm => ?_,
    .ofReal fun k _ _ _ _ hk => ?_, fun k F hF hb hA => ?_⟩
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
      have hr := List.Forall₂.getElem?_rel hend.right i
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
  obtain ⟨⟨b₀, r₀⟩, hsrc, -, hR⟩ := List.Forall₂.exists_of_getElem?_right hmeta.2 hb'
  obtain ⟨m₀, hm₀, hrel⟩ := Value.EndLifetimes.read_back_tu p.projs hR hrd
  exact h p m₀ hp (.of_binding_m47w3 hsrc hm₀) (hrel.hidShr_back_m49w3 hh)

/-- **T2: the pending positions are, after the closing drop, at or below an arrival point**
    (round m49, w3; closes the former residue `Env.ProgressOpen.pendingRunLanded_m41w3`). A
    pending position is at or below an arrival point in the run's coordinates at its landing step
    (`hPdA`, from `Call.Env.RunLandedM33.belowArr_m48w3`), hence in `Ω'`'s (same frames, `hfr`).
    Take its shortest prefix at or below an arrival point: the hidden shared loans strictly above
    it are `Ω₀`'s at the corresponding places (`hcorr`, the node-level companion), so each loan
    erased there by the closing drop is an `erase` step of `Ω₀`'s drop-robust coordinates
    (`Value.SwapCoord_m49w3.dropLift_m49w3`). -/
theorem Env.pendingRunLanded_m49w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {Ω₀ Ω_b Ω' : Env} {Pd : Nat → Path → Prop}
    (hfr : ∀ u, ReorgEnd D Δ K Ω_b u → u.frames = Ω'.frames)
    (hcorr : Env.RunNodeCorr_m49w3 Ω₀ Ω' (Env.ArrK_m48w3 K Ω₀))
    (hPdA : ∀ k q, Pd k q → ∃ u : Env, ReorgEnd D Δ K Ω_b u ∧
      (Ω₀.curFrame.bindings.length ≤ Call.Env.outOffset k u + q.pos →
        Env.BelowArrS_m49w3 Ω₀ (Env.ArrK_m48w3 K Ω₀) ⟨Call.Env.outOffset k u + q.pos, q.projs⟩))
    (k j : Nat) (Q' Qd : PathElems) (r : Value) (hP : Pd k ⟨j, Q'⟩)
    (hl : (Env.outFrames^[k] Ω').lookup j = some r) (hc : DropCorr r r.dropDeadHidden Q' Qd)
    (hout : Ω₀.curFrame.bindings.length ≤ Call.Env.outOffset k Ω' + j) :
    Env.BelowArr_m47w3 Ω₀ (Env.ArrK_m48w3 K Ω₀) ⟨Call.Env.outOffset k Ω' + j, Qd⟩ := by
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
  suffices key : ∀ (n : Nat) (Q₁ : PathElems), Q₁.length = n → Q₁ <+: Q' →
      Env.BelowArrS_m49w3 Ω₀ (Env.ArrK_m48w3 K Ω₀) ⟨Call.Env.outOffset k Ω' + j, Q₁⟩ →
      Env.BelowArr_m47w3 Ω₀ (Env.ArrK_m48w3 K Ω₀) ⟨Call.Env.outOffset k Ω' + j, Qd⟩ from
    key _ Q' rfl (List.prefix_refl _) hB
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro Q₁ hlen hpre hB1
      by_cases hmin : ∃ Q₂ : PathElems, Q₂.length < Q₁.length ∧ Q₂ <+: Q₁ ∧
          Env.BelowArrS_m49w3 Ω₀ (Env.ArrK_m48w3 K Ω₀) ⟨Call.Env.outOffset k Ω' + j, Q₂⟩
      · obtain ⟨Q₂, hlt, hp2, hB2⟩ := hmin
        exact ih Q₂.length (hlen ▸ hlt) Q₂ rfl (hp2.trans hpre) hB2
      · obtain ⟨a', b, r₀, Q₃, ha, hpos, hb0, hsc, hQ₃⟩ := hB1
        obtain ⟨S, hS⟩ := hQ₃.trans hpre
        rw [← hS] at hc
        obtain ⟨Qd₁, hpreQ, hhse⟩ := Value.SwapCoord_m49w3.dropLift_m49w3 hsc hc
          fun Q₂ R ℓ₂ w₂ hQ hr => by
            rcases hcorr ⟨Call.Env.outOffset k Ω' + j, Q₂⟩ _ hout
                (EnvRead.of_binding_m47w3 hbj hr) rfl with hnode | hbel
            · obtain ⟨b₂, r₂, P₂, n₀, hb₂, hr₂, hsc₂, hh₂⟩ := hnode
              have hb₀ : Ω₀.bindings[Call.Env.outOffset k Ω' + j]? = some (b, r₀) := by
                rw [← hb0, hpos]
              rw [hb₀] at hb₂
              simp only [Option.some.injEq, Prod.mk.injEq] at hb₂
              obtain ⟨-, rfl⟩ := hb₂
              exact ⟨P₂, n₀, hsc₂, hr₂, hh₂⟩
            · refine absurd ⟨Q₂, ?_, ?_, hbel⟩ hmin
              · have h₁ := hQ₃.length_le
                rw [hQ] at h₁
                simp only [List.length_append, List.length_cons] at h₁
                omega
              · exact List.IsPrefix.trans ⟨.loan :: R, hQ.symm⟩ hQ₃
        exact ⟨a', b, r₀, Qd₁, ha, hpos, hb0, hhse, hpreQ⟩

/-- **The landing invariant at the walk's start, assembled** (round m49, w3): from the shape of
    the phase (T1), gone at the end (T3) and the arrival points in the dropped coordinates (T2,
    `Call.Env.pendingRunLanded_m49w3`). An IFNH pending subject lies in a
    named binding (`Env.insideFoldedNotHiding_iff_along`), outside the current frame; its arrival
    point is a slot of `Ω₀` keyed by a dead lifetime, in the same binding (same binder), gone at
    the end: a landing slot. -/
theorem Env.pendingLandedInv_assemble_m49w3 {K : BC.LftCtx} {Ω₀ Ω' : Env}
    {Pd : Nat → Path → Prop} (hshape : Env.Shape_m49w3 Ω₀ Ω'.dropDeadHidden)
    (hgone : ∀ κ, BC.LftDead K (some κ) → ∀ (i : Nat) (b : BC.Binder) (r : Value) (P : PathElems),
      Ω'.dropDeadHidden.bindings[i]? = some (b, r) → ¬ r.LoanAt P κ)
    (hT2 : ∀ (k j : Nat) (Q' Qd : PathElems) (r : Value) (ℓ : LoanId) (α₀ a : Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value),
      Pd k ⟨j, Q'⟩ → (Env.outFrames^[k] Ω').lookup j = some r →
      DropCorr r r.dropDeadHidden Q' Qd →
      Ω₀.curFrame.bindings.length ≤ Call.Env.outOffset k Ω' + j →
      EnvRead (Env.outFrames^[k] Ω'.dropDeadHidden) ⟨j, Qd⟩
        (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      (Env.outFrames^[k] Ω'.dropDeadHidden).InsideFoldedNotHiding ⟨j, Qd⟩ α₀ →
      Env.BelowArr_m47w3 Ω₀ (Env.ArrK_m48w3 K Ω₀) ⟨Call.Env.outOffset k Ω' + j, Qd⟩) :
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
    obtain ⟨a', b, r₀, P, ha, hapos, hb, hhse, hPpre⟩ :=
      hT2 k j Q' Qd r ℓ α₀ a τ_p_0 τ_p w hpd hl hc houter hr hI
    obtain ⟨π, κ, hdead, hπpos, b', r₀', hb', hslot, -⟩ := ha
    rw [← hπpos, hb] at hb'
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have hb2 : Ω₀.bindings[Call.Env.outOffset k Ω' + j]? = some (b, r₀) := by
      have h' := hb
      rw [hapos] at h'
      exact h'
    obtain ⟨x, rd, hxd, -⟩ := Env.insideFoldedNotHiding_iff_along.mp hI
    simp only at hxd
    rw [BorrowCheck.LLBCA.Env.iterate_outFrames_getElem?, hoff] at hxd
    have hbx : b = .named x := hshape.binder hb2 hxd
    subst hbx
    obtain ⟨S, rfl⟩ := hPpre
    refine ⟨P, S, κ, rfl, ?_⟩
    simp only
    rw [hoff]
    exact ⟨houter, x, r₀, rd, a'.projs, hb2, hxd, hslot, hhse, hgone κ hdead _ _ _ P hxd⟩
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
  have hrel : Env.EndRel D (Env.hctx Ξ Ω) Ω Ω' := Env.EndLifetimes.iff_hctx.mp hend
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
    keeps it at every state. -/
def Env.EndPinsExitCarry (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (F : Finset Lifetime)
    (Γ : BC.LftCtx) (E : String → Prop) : Prop :=
  ∀ Ω : Env, Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω →
    Env.ExitKit D Δ Γ Ω → Env.ExitEndable D Δ Γ E Ω →
    (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
    Env.OuterFormsF D Δ (Env.hctx Γ.thaw Ω) F 1 Ω →
    ∀ Fz : Finset Lifetime, (∀ a ∈ Fz, a ∈ Ω.hidden → a ∈ Env.prot Γ Ω) →
    Env.OuterStructViews_m146D Γ Ω →
    ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
      FrameTransport Ω.outFrames Ω₁.outFrames ∧
      (∀ b ∈ Ω₁.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ F) → Env.TrackedUncrossableX D L Φ Ω →
        Env.KillCarry D Δ L Φ Γ Ω Γ Ω₁) ∧
      ∀ L Φ : Nat → Finset Lifetime,
        Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω₁

/-- TODO(selfref): **the open parts of P3 across the End phase** (B8's residue; round 22,
    `reports/bc3-w1-r22.md` part 2). The End phase's transport of P3-X (`Env.TrackedUncrossableX`
    since round m50; P3 before) is mechanized in `Env.TrackedUncrossable.endPhase` for every step
    but these facts (the open part now is (iii-c) only; (iii-k) proved round m55A):

    (i) **P3 at the End's entry** `Ω`: **removed from this residue in round m2 (w3)**. It was
       FALSE as a Lean proposition for a free `Φ` (crate C361 at `Φ = fun _ => Γ₀.frozen`). P3 at
       the entry is now a premise of `Env.TrackedUncrossable.endPhase` and of B8
       (`reorganization_endLifetimes_caller_framed_of`, which also returns P3 at its exit),
       threaded through `PreparedReorgFrameResult`, `Call.OutcomeCarry` (the carry of
       `Call.OutcomeFrame`) and the premises of the source and call interfaces
       (`SourceBlockAt`, `CallFrozenInductionStep`, …), established at the top level (where
       `Φ = fun _ => Γ.frozen` tracks nothing) and at each call entry
       (`Env.TrackedUncrossable.callEntry` and the residue `Env.P3DTransportOpen.p3CallEntry`).
       The steps without a mechanized P3 transport go through the `Env.P3DTransportOpen` rows
       `p3CallEntry`, `p3LiftFrozen` (verdicts there; `p3ReorgRun` and `p3EvalStmt` were
       replaced or proved in rounds m55A / m58A).
    (ii) **P3 across the give-back steps** (`DirectReorgEnd.GiveBack`) of the runtime cleanup:
       **removed from this residue in round m50 (worker B)**. As stated for full P3 it was FALSE
       (crate TA, `reports/bc3-w3-m27.md`: an arrival below a caller fold's `⊥` is crossable
       relative to the arrived fold's own field type). The threaded carry is now P3-X
       (`Env.TrackedUncrossableX`, P3 at exposed borrows; `Call.OutcomeCarry`, B8, the exit pass),
       and the part is the theorem `Env.TrackedUncrossableX.endPhase_giveBack_m50B`, proved from
       (iii-c) below and `Env.TrackedUncrossableX.giveBack_m50B`: arrived borrows are landed
       chain-free, hence not exposed (crate TA's `R` is this case). Its open rows are
       `Env.P3DTransportOpen.p3xSlotCross_m50B` (a crossing of an outer exposed borrow through a
       buried slot; UNKNOWN) and the existing `outerSlotRobust` (round m95D: the former row
       `p3xGbReserved_m50B`, the reserved give-backs creating a mutable borrow, FALSE as a bare
       proposition, is deleted; both are proved from the soft-slot landing of the reserved
       borrow's path, whose open input is the existing row `softSlotFold`). History: round m23 (w3)
       restricted it to `b.outFrames ≠ a.outFrames` (the others keep P3,
       `Env.TrackedUncrossable.of_outFrames_eq`); round m24 replaced m23's claim "only below a
       `⊥`" by `BC.SubtypeTF.loanLeftTarget_m24w3` (`reports/bc3-w3-m24.md` §2).
    Round 26 (M3a): the former part (iii), P3 across the dead-hidden cleanup, is proved
    (`Env.TrackedUncrossable.dropDeadHidden`: box/borrow paths now pass the loan nodes folded
    spines pass, so the removed hidden shared loans were transparent already).

    Round 31: the vacuous `hΦ : ∀ k, Γ₀.frozen ⊆ Φ k` (with `Γ₀` free, it held at `Γ₀.frozen = ∅`)
    is removed; `Φ` is the run's only through the callers.

    Round 40 (w3, the switch of B8 to the new walk `Env.postPhaseWalk_kit`): (iii) **P3D at the
    start of the post-phase walk** at the walk's families (`Γ'.live` tracked against `Γ.frozen`,
    `Γ' = Γ.endLifetimes Alpha`). Round 45: derived by the caller from `Env.P3D.endPhase_dl`
    (the give-backs' landing half proved, `Env.OuterLoansLandedD.giveBack`; the dying outer loans
    from `loans_landed` and `NoOutliveFrozen`); the TU half at the entry is `sim_inv`'s
    `tracked_uncrossable`. Open here are only its other premises: (iii-a) the landing half at the
    entry: **removed round 49** (Fix B of `reports/bc3-inv-entrycut.md`: the landing reads the
    whole environment, so it follows from `loans_landed`,
    `Env.OuterLoansLandedD.of_loansLanded_kst`);
    (iii-e) **round 59 (w3, K11″ K-END): dropped.** The End run is moved to the K11 form
    `Env.P3DK`: its landing half is `Env.P3D.endPhase_dl` at the empty tracked family (no TU-D
    obligation; the give-backs' landing half proved), its promise half (iii-k) below (now a
    theorem); the
    former entry TU-D (FALSE: crates InvK11N, DesK11R, `reports/bc3-design-k11.md` K2) and the
    give-backs' TU-D half (iii-b) are gone;
    (iii-k) the promise half at the walk's start: **removed from this residue in round m55A
    (worker A)**. It is the theorem `Env.TrackedCrossPromise.endPhase_iiik_m55A`, from
    `promise_landed` at the entry (`Env.PromiseLandedInv.outer`) by the TCP-S kit
    (`Call/Frame/TrackedCrossPromiseKit.lean`: every End-run step but the give-backs, the three
    hard-slot give-backs, `Env.TrackedCrossPromise.endPhase_m55A`), with (iii-c) below for the
    give-backs' chains; its open rows are `Env.P3DParked_m132D.tcpGiveBackSoft_m55A`,
    `tcpEndLifetimes_m55A`, `tcpDropDeadHidden_m55A`, `tcpSlotLive_m55A` (and the kit's existing
    `coversHolder`, `writeHolder`, `outerSlotRobust`). Left here: (iii-c) the anchor-chain
    inclusions across the give-backs at the depths their moved content leaves
    (`DirectReorgEnd.GiveBackCrossAt`: source in the frames below, receiving slot newer; UNKNOWN,
    `reports/bc3-inv-gbcyc.md` §5, claim GB-10). Round 50: the other depths and the in-place
    give-backs are proved (`DirectReorgEnd.GiveBack.chainSub_tuD`). Round 46: the chains across
    the other steps of the runtime cleanup (`DirectReorgEnd.chainSub_tuD`) and across the
    metadata End (`Env.EndLifetimes.chainSub_tuD`) are proved. P3D along the walk is
    `Env.P3DNext`, by `Env.PostWalkStep.p3DNext` (w3, round 59).
    Round m132D (`reports/bc3-wI-m130.md` plan R1): B8 no longer computes (iii) — the P3DK /
    P3DNext thread (`Env.TrackedCrossPromise.endPhase_iiik_m55A`, `Env.P3D.endPhase_dl`,
    `Env.PostWalkStep.p3DNext`) only filled a component of `Env.ProgressPremises` no proved lemma
    read; it is parked (its rows are the fields of `Env.P3DParked_m132D` /
    `Env.WalkParked_m132D`, explicit hypotheses of the kit). What this lemma owes, (iii-c), is
    still read by the live P3-X path (`Env.TrackedUncrossableX.endPhase_giveBack_m50B`).

    **B8's open dependencies** (`reorganization_endLifetimes_caller_framed_of`; the transitive
    constants of its proof, a `getUsedConstants` walk, rounds 31–32), besides this lemma — a
    HISTORICAL list (round m183A: several entries are deleted — `Env.exitStep_outerKillCarry_TODO`,
    `Env.ExitWrapVStep.carry_TODO`, the rows `mbKeepProt`, `landingOpen`, `walkCrossH`; the current
    list is the census `reports/bc3-wI-m181-census.md` cp. 4; this lemma itself is reached only
    through the P3-X transport `Env.TrackedUncrossableX.endPhase_giveBack_m50B`):
    * `Env.OuterFormsCarry.touchOpen_TODO`, at the rows `mbKeepProt` (UNKNOWN), `landingOpen`
      (UNKNOWN), `outerWrapAtUnc` (TRUE-argued, not mechanised, with `hcrossH`), `walkCrossH`
      (UNKNOWN; deleted round 41, unused) and `outerWrapAt` (TRUE-argued; through
      `touch_TODO`'s dispatcher). Round 32:
      `srcPhase` closed by `ReorgEnd.CheckedAt`, `outerWrapAtLegacy` deleted;
    * `Env.CallerContainerBelow.residual_open_live_TODO` (`belowWrite`, `mbKeepContainer`;
      UNKNOWN);
    * `Env.ProgressOpen.residue_TODO` (round m7; the former `Env.postWalk_progress_TODO`) and
      `Env.WalkOpen.residue_TODO` (w3, `Env.postPhaseWalk_kit`;
      round 40) and
      `ReorgEnd.tckResidual_open_TODO` (`Core/FksExit.lean`, through `ReorgEnd.tckResidual_rest`).
    Its `hX` (the exit pins' carry) is discharged by its callers
    (`reorganization_endLifetimes_frameTransport(_of)`; the former residue
    `Env.exitStep_outerKillCarry_TODO` is deleted, round m118A: its entry half is the row
    `actTuAtExit_m115I`, narrowed in round m122A to `Env.P3DTransportOpen.actTuEndRun_m122A`
    (ACT-TU⁺ at the end of the runtime cleanup), restated in round m128C (ACT-HF after the
    metadata End; the dead-hidden cleanup and the post-phase walk by
    `Call/Frame/ActHFEndRun128.lean`) used here, its per-step half the theorem
    `Env.actHFExitStable_m128C` (round m128C; ACT-TU⁺'s `Env.actTUExitStable_m118A`, round m120A,
    before); round m133A (design KEEP, `reports/bc3-wA-m131.md`): no fact is threaded any more,
    `actTuEndRun_m122A` is deleted, and the crossing steps read the row
    `Env.P3DTransportOpen.crossGapTracked_m131A` inside their carries), which add
    `Env.ExitWrapVStep.carry_TODO`,
    `Env.exitLive_arlOther_TODO`, `Env.arlPath_deadClause_adtRest_TODO` and w3's `exitLiveWalk_*`
    residues (`reorganization_endLifetimes_frameTransport`'s docstring). -/
theorem Env.TrackedUncrossable.endPhase_TODO {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω') :
      ∀ a b, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
          (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
        DirectReorgEnd.GiveBack D Δ (Env.hctx (Γ.kill Alpha) Ω) a b →
        ∀ k, DirectReorgEnd.GiveBackCrossAt a b k →
          Env.ChainSubTuD (Env.outFrames^[k] a) (Env.outFrames^[k] b) := by
  sorry

/-- **TCP-S across the give-backs of the End's runtime cleanup** (round m55A; the promise twin of
    `Env.TrackedUncrossableX.endPhase_giveBack_m50B`): the dying outer loans are landed along the
    run (`ReorgEnd.Checked.dyingOuterLanded`, with the chain inclusions of
    `Env.TrackedUncrossable.endPhase_TODO` (iii-c)), a dying lifetime is not hidden, and a
    give-back keeps TCP-S by `Env.TrackedCrossPromise.giveBack_m55A`, for a frozen family `Φ`
    (frozen lifetimes are live in the End's context, `Env.hctx_frozen_live_tuD`). Round m132D:
    parked with B8's P3DK thread (no caller; the TCP-S rows are the fields of the explicit
    hypothesis `Env.P3DParked_m132D`). Round m132D (plan R3): the soft slots of all five kinds
    landed chain-free (`Env.SoftSlotsLanded`, which `Env.TrackedCrossPromise.giveBack_m55A` reads)
    are now the explicit hypothesis `hslF`: the End run's producer delivers only the borrow-slot
    kinds (`ReorgEnd.Checked.softSlotsLanded`, `Env.BorrowSlotsLanded_m130I`). -/
theorem Env.TrackedCrossPromise.endPhase_giveBack_m55A {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hpark : Env.P3DParked_m132D D)
    {Γ : BC.LftCtx} {L Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hΦ : ∀ k, Φ k ⊆ Γ.frozen)
    (hslF : ∀ a, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      Env.SoftSlotsLanded D (Env.hctx Γ Ω).frozen a) :
    ∀ a b, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      DirectReorgEnd.GiveBack D Δ (Env.hctx (Γ.kill Alpha) Ω) a b →
      Env.TrackedCrossPromise D L Φ a → Env.TrackedCrossPromise D L Φ b := by
  have hCg := Env.TrackedUncrossable.endPhase_TODO hinv hgroup hchecked hmetadata
  have hC : ∀ a b, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      DirectReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) a b →
      ∀ k, Env.ChainSubTuD (Env.outFrames^[k] a) (Env.outFrames^[k] b) :=
    fun a b ha hs => hs.chainSub_tuD fun hg => hg.chainSub_tuD (hCg a b ha hg)
  have hLL : Env.LoansLandedOuter D Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.loansLandedOuter
  have houter : Env.OuterFrozen Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen
  have hclosed : Ω.ClosedCycles := hinv.closedCycles
  have hshr := Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
    (fun _ hα => BC.LftDead.dead rfl hα) Ω
  have hdl₀ : Env.DyingOuterLanded D (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
    ((Env.P3D.of_landing_tuD (Env.DyingOuterLanded.of_loansLanded hLL hgroup)).shrEnvEnd hshr).2
  intro a b ha hg hP
  have hdla : Env.DyingOuterLanded D (Env.hctx (Γ.kill Alpha) Ω) a :=
    ha.dyingOuterLanded hC (fun _ ha' => ReorgEnd.Checked.softSlotsLanded houter hclosed hgroup ha')
      (Env.hctx_frozen_live_tuD hgroup) hdl₀
  have hctxa : Env.hctx (Γ.kill Alpha) a = Env.hctx (Γ.kill Alpha) Ω :=
    ReorgEnd.hctx_eq ((ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hshr).trans ha.toReorgEnd)
  have hGh : ∀ α₀, α₀ ∉ (Env.hctx (Γ.kill Alpha) Ω).live → α₀ ∉ a.hidden := fun α₀ hα hh =>
    hα (by
      rw [← hctxa, Env.hctx_live_mem_iff]
      exact .inr hh)
  exact hP.giveBack_m55A hpark hg hdla hGh
    (fun k x hx => Env.hctx_frozen_live_tuD hgroup x (Finset.mem_union_left _ (hΦ k hx)))
    (hg.chainSub_tuD (hCg a b ha hg)) (hslF a ha)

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
      Env.SoftSlotsLanded D (Env.hctx Γ Ω).frozen a) :
    Env.TrackedCrossPromise D (fun _ => (Γ.endLifetimes Alpha).live) (fun _ => Γ.frozen)
      Ω'.dropDeadHidden := by
  have hCg := Env.TrackedUncrossable.endPhase_TODO hinv hgroup hchecked hmetadata
  have hP : Env.TrackedCrossPromise D (fun _ => Γ.live) (fun _ => Γ.frozen) Ω :=
    Env.PromiseLandedOuter.outer_m90I
      (by simpa only [Env.consAnonList_nil] using hinv.promiseLandedOuter)
  have hend := Env.TrackedCrossPromise.endPhase_m55A hpark hchecked hmetadata hP
    (Env.TrackedCrossPromise.endPhase_giveBack_m55A hpark hinv hgroup hchecked hmetadata
      (fun _ => subset_rfl) hslF)
    (fun a b ha hs => hs.chainSub_tuD fun hg => hg.chainSub_tuD (hCg a b ha hg))
    hmetadata.chainSub_tuD
  refine hend.mono_m55A (fun _ x hx => ?_) fun _ => subset_rfl
  simp only [BC.LftCtx.endLifetimes, BC.LftCtx.kill, Finset.mem_filter] at hx
  exact hx.1

/-- **P3-X across the give-backs writing outside the current frame** (round m50, worker B; the
    former part (ii) of `Env.TrackedUncrossable.endPhase_TODO`, FALSE for full P3 by crate TA of
    `reports/bc3-w3-m27.md`): along the End run's runtime cleanup, the dying outer loans are landed
    (`Env.DyingOuterLanded.of_loansLanded` at the entry, carried by
    `ReorgEnd.Checked.dyingOuterLanded` with the chain inclusions of `endPhase_TODO` (iii-c)), the
    soft slots are landed (`ReorgEnd.Checked.softSlotsLanded`), a dying lifetime is not hidden, and
    a give-back keeps P3-X by `Env.TrackedUncrossableX.giveBack_m50B` (open rows:
    `Env.P3DTransportOpen.p3xSlotCross_m50B`, `outerSlotRobust`, and `softSlotFold` through the
    soft-slot landing; round m95D: the row `p3xGbReserved_m50B` is deleted and the premise
    `b.outFrames ≠ a.outFrames`, read only by it, dropped). Round m183A (census m181I cp. 3, kernel
    cut walk): the landing kit used here (`Env.OuterLoansLandedIn.slotWrite`,
    `ReorgEnd.Checked.dyingOuterLanded`, `…softSlotsLanded`) is reached from the top-level theorem
    only through this P3-X transport, so the rows `outerSlotRobust` and `softSlotFold` serve P3-X
    alone (the "shared with the landing transport" of earlier rounds is true of the text, not of
    the reached proof). -/
theorem Env.TrackedUncrossableX.endPhase_giveBack_m50B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {L Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω') :
    ∀ a b, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      DirectReorgEnd.GiveBack D Δ (Env.hctx (Γ.kill Alpha) Ω) a b →
      Env.TrackedUncrossableX D L Φ a → Env.TrackedUncrossableX D L Φ b := by
  have hCg := Env.TrackedUncrossable.endPhase_TODO hinv hgroup hchecked hmetadata
  have hC : ∀ a b, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      DirectReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) a b →
      ∀ k, Env.ChainSubTuD (Env.outFrames^[k] a) (Env.outFrames^[k] b) :=
    fun a b ha hs => hs.chainSub_tuD fun hg => hg.chainSub_tuD (hCg a b ha hg)
  have hLL : Env.LoansLandedOuter D Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.loansLandedOuter
  have houter : Env.OuterFrozen Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen
  have hclosed : Ω.ClosedCycles := hinv.closedCycles
  have hshr := Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
    (fun _ hα => BC.LftDead.dead rfl hα) Ω
  have hdl₀ : Env.DyingOuterLanded D (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
    ((Env.P3D.of_landing_tuD (Env.DyingOuterLanded.of_loansLanded hLL hgroup)).shrEnvEnd hshr).2
  intro a b ha hg hP
  have hdla : Env.DyingOuterLanded D (Env.hctx (Γ.kill Alpha) Ω) a :=
    ha.dyingOuterLanded hC (fun _ ha' => ReorgEnd.Checked.softSlotsLanded houter hclosed hgroup ha')
      (Env.hctx_frozen_live_tuD hgroup) hdl₀
  have hctxa : Env.hctx (Γ.kill Alpha) a = Env.hctx (Γ.kill Alpha) Ω :=
    ReorgEnd.hctx_eq ((ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hshr).trans ha.toReorgEnd)
  have hGh : ∀ α₀, α₀ ∉ (Env.hctx (Γ.kill Alpha) Ω).live → α₀ ∉ a.hidden := fun α₀ hα hh =>
    hα (by
      rw [← hctxa, Env.hctx_live_mem_iff]
      exact .inr hh)
  exact Env.TrackedUncrossableX.giveBack_m50B hg hP hdla hGh
    (ReorgEnd.Checked.softSlotsLanded houter hclosed hgroup ha) (Env.hctx_frozen_live_tuD hgroup)

/-- **P3-X at the start of the post-phase wrap walk** (round 22; P3-X since round m50): P3-X at
    the End's entry, carried across the ending of the hard shared borrows
    (`Env.TrackedUncrossableX.shrEnvEnd_m23`), the runtime cleanup
    (`ReorgEnd.Checked.trackedUncrossableX_m23`: leaf writes and same-children rewrites; the
    give-backs by `Env.TrackedUncrossableX.endPhase_giveBack_m50B`), the metadata End
    (`Env.TrackedUncrossableX.endLifetimes_m23`) and the dead-hidden cleanup
    (`dropDeadHidden_m24`). -/
theorem Env.TrackedUncrossable.endPhase {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) :
    Env.TrackedUncrossableX D L Φ Ω'.dropDeadHidden := by
  /- The give-backs: the former part (ii), `Env.TrackedUncrossableX.endPhase_giveBack_m50B`
     (round m50; since round m95D for every give-back, not only those writing outside the current
     frame). -/
  have hgb := Env.TrackedUncrossableX.endPhase_giveBack_m50B (L := L) (Φ := Φ) hinv hgroup
    hchecked hmetadata
  have hs : Env.TrackedUncrossableX D L Φ
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
    hP3.shrEnvEnd_m23 (Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
      (fun _ hα => BC.LftDead.dead rfl hα) Ω)
  exact ((hchecked.trackedUncrossableX_m23 hgb hs).endLifetimes_m23 hmetadata).dropDeadHidden_m24

/-- Actual lifetime-ending realization with caller-image preservation. The BC view and the
initial lifetimes of every named caller binding are kept by the runtime cleanup, by the metadata
ending (chosen to keep them, `select_metadata_named_outer`) and by the functional dead-hidden
cleanup. The caller kill-steps are carried outside the per-depth frozen sets `Φ` of the run
(above the base frozen set). The pin premises need R1′ when a root is not endable (`hR1'`,
`Env.VisibleHiddenProtIfHard`, `reports/bc3-audit-r1.md` §2.4), and `hdying`
(`Env.DyingLoansIfHard`, `reports/bc3-inv-g19.md` §3.2) likewise. -/
theorem reorganization_endLifetimes_caller_framed_of
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hendable : Env.EndableOrNoHard D Δ (Γ.kill Alpha)
      (Env.hctx (Γ.kill Alpha) Ω) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.kill Alpha) Ω.toBC Ω_r)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hX : ∀ E, Env.EndPinsExitCarry D Δ Γ₀ Γ.frozen (Γ.endLifetimes Alpha) E)
    (hR1' : Env.VisibleHiddenProtIfHard D Δ (Γ.kill Alpha) Ω)
    (hdying : Env.DyingLoansIfHard D Δ (Γ.kill Alpha) Ω) :
    ∃ Ω', Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω'.outFrames ∧
      ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → (∀ k, Γ₀.frozen ⊆ Φ k) →
          Env.TrackedUncrossableX D L Φ Ω →
          Env.KillCarry D Δ L Φ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
            Env.TrackedUncrossableX D L Φ Ω' := by
  have hi := hinv.toReorgInvariantOf hgroup hendable hend
  have hclosed : Ω.ClosedCycles := hinv.closedCycles
  have houter : Env.OuterFrozen Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen
  obtain ⟨Ω_f, hsteps, hchecked, hif, hnone, hclosedf, hvf, hframe, hkf⟩ :=
    cleanup_run_caller_framed hf hi hinv houter hclosed hvars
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
     family, no P3-X, and `Env.WalkOpen.walkP3X_m139A`; the kit carries properties kept at that
     gate, `Env.WalkStableAt`).
     P3 at the walk's start is `Env.TrackedUncrossable.endPhase`, whose open parts are
     `Env.TrackedUncrossable.endPhase_TODO`'s (round 22, `reports/bc3-w1-r22.md` part 2). -/
  have hpl' : Env.PinnedLinks D Δ (Γ.endLifetimes Alpha) Ω' := hif.pinnedLinks_endLifetimes hmetadata
  have horc' : Env.OuterRevealedCovered D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden :=
    (hinv.outerRevealed_endLifetimes hgroup).2 Ω_f Ω' _ hchecked hif hnone hclosedf
    hmetadata
  have hac' : Env.AnchorsContained (Γ.endLifetimes Alpha) Ω' :=
    hif.anchorsContained_finish hmetadata
  have hacyc' : Ω'.BorrowDepAcyclic := hmetadata.borrowDepAcyclic hif.borrowDepAcyclic
  have hvf' : Env.VarPayloadsFrozen (Γ.endLifetimes Alpha) Ω' :=
    Env.VarPayloadsFrozen.mono hv' (fun a ha => by
      change a ∈ (Γ.kill Alpha).frozen
      rw [hgroup.killSet_frozen]
      exact hf ha)
  have hstart : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden ∧
      Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden := by
    have haa : Env.AnchorsAcyclic Ω' :=
      (hif.anchorsAcyclic.mono fun _ hp => (hmetadata.mem_anchors.mp hp).1).real
    have hfks : Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden :=
      Env.FrozenKillStepsPreWrap.reorgEnd_exit hinv (Env.endHardShrBorrows_shr hdeadΞ Ω) hchecked
        hif hmetadata hi.sourceAt_endableRoots_batch (fun hm he => Env.mem_endableRootPos hm he)
        (fun _ h => h)
    obtain ⟨-, hst, -⟩ := Env.dropDeadHidden_simPreWrap hw'.declsWf hw' hd' hc' hacyc' hhw' hf'
      hA' hp' hpl' hfks horc' hac' hvf' haa
    exact ⟨hst.toCore, hst.frozenKillStepsPre.preWrap⟩
  have hΓW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω'.dropDeadHidden Ω₁ →
      Env.hctx (Γ.endLifetimes Alpha) Ω'.dropDeadHidden = Env.hctx (Γ.endLifetimes Alpha) Ω₁ := by
    intro Ω₁ hreach
    obtain ⟨-, -, -, -, hh, ha, -⟩ := Env.postWalk_carry hreach hstart.1 hstart.2
    exact Env.hctx_congr (fun a => by rw [hh]) fun p => by rw [ha]
  obtain ⟨Ω_w, hdrop, hpend, hbc, hvw, hpreW, hwft, -, hwa, hnl, hkit⟩ :=
    Env.postPhaseWalk_kit hinv (Env.endHardShrBorrows_shr hdeadΞ Ω) hchecked hif hmetadata hw' hd'
      hc' hacyc' hhw' hf' hA' hp' hpl' horc' hac' hvf' hgroup
      (by simpa only [Env.consAnonList_nil] using hinv.loansLandedOuter) hΓW
      hi.sourceAt_endableRoots_batch (fun hm he => Env.mem_endableRootPos hm he) (fun _ h => h)
  have hkw : Env.ExitKit D Δ (Γ.endLifetimes Alpha) Ω_w :=
    (hkit _ ((Env.ExitKitRest.walkStable Δ _).toAt_m139A _)
      (Env.ExitKitRest.endPhase hinv (Env.endHardShrBorrows_shr hdeadΞ Ω) hchecked
        hmetadata)).toExitKit
  /- round m139A (`reports/m138D-part-C.md` C2–C3): the walk's kill carry for a family `L`
     tracked against `Φ'`, at the walk's own gate tied to it (`hTr`), without P3-X
     (`Env.PostWalkStep.walkCarry_m163B`; round m191A: the row `Env.WalkOpen.walkCarry_m139A` owes
     only the covers); P3-X along the walk separately
     (`Env.WalkOpen.walkP3X_m139A`) -/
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
        exact ⟨hc₁, hf₁,
          hk₀.trans (Env.PostWalkStep.walkCarry_m163B hc₀ hf₀ hs hTr)⟩)
      ⟨hstart.1, hstart.2, Env.KillCarry.refl _ _⟩
    exact hK.2.2
  have hwx : ∀ L Φ' : Nat → Finset Lifetime,
      Env.TrackedUncrossableX D L Φ' Ω'.dropDeadHidden → Env.TrackedUncrossableX D L Φ' Ω_w := by
    intro L Φ' hP3
    have hK := hkit
      (fun X => Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) X ∧
        Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) X ∧
        Env.TrackedUncrossableX D L Φ' X)
      (fun X X' hs hX => by
        obtain ⟨hc₀, hf₀, hp₀⟩ := hX
        obtain ⟨-, hc₁, hf₁, -⟩ := hs.carry hc₀ hf₀
        exact ⟨hc₁, hf₁, Env.PostWalkStep.walkP3X_m163B hc₀ hs hp₀⟩)
      ⟨hstart.1, hstart.2, hP3⟩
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
        fun x hx hl => by
          cases (BC.Ctx.Le.killSet_self Γ Alpha).2 x (hX x hx) with
          | emptyDead hα_eq => cases hα_eq
          | dead hα_eq hn => cases hα_eq; exact hn hl
    /- round m33 (F-a1): the End run carries the landed live-viewed IFNH subjects pending
       (`Env.KillCarryQ`); the walk's landing wrap releases them (`Env.PostWalkStep.walkStepQ_m163B`,
       round m40; proved m163B / m183A) -/
    obtain ⟨Pd', hQ, hPd⟩ := hkf Φ' hΦ L hL
    have hQ' := (Env.KillCarryQ.ofCarry (Pd := fun _ _ => False) hctx).trans hQ
    have hP : Env.KillCarry D Δ L Φ' (Γ.kill Alpha) Ω_f (Γ.endLifetimes Alpha) Ω_w :=
      (Env.KillCarry.endLifetimes hD hwff hnone hmetadata fun k _ ha =>
        hgroup.frozen_live (hL k ha)).trans
        ((Env.KillCarry.dropDeadHidden Ω').trans (hwc L Φ' hTr))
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
    have hcorr : Env.RunNodeCorr_m49w3 Ω Ω'
        (Env.ArrK_m48w3 (Env.hctx (Γ.kill Alpha) Ω) Ω) :=
      (hchecked.nodeCorr_m49w3 hrun₀ ((Env.endHardShrBorrows_shr hdeadΞ Ω).nodeCorr_m49w3
        (.refl Ω _))).2.endLifetimes_m49w3 hmetadata
    have hfr : ∀ u, ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) u → u.frames = Ω'.frames :=
      fun u hu => hu.shape_m49w3.1.symm.trans
        (hchecked.toReorgEnd.shape_m49w3.trans hmetadata.shape_m49w3).1
    have hLI₀ := Env.pendingLandedInv_assemble_m49w3 hshape
      (fun κ hd _ _ _ P hb => Env.goneAtEnd_m49w3 hnone hmetadata (by rw [hctxf]; exact hd) hb P)
      fun k j Q' Qd r _ _ _ _ _ _ hP hl hc hout _ _ =>
        Env.pendingRunLanded_m49w3 hfr hcorr (fun k q hq => (hPd k q hq).belowArr_m48w3 hrun₀)
          k j Q' Qd r hP hl hc hout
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
  obtain ⟨Ω₁, hpins, hsim, hto₁, hout₁, hv₁, hkc₁, htu₁⟩ :=
    hX _ Ω_w hpend
      (hpreW (Env.EndableOrNoHard.endPinPremises hinv hend hchecked hmetadata hw' hhw' hto'
        hR1' hdying))
      hkw (Env.ExitEndable.of_endableEntryRoots hinv hend (hbc.trans hto')) hvout hof
      (Env.frz Γ Ω) (fun _ ha _ =>
        Env.outerProt_exit (Env.endHardShrBorrows_shr hdeadΞ Ω) hchecked hmetadata hgroup hwa ha)
      /- OSV at the exit pass's start: from the stored conjunct `outer_anchor` (round m151D; the
         residue row `outerStruct_m146D` of round m146D is deleted). -/
      (hpend.toCore.core.outerAnch.views.osv hpend.toCore.hiddenWf.hidden_not_frozen_m147D)
  have hrun : Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' :=
    Reorg.single (.endLifetimes hgroup (hi.endableDying (hinv.phaseOuterFacts_entry hgroup)) rfl
      hsteps hnone hclosedf hmetadata)
  refine ⟨Ω₁, (hrun.trans hdrop).trans hpins, hsim, hto₁.trans (hbc.trans hto'), hv₁,
    (hframe.trans hmetaFrame).trans ?_, fun L hL hΦ hP3 => ?_⟩
  · refine FrameTransport.trans ?_ hout₁
    refine FrameTransport.trans ?_ hwft
    rw [dropDeadHidden_outFrames Ω']
    exact FrameTransport.dropDeadHidden Ω'.outFrames
  · have hP3w := Env.TrackedUncrossable.endPhase hinv hgroup hchecked hmetadata hP3
    /- round m133A (design KEEP, `reports/bc3-wA-m131.md` Checkpoint 5): the exit pass's carry
       needs no threaded fact, only P3-X at its entry `Ω_w` (the ACT-HF thread of rounds
       m118A–m128C and its bridging row `actTuEndRun_m122A` are deleted) -/
    have hP3x := hwx L Φ hP3w
    exact ⟨(hcarryW L Φ hL hΦ fun d _ ha hn => ⟨hL d ha, hn⟩).trans (hkc₁ L Φ hL hP3x),
      htu₁ L Φ hP3x⟩

end BorrowCheck.LLBCA.Call
