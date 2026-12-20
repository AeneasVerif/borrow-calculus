module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.ReturnFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.HeldPinned
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.RenamingFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RevealCoverHctx
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CarryLevels
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWalkEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.WalkCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterP7d
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterKillCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PendingCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillStepsV
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterP7dV2
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealEndStep
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

/-!
# The kill-step carry across a call

`Eval-Call-Body-Return` changes the frames below the caller only through the callee's body: the
arguments are evaluated in the caller's frame, the callee's frame is pushed above it and popped
after the return, and the result is written in the caller's frame. The carry of the call is the
body's, one frame deeper, the hidden lifetimes of the caller's environment only shrinking around
the body. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A write adds only the hidden lifetimes of the written value. -/
theorem EnvWrite.hidden_mem {Ω Ω' : Env} {π : Path} {w : Value} (h : EnvWrite Ω π w Ω') :
    ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden ∨ a ∈ w.hidden := by
  cases h with
  | base hl hwr hΩ =>
      subst hΩ
      intro a ha
      rcases Env.mem_hidden_update a ha with h | h
      · exact .inl h
      · rcases hwr.hidden_subset a h with h | h
        · exact .inl (Env.mem_hidden_of_lookup hl a h)
        · exact .inr h

/-- Storing a held value at a place, the overwritten value pushed: no new hidden lifetime. -/
theorem EnvWrite.store_hidden_mem {Ω Ω_w : Env} {π : Path} {v old : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π v Ω_w) :
    ∀ a ∈ (Ω_w.pushAnon old).hidden, a ∈ (Env.consAnonList [v] Ω).hidden := by
  intro a ha
  have he : (Ω_w.pushAnon old).hidden = old.hidden ++ Ω_w.hidden := by
    simp [Env.hidden, Env.bindings_pushAnon]
  rw [he, List.mem_append] at ha
  simp only [Env.consAnonList, Env.hidden_consAnon, List.mem_append]
  rcases ha with ha | ha
  · exact .inr (EnvRead.hidden_subset hr a ha)
  · rcases EnvWrite.hidden_mem hw a ha with h | h
    · exact .inr h
    · exact .inl h

private theorem evalFields_hidden {H : List Lifetime} {n : Nat} {vs : List Value}
    {Ωs : List Env} (hlen : vs.length = n) (henvs : Ωs.length = n + 1)
    (hstep : ∀ i (hi : i < n),
      (∀ a ∈ (Env.consAnonList (vs.take i).reverse Ωs[i]).hidden, a ∈ H) →
      ∀ a ∈ (Env.consAnon vs[i] (Env.consAnonList (vs.take i).reverse Ωs[i + 1])).hidden, a ∈ H)
    (hstart : ∀ a ∈ (Ωs[0]'(by omega)).hidden, a ∈ H) :
    ∀ a ∈ (Env.consAnonList vs.reverse (Ωs[n]'(by omega))).hidden, a ∈ H := by
  have hwalk : ∀ i (hi : i ≤ n),
      ∀ a ∈ (Env.consAnonList (vs.take i).reverse (Ωs[i]'(by omega))).hidden, a ∈ H := by
    intro i hi
    induction i with
    | zero => simpa using hstart
    | succ i ih =>
        have hnext := hstep i (by omega) (ih (by omega))
        have htake : (vs.take (i + 1)).reverse = vs[i] :: (vs.take i).reverse := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
          simp
        rw [htake]
        exact hnext
  have hlast := hwalk n le_rfl
  have htake : vs.take n = vs := hlen ▸ (List.take_length (l := vs))
  rwa [htake] at hlast

/-- **Operand evaluation adds no hidden lifetime**: a moved value leaves its place, a copy has
    none, and the components of a tuple or constructor come from the environment. -/
theorem EvalOp.hidden_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {op : BC.Operand} {v : Value} (h : EvalOp D Δ Γ Ω op v Ω') {H : List Lifetime}
    (hΩ : ∀ a ∈ Ω.hidden, a ∈ H) : ∀ a ∈ (Env.consAnon v Ω').hidden, a ∈ H := by
  induction h with
  | move _ hp _ _ hw =>
      intro a ha
      rw [Env.hidden_consAnon] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hΩ a (EnvRead.hidden_subset (place_envRead hp) a ha)
      · rcases EnvWrite.hidden_mem hw a ha with h | h
        · exact hΩ a h
        · simp [Value.hidden] at h
  | copy _ _ hc hout =>
      subst hout
      rw [Env.hidden_consAnon, hc.hidden_nil]
      exact hΩ
  | lit _ hv hout =>
      subst hv hout
      simpa [Env.hidden_consAnon, Value.hidden] using hΩ
  | literalValue _ hv hout =>
      subst hv hout
      simpa [Env.hidden_consAnon, Value.hidden] using hΩ
  | tuple _ hv henvs hfirst hlast hvalues _ ih =>
      subst hv
      have hfields := evalFields_hidden hvalues henvs ih (hfirst ▸ hΩ)
      intro a ha
      rw [Env.hidden_consAnon, List.mem_append] at ha
      apply hfields a
      rw [Env.mem_hidden_consAnonList]
      rcases ha with ha | ha
      · simp only [Value.hidden, Values.mem_hidden] at ha
        obtain ⟨u, hu, hau⟩ := ha
        exact .inl ⟨u, List.mem_reverse.mpr hu, hau⟩
      · exact .inr (hlast ▸ ha)
  | cons _ hv henvs hfirst _ _ _ _ _ _ _ hvalues _ hlast ih =>
      subst hv
      have hfields := evalFields_hidden hvalues henvs ih (hfirst ▸ hΩ)
      intro a ha
      rw [Env.hidden_consAnon, List.mem_append] at ha
      apply hfields a
      rw [Env.mem_hidden_consAnonList]
      rcases ha with ha | ha
      · simp only [Value.hidden, List.nil_append, Values.mem_hidden] at ha
        obtain ⟨u, hu, hau⟩ := ha
        exact .inl ⟨u, List.mem_reverse.mpr hu, hau⟩
      · exact .inr (hlast ▸ ha)

/-- A write keeps every folded value of the environment, but those of the overwritten value. -/
theorem EnvWrite.folds_mem {Ω Ω' : Env} {π : Path} {old new : Value} (hw : EnvWrite Ω π new Ω')
    (hr : EnvRead Ω π old) : ∀ f ∈ Ω.folds, f ∈ Ω'.folds ∨ f ∈ old.folds := by
  cases hw with
  | base hl hwv hΩ =>
      subst hΩ
      cases hr with
      | base hl' hrd =>
          rw [hl] at hl'
          cases hl'
          intro f hf
          have hp := Env.folds_swap_perm hl hrd hwv
          rcases List.mem_append.mp (hp.mem_iff.mpr (List.mem_append_right _ hf)) with h | h
          · exact .inr h
          · exact .inl h

/-- A write of a value with the folded values of the overwritten one keeps the folded values. -/
theorem EnvWrite.folds_perm_of_eq {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) (hf : new.folds = old.folds) :
    Ω'.folds.Perm Ω.folds := by
  cases hw with
  | base hl hwv hΩ =>
      subst hΩ
      cases hr with
      | base hl' hrd =>
          rw [hl] at hl'
          cases hl'
          have hp := Env.folds_swap_perm hl hrd hwv
          rw [hf] at hp
          exact (List.perm_append_left_iff _).mp hp

/-- The folded values of a written value are folded values of the environment. -/
theorem EnvWrite.new_folds_mem {Ω Ω' : Env} {π : Path} {new : Value} (hw : EnvWrite Ω π new Ω') :
    ∀ f ∈ new.folds, f ∈ Ω'.folds := by
  cases hw with
  | base hl hwv hΩ =>
      subst hΩ
      intro f hf
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup (Env.lookup_update_self hl)
      exact List.mem_flatMap.mpr ⟨_, hb, Read.folds_subset hwv.readback f hf⟩

/-- Storing a held value at a place, the overwritten value pushed, permutes the folded values. -/
theorem EnvWrite.store_folds_perm {Ω Ω_w : Env} {π : Path} {v old : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π v Ω_w) :
    (Ω_w.pushAnon old).folds.Perm (Env.consAnon v Ω).folds := by
  have he : (Ω_w.pushAnon old).folds = old.folds ++ Ω_w.folds := by
    simp [Env.folds, Env.bindings_pushAnon]
  rw [he, Env.folds_consAnon]
  cases hw with
  | base hl hwv hΩ =>
      subst hΩ
      cases hr with
      | base hl' hrd =>
          rw [hl] at hl'
          cases hl'
          exact Env.folds_swap_perm hl hrd hwv

private theorem evalFields_folds {S : List (List Lifetime × Option Lifetime)} {n : Nat}
    {vs : List Value} {Ωs : List Env} (hlen : vs.length = n) (henvs : Ωs.length = n + 1)
    (hstep : ∀ i (hi : i < n),
      ∀ f ∈ (Env.consAnonList (vs.take i).reverse Ωs[i]).folds,
        f ∈ (Env.consAnon vs[i] (Env.consAnonList (vs.take i).reverse Ωs[i + 1])).folds)
    (hstart : ∀ f ∈ S, f ∈ (Ωs[0]'(by omega)).folds) :
    ∀ f ∈ S, f ∈ (Env.consAnonList vs.reverse (Ωs[n]'(by omega))).folds := by
  have hwalk : ∀ i (hi : i ≤ n),
      ∀ f ∈ S, f ∈ (Env.consAnonList (vs.take i).reverse (Ωs[i]'(by omega))).folds := by
    intro i hi
    induction i with
    | zero => simpa using hstart
    | succ i ih =>
        have htake : (vs.take (i + 1)).reverse = vs[i] :: (vs.take i).reverse := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
          simp
        intro f hf
        rw [htake]
        exact hstep i (by omega) f (ih (by omega) f hf)
  have hlast := hwalk n le_rfl
  have htake : vs.take n = vs := hlen ▸ (List.take_length (l := vs))
  rwa [htake] at hlast

/-- **Operand evaluation keeps the folded values**: a moved value is held, a copy and a literal
    write nothing, and the components of a tuple or constructor are held in it. -/
theorem EvalOp.folds_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {op : BC.Operand} {v : Value} (h : EvalOp D Δ Γ Ω op v Ω') :
    ∀ f ∈ Ω.folds, f ∈ (Env.consAnon v Ω').folds := by
  induction h with
  | move _ hp _ _ hw =>
      intro f hf
      rw [Env.folds_consAnon, List.mem_append]
      exact (EnvWrite.folds_mem hw (place_envRead hp) f hf).symm
  | copy _ _ _ hout =>
      subst hout
      intro f hf
      rw [Env.folds_consAnon]
      exact List.mem_append_right _ hf
  | lit _ _ hout =>
      subst hout
      intro f hf
      rw [Env.folds_consAnon]
      exact List.mem_append_right _ hf
  | literalValue _ _ hout =>
      subst hout
      intro f hf
      rw [Env.folds_consAnon]
      exact List.mem_append_right _ hf
  | tuple _ hv henvs hfirst hlast hvalues _ ih =>
      subst hv
      have hfields := evalFields_folds hvalues henvs ih (S := _) (fun f hf => hfirst ▸ hf)
      intro f hf
      have h' := hfields f hf
      rw [Env.folds_consAnonList, List.mem_append] at h'
      rw [Env.folds_consAnon, List.mem_append]
      rcases h' with h' | h'
      · left
        simp only [Value.folds, Values.folds_eq_flatMap, List.mem_flatMap] at h' ⊢
        obtain ⟨u, hu, hfu⟩ := h'
        exact ⟨u, List.mem_reverse.mp hu, hfu⟩
      · exact .inr (hlast ▸ h')
  | cons _ hv henvs hfirst _ _ _ _ _ _ _ hvalues _ hlast ih =>
      subst hv
      have hfields := evalFields_folds hvalues henvs ih (S := _) (fun f hf => hfirst ▸ hf)
      intro f hf
      have h' := hfields f hf
      rw [Env.folds_consAnonList, List.mem_append] at h'
      rw [Env.folds_consAnon, List.mem_append]
      rcases h' with h' | h'
      · left
        simp only [Value.folds, Values.folds_eq_flatMap, List.mem_cons, List.mem_flatMap] at h' ⊢
        obtain ⟨u, hu, hfu⟩ := h'
        exact .inr ⟨u, List.mem_reverse.mp hu, hfu⟩
      · exact .inr (hlast ▸ h')

/-- The arguments of a call, evaluated in sequence and held, add no hidden lifetime. -/
theorem EvalOp.chain_hidden_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {ops : List BC.Operand} {Ωs : Nat → Env} {υs : Nat → Value} (h0 : Ωs 0 = Ω)
    (hchain : ∀ k < ops.length, ∀ op_k, ops[k]? = some op_k →
      EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)) op_k (υs k)
        (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1)))) :
    ∀ k ≤ ops.length,
      ∀ a ∈ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)).hidden, a ∈ Ω.hidden := by
  intro k
  induction k with
  | zero =>
      intro _ a ha
      simpa [h0] using ha
  | succ k ih =>
      intro hk a ha
      have hstep := EvalOp.hidden_mem
        (hchain k (by omega) ops[k] (List.getElem?_eq_getElem (by omega))) (ih (by omega))
      have he : ((List.range (k + 1)).map υs).reverse = υs k :: ((List.range k).map υs).reverse :=
        by simp [List.range_succ]
      rw [he] at ha
      exact hstep a ha

/-- The arguments of a call, evaluated in sequence and held, keep the folded values. -/
theorem EvalOp.chain_folds_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {ops : List BC.Operand} {Ωs : Nat → Env} {υs : Nat → Value} (h0 : Ωs 0 = Ω)
    (hchain : ∀ k < ops.length, ∀ op_k, ops[k]? = some op_k →
      EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)) op_k (υs k)
        (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1)))) :
    ∀ k ≤ ops.length, ∀ f ∈ Ω.folds,
      f ∈ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)).folds := by
  intro k
  induction k with
  | zero =>
      intro _ f hf
      simpa [h0] using hf
  | succ k ih =>
      intro hk f hf
      have hstep := EvalOp.folds_mem
        (hchain k (by omega) ops[k] (List.getElem?_eq_getElem (by omega))) f (ih (by omega) f hf)
      have he : ((List.range (k + 1)).map υs).reverse = υs k :: ((List.range k).map υs).reverse :=
        by simp [List.range_succ]
      rw [he]
      exact hstep

theorem Env.iterate_outFrames_succ (k : Nat) (Ω : Env) :
    Env.outFrames^[k + 1] Ω = Env.outFrames^[k] Ω.outFrames :=
  Function.iterate_succ_apply _ _ _

theorem Env.outFrames_eq_of_afterCurFrame {Ω₁ Ω₂ : Env}
    (h : Ω₁.afterCurFrame = Ω₂.afterCurFrame) : Ω₁.outFrames = Ω₂.outFrames :=
  congrArg (fun E : Env => Env.mk (E.elems.drop 1) ∅) h

theorem Env.iterate_outFrames_substLifetimes (σ : Lifetime → Lifetime) (k : Nat) (Ω : Env) :
    Env.outFrames^[k] (Ω.substLifetimes σ) = (Env.outFrames^[k] Ω).substLifetimes σ := by
  induction k generalizing Ω with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, rename_outFrames, ih]

/-- A renaming fixing the live lifetimes of a context fixes the context. -/
theorem BC.LftCtx.substLifetimes_eq_of_live {Γ : BC.LftCtx} {σ : Lifetime → Lifetime}
    (h : ∀ a ∈ Γ.live, σ a = a) : Γ.substLifetimes σ = Γ := by
  apply BC.LftCtx.ext
  · ext a
    simp only [BC.LftCtx.substLifetimes, Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [h b hb]
      exact hb
    · exact fun ha => ⟨a, ha, h a ha⟩
  · ext a
    simp only [BC.LftCtx.substLifetimes, Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [h b (Γ.frozenLive hb)]
      exact hb
    · exact fun ha => ⟨a, ha, h a (Γ.frozenLive ha)⟩
  · ext c
    simp only [BC.LftCtx.substLifetimes, Finset.mem_image]
    have hfix : ∀ c ∈ Γ.constraints, BC.LftConstraint.substLifetimes σ c = c := by
      intro c hc
      obtain ⟨hs, hl⟩ := Γ.liveValid c hc
      cases c
      simp only [BC.LftConstraint.substLifetimes] at hs hl ⊢
      rw [h _ hs, h _ hl]
    constructor
    · rintro ⟨c', hc', rfl⟩
      rw [hfix c' hc']
      exact hc'
    · exact fun hc => ⟨c, hc, hfix c hc⟩

/-- The kill-steps of the step's own invariant (`frozen_kill_steps`, the disjunct outside the
    current frame), at every depth, thawed: the borrows whose initial lifetime is not frozen. Reads the invariant's
    `Env.hctx` into the thawed carry context `Env.hctx Γ.thaw Ω`. -/
theorem Env.SimInvariant.callerKillSteps_thaw {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (h : Env.SimInvariant D Δ Γ [] Ω) (F : Finset Lifetime)
    (hFh : ∀ a ∈ F, a ∉ Ω.hidden) (k : Nat) :
    Env.CallerKillSteps D Δ Γ.thaw (F \ Γ.frozen) (Env.hctx Γ.thaw Ω) (Env.outFrames^[k] Ω) :=
  ((Env.SimInvariant.callerKillSteps h F (by simpa only [Env.consAnonList_nil] using hFh)
    ).iterate_outFrames k).mono_ctx (Env.hctx_le_thaw Γ Ω)
    fun _ ha _ => Finset.mem_sdiff.mp ha

/-- No tracked lifetime, no obligation. -/
theorem Env.CallerKillSteps.empty {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Θ : BC.LftCtx} {Ω : Env} : Env.CallerKillSteps D Δ Γ ∅ Θ Ω :=
  fun _ _ _ _ _ _ _ _ _ _ hF => absurd hF (Finset.notMem_empty _)

/-- The carried covers of the frames below the current one are carried covers of the frames below
    any deeper frame. -/
theorem Env.RevealPayload.iterate_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} (h : Env.RevealPayload D Δ G F Ω) (k : Nat) :
    Env.RevealPayload D Δ G F (Env.outFrames^[k] Ω) := by
  intro x root Q₀ e R y c u hmem
  refine h x root Q₀ e R y c u ?_
  rw [← Function.iterate_succ_apply' Env.outFrames, Function.iterate_succ_apply] at hmem
  exact Env.mem_bindings_of_mem_iterate_outFrames k hmem

/-- FKS v2 (O) read from the invariant: the outer-view kill-steps of `Ω` in its own context,
    for the borrows whose initial lifetime is not hidden and whose current or initial lifetime is
    not frozen (`Env.FrozenKillSteps2W.real`). -/
theorem Env.SimInvariant.callerKillStepsV {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (h : Env.SimInvariant D Δ Γ [] Ω) :
    Env.CallerKillStepsV D Δ (fun α₀ a => α₀ ∉ Ω.hidden ∧ a ∉ Ω.hidden ∧
        (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen))
      (Env.hctx Γ Ω) Ω := by
  have h2 := h.frozenKillSteps2.real.1.2
  simp only [Env.consAnonList_nil] at h2
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
  exact h2 π_b ℓ α₀ a τ_p_0 τ_p w ⟨hr, hnv, hout, fun hm => hP.1 (List.mem_toFinset.mp hm),
    fun hm => hP.2.1 (List.mem_toFinset.mp hm), hP.2.2⟩

/-- **Tracked lifetimes are not hidden** (`hidden_wf`): the carried outer-view clauses, whose
    initial and current lifetimes are tracked (`α₀ ∈ Z`, `a ∈ F`, both live), are clauses of FKS
    v2 (O), whose initial and current lifetimes are not hidden. With the current lifetimes `F` not
    frozen, the invariant gives the carried clauses at the entry of a call
    (`Env.SimInvariant.callerKillStepsV`). -/
theorem Env.SimInvariant.callerKillStepsV_tracked {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (h : Env.SimInvariant D Δ Γ [] Ω) {Z F : Finset Lifetime}
    (hZ : Z ⊆ Γ.live) (hFl : F ⊆ Γ.live) (hF : Disjoint F Γ.frozen) :
    Env.CallerKillStepsV D Δ (fun α₀ a => α₀ ∈ Z ∧ a ∈ F) (Env.hctx Γ Ω) Ω := by
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using h.hiddenWf
  exact (Env.SimInvariant.callerKillStepsV h).mono
    (fun α₀ a hP => ⟨fun hh => hhw.not_live α₀ hh (hZ hP.1),
      fun hh => hhw.not_live a hh (hFl hP.2),
      .inl (Finset.disjoint_left.mp hF hP.2)⟩) (BC.Ctx.Le.refl _)

/-- **The outer-view carry across a substitution of lifetimes compatible with the context**
    (twin of the `steps` part of `Env.KillCarry.substCompat`): a pair tracked after it comes from
    a tracked pair, or has a lifetime in `N`, for which the clauses are given (`hnew`). -/
theorem Env.KillStepsCarryV.substCompat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    [hc : LftSubstCompat σ Ξ.thaw] (hsep : LftSubstSep σ Ω.hidden) (N : Finset Lifetime)
    (hpre : ∀ k a, a ∉ N → σ a ∈ L k → σ a = a)
    (hnew : ∀ k, Env.CallerKillStepsV D Δ (fun α₀ a => (α₀ ∈ N ∨ a ∈ N) ∧ σ α₀ ∈ L k ∧ σ a ∈ L k)
      (Env.hctx Ξ.thaw Ω) (Env.outFrames^[k] Ω))
    (hnewT : ∀ k, Env.CallerKillStepsV D Δ (fun _ a => a ∈ N ∧ σ a ∈ L k ∧ σ a ∉ Φ k)
      (Env.hctx Ξ.thaw Ω) (Env.outFrames^[k] Ω)) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω (BC.LftCtx.substLifetimes σ Ξ) (Ω.substLifetimes σ) := by
  obtain ⟨hcW, hleW, -, -⟩ := Env.hctx_subst_of_extend (σ := σ) (Γ := Ξ.thaw) (Ω := Ω)
    ⟨LftSubstCompat.extend_sep (fun c hc => absurd hc List.not_mem_nil) hsep, by
      rw [Env.hidden_substLifetimes]
      exact LftSubstCompat.tight_extend_sep (hc := hc) (ηs := Ω.hidden) (C := [])
        (fun c hc => absurd hc List.not_mem_nil) hsep⟩
    (fun c _ _ hnh hmh => by
      rw [Env.hidden_substLifetimes, List.mem_map] at hmh
      obtain ⟨η, hη, he⟩ := hmh
      exact hnh (hsep η hη c.longer he.symm ▸ hη))
  rw [BC.LftCtx.substLifetimesTight_thaw] at hleW
  refine ⟨fun k Z F hZ hF h => ?_, fun k F hF h => ?_⟩
  swap
  · /- round m290B: the view-tracked half — a tracked view after the substitution is the
       source's view, or a lifetime of `N` (`hnewT`); the initial lifetime is free -/
    have hpre' : Env.CallerKillStepsV D Δ (fun _ a => σ a ∈ F) (Env.hctx Ξ.thaw Ω)
        (Env.outFrames^[k] Ω) := by
      intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
      obtain ⟨hFL, hFΦ⟩ := Finset.mem_sdiff.mp (hF hP)
      by_cases hN : a ∈ N
      · exact hnewT k π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout ⟨hN, hFL, hFΦ⟩
      · have h₂ := hpre k a hN hFL
        exact h π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout (h₂ ▸ hP)
    have h' := Env.CallerKillStepsV.substCompat (P := fun _ a => a ∈ F) (hcΘ := hcW) σ hpre'
    rw [Env.iterate_outFrames_substLifetimes]
    exact h'.mono (fun _ _ => id) hleW
  have hpre' : Env.CallerKillStepsV D Δ
      (fun α₀ a => σ α₀ ∈ Z ∧ σ a ∈ F ∧ (σ α₀ ∉ Φ k ∨ σ a ∉ Φ k)) (Env.hctx Ξ.thaw Ω)
      (Env.outFrames^[k] Ω) := by
    intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
    by_cases hN : α₀ ∈ N ∨ a ∈ N
    · exact hnew k π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout ⟨hN, hZ hP.1, hF hP.2.1⟩
    · rw [not_or] at hN
      have h₁ := hpre k α₀ hN.1 (hZ hP.1)
      have h₂ := hpre k a hN.2 (hF hP.2.1)
      have h₃ := hP.2.2
      rw [h₁, h₂] at h₃
      exact h π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout ⟨h₁ ▸ hP.1, h₂ ▸ hP.2.1, h₃⟩
  have h' := Env.CallerKillStepsV.substCompat
    (P := fun α₀ a => α₀ ∈ Z ∧ a ∈ F ∧ (α₀ ∉ Φ k ∨ a ∉ Φ k)) (hcΘ := hcW) σ hpre'
  rw [Env.iterate_outFrames_substLifetimes]
  exact h'.mono (fun _ _ => id) hleW

/-- **The outer-view carry across a collapse** of `α` onto `β` (twin of the `steps` part of
    `Env.KillCarry.collapse`). A borrow whose current lifetime is `α`, or whose initial lifetime is
    `α`, has its kill-step at its current lifetime from the step's own FKS v2 (O), widened to a
    non-frozen initial lifetime (`α` is neither frozen nor hidden). -/
theorem Env.KillStepsCarryV.collapse {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Γ : BC.LftCtx} {Ω : Env} {σ : Lifetime → Lifetime} {α β : Lifetime} (hmap : σ α = β)
    (heq : BC.LftEq Γ (some α) (some β)) (hnot : α ∉ Γ.frozen) (hfix : ∀ a ≠ α, σ a = a)
    (hαH : α ∉ Ω.hidden) (hβH : β ∉ Ω.hidden) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hL : ∀ k, L k ⊆ Γ.frozen) :
    Env.KillStepsCarryV D Δ L Φ Γ Ω (BC.LftCtx.substLifetimes σ Γ) (Ω.substLifetimes σ) := by
  have heq' : BC.LftEq Γ.thaw (some α) (some β) :=
    ⟨(BC.Ctx.Le.thaw_self Γ).lftLe heq.1, (BC.Ctx.Le.thaw_self Γ).lftLe heq.2⟩
  have : LftSubstCompat σ Γ.thaw := LftSubstCompat.of_collapse hmap heq' hfix
  obtain ⟨hfixH, hpreH⟩ := collapse_fixesHidden hmap hfix hαH hβH
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hnh : ∀ k, ∀ a ∈ L k, a ∉ Ω.hidden := fun k a ha hh =>
    hhw.not_live a hh (Γ.frozenLive (hL k ha))
  /- round m290B: the view-tracked half at the collapsed view `α` (any initial lifetime): FKS v2 (O)
     for a non-hidden `α₀`, P2-K-W for a hidden one (`α` is neither frozen nor hidden) -/
  have hT : ∀ k, Env.CallerKillStepsV D Δ (fun _ a => a ∈ ({α} : Finset Lifetime) ∧
      σ a ∈ L k ∧ σ a ∉ Φ k) (Env.hctx Γ.thaw Ω) (Env.outFrames^[k] Ω) := by
    have hP2 : Env.CallerKillStepsV D Δ
        (fun α₀ a => α₀ ∈ Ω.hidden ∧ a ∉ Ω.hidden ∧ a ∉ Γ.frozen) (Env.hctx Γ Ω) Ω := by
      have h2 := hinv.fksViewKillProt
      simp only [Env.consAnonList_nil] at h2
      intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
      exact h2 π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout (List.mem_toFinset.mpr hP.1)
        (fun hm => hP.2.1 (List.mem_toFinset.mp hm)) hP.2.2
    rintro k π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout ⟨hN, -, -⟩
    have hall := (((Env.SimInvariant.callerKillStepsV hinv).or hP2).iterate_outFrames k).mono
      (fun _ _ => id) (Env.hctx_le_thaw Γ Ω)
    obtain rfl : a = α := Finset.mem_singleton.mp hN
    by_cases hh : α₀ ∈ Ω.hidden
    · exact hall π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout (.inr ⟨hh, hαH, hnot⟩)
    · exact hall π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout (.inl ⟨hh, hαH, .inl hnot⟩)
  refine Env.KillStepsCarryV.substCompat σ
    (fun η hη y he => hpreH η hη y (he.trans (hfixH η hη))) {α}
    (fun _ a ha _ => hfix a fun he => ha (Finset.mem_singleton.mpr he)) (fun k => ?_) hT
  have hO := ((Env.SimInvariant.callerKillStepsV hinv).iterate_outFrames k).mono (fun _ _ => id)
    (Env.hctx_le_thaw Γ Ω)
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout ⟨hN, hσ₀, hσa⟩
  by_cases ha : a = α
  · subst ha
    refine hO π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout ⟨fun hh => ?_, hαH, .inl hnot⟩
    by_cases h₀ : α₀ = a
    · exact hαH (h₀ ▸ hh)
    · exact hnh k α₀ (by rwa [hfix α₀ h₀] at hσ₀) hh
  · have h₀ : α₀ = α := by
      rcases hN with hN | hN
      · exact Finset.mem_singleton.mp hN
      · exact absurd (Finset.mem_singleton.mp hN) ha
    exact hO π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout
      ⟨fun hh => hαH (h₀ ▸ hh), fun hh => hnh k a (by rwa [hfix a ha] at hσa) hh, .inr (h₀ ▸ hnot)⟩

/-- **The carry across a substitution of lifetimes compatible with the context** (it identifies
    only equal lifetimes) keeping the hidden lifetimes apart, from `Ξ` to `σ(Ξ)`. A tracked
    borrow (node) comes from a tracked one, or has its initial (hard initial) lifetime in `N`, for
    which the kill-steps (`hnew`) and the covers (`hnewR`) are given. -/
theorem Env.KillCarry.substCompat {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime) [hc : LftSubstCompat σ Ξ.thaw]
    (hsep : LftSubstSep σ Ω.hidden) (N : Finset Lifetime)
    (hpre : ∀ k a, a ∉ N → σ a ∈ L k → σ a = a)
    (hnew : ∀ k, Env.CallerKillSteps D Δ Ξ.thaw N (Env.hctx Ξ.thaw Ω) (Env.outFrames^[k] Ω))
    (hnewR : ∀ k, Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) N (Env.outFrames^[k] Ω))
    (hfixL : ∀ k, ∀ a ∈ L k, σ a = a)
    (hV : Env.KillStepsCarryVW D Δ L Φ Ξ Ω (BC.LftCtx.substLifetimes σ Ξ) (Ω.substLifetimes σ)) :
    Env.KillCarry D Δ L Φ Ξ Ω (BC.LftCtx.substLifetimes σ Ξ) (Ω.substLifetimes σ) := by
  obtain ⟨hcW, hleW, -, -⟩ := Env.hctx_subst_of_extend (σ := σ) (Γ := Ξ.thaw) (Ω := Ω)
    ⟨LftSubstCompat.extend_sep (fun c hc => absurd hc List.not_mem_nil) hsep, by
      rw [Env.hidden_substLifetimes]
      exact LftSubstCompat.tight_extend_sep (hc := hc) (ηs := Ω.hidden) (C := [])
        (fun c hc => absurd hc List.not_mem_nil) hsep⟩
    (fun c _ _ hnh hmh => by
      rw [Env.hidden_substLifetimes, List.mem_map] at hmh
      obtain ⟨η, hη, he⟩ := hmh
      exact hnh (hsep η hη c.longer he.symm ▸ hη))
  rw [BC.LftCtx.substLifetimesTight_thaw] at hleW
  have hpreF : ∀ {k} {F : Finset Lifetime}, F ⊆ L k → ∀ a, σ a ∈ F → a ∈ F ∪ N := by
    intro k F hF a ha
    by_cases haN : a ∈ N
    · exact Finset.mem_union_right _ haN
    · refine Finset.mem_union_left _ ?_
      rw [← hpre k a haN (hF ha)]
      exact ha
  have hold : Env.KillCarryOld D Δ L Φ Ξ Ω (BC.LftCtx.substLifetimes σ Ξ) (Ω.substLifetimes σ) := by
    refine ⟨fun k F hF h => ?_, fun k F hF h => ?_, fun k F hF h x v' hm => ?_, hV, ?_⟩
    rotate_right
    · /- the anchor carry (round m167B): the renaming fixes the tracked lifetimes and maps the
         reached ones to reached ones (as the `frz` bullet); the peeled per-root form is kept by
         `Value.AnchStoredP_m155I.substLifetimes_m160A` -/
      intro k F hF hb hA
      have hG : ∀ a ∈ F ∪ Ω.reach F, σ a ∈ F ∪ (Ω.substLifetimes σ).reach F := by
        intro a ha
        rcases Finset.mem_union.mp ha with hF₀ | hR
        · exact Finset.mem_union_left _ (by rw [hfixL k a (hF hF₀)]; exact hF₀)
        · exact Finset.mem_union_right _
            (Env.reach_substLifetimes_of (fun b hb => by rw [hfixL k b (hF hb)]; exact hb) hR)
      refine ⟨fun x v' hm => ?_, fun x v' hm => ?_⟩
      · rw [Env.iterate_outFrames_substLifetimes, rename_bindings] at hm
        obtain ⟨⟨b, v⟩, hp, he⟩ := List.mem_map.mp hm
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rw [Value.initLfts_substLifetimes, Value.toBC_substLifetimes_m167B,
          BC.Ty.lifetimes_substLifetimes, ← Finset.image_union]
        intro a ha
        obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
        exact hG a₀ (hb x v hp ha₀)
      · rw [Env.iterate_outFrames_substLifetimes, rename_bindings] at hm
        obtain ⟨⟨b, v⟩, hp, he⟩ := List.mem_map.mp hm
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact (hA x v hp).substLifetimes_m160A hG
    rotate_right
    · rw [Env.iterate_outFrames_substLifetimes, rename_bindings] at hm
      obtain ⟨⟨b, v⟩, hp, he⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [Value.initLfts_substLifetimes]
      intro a ha
      obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
      rcases Finset.mem_union.mp (h x v hp ha₀) with hF₀ | hR
      · exact Finset.mem_union_left _ (by rw [hfixL k a₀ (hF hF₀)]; exact hF₀)
      · exact Finset.mem_union_right _
          (Env.reach_substLifetimes_of (fun b hb => by rw [hfixL k b (hF hb)]; exact hb) hR)
    swap
    · have h' := (h.union (hnewR k)).substCompat (hcG := hcW) σ (F := F)
        (hpreF (hF.trans Finset.sdiff_subset))
      rw [Env.iterate_outFrames_substLifetimes]
      exact h'.mono hleW (Finset.Subset.refl _)
    have h' := (h.union (hnew k)).substCompat (hcΘ := hcW) σ (F := F)
      (hpreF (hF.trans Finset.sdiff_subset))
      (fun _ _ => Finset.notMem_empty _)
    rw [BC.LftCtx.substLifetimesTight_thaw] at h'
    rw [Env.iterate_outFrames_substLifetimes]
    exact h'.mono_ctx hleW fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩
  exact Env.KillCarry.ofOld hold (Env.OuterFormsCarry.touch_TODO (.substCompat σ hc hsep hfixL))

/-- **The carry across an injective renaming fixing the kept lifetimes**
    (Reorg-SubstLifetimes, the normalization of a reveal, Reorg-RenameHidden). -/
theorem Env.KillCarry.substLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime) (hinj : Function.Injective σ)
    (hfix : ∀ k, ∀ a ∈ L k, σ a = a) :
    Env.KillCarry D Δ L Φ Ξ Ω (BC.LftCtx.substLifetimes σ Ξ) (Ω.substLifetimes σ) :=
  have : LftSubstCompat σ Ξ.thaw := LftSubstCompat.of_injective hinj
  Env.KillCarry.substCompat σ (fun _ _ _ he => hinj he) ∅
    (fun k _ _ ha => hinj (hfix k _ ha)) (fun _ => Env.CallerKillSteps.empty)
    (fun _ => Env.RevealPayload.empty) hfix
    (.ofReal (Env.KillStepsCarryV.substCompat σ (fun _ _ _ he => hinj he) ∅
      (fun k _ _ ha => hinj (hfix k _ ha))
      (fun _ _ _ _ _ _ _ _ _ _ _ hP => by simp at hP)
      fun _ _ _ _ _ _ _ _ _ _ _ hP => by simp at hP))

/-- **The carry across a collapse** (Reorg-CollapseLifetimes of `α` onto `β`, `Γ ⊢ α = β`, `α`
    not frozen, neither hidden). The kill-steps and the covers follow the collapse morphism; a
    borrow (a node) becoming tracked had the (hard) initial lifetime `α`, and the step's own
    invariant gives its kill-step (its cover, from `outer_revealed_covered`: the transfer of
    `reports/bc3-hcs-design-v16.md` §5.10). -/
theorem Env.KillCarry.collapse {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Γ : BC.LftCtx} {Ω : Env} {σ : Lifetime → Lifetime} {α β : Lifetime} (hmap : σ α = β)
    (heq : BC.LftEq Γ (some α) (some β)) (hnot : α ∉ Γ.frozen) (hfix : ∀ a ≠ α, σ a = a)
    (hαH : α ∉ Ω.hidden) (hβH : β ∉ Ω.hidden) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hL : ∀ k, L k ⊆ Γ.frozen) :
    Env.KillCarry D Δ L Φ Γ Ω (BC.LftCtx.substLifetimes σ Γ) (Ω.substLifetimes σ) := by
  have heq' : BC.LftEq Γ.thaw (some α) (some β) :=
    ⟨(BC.Ctx.Le.thaw_self Γ).lftLe heq.1, (BC.Ctx.Le.thaw_self Γ).lftLe heq.2⟩
  have : LftSubstCompat σ Γ.thaw := LftSubstCompat.of_collapse hmap heq' hfix
  obtain ⟨hfixH, hpreH⟩ := collapse_fixesHidden hmap hfix hαH hβH
  refine Env.KillCarry.substCompat σ (fun η hη y he => hpreH η hη y (he.trans (hfixH η hη)))
    {α} (fun _ a ha _ => hfix a fun he => ha (Finset.mem_singleton.mpr he)) (fun k => ?_)
    (fun k => ?_) (fun k a ha => hfix a fun he => hnot (he ▸ hL k ha))
    (.ofReal (Env.KillStepsCarryV.collapse hmap heq hnot hfix hαH hβH hinv hL))
  · have h := Env.SimInvariant.callerKillSteps_thaw hinv {α}
      (fun a ha => by rwa [Finset.mem_singleton.mp ha]) k
    rwa [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.mpr hnot)] at h
  · have horc : Env.OuterRevealedCovered D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.outerRevealedCovered
    exact ((horc.revealPayload fun a ha => by
        obtain rfl := Finset.mem_singleton.mp ha
        exact ⟨hnot, hαH⟩).iterate_outFrames k).mono
      (Env.hctx_le_thaw Γ Ω) (Finset.Subset.refl _)

/-- **The outer-view carry of `Eval-Call-Body-Return`** (twin of the `steps` part of
    `Env.KillCarry.callBodyReturn`), from the outer-view carry of the body one frame deeper:
    the transfer of the clauses from the callee's contexts to the caller's. -/
theorem Env.KillStepsCarryV.callBodyReturn {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ_out Γ_e Γ_b : BC.LftCtx} {L L_b Φ Φ_b : Nat → Finset Lifetime}
    {Ω Ω_args Ω_e Ω_b₀ Ω_b Ω_r Ω'' : Env} {held : List Value}
    (hargs_out : Ω_args.outFrames = Ω.outFrames)
    (hargs_hid : ∀ a ∈ (Env.consAnonList held Ω_args).hidden, a ∈ Ω.hidden)
    (he_out : Ω_e.outFrames = Ω_args)
    (he_hid : ∀ a ∈ Ω_e.hidden, a ∈ (Env.consAnonList held Ω_args).hidden)
    (hentry : BC.Ctx.Le Γ Γ_e) (he_live : ∀ x ∈ Ω_e.hidden, x ∉ Γ.live)
    (he_live' : ∀ x ∈ Ω_e.hidden, x ∉ Γ_e.live)
    (hbody : Env.KillStepsCarryV D Δ L_b Φ_b Γ_e Ω_e Γ_b Ω_b₀) (hshift : ∀ k, L k ⊆ L_b (k + 1))
    (hshiftΦ : ∀ k, ∀ a ∈ L k, a ∈ Φ_b (k + 1) ↔ a ∈ Φ k)
    (hreturn : BC.Ctx.Le Γ_b Γ_out)
    (hrest_out : Ω_b.outFrames.afterCurFrame = Ω_b₀.outFrames.afterCurFrame)
    (hrest_hid : Ω_b.hidden = Ω_b₀.hidden)
    (hr_out : Ω_r.outFrames = Ω_b.outFrames)
    (hfin_out : Ω''.outFrames = Ω_r.popFrame.outFrames)
    (hfin_hid : ∀ a ∈ Ω''.hidden, a ∈ Ω_b.hidden)
    (hfin_live : ∀ x ∈ Ω''.hidden, x ∉ Γ_b.live) (hfin_live' : ∀ x ∈ Ω''.hidden, x ∉ Γ_out.live)
    (he_anc : ∀ p ∈ Ω.anchors, p ∈ Ω_e.anchors) (hfin_anc : ∀ p ∈ Ω_b₀.anchors, p ∈ Ω''.anchors)
    (he_up : ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.hidden → c.longer ∈ Γ.thaw.live →
      c.longer ∉ Ω.hidden → BC.LftLe (Env.hctx Γ_e.thaw Ω_e) (some c.shorter) (some c.longer))
    (hfin_up : ∀ c ∈ Ω_b₀.upConstraints, c.shorter ∈ Ω_b₀.hidden → c.longer ∈ Γ_b.thaw.live →
      c.longer ∉ Ω_b₀.hidden → BC.LftLe (Env.hctx Γ_out.thaw Ω'') (some c.shorter) (some c.longer)) :
    Env.KillStepsCarryV D Δ L Φ Γ Ω Γ_out Ω'' := by
  have hfin : Ω''.outFrames = Ω_b₀.outFrames.outFrames := by
    rw [hfin_out, popFrame_outFrames, hr_out, Env.outFrames_eq_of_afterCurFrame hrest_out]
  have hle_e : BC.Ctx.Le (Env.hctx Γ.thaw Ω) (Env.hctx Γ_e.thaw Ω_e) :=
    Env.hctx_le (BC.Ctx.Le.thaw_extend_mono hentry (fun a ha => hargs_hid a (he_hid a ha)) he_live
      he_live') (fun ζ η h _ => .inl (he_anc (ζ, η) h)) he_up
  have hle_b : BC.Ctx.Le (Env.hctx Γ_b.thaw Ω_b₀) (Env.hctx Γ_out.thaw Ω'') :=
    Env.hctx_le (BC.Ctx.Le.thaw_extend_mono hreturn (fun a ha => hrest_hid ▸ hfin_hid a ha)
      hfin_live hfin_live') (fun ζ η h _ => .inl (hfin_anc (ζ, η) h)) hfin_up
  refine ⟨fun k Z F hZ hF h => ?_, fun k F hF h => ?_⟩
  swap
  · /- round m290B: the view-tracked half, one frame down -/
    have hF_b : F ⊆ L_b (k + 1) \ Φ_b (k + 1) := fun a ha =>
      Finset.mem_sdiff.mpr ⟨hshift k (Finset.mem_sdiff.mp (hF ha)).1,
        fun hm => (Finset.mem_sdiff.mp (hF ha)).2
          ((hshiftΦ k a (Finset.mem_sdiff.mp (hF ha)).1).mp hm)⟩
    have h_e : Env.CallerKillStepsV D Δ (fun _ a => a ∈ F)
        (Env.hctx Γ_e.thaw Ω_e) (Env.outFrames^[k + 1] Ω_e) := by
      rw [Env.iterate_outFrames_succ, he_out]
      exact (h.iterate_congr_outFrames hargs_out k).mono (fun _ _ => id) hle_e
    have h_b := hbody.2 (k + 1) F hF_b h_e
    rw [Env.iterate_outFrames_succ] at h_b
    exact (h_b.iterate_congr_outFrames hfin k).mono (fun _ _ => id) hle_b
  have hP : ∀ α₀ a, α₀ ∈ Z → a ∈ F →
      ((α₀ ∉ Φ_b (k + 1) ∨ a ∉ Φ_b (k + 1)) ↔ (α₀ ∉ Φ k ∨ a ∉ Φ k)) := fun α₀ a hα ha => by
    rw [hshiftΦ k α₀ (hZ hα), hshiftΦ k a (hF ha)]
  have h_e : Env.CallerKillStepsV D Δ
      (fun α₀ a => α₀ ∈ Z ∧ a ∈ F ∧ (α₀ ∉ Φ_b (k + 1) ∨ a ∉ Φ_b (k + 1)))
      (Env.hctx Γ_e.thaw Ω_e) (Env.outFrames^[k + 1] Ω_e) := by
    rw [Env.iterate_outFrames_succ, he_out]
    exact (h.iterate_congr_outFrames hargs_out k).mono
      (fun α₀ a hp => ⟨hp.1, hp.2.1, (hP α₀ a hp.1 hp.2.1).mp hp.2.2⟩) hle_e
  have h_b := hbody.1 (k + 1) Z F (hZ.trans (hshift k)) (hF.trans (hshift k)) h_e
  rw [Env.iterate_outFrames_succ] at h_b
  exact (h_b.iterate_congr_outFrames hfin k).mono
    (fun α₀ a hp => ⟨hp.1, hp.2.1, (hP α₀ a hp.1 hp.2.1).mpr hp.2.2⟩) hle_b

/-- **The carry of `Eval-Call-Body-Return`**, from the carry of the body one frame deeper. The
    arguments keep the outer frames and add no hidden lifetime, the callee's entry has the
    caller's environment as outer frames and a context weakening the caller's, the restore of the
    caller's layout keeps the frames below the caller, the output is moved in the callee's frame
    and stored in the caller's, and the callee's context at the return weakens to the caller's
    (`Γ' ≤ freeze(Γ)` and the persistence of the frozen lifetimes): the single transfer of the
    kill-steps from the callee's contexts to the caller's. The body's per-depth frozen sets, one
    frame down, agree with the caller's on the caller's tracked lifetimes. -/
theorem Env.KillCarry.callBodyReturn {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ_out Γ_e Γ_b : BC.LftCtx} {L L_b Φ Φ_b : Nat → Finset Lifetime}
    {Ω Ω_args Ω_e Ω_b₀ Ω_b Ω_r Ω'' : Env} {held : List Value}
    (hargs_out : Ω_args.outFrames = Ω.outFrames)
    (hargs_hid : ∀ a ∈ (Env.consAnonList held Ω_args).hidden, a ∈ Ω.hidden)
    (he_out : Ω_e.outFrames = Ω_args)
    (he_hid : ∀ a ∈ Ω_e.hidden, a ∈ (Env.consAnonList held Ω_args).hidden)
    (hentry : BC.Ctx.Le Γ Γ_e) (he_live : ∀ x ∈ Ω_e.hidden, x ∉ Γ.live)
    (he_live' : ∀ x ∈ Ω_e.hidden, x ∉ Γ_e.live)
    (hbody : Env.KillCarry D Δ L_b Φ_b Γ_e Ω_e Γ_b Ω_b₀) (hshift : ∀ k, L k ⊆ L_b (k + 1))
    (hshiftΦ : ∀ k, ∀ a ∈ L k, a ∈ Φ_b (k + 1) ↔ a ∈ Φ k)
    (hreturn : BC.Ctx.Le Γ_b Γ_out)
    (hrest_out : Ω_b.outFrames.afterCurFrame = Ω_b₀.outFrames.afterCurFrame)
    (hrest_hid : Ω_b.hidden = Ω_b₀.hidden)
    (hr_out : Ω_r.outFrames = Ω_b.outFrames)
    (hfin_out : Ω''.outFrames = Ω_r.popFrame.outFrames)
    (hfin_hid : ∀ a ∈ Ω''.hidden, a ∈ Ω_b.hidden)
    (hfin_live : ∀ x ∈ Ω''.hidden, x ∉ Γ_b.live) (hfin_live' : ∀ x ∈ Ω''.hidden, x ∉ Γ_out.live)
    (he_anc : ∀ p ∈ Ω.anchors, p ∈ Ω_e.anchors) (hfin_anc : ∀ p ∈ Ω_b₀.anchors, p ∈ Ω''.anchors)
    (he_up : ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.hidden → c.longer ∈ Γ.thaw.live →
      c.longer ∉ Ω.hidden → BC.LftLe (Env.hctx Γ_e.thaw Ω_e) (some c.shorter) (some c.longer))
    (hfin_up : ∀ c ∈ Ω_b₀.upConstraints, c.shorter ∈ Ω_b₀.hidden → c.longer ∈ Γ_b.thaw.live →
      c.longer ∉ Ω_b₀.hidden → BC.LftLe (Env.hctx Γ_out.thaw Ω'') (some c.shorter) (some c.longer)) :
    Env.KillCarry D Δ L Φ Γ Ω Γ_out Ω'' := by
  /- FKS v2 flip: `stepsV` is `Env.KillStepsCarryV.callBodyReturn … hbody.stepsV`. -/
  have hfin : Ω''.outFrames = Ω_b₀.outFrames.outFrames := by
    rw [hfin_out, popFrame_outFrames, hr_out, Env.outFrames_eq_of_afterCurFrame hrest_out]
  have hle_e : BC.Ctx.Le (Env.hctx Γ.thaw Ω) (Env.hctx Γ_e.thaw Ω_e) :=
    Env.hctx_le (BC.Ctx.Le.thaw_extend_mono hentry (fun a ha => hargs_hid a (he_hid a ha)) he_live
      he_live') (fun ζ η h _ => .inl (he_anc (ζ, η) h)) he_up
  have hle_b : BC.Ctx.Le (Env.hctx Γ_b.thaw Ω_b₀) (Env.hctx Γ_out.thaw Ω'') :=
    Env.hctx_le (BC.Ctx.Le.thaw_extend_mono hreturn (fun a ha => hrest_hid ▸ hfin_hid a ha)
      hfin_live hfin_live') (fun ζ η h _ => .inl (hfin_anc (ζ, η) h)) hfin_up
  have hsh : ∀ k, L k \ Φ k ⊆ L_b (k + 1) \ Φ_b (k + 1) := fun k a ha =>
    Finset.mem_sdiff.mpr ⟨hshift k (Finset.mem_sdiff.mp ha).1,
      fun h => (Finset.mem_sdiff.mp ha).2 ((hshiftΦ k a (Finset.mem_sdiff.mp ha).1).mp h)⟩
  have hold : Env.KillCarryOld D Δ L Φ Γ Ω Γ_out Ω'' := by
    refine ⟨fun k F hF h => ?_, fun k F hF h => ?_, fun k F hF h x v' hm => ?_,
      Env.KillStepsCarryV.callBodyReturn hargs_out hargs_hid he_out he_hid hentry he_live he_live'
        hbody.stepsV hshift hshiftΦ hreturn hrest_out hrest_hid hr_out hfin_out hfin_hid hfin_live
        hfin_live' he_anc hfin_anc he_up hfin_up, ?_⟩
    rotate_right
    · /- the anchor carry, one frame down (twin of the `frz` bullet, both halves) -/
      intro k F hF hb ha
      have hmono_e : F ∪ Ω.reach F ⊆ F ∪ Ω_e.reach F :=
        Finset.union_subset_union subset_rfl (Env.reach_mono_of_anchors subset_rfl he_anc)
      have hmono_b : F ∪ Ω_b₀.reach F ⊆ F ∪ Ω''.reach F :=
        Finset.union_subset_union subset_rfl (Env.reach_mono_of_anchors subset_rfl hfin_anc)
      have he : Env.outFrames^[k + 1 + 1] Ω_e = Env.outFrames^[k + 1] Ω := by
        rw [Function.iterate_succ_apply, he_out, Function.iterate_succ_apply,
          Function.iterate_succ_apply, hargs_out]
      have hf : Env.outFrames^[k + 1] Ω'' = Env.outFrames^[k + 1 + 1] Ω_b₀ := by
        rw [Function.iterate_succ_apply, hfin, Function.iterate_succ_apply,
          Function.iterate_succ_apply]
      obtain ⟨hb', ha'⟩ := hbody.anch (k + 1) F (hF.trans (hshift k))
        (fun y v hm' => by
          rw [he] at hm'
          exact (hb y v hm').trans hmono_e)
        (fun y v hm' => by
          rw [he] at hm'
          exact (ha y v hm').mono hmono_e)
      refine ⟨fun x v' hm => ?_, fun x v' hm => ?_⟩
      · rw [hf] at hm
        exact (hb' x v' hm).trans hmono_b
      · rw [hf] at hm
        exact (ha' x v' hm).mono hmono_b
    rotate_right
    · have h_e : Env.OuterFrz F (k + 1) Ω_e := fun y v hm' => by
        simp only [Function.iterate_succ_apply, he_out, hargs_out] at hm' h
        exact (h y v (by simpa only [Function.iterate_succ_apply] using hm')).trans
          (Finset.union_subset_union subset_rfl (Env.reach_mono_of_anchors subset_rfl he_anc))
      have h_b := hbody.frz (k + 1) F (hF.trans (hshift k)) h_e
      simp only [Function.iterate_succ_apply, hfin] at hm h_b
      exact (h_b x v' hm).trans
        (Finset.union_subset_union subset_rfl (Env.reach_mono_of_anchors subset_rfl hfin_anc))
    swap
    · have h_e : Env.RevealPayload D Δ (Env.hctx Γ_e.thaw Ω_e) F
          (Env.outFrames^[k + 1] Ω_e) := by
        rw [Env.iterate_outFrames_succ, he_out]
        exact (h.iterate_of_outFrames_eq hargs_out k).mono hle_e (Finset.Subset.refl _)
      have h_b := hbody.2 (k + 1) F (hF.trans (hsh k)) h_e
      rw [Env.iterate_outFrames_succ] at h_b
      exact (h_b.iterate_of_outFrames_eq hfin k).mono hle_b (Finset.Subset.refl _)
    have h_e : Env.CallerKillSteps D Δ Γ_e.thaw F (Env.hctx Γ_e.thaw Ω_e) (Env.outFrames^[k + 1] Ω_e) := by
      rw [Env.iterate_outFrames_succ, he_out]
      exact (h.iterate_congr_outFrames hargs_out k).mono_ctx hle_e
        fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩
    have h_b := hbody.1 (k + 1) F (hF.trans (hsh k)) h_e
    rw [Env.iterate_outFrames_succ] at h_b
    exact (h_b.iterate_congr_outFrames hfin k).mono_ctx hle_b
      fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩
  exact Env.KillCarry.ofOld hold (Env.OuterFormsCarry.callBodyReturn hargs_out he_out hle_e
    hbody.outer hshift hle_b hfin he_anc hfin_anc (fun a ha => hargs_hid a (he_hid a ha))
    fun a ha => hrest_hid ▸ hfin_hid a ha)

end BorrowCheck.LLBCA.Call

end
