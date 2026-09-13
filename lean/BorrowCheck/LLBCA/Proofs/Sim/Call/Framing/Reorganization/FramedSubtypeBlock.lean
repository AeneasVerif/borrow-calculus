module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.RuntimeFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OpaquePayloads
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Pop

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The real held-argument stage supplies original-context provenance at raw
callee entry; added local/output bottoms have no variable payload. -/
theorem callee_entry_var_frozen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ
      ((List.range f_d.inputs.length).map values).reverse Ω) :
    ∀ p ∈ ((FunDecl.envCall f_d σ values).pushCallFrame Ω).bindings,
      ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ := by
  have hf : ∀ v ∈ ((List.range f_d.inputs.length).map values).reverse ++
      Ω.bindings.map Prod.snd,
      ∀ {P name w}, Read v P (.var name w) → w.Frozen Γ := by
    intro v hv P name w hr
    have hm : v ∈ (Env.consAnonList
        ((List.range f_d.inputs.length).map values).reverse Ω).bindings.map Prod.snd := by
      simpa [Env.bindings_consAnonList, List.map_map,
        Function.comp_def] using hv
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
    rw [← he] at hr
    exact var_payload_frozen_of_wf (hinv.core.wellFormedAndLive.bindingsWf p hp) hr
  intro p hp P name w hr
  have hm : p.2 ∈ ((FunDecl.envCall f_d σ values).pushCallFrame Ω).bindings.map Prod.snd :=
    List.mem_map.mpr ⟨p, hp, rfl⟩
  rw [callee_entry_values] at hm
  simp only [List.mem_append, List.mem_cons] at hm
  rcases hm with hlocal | harg | hout | hcaller
  · obtain ⟨q, hq, he⟩ := List.mem_map.mp (List.mem_reverse.mp hlocal)
    have hw := read_var_mem_payloads hr
    rw [← he] at hw
    simp only [varPayloads, List.not_mem_nil] at hw
  · exact hf _ (List.mem_append_left _ harg) hr
  · have hw := read_var_mem_payloads hr
    rw [hout] at hw
    simp only [varPayloads, List.not_mem_nil] at hw
  · exact hf _ (List.mem_append_right _ hcaller) hr

/-- Actual entry retargeting preserves the provenance derived from the
caller, without asking for an original-context invariant of the whole callee. -/
theorem declared_entry_var_frozen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω Ω_e : Env}
    (hinv : Env.SimInvariant D Δ Γ
      ((List.range f_d.inputs.length).map values).reverse Ω)
    (hs : EnvSubtype D Δ Ξ ((FunDecl.envCall f_d σ values).pushCallFrame Ω) Ω_e) :
    ∀ p ∈ Ω_e.bindings, ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ :=
  envSubtype_preserves_var_frozen hs (callee_entry_var_frozen hinv)

/-- A selected subtype step keeps both the literal caller suffix and the
original-context provenance of every opaque payload. -/
theorem subtype_step_framed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx}
    {Ω_c Ω : Env} {Ω_t : BC.Env}
    (hframe : EnvElem.frame ∉ Ω_c.elems)
    (hinv : Env.SimInvariant D Δ Ξ [] (Ω_c.pushCallFrame Ω))
    (ha : (Ω_c.pushCallFrame Ω).BorrowDepAcyclic)
    (hs : BC.EnvSubtype D Δ.toBC Ξ (Ω_c.pushCallFrame Ω).toBC Ω_t)
    (hv : BC.Env.AllValidLifetimes Ξ Ω_t)
    (hf : ∀ p ∈ (Ω_c.pushCallFrame Ω).bindings,
      ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ) :
    ∃ Ω'_c : Env,
      EnvElem.frame ∉ Ω'_c.elems ∧
      Reorg D Δ Ξ (Ω_c.pushCallFrame Ω) Ξ (Ω'_c.pushCallFrame Ω) ∧
      Env.SimInvariant D Δ Ξ [] (Ω'_c.pushCallFrame Ω) ∧
      (Ω'_c.pushCallFrame Ω).BorrowDepAcyclic ∧
      (Ω'_c.pushCallFrame Ω).toBC = Ω_t ∧
      ∀ p ∈ (Ω'_c.pushCallFrame Ω).bindings,
        ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ := by
  have hw : Env.WellFormedAndLive D Δ Ξ (Ω_c.pushCallFrame Ω) := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨bs, hr, hsub, hi, ht⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hinv hs hv hw.declsWf
  have hac : ((Ω_c.pushCallFrame Ω).withCurFrame bs).BorrowDepAcyclic :=
    hr.borrowDepAcyclic hw.declsWf hw.toWellFormed hi.core.wellFormedAndLive.toWellFormed ha
  have hf' := envSubtype_preserves_var_frozen hsub hf
  have he := withCurFrame_pushCallFrame (Ω := Ω) hframe bs
  have hreorg : Reorg D Δ Ξ (Ω_c.pushCallFrame Ω) Ξ
      ((Ω_c.pushCallFrame Ω).withCurFrame bs) :=
    Reorg.single (.subtype rfl hsub hi.core.wellFormedAndLive.allLive)
  rw [he] at hreorg hi hac ht hf'
  refine ⟨⟨bs.map (fun p => .binding p.1 p.2)⟩, ?_, hreorg, hi, hac, ht, hf'⟩
  simp only [List.mem_map]
  rintro ⟨p, hp, he⟩
  cases he

/-- Generic constructive block regression: realize every finite sequence of
BC subtypes at actual no-op boundaries, then return. Caller values, all
cross-frame links, counted acyclicity and original payload provenance survive.
This theorem does not assert that an arbitrary body has only subtype steps. -/
theorem subtype_chain_body {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx}
    {Ω_c Ω : Env} {states : Nat → BC.Env} (k n : Nat)
    (hframe : EnvElem.frame ∉ Ω_c.elems)
    (hinv : Env.SimInvariant D Δ Ξ [] (Ω_c.pushCallFrame Ω))
    (ha : (Ω_c.pushCallFrame Ω).BorrowDepAcyclic)
    (himage : (Ω_c.pushCallFrame Ω).toBC = states 0)
    (hsteps : ∀ i < k, BC.EnvSubtype D Δ.toBC Ξ (states i) (states (i + 1)))
    (hvalid : ∀ i < k, BC.Env.AllValidLifetimes Ξ (states (i + 1)))
    (hf : ∀ p ∈ (Ω_c.pushCallFrame Ω).bindings,
      ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ) :
    ∃ Ω'_c : Env,
      EnvElem.frame ∉ Ω'_c.elems ∧
      EvalBlock D Δ Ξ (Ω_c.pushCallFrame Ω) n
        (List.replicate k BC.Statement.nop ++ [.return])
        (.state .return Ξ (Ω'_c.pushCallFrame Ω)) ∧
      Env.SimInvariant D Δ Ξ [] (Ω'_c.pushCallFrame Ω) ∧
      (Ω'_c.pushCallFrame Ω).BorrowDepAcyclic ∧
      (Ω'_c.pushCallFrame Ω).toBC = states k ∧
      ∀ p ∈ (Ω'_c.pushCallFrame Ω).bindings,
        ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ := by
  induction k generalizing Ω_c states with
  | zero =>
      refine ⟨Ω_c, hframe, ?_, hinv, ha, himage, hf⟩
      exact .seqExit rfl .refl (.return rfl rfl) (by simp [Outcome.isUnit])
  | succ k ih =>
      have hs : BC.EnvSubtype D Δ.toBC Ξ (Ω_c.pushCallFrame Ω).toBC (states 1) := by
        rw [himage]
        exact hsteps 0 (Nat.zero_lt_succ _)
      obtain ⟨Ω₁, hframe₁, hreorg, hinv₁, ha₁, himage₁, hf₁⟩ :=
        subtype_step_framed hframe hinv ha hs (hvalid 0 (Nat.zero_lt_succ _)) hf
      have hsteps₁ : ∀ i < k,
          BC.EnvSubtype D Δ.toBC Ξ (states (i + 1)) (states (i + 1 + 1)) :=
        fun i hi => hsteps (i + 1) (Nat.succ_lt_succ hi)
      have hvalid₁ : ∀ i < k, BC.Env.AllValidLifetimes Ξ (states (i + 1 + 1)) :=
        fun i hi => hvalid (i + 1) (Nat.succ_lt_succ hi)
      obtain ⟨Ω₂, hframe₂, hbody, hinv₂, ha₂, himage₂, hf₂⟩ :=
        ih (states := fun i => states (i + 1)) hframe₁ hinv₁ ha₁ himage₁
          hsteps₁ hvalid₁ hf₁
      refine ⟨Ω₂, hframe₂, ?_, hinv₂, ha₂, himage₂, hf₂⟩
      exact .seqContinue (by simp [List.replicate_succ])
        hreorg (.nop rfl rfl) hbody

/-- An exact frame split gives the caller image after the real pop operation,
including the retained anonymous callee values. -/
theorem popFrame_pushCallFrame_image {Ω_c Ω : Env}
    (hframe : EnvElem.frame ∉ Ω_c.elems) :
    (Ω_c.pushCallFrame Ω).popFrame.toBC = Ω.toBC := by
  rw [popFrame_image]
  cases Ω_c with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => exact (hframe (List.mem_cons_self ..)).elim
          | binding b v => exact ih (fun hm => hframe (List.mem_cons_of_mem _ hm))

theorem popFrame_pushCallFrame_outFrames {Ω_c Ω : Env}
    (hframe : EnvElem.frame ∉ Ω_c.elems) :
    (Ω_c.pushCallFrame Ω).popFrame.outFrames = Ω.outFrames := by
  cases Ω_c with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => exact (hframe (List.mem_cons_self ..)).elim
          | binding b v => exact ih (fun hm => hframe (List.mem_cons_of_mem _ hm))

/-- Framed exit restoration keeps the actual held output and counted graph,
and recovers the precise pre-destination-write caller image. -/
theorem framed_pop_restore_held {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_b Γ : BC.LftCtx} {held : List Value} {Ω_c Ω : Env}
    (hframe : EnvElem.frame ∉ Ω_c.elems) (hΓ : Γ_b.Le Γ.freeze)
    (hty : TyVarCtx.WellFormed D Δ Γ)
    (hvars : ∀ p ∈ (Env.consAnonList held (Ω_c.pushCallFrame Ω).popFrame).bindings,
      ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ)
    (houter : Env.OuterFramesFrozen Γ Ω)
    (hinv : Env.SimInvariant D Δ Γ_b held (Ω_c.pushCallFrame Ω).popFrame)
    (ha : (Env.consAnonList held (Ω_c.pushCallFrame Ω).popFrame).BorrowDepAcyclic) :
    Env.SimInvariant D Δ Γ held (Ω_c.pushCallFrame Ω).popFrame ∧
      (Env.consAnonList held (Ω_c.pushCallFrame Ω).popFrame).BorrowDepAcyclic ∧
      (Ω_c.pushCallFrame Ω).popFrame.toBC = Ω.toBC := by
  have hf : Env.OuterFramesFrozen Γ (Ω_c.pushCallFrame Ω).popFrame := by
    unfold Env.OuterFramesFrozen
    rw [popFrame_pushCallFrame_outFrames hframe]
    exact houter
  have hi := return_restore_held hΓ hty hvars hf hinv ha
  exact ⟨hi.1, hi.2, popFrame_pushCallFrame_image hframe⟩

end BorrowCheck.LLBCA.Call

end
