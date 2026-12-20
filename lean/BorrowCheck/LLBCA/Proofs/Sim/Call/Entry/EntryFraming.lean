module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.DeclaredEntry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.BorrowFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OpaquePayloads

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem callee_entry_held_var_frozen {Γ₀ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω : Env}
    (hvars : ∀ b ∈ (Env.consAnonList
        ((List.range f_d.inputs.length).map values).reverse Ω).bindings,
      ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∀ b ∈ ((FunDecl.envCall f_d σ values).pushCallFrame Ω).bindings,
      ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀ := by
  have hs : ∀ v ∈ ((List.range f_d.inputs.length).map values).reverse ++
      Ω.bindings.map Prod.snd, ∀ {P name w}, Read v P (.var name w) → w.Frozen Γ₀ := by
    have he : (Env.consAnonList
          ((List.range f_d.inputs.length).map values).reverse Ω).bindings.map Prod.snd =
        ((List.range f_d.inputs.length).map values).reverse ++ Ω.bindings.map Prod.snd := by
      simp [Env.bindings_consAnonList, List.map_map]
    rw [← he]
    intro v hv P name w hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    exact hvars p hp hr
  intro p hp P name w hr
  obtain ⟨b, v⟩ := p
  have hm : v ∈ ((FunDecl.envCall f_d σ values).pushCallFrame Ω).bindings.map Prod.snd :=
    List.mem_map.mpr ⟨(b, v), hp, rfl⟩
  rw [callee_entry_values f_d σ values Ω] at hm
  simp only [List.mem_append, List.mem_cons] at hm
  rcases hm with hl | ha | ho | hv
  · obtain ⟨p, hp, he⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
    cases he
    exact empty_payloads_var_frozen (by simp [varPayloads]) hr
  · exact hs v (List.mem_append_left _ ha) hr
  · cases ho
    exact empty_payloads_var_frozen (by simp [varPayloads]) hr
  · exact hs v (List.mem_append_right _ hv) hr

/-- The declared-input construction exposes its actual literal caller tail
and oldest original payload provenance, in addition to every ordinary entry
premise. The existing declared_entry contract remains unchanged. -/
theorem declared_entry_framed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ []
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω))
    (hvars : ∀ b ∈ ((FunDecl.envCall f_d σ values).pushCallFrame Ω).bindings,
      ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hargs : ∀ k < f_d.inputs.length, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
      HasType D Δ Γ ∅ (values k) (τ.subst σ))
    (hlive : ∀ τ ∈ f_d.inputs.map Prod.snd, (τ.subst σ).ValidLifetimes Γ)
    (hup_sig : ∀ c ∈ Ω.upConstraints, ∀ β : Lifetime, BC.LftLe Γ (some c.longer) (some β) →
      ∀ τ ∈ f_d.inputs.map Prod.snd, β ∉ (τ.subst σ).lifetimes) :
    ∃ Ω_c Ω_e : Env,
      EnvSubtype D Δ Γ ((FunDecl.envCall f_d σ values).pushCallFrame Ω) Ω_e ∧
      Ω_e = Ω_c.pushCallFrame Ω ∧
      Env.SimInvariant D Δ Γ [] Ω_e ∧
      Ω_e.toBC = declaredEnv f_d σ ∧ Ω_e.outFrames = Ω.withUp ∅ ∧
      (∀ b ∈ Ω_e.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hw : Env.WellFormedAndLive D Δ Γ
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω) :=
    hinv.core.wellFormedAndLive
  obtain ⟨bs, hr, hs, hi, ht⟩ := Env.exists_retargeted_subtype_withCurFrame
    hinv (declaredEnv_subtype Ω hargs) (declaredEnv_allValid hlive) hw.declsWf
    (fun c hc β hle x τ hmem => by
      have hcΩ : c ∈ Ω.upConstraints := by
        simpa [Env.pushCallFrame, FunDecl.envCall] using hc
      rw [declaredEnv_eq] at hmem
      simp only [List.mem_append, List.mem_reverse, List.mem_map, List.mem_singleton,
        Prod.mk.injEq] at hmem
      rcases hmem with (⟨q, -, -, rfl⟩ | ⟨q, hq, -, rfl⟩) | ⟨-, rfl⟩
      · simp [BC.Ty.lifetimes]
      · exact hup_sig c hcΩ β hle q.2 (List.mem_map.mpr ⟨q, hq, rfl⟩)
      · simp [BC.Ty.lifetimes])
  have hf : (((FunDecl.envCall f_d σ values).pushCallFrame Ω).withCurFrame bs).outFrames =
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω).outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1) ∅) (Env.afterCurFrame_withCurFrame _ bs)
  rw [Env.outFrames_pushCallFrame _ _ (FunDecl.envCall_noFrame f_d σ values)] at hf
  exact ⟨⟨bs.map (fun p => .binding p.1 p.2), ∅⟩, _, hs,
    withCurFrame_pushCallFrame (FunDecl.envCall_noFrame f_d σ values) rfl bs,
    hi, ht, hf, envSubtype_preserves_var_frozen hs hvars⟩

end BorrowCheck.LLBCA.Call
