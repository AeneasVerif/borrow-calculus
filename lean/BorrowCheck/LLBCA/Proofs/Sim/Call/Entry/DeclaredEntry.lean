module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Entry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Signature
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RetargetAcyclic

@[expose] public section

namespace BorrowCheck.LLBCA.Call

def declaredEnv (f_d : BC.FunDecl) (σ : BC.Subst) : BC.Env :=
  ⟨f_d.env.bindings.map (fun p => (p.1, p.2.subst σ))⟩

theorem declaredEnv_eq (f_d : BC.FunDecl) (σ : BC.Subst) :
    declaredEnv f_d σ =
      ⟨(f_d.locals.map (fun p => (p.1, BC.Ty.bot (p.2.subst σ)))).reverse ++
        (f_d.inputs.map (fun p => (p.1, p.2.subst σ))).reverse ++
        [(BC.outVar, BC.Ty.bot (f_d.output.subst σ))]⟩ := by
  simp [declaredEnv, BC.FunDecl.env, List.map_reverse, Function.comp_def, BC.Ty.subst]

theorem declaredEnv_subtype {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} (Ω : Env)
    (hargs : ∀ k < f_d.inputs.length, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
      HasType D Δ Γ ∅ (values k) (τ.subst σ)) :
    BC.Env.Subtype D Δ.toBC Γ
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω).toBC (declaredEnv f_d σ) := by
  have hi : List.Forall₂
      (fun p p' : String × BC.Ty =>
        p.1 = p'.1 ∧ BC.Subtype D Δ.toBC Γ ∅ p.2 p'.2)
      (f_d.inputs.zipIdx.map (fun q => (q.1.1, (values q.2).toBC)))
      (f_d.inputs.map (fun p => (p.1, p.2.subst σ))) := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp, ?_⟩
    intro i hi hi'
    simp only [List.length_map, List.length_zipIdx] at hi
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    refine ⟨trivial, ?_⟩
    exact hargs i hi f_d.inputs[i].1 f_d.inputs[i].2
      (List.getElem?_eq_getElem hi)
  rw [FunDecl.envCall_pushCallFrame_toBC, FunDecl.envCall_toBC, declaredEnv_eq]
  refine BC.Env.Subtype.of_forall₂ ?_
  apply List.rel_append
  · apply List.rel_append
    · exact List.forall₂_same.mpr (fun _ _ => ⟨rfl, .refl⟩)
    · exact List.rel_reverse hi
  · exact .cons ⟨rfl, .refl⟩ .nil

theorem declaredEnv_allValid {Γ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    (h : ∀ τ ∈ f_d.inputs.map Prod.snd, (τ.subst σ).ValidLifetimes Γ) :
    BC.Env.ValidLifetimes Γ (declaredEnv f_d σ) := by
  rw [declaredEnv_eq]
  intro x τ hp
  simp only [List.mem_append, List.mem_reverse, List.mem_map, List.mem_singleton,
    Prod.mk.injEq] at hp
  rcases hp with (⟨q, hq, rfl, rfl⟩ | ⟨q, hq, rfl, rfl⟩) | ⟨rfl, rfl⟩
  · exact BC.Ty.ValidLifetimes_bot.mpr trivial
  · exact h q.2 (List.mem_map.mpr ⟨q, hq, rfl⟩)
  · exact BC.Ty.ValidLifetimes_bot.mpr trivial

private theorem afterCurFrame_push {Ω_c Ω : Env}
    (h : EnvElem.frame ∉ Ω_c.elems) :
    (Ω_c.pushCallFrame Ω).afterCurFrame = ⟨.frame :: Ω.elems, ∅⟩ := by
  cases Ω_c with
  | mk es U =>
    induction es with
    | nil => rfl
    | cons e es ih =>
      cases e with
      | frame => exact (h (List.mem_cons_self ..)).elim
      | binding b v => exact ih (fun hm => h (List.mem_cons_of_mem _ hm))

theorem withCurFrame_pushCallFrame {Ω_c Ω : Env}
    (h : EnvElem.frame ∉ Ω_c.elems) (hu : Ω_c.upConstraints = ∅) (bs : List (Binder × Value)) :
    (Ω_c.pushCallFrame Ω).withCurFrame bs =
      (Env.mk (bs.map (fun p => .binding p.1 p.2)) ∅).pushCallFrame Ω := by
  unfold Env.withCurFrame
  rw [afterCurFrame_push h]
  simp [Env.pushCallFrame, hu]

/-- Widen the actual arguments to the declared input image while preserving
    the exact caller suffix and the full strict invariant and acyclicity. -/
theorem declared_entry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ []
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω))
    (hargs : ∀ k < f_d.inputs.length, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
      HasType D Δ Γ ∅ (values k) (τ.subst σ))
    (hlive : ∀ τ ∈ f_d.inputs.map Prod.snd, (τ.subst σ).ValidLifetimes Γ)
    (hup_sig : ∀ c ∈ Ω.upConstraints, ∀ β : Lifetime, BC.LftLe Γ (some c.longer) (some β) →
      ∀ τ ∈ f_d.inputs.map Prod.snd, β ∉ (τ.subst σ).lifetimes) :
    ∃ Ω_c Ω_e : Env,
      EnvSubtype D Δ Γ ((FunDecl.envCall f_d σ values).pushCallFrame Ω) Ω_e ∧
      Ω_e = Ω_c.pushCallFrame Ω ∧
      Env.SimInvariant D Δ Γ [] Ω_e ∧
      Ω_e.toBC = declaredEnv f_d σ := by
  have hw : Env.WellFormedAndLive D Δ Γ
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω) := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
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
  refine ⟨⟨bs.map (fun p => .binding p.1 p.2), ∅⟩, _, hs, ?_, hi, ht⟩
  exact withCurFrame_pushCallFrame (FunDecl.envCall_noFrame f_d σ values) rfl bs

end BorrowCheck.LLBCA.Call

end
