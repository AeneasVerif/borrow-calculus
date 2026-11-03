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
      ⟨(f_d.locals.map (fun p => (p.1, BC.Value.bot (p.2.subst σ)))).reverse ++
        (f_d.inputs.map (fun p => (p.1, p.2.subst σ))).reverse ++
        [(BC.outVar, BC.Value.bot (f_d.output.subst σ))]⟩ := by
  simp [declaredEnv, BC.FunDecl.env, List.map_reverse, Function.comp_def, BC.Value.subst]

theorem declaredEnv_subtype {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} (Ω : Env)
    (hargs : ∀ k < f_d.inputs.length, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
      HasType D Δ Γ ∅ (values k) (τ.subst σ)) :
    BC.EnvSubtype D Δ.toBC Γ
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω).toBC (declaredEnv f_d σ) := by
  have hi : List.Forall₂
      (fun p p' : String × BC.Value =>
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
  apply List.rel_append
  · apply List.rel_append
    · exact List.forall₂_same.mpr (fun _ _ => ⟨rfl, .refl rfl⟩)
    · exact List.rel_reverse hi
  · exact .cons ⟨rfl, .refl rfl⟩ .nil

theorem declaredEnv_allValid {Γ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    (h : ∀ τ ∈ f_d.inputs.map Prod.snd, (τ.subst σ).AllValidLifetimes Γ) :
    BC.Env.AllValidLifetimes Γ (declaredEnv f_d σ) := by
  rw [declaredEnv_eq]
  intro p hp
  simp only [List.mem_append, List.mem_reverse, List.mem_map, List.mem_singleton] at hp
  rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | rfl
  · exact BC.Value.AllValidLifetimes_bot.mpr trivial
  · exact h q.2 (List.mem_map.mpr ⟨q, hq, rfl⟩)
  · exact BC.Value.AllValidLifetimes_bot.mpr trivial

theorem declaredEnv_avoids {Z : Finset Lifetime} {f_d : BC.FunDecl} {σ : BC.Subst}
    (h : ∀ τ ∈ f_d.inputs.map Prod.snd, ∀ z ∈ Z, z ∉ (τ.subst σ).lifetimes) :
    ∀ p ∈ (declaredEnv f_d σ).bindings, ∀ z ∈ Z, z ∉ p.2.lifetimes := by
  rw [declaredEnv_eq]
  intro p hp
  simp only [List.mem_append, List.mem_reverse, List.mem_map, List.mem_singleton] at hp
  rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | rfl
  · intro z hz hm
    simp [BC.Value.lifetimes] at hm
  · exact h q.2 (List.mem_map.mpr ⟨q, hq, rfl⟩)
  · intro z hz hm
    simp [BC.Value.lifetimes] at hm

private theorem afterCurFrame_push {Ω_c Ω : Env}
    (h : EnvElem.frame ∉ Ω_c.elems) :
    (Ω_c.pushCallFrame Ω).afterCurFrame = ⟨.frame :: Ω.elems⟩ := by
  cases Ω_c with
  | mk es =>
    induction es with
    | nil => rfl
    | cons e es ih =>
      cases e with
      | frame => exact (h (List.mem_cons_self ..)).elim
      | binding b v => exact ih (fun hm => h (List.mem_cons_of_mem _ hm))

theorem withCurFrame_pushCallFrame {Ω_c Ω : Env}
    (h : EnvElem.frame ∉ Ω_c.elems) (bs : List (Binder × Value)) :
    (Ω_c.pushCallFrame Ω).withCurFrame bs =
      (Env.mk (bs.map (fun p => .binding p.1 p.2))).pushCallFrame Ω := by
  unfold Env.withCurFrame
  rw [afterCurFrame_push h]
  rfl

/-- Widen the actual arguments to the declared input image while preserving
    the exact caller suffix and the full strict invariant and acyclicity. -/
theorem declared_entry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ []
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω))
    (hargs : ∀ k < f_d.inputs.length, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
      HasType D Δ Γ ∅ (values k) (τ.subst σ))
    (hlive : ∀ τ ∈ f_d.inputs.map Prod.snd, (τ.subst σ).AllValidLifetimes Γ)
    (havoid : ∀ τ ∈ f_d.inputs.map Prod.snd, ∀ z ∈ Γ.hidden, z ∉ (τ.subst σ).lifetimes) :
    ∃ Ω_c Ω_e : Env,
      EnvSubtype D Δ Γ ((FunDecl.envCall f_d σ values).pushCallFrame Ω) Ω_e ∧
      Ω_e = Ω_c.pushCallFrame Ω ∧
      Env.SimInvariant D Δ Γ [] Ω_e ∧
      Ω_e.toBC = declaredEnv f_d σ := by
  have hw : Env.WellFormedAndLive D Δ Γ
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω) := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨bs, hr, hs, hi, ht⟩ := Env.exists_retargeted_subtype_withCurFrame
    hinv (declaredEnv_subtype Ω hargs) (declaredEnv_allValid hlive) (declaredEnv_avoids havoid)
    hw.declsWf
  refine ⟨⟨bs.map (fun p => .binding p.1 p.2)⟩, _, hs, ?_, hi, ht⟩
  exact withCurFrame_pushCallFrame (FunDecl.envCall_noFrame f_d σ values) bs

end BorrowCheck.LLBCA.Call

end
