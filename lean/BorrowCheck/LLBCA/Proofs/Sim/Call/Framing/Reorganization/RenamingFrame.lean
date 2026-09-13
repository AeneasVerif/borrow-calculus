module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ValidityIntersection

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem rename_bindings (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).bindings =
      Ω.bindings.map (fun p => (p.1, p.2.substLifetimes σ)) := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => exact ih
          | binding b v => exact congrArg (List.cons (b, v.substLifetimes σ)) ih

theorem rename_frames (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).frames = Ω.frames := by
  simp only [Env.substLifetimes, Env.frames, List.map_map]
  apply List.map_congr_left
  intro e he
  cases e with
  | frame => rfl
  | binding b v => rfl

theorem rename_outFrames (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).outFrames = Ω.outFrames.substLifetimes σ := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v => exact ih

theorem rename_env_var_frozen {Γ₀ : BC.LftCtx} {σ : Lifetime → Lifetime} {Ω : Env}
    (hfixed : ∀ α ∈ Γ₀.frozen, σ α = α)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∀ b ∈ (Ω.substLifetimes σ).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀ := by
  intro b hb P name w hr
  rw [rename_bindings] at hb
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
  exact Value.renameLifetimes_var_frozen hfixed (hvars p hp) hr

private theorem fixed_types_of_related {σ : Lifetime → Lifetime}
    {xs ys : List (Binder × Value)}
    (h : List.Forall₂ (fun p q : Binder × Value =>
      p.1 = q.1 ∧ q.2.toBC = p.2.toBC ∧
        ∀ Ξ, p.2.AllValidLifetimes Ξ → q.2.AllValidLifetimes Ξ) xs ys)
    (hfixed : ∀ p ∈ xs, p.2.toBC.substLifetimes σ = p.2.toBC) :
    ∀ q ∈ ys, q.2.toBC.substLifetimes σ = q.2.toBC := by
  induction h with
  | nil => intro q hq; simp at hq
  | @cons p q xs ys hp ht ih =>
      intro r hr
      rcases List.mem_cons.mp hr with he | hr
      · subst r
        rw [hp.2.1]
        exact hfixed p (List.mem_cons_self ..)
      · exact ih (fun s hs => hfixed s (List.mem_cons_of_mem _ hs)) r hr

theorem FrameTransport.fixed_types {σ : Lifetime → Lifetime} {Ω Ω' : Env}
    (h : FrameTransport Ω Ω')
    (hfixed : ∀ p ∈ Ω.bindings, p.2.toBC.substLifetimes σ = p.2.toBC) :
    ∀ q ∈ Ω'.bindings, q.2.toBC.substLifetimes σ = q.2.toBC :=
  fixed_types_of_related h.bindings hfixed

theorem fixed_types_of_fixed_env {σ : Lifetime → Lifetime} {Ω : Env}
    (hfixed : Ω.substLifetimes σ = Ω)
    (hci : ∀ p ∈ Ω.bindings, p.2.ConsIndexed) :
    ∀ p ∈ Ω.bindings, p.2.toBC.substLifetimes σ = p.2.toBC := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  have hb := congrArg Env.bindings hfixed
  rw [rename_bindings] at hb
  have he := congrArg (fun bs : List (Binder × Value) => bs[i]?) hb
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at he
  have hv := congrArg Prod.snd (Option.some.inj he)
  exact (Value.toBC_renameLifetimes σ _ (hci _ (List.getElem_mem hi))).symm.trans
    (congrArg Value.toBC hv)

theorem rename_frameTransport {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {Ω : Env}
    (hfixed : ∀ α ∈ Γ.frozen, σ α = α)
    (hci : ∀ p ∈ Ω.bindings, p.2.ConsIndexed)
    (hv : ∀ p ∈ Ω.bindings, p.2.AllValidLifetimes Γ.frozenOnly)
    (ht : ∀ p ∈ Ω.bindings, p.2.toBC.substLifetimes σ = p.2.toBC) :
    FrameTransport Ω (Ω.substLifetimes σ) := by
  refine ⟨(rename_frames σ Ω).symm, ?_⟩
  rw [rename_bindings]
  have key : ∀ bs : List (Binder × Value),
      (∀ p ∈ bs, p.2.ConsIndexed) →
      (∀ p ∈ bs, p.2.AllValidLifetimes Γ.frozenOnly) →
      (∀ p ∈ bs, p.2.toBC.substLifetimes σ = p.2.toBC) →
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ q.2.toBC = p.2.toBC ∧
          ∀ Ξ, p.2.AllValidLifetimes Ξ → q.2.AllValidLifetimes Ξ)
        bs (bs.map (fun p => (p.1, p.2.substLifetimes σ))) := by
    intro bs
    induction bs with
    | nil => intro hi hv ht; exact .nil
    | cons p ps ih =>
        intro hi hv ht
        exact .cons ⟨rfl,
          (Value.toBC_renameLifetimes σ _ (hi p (List.mem_cons_self ..))).trans
            (ht p (List.mem_cons_self ..)),
          fun Ξ hp => rename_preserves_original_validity hfixed
            (hv p (List.mem_cons_self ..)) hp⟩
          (ih (fun q hq => hi q (List.mem_cons_of_mem _ hq))
            (fun q hq => hv q (List.mem_cons_of_mem _ hq))
            (fun q hq => ht q (List.mem_cons_of_mem _ hq)))
  exact key Ω.bindings hci hv ht

/-- Apply an actual frozen-fixing rename after any accumulated caller
transport. Layout preservation comes from the SAVED caller's actual fixed
representation, not an invalid claim about arbitrary current caller layouts. -/
theorem rename_caller_frameTransport {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {saved Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfixed : ∀ α ∈ Γ.frozen, σ α = α)
    (hsaved : FrameTransport saved Ω.outFrames)
    (hsavedFixed : saved.substLifetimes σ = saved)
    (hciSaved : ∀ p ∈ saved.bindings, p.2.ConsIndexed) :
    FrameTransport Ω.outFrames (Ω.substLifetimes σ).outFrames := by
  rw [rename_outFrames]
  have hw : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  exact rename_frameTransport hfixed
    (fun p hp => Value.WellFormed.consIndexed _
      (hw.bindingsWf p (Env.mem_bindings_of_mem_outFrames hp)))
    hinv.core.outerFrozen
    (hsaved.fixed_types (fixed_types_of_fixed_env hsavedFixed hciSaved))

end BorrowCheck.LLBCA.Call
