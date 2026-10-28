module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameRelations
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ValidityIntersection
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.HiddenFrameTransport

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

/-- The payload provenance along a lifetime renaming: the base `Γ₀` is fixed and the hidden
    lifetimes are mapped to the hidden lifetimes `H'` of the renamed context. -/
theorem rename_env_var_frozen_hidden {Γ₀ : BC.LftCtx} {H H' : Finset Lifetime}
    {σ : Lifetime → Lifetime} {Ω : Env}
    (hfixed : ∀ α ∈ Γ₀.frozen, σ α = α) (hH : ∀ α ∈ H, σ α ∈ H')
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ H)) :
    ∀ b ∈ (Ω.substLifetimes σ).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ H') := by
  intro b hb P name w hr
  rw [rename_bindings] at hb
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
  refine Value.renameLifetimes_var_frozen₂ (Γ₀ := payloadBase Γ₀ H) ?_ (hvars p hp) hr
  intro α hα
  rcases Finset.mem_union.mp hα with h | h
  · rw [hfixed α h]
    exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (hH α h)

private theorem fixed_types_of_related {σ : Lifetime → Lifetime}
    {xs ys : List (Binder × Value)}
    (h : List.Forall₂ (fun p q : Binder × Value =>
      p.1 = q.1 ∧ q.2.toBC = p.2.toBC ∧
        ∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ →
        q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ) xs ys)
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
    (hfixed : Ω.substLifetimes σ = Ω) :
    ∀ p ∈ Ω.bindings, p.2.toBC.substLifetimes σ = p.2.toBC := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  have hb := congrArg Env.bindings hfixed
  rw [rename_bindings] at hb
  have he := congrArg (fun bs : List (Binder × Value) => bs[i]?) hb
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at he
  have hv := congrArg Prod.snd (Option.some.inj he)
  exact (Value.toBC_renameLifetimes σ _).symm.trans
    (congrArg Value.toBC hv)

theorem rename_frameTransport {Γ : LftCtx} {σ : Lifetime → Lifetime} {Ω : Env}
    (hfixed : ∀ α ∈ Γ.frozen, σ α = α) (hfixedH : ∀ α ∈ Γ.hidden, σ α = α)
    (hv : ∀ p ∈ Ω.bindings, Value.FrozenLifetimes Γ p.2)
    (ht : ∀ p ∈ Ω.bindings, p.2.toBC.substLifetimes σ = p.2.toBC) :
    FrameTransport Ω (Ω.substLifetimes σ) := by
  refine ⟨(rename_frames σ Ω).symm, ?_⟩
  rw [rename_bindings]
  have key : ∀ bs : List (Binder × Value),
      (∀ p ∈ bs, Value.FrozenLifetimes Γ p.2) →
      (∀ p ∈ bs, p.2.toBC.substLifetimes σ = p.2.toBC) →
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ q.2.toBC = p.2.toBC ∧
          ∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ →
        q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ)
        bs (bs.map (fun p => (p.1, p.2.substLifetimes σ))) := by
    intro bs
    induction bs with
    | nil => intro hv ht; exact .nil
    | cons p ps ih =>
        intro hv ht
        exact .cons ⟨rfl,
          (Value.toBC_renameLifetimes σ _).trans
            (ht p (List.mem_cons_self ..)),
          fun Ξ hp => by
            rw [Value.eraseHidden_substLifetimes, Value.eraseCyclicSets_substLifetimes]
            apply Value.AllValidLifetimes.renameLive
              (Γ := liveIntersection Γ.frozenOrHidden Ξ) ?_
              (runtime_valid_intersection _ (hv p (List.mem_cons_self ..)) hp)
            intro α hα
            obtain ⟨hΓ, hΞ⟩ := Finset.mem_inter.mp hα
            rcases Finset.mem_union.mp hΓ with hf | hh
            · rw [hfixed α hf]
              exact hΞ
            · rw [hfixedH α hh]
              exact hΞ⟩
          (ih (fun q hq => hv q (List.mem_cons_of_mem _ hq))
            (fun q hq => ht q (List.mem_cons_of_mem _ hq)))
  exact key Ω.bindings hv ht

/-- Apply an actual frozen-fixing rename after any accumulated caller
transport. Layout preservation comes from the SAVED caller's actual fixed
representation, not an invalid claim about arbitrary current caller layouts. -/
theorem rename_caller_frameTransport {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {σ : Lifetime → Lifetime} {saved Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfixed : ∀ α ∈ Γ.frozen, σ α = α)
    (hsaved : FrameTransport saved Ω.outFrames)
    (hsavedFixed : saved.substLifetimes σ = saved) :
    FrameTransport Ω.outFrames (Ω.substLifetimes σ).outFrames := by
  rw [rename_outFrames]
  have hv : ∀ p ∈ Ω.outFrames.bindings, Value.FrozenLifetimes Γ p.2 :=
    hinv.core.outerFrozen
  have hfixedH : ∀ α ∈ Γ.hidden, σ α = α := by
    -- TODO(exadt-w3): the renaming of a frozen-fixing reorganization also fixes the hidden
    -- lifetimes of the caller context (the outer frames' frozen check now covers
    -- `frozen ∪ hidden`, `Value.FrozenLifetimes`); `Reorg-SubstLifetimes` only fixes the frozen
    -- ones, so either its caller-side use must exclude hidden lifetimes (`Reorg-RenameHidden`
    -- renames them) or the frame transport must follow the hidden renaming.
    exact sorry
  exact rename_frameTransport hfixed hfixedH hv
    (hsaved.fixed_types (fixed_types_of_fixed_env hsavedFixed))

/-- The BC images of a hidden-relative transport target are fixed by `σ` when those of its
    source are. -/
theorem HFrameTransport.fixed_types {H H' : Finset Lifetime} {σ : Lifetime → Lifetime}
    {Ω Ω' : Env} (h : HFrameTransport H H' Ω Ω')
    (hfixed : ∀ p ∈ Ω.bindings, p.2.toBC.substLifetimes σ = p.2.toBC) :
    ∀ q ∈ Ω'.bindings, q.2.toBC.substLifetimes σ = q.2.toBC := by
  have key : ∀ {xs ys : List (Binder × Value)},
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ q.2.toBC = p.2.toBC ∧
          ∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes (liveWith Ξ H) →
          q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes (liveWith Ξ H')) xs ys →
      (∀ p ∈ xs, p.2.toBC.substLifetimes σ = p.2.toBC) →
      ∀ q ∈ ys, q.2.toBC.substLifetimes σ = q.2.toBC := by
    intro xs ys hr
    induction hr with
    | nil => intro _ q hq; simp at hq
    | @cons p q xs ys hp _ ih =>
        intro hfix r hr
        rcases List.mem_cons.mp hr with he | hr
        · subst r
          rw [hp.2.1]
          exact hfix p (List.mem_cons_self ..)
        · exact ih (fun s hs => hfix s (List.mem_cons_of_mem _ hs)) r hr
  exact key h.bindings hfixed

/-- **A frozen-fixing renaming is a hidden-relative frame transport**: the hidden lifetimes
    are renamed along with the hidden set; the frozen ones are fixed. -/
theorem rename_hframeTransport {Γ : LftCtx} {σ : Lifetime → Lifetime} {Ω : Env}
    (hfixed : ∀ α ∈ Γ.frozen, σ α = α)
    (hv : ∀ p ∈ Ω.bindings, Value.FrozenLifetimes Γ p.2)
    (ht : ∀ p ∈ Ω.bindings, p.2.toBC.substLifetimes σ = p.2.toBC) :
    HFrameTransport Γ.hidden (Γ.hidden.image σ) Ω (Ω.substLifetimes σ) := by
  refine ⟨(rename_frames σ Ω).symm, ?_⟩
  rw [rename_bindings]
  have key : ∀ bs : List (Binder × Value),
      (∀ p ∈ bs, Value.FrozenLifetimes Γ p.2) →
      (∀ p ∈ bs, p.2.toBC.substLifetimes σ = p.2.toBC) →
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ q.2.toBC = p.2.toBC ∧
          ∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes
              (liveWith Ξ Γ.hidden) →
            q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes
              (liveWith Ξ (Γ.hidden.image σ)))
        bs (bs.map (fun p => (p.1, p.2.substLifetimes σ))) := by
    intro bs
    induction bs with
    | nil => intro _ _; exact .nil
    | cons p ps ih =>
        intro hv ht
        refine .cons ⟨rfl, (Value.toBC_renameLifetimes σ _).trans
            (ht p (List.mem_cons_self ..)), fun Ξ hp => ?_⟩
          (ih (fun q hq => hv q (List.mem_cons_of_mem _ hq))
            (fun q hq => ht q (List.mem_cons_of_mem _ hq)))
        rw [Value.eraseHidden_substLifetimes, Value.eraseCyclicSets_substLifetimes]
        apply Value.AllValidLifetimes.renameLive
          (Γ := liveIntersection (liveWith Ξ Γ.hidden) Γ.frozenOrHidden) ?_
          (runtime_valid_intersection _ hp (hv p (List.mem_cons_self ..)))
        intro α hα
        obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hα
        rcases Finset.mem_union.mp h₂ with hf | hh
        · rw [hfixed α hf]
          rcases Finset.mem_union.mp h₁ with hΞ | hH
          · exact Finset.mem_union_left _ hΞ
          · have hm : α ∈ Γ.hidden ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hH, hf⟩
            rw [Γ.hiddenFrozen] at hm
            exact absurd hm (Finset.notMem_empty α)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ hh)
  exact key Ω.bindings hv ht

/-- `rename_hframeTransport` on the caller frames, whose BC images are fixed by `σ` because
    they are those of the saved caller environment. -/
theorem rename_caller_hframeTransport {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {σ : Lifetime → Lifetime} {Hs : Finset Lifetime} {saved Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfixed : ∀ α ∈ Γ.frozen, σ α = α)
    (hsaved : HFrameTransport Hs Γ.hidden saved Ω.outFrames)
    (hsavedFixed : saved.substLifetimes σ = saved) :
    HFrameTransport Γ.hidden (Γ.hidden.image σ) Ω.outFrames
      (Ω.substLifetimes σ).outFrames := by
  rw [rename_outFrames]
  exact rename_hframeTransport hfixed hinv.core.outerFrozen
    (hsaved.fixed_types (fixed_types_of_fixed_env hsavedFixed))

end BorrowCheck.LLBCA.Call
