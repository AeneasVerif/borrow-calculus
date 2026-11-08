module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameRelations
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ValidityIntersection

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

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
    (h : List.Forall₂ NamedImage xs ys)
    (hfixed : ∀ p ∈ xs, p.2.toBC.substLifetimes σ = p.2.toBC) :
    ∀ q ∈ ys, q.1 ≠ .anon →
      BC.Value.skel (q.2.toBC.substLifetimes σ) = BC.Value.skel q.2.toBC := by
  induction h with
  | nil => intro q hq; simp at hq
  | @cons p q xs ys hp ht ih =>
      intro r hr hn
      rcases List.mem_cons.mp hr with he | hr
      · subst r
        have hsk := (hp.2 (hp.1 ▸ hn)).1.skel
        rw [BC.Value.skel_substLifetimes, hsk, ← BC.Value.skel_substLifetimes,
          hfixed p (List.mem_cons_self ..)]
      · exact ih (fun s hs => hfixed s (List.mem_cons_of_mem _ hs)) r hr hn

theorem FrameTransport.fixed_types {σ : Lifetime → Lifetime} {Ω Ω' : Env}
    (h : FrameTransport Ω Ω')
    (hfixed : ∀ p ∈ Ω.bindings, p.2.toBC.substLifetimes σ = p.2.toBC) :
    ∀ q ∈ Ω'.bindings, q.1 ≠ .anon →
      BC.Value.skel (q.2.toBC.substLifetimes σ) = BC.Value.skel q.2.toBC :=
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

/-- A renaming that fixes the lifetimes of the BC view (outside its layout annotations) and the
    initial lifetimes of every named binding transports the environment. -/
theorem rename_frameTransport {σ : Lifetime → Lifetime} {Ω : Env}
    (ht : ∀ p ∈ Ω.bindings, p.1 ≠ .anon → ∀ a ∈ p.2.toBC.lifetimes, σ a = a)
    (hinit : ∀ p ∈ Ω.bindings, p.1 ≠ .anon → (p.2.substLifetimes σ).initLfts = p.2.initLfts) :
    FrameTransport Ω (Ω.substLifetimes σ) := by
  refine ⟨(rename_frames σ Ω).symm, ?_⟩
  rw [rename_bindings]
  have key : ∀ bs : List (Binder × Value),
      (∀ p ∈ bs, p.1 ≠ .anon → ∀ a ∈ p.2.toBC.lifetimes, σ a = a) →
      (∀ p ∈ bs, p.1 ≠ .anon → (p.2.substLifetimes σ).initLfts = p.2.initLfts) →
      List.Forall₂ NamedImage bs (bs.map (fun p => (p.1, p.2.substLifetimes σ))) := by
    intro bs
    induction bs with
    | nil => intro _ _; exact .nil
    | cons p ps ih =>
        intro ht hi
        exact .cons ⟨rfl, fun hn => ⟨⟨σ, ht p List.mem_cons_self hn,
            Value.toBC_renameLifetimes σ _⟩, hi p List.mem_cons_self hn⟩⟩
          (ih (fun q hq => ht q (List.mem_cons_of_mem _ hq))
            (fun q hq => hi q (List.mem_cons_of_mem _ hq)))
  exact key Ω.bindings ht hinit

/-- The frames below the current one across a renaming fixing the frozen lifetimes, such as the
    normalization of a reveal (`reveal_normalize`): the BC views of their named bindings only
    mention frozen lifetimes outside their layout annotations, and so do their initial lifetimes
    (`outer_frozen`), so the renaming keeps them up to a renaming of their layout annotations. -/
theorem rename_outFrames_frameTransport {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfixed : ∀ α ∈ Γ.frozen, σ α = α) :
    FrameTransport Ω.outFrames (Ω.substLifetimes σ).outFrames := by
  rw [rename_outFrames]
  have hF : ∀ {x : String} {v : Value}, (.named x, v) ∈ Ω.outFrames.bindings →
      v.toBC.lifetimes ∪ v.initLfts ⊆ Γ.frozen := by
    intro x v hp
    have h := hinv.outerFrozenStored x v
    simp only [Env.consAnonList_nil] at h
    exact h hp
  refine rename_frameTransport ?_ ?_
  · intro p hp hn a ha
    obtain ⟨b, v⟩ := p
    cases b with
    | anon => exact absurd rfl hn
    | named x => exact hfixed a (hF hp (Finset.mem_union_left _ ha))
  · intro p hp hn
    obtain ⟨b, v⟩ := p
    cases b with
    | anon => exact absurd rfl hn
    | named x =>
        change (v.substLifetimes σ).initLfts = v.initLfts
        rw [Value.initLfts_substLifetimes]
        conv_rhs => rw [← Finset.image_id (s := v.initLfts)]
        exact Finset.image_congr fun a ha => hfixed a (hF hp (Finset.mem_union_right _ ha))

/-- `rename_outFrames_frameTransport`, after any accumulated caller transport. -/
theorem rename_caller_frameTransport {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfixed : ∀ α ∈ Γ.frozen, σ α = α) :
    FrameTransport Ω.outFrames (Ω.substLifetimes σ).outFrames :=
  rename_outFrames_frameTransport hinv hfixed

end BorrowCheck.LLBCA.Call
