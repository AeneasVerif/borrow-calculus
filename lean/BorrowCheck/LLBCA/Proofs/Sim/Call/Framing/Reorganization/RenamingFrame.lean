module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameRelations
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

/-- A renaming that fixes the lifetimes of the BC view (outside its layout annotations) of every
    named binding transports the environment up to a renaming `ρ` of the initial lifetimes that
    agrees with it on them and only moves lifetimes outside `F`. -/
theorem rename_frameTransportOn {σ ρ : Lifetime → Lifetime} {Ω : Env} {F : Finset Lifetime}
    (hρ : MovesOutside F ρ)
    (ht : ∀ p ∈ Ω.bindings, p.1 ≠ .anon → ∀ a ∈ p.2.toBC.lifetimes, σ a = a)
    (hi : ∀ p ∈ Ω.bindings, p.1 ≠ .anon → ∀ a ∈ p.2.initLfts, σ a = ρ a) :
    FrameTransportOn F Ω (Ω.substLifetimes σ) := by
  refine ⟨(rename_frames σ Ω).symm, ρ, hρ, ?_⟩
  rw [rename_bindings]
  have key : ∀ bs : List (Binder × Value),
      (∀ p ∈ bs, p.1 ≠ .anon → ∀ a ∈ p.2.toBC.lifetimes, σ a = a) →
      (∀ p ∈ bs, p.1 ≠ .anon → ∀ a ∈ p.2.initLfts, σ a = ρ a) →
      List.Forall₂ (NamedImageR ρ) bs (bs.map (fun p => (p.1, p.2.substLifetimes σ))) := by
    intro bs
    induction bs with
    | nil => intro _ _; exact .nil
    | cons p ps ih =>
        intro ht hi
        exact .cons ⟨rfl, fun hn => ⟨⟨σ, ht p List.mem_cons_self hn,
            Value.toBC_renameLifetimes σ _⟩, by
              rw [Value.initLfts_substLifetimes σ p.2]
              exact Finset.image_congr fun a ha => hi p List.mem_cons_self hn a ha⟩⟩
          (ih (fun q hq => ht q (List.mem_cons_of_mem _ hq))
            (fun q hq => hi q (List.mem_cons_of_mem _ hq)))
  exact key Ω.bindings ht hi

/-- **The frames below the current one across a renaming fixing the frozen lifetimes, in `Γ^Ω`**
    (`reports/bc3-assess-subst-shrink.md` Q4): the BC views of the outer named bindings only mention
    frozen lifetimes of `Γ` outside their layout annotations (`outer_frozen`, and `hidden_wf` keeps
    the frozen hidden lifetimes out of them), so the renaming keeps them up to their layout
    annotations; their initial lifetimes are frozen, fixed, or hidden, renamed outside the frozen
    lifetimes (`hσH`). -/
theorem rename_outFrames_frameTransportOn {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfixed : ∀ α ∈ Γ.frozen, σ α = α) (hσH : ∀ a ∈ Ω.hidden, σ a ∉ Γ.frozen) :
    FrameTransportOn Γ.frozen Ω.outFrames (Ω.substLifetimes σ).outFrames := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  have hHΓ : ∀ a ∈ Ω.hidden, a ∉ Γ.frozen := fun a ha hf => by
    have hm : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha,
        BC.LftCtx.live_sub_lifetimes _ a (Γ.frozenLive hf)⟩
    rw [hhw.2.1] at hm
    exact Finset.notMem_empty a hm
  rw [rename_outFrames]
  have hout : ∀ {x : String} {v : Value}, (.named x, v) ∈ Ω.outFrames.bindings →
      v.toBC.lifetimes ∪ v.initLfts ⊆ Γ.frozen ∪ Env.frz Γ Ω := fun hp =>
    hinv.core.outerFrozen _ _ (by simpa only [Env.consAnonList_nil] using hp)
  refine rename_frameTransportOn (ρ := fun a => if a ∈ Ω.hidden then σ a else a)
    (fun a hne => ?_) (fun p hp hn a ha => ?_) (fun p hp hn a ha => ?_)
  · by_cases hh : a ∈ Ω.hidden
    · simp only [hh, if_true] at hne ⊢
      exact ⟨hHΓ a hh, hσH a hh⟩
    · simp only [hh, if_false] at hne
      exact absurd rfl hne
  · obtain ⟨b, v⟩ := p
    cases b with
    | anon => exact absurd rfl hn
    | named x =>
        rcases Finset.mem_union.mp (hout hp (Finset.mem_union_left _ ha)) with h | h
        · exact hfixed a h
        · have h' : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes :=
            Finset.mem_inter.mpr ⟨Env.frz_subset_hidden Γ _ h, ha⟩
          rw [hhw.2.2.1 x v (Env.mem_bindings_of_mem_outFrames hp)] at h'
          simp at h'
  · obtain ⟨b, v⟩ := p
    cases b with
    | anon => exact absurd rfl hn
    | named x =>
        by_cases hh : a ∈ Ω.hidden
        · simp only [hh, if_true]
        · simp only [hh, if_false]
          rcases Finset.mem_union.mp (hout hp (Finset.mem_union_right _ ha)) with h | h
          · exact hfixed a h
          · exact absurd (List.mem_toFinset.mp (Env.frz_subset_hidden Γ _ h)) hh

/-- The hidden lifetimes are not frozen (`hidden_wf`). -/
theorem _root_.BorrowCheck.LLBCA.Env.SimInvariant.hidden_not_frozen {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) {a : Lifetime}
    (ha : a ∈ Ω.hidden) :
    a ∉ Γ.frozen := fun hf => by
  have hhw : Env.HiddenWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  have hm : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha,
      BC.LftCtx.live_sub_lifetimes _ a (Γ.frozenLive hf)⟩
  rw [hhw.2.1] at hm
  exact Finset.notMem_empty a hm

/-- An injective renaming fixing the frozen lifetimes sends the hidden lifetimes outside them. -/
theorem _root_.BorrowCheck.LLBCA.Env.SimInvariant.hidden_image_not_frozen_of_injective
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hinj : Function.Injective σ)
    (hfixed : ∀ α ∈ Γ.frozen, σ α = α) :
    ∀ a ∈ Ω.hidden, σ a ∉ Γ.frozen := fun _ ha hf =>
  hinv.hidden_not_frozen ha (hinj (hfixed _ hf).symm ▸ hf)

/-- A collapse of `α`, not hidden, fixes the hidden lifetimes, which are not frozen. -/
theorem _root_.BorrowCheck.LLBCA.Env.SimInvariant.hidden_image_not_frozen_of_collapse
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {Ω : Env}
    {α : Lifetime} (hinv : Env.SimInvariant D Δ Γ [] Ω) (hfix : ∀ γ ≠ α, σ γ = γ)
    (hαH : α ∉ Ω.hidden) :
    ∀ a ∈ Ω.hidden, σ a ∉ Γ.frozen := fun a ha => by
  rw [hfix a fun he => hαH (he ▸ ha)]
  exact hinv.hidden_not_frozen ha

/-- `rename_outFrames_frameTransportOn` for an injective renaming fixing the frozen lifetimes. -/
theorem rename_caller_frameTransportOn {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {σ : Lifetime → Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hinj : Function.Injective σ)
    (hfixed : ∀ α ∈ Γ.frozen, σ α = α) :
    FrameTransportOn Γ.frozen Ω.outFrames (Ω.substLifetimes σ).outFrames :=
  rename_outFrames_frameTransportOn hinv hfixed
    (hinv.hidden_image_not_frozen_of_injective hinj hfixed)

end BorrowCheck.LLBCA.Call
