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

theorem rename_env_var_frozen {Γ₀ : LftCtx} {σ : Lifetime → Lifetime} {Ω : Env}
    (hfixed : ∀ α ∈ Γ₀.hiddenFrozen.frozen, σ α = α)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∀ b ∈ (Ω.substLifetimes σ).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀ := by
  intro b hb P name w hr
  rw [rename_bindings] at hb
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
  exact Value.renameLifetimes_var_frozen hfixed (hvars p hp) hr

private theorem fixed_types_of_related {σ : Lifetime → Lifetime}
    {xs ys : List (Binder × Value)} (h : List.Forall₂ BindingTransport xs ys)
    (hfixed : ∀ (x : String) (v : Value), (.named x, v) ∈ xs → v.toBC.substLifetimes σ = v.toBC) :
    ∀ (x : String) (v : Value), (.named x, v) ∈ ys → v.toBC.substLifetimes σ = v.toBC := by
  induction h with
  | nil => intro x v hq; simp at hq
  | @cons p q xs ys hp ht ih =>
      intro x v hr
      rcases List.mem_cons.mp hr with he | hr
      · subst he
        obtain ⟨b, w⟩ := p
        obtain ⟨hb, hn⟩ := hp
        simp only at hb
        subst hb
        rw [(hn x rfl).1]
        exact hfixed x w (List.mem_cons_self ..)
      · exact ih (fun y w hw => hfixed y w (List.mem_cons_of_mem _ hw)) x v hr

theorem FrameTransport.fixed_types {σ : Lifetime → Lifetime} {Ω Ω' : Env}
    (h : FrameTransport Ω Ω')
    (hfixed : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.bindings →
      v.toBC.substLifetimes σ = v.toBC) :
    ∀ (x : String) (v : Value), (.named x, v) ∈ Ω'.bindings →
      v.toBC.substLifetimes σ = v.toBC :=
  fixed_types_of_related h.bindings hfixed

theorem fixed_types_of_fixed_env {σ : Lifetime → Lifetime} {Ω : Env}
    (hfixed : Ω.substLifetimes σ = Ω) :
    ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.bindings →
      v.toBC.substLifetimes σ = v.toBC := by
  intro x v hp
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hp
  have hb := congrArg Env.bindings hfixed
  rw [rename_bindings] at hb
  have he' := congrArg (fun bs : List (Binder × Value) => bs[i]?) hb
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, he, Option.map_some] at he'
  have hv := congrArg Prod.snd (Option.some.inj he')
  exact (Value.toBC_renameLifetimes σ _).symm.trans (congrArg Value.toBC hv)

theorem Value.headLifetimes_substLifetimes (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).headLifetimes = v.headLifetimes.map σ := by
  cases v with
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      cases α with
      | none => simp [Value.substLifetimes, Value.headLifetimes]
      | some a => simp [Value.substLifetimes, Value.headLifetimes]
  | bot w τ =>
      cases w with
      | none => simp [Value.substLifetimes, Value.headLifetimes]
      | some w => simp [Value.substLifetimes, Value.headLifetimes]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr
  | ifThenElse =>
      simp [Value.substLifetimes, Value.headLifetimes]

theorem Value.unkeptEdge_substLifetimes (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).unkeptEdge = v.unkeptEdge := by
  funext e
  cases v with
  | bot w τ =>
      cases w with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.substLifetimes, Value.unkeptEdge]
      | some w =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.substLifetimes, Value.unkeptEdge]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt
  | fnPtr | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.substLifetimes, Value.unkeptEdge]

theorem Value.childAt_substLifetimes (σ : Lifetime → Lifetime) (v : Value) (e : PathElem) :
    (v.substLifetimes σ).childAt e = (v.childAt e).map (Value.substLifetimes σ) := by
  cases v with
  | bot w τ =>
      cases w with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.substLifetimes, Value.childAt]
      | some w =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.substLifetimes, Value.childAt]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt
  | fnPtr | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.substLifetimes, Value.childAt]

/-- A renaming fixing the head lifetimes along the kept paths keeps every bound on them. -/
theorem Value.KeptHeadsIn.substLifetimes {σ : Lifetime → Lifetime} {S : Set Lifetime} :
    ∀ {v : Value}, v.KeptHeadsIn {x | σ x = x} → v.KeptHeadsIn S →
      (v.substLifetimes σ).KeptHeadsIn S := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      intro hfix h
      apply Value.KeptHeadsIn.of_children
      · intro x hx
        rw [Value.headLifetimes_substLifetimes] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have hσ : σ y = y := hfix [] v (.base rfl rfl) y hy
        rw [hσ]
        exact h [] v (.base rfl rfl) y hy
      · exact Value.unkeptEdge_substLifetimes σ v
      · intro e c' hc' _
        rw [Value.childAt_substLifetimes] at hc'
        obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hc'
        refine ⟨c, hc, fun hk => ?_⟩
        exact ih (sizeOf c) (hsize ▸ Value.sizeOf_childAt hc) rfl
          (fun _ w hw => hfix _ w (hk.append hw)) (fun _ w hw => h _ w (hk.append hw))

/-- A value fixed by a renaming has its head lifetimes along the kept paths fixed. -/
theorem Value.keptHeadsIn_fixed {σ : Lifetime → Lifetime} {v : Value}
    (hv : v.substLifetimes σ = v) : v.KeptHeadsIn {x | σ x = x} := by
  have hnode : ∀ (P : PathElems) (u w : Value), u.substLifetimes σ = u →
      Value.KeptPath u P w → w.substLifetimes σ = w := by
    intro P
    induction P with
    | nil =>
        intro u w hu hk
        rw [hk.nil_inv]
        exact hu
    | cons e P ih =>
        intro u w hu hk
        obtain ⟨c, hc, hk'⟩ := hk.cons_inv
        have h₁ := Value.childAt_substLifetimes σ u e
        rw [hu, hc, Option.map_some] at h₁
        exact ih c w (Option.some.inj h₁).symm hk'
  intro P w hk x hx
  have hw := congrArg Value.headLifetimes (hnode P v w hv hk)
  rw [Value.headLifetimes_substLifetimes] at hw
  have hmap : ∀ (l : List Lifetime), l.map σ = l → ∀ y ∈ l, σ y = y := by
    intro l
    induction l with
    | nil => intro _ y hy; cases hy
    | cons a l ih =>
        intro hl y hy
        simp only [List.map_cons, List.cons.injEq] at hl
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hl.1
        · exact ih hl.2 y hy
  exact hmap _ hw x hx

private theorem fixed_heads_of_related {σ : Lifetime → Lifetime}
    {xs ys : List (Binder × Value)} (h : List.Forall₂ BindingTransport xs ys)
    (hfixed : ∀ (x : String) (v : Value), (.named x, v) ∈ xs → v.KeptHeadsIn {a | σ a = a}) :
    ∀ (x : String) (v : Value), (.named x, v) ∈ ys → v.KeptHeadsIn {a | σ a = a} := by
  induction h with
  | nil => intro x v hq; simp at hq
  | @cons p q xs ys hp ht ih =>
      intro x v hr
      rcases List.mem_cons.mp hr with he | hr
      · subst he
        obtain ⟨b, w⟩ := p
        obtain ⟨hb, hn⟩ := hp
        simp only at hb
        subst hb
        exact (hn x rfl).2.heads _ (hfixed x w (List.mem_cons_self ..))
      · exact ih (fun y w hw => hfixed y w (List.mem_cons_of_mem _ hw)) x v hr

theorem FrameTransport.fixed_heads {σ : Lifetime → Lifetime} {Ω Ω' : Env}
    (h : FrameTransport Ω Ω')
    (hfixed : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.bindings →
      v.KeptHeadsIn {a | σ a = a}) :
    ∀ (x : String) (v : Value), (.named x, v) ∈ Ω'.bindings → v.KeptHeadsIn {a | σ a = a} :=
  fixed_heads_of_related h.bindings hfixed

theorem fixed_values_of_fixed_env {σ : Lifetime → Lifetime} {Ω : Env}
    (hfixed : Ω.substLifetimes σ = Ω) :
    ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.bindings → v.substLifetimes σ = v := by
  intro x v hp
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hp
  have hb := congrArg Env.bindings hfixed
  rw [rename_bindings] at hb
  have he' := congrArg (fun bs : List (Binder × Value) => bs[i]?) hb
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, he, Option.map_some] at he'
  exact congrArg Prod.snd (Option.some.inj he')

/-- **A renaming fixing the frozen and hidden lifetimes is a frame transport** of an
    environment whose named bindings satisfy the initial-lifetime checks of the framing rule
    at some set of hidden lifetimes and list only hidden lifetimes: it changes none of their
    checked initial lifetimes, and their BC views are fixed. -/
theorem rename_frameTransport {Γ : LftCtx} {σ : Lifetime → Lifetime} {Ω : Env}
    {Y : Finset Lifetime} (hY : Y ⊆ Γ.hidden)
    (hfixed : ∀ α ∈ Γ.hiddenFrozen.frozen, σ α = α)
    (hv : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.bindings →
      v.InitsFrozen Γ.toLftCtx Y ∧ v.InitsKept Γ.toLftCtx Y ∧ v.hiddenLists ⊆ Γ.hidden)
    (ht : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.bindings →
      v.toBC.substLifetimes σ = v.toBC)
    (hheads : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.bindings →
      v.KeptHeadsIn {a | σ a = a}) :
    FrameTransport Ω (Ω.substLifetimes σ) := by
  have hfix : ∀ a ∈ Γ.frozen ∪ Γ.hidden, σ a = a := fun a ha => hfixed a ha
  refine ⟨(rename_frames σ Ω).symm, ?_⟩
  rw [rename_bindings, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun p hp => ⟨rfl, fun x hx => ?_⟩
  obtain ⟨b, v⟩ := p
  simp only at hx
  subst hx
  obtain ⟨hif, hik, hl⟩ := hv x v hp
  refine ⟨(Value.toBC_renameLifetimes σ _).trans (ht x v hp),
    ⟨fun F X => ⟨fun h => ?_, fun h => ?_⟩, fun S h => Value.KeptHeadsIn.substLifetimes (hheads x v hp) h⟩⟩
  · exact h.substLifetimes_of_fixed hif fun a ha => hfix a
      (Finset.union_subset_union (subset_refl _) hY ha)
  · refine h.substLifetimes_of_fixed hik fun a ha => hfix a ?_
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.union_subset_union (subset_refl _) hY ha
    · exact Finset.mem_union_right _ (hl ha)

/-- Apply an actual frozen-fixing rename after any accumulated caller transport. Layout
    preservation comes from the SAVED caller's actual fixed representation; the
    initial-lifetime checks of the outer named bindings come from the framing rule. -/
theorem rename_caller_frameTransport {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {σ : Lifetime → Lifetime} {saved Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfixed : ∀ α ∈ Γ.hiddenFrozen.frozen, σ α = α)
    (hsaved : FrameTransport saved Ω.outFrames)
    (hsavedFixed : saved.substLifetimes σ = saved) :
    FrameTransport Ω.outFrames (Ω.substLifetimes σ).outFrames := by
  rw [rename_outFrames]
  have hview : Env.OuterFramesViewFrozen Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.outerView
  have hkept : Env.OuterFramesInitsKept Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.outerKept
  have hhid : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.hiddenWf
  refine rename_frameTransport (Y := Γ.hidden \ Ω.hiddenLists) Finset.sdiff_subset hfixed
    (fun x v hp => ⟨(hview x v hp).2, hkept x v hp,
      hhid.hiddenLists_subset_of_mem (Env.mem_bindings_of_mem_outFrames hp)⟩)
    (hsaved.fixed_types (fun x v hp => fixed_types_of_fixed_env hsavedFixed x v hp))
    (hsaved.fixed_heads (fun x v hp =>
      Value.keptHeadsIn_fixed (fixed_values_of_fixed_env hsavedFixed x v hp)))

end BorrowCheck.LLBCA.Call
