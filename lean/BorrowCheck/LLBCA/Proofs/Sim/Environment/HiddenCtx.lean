module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.BC.Proofs.HR.LayoutRename
public import BorrowCheck.LLBCA.Proofs.WfCtxP1

@[expose] public section

/-!
# Facts that do not see the hidden lifetimes

The hidden lifetimes of an environment are live and unconstrained in
`Γ ∪ {hidden(Ω), ∅}` and unknown to `Γ`. The facts below transfer between the two contexts
because they only mention lifetimes of `Γ`: frozen lifetimes, and BC types valid in `Γ`.
-/

namespace BorrowCheck.LLBCA

/-- `Γ ∪ {X, ∅}` has the frozen-only context of `Γ`, for lifetimes `X` that `Γ` does not know. -/
theorem BC.LftCtx.frozenOnly_extend_nil {Γ : BC.LftCtx} {X : List Lifetime}
    (hX : ∀ x ∈ X, x ∉ Γ.live) : (Γ.extend X []).frozenOnly = Γ.frozenOnly := by
  have hfr := BC.LftCtx.extend_nil_frozen Γ X
  apply BorrowCheck.BC.LftCtx.ext
  · simp only [BorrowCheck.BC.LftCtx.frozenOnly, hfr]
  · simp only [BorrowCheck.BC.LftCtx.frozenOnly, hfr]
  · ext c
    simp only [BorrowCheck.BC.LftCtx.frozenOnly, hfr, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨a, b⟩, hab, rfl⟩, hle⟩
      exact ⟨⟨⟨a, b⟩, hab, rfl⟩,
        (BC.LftLe.extend_nil_iff hX (Γ.frozenLive (Finset.mem_product.mp hab).1)).mp hle⟩
    · rintro ⟨⟨⟨a, b⟩, hab, rfl⟩, hle⟩
      exact ⟨⟨⟨a, b⟩, hab, rfl⟩,
        (BC.LftLe.extend_nil_iff hX (Γ.frozenLive (Finset.mem_product.mp hab).1)).mpr hle⟩

/-- The frozen lifetimes of a value are the same in `Γ ∪ {X, ∅}` and in `Γ`, for lifetimes `X`
    that `Γ` does not know. -/
theorem Value.FrozenLifetimes.extend_nil_iff {Γ : BC.LftCtx} {X : List Lifetime} {v : Value}
    (hX : ∀ x ∈ X, x ∉ Γ.live) :
    Value.FrozenLifetimes (Γ.extend X []) v ↔ Value.FrozenLifetimes Γ v := by
  unfold Value.FrozenLifetimes
  rw [BC.LftCtx.frozenOnly_extend_nil hX]

/-- BC shared subtyping between types valid in `Γ` holds in `Γ ∪ {X, ∅}`: the derivation is
    instantiated through the declaration binding each live lifetime of `Γ` to itself. -/
theorem BC.SharedSubtype.extend_nil_of_valid {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {X : List Lifetime} {τ₀ τ₁ : BC.Value} (hD : D.WellFormed)
    (hv₀ : BC.Value.AllValidLifetimes Γ τ₀) (hv₁ : BC.Value.AllValidLifetimes Γ τ₁)
    (hw₀ : τ₀.WellFormedL D Δ.toBC) (hc₀ : τ₀.Closed) (hc₁ : τ₁.Closed)
    (h : BC.SharedSubtype D Δ.toBC Γ τ₀ τ₁) :
    BC.SharedSubtype D Δ.toBC (Γ.extend X []) τ₀ τ₁ :=
  BorrowCheck.BC.SharedSubtype.keep (F := Γ.live) hD (subset_refl _)
    (fun _ hc => BC.LftCtx.mem_extend_nil_constraints.mpr hc)
    (fun _ hx hn => (hn hx).elim)
    (fun a ha => BC.Value.lifetimes_allLive hv₀ a ha)
    (fun a ha => BC.Value.lifetimes_allLive hv₁ a ha)
    hw₀ hc₀ hc₁ h

/-- The type-variable context does not see lifetimes unknown to `Γ`. -/
theorem TyVarCtx.WellFormed.extend_nil_iff {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X : List Lifetime} (hX : ∀ x ∈ X, x ∉ Γ.live) :
    TyVarCtx.WellFormed D Δ (Γ.extend X []) ↔ TyVarCtx.WellFormed D Δ Γ := by
  have hfo := BC.LftCtx.frozenOnly_extend_nil hX
  have hfr := BC.LftCtx.extend_nil_frozen Γ X
  constructor
  · intro h
    refine h.withLifetimes
      (fun ht => BC.Value.AllFrozen.mono (by rw [hfr]) (h.frozen ht)) (fun hc => ?_)
    obtain ⟨τ, ht, hf⟩ := h.forget hc
    exact ⟨τ, ht, hfo ▸ hf⟩
  · intro h
    refine h.withLifetimes
      (fun ht => BC.Value.AllFrozen.mono (by rw [hfr]) (h.frozen ht)) (fun hc => ?_)
    obtain ⟨τ, ht, hf⟩ := h.forget hc
    exact ⟨τ, ht, hfo ▸ hf⟩

/-- `Γ ∪ {X, ∅}` only adds the lifetimes of `X` that are not live in `Γ`. -/
theorem BC.LftCtx.extend_nil_filter_live (Γ : BC.LftCtx) (X : List Lifetime) :
    Γ.extend (X.filter (fun x => x ∉ Γ.live)) [] = Γ.extend X [] := by
  have hlive : Γ.live ∪ {x ∈ X.toFinset | x ∉ Γ.live} = Γ.live ∪ X.toFinset := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
    tauto
  cases Γ
  simp only [BC.LftCtx.extend, BC.LftCtx.killSet] at hlive ⊢
  simp [hlive]

/-- The type-variable context does not see added live lifetimes. -/
theorem TyVarCtx.WellFormed.extend_nil_iff_any {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {X : List Lifetime} :
    TyVarCtx.WellFormed D Δ (Γ.extend X []) ↔ TyVarCtx.WellFormed D Δ Γ := by
  rw [← BC.LftCtx.extend_nil_filter_live Γ X]
  exact TyVarCtx.WellFormed.extend_nil_iff fun x hx => by
    simpa using (List.mem_filter.mp hx).2

/-- Environment well-formedness only depends on `Env.wfCtx Γ Ω`, besides the type-variable
    context. -/
theorem Env.WellFormed.congr_wfCtx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₁ Γ₂ : BC.LftCtx}
    {Ω : Env} {allowDead : Bool} (h : Env.WellFormed D Δ Γ₁ Ω allowDead)
    (hext : Env.wfCtx Γ₁ Ω = Env.wfCtx Γ₂ Ω)
    (hty : TyVarCtx.WellFormed D Δ Γ₂) : Env.WellFormed D Δ Γ₂ Ω allowDead where
  declsWf := h.declsWf
  tyVarsWf := hty
  bindingsWf := hext ▸ h.bindingsWf
  mlToMbH := hext ▸ h.mlToMbH
  mbToMlH := hext ▸ h.mbToMlH
  cmlToCmbH := hext ▸ h.cmlToCmbH
  cmbToCmlH := hext ▸ h.cmbToCmlH
  rlToRbH := hext ▸ h.rlToRbH
  rbToRlH := hext ▸ h.rbToRlH
  crlToCrbH := hext ▸ h.crlToCrbH
  crbToCrlH := hext ▸ h.crbToCrlH
  sbToSlH := hext ▸ h.sbToSlH
  loanUnique := h.loanUnique
  borrowUnique := h.borrowUnique
  symbolicAgreement := h.symbolicAgreement
  symbolicConditionalAgreement := h.symbolicConditionalAgreement
  conditionalAgreement := h.conditionalAgreement

/-- Environment well-formedness only depends on `Γ ∪ {hidden(Ω), ∅}`, besides the
    type-variable context (through `Env.wfCtx_eq_extend`). -/
theorem Env.WellFormed.congr_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₁ Γ₂ : BC.LftCtx}
    {Ω : Env} {allowDead : Bool} (h : Env.WellFormed D Δ Γ₁ Ω allowDead)
    (hext : Γ₁.extend Ω.hidden [] = Γ₂.extend Ω.hidden [])
    (hty : TyVarCtx.WellFormed D Δ Γ₂) : Env.WellFormed D Δ Γ₂ Ω allowDead :=
  h.congr_wfCtx (by rw [Env.wfCtx_eq_extend, Env.wfCtx_eq_extend, hext]) hty

/-- With the hidden lifetimes of `Ω` unknown to `Γ`, environment well-formedness in `Γ` and in
    `Γ ∪ {hidden(Ω), ∅}` coincide. -/
theorem Env.WellFormed.extend_hidden_iff {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {allowDead : Bool} (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) :
    Env.WellFormed D Δ (Γ.extend Ω.hidden []) Ω allowDead ↔ Env.WellFormed D Δ Γ Ω allowDead := by
  have hext := Env.wfCtx_extend_hidden Γ Ω
  constructor
  · intro h
    exact h.congr_wfCtx hext ((TyVarCtx.WellFormed.extend_nil_iff hX).mp h.tyVarsWf)
  · intro h
    exact h.congr_wfCtx hext.symm ((TyVarCtx.WellFormed.extend_nil_iff hX).mpr h.tyVarsWf)

/-- Extending twice with the hidden lifetimes of `Ω` is extending once. -/
theorem BC.LftCtx.extend_hidden_idem (Γ : BC.LftCtx) (Ω : Env) :
    (Γ.extend Ω.hidden []).extend Ω.hidden [] = Γ.extend Ω.hidden [] :=
  BC.LftCtx.extend_nil_of_live fun x hx =>
    (BC.LftCtx.extend_nil_live Γ Ω.hidden x).2 (Or.inr hx)

/-- Extending a context with lifetimes `η⃗` it already has, and constraints whose longer side
    is among them, only adds constraints: a weakening with the same live and frozen
    lifetimes. -/
theorem BC.LftCtx.extend_of_live_longer {Γ : BC.LftCtx} {ηs : List Lifetime}
    {C : List BC.LftOptConstraint} (hη : ∀ η ∈ ηs, η ∈ Γ.live)
    (hC : ∀ c ∈ C, ∃ η ∈ ηs, c.longer = some η) :
    BC.Ctx.Le Γ (Γ.extend ηs C) ∧ (∀ x, x ∈ (Γ.extend ηs C).live ↔ x ∈ Γ.live) ∧
      Γ.frozen ⊆ (Γ.extend ηs C).frozen := by
  have he : Γ.extend ηs C = Γ.extendPre ηs C := BC.LftCtx.extend_eq_extendPre_of_longer hC
  have hlive : ∀ x, x ∈ (Γ.extend ηs C).live ↔ x ∈ Γ.live := by
    intro x
    rw [he, BC.LftCtx.mem_extendPre_live]
    exact ⟨fun h => h.elim id (hη x), Or.inl⟩
  refine ⟨?_, hlive, ?_⟩
  · rw [he]
    refine BC.Ctx.Le.of_subset (fun c hc => Finset.mem_union_left _ hc) ?_
    intro x hx
    exact BC.LftDead.mem fun hl =>
      hx ((BC.LftCtx.mem_extendPre_live.mp hl).elim id (hη x))
  · intro x hx
    rw [he]
    exact hx

/-- An environment well formed and valid in `Γ` is so in `Γ ∪ {hidden(Ω), ∅}`. -/
theorem Env.WellFormedAndLive.extend_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (h : Env.WellFormedAndLive D Δ Γ Ω) (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) :
    Env.WellFormedAndLive D Δ (Γ.extend Ω.hidden []) Ω := by
  refine { toWellFormed := (Env.WellFormed.extend_hidden_iff hX).mpr h.toWellFormed,
           allLive := ?_ }
  have hl := h.allLive
  unfold Env.AllValidLifetimes at hl ⊢
  simp only [Value.AllValidLifetimes.hctx_iff] at hl ⊢
  rw [BC.LftCtx.extend_hidden_idem]
  exact hl

/-- Killing no lifetime leaves the context unchanged. -/
theorem BC.LftCtx.killSet_empty (Γ : BC.LftCtx) : Γ.killSet ∅ = Γ := by
  apply BorrowCheck.BC.LftCtx.ext
  · simp [BorrowCheck.BC.LftCtx.killSet]
  · simp [BorrowCheck.BC.LftCtx.killSet]
  · simp [BorrowCheck.BC.LftCtx.killSet]

/-- The hidden lifetimes, unknown to `Γ`, are unknown to `kill(Γ, Α)`. -/
theorem Env.HiddenWf.not_live_killSet {Γ : BC.LftCtx} {Ω : Env} (h : Env.HiddenWf Γ Ω)
    (Alpha : Finset Lifetime) : ∀ x ∈ Ω.hidden, x ∉ (Γ.killSet Alpha).live :=
  fun x hx hl => h.not_live x hx (by
    simp only [BorrowCheck.BC.LftCtx.killSet, Finset.mem_filter] at hl
    exact hl.1)

theorem Env.HiddenWfEnd.not_live_killSet {Γ : BC.LftCtx} {Α : Finset Lifetime} {Ω : Env}
    (h : Env.HiddenWfEnd Γ Α Ω) (Alpha : Finset Lifetime) :
    ∀ x ∈ Ω.hidden, x ∉ (Γ.killSet Alpha).live :=
  fun x hx hl => h.not_live x hx (by
    simp only [BorrowCheck.BC.LftCtx.killSet, Finset.mem_filter] at hl
    exact hl.1)

/-- A lifetime dead in `Γ ∪ {X, ∅}` is dead in `Γ`. -/
theorem BC.LftCtx.dead_of_extend_nil {Γ : BC.LftCtx} {X : List Lifetime} :
    ∀ α, BC.LftDead (Γ.extend X []) α → BC.LftDead Γ α :=
  fun _ h => BC.LftDead.of_extend_nil h

/-- A component type's lifetimes are among the lifetimes of a list of types. -/
theorem BC.Values.lifetimes_subset_foldl {τs : List BC.Value} {τ : BC.Value} (h : τ ∈ τs) :
    τ.lifetimes ⊆ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
  have key : ∀ (l : List BC.Value) (acc : Finset Lifetime),
      acc ⊆ l.foldl (fun acc τ => acc ∪ τ.lifetimes) acc ∧
      ∀ τ ∈ l, τ.lifetimes ⊆ l.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
    intro l
    induction l with
    | nil => exact fun acc => ⟨Finset.Subset.refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
        intro acc
        obtain ⟨h1, h2⟩ := ih (acc ∪ x.lifetimes)
        refine ⟨fun a ha => h1 (Finset.mem_union_left _ ha), fun τ hτ => ?_⟩
        rcases List.mem_cons.mp hτ with rfl | hτ
        · exact fun a ha => h1 (Finset.mem_union_right _ ha)
        · exact h2 τ hτ
  exact (key τs ∅).2 τ h

/-- A nonempty lifetime live in `Γ` is live in `Γ ∪ {X, ∅}`. -/
theorem BC.LftLiveNonempty.extend_nil_live {Γ : BC.LftCtx} {X : List Lifetime}
    {α : Option Lifetime} (h : BC.LftLiveNonempty Γ α) :
    BC.LftLiveNonempty (Γ.extend X []) α := by
  cases α with
  | none => exact h.elim
  | some a => exact BC.LftCtx.live_extend_nil h

/-- BC subtyping in `Γ` holds in `Γ ∪ {X, ∅}` when neither endpoint mentions a lifetime of `X`:
    the derivation is instantiated through the declaration binding each lifetime of `Γ` and of
    the endpoints to itself. -/
theorem BC.Subtype.extend_nil_of_not_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X : List Lifetime} {τ₀ τ₁ : BC.Value} (hD : D.WellFormed)
    (h₀ : ∀ x ∈ X, x ∉ τ₀.lifetimes) (h₁ : ∀ x ∈ X, x ∉ τ₁.lifetimes)
    (hw₀ : τ₀.WellFormedL D Δ.toBC) (hc₀ : τ₀.Closed) (hc₁ : τ₁.Closed)
    (h : BorrowCheck.BC.Subtype D Δ.toBC Γ ∅ τ₀ τ₁) :
    BorrowCheck.BC.Subtype D Δ.toBC (Γ.extend X []) ∅ τ₀ τ₁ :=
  BorrowCheck.BC.Subtype.keep (F := Γ.live ∪ (τ₀.lifetimes ∪ τ₁.lifetimes)) hD
    Finset.subset_union_left
    (fun _ hc => BC.LftCtx.mem_extend_nil_constraints.mpr hc)
    (fun x hx hn hl => by
      rcases (BC.LftCtx.extend_nil_live Γ X x).1 hl with h | h
      · exact hn h
      · rcases Finset.mem_union.mp hx with h' | h'
        · exact hn h'
        · rcases Finset.mem_union.mp h' with h'' | h''
          · exact h₀ x h h''
          · exact h₁ x h h'')
    (fun _ hβ => by simp at hβ)
    (fun _ hx => Finset.mem_union_right _ (Finset.mem_union_left _ hx))
    (fun _ hx => Finset.mem_union_right _ (Finset.mem_union_right _ hx))
    hw₀ hc₀ hc₁ h

/-- BC subtyping in `Γ` holds in `Γ^Ω` when the types do not mention a hidden lifetime of `Ω`
    (`Subtype.keep`): `Γ^Ω` keeps the constraints of `Γ` and only adds the hidden lifetimes. -/
theorem BC.Subtype.hctx_of_not_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {τ₀ τ₁ : BC.Value} (hD : D.WellFormed)
    (h₀ : ∀ x ∈ Ω.hidden, x ∉ τ₀.lifetimes) (h₁ : ∀ x ∈ Ω.hidden, x ∉ τ₁.lifetimes)
    (hw₀ : τ₀.WellFormedL D Δ.toBC) (hc₀ : τ₀.Closed) (hc₁ : τ₁.Closed)
    (h : BorrowCheck.BC.Subtype D Δ.toBC Γ ∅ τ₀ τ₁) :
    BorrowCheck.BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ₀ τ₁ :=
  BorrowCheck.BC.Subtype.keep (F := Γ.live ∪ (τ₀.lifetimes ∪ τ₁.lifetimes)) hD
    Finset.subset_union_left
    (fun _ hc => Env.mem_hctx_constraints.mpr (.inl hc))
    (fun x hx hn hl => by
      rcases (BC.LftCtx.extend_nil_live Γ Ω.hidden x).1 ((Env.hctx_live_iff Γ Ω x).1 hl) with
        h | h
      · exact hn h
      · rcases Finset.mem_union.mp hx with h' | h'
        · exact hn h'
        · rcases Finset.mem_union.mp h' with h'' | h''
          · exact h₀ x h h''
          · exact h₁ x h h'')
    (fun _ hβ => by simp at hβ)
    (fun _ hx => Finset.mem_union_right _ (Finset.mem_union_left _ hx))
    (fun _ hx => Finset.mem_union_right _ (Finset.mem_union_right _ hx))
    hw₀ hc₀ hc₁ h

/-- BC subtyping in `Γ` holds in `Env.wfCtx Γ Ω` when the types do not mention a hidden lifetime
    of `Ω` (twin: `BC.Subtype.hctx_of_not_mem`). -/
theorem BC.Subtype.wfCtx_of_not_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {τ₀ τ₁ : BC.Value} (hD : D.WellFormed)
    (h₀ : ∀ x ∈ Ω.hidden, x ∉ τ₀.lifetimes) (h₁ : ∀ x ∈ Ω.hidden, x ∉ τ₁.lifetimes)
    (hw₀ : τ₀.WellFormedL D Δ.toBC) (hc₀ : τ₀.Closed) (hc₁ : τ₁.Closed)
    (h : BorrowCheck.BC.Subtype D Δ.toBC Γ ∅ τ₀ τ₁) :
    BorrowCheck.BC.Subtype D Δ.toBC (Env.wfCtx Γ Ω) ∅ τ₀ τ₁ := by
  rw [Env.wfCtx_eq_extend]
  exact BC.Subtype.extend_nil_of_not_mem hD h₀ h₁ hw₀ hc₀ hc₁ h

/-- BC forgettability in `Γ` holds in `Γ ∪ {X, ∅}` when the type does not mention a lifetime of
    `X` (`Forgettable.keep`). -/
theorem BC.Forgettable.extend_nil_of_not_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X : List Lifetime} {inside : Bool} {τ : BC.Value} (hD : D.WellFormed)
    (hτ : ∀ x ∈ X, x ∉ τ.lifetimes) (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed)
    (h : BorrowCheck.BC.Forgettable D Δ.toBC Γ ∅ inside τ) :
    BorrowCheck.BC.Forgettable D Δ.toBC (Γ.extend X []) ∅ inside τ :=
  BorrowCheck.BC.Forgettable.keep (F := Γ.live ∪ τ.lifetimes) hD
    Finset.subset_union_left
    (fun _ hc => BC.LftCtx.mem_extend_nil_constraints.mpr hc)
    (fun x hx hn hl => by
      rcases (BC.LftCtx.extend_nil_live Γ X x).1 hl with h | h
      · exact hn h
      · rcases Finset.mem_union.mp hx with h' | h'
        · exact hn h'
        · exact hτ x h h')
    (fun _ hβ => by simp at hβ)
    Finset.subset_union_right hw hc h

end BorrowCheck.LLBCA

end
