module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstCompat
public import BorrowCheck.LLBCA.Proofs.RawRepresentationWrites
public import BorrowCheck.LLBCA.Proofs.WfCtxP1
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenCtx
public import BorrowCheck.BC.Proofs.SubtypeLower

/-!
# The context `Env.hctx Γ Ω`: refinement and reorganization lemmas

Proof-only. More lemmas on `Env.hctx Γ Ω`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- A read value has valid lifetimes in `Env.hctx Γ Ω` (`Env.hctx` form of
    `Env.WellFormedAndLive.allLive_read`; twin: `Value.AllValidLifetimes.read` of `allLive`). -/
theorem Env.WellFormedAndLive.allLive_read_hctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {π : Path} {v : Value} {allowDead : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead) (hread : EnvRead Ω π v) :
    Value.AllValidLifetimes (Env.hctx Γ Ω) v :=
  Value.AllValidLifetimes.hctx_iff.mpr (hwf.allLive_read hread)



/-! ### From `Γ ∪ {hidden(Ω), ∅}` to `Env.hctx Γ Ω`

`Env.hctx Γ Ω` derives the constraints of `Γ ∪ {hidden(Ω), ∅}` and has the same live lifetimes,
so the judgements of a value move from the former to the latter. -/

/-- A value well-formed in `Γ ∪ {hidden(Ω), ∅}` is well-formed in `Env.hctx Γ Ω`. -/
theorem Value.WellFormed.toHctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (h : v.WellFormed D Δ (Γ.extend Ω.hidden []) Α allowDead) :
    v.WellFormed D Δ (Env.hctx Γ Ω) Α allowDead :=
  Value.WellFormed.mono hD (Env.extend_le_hctx Γ Ω)
    (by rw [BC.LftCtx.extend_nil_frozen]; exact Env.frozen_subset_hctx Γ Ω)
    (fun _ _ hd => BC.LftDead.hctx_iff.mp hd) h
    (fun η _ hη => (Env.hctx_live_mem_iff Γ Ω η).mpr ((BC.LftCtx.extend_nil_live Γ Ω.hidden η).mp hη))

/-- Mutable-borrow linkage in `Γ ∪ {hidden(Ω), ∅}` gives it in `Env.hctx Γ Ω`. -/
theorem Value.MutBorrowLinked.toHctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₀ : Env} {v : Value} (h : v.MutBorrowLinked D Δ (Γ.extend Ω.hidden []) Ω₀) :
    v.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω₀ := fun hr => by
  obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hl, hrel⟩ := h hr
  exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hl, hrel.1, hrel.2.mono (Env.extend_le_hctx Γ Ω)⟩

/-- Shared-borrow linkage in `Γ ∪ {hidden(Ω), ∅}` gives it in `Env.hctx Γ Ω`. -/
theorem Value.SharedBorrowLinked.toHctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₀ : Env} {v : Value} (h : v.SharedBorrowLinked D Δ (Γ.extend Ω.hidden []) Ω₀) :
    v.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω₀ := fun hr => by
  obtain ⟨π_l, vis, β, v_l, hl, hle, hsub⟩ := h hr
  exact ⟨π_l, vis, β, v_l, hl, (Env.extend_le_hctx Γ Ω).lftLe hle,
    hsub.mono (Env.extend_le_hctx Γ Ω)⟩

/-- Forgettability in `Γ ∪ {hidden(Ω), ∅}` gives it in `Env.hctx Γ Ω`. -/
theorem Forgettable.toHctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {Α : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ (Γ.extend Ω.hidden []) Α inside v) :
    Forgettable D Δ (Env.hctx Γ Ω) Α inside v :=
  Forgettable.mono (Env.extend_le_hctx Γ Ω) h
    (fun η _ hη => (Env.hctx_live_mem_iff Γ Ω η).mpr ((BC.LftCtx.extend_nil_live Γ Ω.hidden η).mp hη))

/-- The mutable borrows of a read value are linked in `Env.hctx Γ Ω` (`Env.hctx` form of
    `Env.WellFormedAndLive.mutBorrowLinkedH_of_envRead`; twin: the same, in `Env.hctx Γ Ω`). -/
theorem Env.WellFormedAndLive.mutBorrowLinked_of_envRead_hctx {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive D Δ Γ Ω) {π : Path} {v : Value}
    (hread : EnvRead Ω π v) :
    v.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω := by
  intro Q ℓ α_b₀ α_b τ_p_0 τ_p v_c hr
  exact h.mbToMlH (hread.append hr)

/-- The shared borrows of a read value are linked in `Env.hctx Γ Ω` (`Env.hctx` form of
    `Env.WellFormedAndLive.sharedBorrowLinkedH_of_envRead`; twin: the same, in `Env.hctx Γ Ω`). -/
theorem Env.WellFormedAndLive.sharedBorrowLinked_of_envRead_hctx {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive D Δ Γ Ω) {π : Path} {v : Value}
    (hread : EnvRead Ω π v) :
    v.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω := by
  intro Q ℓ α₀ τ₀ α τ hr
  exact h.sbToSlH (hread.append hr)

/-- A lifetime substitution whose tight image of `Γ ∪ {hidden(Ω), ∅}` is the extension of the
    image of `Γ` by the image hidden lifetimes maps `Env.hctx Γ Ω` into
    `Env.hctx (σ Γ) (σ Ω)`: compatibly, below its constraints, with the same live lifetimes and
    fewer frozen ones (twin: `Env.hctxSubst_of_compat`, `Proofs/FlipTwins.lean`, which needs only
    the compatibility part of the hypothesis). -/
theorem Env.hctx_subst_of_extend {σ : Lifetime → Lifetime} {Γ : LftCtx} {Ω : Env}
    [LftSubstCompat σ Γ]
    (hH : ∃ hc : LftSubstCompat σ (Γ.extend Ω.hidden []),
      @BC.LftCtx.substLifetimesTight σ (Γ.extend Ω.hidden []) hc =
        (BC.LftCtx.substLifetimesTight σ Γ).extend (Ω.substLifetimes σ).hidden [])
    (hnh : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live → c.longer ∉ Ω.hidden →
      σ c.longer ∉ (Ω.substLifetimes σ).hidden) :
    ∃ hc : LftSubstCompat σ (Env.hctx Γ Ω),
      BC.Ctx.Le (@BC.LftCtx.substLifetimesTight σ (Env.hctx Γ Ω) hc)
        (Env.hctx (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)) ∧
      (@BC.LftCtx.substLifetimesTight σ (Env.hctx Γ Ω) hc).frozen ⊆
        (Env.hctx (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)).frozen ∧
      (@BC.LftCtx.substLifetimesTight σ (Env.hctx Γ Ω) hc).live =
        (Env.hctx (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)).live := by
  obtain ⟨hc, -⟩ := hH
  exact Env.hctxSubst_of_compat hc hnh

/-- More frozen lifetimes in the context give more frozen lifetimes in `Env.hctx`
    (twin: `Env.hctx_frozen` with `Env.reach_mono`). -/
theorem Env.hctx_frozen_mono_left {Γ Γ' : LftCtx} {Ω : Env} (h : Γ.frozen ⊆ Γ'.frozen) :
    (Env.hctx Γ Ω).frozen ⊆ (Env.hctx Γ' Ω).frozen := by
  exact Env.hctx_frozen_mono h (Env.reach_mono h)


/-- The type-variable context stays well formed in `Γ^Ω`: `Γ^Ω` has more frozen lifetimes and
    the constraints of `Γ`, and the forgetting of a concretization, whose lifetimes are frozen in
    `Γ`, transfers by `BC.Forgettable.keep` with `F = Γ.frozen`. -/
theorem TyVarCtx.WellFormed.hctx_of {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hD : D.WellFormed) (h : TyVarCtx.WellFormed D Δ Γ) :
    TyVarCtx.WellFormed D Δ (Env.hctx Γ Ω) := by
  refine h.withLifetimes
    (fun ht => BC.Ty.AllFrozen.mono Finset.subset_union_left (h.frozen ht)) (fun hc => ?_)
  obtain ⟨τ, ht, hf⟩ := h.forget hc
  refine ⟨τ, ht, BorrowCheck.BC.Forgettable.keep (F := Γ.frozen) hD subset_rfl
    (fun c hc => ?_) (fun _ hx hn => absurd hx hn) (fun _ hβ => by simp at hβ)
    (fun a ha => (h.frozen ht).lifetimes_frozen a ha) (h.typesWf ht).toL (h.typesWf ht).closed hf⟩
  obtain ⟨hs, hl, hle⟩ := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
  exact BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr
    ⟨Finset.mem_union_left _ hs, Finset.mem_union_left _ hl,
      Env.lftLe_hctx_of_live hle _ rfl (Γ.frozenLive hs)⟩

/-- The type-variable context stays well formed in `Env.hctx Γ Ω`, whatever the hidden lifetimes
    (twin: `TyVarCtx.WellFormed.hctx_of`). -/
theorem TyVarCtx.WellFormed.hctx_of_any {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hD : D.WellFormed) (h : TyVarCtx.WellFormed D Δ Γ) :
    TyVarCtx.WellFormed D Δ (Env.hctx Γ Ω) := by
  exact TyVarCtx.WellFormed.hctx_of hD h

/-- The type-variable context stays well formed in `Env.hctx Γ Ω`, for well-formed declarations
    (twin: `TyVarCtx.WellFormed.hctx_of`). -/
theorem TyVarCtx.WellFormed.hctx_of_declsWf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hD : D.WellFormed) (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (h : TyVarCtx.WellFormed D Δ Γ) : TyVarCtx.WellFormed D Δ (Env.hctx Γ Ω) := by
  have _ := hX  -- C2: drop `hX` and use `TyVarCtx.WellFormed.hctx_of`
  exact TyVarCtx.WellFormed.hctx_of hD h

/-- An environment well formed and valid in `Γ` is so in its own `Env.hctx Γ Ω`. Body-independent:
    `Env.hctx_idem` and `TyVarCtx.WellFormed.hctx_of_declsWf`. -/
theorem Env.WellFormedAndLive.hctx_self {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (h : Env.WellFormedAndLive D Δ Γ Ω) (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) :
    Env.WellFormedAndLive D Δ (Env.hctx Γ Ω) Ω := by
  have hext : (Env.hctx Γ Ω).extend Ω.hidden [] = Env.hctx Γ Ω :=
    BC.LftCtx.extend_nil_of_live fun x hx => (Env.hctx_live_mem_iff Γ Ω x).mpr (.inr hx)
  refine { toWellFormed := h.toWellFormed.congr_hctx (Env.hctx_idem Γ Ω).symm
             (TyVarCtx.WellFormed.hctx_of_declsWf h.declsWf hX h.tyVarsWf),
           allLive := fun p hp => ?_ }
  have hl := h.allLive p hp
  rw [Value.AllValidLifetimes.hctx_iff, ← Value.AllValidLifetimes.hctx_iff] at hl
  rw [Value.AllValidLifetimes.hctx_iff, hext]
  exact hl

/-- The hidden lifetimes of a read value are live in `Env.hctx Γ Ω` (body-independent, from
    `Env.hctx_live_mem_iff`; twin: the same, from `Env.hctx_live_iff`). -/
theorem EnvRead.hiddenLive_hctx {Ω : Env} {π : Path} {v : Value} (h : EnvRead Ω π v)
    (Γ : LftCtx) : v.HiddenLive (Env.hctx Γ Ω) :=
  fun η hη => (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (h.hidden_subset η hη))

/-- A derivation of `Γ` from a lifetime that is not hidden is a derivation of `Env.hctx Γ Ω`
    (twin: `Env.lftLe_hctx_of_live` from a live lifetime; from a dead one, `deadLe`, since a
    lifetime dead in `Γ` and not hidden is dead in `Γ^Ω`). -/
theorem BC.LftLe.hctx_of_not_hidden {Γ : LftCtx} {Ω : Env} {a b : Option Lifetime}
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (h : BC.LftLe Γ a b)
    (ha : ∀ x, a = some x → x ∉ Ω.hidden) : BC.LftLe (Env.hctx Γ Ω) a b :=
  (Env.extend_le_hctx Γ Ω).lftLe (BC.LftLe.extend_nil hX h ha)

/-- `Γ^Ω` keeps the constraints of `Γ`. -/
theorem Env.constraints_subset_hctx (Γ : LftCtx) (Ω : Env) :
    ∀ c ∈ Γ.constraints, c ∈ (Env.hctx Γ Ω).constraints :=
  fun _ hc => Env.mem_hctx_constraints.mpr (.inl hc)


/-- The hidden lifetimes of a looked-up value are live in `Env.hctx Γ Ω` (body-independent). -/
theorem Env.hiddenLive_of_lookup_hctx {Ω : Env} {i : Nat} {w : Value}
    (hl : Ω.lookup i = some w) (Γ : LftCtx) : w.HiddenLive (Env.hctx Γ Ω) :=
  fun η hη => (Env.hctx_live_mem_iff Γ Ω η).mpr
    ((BC.LftCtx.extend_nil_live Γ Ω.hidden η).mp (Env.hiddenLive_of_lookup hl Γ η hη))

/-- **Lifting a BC subtyping from `Γ` to `Env.hctx Γ Ω`**, for types avoiding the hidden
    lifetimes. Body-independent: `Env.hctx Γ Ω` has the constraints of `Γ`
    (`Env.constraints_subset_hctx`) and adds only hidden names to its live set
    (`Env.hctx_live_mem_iff`), which the types avoid (`BC.Subtype.keep`). -/
theorem BC.Subtype.hctx_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {τ₀ τ₁ : BC.Ty} (hD : D.WellFormed)
    (h₀ : ∀ x ∈ Ω.hidden, x ∉ τ₀.lifetimes) (h₁ : ∀ x ∈ Ω.hidden, x ∉ τ₁.lifetimes)
    (hw₀ : τ₀.WellFormedL D Δ.toBC) (hc₀ : τ₀.Closed) (hc₁ : τ₁.Closed)
    (h : BorrowCheck.BC.Subtype D Δ.toBC Γ ∅ τ₀ τ₁) :
    BorrowCheck.BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ₀ τ₁ :=
  BorrowCheck.BC.Subtype.keep (F := Γ.live ∪ (τ₀.lifetimes ∪ τ₁.lifetimes)) hD
    Finset.subset_union_left
    (Env.constraints_subset_hctx Γ Ω)
    (fun x hx hn hl => by
      rcases (Env.hctx_live_mem_iff Γ Ω x).1 hl with h | h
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

/-- **Lifting a BC shared subtyping from `Γ` to `Env.hctx Γ Ω`**, for types avoiding the hidden
    lifetimes (body-independent, as `BC.Subtype.hctx_hidden`). -/
theorem BC.SharedSubtype.hctx_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {τ₀ τ₁ : BC.Ty} (hD : D.WellFormed)
    (h₀ : ∀ x ∈ Ω.hidden, x ∉ τ₀.lifetimes) (h₁ : ∀ x ∈ Ω.hidden, x ∉ τ₁.lifetimes)
    (hw₀ : τ₀.WellFormedL D Δ.toBC) (hc₀ : τ₀.Closed) (hc₁ : τ₁.Closed)
    (h : BorrowCheck.BC.SharedSubtype D Δ.toBC Γ τ₀ τ₁) :
    BorrowCheck.BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ₀ τ₁ :=
  BorrowCheck.BC.SharedSubtype.keep (F := Γ.live ∪ (τ₀.lifetimes ∪ τ₁.lifetimes)) hD
    Finset.subset_union_left
    (Env.constraints_subset_hctx Γ Ω)
    (fun x hx hn hl => by
      rcases (Env.hctx_live_mem_iff Γ Ω x).1 hl with h | h
      · exact hn h
      · rcases Finset.mem_union.mp hx with h' | h'
        · exact hn h'
        · rcases Finset.mem_union.mp h' with h'' | h''
          · exact h₀ x h h''
          · exact h₁ x h h'')
    (fun _ hx => Finset.mem_union_right _ (Finset.mem_union_left _ hx))
    (fun _ hx => Finset.mem_union_right _ (Finset.mem_union_right _ hx))
    hw₀ hc₀ hc₁ h

/-- **Lifting a BC forgettability from `Γ` to `Env.hctx Γ Ω`**, for a type avoiding the hidden
    lifetimes (body-independent, as `BC.Subtype.hctx_hidden`; the `Env.hctx` form of
    `BC.Forgettable.extend_nil_of_not_mem`). -/
theorem BC.Forgettable.hctx_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {inside : Bool} {τ : BC.Ty} (hD : D.WellFormed)
    (hτ : ∀ x ∈ Ω.hidden, x ∉ τ.lifetimes) (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed)
    (h : BorrowCheck.BC.Forgettable D Δ.toBC Γ ∅ inside τ) :
    BorrowCheck.BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ inside τ :=
  BorrowCheck.BC.Forgettable.keep (F := Γ.live ∪ τ.lifetimes) hD
    Finset.subset_union_left
    (Env.constraints_subset_hctx Γ Ω)
    (fun x hx hn hl => by
      rcases (Env.hctx_live_mem_iff Γ Ω x).1 hl with h | h
      · exact hn h
      · rcases Finset.mem_union.mp hx with h' | h'
        · exact hn h'
        · exact hτ x h h')
    (fun _ hβ => by simp at hβ)
    Finset.subset_union_right hw hc h

/-- A lifetime live in `Γ` is live in `Env.hctx Γ Ω` (body-independent). -/
theorem BC.LftLive.hctx {Γ : LftCtx} {Ω : Env} {a : Lifetime} (h : BC.LftLive Γ a) :
    BC.LftLive (Env.hctx Γ Ω) a :=
  (Env.hctx_live_mem_iff Γ Ω a).mpr (.inl h)

/-- A BC type valid in `Γ` is valid in `Env.hctx Γ Ω` (body-independent). -/
theorem BC.Ty.ValidLifetimes.hctx {Γ : LftCtx} {Ω : Env} {τ : BC.Ty}
    (h : τ.ValidLifetimes Γ) : τ.ValidLifetimes (Env.hctx Γ Ω) :=
  BC.Ty.ValidLifetimes.monoLive (fun _ ha => BC.LftLive.hctx ha) h

/-- Pushing values without hidden lifetimes keeps `Env.hctx` (from
    `Env.hctx_consAnon_of_hidden_nil`; body-independent). -/
theorem Env.hctx_consAnonList_of_hidden_nil {Γ : LftCtx} {Ω : Env} :
    ∀ {vs : List Value}, (∀ v ∈ vs, v.hidden = []) →
      Env.hctx Γ (Env.consAnonList vs Ω) = Env.hctx Γ Ω
  | [], _ => rfl
  | v :: vs, h => by
      show Env.hctx Γ (Env.consAnon v (Env.consAnonList vs Ω)) = _
      rw [Env.hctx_consAnon_of_hidden_nil (h v List.mem_cons_self),
        Env.hctx_consAnonList_of_hidden_nil (fun w hw => h w (List.mem_cons_of_mem _ hw))]

/-- **Twin of `BC.LftLe.hctx_reflect`** (true under `Γ^Ω`): between a lifetime live in `Γ` and
    one not hidden, `Γ^Ω` orders as `Γ` does — an anchor constraint ends at a hidden lifetime, from
    which only hidden lifetimes are reached (`Env.hctx_lftLe_reflect`). -/
theorem BC.LftLe.hctx_reflect {Γ : LftCtx} {Ω : Env} {a : Lifetime} {b : Option Lifetime}
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω)
    (h : BC.LftLe (Env.hctx Γ Ω) (some a) b)
    (ha : a ∈ Γ.live) (hb : ∀ y, b = some y → y ∉ Ω.hidden) : BC.LftLe Γ (some a) b :=
  (Env.hctx_lftLe_reflect hX hup h a rfl ha).resolve_left fun ⟨y, hy, hym⟩ => hb y hy hym


/-- A lifetime not live in `Γ`, in no anchor pair of `Ω`, and in no upward hidden constraint of
    `Ω` is unconstrained in `Γ^Ω`. -/
theorem Env.hctx_unconstrained_of_anchorFree {Γ : LftCtx} {Ω : Env} {g : Lifetime}
    (hg : g ∉ Γ.live) (hfree : ∀ p ∈ Ω.anchors, p.1 ≠ g ∧ p.2 ≠ g)
    (hupfree : ∀ c ∈ Ω.upConstraints, c.shorter ≠ g ∧ c.longer ≠ g) :
    (Env.hctx Γ Ω).Unconstrained g := by
  classical
  intro c hc
  rcases Env.mem_hctx_constraints.mp hc with hc | ⟨ha, -⟩ | ⟨hcu, -⟩
  · exact ⟨fun h => hg (h ▸ (Γ.liveValid c hc).1), fun h => hg (h ▸ (Γ.liveValid c hc).2)⟩
  · exact hfree (c.shorter, c.longer) ha
  · exact hupfree c hcu



/-- The lifetimes below a stored-unconstrained `γ` are `γ` and the dead ones (only the
    constraints into `γ` matter). -/
theorem BC.LftLe.eq_or_dead_of_le_noIn {Γ : BC.LftCtx} {γ : Lifetime}
    (hc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ≠ γ) :
    ∀ {a b : Option Lifetime}, BC.LftLe Γ a b → b = some γ → a = some γ ∨ BC.LftDead Γ a := by
  intro a b h
  induction h with
  | refl h => intro hb; exact .inl (h.trans hb)
  | @assum x y hxy =>
      intro hb
      cases hb
      by_cases hne : x = γ
      · exact .inl (by rw [hne])
      · exact (hc _ hxy (fun h => hne h) rfl).elim
  | trans h₁ _ ih₁ ih₂ =>
      intro hb
      rcases ih₂ hb with hm | hm
      · exact ih₁ hm
      · exact .inr (hm.leDead h₁)
  | deadLe hd => intro _; exact .inr hd

/-- **Lower isolation of a visible, stored-unconstrained lifetime** in `Γ^Ω`: an anchor pair
    ends at a hidden lifetime (`Env.mem_hidden_of_mem_anchors`), so none ends at a visible `γ`. -/
theorem Env.hctx_lftLe_into_visible_unconstrained {Γ : BC.LftCtx} {Ω : Env} {γ : Lifetime}
    (hγ : γ ∉ Ω.hidden) (hc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ≠ γ)
    (hup : ∀ c ∈ Ω.upConstraints, c.longer ≠ γ)
    {a : Option Lifetime} (h : BC.LftLe (Env.hctx Γ Ω) a (some γ)) :
    a = some γ ∨ BC.LftDead (Env.hctx Γ Ω) a :=
  BC.LftLe.eq_or_dead_of_le_noIn (fun c hc' hne => by
    rcases Env.mem_hctx_constraints.mp hc' with h | ⟨hp, -⟩ | ⟨hcu, -⟩
    · exact hc c h hne
    · exact fun he => hγ (he ▸ Env.mem_hidden_of_mem_anchors hp)
    · exact hup c hcu) h rfl


/-- BC subtyping survives new hidden lifetimes `X` that the types avoid, when the anchor pairs
    and upward hidden constraints only grow, in `Γ^Ω` (`Subtype.keep`): the constraints only grow
    and the new live lifetimes are in `X`. -/
theorem BC.Subtype.hctx_of_hidden_add {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {X : List Lifetime} {τ₀ τ₁ : BC.Ty} (hD : D.WellFormed)
    (hh : ∀ x, x ∈ Ω'.hidden ↔ x ∈ Ω.hidden ∨ x ∈ X) (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors)
    (hu : Ω.upConstraints ⊆ Ω'.upConstraints)
    (hup_nh : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live → c.longer ∉ X)
    (h₀ : ∀ x ∈ X, x ∉ τ₀.lifetimes) (h₁ : ∀ x ∈ X, x ∉ τ₁.lifetimes)
    (hw₀ : τ₀.WellFormedL D Δ.toBC) (hc₀ : τ₀.Closed) (hc₁ : τ₁.Closed)
    (h : BorrowCheck.BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ₀ τ₁) :
    BorrowCheck.BC.Subtype D Δ.toBC (Env.hctx Γ Ω') ∅ τ₀ τ₁ :=
  BorrowCheck.BC.Subtype.keep (F := (Env.hctx Γ Ω).live ∪ (τ₀.lifetimes ∪ τ₁.lifetimes)) hD
    Finset.subset_union_left
    (fun c hc => by
      rcases Env.mem_hctx_constraints.mp hc with h | ⟨hp, hs⟩ | ⟨hcu, hsh, hll, hnh⟩
      · exact Env.mem_hctx_constraints.mpr (.inl h)
      · exact Env.mem_hctx_constraints.mpr
          (.inr (.inl ⟨ha _ hp, hs.imp_right fun h => (hh _).mpr (.inl h)⟩))
      · refine Env.mem_hctx_constraints.mpr (.inr (.inr ⟨hu hcu, (hh _).mpr (.inl hsh), hll, ?_⟩))
        intro hmem
        rcases (hh _).mp hmem with hmem | hmem
        · exact hnh hmem
        · exact hup_nh c hcu hll hmem)
    (fun x hx hn hl => by
      rcases (BC.LftCtx.extend_nil_live Γ Ω'.hidden x).1 ((Env.hctx_live_iff Γ Ω' x).1 hl) with
        h | h
      · exact hn ((Env.hctx_live_iff Γ Ω x).2 ((BC.LftCtx.extend_nil_live Γ Ω.hidden x).2 (.inl h)))
      · rcases (hh x).mp h with h | h
        · exact hn ((Env.hctx_live_iff Γ Ω x).2 ((BC.LftCtx.extend_nil_live Γ Ω.hidden x).2 (.inr h)))
        · rcases Finset.mem_union.mp hx with h' | h'
          · exact hn h'
          · rcases Finset.mem_union.mp h' with h'' | h''
            · exact h₀ x h h''
            · exact h₁ x h h'')
    (fun _ hβ => by simp at hβ)
    (fun _ hx => Finset.mem_union_right _ (Finset.mem_union_left _ hx))
    (fun _ hx => Finset.mem_union_right _ (Finset.mem_union_right _ hx))
    hw₀ hc₀ hc₁ h


end BorrowCheck.LLBCA

end
