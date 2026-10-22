/-
  BorrowCheck.BC.Proofs.FnPtrOpen — F-open: inversion of (shared) subtyping between
  function-pointer types, through `Subtype-Trans` and the loan / `⊥` detours.

  A derivation of `fn<n>(τ⃗) → τ where C ≤ fn<n>(τ⃗') → τ' where C'` may go
  through arbitrary intermediate types (`Subtype-Trans`), and in particular
  through loans and `⊥` (`Subtype-MutableLoan-Right`, then
  `Subtype-MutableLoan-Dead-Left`, …). F-open (`Subtype.fnPtr_open`,
  `SharedSubtype.fnPtr_open`) recovers the premises of a *single*
  `Subtype-FnPtr` step, at *every* choice of fresh opening lifetimes `β⃗`.

  Ingredients:
  * `LftCtx.extend_ctxLe_of_satisfies`: opening a binder is monotone under entailed
    constraints (`Γ ∪ {β⃗, C₁}` is weakened by `Γ ∪ {β⃗, C₂}` when the latter
    satisfies `C₁`); this is what composes two `Subtype-FnPtr` steps
    (`FnPremAt.trans`);
  * `FnPremAt.rechoose`: the premises at one fresh choice of `β⃗` hold at any other
    fresh choice (renaming along a permutation);
  * `Value.fnPeel`: the loans and `⊥` that a derivation from a function pointer
    (or a shared borrow) may go through, peeled off; `Subtype.fnPeel_transport`
    shows that every rule preserves a peeled invariant.

  The same transport also inverts `Subtype-SharedBorrow` through `Subtype-Trans`
  (`Subtype.shrBorrow_open`).
-/
module

public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.Binders
public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.Proofs.OpenClose
public import BorrowCheck.BC.Proofs.ReplaceDeadSubst

@[expose] public section

namespace BorrowCheck.BC

/-! ### Opening a binder is monotone under entailed constraints -/

open Classical in
/-- Killing lifetimes that are dead in a weakening keeps it a weakening. -/
theorem Ctx.Le.killSet_of_dead {P Γ : LftCtx} {K : Finset Lifetime} (h : Ctx.Le P Γ)
    (hK : ∀ γ ∈ K, LftDead Γ (some γ)) : Ctx.Le (P.killSet K) Γ := by
  refine ⟨fun c hc => h.1 c (Finset.mem_filter.mp hc).1, ?_⟩
  intro x hx
  by_cases hl : LftLive P x
  · have hk : ∃ α ∈ K, LftLe P (some x) (some α) := by
      by_contra hn
      exact hx (Finset.mem_filter.mpr ⟨hl, hn⟩)
    obtain ⟨α, hα, hle⟩ := hk
    exact LftDead.leDead (hK α hα) (h.lftLe hle)
  · exact h.2 x hl

open Classical in
/-- **Opening a binder is monotone under entailed constraints.** If the context
    opened with the constraints `C₂` satisfies `C₁`, it weakens the context
    opened (at the same lifetimes) with `C₁`. -/
theorem LftCtx.extend_ctxLe_of_satisfies (Γ : LftCtx) (βs : List Lifetime)
    {C₁ C₂ : List LftOptConstraint} (hsat : (Γ.extend βs C₂).SatisfiesList C₁) :
    Ctx.Le (Γ.extend βs C₁) (Γ.extend βs C₂) := by
  have hpre : Ctx.Le (Γ.extendPre βs C₁) (Γ.extend βs C₂) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v⟩ hc
      rcases LftCtx.mem_extendPre_constraints hc with hc | ⟨⟨c, hcC, hs, hl⟩, -⟩
      · have hc₂ : (⟨u, v⟩ : LftConstraint) ∈ (Γ.extendPre βs C₂).constraints := by
          simp only [LftCtx.extendPre, Finset.mem_union]
          exact Or.inl hc
        rw [LftCtx.extend_eq_killSet]
        exact (Ctx.Le.killSet_self _ _).lftLe (LftLe.assum hc₂)
      · have := hsat c hcC
        rw [hs, hl] at this
        exact this
    · intro x hx
      refine LftDead.mem ?_
      intro hx₂
      rw [LftCtx.extend_eq_killSet] at hx₂
      have hx₂' := (Finset.mem_filter.mp hx₂).1
      rw [LftCtx.mem_extendPre_live] at hx₂'
      exact hx (LftCtx.mem_extendPre_live.mpr hx₂')
  rw [LftCtx.extend_eq_killSet Γ βs C₁]
  refine hpre.killSet_of_dead ?_
  intro γ hγ
  obtain ⟨-, c, hcC, hs, hd⟩ := LftCtx.mem_extendKilled.mp hγ
  have hle := hsat c hcC
  rw [hs] at hle
  exact LftDead.leDead (hpre.lftDead hd) hle

/-! ### The premises of a function-pointer step -/

section FnPrem
variable (R : LftCtx → Value → Value → Prop)

/-- The premises of `Subtype-FnPtr` (`R = Subtype ∅`) or of `SharedSubtype-FnPtr`
    (`R = SharedSubtype`) for `fn<n>(τ⃗) → τ where C ≤ fn<n'>(τ⃗') → τ' where C'`, at the
    opening lifetimes `β⃗` of the target and the fresh `δ` of the premise context
    `Γ''' = (Γ ∪ {β⃗, open(β⃗, C')}).freshBelow δ`: the bound lifetimes of the source are
    instantiated with some lifetimes `ι⃗` live in `Γ'''`. -/
def FnPremAt (Γ : LftCtx) (n : Nat) (βs : List Lifetime) (δ : Lifetime)
    (C : List LftVarConstraint) (τs : List Value) (τ : Value)
    (C' : List LftVarConstraint) (τs' : List Value) (τ' : Value) : Prop :=
  ∃ hlen : τs.length = τs'.length,
    LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C') ∧
    ∃ ιs : List Lifetime, ιs.length = n ∧
      (∀ ι ∈ ιs, LftLive ((Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ)
        ι) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some) C) ∧
      ((Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ).SatisfiesList
        (LftVarConstraint.openFree (ιs.map some) C) ∧
      (∀ k (hk : k < τs.length),
        R ((Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ)
          ((τs'[k]'(hlen ▸ hk)).openBody (βs.map some)) (τs[k].openBody (ιs.map some))) ∧
      R ((Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ)
        (τ.openBody (ιs.map some)) (τ'.openBody (βs.map some))

/-- The closure properties of the comparison of the components that the
    function-pointer steps need. -/
structure FnRelOps : Prop where
  mono : ∀ {Γ Γ' : LftCtx} {a b : Value}, Ctx.Le Γ Γ' → R Γ a b → R Γ' a b
  trans : ∀ {Γ : LftCtx} {a b c : Value}, R Γ a b → R Γ b c → R Γ a c
  rename : ∀ {Γ : LftCtx} {a b : Value} (ρ : Equiv.Perm Lifetime), R Γ a b →
    R (Γ.substLifetimes ρ) (a.substLifetimes ρ) (b.substLifetimes ρ)
  collapse : ∀ {Γ Ξ' : LftCtx} {σ : Lifetime → Lifetime} {a b : Value},
    LftMorph (Option.map σ) Γ Ξ' → R Γ a b → R Ξ' (a.substLifetimes σ) (b.substLifetimes σ)

variable {R}

/-- The premises transfer along any permutation of the lifetimes. -/
theorem FnPremAt.substLifetimes (hR : FnRelOps R) {Γ : LftCtx} {n : Nat} {βs : List Lifetime}
    {δ : Lifetime} {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    (ρ : Equiv.Perm Lifetime) (h : FnPremAt R Γ n βs δ C τs τ C' τs' τ') :
    FnPremAt R (Γ.substLifetimes ρ) n (βs.map ρ) (ρ δ) (LftVarConstraint.substLifetimes ρ C)
      (τs.map (Value.substLifetimes ρ)) (τ.substLifetimes ρ)
      (LftVarConstraint.substLifetimes ρ C') (τs'.map (Value.substLifetimes ρ))
      (τ'.substLifetimes ρ) := by
  obtain ⟨hlen, hcl', ιs, hιlen, hlive, hcl, hsat, hargs, hret⟩ := h
  have hext : ((Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow
      δ).substLifetimes ρ =
      ((Γ.substLifetimes ρ).extend (βs.map ρ) (LftVarConstraint.openFree ((βs.map ρ).map some)
        (LftVarConstraint.substLifetimes ρ C'))).freshBelow (ρ δ) := by
    rw [LftCtx.freshBelow_substLifetimesR, LftCtx.extend_substLifetimes,
      LftVarConstraint.substLifetimes_openFree]
  have hclosed : ∀ (l : List Lifetime) (C₀ : List LftVarConstraint),
      LftVarConstraint.Closed (LftVarConstraint.openBody (l.map some) C₀) →
      LftVarConstraint.Closed (LftVarConstraint.openBody ((l.map ρ).map some)
        (LftVarConstraint.substLifetimes ρ C₀)) := by
    intro l C₀ h
    rw [← LftVarConstraint.closed_substLifetimes_iff (f := ρ),
      LftVarConstraint.substLifetimes_openBody] at h
    exact h
  refine ⟨by simp [hlen], hclosed βs C' hcl', ιs.map ρ, by simp [hιlen], ?_, hclosed ιs C hcl,
    ?_, ?_, ?_⟩
  · intro ι hι
    obtain ⟨ι₀, hι₀, rfl⟩ := List.mem_map.mp hι
    rw [← hext]
    exact (LftLive.substLifetimes_iff ρ).mpr (hlive ι₀ hι₀)
  · intro c hc
    rw [← LftVarConstraint.substLifetimes_openFree] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp hc
    rw [← hext]
    exact LftLe.substLifetimes ρ (hsat c₀ hc₀)
  · intro k hk
    have hk' : k < τs.length := by simpa using hk
    have h := hR.rename ρ (hargs k hk')
    rw [hext, Value.substLifetimes_openBody, Value.substLifetimes_openBody] at h
    simp only [List.getElem_map]
    exact h
  · have h := hR.rename ρ hret
    rw [hext, Value.substLifetimes_openBody, Value.substLifetimes_openBody] at h
    exact h

/-- The premises transfer along a permutation fixing the context and both
    function pointers (it only moves the opening lifetimes, `δ` and `ι⃗`). -/
theorem FnPremAt.rename (hR : FnRelOps R) {Γ : LftCtx} {n n' : Nat} {βs : List Lifetime}
    {δ : Lifetime} {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    (ρ : Equiv.Perm Lifetime) (hΓ : ∀ x ∈ Γ.lifetimes, ρ x = x)
    (h₀ : ∀ x ∈ (Value.fnPtr n C τs τ).allLifetimes, ρ x = x)
    (h₁ : ∀ x ∈ (Value.fnPtr n' C' τs' τ').allLifetimes, ρ x = x)
    (h : FnPremAt R Γ n βs δ C τs τ C' τs' τ') :
    FnPremAt R Γ n (βs.map ρ) (ρ δ) C τs τ C' τs' τ' := by
  obtain ⟨hC₀, hτs₀, hτ₀⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs)
    (τ := τ)
  obtain ⟨hC₁, hτs₁, hτ₁⟩ := Value.allLifetimes_fnPtr_components (n := n') (C := C')
    (τs := τs') (τ := τ')
  have hlist : ∀ l : List Value, (∀ v ∈ l, ∀ x ∈ v.allLifetimes, ρ x = x) →
      l.map (Value.substLifetimes ρ) = l := fun l hl => by
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun v hv => Value.substLifetimes_eq_self (hl v hv)
  have h' := h.substLifetimes hR ρ
  rwa [LftCtx.substLifetimes_eq_self ρ hΓ,
    LftVarConstraint.substLifetimes_eq_self (fun x hx => h₀ x (hC₀ x hx)),
    LftVarConstraint.substLifetimes_eq_self (fun x hx => h₁ x (hC₁ x hx)),
    hlist τs (fun v hv x hx => h₀ x (hτs₀ v hv x hx)),
    hlist τs' (fun v hv x hx => h₁ x (hτs₁ v hv x hx)),
    Value.substLifetimes_eq_self (fun x hx => h₀ x (hτ₀ x hx)),
    Value.substLifetimes_eq_self (fun x hx => h₁ x (hτ₁ x hx))] at h'

/-- **Re-choosing the opening lifetimes and `δ`.** The premises at one fresh choice
    hold at any other fresh choice. -/
theorem FnPremAt.rechoose (hR : FnRelOps R) {Γ : LftCtx} {n n' : Nat}
    {βs βs' : List Lifetime} {δ δ' : Lifetime} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value} {X : Finset Lifetime}
    (hX : Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n' C' τs' τ').allLifetimes ⊆ X)
    (hβ : Fresh (n' + 1) (δ :: βs) X) (hβ' : Fresh (n' + 1) (δ' :: βs') X)
    (h : FnPremAt R Γ n βs δ C τs τ C' τs' τ') : FnPremAt R Γ n βs' δ' C τs τ C' τs' τ' := by
  obtain ⟨ρ, hmap, hfix⟩ := hβ.exists_perm hβ'
  simp only [List.map_cons, List.cons.injEq] at hmap
  obtain ⟨hδ, hmap⟩ := hmap
  have h' := h.rename hR (n' := n') ρ (fun x hx => hfix x (hX (by simp [hx])))
    (fun x hx => hfix x (hX (by simp [hx]))) (fun x hx => hfix x (hX (by simp [hx])))
  rwa [hmap, hδ] at h'

/-- The fresh `δ` of a function-pointer premise avoids `Γ' = Γ.freshBelow γ` and the
    opening lifetimes: the opened premise context kills nothing. -/
theorem fnPrem_δ_fresh {Γ : LftCtx} {γ δ : Lifetime} {βs : List Lifetime}
    {C₀ : List LftVarConstraint}
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
      (LftVarConstraint.mapFree (Γ.substDead γ) C₀)))
    (hδ : δ ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
      (LftVarConstraint.mapFree (Γ.substDead γ) C₀))).lifetimes) :
    δ ∉ (Γ.freshBelow γ).lifetimes ∧ δ ∉ βs := by
  have hl : ∀ x, x ∈ (Γ.freshBelow γ).live ∨ x ∈ βs →
      x ∈ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₀))).lifetimes := fun x hx => by
    have := LftCtx.mem_extend_replaced_live hcl hx
    simp only [LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl (Or.inl this)
  exact ⟨fun hm => hδ (hl δ (Or.inl (LftCtx.mem_live_of_mem_lifetimes hm))),
    fun hm => hδ (hl δ (Or.inr hm))⟩

/-- The lifetimes of a replaced type are those of the type and of `Γ.freshBelow γ`. -/
theorem Value.allLifetimes_replaced_subset {Γ : LftCtx} {γ : Lifetime} {v w : Value}
    (hv : v.mapOptLifetimes (Γ.substDead γ) = w) :
    w.allLifetimes ⊆ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes := by
  rw [← hv]
  intro x hx
  rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ γ v hx) with rfl | hx
  · exact Finset.mem_union_left _ (LftCtx.mem_lifetimes_freshBelow Γ x)
  · exact Finset.mem_union_right _ hx

/-- A fresh lifetime. -/
theorem Lifetime.exists_fresh (X : Finset Lifetime) : ∃ γ, γ ∉ X :=
  Infinite.exists_notMem_finset X

/-- **Composition of two function-pointer steps.** The first step, opened at `β⃗₁` and
    `δ₁` fresh for everything, is collapsed into the premise context of the second step
    along `{β⃗₁ ↦ ι⃗₂, δ₁ ↦ δ₂}`, the lifetimes `δ₂`, `β⃗₂` (unknown to the first step) being
    sent to a fresh dead lifetime; the instantiations compose. The second premise
    context must kill no lifetime of `Γ`. -/
theorem FnPremAt.trans (hR : FnRelOps R) {Γ : LftCtx} {n n₁ : Nat} {βs₁ βs₂ : List Lifetime}
    {δ₁ δ₂ : Lifetime} {C C' C'' : List LftVarConstraint} {τs τs' τs'' : List Value}
    {τ τ' τ'' : Value}
    (hY₂ : ∀ x, x = δ₂ ∨ x ∈ βs₂ → x ∉ Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n₁ C' τs' τ').allLifetimes)
    (hβ₁ : Fresh n₁ βs₁ (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n₁ C' τs' τ').allLifetimes ∪ (δ₂ :: βs₂).toFinset))
    (hδ₁ : δ₁ ∉ Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n₁ C' τs' τ').allLifetimes ∪ (δ₂ :: βs₂).toFinset ∪ βs₁.toFinset)
    (hnk₂ : ∀ x ∈ Γ.live,
      x ∈ (Γ.extend βs₂ (LftVarConstraint.openFree (βs₂.map some) C'')).live)
    (h₁ : FnPremAt R Γ n βs₁ δ₁ C τs τ C' τs' τ')
    (h₂ : FnPremAt R Γ n₁ βs₂ δ₂ C' τs' τ' C'' τs'' τ'') :
    FnPremAt R Γ n βs₂ δ₂ C τs τ C'' τs'' τ'' := by
  obtain ⟨hlen₁, -, ιs₁, hιlen₁, hlive₁, hcl₁, hsat₁, hargs₁, hret₁⟩ := h₁
  obtain ⟨hlen₂, hcl₂', ιs₂, hιlen₂, hlive₂, -, hsat₂, hargs₂, hret₂⟩ := h₂
  set Y := Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
    (Value.fnPtr n₁ C' τs' τ').allLifetimes with hY
  set E₂ := LftVarConstraint.openFree (βs₂.map some) C'' with hE₂
  set Γ₂ := (Γ.extend βs₂ E₂).freshBelow δ₂ with hΓ₂
  have hlv : ∀ (Θ : LftCtx) x, x ∈ Θ.live → x ∈ Θ.lifetimes := fun Θ x hx => by
    simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hx)
  have hΓY : ∀ x ∈ Γ.lifetimes, x ∈ Y := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  -- a fresh lifetime, dead in `Γ₂`
  obtain ⟨z, hz⟩ := Lifetime.exists_fresh (Y ∪ (δ₂ :: βs₂).toFinset ∪ βs₁.toFinset ∪ {δ₁} ∪
    ιs₂.toFinset ∪ Γ₂.lifetimes)
  simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at hz
  obtain ⟨⟨⟨⟨⟨hzY, hz₂⟩, hzβ₁⟩, -⟩, hzι⟩, hzΓ₂⟩ := hz
  have hβ₁Y : ∀ x ∈ βs₁, x ∉ Y ∧ ¬ (x = δ₂ ∨ x ∈ βs₂) := fun x hx => by
    have := hβ₁.not_mem hx
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, not_or] at this
    exact ⟨this.1, by tauto⟩
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, not_or] at hδ₁
  obtain ⟨⟨hδ₁Y, hδ₁δ₂, hδ₁β₂⟩, hδ₁β₁⟩ := hδ₁
  have hδ₁Y' : δ₁ ∉ Y := hδ₁Y
  set σ : Lifetime → Lifetime := fun x =>
    if x ∈ βs₁ then Lifetime.instList βs₁ ιs₂ x else if x = δ₂ ∨ x ∈ βs₂ then z else x
    with hσ
  have hσfix : ∀ x, x ∉ βs₁ → ¬ (x = δ₂ ∨ x ∈ βs₂) → σ x = x := fun x h1 h2 => by
    simp only [hσ, if_neg h1, if_neg h2]
  have hσβ : ∀ x ∈ βs₁, σ x = Lifetime.instList βs₁ ιs₂ x := fun x hx => by
    simp only [hσ, if_pos hx]
  have hσ₂ : ∀ x, x = δ₂ ∨ x ∈ βs₂ → σ x = z := fun x hx => by
    have : x ∉ βs₁ := fun hm => (hβ₁Y x hm).2 hx
    simp only [hσ, if_neg this, if_pos hx]
  have hσY : ∀ x ∈ Y, σ x = x := fun x hx =>
    hσfix x (fun hm => (hβ₁Y x hm).1 hx) (fun h2 => hY₂ x h2 hx)
  have hlenβ₁ : βs₁.length = ιs₂.length := by rw [hβ₁.1, hιlen₂]
  have hσmap : βs₁.map σ = ιs₂ := by
    rw [List.map_congr_left hσβ]
    exact Lifetime.instList_map hβ₁.2.1 hlenβ₁
  have hσι : ∀ x ∈ βs₁, σ x ∈ ιs₂ := fun x hx => by
    rw [hσβ x hx]; exact Lifetime.instList_mem hlenβ₁ hx
  -- the live lifetimes of `Γ₂`
  have hΓlive : ∀ x ∈ Γ.live, x ∈ Γ₂.live := fun x hx => Finset.mem_insert_of_mem (hnk₂ x hx)
  have hΓ₂live : ∀ x ∈ Γ₂.live, x = δ₂ ∨ x ∈ Γ.live ∨ x ∈ βs₂ := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (LftCtx.mem_extend_live hx)
  have hσlive : ∀ l ∈ (Γ.extend βs₁ (LftVarConstraint.openFree (βs₁.map some) C')).live,
      σ l ∈ Γ₂.live := by
    intro l hl
    rcases LftCtx.mem_extend_live hl with hl | hl
    · rw [hσY l (hΓY l (hlv Γ l hl))]; exact hΓlive l hl
    · exact hlive₂ _ (hσι l hl)
  -- the morphism out of the opened context of the first step
  have hm₀ : LftMorph (Option.map σ)
      (Γ.extend βs₁ (LftVarConstraint.openFree (βs₁.map some) C')) Γ₂ := by
    refine LftMorph.extend_inst ?_ ?_ rfl ?_ ?_
    · intro k hk
      have hu := (Γ.liveValid k hk).1
      have hv := (Γ.liveValid k hk).2
      rw [Option.map_some, Option.map_some, hσY _ (hΓY _ (hlv Γ _ hu)),
        hσY _ (hΓY _ (hlv Γ _ hv))]
      have hk' : k ∈ (Γ.extendPre βs₂ E₂).constraints := by
        simp only [LftCtx.extendPre, Finset.mem_union]; exact Or.inl hk
      have hle : LftLe (Γ.extend βs₂ E₂) (some k.shorter) (some k.longer) := by
        have hP : Ctx.Le (Γ.extendPre βs₂ E₂) (Γ.extend βs₂ E₂) := by
          rw [LftCtx.extend_eq_killSet]; exact Ctx.Le.killSet_self _ _
        exact hP.lftLe (.assum hk')
      have h2 := LftMorph.lftLe_substDead (Ξ' := Γ.extend βs₂ E₂) (γ := δ₂)
        (subset_refl _) hle
      have hnd : ∀ x ∈ Γ.live, ¬ LftDead (Γ.extend βs₂ E₂) (some x) := fun x hx hd =>
        LftDead.some_iff.mp hd (hnk₂ x hx)
      rwa [LftCtx.substDead_of_not_dead (hnd _ hu), LftCtx.substDead_of_not_dead (hnd _ hv)]
        at h2
    · intro x hxΓ hxβ
      rw [Option.map_some]
      by_cases hx2 : x = δ₂ ∨ x ∈ βs₂
      · rw [hσ₂ x hx2]
        exact .mem (fun hm => hzΓ₂ (hlv _ _ hm))
      · rw [hσfix x hxβ hx2]
        refine .mem (fun hm => ?_)
        rcases hΓ₂live x hm with h | h | h
        · exact hx2 (Or.inl h)
        · exact hxΓ h
        · exact hx2 (Or.inr h)
    · refine ⟨βs₁.toFinset ∪ βs₂.toFinset ∪ {δ₂, z} ∪ ιs₂.toFinset, fun x hx => ?_⟩
      simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hx
      obtain ⟨⟨⟨hxβ₁, hxβ₂⟩, hxδ₂, hxz⟩, hxι⟩ := hx
      have hx2 : ¬ (x = δ₂ ∨ x ∈ βs₂) := by tauto
      refine ⟨by rw [Option.map_some, hσfix x hxβ₁ hx2], fun a ha => ?_⟩
      rcases a with _ | a
      · simp at ha
      · simp only [Option.map_some, Option.some.injEq] at ha
        by_cases haβ : a ∈ βs₁
        · exact absurd (ha ▸ hσι a haβ) hxι
        · by_cases ha2 : a = δ₂ ∨ a ∈ βs₂
          · rw [hσ₂ a ha2] at ha; exact absurd ha.symm hxz
          · rw [hσfix a haβ ha2] at ha; rw [ha]
    · have hC' : ∀ x ∈ LftVarConstraint.lifetimes C', σ x = x := fun x hx =>
        hσY x (Finset.mem_union_right _
          ((Value.allLifetimes_fnPtr_components (n := n₁) (C := C') (τs := τs')
            (τ := τ')).1 x hx))
      have heq : (LftVarConstraint.openFree (βs₁.map some) C').map
          (LftMorph.optMap (Option.map σ)) = LftVarConstraint.openFree (ιs₂.map some) C' := by
        have := LftVarConstraint.substLifetimes_openFree σ βs₁ C'
        rw [hσmap, LftVarConstraint.substLifetimes_eq_self hC'] at this
        rw [← this]
        rfl
      rw [heq]
      exact hsat₂
  have hδ₁Γ₁ : δ₁ ∉ (Γ.extend βs₁ (LftVarConstraint.openFree (βs₁.map some) C')).lifetimes :=
    fun hm => by
      rcases LftCtx.mem_extend_live (LftCtx.mem_live_of_mem_lifetimes hm) with h | h
      · exact hδ₁Y' (hΓY _ (hlv Γ _ h))
      · exact hδ₁β₁ h
  have hm := LftMorph.freshBelow_update hm₀ hδ₁Γ₁
    (fun l hl => LftCtx.freshBelow_le_live _ δ₂ (hσlive l hl))
  set σ' := Function.update σ δ₁ δ₂ with hσ'
  have hσ'ne : ∀ x, x ≠ δ₁ → σ' x = σ x := fun x hx => Function.update_of_ne hx _ _
  have hσ'Y : ∀ x ∈ Y, σ' x = x := fun x hx => by
    rw [hσ'ne x (fun he => hδ₁Y' (he ▸ hx)), hσY x hx]
  have hσ'map : βs₁.map σ' = ιs₂ := by
    rw [← hσmap]
    exact List.map_congr_left fun x hx => hσ'ne x (fun he => hδ₁β₁ (he ▸ hx))
  obtain ⟨hC₀X, hτs₀X, hτ₀X⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
    (τs := τs) (τ := τ)
  obtain ⟨-, hτs₁X, hτ₁X⟩ := Value.allLifetimes_fnPtr_components (n := n₁) (C := C')
    (τs := τs') (τ := τ')
  have hfix₀ : ∀ v ∈ τs, v.substLifetimes σ' = v := fun v hv =>
    Value.substLifetimes_eq_self fun x hx =>
      hσ'Y x (Finset.mem_union_left _ (Finset.mem_union_right _ (hτs₀X v hv x hx)))
  have hfix₁ : ∀ v ∈ τs', v.substLifetimes σ' = v := fun v hv =>
    Value.substLifetimes_eq_self fun x hx => hσ'Y x (Finset.mem_union_right _ (hτs₁X v hv x hx))
  refine ⟨hlen₁.trans hlen₂, hcl₂', ιs₁.map σ', by simp [hιlen₁], ?_, ?_, ?_, ?_, ?_⟩
  · intro ι hι
    obtain ⟨ι₀, hι₀, rfl⟩ := List.mem_map.mp hι
    rcases Finset.mem_insert.mp (hlive₁ ι₀ hι₀) with rfl | hι₀
    · rw [hσ', Function.update_self]; exact Finset.mem_insert_self _ _
    · rw [hσ'ne ι₀ (fun he => hδ₁Γ₁ (he ▸ hlv _ _ hι₀))]
      exact hσlive ι₀ hι₀
  · exact (LftVarConstraint.closed_openLft_congr (by simp) C).mp hcl₁
  · intro c hc
    have hC : LftVarConstraint.substLifetimes σ' C = C := LftVarConstraint.substLifetimes_eq_self
      fun x hx => hσ'Y x (Finset.mem_union_left _ (Finset.mem_union_right _ (hC₀X x hx)))
    rw [← hC, ← LftVarConstraint.substLifetimes_openFree] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp hc
    exact hm.lftLe (hsat₁ c₀ hc₀)
  · intro k hk
    have hk₁ : k < τs'.length := hlen₁ ▸ hk
    have hc := hR.collapse hm (hargs₁ k hk)
    rw [Value.substLifetimes_openBody, Value.substLifetimes_openBody, hσ'map,
      hfix₁ _ (List.getElem_mem hk₁), hfix₀ _ (List.getElem_mem hk)] at hc
    exact hR.trans (hargs₂ k hk₁) hc
  · have hc := hR.collapse hm hret₁
    rw [Value.substLifetimes_openBody, Value.substLifetimes_openBody, hσ'map,
      Value.substLifetimes_eq_self fun x hx =>
        hσ'Y x (Finset.mem_union_left _ (Finset.mem_union_right _ (hτ₀X x hx))),
      Value.substLifetimes_eq_self fun x hx => hσ'Y x (Finset.mem_union_right _ (hτ₁X x hx))]
      at hc
    exact hR.trans hc hret₂

/-- The (opened) premises of a function-pointer comparison (`Subtype-FnPtr`,
    `SharedSubtype-FnPtr`), at *every* fresh choice of the lifetime `γ` replacing
    the dead lifetimes of `Γ`, of the opening lifetimes `β⃗` and of `δ`. -/
def FnRel (R : LftCtx → Value → Value → Prop) (Γ : LftCtx) (f g : Value) : Prop :=
  ∀ γ, γ ∉ Γ.lifetimes ∪ f.allLifetimes ∪ g.allLifetimes →
    ∃ (n n' : Nat) (C C' : List LftVarConstraint) (τs τs' : List Value) (τ τ' : Value),
      f.mapOptLifetimes (Γ.substDead γ) = .fnPtr n C τs τ ∧
      g.mapOptLifetimes (Γ.substDead γ) = .fnPtr n' C' τs' τ' ∧
      ∀ βs, Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ f.allLifetimes ∪ g.allLifetimes) →
      ∀ δ, δ ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪
          f.allLifetimes ∪ g.allLifetimes →
        FnPremAt R (Γ.freshBelow γ) n βs δ C τs τ C' τs' τ'

/-- Re-choosing the opening lifetimes and `δ`, at a fixed `γ`. -/
theorem FnPremAt.rechoose_at (hR : FnRelOps R) {Γ : LftCtx} {γ : Lifetime} {f g : Value}
    {βs βs' : List Lifetime} {δ δ' : Lifetime} {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value}
    (hv₀ : f.mapOptLifetimes (Γ.substDead γ) = .fnPtr n C τs τ)
    (hv₁ : g.mapOptLifetimes (Γ.substDead γ) = .fnPtr n' C' τs' τ')
    (hβ : Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ f.allLifetimes ∪ g.allLifetimes))
    (hβ' : Fresh n' βs' ((Γ.freshBelow γ).lifetimes ∪ f.allLifetimes ∪ g.allLifetimes))
    (hδ : δ ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪
      f.allLifetimes ∪ g.allLifetimes)
    (hδ' : δ' ∉ ((Γ.freshBelow γ).extend βs'
      (LftVarConstraint.openFree (βs'.map some) C')).lifetimes ∪ f.allLifetimes ∪ g.allLifetimes)
    (h : FnPremAt R (Γ.freshBelow γ) n βs δ C τs τ C' τs' τ') :
    FnPremAt R (Γ.freshBelow γ) n βs' δ' C τs τ C' τs' τ' := by
  set X := (Γ.freshBelow γ).lifetimes ∪ f.allLifetimes ∪ g.allLifetimes with hXdef
  have hX : (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n' C' τs' τ').allLifetimes ⊆ X := by
    intro x hx
    simp only [hXdef, Finset.mem_union] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl hx)
    · rcases Finset.mem_union.mp (Value.allLifetimes_replaced_subset hv₀ hx) with hx | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr hx)
    · rcases Finset.mem_union.mp (Value.allLifetimes_replaced_subset hv₁ hx) with hx | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inr hx
  obtain ⟨C₁, τs₁, τ₁, hg⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
  have hv₁' := hv₁
  rw [hg] at hv₁'
  simp only [Value.mapOptLifetimes, Value.fnPtr.injEq] at hv₁'
  obtain ⟨-, rfl, -, -⟩ := hv₁'
  have ⟨_, hcl, _⟩ := h
  have hcl' : LftVarConstraint.Closed (LftVarConstraint.openBody (βs'.map some)
      (LftVarConstraint.mapFree (Γ.substDead γ) C₁)) :=
    (LftVarConstraint.closed_openLft_congr (by simp [hβ.1, hβ'.1]) _).mp hcl
  simp only [Finset.mem_union, not_or] at hδ hδ'
  obtain ⟨⟨hδΓ'', hδf⟩, hδg⟩ := hδ
  obtain ⟨⟨hδΓ''', hδf'⟩, hδg'⟩ := hδ'
  obtain ⟨hδΓ, hδβ⟩ := fnPrem_δ_fresh hcl hδΓ''
  obtain ⟨hδΓ', hδβ'⟩ := fnPrem_δ_fresh hcl' hδΓ'''
  have hF : ∀ (d : Lifetime) (bs : List Lifetime), Fresh n' bs X → d ∉ bs →
      d ∉ (Γ.freshBelow γ).lifetimes → d ∉ f.allLifetimes → d ∉ g.allLifetimes →
      Fresh (n' + 1) (d :: bs) X := fun d bs hb hdb hdΓ hdf hdg =>
    Fresh.of_forall (by simp [hb.1]) (List.nodup_cons.mpr ⟨hdb, hb.2.1⟩) (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [hXdef, Finset.mem_union, not_or]; exact ⟨⟨hdΓ, hdf⟩, hdg⟩
      · exact hb.not_mem hx)
  exact h.rechoose hR hX (hF δ βs hβ hδβ hδΓ hδf hδg) (hF δ' βs' hβ' hδβ' hδΓ' hδf' hδg')

/-- **The premises at one fresh choice give them at every fresh choice** (of `γ`,
    by exchanging it with any other fresh lifetime, and of `β⃗` and `δ`). -/
theorem FnRel.of_at (hR : FnRelOps R) {Γ : LftCtx} {γ δ : Lifetime} {f g : Value}
    {βs : List Lifetime} {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value}
    {τ τ' : Value}
    (hγ : γ ∉ Γ.lifetimes ∪ f.allLifetimes ∪ g.allLifetimes)
    (hv₀ : f.mapOptLifetimes (Γ.substDead γ) = .fnPtr n C τs τ)
    (hv₁ : g.mapOptLifetimes (Γ.substDead γ) = .fnPtr n' C' τs' τ')
    (hβ : Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ f.allLifetimes ∪ g.allLifetimes))
    (hδ : δ ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪
      f.allLifetimes ∪ g.allLifetimes)
    (h : FnPremAt R (Γ.freshBelow γ) n βs δ C τs τ C' τs' τ') : FnRel R Γ f g := by
  intro γ' hγ'
  set π := Equiv.swap γ γ' with hπ
  have hfix : ∀ x ∈ Γ.lifetimes ∪ f.allLifetimes ∪ g.allLifetimes, π x = x :=
    fun x hx => Equiv.swap_apply_of_ne_of_ne (fun h => hγ (h ▸ hx)) (fun h => hγ' (h ▸ hx))
  have hΓ : Γ.substLifetimes π = Γ :=
    LftCtx.substLifetimes_eq_self _ (fun x hx => hfix x (by simp [hx]))
  have hf : f.substLifetimes π = f :=
    Value.substLifetimes_eq_self (fun x hx => hfix x (by simp [hx]))
  have hg : g.substLifetimes π = g :=
    Value.substLifetimes_eq_self (fun x hx => hfix x (by simp [hx]))
  have hργ : π γ = γ' := Equiv.swap_apply_left γ γ'
  have hmap : ∀ v : Value, v.substLifetimes π = v →
      (v.mapOptLifetimes (Γ.substDead γ)).substLifetimes π =
        v.mapOptLifetimes (Γ.substDead γ') := by
    intro v hv
    rw [Value.substLifetimes_mapOpt_substDead, hv, hΓ, hργ]
  have hv₀' := congrArg (Value.substLifetimes π) hv₀
  have hv₁' := congrArg (Value.substLifetimes π) hv₁
  rw [hmap f hf, Value.substLifetimes_fnPtr] at hv₀'
  rw [hmap g hg, Value.substLifetimes_fnPtr] at hv₁'
  have h' := h.substLifetimes hR π
  rw [LftCtx.freshBelow_substLifetimesR, hΓ, hργ] at h'
  have hβ' := Fresh.substLifetimesR π hβ
  rw [LftCtx.freshBelow_substLifetimesR, hΓ, hργ, hf, hg] at hβ'
  have hδ' := Lifetime.not_mem_substLifetimesR π hδ
  rw [LftCtx.extend_substLifetimes, LftVarConstraint.substLifetimes_openFree,
    LftCtx.freshBelow_substLifetimesR, hΓ, hργ, hf, hg] at hδ'
  exact ⟨n, n', _, _, _, _, _, _, hv₀', hv₁',
    fun βs' hβ'' δ' hδ'' => FnPremAt.rechoose_at hR hv₀' hv₁' hβ' hβ'' hδ' hδ'' h'⟩

/-- Unfolding `FnRel` at given function pointers. -/
theorem FnRel.inv {Γ : LftCtx} {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value}
    (h : FnRel R Γ (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ')) :
    ∀ γ, γ ∉ Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n' C' τs' τ').allLifetimes →
      ∀ βs, Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
        (Value.fnPtr n' C' τs' τ').allLifetimes) →
      ∀ δ, δ ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n' C' τs' τ').allLifetimes →
        FnPremAt R (Γ.freshBelow γ) n βs δ (LftVarConstraint.mapFree (Γ.substDead γ) C)
          (τs.map (Value.mapOptLifetimes (Γ.substDead γ))) (τ.mapOptLifetimes (Γ.substDead γ))
          (LftVarConstraint.mapFree (Γ.substDead γ) C')
          (τs'.map (Value.mapOptLifetimes (Γ.substDead γ)))
          (τ'.mapOptLifetimes (Γ.substDead γ)) := by
  intro γ hγ βs hβ δ hδ
  obtain ⟨m, m', D₀, D₁, us, us', u, u', h₀, h₁, k⟩ := h γ hγ
  simp only [Value.mapOptLifetimes, Value.fnPtr.injEq] at h₀ h₁
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h₀
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h₁
  exact k βs hβ δ hδ

/-- `FnRel` transfers to a weakening of the context. -/
theorem FnRel.mono (hR : FnRelOps R) {Γ Γ₀ : LftCtx} {f g : Value} (hle : Ctx.Le Γ Γ₀)
    (h : FnRel R Γ f g) : FnRel R Γ₀ f g := by
  obtain ⟨γ, hγ⟩ := Lifetime.exists_fresh (Γ.lifetimes ∪ f.allLifetimes ∪ g.allLifetimes)
  obtain ⟨n, n', C, C', τs, τs', τ, τ', hv₀, hv₁, k⟩ := h γ hγ
  obtain ⟨βs, hfr⟩ := Fresh.exists ((Γ.freshBelow γ).lifetimes ∪ f.allLifetimes ∪
    g.allLifetimes) n'
  obtain ⟨δ, hδ⟩ := Lifetime.exists_fresh (((Γ.freshBelow γ).extend βs
    (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪ f.allLifetimes ∪ g.allLifetimes)
  obtain ⟨hlen, hcl', ιs, hιlen, hlive, hcl, hsat, hargs, hret⟩ := k βs hfr δ hδ
  -- the premises at `Γ` collapse (along `id`) onto a fresh choice at `Γ₀`
  have hm : LftMorph (Option.map id) Γ Γ₀ := by
    rw [Option.map_id]; exact LftMorph.of_ctxLe hle
  obtain ⟨γ', δ', βs', σ₂, C₂, C₂', τs₂, τs₂', τ₂, τ₂', hγ', hw₀, hw₁, hfr', hcl₂', hδ', hm₂,
    hlive₂, hclι, hsat₂, hlen₀, hlen₁, hτs', hτs, hτ', hτ⟩ :=
    hm.fnPtr_inst_step hγ hv₀ hv₁ hfr hcl' hδ hlive hsat
  simp only [Value.substLifetimes_id] at hγ' hw₀ hw₁ hfr' hδ'
  refine FnRel.of_at hR hγ' hw₀ hw₁ hfr' hδ' ⟨by omega, hcl₂', ιs.map σ₂, by simp [hιlen],
    hlive₂, hclι hcl, hsat₂, ?_, ?_⟩
  · intro j hj
    have hj₀ : j < τs.length := by omega
    have hj₁ : j < τs'.length := by omega
    have hc := hR.collapse hm₂ (hargs j hj₀)
    rw [hτs' j hj₁ (by omega), hτs j hj₀ hj] at hc
    exact hc
  · have hc := hR.collapse hm₂ hret
    rw [hτ, hτ'] at hc
    exact hc

/-- `FnRel` is transitive. -/
theorem FnRel.trans (hR : FnRelOps R) {Γ : LftCtx} {f g h : Value}
    (h₁ : FnRel R Γ f g) (h₂ : FnRel R Γ g h) : FnRel R Γ f h := by
  obtain ⟨γ, hγ⟩ := Lifetime.exists_fresh
    (Γ.lifetimes ∪ f.allLifetimes ∪ g.allLifetimes ∪ h.allLifetimes)
  simp only [Finset.mem_union, not_or] at hγ
  obtain ⟨n, n₁, C, C', τs, τs', τ, τ', hv₀, hv₁, k₁⟩ :=
    h₁ γ (by simp only [Finset.mem_union, not_or]; exact ⟨⟨hγ.1.1.1, hγ.1.1.2⟩, hγ.1.2⟩)
  obtain ⟨m, n₂, D₀, C'', us, τs'', u, τ'', hw₀, hw₁, k₂⟩ :=
    h₂ γ (by simp only [Finset.mem_union, not_or]; exact ⟨⟨hγ.1.1.1, hγ.1.2⟩, hγ.2⟩)
  rw [hv₁, Value.fnPtr.injEq] at hw₀
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hw₀
  set Y₀ := (Γ.freshBelow γ).lifetimes ∪ f.allLifetimes ∪ g.allLifetimes ∪ h.allLifetimes
    with hY₀
  have hsub₀ := Value.allLifetimes_replaced_subset hv₀
  have hsub₁ := Value.allLifetimes_replaced_subset hv₁
  -- the second step, fresh for everything
  obtain ⟨βs₂, hβ₂⟩ := Fresh.exists Y₀ n₂
  obtain ⟨δ₂, hδ₂⟩ := Lifetime.exists_fresh (((Γ.freshBelow γ).extend βs₂
    (LftVarConstraint.openFree (βs₂.map some) C'')).lifetimes ∪ Y₀)
  simp only [hY₀, Finset.mem_union, not_or] at hδ₂
  obtain ⟨hδ₂Γ'', ⟨⟨hδ₂Γ', hδ₂f⟩, hδ₂g⟩, hδ₂h⟩ := hδ₂
  have k₂' := k₂ βs₂ (hβ₂.mono (by intro x; simp only [hY₀, Finset.mem_union]; tauto)) δ₂
    (by simp only [Finset.mem_union, not_or]; exact ⟨⟨hδ₂Γ'', hδ₂g⟩, hδ₂h⟩)
  -- the first step, fresh for everything, the second step included
  obtain ⟨βs₁, hβ₁⟩ := Fresh.exists (Y₀ ∪ (δ₂ :: βs₂).toFinset) n₁
  obtain ⟨δ₁, hδ₁⟩ := Lifetime.exists_fresh (((Γ.freshBelow γ).extend βs₁
    (LftVarConstraint.openFree (βs₁.map some) C')).lifetimes ∪ (Y₀ ∪ (δ₂ :: βs₂).toFinset) ∪
    βs₁.toFinset)
  simp only [Finset.mem_union, not_or] at hδ₁
  obtain ⟨⟨hδ₁Γ'', hδ₁Y, hδ₁₂⟩, hδ₁β⟩ := hδ₁
  have k₁' := k₁ βs₁ (hβ₁.mono (by intro x; simp only [hY₀, Finset.mem_union]; tauto)) δ₁
    (by
      simp only [Finset.mem_union, not_or]
      refine ⟨⟨hδ₁Γ'', fun hm => hδ₁Y ?_⟩, fun hm => hδ₁Y ?_⟩
      · simp only [hY₀, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hm))
      · simp only [hY₀, Finset.mem_union]; exact Or.inl (Or.inr hm))
  -- the second premise context kills nothing
  obtain ⟨C₂₀, τs₂₀, τ₂₀, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hw₁
  have hw₁' := hw₁
  simp only [Value.mapOptLifetimes, Value.fnPtr.injEq] at hw₁'
  obtain ⟨-, rfl, rfl, rfl⟩ := hw₁'
  have ⟨_, hcl₂, _⟩ := k₂'
  have hY : ∀ x, x ∈ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n₁ C' τs' τ').allLifetimes → x ∈ Y₀ := fun x hx => by
    simp only [hY₀, Finset.mem_union] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl (Or.inl hx))
    · rcases Finset.mem_union.mp (hsub₀ hx) with hx | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inl (Or.inl (Or.inr hx))
    · rcases Finset.mem_union.mp (hsub₁ hx) with hx | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inl (Or.inr hx)
  have kk := FnPremAt.trans hR
    (fun x hx hm => by
      rcases hx with rfl | hx
      · have := hY _ hm
        simp only [hY₀, Finset.mem_union] at this
        rcases this with ((h | h) | h) | h
        · exact hδ₂Γ' h
        · exact hδ₂f h
        · exact hδ₂g h
        · exact hδ₂h h
      · exact hβ₂.not_mem hx (hY x hm))
    (hβ₁.mono fun x hx => by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (hY x hx)
      · exact Finset.mem_union_right _ hx)
    (fun hm => by
      rcases Finset.mem_union.mp hm with hm | hm
      · rcases Finset.mem_union.mp hm with hm | hm
        · exact hδ₁Y (hY _ hm)
        · exact hδ₁₂ hm
      · exact hδ₁β hm)
    (fun x hx => LftCtx.mem_extend_replaced_live hcl₂ (Or.inl hx)) k₁' k₂'
  exact FnRel.of_at hR
    (by simp only [Finset.mem_union, not_or]; exact ⟨⟨hγ.1.1.1, hγ.1.1.2⟩, hγ.2⟩)
    hv₀ hw₁ (hβ₂.mono (by intro x; simp only [hY₀, Finset.mem_union]; tauto))
    (by simp only [Finset.mem_union, not_or]; exact ⟨⟨hδ₂Γ'', hδ₂f⟩, hδ₂h⟩) kk

end FnPrem

/-! ### Peeling the loans and `⊥` a derivation may go through -/

/-- `v.fnPeel P Γ`: the function pointer or shared borrow reached from `v` by
    peeling the mutable, shared and reserved loans satisfies `P`, in the context
    killed at the lifetimes of the mutable and reserved loans peeled; trivially
    true at `⊥`, false at any other value. These are the values a derivation
    from a function pointer (or from a shared borrow) can go through. -/
def Value.fnPeel (P : LftCtx → Value → Prop) : LftCtx → Value → Prop
  | Γ, .fnPtr n C τs τ => P Γ (.fnPtr n C τs τ)
  | Γ, .shrBorrow α τ => P Γ (.shrBorrow α τ)
  | Γ, .mutLoan α τ => Value.fnPeel P (Γ.kill (LftVar.toFree? α)) τ
  | Γ, .shrLoan _ τ => Value.fnPeel P Γ τ
  | Γ, .resLoan _ _ _ β τ => Value.fnPeel P (Γ.kill (LftVar.toFree? β)) τ
  | _, .bot _ => True
  | _, _ => False

/-- Peeling is monotone in the context, when `P` is. -/
theorem Value.fnPeel_mono {P : LftCtx → Value → Prop}
    (hP : ∀ (Γ Γ' : LftCtx) (v : Value), Ctx.Le Γ Γ' → P Γ v → P Γ' v) :
    ∀ (v : Value) {Γ Γ' : LftCtx}, Ctx.Le Γ Γ' → v.fnPeel P Γ → v.fnPeel P Γ'
  | .fnPtr .., _, _, h, hp => hP _ _ _ h hp
  | .shrBorrow .., _, _, h, hp => hP _ _ _ h hp
  | .mutLoan _ τ, _, _, h, hp => Value.fnPeel_mono hP τ (h.kill _) hp
  | .shrLoan _ τ, _, _, h, hp => Value.fnPeel_mono hP τ h hp
  | .resLoan _ _ _ _ τ, _, _, h, hp => Value.fnPeel_mono hP τ (h.kill _) hp
  | .bot _, _, _, _, _ => trivial
  | .lit _, _, _, _, hp => hp
  | .var _, _, _, _, hp => hp
  | .tuple _, _, _, _, hp => hp
  | .mutBorrow .., _, _, _, hp => hp
  | .resBorrow .., _, _, _, hp => hp
  | .box _, _, _, _, hp => hp
  | .adt .., _, _, _, hp => hp
  | .cons .., _, _, _, hp => hp
  | .symbolic .., _, _, _, hp => hp
  | .ifThenElse .., _, _, _, hp => hp

/-- The comparison of the components of `Subtype-FnPtr`. -/
abbrev SubR (D : DeclCtx) (Δ : TyVarCtx) : LftCtx → Value → Value → Prop :=
  fun Γ a b => Subtype D Δ Γ ∅ a b

theorem SubR.ops (D : DeclCtx) (Δ : TyVarCtx) : FnRelOps (SubR D Δ) where
  mono h hs := hs.mono h
  trans h₁ h₂ := .transRule h₁ h₂
  rename ρ h := by
    have := (subtypeBlock_substLifetimes (D := D) (Δ := Δ)).2.1 h (σ := ρ)
    rwa [Finset.image_empty] at this
  collapse hσ h := by
    have := h.collapse hσ
    rwa [Finset.image_empty] at this

/-- The comparison of the components of `SharedSubtype-FnPtr`. -/
abbrev SharedR (D : DeclCtx) (Δ : TyVarCtx) : LftCtx → Value → Value → Prop :=
  SharedSubtype D Δ

theorem SharedR.ops (D : DeclCtx) (Δ : TyVarCtx) : FnRelOps (SharedR D Δ) where
  mono h hs := hs.mono h
  trans h₁ h₂ := .transRule h₁ h₂
  rename ρ h := (subtypeBlock_substLifetimes (D := D) (Δ := Δ)).1 h (σ := ρ)
  collapse hσ h := h.collapse hσ

/-- **Transport of a peeled invariant along subtyping.** If `P` is monotone in
    the context and preserved by the `Subtype-FnPtr` and `Subtype-SharedBorrow`
    steps, then every subtyping derivation preserves `fnPeel P`, in every
    weakening of its context. -/
theorem Subtype.fnPeel_transport {D : DeclCtx} {Δ : TyVarCtx} {P : LftCtx → Value → Prop}
    (hP : ∀ {Γ Γ' : LftCtx} {v : Value}, Ctx.Le Γ Γ' → P Γ v → P Γ' v)
    (hFn : ∀ {Γ : LftCtx} {f g : Value}, FnRel (SubR D Δ) Γ f g → P Γ f → P Γ g)
    (hShr : ∀ {Γ : LftCtx} {α β : Option Lifetime} {τ τ' : Value}, LftGe Γ α β →
      SharedSubtype D Δ Γ τ τ' → P Γ (.shrBorrow α τ) → P Γ (.shrBorrow β τ'))
    {Γ : LftCtx} {Α : LftSet} {m b : Value} (h : Subtype D Δ Γ Α m b) :
    ∀ Γ₀, Ctx.Le Γ Γ₀ → m.fnPeel P Γ₀ → b.fnPeel P Γ₀ := by
  refine @Subtype.rec D Δ
      (fun _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      (fun Γ _ m b _ => ∀ Γ₀, Ctx.Le Γ Γ₀ → m.fnPeel P Γ₀ → b.fnPeel P Γ₀)
      (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse Γ Α m b h
  case sRefl | sTransRule | sLiteralValue | sMutBorrow | sShrBorrow | sMutLoan | sShrLoan
    | sResBorrow | sResBorrowActivate | sResBorrowRight | sResLoan | sResLoanActivate
    | sResLoanDeadRight | sBox | sTuple | sBot | sMutLoanDeadLeft | sShrLoanLeft
    | sMutLoanRight | sShrLoanRight | sAdt | sCons | sConsAdt | sAdtStruct | sFnPtr
    | sSymbolicElim | sSymbolicSubtype | sIfThenElse | sCovariant | sContravariant
    | sInvariant | covariant | contravariant | invariant =>
      intros; trivial
  case fVar | fBox | fTuple | fLit | fMutBorrow | fShrBorrow | fMutLoan | fShrLoan
    | fResBorrow | fResLoan | fAdt | fCons | fStruct | fBot | fFnPtr | fSymbolic
    | fIfThenElse =>
      intros; trivial
  case refl =>
      intros; rename_i he _ _ hp
      subst he; exact hp
  case transRule =>
      intros; rename_i ih₀ ih₁ Γ₀ hle hp
      exact ih₁ Γ₀ hle (ih₀ Γ₀ hle hp)
  case literalValue | mutBorrow | resBorrow | resBorrowActivate | resBorrowRight | box
    | tuple | adt | cons | consAdt | adtStruct | symbolicElim | symbolicSubtype
    | ifThenElse =>
      intros; rename_i hp
      subst_vars
      exact hp.elim
  case shrBorrow =>
      intros; rename_i he₀ he₁ hle hs _ Γ₀ hΓ hp
      subst he₀ he₁
      exact hShr (hΓ.lftLe hle) (hs.mono hΓ) hp
  case mutLoan =>
      intros; rename_i he₀ he₁ hle _ ih Γ₀ hΓ hp
      subst he₀ he₁
      simp only [Value.fnPeel, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at hp ⊢
      exact Value.fnPeel_mono (P := P) (fun _ _ _ h hp => hP h hp) _ (Ctx.Le.kill_le (hΓ.lftLe hle))
        (ih _ (hΓ.trans (Ctx.Le.kill_self _ _)) hp)
  case resLoan =>
      intros; rename_i he₀ he₁ _ hle _ _ _ _ _ _ ihf Γ₀ hΓ hp
      subst he₀ he₁
      simp only [Value.fnPeel, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at hp ⊢
      exact Value.fnPeel_mono (P := P) (fun _ _ _ h hp => hP h hp) _ (Ctx.Le.kill_le (hΓ.lftLe hle))
        (ihf _ (hΓ.trans (Ctx.Le.kill_self _ _)) hp)
  case shrLoan =>
      intros; rename_i he₀ he₁ _ _ ih Γ₀ hΓ hp
      subst he₀ he₁
      exact ih _ hΓ hp
  case resLoanActivate =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ hp
      subst he₀ he₁
      exact hp
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ _ hp
      subst he₀ he₁
      exact hp
  case shrLoanSubsumed =>
      intros; rename_i he₀ he₁ _ _ _ ih Γ₀ hΓ hp
      subst he₀ he₁
      exact ih _ hΓ hp
  case bot =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ _
      subst he₁
      trivial
  case mutLoanDeadLeft =>
      intros; rename_i he₀ he₁ hd _ ih Γ₀ hΓ hp
      subst he₀ he₁
      simp only [Value.fnPeel, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at hp
      exact ih _ hΓ (Value.fnPeel_mono (P := P) (fun _ _ _ h hp => hP h hp) _ (Ctx.Le.kill_dead (hΓ.lftDead hd)) hp)
  case shrLoanDeadLeft =>
      intros; rename_i he₀ he₁ _ _ ih Γ₀ hΓ hp
      subst he₀ he₁
      exact ih _ hΓ hp
  case mutLoanRight =>
      intros; rename_i he₀ he₁ _ _ ih _ Γ₀ hΓ hp
      subst he₀ he₁
      simp only [Value.fnPeel, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]
      exact ih _ (hΓ.kill _) (Value.fnPeel_mono (P := P) (fun _ _ _ h hp => hP h hp) _ (Ctx.Le.kill_self _ _) hp)
  case mutLoanSame =>
      intros; rename_i he₀ he₁ _ ih Γ₀ hΓ hp
      subst he₀ he₁
      simp only [Value.fnPeel, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]
      exact Value.fnPeel_mono (P := P) (fun _ _ _ h hp => hP h hp) _ (Ctx.Le.kill_self _ _) (ih _ hΓ hp)
  case shrLoanRight =>
      intros; rename_i he₀ he₁ _ ih Γ₀ hΓ hp
      subst he₀ he₁
      exact ih _ hΓ hp
  case fnPtr =>
      intro Γ Γ_fb Γ' Γ₃ Α v₀ v₁ γ δ n n' C C' τs τs' τ τ' βs ιs _ _ _ hγ hΓ_fb hv₀ hv₁ hlen hfr
        hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _ Γ₀ hΓ hp
      subst hΓ_fb
      unfold Value.replaceDead at hv₀ hv₁
      subst hΓ' hΓ₃
      obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
      obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
      exact hFn ((FnRel.of_at (SubR.ops D Δ) hγ hv₀ hv₁ hfr hδ
        ⟨hlen, hC', ιs, hιlen, hιlive, hC, hsat, hargs, hret⟩).mono (SubR.ops D Δ) hΓ) hp

/-- **Transport of a peeled invariant along shared subtyping** (the shared
    counterpart of `Subtype.fnPeel_transport`). -/
theorem SharedSubtype.fnPeel_transport {D : DeclCtx} {Δ : TyVarCtx}
    {P : LftCtx → Value → Prop}
    (hP : ∀ {Γ Γ' : LftCtx} {v : Value}, Ctx.Le Γ Γ' → P Γ v → P Γ' v)
    (hFn : ∀ {Γ : LftCtx} {f g : Value}, FnRel (SharedR D Δ) Γ f g → P Γ f → P Γ g)
    (hShr : ∀ {Γ : LftCtx} {α β : Option Lifetime} {τ τ' : Value}, LftGe Γ α β →
      SharedSubtype D Δ Γ τ τ' → P Γ (.shrBorrow α τ) → P Γ (.shrBorrow β τ'))
    {Γ : LftCtx} {m b : Value} (h : SharedSubtype D Δ Γ m b) :
    ∀ Γ₀, Ctx.Le Γ Γ₀ → m.fnPeel P Γ₀ → b.fnPeel P Γ₀ := by
  refine @SharedSubtype.rec D Δ
      (fun Γ m b _ => ∀ Γ₀, Ctx.Le Γ Γ₀ → m.fnPeel P Γ₀ → b.fnPeel P Γ₀)
      (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse Γ m b h
  case refl | transRule | literalValue | mutBorrow | shrBorrow | mutLoan | shrLoan
    | resBorrow | resBorrowActivate | resBorrowRight | resLoan | resLoanActivate
    | resLoanDeadRight | shrLoanSubsumed | box | tuple | bot | mutLoanDeadLeft
    | shrLoanDeadLeft | mutLoanRight | mutLoanSame | shrLoanRight | adt | cons | consAdt
    | adtStruct | fnPtr | symbolicElim | symbolicSubtype | ifThenElse | covariant
    | contravariant | invariant | sCovariant | sContravariant | sInvariant =>
      intros; trivial
  case fVar | fBox | fTuple | fLit | fMutBorrow | fShrBorrow | fMutLoan | fShrLoan
    | fResBorrow | fResLoan | fAdt | fCons | fStruct | fBot | fFnPtr | fSymbolic
    | fIfThenElse =>
      intros; trivial
  case sRefl =>
      intros; rename_i he _ _ hp
      subst he; exact hp
  case sTransRule =>
      intros; rename_i ih₀ ih₁ Γ₀ hle hp
      exact ih₁ Γ₀ hle (ih₀ Γ₀ hle hp)
  case sLiteralValue | sMutBorrow | sResBorrow | sResBorrowActivate | sResBorrowRight
    | sBox | sTuple | sAdt | sCons | sConsAdt | sAdtStruct | sSymbolicElim
    | sSymbolicSubtype | sIfThenElse =>
      intros; rename_i hp
      subst_vars
      exact hp.elim
  case sShrBorrow =>
      intros; rename_i he₀ he₁ hle hs _ Γ₀ hΓ hp
      subst he₀ he₁
      exact hShr (hΓ.lftLe hle) (hs.mono hΓ) hp
  case sMutLoan =>
      intros; rename_i he₀ he₁ hle _ ih Γ₀ hΓ hp
      subst he₀ he₁
      simp only [Value.fnPeel, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at hp ⊢
      exact Value.fnPeel_mono (P := P) (fun _ _ _ h hp => hP h hp) _
        (Ctx.Le.kill_le (hΓ.lftLe hle)) (ih _ (hΓ.trans (Ctx.Le.kill_self _ _)) hp)
  case sResLoan =>
      intros; rename_i he₀ he₁ _ hle _ _ _ _ _ ihf Γ₀ hΓ hp
      subst he₀ he₁
      simp only [Value.fnPeel, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at hp ⊢
      exact Value.fnPeel_mono (P := P) (fun _ _ _ h hp => hP h hp) _
        (Ctx.Le.kill_le (hΓ.lftLe hle)) (ihf _ (hΓ.trans (Ctx.Le.kill_self _ _)) hp)
  case sShrLoan =>
      intros; rename_i he₀ he₁ _ ih Γ₀ hΓ hp
      subst he₀ he₁
      exact ih _ hΓ hp
  case sResLoanActivate =>
      intros; rename_i he₀ he₁ _ _ _ _ _ hp
      subst he₀ he₁
      exact hp
  case sResLoanDeadRight =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ _ hp
      subst he₀ he₁
      exact hp
  case sBot =>
      intros; rename_i he₀ he₁ _ _ _ _ _
      subst he₁
      trivial
  case sMutLoanDeadLeft =>
      intros; rename_i he₀ he₁ hd _ ih Γ₀ hΓ hp
      subst he₀ he₁
      simp only [Value.fnPeel, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at hp
      exact ih _ hΓ (Value.fnPeel_mono (P := P) (fun _ _ _ h hp => hP h hp) _
        (Ctx.Le.kill_dead (hΓ.lftDead hd)) hp)
  case sShrLoanLeft =>
      intros; rename_i he₀ he₁ _ ih Γ₀ hΓ hp
      subst he₀ he₁
      exact ih _ hΓ hp
  case sMutLoanRight =>
      intros; rename_i he₀ he₁ _ ih Γ₀ hΓ hp
      subst he₀ he₁
      simp only [Value.fnPeel, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]
      exact ih _ (hΓ.kill _) (Value.fnPeel_mono (P := P) (fun _ _ _ h hp => hP h hp) _
        (Ctx.Le.kill_self _ _) hp)
  case sShrLoanRight =>
      intros; rename_i he₀ he₁ _ ih Γ₀ hΓ hp
      subst he₀ he₁
      exact ih _ hΓ hp
  case sFnPtr =>
      intro Γ Γ_fb Γ' Γ₃ v₀ v₁ γ δ n n' C C' τs τs' τ τ' βs ιs _ _ _ hγ hΓ_fb hv₀ hv₁ hlen hfr
        hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _ Γ₀ hΓ hp
      subst hΓ_fb
      unfold Value.replaceDead at hv₀ hv₁
      subst hΓ' hΓ₃
      obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
      obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
      exact hFn ((FnRel.of_at (SharedR.ops D Δ) hγ hv₀ hv₁ hfr hδ
        ⟨hlen, hC', ιs, hιlen, hιlive, hC, hsat, hargs, hret⟩).mono (SharedR.ops D Δ) hΓ) hp

/-! ### F-open -/

/-- The invariant of F-open: the reached function pointer is the source, or is
    related to it by the opened premises of one function-pointer step. -/
private def fnOpenInv (R : LftCtx → Value → Value → Prop) (f : Value) :
    LftCtx → Value → Prop :=
  fun Γ g => f = g ∨ FnRel R Γ f g

private theorem fnOpenInv.mono {R : LftCtx → Value → Value → Prop} (hR : FnRelOps R)
    {f : Value} {Γ Γ' : LftCtx} {g : Value} (hle : Ctx.Le Γ Γ') (h : fnOpenInv R f Γ g) :
    fnOpenInv R f Γ' g :=
  h.imp_right (fun h => h.mono hR hle)

private theorem fnOpenInv.step {R : LftCtx → Value → Value → Prop} (hR : FnRelOps R)
    {f : Value} {Γ : LftCtx} {g h : Value} (hgh : FnRel R Γ g h) (h₀ : fnOpenInv R f Γ g) :
    fnOpenInv R f Γ h := by
  rcases h₀ with rfl | h₀
  · exact Or.inr hgh
  · exact Or.inr (h₀.trans hR hgh)

private theorem fnOpenInv.not_shrBorrow {R : LftCtx → Value → Value → Prop}
    {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value} {Γ : LftCtx}
    {α : Option LftVar} {τ' : Value} :
    ¬ fnOpenInv R (.fnPtr n C τs τ) Γ (.shrBorrow α τ') := by
  rintro (h | h)
  · cases h
  · obtain ⟨γ, hγ⟩ := Lifetime.exists_fresh
      (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.shrBorrow α τ').allLifetimes)
    obtain ⟨_, _, _, _, _, _, _, _, -, h, -⟩ := h γ hγ
    simp [Value.mapOptLifetimes] at h

/-- **F-open.** A subtyping between two function-pointer types — possibly through
    `Subtype-Trans` and loans or `⊥` — is either reflexive, or gives the opened
    premises of a single `Subtype-FnPtr` step at *every* fresh choice of `γ` and of opening
    lifetimes. -/
theorem Subtype.fnPtr_open {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    (h : Subtype D Δ Γ Α (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ')) :
    Value.fnPtr n C τs τ = .fnPtr n' C' τs' τ' ∨
      FnRel (SubR D Δ) Γ (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ') := by
  have := Subtype.fnPeel_transport (P := fnOpenInv (SubR D Δ) (.fnPtr n C τs τ))
    (fun hle h => fnOpenInv.mono (SubR.ops D Δ) hle h)
    (fun hgh h => fnOpenInv.step (SubR.ops D Δ) hgh h)
    (fun _ _ h => absurd h fnOpenInv.not_shrBorrow) h Γ (Ctx.Le.refl Γ) (Or.inl rfl)
  exact this

/-- **F-open** for shared subtyping. -/
theorem SharedSubtype.fnPtr_open {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    (h : SharedSubtype D Δ Γ (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ')) :
    Value.fnPtr n C τs τ = .fnPtr n' C' τs' τ' ∨
      FnRel (SharedR D Δ) Γ (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ') := by
  have := SharedSubtype.fnPeel_transport (P := fnOpenInv (SharedR D Δ) (.fnPtr n C τs τ))
    (fun hle h => fnOpenInv.mono (SharedR.ops D Δ) hle h)
    (fun hgh h => fnOpenInv.step (SharedR.ops D Δ) hgh h)
    (fun _ _ h => absurd h fnOpenInv.not_shrBorrow) h Γ (Ctx.Le.refl Γ) (Or.inl rfl)
  exact this

/-- F-open, unfolded: the premises at any fresh choice of the lifetime `γ` replacing the
    dead lifetimes and of the opening lifetimes. -/
theorem Subtype.fnPtr_open_at {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    (h : Subtype D Δ Γ Α (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ')) :
    Value.fnPtr n C τs τ = .fnPtr n' C' τs' τ' ∨
      (∀ γ, γ ∉ Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
        (Value.fnPtr n' C' τs' τ').allLifetimes →
        ∀ βs, Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
          (Value.fnPtr n' C' τs' τ').allLifetimes) →
        ∀ δ, δ ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
            (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
            (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n' C' τs' τ').allLifetimes →
          FnPremAt (SubR D Δ) (Γ.freshBelow γ) n βs δ (LftVarConstraint.mapFree (Γ.substDead γ) C)
            (τs.map (Value.mapOptLifetimes (Γ.substDead γ))) (τ.mapOptLifetimes (Γ.substDead γ))
            (LftVarConstraint.mapFree (Γ.substDead γ) C')
            (τs'.map (Value.mapOptLifetimes (Γ.substDead γ)))
            (τ'.mapOptLifetimes (Γ.substDead γ))) :=
  (Subtype.fnPtr_open h).imp_right FnRel.inv

/-- Shared F-open, unfolded. -/
theorem SharedSubtype.fnPtr_open_at {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    (h : SharedSubtype D Δ Γ (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ')) :
    Value.fnPtr n C τs τ = .fnPtr n' C' τs' τ' ∨
      (∀ γ, γ ∉ Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
        (Value.fnPtr n' C' τs' τ').allLifetimes →
        ∀ βs, Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
          (Value.fnPtr n' C' τs' τ').allLifetimes) →
        ∀ δ, δ ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
            (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
            (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n' C' τs' τ').allLifetimes →
          FnPremAt (SharedR D Δ) (Γ.freshBelow γ) n βs δ (LftVarConstraint.mapFree (Γ.substDead γ) C)
            (τs.map (Value.mapOptLifetimes (Γ.substDead γ))) (τ.mapOptLifetimes (Γ.substDead γ))
            (LftVarConstraint.mapFree (Γ.substDead γ) C')
            (τs'.map (Value.mapOptLifetimes (Γ.substDead γ)))
            (τ'.mapOptLifetimes (Γ.substDead γ))) :=
  (SharedSubtype.fnPtr_open h).imp_right FnRel.inv

/-! ### Inverting `Subtype-SharedBorrow` through `Subtype-Trans` -/

/-- The invariant of the shared-borrow inversion. -/
private def shrOpenInv (D : DeclCtx) (Δ : TyVarCtx) (α : Option Lifetime) (τ : Value) :
    LftCtx → Value → Prop :=
  fun Γ g => ∃ (β : Option Lifetime) (τ' : Value),
    g = .shrBorrow β τ' ∧ LftGe Γ α β ∧ SharedSubtype D Δ Γ τ τ'

private theorem shrOpenInv.not_fnPtr {D : DeclCtx} {Δ : TyVarCtx} {α : Option Lifetime}
    {τ : Value} {Γ : LftCtx} {f g : Value} (hf : FnRel (SubR D Δ) Γ f g) :
    ¬ shrOpenInv D Δ α τ Γ f := by
  obtain ⟨γ, hγ⟩ := Lifetime.exists_fresh (Γ.lifetimes ∪ f.allLifetimes ∪ g.allLifetimes)
  obtain ⟨_, _, _, _, _, _, _, _, hv₀, -, -⟩ := hf γ hγ
  obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
  rintro ⟨_, _, h, -⟩
  cases h

/-- **Inversion of `Subtype-SharedBorrow`.** A subtyping between two shared
    borrows — possibly through `Subtype-Trans` and loans or `⊥` — orders their
    lifetimes and relates their pointees by shared subtyping. -/
theorem Subtype.shrBorrow_open {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {α β : Option Lifetime} {τ τ' : Value}
    (h : Subtype D Δ Γ Α (.shrBorrow α τ) (.shrBorrow β τ')) :
    LftGe Γ α β ∧ SharedSubtype D Δ Γ τ τ' := by
  have := Subtype.fnPeel_transport (P := shrOpenInv D Δ α τ)
    (fun hle ⟨β, τ', he, hl, hs⟩ => ⟨β, τ', he, hle.lftLe hl, hs.mono hle⟩)
    (fun hfg hf => absurd hf (shrOpenInv.not_fnPtr hfg))
    (fun hl hs ⟨β₀, τ₀, he, hl₀, hs₀⟩ => by
      simp only [Value.shrBorrow.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨_, _, rfl, .trans hl hl₀, .transRule hs₀ hs⟩)
    h Γ (Ctx.Le.refl Γ) ⟨α, τ, rfl, .refl rfl, .refl rfl⟩
  obtain ⟨β₀, τ₀, he, hl, hs⟩ := this
  simp only [Value.shrBorrow.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨hl, hs⟩

end BorrowCheck.BC

end
