/-
  BorrowCheck.LLBCA.Proofs.Ghost.CollapseForget — forgettability of collapse
  instances (obstacle N4 of `reports/ghost-phase0.md`).

  `Eval-Call` (replayed by the callee of a pointer call) requires the forget clause
  `forget(𝒟, Δ, Γ₀, ∅, false, σ(T_j))` of every type parameter `T_j` that the callee
  declares forgettable, where, under R1, `σ(T_j) = collapse_{Γ₀♭,γ}(τ_j)` is the
  collapse of the stored type argument `τ_j` of the pointer (`BC.Value.collapse`).
  The type argument is not forgettable "as is" in `Γ₀`: it may contain `∅` and
  lifetimes which are live in `Γ₀` but dead in `Γ₀♭`, and replacing them by the
  live `γ` changes the forget judgement (`Forgettable-MutableBorrow` kills the
  borrow's lifetime, `AdtLftForgettable` compares lifetimes). The source of the
  transport is the γ-clause (d) of the function-pointer invariant (planned form
  R4, the total γ-instance `{∅ ↦ γ'}(end_{Γ'}(τ_j))`, checked in
  `Γ'_γ' = (Γ₀ ∪ {β⃗', open(β⃗', C₀)})_γ'` for a fresh `γ'`):

  * `BC.Forgettable.collapse_of_inst` (general): a forgettability derivation in a
    context `Ξ` of an instance `h₁(τ)` of `τ` (outside the layout annotations) is
    transported to the collapse of `τ` in `Θ` by any renaming `σ` of the live
    lifetimes of `Ξ` which maps the constraints of `Ξ` to orderings of `Θ` and
    agrees with the collapse on the lifetimes of `τ` (through
    `LLBCA.forgettable_mapKeep` and the layout bridge
    `BC.Value.layoutEquivalent_mapNoLayout_mapOpt_noLayout`);
  * `BC.Forgettable.collapse_of_gammaClause` (the instance at the call): from the
    γ-clause at a fresh `γ'` and the satisfaction of the opened constraints of
    `τ_fn,0` at the call lifetimes (F-inst), the collapse instance is forgettable
    in the machine context `Θ` of the call (`Γ₀` or `Γ₁ = freeze(Γ₀)`), for any
    typing context `Φ` with `CollapseCtx Θ Φ γ` (`CollapseCtx.freshBelow`);
  * `BC.Forgettable.collapse_of_gammaClause_typing(_at)`: the same transport when the
    call lifetimes satisfy the opened constraints only in the typing context `Φ` (what
    F-inst on the pin of a pointer gives), provided the collapse maps the orderings of
    `Φ` to orderings of `Θ`.

  No restriction on the type argument beyond well-formedness is needed: the
  γ-clause has already replaced `∅`; the renaming `γ' ↦ γ`, `β⃗' ↦ collapse(ρ(β⃗'))`,
  `x ↦ collapse(x)` is an order morphism from `Γ'_γ'` into `Θ` because the collapse
  keeps the orderings of the machine context (`CollapseCtx.lftLe`) and `γ` is
  below every collapsed lifetime.
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.GhostFresh
public import BorrowCheck.BC.Proofs.Ghost.LayoutBridge
public import BorrowCheck.BC.Proofs.Ghost.FnPtrInst
public import BorrowCheck.LLBCA.Proofs.WellFormed

@[expose] public section

namespace BorrowCheck.BC

open Classical

private theorem live_extend_subset {Γ : LftCtx} {βs : List Lifetime} {C : List LftOptConstraint}
    {x : Lifetime} (h : x ∈ (Γ.extend βs C).live) : x ∈ Γ.live ∨ x ∈ βs := by
  rw [LftCtx.extend_eq_killSet] at h
  have h' := (Finset.mem_filter.mp h).1
  simpa [LftCtx.extendPre] using h'

/-- **Forgettability of a collapse instance at a pointer call** (the forget clause
    of `Eval-Call` for the callee of `Eval-CallPtr-Body-*`, R1). Let `Γ₀` be the
    context in which the function-pointer value is well formed, `Γ' = Γ₀ ∪ {β⃗, C}`
    the extension opening `τ_fn,0` at fresh `β⃗` (`C = open(β⃗, C₀)`), `ρ` the
    renaming `β⃗ ↦ α⃗` to the call lifetimes, which satisfy `ρ(C)` in `Γ₀` (F-inst),
    and `γ'` fresh. The γ-clause (d) (planned total form R4) gives the
    forgettability of `{∅ ↦ γ'}(end_{Γ'}(τ))` in `Γ'_γ'`; then the collapse of `τ` is
    forgettable in every machine context `Θ` weaker than `Γ₀` whose collapse
    requirements hold (`CollapseCtx Θ Φ γ`, e.g. `Θ = Γ₀ = Γ_γ` or
    `Θ = freeze(Γ₀)`, `Φ = Γ₀♭`). -/
theorem Forgettable.collapse_of_gammaClause {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ₀ Θ Φ : LftCtx} {γ γ' : Lifetime} {βs : List Lifetime} {C : List LftOptConstraint}
    {ρ : Lifetime → Lifetime} {inside : Bool} {τ : Value}
    (hle : Ctx.Le Γ₀ Θ) (hc : CollapseCtx Θ Φ γ)
    (hβ : ∀ β ∈ βs, β ∉ Γ₀.live) (hfix : ∀ x, x ∉ βs → ρ x = x)
    (hsat : Γ₀.SatisfiesList (LftOptConstraint.substLifetimes ρ C))
    (hγ'₀ : γ' ∉ Γ₀.live) (hγ'β : γ' ∉ βs)
    (hβτ : ∀ β ∈ βs, β ∉ τ.lifetimes) (hγ'τ : γ' ∉ τ.lifetimes)
    (hw : τ.WellFormed D Δ)
    (h : Forgettable D Δ ((Γ₀.extend βs C).freshBelow γ') ∅ inside
      ((τ.endDeadLifetimes (Γ₀.extend βs C)).mapOptLifetimesNoLayout
        (fun a => some (a.getD γ')))) :
    Forgettable D Δ Θ ∅ inside (τ.collapse Φ γ) := by
  set Γ' := Γ₀.extend βs C with hΓ'
  have hm : LftRenMorphism ρ Γ' Γ₀ := LftCtx.extend_renMorphism hβ hfix hsat
  let cL : Lifetime → Lifetime := fun y => (collapseLft Φ γ (some y)).getD γ
  have hcL : ∀ y, some (cL y) = collapseLft Φ γ (some y) := by
    intro y
    rcases CollapseCtx.collapse_cases Φ γ (some y) with hy | ⟨z, hy, -⟩
    · simp only [cL, hy, Option.getD_some]
    · simp only [cL, hy, Option.getD_some]
  let σ : Lifetime → Lifetime := fun x => if x = γ' then γ else cL (ρ x)
  have hσγ' : σ γ' = γ := by simp [σ]
  have hσne : ∀ x, x ≠ γ' → σ x = cL (ρ x) := fun x hx => by simp [σ, hx]
  have hlive' : ∀ x, x ∈ Γ'.live → x ≠ γ' := by
    intro x hx hxγ
    subst hxγ
    rcases live_extend_subset hx with h' | h'
    · exact hγ'₀ h'
    · exact hγ'β h'
  -- `γ` is below every collapsed lifetime
  have hγc : ∀ a, LftLe Θ (some γ) (collapseLft Φ γ a) := by
    intro a
    rcases CollapseCtx.collapse_cases Φ γ a with ha | ⟨z, ha, hz⟩
    · rw [ha]; exact .refl rfl
    · rw [ha]; exact hc.below z hz
  have hσ : ∀ c ∈ ((Γ₀.extend βs C).freshBelow γ').constraints,
      LftLe Θ (some (σ c.shorter)) (some (σ c.longer)) := by
    intro c hc'
    rcases Finset.mem_union.mp hc' with hc' | hc'
    · have hv := Γ'.liveValid c hc'
      rw [hσne _ (hlive' _ hv.1), hσne _ (hlive' _ hv.2), hcL, hcL]
      exact hc.lftLe (hle.lftLe (hm.le c hc'))
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc'
      simp only
      rw [hσγ', hσne _ (hlive' _ hy), hcL]
      exact hγc _
  have hγ'Ξ : γ' ∈ ((Γ₀.extend βs C).freshBelow γ').live :=
    LftCtx.mem_freshBelow_live.mpr (.inl rfl)
  let h₁ : Option Lifetime → Option Lifetime := fun a =>
    some ((if LftDead Γ' a then none else a).getD γ')
  have hτ' : (τ.endDeadLifetimes Γ').mapOptLifetimesNoLayout (fun a => some (a.getD γ')) =
      τ.mapOptLifetimesNoLayout h₁ := by
    unfold Value.endDeadLifetimes
    rw [Value.mapOptLifetimesNoLayout_comp]
    rfl
  rw [hτ'] at h
  have hkeepγ' : (keepIn ((Γ₀.extend βs C).freshBelow γ').live (some γ')).map σ = some γ := by
    simp only [keepIn, Option.bind_some, if_pos hγ'Ξ, Option.map_some, hσγ']
  refine Forgettable.collapse_of_inst hD σ hσ ?_ ?_ hw h
  · have : h₁ none = some γ' := by simp [h₁, LftDead.empty]
    rw [this, hkeepγ', collapseLft_none]
  · intro x hx
    have hxβ : x ∉ βs := fun h' => hβτ x h' hx
    have hxγ' : x ≠ γ' := fun h' => hγ'τ (h' ▸ hx)
    by_cases hd : LftDead Γ' (some x)
    · have : h₁ (some x) = some γ' := by simp [h₁, hd]
      rw [this, hkeepγ']
      have hxl : ¬ LftLive Γ' x := fun hl => by rcases hd with ⟨hn⟩; exact hn hl
      have hd₀ : LftDead Γ₀ (some (ρ x)) := hm.dead x hxl
      rw [hfix x hxβ] at hd₀
      exact (collapseLft_of_dead (hc.le.lftDead (hle.lftDead hd₀))).symm
    · have : h₁ (some x) = some x := by simp [h₁, hd]
      have hxl : x ∈ Γ'.live := by by_contra hn; exact hd (.mem hn)
      have hxΞ : x ∈ ((Γ₀.extend βs C).freshBelow γ').live :=
        LftCtx.mem_freshBelow_live.mpr (.inr hxl)
      rw [this]
      simp only [keepIn, Option.bind_some, if_pos hxΞ, Option.map_some]
      rw [hσne x hxγ', hfix x hxβ, hcL]

/-- `Forgettable.collapse_of_gammaClause` in the shape of the call: the extension
    opens the constraints `C₀` of `τ_fn,0` at the fresh `β⃗` of the γ-clause, and the
    call lifetimes `α⃗` satisfy `open(α⃗, C₀)` in `Γ₀` (what F-inst,
    `Subtype.fnPtr_inst`/`SharedSubtype.fnPtr_inst`, provides from the
    `Eval-CallPtr` premise `Γ ⊢ open(α⃗, C)` on the visible type). -/
theorem Forgettable.collapse_of_gammaClause_at {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ₀ Θ Φ : LftCtx} {γ γ' : Lifetime} {βs αs : List Lifetime}
    {C₀ : List LftVarConstraint} {inside : Bool} {τ : Value}
    (hle : Ctx.Le Γ₀ Θ) (hc : CollapseCtx Θ Φ γ)
    (hnd : βs.Nodup) (hlen : βs.length = αs.length) (hβ : ∀ β ∈ βs, β ∉ Γ₀.live)
    (hβC : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C₀)
    (hsat : Γ₀.SatisfiesList (LftVarConstraint.openFree (αs.map some) C₀))
    (hγ'₀ : γ' ∉ Γ₀.live) (hγ'β : γ' ∉ βs)
    (hβτ : ∀ β ∈ βs, β ∉ τ.lifetimes) (hγ'τ : γ' ∉ τ.lifetimes)
    (hw : τ.WellFormed D Δ)
    (h : Forgettable D Δ
      ((Γ₀.extend βs (LftVarConstraint.openFree (βs.map some) C₀)).freshBelow γ') ∅ inside
      ((τ.endDeadLifetimes (Γ₀.extend βs (LftVarConstraint.openFree (βs.map some) C₀))).mapOptLifetimesNoLayout
        (fun a => some (a.getD γ')))) :
    Forgettable D Δ Θ ∅ inside (τ.collapse Φ γ) := by
  obtain ⟨ρ, hmap, hfix⟩ := exists_rename_list hnd hlen
  have hsat' : Γ₀.SatisfiesList (LftOptConstraint.substLifetimes ρ
      (LftVarConstraint.openFree (βs.map some) C₀)) := by
    rw [LftVarConstraint.substLifetimes_openFree, hmap,
      LftVarConstraint.substLifetimes_eq_self fun x hx => hfix x fun hxβ => hβC x hxβ hx]
    exact hsat
  exact Forgettable.collapse_of_gammaClause hD hle hc hβ hfix hsat' hγ'₀ hγ'β hβτ hγ'τ hw h

/-- **`Forgettable.collapse_of_gammaClause` with the instance satisfied in the typing context.**
    The renamed constraints `ρ(C)` hold in the typing context `Φ` of the collapse, weaker than
    the base context `Γ₀` of the clause, rather than in `Γ₀` (F-inst at a pointer call only
    gives them in `Φ`). The renaming is then an order morphism from `Γ₀ ∪ {β⃗, C}` into `Φ`,
    and every ordering of `Φ` holds between the collapsed endpoints in the machine context `Θ`
    (`hcol`, e.g. `collapse_lftLe_of_killSet` when `Φ = kill(Θ, G)`). -/
theorem Forgettable.collapse_of_gammaClause_typing {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ₀ Θ Φ : LftCtx} {γ γ' : Lifetime} {βs : List Lifetime}
    {C : List LftOptConstraint} {ρ : Lifetime → Lifetime} {inside : Bool} {τ : Value}
    (hle : Ctx.Le Γ₀ Φ) (hc : CollapseCtx Θ Φ γ)
    (hcol : ∀ {a b : Option Lifetime}, LftLe Φ a b →
      LftLe Θ (collapseLft Φ γ a) (collapseLft Φ γ b))
    (hβ : ∀ β ∈ βs, β ∉ Γ₀.live) (hfix : ∀ x, x ∉ βs → ρ x = x)
    (hsat : Φ.SatisfiesList (LftOptConstraint.substLifetimes ρ C))
    (hγ'₀ : γ' ∉ Γ₀.live) (hγ'β : γ' ∉ βs)
    (hβτ : ∀ β ∈ βs, β ∉ τ.lifetimes) (hγ'τ : γ' ∉ τ.lifetimes)
    (hw : τ.WellFormed D Δ)
    (h : Forgettable D Δ ((Γ₀.extend βs C).freshBelow γ') ∅ inside
      ((τ.endDeadLifetimes (Γ₀.extend βs C)).mapOptLifetimesNoLayout
        (fun a => some (a.getD γ')))) :
    Forgettable D Δ Θ ∅ inside (τ.collapse Φ γ) := by
  set Γ' := Γ₀.extend βs C with hΓ'
  have hβΦ : ∀ β ∈ βs, β ∉ Φ.live := fun β hβ' hl => by
    rcases hle.2 β (hβ β hβ') with ⟨hn⟩
    exact hn hl
  have hmΦ : LftRenMorphism ρ (Φ.extend βs C) Φ := LftCtx.extend_renMorphism hβΦ hfix hsat
  have hext : Ctx.Le Γ' (Φ.extend βs C) := hle.extend hβ C
  have hm : LftRenMorphism ρ Γ' Φ :=
    ⟨fun c hc' => hmΦ.lftLe (hext.1 c hc'), fun x hx => hmΦ.lftDead (hext.2 x hx)⟩
  let cL : Lifetime → Lifetime := fun y => (collapseLft Φ γ (some y)).getD γ
  have hcL : ∀ y, some (cL y) = collapseLft Φ γ (some y) := by
    intro y
    rcases CollapseCtx.collapse_cases Φ γ (some y) with hy | ⟨z, hy, -⟩
    · simp only [cL, hy, Option.getD_some]
    · simp only [cL, hy, Option.getD_some]
  let σ : Lifetime → Lifetime := fun x => if x = γ' then γ else cL (ρ x)
  have hσγ' : σ γ' = γ := by simp [σ]
  have hσne : ∀ x, x ≠ γ' → σ x = cL (ρ x) := fun x hx => by simp [σ, hx]
  have hlive' : ∀ x, x ∈ Γ'.live → x ≠ γ' := by
    intro x hx hxγ
    subst hxγ
    rcases live_extend_subset hx with h' | h'
    · exact hγ'₀ h'
    · exact hγ'β h'
  -- `γ` is below every collapsed lifetime
  have hγc : ∀ a, LftLe Θ (some γ) (collapseLft Φ γ a) := by
    intro a
    rcases CollapseCtx.collapse_cases Φ γ a with ha | ⟨z, ha, hz⟩
    · rw [ha]; exact .refl rfl
    · rw [ha]; exact hc.below z hz
  have hσ : ∀ c ∈ ((Γ₀.extend βs C).freshBelow γ').constraints,
      LftLe Θ (some (σ c.shorter)) (some (σ c.longer)) := by
    intro c hc'
    rcases Finset.mem_union.mp hc' with hc' | hc'
    · have hv := Γ'.liveValid c hc'
      rw [hσne _ (hlive' _ hv.1), hσne _ (hlive' _ hv.2), hcL, hcL]
      exact hcol (hm.le c hc')
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc'
      simp only
      rw [hσγ', hσne _ (hlive' _ hy), hcL]
      exact hγc _
  have hγ'Ξ : γ' ∈ ((Γ₀.extend βs C).freshBelow γ').live :=
    LftCtx.mem_freshBelow_live.mpr (.inl rfl)
  let h₁ : Option Lifetime → Option Lifetime := fun a =>
    some ((if LftDead Γ' a then none else a).getD γ')
  have hτ' : (τ.endDeadLifetimes Γ').mapOptLifetimesNoLayout (fun a => some (a.getD γ')) =
      τ.mapOptLifetimesNoLayout h₁ := by
    unfold Value.endDeadLifetimes
    rw [Value.mapOptLifetimesNoLayout_comp]
    rfl
  rw [hτ'] at h
  have hkeepγ' : (keepIn ((Γ₀.extend βs C).freshBelow γ').live (some γ')).map σ = some γ := by
    simp only [keepIn, Option.bind_some, if_pos hγ'Ξ, Option.map_some, hσγ']
  refine Forgettable.collapse_of_inst hD σ hσ ?_ ?_ hw h
  · have : h₁ none = some γ' := by simp [h₁, LftDead.empty]
    rw [this, hkeepγ', collapseLft_none]
  · intro x hx
    have hxβ : x ∉ βs := fun h' => hβτ x h' hx
    have hxγ' : x ≠ γ' := fun h' => hγ'τ (h' ▸ hx)
    by_cases hd : LftDead Γ' (some x)
    · have : h₁ (some x) = some γ' := by simp [h₁, hd]
      rw [this, hkeepγ']
      have hxl : ¬ LftLive Γ' x := fun hl => by rcases hd with ⟨hn⟩; exact hn hl
      have hdΦ : LftDead Φ (some (ρ x)) := hm.dead x hxl
      rw [hfix x hxβ] at hdΦ
      exact (collapseLft_of_dead hdΦ).symm
    · have : h₁ (some x) = some x := by simp [h₁, hd]
      have hxl : x ∈ Γ'.live := by by_contra hn; exact hd (.mem hn)
      have hxΞ : x ∈ ((Γ₀.extend βs C).freshBelow γ').live :=
        LftCtx.mem_freshBelow_live.mpr (.inr hxl)
      rw [this]
      simp only [keepIn, Option.bind_some, if_pos hxΞ, Option.map_some]
      rw [hσne x hxγ', hfix x hxβ, hcL]

/-- `Forgettable.collapse_of_gammaClause_typing` in the shape of the call: the call lifetimes
    `α⃗` satisfy `open(α⃗, C₀)` in the typing context `Φ` (F-inst on the pin of the pointer). -/
theorem Forgettable.collapse_of_gammaClause_typing_at {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ₀ Θ Φ : LftCtx} {γ γ' : Lifetime} {βs αs : List Lifetime}
    {C₀ : List LftVarConstraint} {inside : Bool} {τ : Value}
    (hle : Ctx.Le Γ₀ Φ) (hc : CollapseCtx Θ Φ γ)
    (hcol : ∀ {a b : Option Lifetime}, LftLe Φ a b →
      LftLe Θ (collapseLft Φ γ a) (collapseLft Φ γ b))
    (hnd : βs.Nodup) (hlen : βs.length = αs.length) (hβ : ∀ β ∈ βs, β ∉ Γ₀.live)
    (hβC : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C₀)
    (hsat : Φ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C₀))
    (hγ'₀ : γ' ∉ Γ₀.live) (hγ'β : γ' ∉ βs)
    (hβτ : ∀ β ∈ βs, β ∉ τ.lifetimes) (hγ'τ : γ' ∉ τ.lifetimes)
    (hw : τ.WellFormed D Δ)
    (h : Forgettable D Δ
      ((Γ₀.extend βs (LftVarConstraint.openFree (βs.map some) C₀)).freshBelow γ') ∅ inside
      ((τ.endDeadLifetimes (Γ₀.extend βs (LftVarConstraint.openFree (βs.map some) C₀))).mapOptLifetimesNoLayout
        (fun a => some (a.getD γ')))) :
    Forgettable D Δ Θ ∅ inside (τ.collapse Φ γ) := by
  obtain ⟨ρ, hmap, hfix⟩ := exists_rename_list hnd hlen
  have hsat' : Φ.SatisfiesList (LftOptConstraint.substLifetimes ρ
      (LftVarConstraint.openFree (βs.map some) C₀)) := by
    rw [LftVarConstraint.substLifetimes_openFree, hmap,
      LftVarConstraint.substLifetimes_eq_self fun x hx => hfix x fun hxβ => hβC x hxβ hx]
    exact hsat
  exact Forgettable.collapse_of_gammaClause_typing hD hle hc hcol hβ hfix hsat' hγ'₀ hγ'β hβτ
    hγ'τ hw h

end BorrowCheck.BC

end
