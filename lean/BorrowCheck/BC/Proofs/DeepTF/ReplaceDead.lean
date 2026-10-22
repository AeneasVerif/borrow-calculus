/-
  BorrowCheck.BC.Proofs.DeepTF.ReplaceDead — deep trans-free derivations between callable
  well-formed types, mapped along `replace_dead(Γ, γ, ·)` into `Γ.freshBelow γ`
  (`SubtypeDTF.replaceDead`, `SharedDTF.replaceDead`, and their variance-indexed forms; on
  height certificates at the same height, `SubtypeDTFH.replaceDead` etc., as the headers of
  the cut need). Proof-only. The instantiation of a declared type at replaced arguments
  (`TypeDecl.replArgs`, `Value.substDecl_mapOpt_repl`), `fnCx`, `fnFx`,
  `Value.substDecl_fnPtr_eq`, `fnPtr_inst_rw`, `Value.Callable.tyVarCallable_of_mem` and
  `fresh_split`/`fresh_join` moved to `VarianceFnPtr.lean`, for the core variance transport.

  Between callable endpoints no rule with a `dead` premise applies (those rules relate
  loans, bottoms or symbolic values), and an ordering `Γ ⊢ α ≤ β` maps to
  `Γ.freshBelow γ ⊢ φ(α) ≤ φ(β)` (`LftLe.replaceDead`). A nested function pointer reuses
  its own premises (`fnPtr_replaceDead_prems`): its replaced components only carry
  lifetimes live in `Γ.freshBelow γ`, which a second replacement leaves unchanged, and the
  premises are weakened by the second fresh lifetime.

  The renaming of a deep shared derivation (`SharedDTF.renameU`) and the deep
  function-pointer rule from one opening (`SharedDTF.fnPtr_of_at`) were moved here from
  `DeepTF/Completeness.lean`.
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.Basic
public import BorrowCheck.BC.Proofs.ReplaceDeadSubst

@[expose] public section

namespace BorrowCheck.BC

/-- Renaming the lifetimes of a deep trans-free shared derivation. -/
theorem SharedDTF.renameU {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value}
    (ρ : Equiv.Perm Lifetime) (h : SharedDTF D Δ Γ v w) :
    SharedDTF D Δ (Γ.substLifetimes ρ) (v.substLifetimes ρ) (w.substLifetimes ρ) :=
  have ⟨_, h⟩ := h.hasHeight
  (h.rename ρ).erase

/-- A shared function-pointer comparison at one fresh choice `(γ₀, β⃗, δ₀)` (the premises of
    `SharedSubtype-FnPtr`, with the instantiation `ι⃗`) gives the deep, cofinite rule: the
    premises are renamed to every other fresh choice (`fnPtr_deep_of_at`). -/
theorem SharedDTF.fnPtr_of_at {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {n n' : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value} {γ₀ δ₀ : Lifetime}
    {βs ιs : List Lifetime}
    (hcs : (Value.fnPtr n C τs τ).Callable D Δ)
    (hcs' : (Value.fnPtr n' C' τs' τ').Callable D Δ)
    (hw' : (Value.fnPtr n' C' τs' τ').WellFormed D Δ) (hlen : τs.length = τs'.length)
    (hγ : γ₀ ∉ Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n' C' τs' τ').allLifetimes)
    (hfr : Fresh n' βs ((Γ.freshBelow γ₀).lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n' C' τs' τ').allLifetimes))
    (hδ : δ₀ ∉ ((Γ.freshBelow γ₀).extend βs (LftVarConstraint.openFree (βs.map some)
      (LftVarConstraint.mapFree (Γ.substDead γ₀) C'))).lifetimes ∪
      (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n' C' τs' τ').allLifetimes)
    (hc : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ₀) C')) ∧
      ιs.length = n ∧
      (∀ ι ∈ ιs, LftLive (((Γ.freshBelow γ₀).extend βs (LftVarConstraint.openFree
        (βs.map some) (LftVarConstraint.mapFree (Γ.substDead γ₀) C'))).freshBelow δ₀) ι) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ₀) C)) ∧
      (((Γ.freshBelow γ₀).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ₀) C'))).freshBelow δ₀).SatisfiesList
        (LftVarConstraint.openFree (ιs.map some) (LftVarConstraint.mapFree (Γ.substDead γ₀) C)))
    (hs : ∀ k (hk : k < τs.length),
      SharedDTF D Δ (((Γ.freshBelow γ₀).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ₀) C'))).freshBelow δ₀)
        ((τs'[k].mapOptLifetimes (Γ.substDead γ₀)).openBody (βs.map some))
        ((τs[k].mapOptLifetimes (Γ.substDead γ₀)).openBody (ιs.map some)))
    (ht : SharedDTF D Δ (((Γ.freshBelow γ₀).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ₀) C'))).freshBelow δ₀)
        ((τ.mapOptLifetimes (Γ.substDead γ₀)).openBody (ιs.map some))
        ((τ'.mapOptLifetimes (Γ.substDead γ₀)).openBody (βs.map some))) :
    SharedDTF D Δ Γ (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ') := by
  obtain ⟨ιf, hc', hs', hr'⟩ := fnPtr_deep_of_at (R := SharedDTF D Δ)
    (fun ρ h => h.renameU ρ) rfl rfl hlen hγ hfr hδ hc hs ht ∅
  exact .fnPtr rfl rfl hcs hcs' hlen ∅ ιf hc' hs' hr' hw'

/-- The opened components of a well-formed function pointer whose free lifetimes are
    mapped by `g` are well formed. -/
theorem Value.fnPtr_mapOpt_open_WF {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (g : Option Lifetime → Option Lifetime) (hw : (Value.fnPtr n C τs τ).WellFormed D Δ)
    {βs : List Lifetime} (hβ : βs.length = n) :
    (∀ τ₀ ∈ τs, ((τ₀.mapOptLifetimes g).openBody (βs.map some)).WellFormed D Δ) ∧
      ((τ.mapOptLifetimes g).openBody (βs.map some)).WellFormed D Δ := by
  have hwm := hw.mapOpt hD g
  have he : (Value.fnPtr n C τs τ).mapOptLifetimes g = Value.fnPtr n
      (LftVarConstraint.mapFree g C) (τs.map (Value.mapOptLifetimes g))
      (τ.mapOptLifetimes g) := by
    simp [Value.mapOptLifetimes]
  rw [he] at hwm
  obtain ⟨-, hs, hr⟩ := hwm.fnPtr_at hD hβ
  exact ⟨fun τ₀ h₀ => hs _ (List.mem_map_of_mem h₀), hr⟩

/-- Renaming the lifetimes of a deep trans-free derivation. -/
theorem SubtypeDTF.renameU {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v w : Value}
    (ρ : Equiv.Perm Lifetime) (h : SubtypeDTF D Δ Γ Α v w) :
    SubtypeDTF D Δ (Γ.substLifetimes ρ) (Α.image (Option.map ρ)) (v.substLifetimes ρ)
      (w.substLifetimes ρ) :=
  have ⟨_, h⟩ := h.hasHeight
  (h.rename ρ).erase

/-- The premises of a deep function-pointer comparison (any renaming-invariant judgement `P`)
    hold at *every* fresh choice `(γ, β⃗, δ)`, not only at those avoiding the cofinite set
    `L` of the rule: they are renamed from a choice avoiding `L` (`fnPtr_deep_of_at`). -/
theorem fnPtr_prem_all {P : LftCtx → Value → Value → Prop}
    (hP : ∀ {Θ : LftCtx} {a b : Value} (ρ : Equiv.Perm Lifetime), P Θ a b →
      P (Θ.substLifetimes ρ) (a.substLifetimes ρ) (b.substLifetimes ρ))
    {Γ : LftCtx} {v w : Value} {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value} (hv : v = .fnPtr n C τs τ)
    (hw : w = .fnPtr n' C' τs' τ') (hlen : τs.length = τs'.length) (L : Finset Lifetime)
    (ιf : Lifetime → List Lifetime → Lifetime → List Lifetime)
    (hc : (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n' βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v.allLifetimes ∪ w.allLifetimes →
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C')) ∧
        (ιf γ βs δ).length = n ∧
        (∀ ι ∈ ιf γ βs δ, LftLive (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ) ι) ∧
        LftVarConstraint.Closed (LftVarConstraint.openBody ((ιf γ βs δ).map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C)) ∧
        (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ).SatisfiesList
          (LftVarConstraint.openFree ((ιf γ βs δ).map some)
            (LftVarConstraint.mapFree (Γ.substDead γ) C))))
    (hs : (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n' βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v.allLifetimes ∪ w.allLifetimes →
        ∀ k (hk : k < τs.length),
        P (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ)
          ((τs'[k].mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
          ((τs[k].mapOptLifetimes (Γ.substDead γ)).openBody ((ιf γ βs δ).map some))))
    (hr : (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n' βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v.allLifetimes ∪ w.allLifetimes →
        P (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ)
          ((τ.mapOptLifetimes (Γ.substDead γ)).openBody ((ιf γ βs δ).map some))
          ((τ'.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some)))) :
    ∃ ιf' : Lifetime → List Lifetime → Lifetime → List Lifetime,
      (∀ γ, γ ∉ ∅ ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n' βs (∅ ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        ∀ δ, δ ∉ ∅ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v.allLifetimes ∪ w.allLifetimes →
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C')) ∧
        (ιf' γ βs δ).length = n ∧
        (∀ ι ∈ ιf' γ βs δ, LftLive (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ) ι) ∧
        LftVarConstraint.Closed (LftVarConstraint.openBody ((ιf' γ βs δ).map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C)) ∧
        (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ).SatisfiesList
          (LftVarConstraint.openFree ((ιf' γ βs δ).map some)
            (LftVarConstraint.mapFree (Γ.substDead γ) C))) ∧
      (∀ γ, γ ∉ ∅ ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n' βs (∅ ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        ∀ δ, δ ∉ ∅ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v.allLifetimes ∪ w.allLifetimes →
        ∀ k (hk : k < τs.length),
        P (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ)
          ((τs'[k].mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
          ((τs[k].mapOptLifetimes (Γ.substDead γ)).openBody ((ιf' γ βs δ).map some))) ∧
      (∀ γ, γ ∉ ∅ ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n' βs (∅ ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        ∀ δ, δ ∉ ∅ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v.allLifetimes ∪ w.allLifetimes →
        P (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ)
          ((τ.mapOptLifetimes (Γ.substDead γ)).openBody ((ιf' γ βs δ).map some))
          ((τ'.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))) := by
  obtain ⟨γ₀, hγ₀⟩ := Lifetime.exists_fresh (L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes)
  obtain ⟨β₀, hβ₀⟩ := Fresh.exists (L ∪ (Γ.freshBelow γ₀).lifetimes ∪ v.allLifetimes ∪
    w.allLifetimes) n'
  obtain ⟨δ₀, hδ₀⟩ := Lifetime.exists_fresh (L ∪ ((Γ.freshBelow γ₀).extend β₀
    (LftVarConstraint.openFree (β₀.map some) (LftVarConstraint.mapFree (Γ.substDead γ₀) C'))).lifetimes ∪
    v.allLifetimes ∪ w.allLifetimes)
  exact fnPtr_deep_of_at hP hv hw hlen
    (fun hm => hγ₀ (by simp only [Finset.mem_union] at hm ⊢; tauto))
    (hβ₀.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
    (fun hm => hδ₀ (by simp only [Finset.mem_union] at hm ⊢; tauto))
    (hc γ₀ hγ₀ β₀ hβ₀ δ₀ hδ₀) (hs γ₀ hγ₀ β₀ hβ₀ δ₀ hδ₀) (hr γ₀ hγ₀ β₀ hβ₀ δ₀ hδ₀) ∅

/-- `Γ'''` along a weakening except on `Z` of `Γ''` that kills no live lifetime: the same
    fresh `δ` is opened below the live lifetimes on both sides. -/
theorem Ctx.LeExcept.freshBelow_both {Z : Finset Lifetime} {Γ Γ' : LftCtx}
    (h : Ctx.LeExcept Z Γ Γ') (hlive : ∀ l ∈ Γ.live, l ∈ Γ'.live) {δ : Lifetime}
    (hδΓ : δ ∉ Γ.live) :
    Ctx.LeExcept Z (Γ.freshBelow δ) (Γ'.freshBelow δ) := by
  refine ⟨fun c hc => ?_, fun x hx hl => ?_⟩
  · rcases Finset.mem_union.mp hc with hc' | hc'
    · refine (Ctx.LeExcept.freshBelow_self Γ' δ).lftLe (h.1 c hc') fun z hz he => ?_
      rw [Finset.mem_singleton] at hz
      rw [hz] at he
      exact hδΓ (by rw [← Option.some.inj he]; exact (Γ.liveValid c hc').1)
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc'
      exact .assum (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, hlive l hl, rfl⟩))
  · have hxδ : x ≠ δ := fun he => hl (by rw [he]; exact Finset.mem_insert_self _ _)
    have hxΓ : ¬ LftLive Γ x := fun h' => hl (Finset.mem_insert_of_mem h')
    refine (Ctx.LeExcept.freshBelow_self Γ' δ).lftDead (h.2 x hx hxΓ) fun z hz he => ?_
    rw [Finset.mem_singleton] at hz
    rw [hz] at he
    exact hxδ (Option.some.inj he)

/-- **The nested function-pointer case of the transport** (any judgement `P` weakening along
    a fresh lifetime). The premises of a deep comparison of `v₀ = fn…` and `v₁` at the
    choice `(γ, β⃗, δ)` are those of the comparison of `replace_dead(Γ, γ, v₀)` and
    `replace_dead(Γ, γ, v₁)` in `Γ' = Γ.freshBelow γ` at the choice `(γ₂, β⃗, δ)`, with the
    same instantiation: the second replacement is the identity on the replaced types
    (`LftCtx.substDead_freshBelow_idem`), and the premise context at `γ₂` weakens the one at
    `γ` except on the fresh `γ₂`. -/
theorem fnPtr_replaceDead_prems (P : LftCtx → Value → Value → Prop)
    (hW : ∀ (X X' : LftCtx) (z : Lifetime) (a b : Value), P X a b → Ctx.LeExcept {z} X X' →
      z ∉ X.live → z ∉ a.allLifetimes → z ∉ b.allLifetimes → P X' a b)
    {Γ : LftCtx} {m m' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value}
    {τ τ' : Value} (hlen : τs.length = τs'.length)
    (ιf : Lifetime → List Lifetime → Lifetime → List Lifetime)
    (hsat : (∀ γ, γ ∉ ∅ ∪ Γ.lifetimes ∪ (Value.fnPtr m C τs τ).allLifetimes ∪ (Value.fnPtr m' C' τs' τ').allLifetimes → ∀ βs,
        Fresh m' βs (∅ ∪ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr m C τs τ).allLifetimes ∪ (Value.fnPtr m' C' τs' τ').allLifetimes) →
        ∀ δ, δ ∉ ∅ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          (Value.fnPtr m C τs τ).allLifetimes ∪ (Value.fnPtr m' C' τs' τ').allLifetimes →
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C')) ∧
        (ιf γ βs δ).length = m ∧
        (∀ ι ∈ ιf γ βs δ, LftLive (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ) ι) ∧
        LftVarConstraint.Closed (LftVarConstraint.openBody ((ιf γ βs δ).map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C)) ∧
        (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ).SatisfiesList
          (LftVarConstraint.openFree ((ιf γ βs δ).map some)
            (LftVarConstraint.mapFree (Γ.substDead γ) C))))
    (hs : (∀ γ, γ ∉ ∅ ∪ Γ.lifetimes ∪ (Value.fnPtr m C τs τ).allLifetimes ∪ (Value.fnPtr m' C' τs' τ').allLifetimes → ∀ βs,
        Fresh m' βs (∅ ∪ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr m C τs τ).allLifetimes ∪ (Value.fnPtr m' C' τs' τ').allLifetimes) →
        ∀ δ, δ ∉ ∅ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          (Value.fnPtr m C τs τ).allLifetimes ∪ (Value.fnPtr m' C' τs' τ').allLifetimes →
        ∀ k (hk : k < τs.length),
        P (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ)
          ((τs'[k].mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
          ((τs[k].mapOptLifetimes (Γ.substDead γ)).openBody ((ιf γ βs δ).map some))))
    (ht : (∀ γ, γ ∉ ∅ ∪ Γ.lifetimes ∪ (Value.fnPtr m C τs τ).allLifetimes ∪ (Value.fnPtr m' C' τs' τ').allLifetimes → ∀ βs,
        Fresh m' βs (∅ ∪ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr m C τs τ).allLifetimes ∪ (Value.fnPtr m' C' τs' τ').allLifetimes) →
        ∀ δ, δ ∉ ∅ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          (Value.fnPtr m C τs τ).allLifetimes ∪ (Value.fnPtr m' C' τs' τ').allLifetimes →
        P (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ)
          ((τ.mapOptLifetimes (Γ.substDead γ)).openBody ((ιf γ βs δ).map some))
          ((τ'.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))))
    {γ : Lifetime} (hγ : γ ∉ Γ.lifetimes ∪ (Value.fnPtr m C τs τ).allLifetimes ∪
      (Value.fnPtr m' C' τs' τ').allLifetimes)
    {γ₂ : Lifetime} (hγ₂ : γ₂ ∉ (Γ.freshBelow γ).lifetimes ∪
      ((Value.fnPtr m C τs τ).mapOptLifetimes (Γ.substDead γ)).allLifetimes ∪
      ((Value.fnPtr m' C' τs' τ').mapOptLifetimes (Γ.substDead γ)).allLifetimes)
    {βs : List Lifetime} (hfr : Fresh m' βs ((Value.fnPtr m C τs τ).allLifetimes ∪
      (Value.fnPtr m' C' τs' τ').allLifetimes ∪ ((Γ.freshBelow γ).freshBelow γ₂).lifetimes ∪
      ((Value.fnPtr m C τs τ).mapOptLifetimes (Γ.substDead γ)).allLifetimes ∪
      ((Value.fnPtr m' C' τs' τ').mapOptLifetimes (Γ.substDead γ)).allLifetimes))
    {δ : Lifetime} (hδ : δ ∉ (Value.fnPtr m C τs τ).allLifetimes ∪
      (Value.fnPtr m' C' τs' τ').allLifetimes ∪
      (((Γ.freshBelow γ).freshBelow γ₂).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree ((Γ.freshBelow γ).substDead γ₂)
          (LftVarConstraint.mapFree (Γ.substDead γ) C')))).lifetimes ∪
      ((Value.fnPtr m C τs τ).mapOptLifetimes (Γ.substDead γ)).allLifetimes ∪
      ((Value.fnPtr m' C' τs' τ').mapOptLifetimes (Γ.substDead γ)).allLifetimes) :
    (LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
        (LftVarConstraint.mapFree ((Γ.freshBelow γ).substDead γ₂)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))) ∧
      (ιf γ βs δ).length = m ∧
      (∀ ι ∈ ιf γ βs δ, LftLive ((((Γ.freshBelow γ).freshBelow γ₂).extend βs
        (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree ((Γ.freshBelow γ).substDead γ₂)
            (LftVarConstraint.mapFree (Γ.substDead γ) C')))).freshBelow δ) ι) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody ((ιf γ βs δ).map some)
        (LftVarConstraint.mapFree ((Γ.freshBelow γ).substDead γ₂)
          (LftVarConstraint.mapFree (Γ.substDead γ) C))) ∧
      ((((Γ.freshBelow γ).freshBelow γ₂).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree ((Γ.freshBelow γ).substDead γ₂)
          (LftVarConstraint.mapFree (Γ.substDead γ) C')))).freshBelow δ).SatisfiesList
        (LftVarConstraint.openFree ((ιf γ βs δ).map some)
          (LftVarConstraint.mapFree ((Γ.freshBelow γ).substDead γ₂)
            (LftVarConstraint.mapFree (Γ.substDead γ) C)))) ∧
    (∀ k (hk : k < τs.length),
      P ((((Γ.freshBelow γ).freshBelow γ₂).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree ((Γ.freshBelow γ).substDead γ₂)
          (LftVarConstraint.mapFree (Γ.substDead γ) C')))).freshBelow δ)
        (((τs'[k].mapOptLifetimes (Γ.substDead γ)).mapOptLifetimes
          ((Γ.freshBelow γ).substDead γ₂)).openBody (βs.map some))
        (((τs[k].mapOptLifetimes (Γ.substDead γ)).mapOptLifetimes
          ((Γ.freshBelow γ).substDead γ₂)).openBody ((ιf γ βs δ).map some))) ∧
    P ((((Γ.freshBelow γ).freshBelow γ₂).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree ((Γ.freshBelow γ).substDead γ₂)
          (LftVarConstraint.mapFree (Γ.substDead γ) C')))).freshBelow δ)
      (((τ.mapOptLifetimes (Γ.substDead γ)).mapOptLifetimes
        ((Γ.freshBelow γ).substDead γ₂)).openBody ((ιf γ βs δ).map some))
      (((τ'.mapOptLifetimes (Γ.substDead γ)).mapOptLifetimes
        ((Γ.freshBelow γ).substDead γ₂)).openBody (βs.map some)) := by
  have hidC : ∀ C₀ : List LftVarConstraint,
      LftVarConstraint.mapFree ((Γ.freshBelow γ).substDead γ₂)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₀) =
      LftVarConstraint.mapFree (Γ.substDead γ) C₀ := fun C₀ => by
    rw [LftVarConstraint.mapFree_comp]
    exact congrArg (fun g => LftVarConstraint.mapFree g C₀)
      (funext fun a => Γ.substDead_freshBelow_idem γ γ₂ a)
  simp only [hidC, Value.replaceDead_freshBelow_idem] at hδ ⊢
  set E := LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree (Γ.substDead γ) C')
    with hE
  have hγ' : γ ∉ ∅ ∪ Γ.lifetimes ∪ (Value.fnPtr m C τs τ).allLifetimes ∪
      (Value.fnPtr m' C' τs' τ').allLifetimes := by
    rw [Finset.empty_union]; exact hγ
  have hβ₁ : Fresh m' βs (∅ ∪ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr m C τs τ).allLifetimes ∪
      (Value.fnPtr m' C' τs' τ').allLifetimes) := hfr.mono fun x hx => by
    have h := @LftCtx.lifetimes_subset_freshBelow (Γ.freshBelow γ) γ₂ x
    simp only [Finset.mem_union, Finset.notMem_empty, false_or] at hx ⊢
    tauto
  -- the closedness of the target constraints, at an auxiliary `δ₀`
  obtain ⟨δ₀, hδ₀⟩ := Lifetime.exists_fresh (∅ ∪ ((Γ.freshBelow γ).extend βs E).lifetimes ∪
    (Value.fnPtr m C τs τ).allLifetimes ∪ (Value.fnPtr m' C' τs' τ').allLifetimes)
  have hcl' := (hsat γ hγ' βs hβ₁ δ₀ hδ₀).1
  have hcl₂ : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
      (LftVarConstraint.mapFree ((Γ.freshBelow γ).substDead γ₂)
        (LftVarConstraint.mapFree (Γ.substDead γ) C'))) := by
    rw [hidC]; exact hcl'
  have hnew : ∀ x, x ∈ ((Γ.freshBelow γ).freshBelow γ₂).live ∨ x ∈ βs →
      x ∈ (((Γ.freshBelow γ).freshBelow γ₂).extend βs E).live := fun x hx => by
    have := LftCtx.mem_extend_replaced_live hcl₂ hx
    rwa [hidC] at this
  have hlv : ∀ x ∈ ((Γ.freshBelow γ).extend βs E).live,
      x ∈ (((Γ.freshBelow γ).freshBelow γ₂).extend βs E).live := fun x hx => by
    rcases LftCtx.mem_extend_live hx with h | h
    · exact hnew x (Or.inl (Finset.mem_insert_of_mem h))
    · exact hnew x (Or.inr h)
  have hLv : ∀ (Θ : LftCtx) x, x ∈ Θ.live → x ∈ Θ.lifetimes := fun Θ x hx => by
    simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hx)
  simp only [Finset.mem_union, not_or] at hδ
  obtain ⟨⟨⟨⟨hδv, hδw⟩, hδΓ⟩, -⟩, -⟩ := hδ
  have hδo : δ ∉ ((Γ.freshBelow γ).extend βs E).live := fun hm => hδΓ (hLv _ _ (hlv δ hm))
  have hδ₁ : δ ∉ ∅ ∪ ((Γ.freshBelow γ).extend βs E).lifetimes ∪
      (Value.fnPtr m C τs τ).allLifetimes ∪ (Value.fnPtr m' C' τs' τ').allLifetimes := by
    simp only [Finset.mem_union, Finset.notMem_empty, false_or, not_or]
    exact ⟨⟨fun hm => hδo (LftCtx.mem_live_of_mem_lifetimes hm), hδv⟩, hδw⟩
  have hδγ₂ : δ ≠ γ₂ := fun he => hδΓ (hLv _ _ (hnew δ (Or.inl (by
    rw [he]; exact Finset.mem_insert_self _ _))))
  obtain ⟨-, hιlen, hιl, hclι, hsat₀⟩ := hsat γ hγ' βs hβ₁ δ hδ₁
  -- the weakening by the fresh `γ₂`
  obtain ⟨hC₁, hτs₁, hτ₁⟩ := Value.allLifetimes_fnPtr_components (n := m')
    (C := LftVarConstraint.mapFree (Γ.substDead γ) C')
    (τs := τs'.map (Value.mapOptLifetimes (Γ.substDead γ)))
    (τ := τ'.mapOptLifetimes (Γ.substDead γ))
  obtain ⟨hC₀, hτs₀, hτ₀⟩ := Value.allLifetimes_fnPtr_components (n := m)
    (C := LftVarConstraint.mapFree (Γ.substDead γ) C)
    (τs := τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
    (τ := τ.mapOptLifetimes (Γ.substDead γ))
  have hv₀ : (Value.fnPtr m C τs τ).mapOptLifetimes (Γ.substDead γ) =
      Value.fnPtr m (LftVarConstraint.mapFree (Γ.substDead γ) C)
        (τs.map (Value.mapOptLifetimes (Γ.substDead γ))) (τ.mapOptLifetimes (Γ.substDead γ)) := by
    simp [Value.mapOptLifetimes]
  have hv₁ : (Value.fnPtr m' C' τs' τ').mapOptLifetimes (Γ.substDead γ) =
      Value.fnPtr m' (LftVarConstraint.mapFree (Γ.substDead γ) C')
        (τs'.map (Value.mapOptLifetimes (Γ.substDead γ))) (τ'.mapOptLifetimes (Γ.substDead γ)) := by
    simp [Value.mapOptLifetimes]
  rw [hv₀, hv₁] at hγ₂
  have hγ₂Γ : γ₂ ∉ (Γ.freshBelow γ).lifetimes := fun hm => hγ₂ (by
    simp only [Finset.mem_union]; exact .inl (.inl hm))
  have hγ₂v₀ : ∀ x ∈ (Value.fnPtr m (LftVarConstraint.mapFree (Γ.substDead γ) C)
      (τs.map (Value.mapOptLifetimes (Γ.substDead γ))) (τ.mapOptLifetimes (Γ.substDead γ))).allLifetimes,
      x ≠ γ₂ := fun x hx he => hγ₂ (by
    subst he; simp only [Finset.mem_union]; exact .inl (.inr hx))
  have hγ₂v₁ : ∀ x ∈ (Value.fnPtr m' (LftVarConstraint.mapFree (Γ.substDead γ) C')
      (τs'.map (Value.mapOptLifetimes (Γ.substDead γ))) (τ'.mapOptLifetimes (Γ.substDead γ))).allLifetimes,
      x ≠ γ₂ := fun x hx he => hγ₂ (by
    subst he; simp only [Finset.mem_union]; exact .inr hx)
  have hγ₂β : γ₂ ∉ βs := fun hm => hfr.not_mem hm (by
    simp only [Finset.mem_union]
    exact .inl (.inl (.inr (LftCtx.mem_lifetimes_freshBelow _ γ₂))))
  have hβΓ : ∀ β ∈ βs, β ∉ (Γ.freshBelow γ).live := fun β hb hm => hfr.not_mem hb (by
    simp only [Finset.mem_union]
    exact .inl (.inl (.inr (LftCtx.lifetimes_subset_freshBelow _ γ₂
      (LftCtx.live_sub_lifetimes _ β hm)))))
  have hle : Ctx.LeExcept {γ₂} ((Γ.freshBelow γ).extend βs E)
      (((Γ.freshBelow γ).freshBelow γ₂).extend βs E) := by
    refine (Ctx.LeExcept.freshBelow_self _ γ₂).extend hβΓ fun c hc => ?_
    have hav : ∀ a : Option Lifetime, (c.shorter = a ∨ c.longer = a) → LftAvoids {γ₂} a := by
      intro a ha z hz he
      rw [Finset.mem_singleton] at hz
      subst hz he
      rcases LftVarConstraint.mem_openFree hc ha with h | h
      · exact hγ₂v₁ _ (hC₁ _ h) rfl
      · exact hγ₂β h
    exact ⟨hav _ (.inl rfl), hav _ (.inr rfl)⟩
  have hle₃ := hle.freshBelow_both hlv hδo
  have hγ₂o : γ₂ ∉ (((Γ.freshBelow γ).extend βs E).freshBelow δ).live := fun hm => by
    rcases Finset.mem_insert.mp hm with h | h
    · exact hδγ₂ h.symm
    · rcases LftCtx.mem_extend_live h with h | h
      · exact hγ₂Γ (LftCtx.live_sub_lifetimes _ _ h)
      · exact hγ₂β h
  have hιγ₂ : γ₂ ∉ ιf γ βs δ := fun hm => hγ₂o (hιl _ hm)
  have hopen : ∀ (x : Value) (l : List Lifetime), (∀ y ∈ x.allLifetimes, y ≠ γ₂) → γ₂ ∉ l →
      γ₂ ∉ (x.openBody (l.map some)).allLifetimes := fun x l hx hl hm => by
    rcases Value.mem_allLifetimes_openBody hm with h | h
    · exact hx _ h rfl
    · exact hl h
  refine ⟨⟨hcl', hιlen, fun ι hι => ?_, hclι, fun c hc => ?_⟩, fun k hk => ?_, ?_⟩
  · rcases Finset.mem_insert.mp (hιl ι hι) with h | h
    · rw [h]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hlv ι h)
  · refine hle₃.lftLe (hsat₀ c hc) fun z hz he => ?_
    rw [Finset.mem_singleton] at hz
    subst hz
    rcases LftVarConstraint.mem_openFree hc (.inl he) with h | h
    · exact hγ₂v₀ _ (hC₀ _ h) rfl
    · exact hιγ₂ h
  · refine hW _ _ γ₂ _ _ (hs γ hγ' βs hβ₁ δ hδ₁ k hk) hle₃ hγ₂o
      (hopen _ _ (fun y hy => hγ₂v₁ _ (hτs₁ _ (List.mem_map_of_mem (List.getElem_mem _)) y hy)) hγ₂β)
      (hopen _ _ (fun y hy => hγ₂v₀ _ (hτs₀ _ (List.mem_map_of_mem (List.getElem_mem hk)) y hy))
        hιγ₂)
  · exact hW _ _ γ₂ _ _ (ht γ hγ' βs hβ₁ δ hδ₁) hle₃ hγ₂o
      (hopen _ _ (fun y hy => hγ₂v₀ _ (hτ₀ y hy)) hιγ₂)
      (hopen _ _ (fun y hy => hγ₂v₁ _ (hτ₁ y hy)) hγ₂β)

/-! ### Transport of derivations between callable types along `replace_dead` -/

/-- The components of a `callable` type outside the layout annotations are `callable`. -/
theorem Value.Callable.inv {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} (h : τ.Callable D Δ) :
    match τ with
    | .tuple τs => ∀ τ' ∈ τs, τ'.Callable D Δ
    | .mutBorrow _ τ_p τ_c => τ_p.Callable D Δ ∧ τ_c.Callable D Δ
    | .shrBorrow _ τ' => τ'.Callable D Δ
    | .box τ' => τ'.Callable D Δ
    | .adt _ _ τs => ∀ τ' ∈ τs, τ'.Callable D Δ
    | .cons _ _ _ υs => ∀ υ ∈ υs, υ.Callable D Δ
    | _ => True := by
  cases h with
  | lit he => subst he; trivial
  | var he _ => subst he; trivial
  | tuple he hτ =>
      subst he
      intro τ' hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact hτ i hi
  | mutBorrow he hp hc => subst he; exact ⟨hp, hc⟩
  | shrBorrow he h => subst he; exact h
  | box he h => subst he; exact h
  | adt he _ _ hτ =>
      subst he
      intro τ' hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact hτ i hi
  | cons he hυ =>
      subst he
      intro υ hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact hυ i hi
  | fnPtr he _ _ _ => subst he; trivial

/-- The instantiated fields of a `callable`, well-formed ADT are `callable`. -/
theorem Value.Callable.fieldTypes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)} {τs : List Value}
    (hc : (Value.adt T (αs.map LftVar.ofOpt) τs).Callable D Δ)
    (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ) (n : Nat) :
    ∀ τ ∈ T_d.fieldTypes n αs τs, τ.Callable D Δ := by
  have hargs : ∀ τ' ∈ τs, τ'.Callable D Δ := hc.inv
  have hcall : T_d.hasCallable = true := by
    cases hc with
    | adt he hd' hcl _ =>
        injection he with hT _ _
        subst hT
        rw [hd.unique hd']
        exact hcl
    | lit he => cases he
    | var he _ => cases he
    | tuple he _ => cases he
    | mutBorrow he _ _ => cases he
    | shrBorrow he _ => cases he
    | box he _ => cases he
    | cons he _ => cases he
    | fnPtr he _ _ _ => cases he
  obtain ⟨⟨T_d', hd', -, hlenτ, -⟩, hwargs, -⟩ := Value.WellFormed.adt_iff.mp hw
  obtain rfl := hd.unique hd'
  intro τ hτ
  obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
  have hmem : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hτ₀ ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hτ₀; simp at hτ₀
    | some Ctor => simpa using List.mem_of_getElem? hn
  refine Value.Callable.substDecl (hD.wfCallable hd hcall _ hmem τ₀ hτ₀) αs
    (fun v hv => (hwargs v hv).closed _)
    (TypeDecl.tyVarCtxAllCallable_args (hD.consistent hd).2.2.2.2.1 (le_of_eq hlenτ)
      (fun j hj => hargs _ (List.getElem_mem hj)))

/-- The free lifetimes of the instantiated fields of an ADT are among its own. -/
theorem Value.not_mem_allLifetimes_fieldTypes {γ : Lifetime} {T : String} {T_d : TypeDecl}
    {n : Nat} {αs : List (Option Lifetime)} {τs : List Value}
    (h : γ ∉ (Value.adt T (αs.map LftVar.ofOpt) τs).allLifetimes) :
    ∀ τ ∈ T_d.fieldTypes n αs τs, γ ∉ τ.allLifetimes := by
  intro τ hτ
  obtain ⟨τ₀, -, rfl⟩ := List.mem_map.mp hτ
  refine Value.not_mem_allLifetimes_substDecl τ₀ (fun α hα hm => h ?_) (fun v hv hm => h ?_)
  · simp only [Value.allLifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
    simp only [LftVar.freeLifetimes, List.mem_toFinset] at hm
    exact .inl ⟨α, hα, hm⟩
  · simp only [Value.allLifetimes, Finset.mem_union]
    exact .inr (Values.mem_foldl_allLifetimes hv hm)

theorem not_mem_union3_of_subset {γ : Lifetime} {G A B A' B' : Finset Lifetime}
    (h : γ ∉ G ∪ A ∪ B) (hA : A' ⊆ A) (hB : B' ⊆ B) : γ ∉ G ∪ A' ∪ B' := fun hm => h (by
  simp only [Finset.mem_union] at hm ⊢
  rcases hm with (hm | hm) | hm
  · exact .inl (.inl hm)
  · exact .inl (.inr (hA hm))
  · exact .inr (hB hm))

theorem allLifetimes_sub_list {τs : List Value} {τ : Value} {S : Finset Lifetime}
    (hm : τ ∈ τs) (h : τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ⊆ S) :
    τ.allLifetimes ⊆ S :=
  fun _ hx => h (Values.mem_foldl_allLifetimes hm hx)


/-- A lifetime argument at a declared binder of an instantiation with the declared arity
    commutes with any map of the arguments. -/
theorem TypeDecl.lftArg_map_of_bound {L L' : Type} {T_d : TypeDecl} {αs : List (Option L)}
    (f : Option L → Option L') (hlen : αs.length = T_d.lifetimes.length) {x : Lifetime}
    (hx : x ∈ T_d.boundLifetimes) : f (T_d.lftArg αs x) = T_d.lftArg (αs.map f) x := by
  cases hidx : T_d.lifetimes.findIdx? (fun b => b.name = x) with
  | none =>
      exfalso
      rw [List.findIdx?_eq_none_iff] at hidx
      simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map] at hx
      obtain ⟨b, hb, rfl⟩ := hx
      simpa using hidx b hb
  | some i =>
      have hi : i < T_d.lifetimes.length := (List.findIdx?_eq_some_iff_getElem.mp hidx).1
      have hi' : i < αs.length := hlen ▸ hi
      simp [TypeDecl.lftArg, hidx, List.getElem?_eq_getElem hi']

/-- Mapping the lifetimes of `(T_d.fieldTypes n ᾱ τ̄)` is instantiating at the mapped
    arguments: the declared fields only mention the binders and no `∅`. -/
theorem TypeDecl.fieldTypes_mapOpt {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n : Nat} {αs : List (Option Lifetime)}
    (hlen : αs.length = T_d.lifetimes.length) (τs : List Value)
    (g : Option Lifetime → Option Lifetime) :
    (T_d.fieldTypes n αs τs).map (Value.mapOptLifetimes g) =
      T_d.fieldTypes n (αs.map g) (τs.map (Value.mapOptLifetimes g)) := by
  simp only [TypeDecl.fieldTypes, List.map_map]
  refine List.map_congr_left fun τ hτ => ?_
  have hctor : T_d.ctor n ∈ T_d.constructors ∨ (T_d.ctor n).fields = [] := by
    simp only [TypeDecl.ctor]
    cases hn : T_d.constructors[n]? with
    | none => exact .inr rfl
    | some Ctor => exact .inl (by simpa using List.mem_of_getElem? hn)
  have hmem : T_d.ctor n ∈ T_d.constructors := by
    rcases hctor with h | h
    · exact h
    · rw [h] at hτ; simp at hτ
  have hcons := hD.consistent hd
  refine Value.substDecl_mapOpt g τ (hcons.2.1 _ hmem τ hτ) (hcons.1 _ hmem τ hτ).1
    (fun x hx => ?_) (fun a => ?_)
  · rw [TypeDecl.lftArg_map_of_bound (LftVar.mapFree g) (by simpa using hlen) hx]
    congr 1
    simp [List.map_map, Function.comp_def, LftVar.mapFree_ofOpt]
  · rw [TypeDecl.tyArg_map_ext]
    cases T_d.tyArg τs a with
    | none => simp [Value.mapOptLifetimes]
    | some v => simp

/-- Compatibility of well-formed types survives a map of their lifetimes. -/
theorem Compat.mapOpt_of_wf {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (g : Option Lifetime → Option Lifetime) {a b : Value} (h : Compat D a b)
    (ha : a.WellFormed D Δ) (hb : b.WellFormed D Δ) :
    Compat D (a.mapOptLifetimes g) (b.mapOptLifetimes g) :=
  Compat.ofShapeRec (ha.mapOpt hD g).toL (hb.mapOpt hD g).toL ((ha.mapOpt hD g).closed _)
    ((hb.mapOpt hD g).closed _)
    (by rw [Value.shape_mapOptLifetimes, Value.shape_mapOptLifetimes]; exact h.toShape)

@[simp] theorem Value.mapOptLifetimes_adt_ofOpt (g : Option Lifetime → Option Lifetime)
    (T : String) (αs : List (Option Lifetime)) (τs : List Value) :
    (Value.adt T (αs.map LftVar.ofOpt) τs).mapOptLifetimes g =
      .adt T ((αs.map g).map LftVar.ofOpt) (τs.map (Value.mapOptLifetimes g)) := by
  simp [Value.mapOptLifetimes, List.map_map, Function.comp_def, LftVar.mapFree_ofOpt]


theorem Value.allLifetimes_tuple_sub {τs : List Value} {τ : Value} (hm : τ ∈ τs) :
    τ.allLifetimes ⊆ (Value.tuple τs).allLifetimes := fun _ hx => by
  simp only [Value.allLifetimes]
  exact Values.mem_foldl_allLifetimes hm hx

theorem Value.allLifetimes_adt_sub {T : String} {αs : List (Option LftVar)} {τs : List Value}
    {τ : Value} (hm : τ ∈ τs) : τ.allLifetimes ⊆ (Value.adt T αs τs).allLifetimes :=
  fun _ hx => by
    simp only [Value.allLifetimes, Finset.mem_union]
    exact .inr (Values.mem_foldl_allLifetimes hm hx)

theorem Value.allLifetimes_cons_sub {T : String} {n : Nat} {τs υs : List Value} {υ : Value}
    (hm : υ ∈ υs) : υ.allLifetimes ⊆ (Value.cons T n τs υs).allLifetimes := fun _ hx => by
  simp only [Value.allLifetimes, Finset.mem_union]
  exact .inr (Values.mem_foldl_allLifetimes hm hx)

/-- Mapping the free lifetime of a lifetime of a type, written with the coercion. -/
@[simp] theorem LftVar.mapFree_bind_free (g : Option Lifetime → Option Lifetime)
    (β : Option Lifetime) :
    LftVar.mapFree g (do let a ← β; pure (LftVar.free a)) =
      (do let a ← g β; pure (LftVar.free a)) := by
  rcases β with _ | b
  · show LftVar.ofOpt (g none) = _
    rcases g none with _ | c
    · rfl
    · rfl
  · show LftVar.ofOpt (g (some b)) = _
    rcases g (some b) with _ | c
    · rfl
    · rfl

set_option maxHeartbeats 1000000 in
mutual

/-- **Transport along `replace_dead`, height-preserving** (proof-only, R4). A deep trans-free derivation
    between `callable`, well-formed types at `Γ` gives one between their images under
    `replace_dead(Γ, γ, ·)` in `Γ.freshBelow γ`, for `γ` fresh, at any index. Between
    `callable` types no rule with a `dead` premise applies; orderings map by
    `LftLe.replaceDead`; a nested function pointer reuses its own premises
    (`fnPtr_replaceDead_prems`). -/
theorem SubtypeDTFH.replaceDead {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {Α : LftSet} {a b : Value} {γ : Lifetime} : SubtypeDTFH D Δ n Γ Α a b → ∀ (Α' : LftSet),
      γ ∉ Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes → a.Callable D Δ → b.Callable D Δ →
      a.WellFormed D Δ → b.WellFormed D Δ →
      SubtypeDTFH D Δ n (Γ.freshBelow γ) Α' (a.mapOptLifetimes (Γ.substDead γ))
        (b.mapOptLifetimes (Γ.substDead γ))

  | .refl he => by
      intro Α' _ _ _ _ _
      subst he
      exact .refl rfl
  | .literalValue (lit := l) he₀ he₁ => by
      intro Α' _ _ _ _ _
      subst he₀ he₁
      simpa [Value.mapOptLifetimes, Literal.Val.toType] using
        (SubtypeDTFH.literalValue (D := D) (Δ := Δ) (Γ := Γ.freshBelow γ) (Α := Α') (lit := l) rfl rfl)
  | .shrBorrow he₀ he₁ hl h => by
      intro Α' hγ hca hcb hwa hwb
      subst he₀ he₁
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      simp only [Value.WellFormed.shrBorrow_iff] at hwa hwb
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .shrBorrow rfl rfl (LftLe.replaceDead hl γ)
        (SharedDTFH.replaceDead hD h (fresh_join hγΓ
          (fun hm => hγa (by simp only [Value.allLifetimes, Finset.mem_union]; tauto))
          (fun hm => hγb (by simp only [Value.allLifetimes, Finset.mem_union]; tauto)))
          hca.inv hcb.inv hwa.1 hwb.1)
  | .box he₀ he₁ h => by
      intro Α' hγ hca hcb hwa hwb
      subst he₀ he₁
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      simp only [Value.WellFormed.box_iff] at hwa hwb
      simp only [Value.mapOptLifetimes]
      exact .box rfl rfl (SubtypeDTFH.replaceDead hD h Α' (fresh_join hγΓ
        (fun hm => hγa (by simp only [Value.allLifetimes]; exact hm))
        (fun hm => hγb (by simp only [Value.allLifetimes]; exact hm))) hca.inv hcb.inv hwa hwb)
  | .tuple (τs := τs) (τs' := τs') he₀ he₁ hlen h => by
      intro Α' hγ hca hcb hwa hwb
      subst he₀ he₁
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      have hca' : ∀ τ' ∈ _, Value.Callable D Δ τ' := hca.inv
      have hcb' : ∀ τ' ∈ _, Value.Callable D Δ τ' := hcb.inv
      simp only [Value.WellFormed.tuple_iff] at hwa hwb
      simp only [Value.mapOptLifetimes]
      refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
      have hi' : i < τs.length := by simpa using hi
      simp only [List.getElem_map]
      exact SubtypeDTFH.replaceDead hD (h i hi') Α' (fresh_join hγΓ
        (fun hm => hγa (Value.allLifetimes_tuple_sub (List.getElem_mem _) hm))
        (fun hm => hγb (Value.allLifetimes_tuple_sub (List.getElem_mem _) hm)))
        (hca' _ (List.getElem_mem _)) (hcb' _ (List.getElem_mem _))
        (hwa _ (List.getElem_mem _)) (hwb _ (List.getElem_mem _))
  | .adt (τs := τs) (τs' := τs') he₀ he₁ hd hlenα hα hlenτ hτ hcall hw' hw => by
      intro Α' hγ hca hcb hwa hwb
      subst he₀ he₁
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      have hca' : ∀ τ' ∈ _, Value.Callable D Δ τ' := hca.inv
      have hcb' : ∀ τ' ∈ _, Value.Callable D Δ τ' := hcb.inv
      simp only [Value.mapOptLifetimes_adt_ofOpt]
      refine .adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_) (by simpa using hlenτ)
        (fun j hj => ?_) (fun j hj hc => ?_) (fun j hj => ?_) (fun j hj => ?_)
      · simp only [List.getElem_map]
        exact LftComp.replaceDead (hα i (by simpa using hi)) γ
      · have hj' : j < τs.length := by simpa using hj
        simp only [List.getElem_map]
        exact SubtypeVDTFH.replaceDead hD (hτ j hj') (fresh_join hγΓ
          (fun hm => hγa (Value.allLifetimes_adt_sub (List.getElem_mem _) hm))
          (fun hm => hγb (Value.allLifetimes_adt_sub (List.getElem_mem _) hm)))
          (hca' _ (List.getElem_mem _)) (hcb' _ (List.getElem_mem _)) (hw j hj')
          (hw' j (hlenτ ▸ hj'))
      · simp only [List.getElem_map]
        obtain ⟨h₁, h₂⟩ := hcall j (by simpa using hj) hc
        exact ⟨h₁.mapOpt _, h₂.mapOpt _⟩
      · simp only [List.getElem_map]
        exact (hw' j (by simpa using hj)).mapOpt hD _
      · simp only [List.getElem_map]
        exact (hw j (by simpa using hj)).mapOpt hD _
  | .cons (υs := υs) (υs' := υs') he₀ he₁ hlenτ hc hlenυ h hw' => by
      intro Α' hγ hca hcb hwa hwb
      subst he₀ he₁
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      have hca' : ∀ υ ∈ _, Value.Callable D Δ υ := hca.inv
      have hcb' : ∀ υ ∈ _, Value.Callable D Δ υ := hcb.inv
      obtain ⟨hwaτ, -, hwaυ⟩ := Value.WellFormed.cons_iff.mp hwa
      obtain ⟨hwbτ, -, hwbυ⟩ := Value.WellFormed.cons_iff.mp hwb
      simp only [Value.mapOptLifetimes]
      refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ)
        (fun k hk => ?_) (fun j hj => ?_)
      · simp only [List.getElem_map]
        exact Compat.mapOpt_of_wf hD _ (hc j (by simpa using hj)) (hwaτ _ (List.getElem_mem _))
          (hwbτ _ (List.getElem_mem _))
      · have hk' : k < υs.length := by simpa using hk
        simp only [List.getElem_map]
        exact SubtypeDTFH.replaceDead hD (h k hk') Α' (fresh_join hγΓ
          (fun hm => hγa (Value.allLifetimes_cons_sub (List.getElem_mem _) hm))
          (fun hm => hγb (Value.allLifetimes_cons_sub (List.getElem_mem _) hm)))
          (hca' _ (List.getElem_mem _)) (hcb' _ (List.getElem_mem _))
          (hwaυ _ (List.getElem_mem _)) (hwbυ _ (List.getElem_mem _))
      · simp only [List.getElem_map]
        exact (hw' j (by simpa using hj)).mapOpt hD _
  | .consAdt (T_d := T_d) (i := n) (υs := υs) (τf := τf) he₀ he₁ hd hα hlenτ hc hcall hw' hn hf hlenυ h => by
      intro Α' hγ hca hcb hwa hwb
      subst he₀ he₁
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      have hca' : ∀ υ ∈ _, Value.Callable D Δ υ := hca.inv
      have hcbf : ∀ τ ∈ τf, τ.Callable D Δ := hf ▸ Value.Callable.fieldTypes hD hd hcb hwb n
      have hwbf : ∀ τ ∈ τf, τ.WellFormed D Δ := by
        subst hf
        intro τ hτ
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
        exact TypeDecl.fieldTypes_wellFormed hD hd hwb k hk
      have hγf : ∀ τ ∈ τf, γ ∉ τ.allLifetimes :=
        hf ▸ Value.not_mem_allLifetimes_fieldTypes (T_d := T_d) (n := n) hγb
      obtain ⟨hwaτ, -, hwaυ⟩ := Value.WellFormed.cons_iff.mp hwa
      obtain ⟨-, hwbτ, -⟩ := Value.WellFormed.adt_iff.mp hwb
      simp only [Value.mapOptLifetimes_adt_ofOpt]
      simp only [Value.mapOptLifetimes]
      refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ) (fun j hj => ?_)
        (fun j hj hcj => ?_) (fun j hj => ?_) hn
        (by rw [← TypeDecl.fieldTypes_mapOpt hD hd hα _ (Γ.substDead γ), hf]) (by simpa using hlenυ)
        (fun k hk => ?_)
      · simp only [List.getElem_map]
        exact Compat.mapOpt_of_wf hD _ (hc j (by simpa using hj)) (hwaτ _ (List.getElem_mem _))
          (hwbτ _ (List.getElem_mem _))
      · simp only [List.getElem_map]
        exact (hcall j (by simpa using hj) hcj).mapOpt _
      · simp only [List.getElem_map]
        exact (hw' j (by simpa using hj)).mapOpt hD _
      · have hk' : k < υs.length := by simpa using hk
        simp only [List.getElem_map]
        exact SubtypeDTFH.replaceDead hD (h k hk') Α' (fresh_join hγΓ
          (fun hm => hγa (Value.allLifetimes_cons_sub (List.getElem_mem _) hm))
          (hγf _ (List.getElem_mem _)))
          (hca' _ (List.getElem_mem _)) (hcbf _ (List.getElem_mem _))
          (hwaυ _ (List.getElem_mem _)) (hwbf _ (List.getElem_mem _))
  | .adtStruct (T_d := T_d) (τf := τf) he₀ he₁ hd hα hn1 hlenτ hc hf hlenυ h hcall hw hw' => by
      intro Α' hγ hca hcb hwa hwb
      subst he₀ he₁
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      have hcb' : ∀ υ ∈ _, Value.Callable D Δ υ := hcb.inv
      have hcaf : ∀ τ ∈ τf, τ.Callable D Δ := hf ▸ Value.Callable.fieldTypes hD hd hca hwa 0
      have hwaf : ∀ τ ∈ τf, τ.WellFormed D Δ := by
        subst hf
        intro τ hτ
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
        exact TypeDecl.fieldTypes_wellFormed hD hd hwa k hk
      have hγf : ∀ τ ∈ τf, γ ∉ τ.allLifetimes :=
        hf ▸ Value.not_mem_allLifetimes_fieldTypes (T_d := T_d) (n := 0) hγa
      obtain ⟨hwbτ, -, hwbυ⟩ := Value.WellFormed.cons_iff.mp hwb
      obtain ⟨-, hwaτ, -⟩ := Value.WellFormed.adt_iff.mp hwa
      simp only [Value.mapOptLifetimes_adt_ofOpt]
      simp only [Value.mapOptLifetimes]
      refine .adtStruct rfl rfl hd (by simpa using hα) hn1 (by simpa using hlenτ)
        (fun j hj => ?_) (by rw [← TypeDecl.fieldTypes_mapOpt hD hd hα _ (Γ.substDead γ), hf])
        (by simpa using hlenυ) (fun k hk => ?_) (fun j hj hcj => ?_) (fun j hj => ?_)
        (fun j hj => ?_)
      · simp only [List.getElem_map]
        exact Compat.mapOpt_of_wf hD _ (hc j (by simpa using hj)) (hwaτ _ (List.getElem_mem _))
          (hwbτ _ (List.getElem_mem _))
      · have hk' : k < τf.length := by simpa using hk
        simp only [List.getElem_map]
        exact SubtypeDTFH.replaceDead hD (h k hk') Α' (fresh_join hγΓ
          (hγf _ (List.getElem_mem _))
          (fun hm => hγb (Value.allLifetimes_cons_sub (List.getElem_mem _) hm)))
          (hcaf _ (List.getElem_mem _)) (hcb' _ (List.getElem_mem _))
          (hwaf _ (List.getElem_mem _)) (hwbυ _ (List.getElem_mem _))
      · simp only [List.getElem_map]
        exact (hcall j (by simpa using hj) hcj).mapOpt _
      · simp only [List.getElem_map]
        exact (hw j (by simpa using hj)).mapOpt hD _
      · simp only [List.getElem_map]
        exact (hw' j (by simpa using hj)).mapOpt hD _
  | .adtStructAdt (T_d := T_d) (αs := αs) (αs' := αs') (τs := τs) (τs' := τs') he₀ he₁ hd hn1 hα hα' hlenτ hc hcall' hw' h hcall hw => by
      intro Α' hγ hca hcb hwa hwb
      subst he₀ he₁
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      have hcaf := Value.Callable.fieldTypes hD hd hca hwa 0
      have hwaf := TypeDecl.fieldTypes_wellFormed (n := 0) hD hd hwa
      have hγfa := Value.not_mem_allLifetimes_fieldTypes (T_d := T_d) (n := 0) hγa
      have hcbf := Value.Callable.fieldTypes hD hd hcb hwb 0
      have hwbf := TypeDecl.fieldTypes_wellFormed (n := 0) hD hd hwb
      have hγfb := Value.not_mem_allLifetimes_fieldTypes (T_d := T_d) (n := 0) hγb
      obtain ⟨-, hwaτ, -⟩ := Value.WellFormed.adt_iff.mp hwa
      obtain ⟨-, hwbτ, -⟩ := Value.WellFormed.adt_iff.mp hwb
      simp only [Value.mapOptLifetimes_adt_ofOpt]
      refine .adtStructAdt rfl rfl hd hn1 (by simpa using hα) (by simpa using hα')
        (by simpa using hlenτ) (fun j hj => ?_) (fun j hj hcj => ?_) (fun j hj => ?_)
        (fun k hk => ?_) (fun j hj hcj => ?_) (fun j hj => ?_)
      · simp only [List.getElem_map]
        exact Compat.mapOpt_of_wf hD _ (hc j (by simpa using hj)) (hwaτ _ (List.getElem_mem _))
          (hwbτ _ (List.getElem_mem _))
      · simp only [List.getElem_map]
        exact (hcall' j (by simpa using hj) hcj).mapOpt _
      · simp only [List.getElem_map]
        exact (hw' j (by simpa using hj)).mapOpt hD _
      · simp only [← TypeDecl.fieldTypes_mapOpt hD hd hα _ (Γ.substDead γ),
          ← TypeDecl.fieldTypes_mapOpt hD hd hα' _ (Γ.substDead γ), List.getElem_map]
        have hk' : k < (T_d.fieldTypes 0 αs τs).length := by
          simpa [TypeDecl.fieldTypes] using hk
        exact SubtypeDTFH.replaceDead hD (h k hk') Α' (fresh_join hγΓ
          (hγfa _ (List.getElem_mem _)) (hγfb _ (List.getElem_mem _)))
          (hcaf _ (List.getElem_mem _)) (hcbf _ (List.getElem_mem _))
          (hwaf _ _) (hwbf _ _)
      · simp only [List.getElem_map]
        exact (hcall j (by simpa using hj) hcj).mapOpt _
      · simp only [List.getElem_map]
        exact (hw j (by simpa using hj)).mapOpt hD _
  | .fnPtr (m := m) (m' := m') (C := C) (C' := C') (τs := τs) (τs' := τs') (τ := τ) (τ' := τ')
      he₀ he₁ _ _ hlen L ιf hsat hs ht _ => by
      intro Α' hγ hca hcb hwa hwb
      subst he₀ he₁
      obtain ⟨ιf', hc', hs', ht'⟩ := fnPtr_prem_all (P := (fun X a b => SubtypeDTFH D Δ _ X ∅ a b))
        (fun ρ h => by have h' := h.rename ρ; rwa [Finset.image_empty] at h') rfl rfl hlen L ιf hsat hs ht
      have GEN := @fnPtr_replaceDead_prems (fun X a b => SubtypeDTFH D Δ _ X ∅ a b)
        (fun X X' z a b h hle hz ha hb => h.transportX hle (by simpa using hz)
          (by simpa using ha) (by simpa using hb) LftSet.lifetimes_empty) Γ m m' C C' τs τs' τ τ' hlen ιf' hc' hs' ht' γ hγ
      refine .fnPtr (m := m) (m' := m') (C := LftVarConstraint.mapFree (Γ.substDead γ) C)
        (C' := LftVarConstraint.mapFree (Γ.substDead γ) C')
        (τs := τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
        (τs' := τs'.map (Value.mapOptLifetimes (Γ.substDead γ)))
        (τ := τ.mapOptLifetimes (Γ.substDead γ)) (τ' := τ'.mapOptLifetimes (Γ.substDead γ))
        (by simp [Value.mapOptLifetimes]) (by simp [Value.mapOptLifetimes]) (hca.mapOpt _)
        (hcb.mapOpt _) (by simpa using hlen)
        ((Value.fnPtr m C τs τ).allLifetimes ∪ (Value.fnPtr m' C' τs' τ').allLifetimes)
        (fun _ βs δ => ιf' γ βs δ) (fun γ₂ hγ₂ βs hfr δ hδ => ?_)
        (fun γ₂ hγ₂ βs hfr δ hδ k hk => ?_) (fun γ₂ hγ₂ βs hfr δ hδ => ?_) (hwb.mapOpt hD _)
      · exact (GEN (fun hm => hγ₂ (by simp only [Finset.mem_union] at hm ⊢; tauto)) hfr hδ).1
      · simp only [List.getElem_map]
        exact (GEN (fun hm => hγ₂ (by simp only [Finset.mem_union] at hm ⊢; tauto)) hfr
          hδ).2.1 k (by simpa using hk)
      · exact (GEN (fun hm => hγ₂ (by simp only [Finset.mem_union] at hm ⊢; tauto)) hfr hδ).2.2
  | .mutBorrow he₀ he₁ hl hp hc hw => by
      intro Α' hγ hca hcb hwa hwb
      subst he₀ he₁
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      obtain ⟨hcap, hcac⟩ := hca.inv
      obtain ⟨hcbp, hcbc⟩ := hcb.inv
      simp only [Value.WellFormed.mutBorrow_iff] at hwa hwb
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .mutBorrow rfl rfl (LftLe.replaceDead hl γ)
        (SubtypeDTFH.replaceDead hD hp ∅ (fresh_join hγΓ
          (fun hm => hγb (by simp only [Value.allLifetimes, Finset.mem_union]; tauto))
          (fun hm => hγa (by simp only [Value.allLifetimes, Finset.mem_union]; tauto)))
          hcbp hcap hwb.2.1 hwa.2.1)
        (SubtypeDTFH.replaceDead hD hc _ (fresh_join hγΓ
          (fun hm => hγa (by simp only [Value.allLifetimes, Finset.mem_union]; tauto))
          (fun hm => hγb (by simp only [Value.allLifetimes, Finset.mem_union]; tauto)))
          hcac hcbc hwa.2.2.1 hwb.2.2.1)
        (hw.mapOpt hD _)
  | .symbolicElim he _ => by
      intro _ _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .symbolicSubtype he _ _ => by
      intro _ _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .ifThenElse he _ _ _ => by
      intro _ _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .symbolicLeft he _ => by
      intro _ _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .mutLoan he _ _ _ => by
      intro _ _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .shrLoan he _ _ _ => by
      intro _ _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .resLoan he _ _ _ _ _ _ _ => by
      intro _ _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .resBorrow he _ _ _ _ _ _ => by
      intro _ _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .resLoanLeft he _ _ _ _ _ _ _ => by
      intro _ _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .resBorrowLeft he _ _ => by
      intro _ _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .resLoanRight he _ _ _ _ _ _ => by
      intro _ _ hca hcb _ _
      subst he
      exact absurd hcb.head (by simp [Value.CSHead])
  | .resBorrowRight he _ _ => by
      intro _ _ hca hcb _ _
      subst he
      exact absurd hcb.head (by simp [Value.CSHead])
  | .shrLoanSubsumed he _ _ _ _ => by
      intro _ _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .bot _ he _ _ _ => by
      intro _ _ hca hcb _ _
      subst he
      exact absurd hcb.head (by simp [Value.CSHead])
  | .mutLoanDeadLeft he _ _ _ => by
      intro _ _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .shrLoanDeadLeft he _ _ _ => by
      intro _ _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .mutLoanRight _ he _ _ => by
      intro _ _ hca hcb _ _
      subst he
      exact absurd hcb.head (by simp [Value.CSHead])
  | .mutLoanSame _ he _ => by
      intro _ _ hca hcb _ _
      subst he
      exact absurd hcb.head (by simp [Value.CSHead])
  | .shrLoanRight _ he _ => by
      intro _ _ hca hcb _ _
      subst he
      exact absurd hcb.head (by simp [Value.CSHead])

/-- `SubtypeDTFH.replaceDead`, variance-indexed. -/
theorem SubtypeVDTFH.replaceDead {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {n : Nat} {q : Variance} {a b : Value} {γ : Lifetime} : SubtypeVDTFH D Δ n Γ q a b →
      γ ∉ Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes → a.Callable D Δ → b.Callable D Δ →
      a.WellFormed D Δ → b.WellFormed D Δ →
      SubtypeVDTFH D Δ n (Γ.freshBelow γ) q (a.mapOptLifetimes (Γ.substDead γ))
        (b.mapOptLifetimes (Γ.substDead γ))
  | .covariant h => by
      intro hγ hca hcb hwa hwb
      exact .covariant (SubtypeDTFH.replaceDead hD h ∅ hγ hca hcb hwa hwb)
  | .contravariant h => by
      intro hγ hca hcb hwa hwb
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      exact .contravariant (SubtypeDTFH.replaceDead hD h ∅ (fresh_join hγΓ hγb hγa) hcb hca hwb hwa)
  | .invariant h₁ h₂ => by
      intro hγ hca hcb hwa hwb
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      exact .invariant (SubtypeDTFH.replaceDead hD h₁ ∅ hγ hca hcb hwa hwb)
        (SubtypeDTFH.replaceDead hD h₂ ∅ (fresh_join hγΓ hγb hγa) hcb hca hwb hwa)

/-- `SubtypeDTFH.replaceDead`, for shared subtyping. -/
theorem SharedDTFH.replaceDead {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {n : Nat} {a b : Value} {γ : Lifetime} : SharedDTFH D Δ n Γ a b →
      γ ∉ Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes → a.Callable D Δ → b.Callable D Δ →
      a.WellFormed D Δ → b.WellFormed D Δ →
      SharedDTFH D Δ n (Γ.freshBelow γ) (a.mapOptLifetimes (Γ.substDead γ))
        (b.mapOptLifetimes (Γ.substDead γ))

  | .refl he => by
      intro _ _ _ _ _
      subst he
      exact .refl rfl
  | .literalValue (lit := l) he₀ he₁ => by
      intro _ _ _ _ _
      subst he₀ he₁
      simpa [Value.mapOptLifetimes, Literal.Val.toType] using
        (SharedDTFH.literalValue (D := D) (Δ := Δ) (Γ := Γ.freshBelow γ) (lit := l) rfl rfl)
  | .shrBorrow he₀ he₁ hl h => by
      intro hγ hca hcb hwa hwb
      subst he₀ he₁
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      simp only [Value.WellFormed.shrBorrow_iff] at hwa hwb
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .shrBorrow rfl rfl (LftLe.replaceDead hl γ)
        (SharedDTFH.replaceDead hD h (fresh_join hγΓ
          (fun hm => hγa (by simp only [Value.allLifetimes, Finset.mem_union]; tauto))
          (fun hm => hγb (by simp only [Value.allLifetimes, Finset.mem_union]; tauto)))
          hca.inv hcb.inv hwa.1 hwb.1)
  | .box he₀ he₁ h => by
      intro hγ hca hcb hwa hwb
      subst he₀ he₁
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      simp only [Value.WellFormed.box_iff] at hwa hwb
      simp only [Value.mapOptLifetimes]
      exact .box rfl rfl (SharedDTFH.replaceDead hD h (fresh_join hγΓ
        (fun hm => hγa (by simp only [Value.allLifetimes]; exact hm))
        (fun hm => hγb (by simp only [Value.allLifetimes]; exact hm))) hca.inv hcb.inv hwa hwb)
  | .tuple (τs := τs) (τs' := τs') he₀ he₁ hlen h => by
      intro hγ hca hcb hwa hwb
      subst he₀ he₁
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      have hca' : ∀ τ' ∈ _, Value.Callable D Δ τ' := hca.inv
      have hcb' : ∀ τ' ∈ _, Value.Callable D Δ τ' := hcb.inv
      simp only [Value.WellFormed.tuple_iff] at hwa hwb
      simp only [Value.mapOptLifetimes]
      refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
      have hi' : i < τs.length := by simpa using hi
      simp only [List.getElem_map]
      exact SharedDTFH.replaceDead hD (h i hi') (fresh_join hγΓ
        (fun hm => hγa (Value.allLifetimes_tuple_sub (List.getElem_mem _) hm))
        (fun hm => hγb (Value.allLifetimes_tuple_sub (List.getElem_mem _) hm)))
        (hca' _ (List.getElem_mem _)) (hcb' _ (List.getElem_mem _))
        (hwa _ (List.getElem_mem _)) (hwb _ (List.getElem_mem _))
  | .adt (τs := τs) (τs' := τs') he₀ he₁ hd hlenα hα hlenτ hτ hcall hw' hw => by
      intro hγ hca hcb hwa hwb
      subst he₀ he₁
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      have hca' : ∀ τ' ∈ _, Value.Callable D Δ τ' := hca.inv
      have hcb' : ∀ τ' ∈ _, Value.Callable D Δ τ' := hcb.inv
      simp only [Value.mapOptLifetimes_adt_ofOpt]
      refine .adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_) (by simpa using hlenτ)
        (fun j hj => ?_) (fun j hj hc => ?_) (fun j hj => ?_) (fun j hj => ?_)
      · simp only [List.getElem_map]
        exact LftComp.replaceDead (hα i (by simpa using hi)) γ
      · have hj' : j < τs.length := by simpa using hj
        simp only [List.getElem_map]
        exact SharedVDTFH.replaceDead hD (hτ j hj') (fresh_join hγΓ
          (fun hm => hγa (Value.allLifetimes_adt_sub (List.getElem_mem _) hm))
          (fun hm => hγb (Value.allLifetimes_adt_sub (List.getElem_mem _) hm)))
          (hca' _ (List.getElem_mem _)) (hcb' _ (List.getElem_mem _)) (hw j hj')
          (hw' j (hlenτ ▸ hj'))
      · simp only [List.getElem_map]
        obtain ⟨h₁, h₂⟩ := hcall j (by simpa using hj) hc
        exact ⟨h₁.mapOpt _, h₂.mapOpt _⟩
      · simp only [List.getElem_map]
        exact (hw' j (by simpa using hj)).mapOpt hD _
      · simp only [List.getElem_map]
        exact (hw j (by simpa using hj)).mapOpt hD _
  | .cons (υs := υs) (υs' := υs') he₀ he₁ hlenτ hc hlenυ h hw' => by
      intro hγ hca hcb hwa hwb
      subst he₀ he₁
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      have hca' : ∀ υ ∈ _, Value.Callable D Δ υ := hca.inv
      have hcb' : ∀ υ ∈ _, Value.Callable D Δ υ := hcb.inv
      obtain ⟨hwaτ, -, hwaυ⟩ := Value.WellFormed.cons_iff.mp hwa
      obtain ⟨hwbτ, -, hwbυ⟩ := Value.WellFormed.cons_iff.mp hwb
      simp only [Value.mapOptLifetimes]
      refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ)
        (fun k hk => ?_) (fun j hj => ?_)
      · simp only [List.getElem_map]
        exact Compat.mapOpt_of_wf hD _ (hc j (by simpa using hj)) (hwaτ _ (List.getElem_mem _))
          (hwbτ _ (List.getElem_mem _))
      · have hk' : k < υs.length := by simpa using hk
        simp only [List.getElem_map]
        exact SharedDTFH.replaceDead hD (h k hk') (fresh_join hγΓ
          (fun hm => hγa (Value.allLifetimes_cons_sub (List.getElem_mem _) hm))
          (fun hm => hγb (Value.allLifetimes_cons_sub (List.getElem_mem _) hm)))
          (hca' _ (List.getElem_mem _)) (hcb' _ (List.getElem_mem _))
          (hwaυ _ (List.getElem_mem _)) (hwbυ _ (List.getElem_mem _))
      · simp only [List.getElem_map]
        exact (hw' j (by simpa using hj)).mapOpt hD _
  | .consAdt (T_d := T_d) (i := n) (υs := υs) (τf := τf) he₀ he₁ hd hα hlenτ hc hcall hw' hn hf hlenυ h => by
      intro hγ hca hcb hwa hwb
      subst he₀ he₁
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      have hca' : ∀ υ ∈ _, Value.Callable D Δ υ := hca.inv
      have hcbf : ∀ τ ∈ τf, τ.Callable D Δ := hf ▸ Value.Callable.fieldTypes hD hd hcb hwb n
      have hwbf : ∀ τ ∈ τf, τ.WellFormed D Δ := by
        subst hf
        intro τ hτ
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
        exact TypeDecl.fieldTypes_wellFormed hD hd hwb k hk
      have hγf : ∀ τ ∈ τf, γ ∉ τ.allLifetimes :=
        hf ▸ Value.not_mem_allLifetimes_fieldTypes (T_d := T_d) (n := n) hγb
      obtain ⟨hwaτ, -, hwaυ⟩ := Value.WellFormed.cons_iff.mp hwa
      obtain ⟨-, hwbτ, -⟩ := Value.WellFormed.adt_iff.mp hwb
      simp only [Value.mapOptLifetimes_adt_ofOpt]
      simp only [Value.mapOptLifetimes]
      refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ) (fun j hj => ?_)
        (fun j hj hcj => ?_) (fun j hj => ?_) hn
        (by rw [← TypeDecl.fieldTypes_mapOpt hD hd hα _ (Γ.substDead γ), hf]) (by simpa using hlenυ)
        (fun k hk => ?_)
      · simp only [List.getElem_map]
        exact Compat.mapOpt_of_wf hD _ (hc j (by simpa using hj)) (hwaτ _ (List.getElem_mem _))
          (hwbτ _ (List.getElem_mem _))
      · simp only [List.getElem_map]
        exact (hcall j (by simpa using hj) hcj).mapOpt _
      · simp only [List.getElem_map]
        exact (hw' j (by simpa using hj)).mapOpt hD _
      · have hk' : k < υs.length := by simpa using hk
        simp only [List.getElem_map]
        exact SharedDTFH.replaceDead hD (h k hk') (fresh_join hγΓ
          (fun hm => hγa (Value.allLifetimes_cons_sub (List.getElem_mem _) hm))
          (hγf _ (List.getElem_mem _)))
          (hca' _ (List.getElem_mem _)) (hcbf _ (List.getElem_mem _))
          (hwaυ _ (List.getElem_mem _)) (hwbf _ (List.getElem_mem _))
  | .adtStruct (T_d := T_d) (τf := τf) he₀ he₁ hd hα hn1 hlenτ hc hf hlenυ h hcall hw hw' => by
      intro hγ hca hcb hwa hwb
      subst he₀ he₁
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      have hcb' : ∀ υ ∈ _, Value.Callable D Δ υ := hcb.inv
      have hcaf : ∀ τ ∈ τf, τ.Callable D Δ := hf ▸ Value.Callable.fieldTypes hD hd hca hwa 0
      have hwaf : ∀ τ ∈ τf, τ.WellFormed D Δ := by
        subst hf
        intro τ hτ
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
        exact TypeDecl.fieldTypes_wellFormed hD hd hwa k hk
      have hγf : ∀ τ ∈ τf, γ ∉ τ.allLifetimes :=
        hf ▸ Value.not_mem_allLifetimes_fieldTypes (T_d := T_d) (n := 0) hγa
      obtain ⟨hwbτ, -, hwbυ⟩ := Value.WellFormed.cons_iff.mp hwb
      obtain ⟨-, hwaτ, -⟩ := Value.WellFormed.adt_iff.mp hwa
      simp only [Value.mapOptLifetimes_adt_ofOpt]
      simp only [Value.mapOptLifetimes]
      refine .adtStruct rfl rfl hd (by simpa using hα) hn1 (by simpa using hlenτ)
        (fun j hj => ?_) (by rw [← TypeDecl.fieldTypes_mapOpt hD hd hα _ (Γ.substDead γ), hf])
        (by simpa using hlenυ) (fun k hk => ?_) (fun j hj hcj => ?_) (fun j hj => ?_)
        (fun j hj => ?_)
      · simp only [List.getElem_map]
        exact Compat.mapOpt_of_wf hD _ (hc j (by simpa using hj)) (hwaτ _ (List.getElem_mem _))
          (hwbτ _ (List.getElem_mem _))
      · have hk' : k < τf.length := by simpa using hk
        simp only [List.getElem_map]
        exact SharedDTFH.replaceDead hD (h k hk') (fresh_join hγΓ
          (hγf _ (List.getElem_mem _))
          (fun hm => hγb (Value.allLifetimes_cons_sub (List.getElem_mem _) hm)))
          (hcaf _ (List.getElem_mem _)) (hcb' _ (List.getElem_mem _))
          (hwaf _ (List.getElem_mem _)) (hwbυ _ (List.getElem_mem _))
      · simp only [List.getElem_map]
        exact (hcall j (by simpa using hj) hcj).mapOpt _
      · simp only [List.getElem_map]
        exact (hw j (by simpa using hj)).mapOpt hD _
      · simp only [List.getElem_map]
        exact (hw' j (by simpa using hj)).mapOpt hD _
  | .adtStructAdt (T_d := T_d) (αs := αs) (αs' := αs') (τs := τs) (τs' := τs') he₀ he₁ hd hn1 hα hα' hlenτ hc hcall' hw' h hcall hw => by
      intro hγ hca hcb hwa hwb
      subst he₀ he₁
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      have hcaf := Value.Callable.fieldTypes hD hd hca hwa 0
      have hwaf := TypeDecl.fieldTypes_wellFormed (n := 0) hD hd hwa
      have hγfa := Value.not_mem_allLifetimes_fieldTypes (T_d := T_d) (n := 0) hγa
      have hcbf := Value.Callable.fieldTypes hD hd hcb hwb 0
      have hwbf := TypeDecl.fieldTypes_wellFormed (n := 0) hD hd hwb
      have hγfb := Value.not_mem_allLifetimes_fieldTypes (T_d := T_d) (n := 0) hγb
      obtain ⟨-, hwaτ, -⟩ := Value.WellFormed.adt_iff.mp hwa
      obtain ⟨-, hwbτ, -⟩ := Value.WellFormed.adt_iff.mp hwb
      simp only [Value.mapOptLifetimes_adt_ofOpt]
      refine .adtStructAdt rfl rfl hd hn1 (by simpa using hα) (by simpa using hα')
        (by simpa using hlenτ) (fun j hj => ?_) (fun j hj hcj => ?_) (fun j hj => ?_)
        (fun k hk => ?_) (fun j hj hcj => ?_) (fun j hj => ?_)
      · simp only [List.getElem_map]
        exact Compat.mapOpt_of_wf hD _ (hc j (by simpa using hj)) (hwaτ _ (List.getElem_mem _))
          (hwbτ _ (List.getElem_mem _))
      · simp only [List.getElem_map]
        exact (hcall' j (by simpa using hj) hcj).mapOpt _
      · simp only [List.getElem_map]
        exact (hw' j (by simpa using hj)).mapOpt hD _
      · simp only [← TypeDecl.fieldTypes_mapOpt hD hd hα _ (Γ.substDead γ),
          ← TypeDecl.fieldTypes_mapOpt hD hd hα' _ (Γ.substDead γ), List.getElem_map]
        have hk' : k < (T_d.fieldTypes 0 αs τs).length := by
          simpa [TypeDecl.fieldTypes] using hk
        exact SharedDTFH.replaceDead hD (h k hk') (fresh_join hγΓ
          (hγfa _ (List.getElem_mem _)) (hγfb _ (List.getElem_mem _)))
          (hcaf _ (List.getElem_mem _)) (hcbf _ (List.getElem_mem _))
          (hwaf _ _) (hwbf _ _)
      · simp only [List.getElem_map]
        exact (hcall j (by simpa using hj) hcj).mapOpt _
      · simp only [List.getElem_map]
        exact (hw j (by simpa using hj)).mapOpt hD _
  | .fnPtr (m := m) (m' := m') (C := C) (C' := C') (τs := τs) (τs' := τs') (τ := τ) (τ' := τ')
      he₀ he₁ _ _ hlen L ιf hsat hs ht _ => by
      intro hγ hca hcb hwa hwb
      subst he₀ he₁
      obtain ⟨ιf', hc', hs', ht'⟩ := fnPtr_prem_all (P := (SharedDTFH D Δ _))
        (fun ρ h => h.rename ρ) rfl rfl hlen L ιf hsat hs ht
      have GEN := @fnPtr_replaceDead_prems (SharedDTFH D Δ _)
        (fun X X' z a b h hle hz ha hb => h.transportX hle (by simpa using hz)
          (by simpa using ha) (by simpa using hb)) Γ m m' C C' τs τs' τ τ' hlen ιf' hc' hs' ht' γ hγ
      refine .fnPtr (m := m) (m' := m') (C := LftVarConstraint.mapFree (Γ.substDead γ) C)
        (C' := LftVarConstraint.mapFree (Γ.substDead γ) C')
        (τs := τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
        (τs' := τs'.map (Value.mapOptLifetimes (Γ.substDead γ)))
        (τ := τ.mapOptLifetimes (Γ.substDead γ)) (τ' := τ'.mapOptLifetimes (Γ.substDead γ))
        (by simp [Value.mapOptLifetimes]) (by simp [Value.mapOptLifetimes]) (hca.mapOpt _)
        (hcb.mapOpt _) (by simpa using hlen)
        ((Value.fnPtr m C τs τ).allLifetimes ∪ (Value.fnPtr m' C' τs' τ').allLifetimes)
        (fun _ βs δ => ιf' γ βs δ) (fun γ₂ hγ₂ βs hfr δ hδ => ?_)
        (fun γ₂ hγ₂ βs hfr δ hδ k hk => ?_) (fun γ₂ hγ₂ βs hfr δ hδ => ?_) (hwb.mapOpt hD _)
      · exact (GEN (fun hm => hγ₂ (by simp only [Finset.mem_union] at hm ⊢; tauto)) hfr hδ).1
      · simp only [List.getElem_map]
        exact (GEN (fun hm => hγ₂ (by simp only [Finset.mem_union] at hm ⊢; tauto)) hfr
          hδ).2.1 k (by simpa using hk)
      · exact (GEN (fun hm => hγ₂ (by simp only [Finset.mem_union] at hm ⊢; tauto)) hfr hδ).2.2
  | .mutBorrow he₀ he₁ hl hp hc hw => by
      intro hγ hca hcb hwa hwb
      subst he₀ he₁
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      obtain ⟨hcap, hcac⟩ := hca.inv
      obtain ⟨hcbp, hcbc⟩ := hcb.inv
      simp only [Value.WellFormed.mutBorrow_iff] at hwa hwb
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .mutBorrow rfl rfl (LftLe.replaceDead hl γ)
        (SharedDTFH.replaceDead hD hp (fresh_join hγΓ
          (fun hm => hγb (by simp only [Value.allLifetimes, Finset.mem_union]; tauto))
          (fun hm => hγa (by simp only [Value.allLifetimes, Finset.mem_union]; tauto)))
          hcbp hcap hwb.2.1 hwa.2.1)
        (SharedDTFH.replaceDead hD hc (fresh_join hγΓ
          (fun hm => hγa (by simp only [Value.allLifetimes, Finset.mem_union]; tauto))
          (fun hm => hγb (by simp only [Value.allLifetimes, Finset.mem_union]; tauto)))
          hcac hcbc hwa.2.2.1 hwb.2.2.1)
        (hw.mapOpt hD _)
  | .mutLoan he _ _ _ => by
      intro _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .shrLoan he _ _ => by
      intro _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .resBorrow he _ _ _ _ _ _ => by
      intro _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .resLoan he _ _ _ _ _ _ _ => by
      intro _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .symbolicLeft he _ => by
      intro _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .resBorrowLeft he _ _ => by
      intro _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .resBorrowRightF he _ => by
      intro _ hca hcb _ _
      subst he
      exact absurd hcb.head (by simp [Value.CSHead])
  | .resLoanLeft he _ _ _ _ => by
      intro _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .resLoanRightF he _ _ _ _ _ _ => by
      intro _ hca hcb _ _
      subst he
      exact absurd hcb.head (by simp [Value.CSHead])
  | .bot _ he _ _ => by
      intro _ hca hcb _ _
      subst he
      exact absurd hcb.head (by simp [Value.CSHead])
  | .mutLoanDeadLeft he _ _ _ => by
      intro _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .shrLoanLeft he _ _ => by
      intro _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .mutLoanRight _ he _ => by
      intro _ hca hcb _ _
      subst he
      exact absurd hcb.head (by simp [Value.CSHead])
  | .shrLoanRight _ he _ => by
      intro _ hca hcb _ _
      subst he
      exact absurd hcb.head (by simp [Value.CSHead])
  | .symbolicElim he _ => by
      intro _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .symbolicSubtype he _ _ => by
      intro _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])
  | .ifThenElse he _ _ _ => by
      intro _ hca hcb _ _
      subst he
      exact absurd hca.head (by simp [Value.CSHead])

/-- `SharedDTFH.replaceDead`, variance-indexed. -/
theorem SharedVDTFH.replaceDead {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {n : Nat} {q : Variance} {a b : Value} {γ : Lifetime} : SharedVDTFH D Δ n Γ q a b →
      γ ∉ Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes → a.Callable D Δ → b.Callable D Δ →
      a.WellFormed D Δ → b.WellFormed D Δ →
      SharedVDTFH D Δ n (Γ.freshBelow γ) q (a.mapOptLifetimes (Γ.substDead γ))
        (b.mapOptLifetimes (Γ.substDead γ))
  | .covariant h => by
      intro hγ hca hcb hwa hwb
      exact .covariant (SharedDTFH.replaceDead hD h hγ hca hcb hwa hwb)
  | .contravariant h => by
      intro hγ hca hcb hwa hwb
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      exact .contravariant (SharedDTFH.replaceDead hD h (fresh_join hγΓ hγb hγa) hcb hca hwb hwa)
  | .invariant h₁ h₂ => by
      intro hγ hca hcb hwa hwb
      obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
      exact .invariant (SharedDTFH.replaceDead hD h₁ hγ hca hcb hwa hwb)
        (SharedDTFH.replaceDead hD h₂ (fresh_join hγΓ hγb hγa) hcb hca hwb hwa)

end

/-! ### Transport along `replace_dead`, height-free forms -/

/-- **Transport along `replace_dead`** (proof-only, R4). A deep trans-free derivation
    between `callable`, well-formed types at `Γ` gives one between their images under
    `replace_dead(Γ, γ, ·)` in `Γ.freshBelow γ`, for `γ` fresh, at any index
    (`SubtypeDTFH.replaceDead` on a height certificate). -/
theorem SubtypeDTF.replaceDead {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {Α : LftSet} {a b : Value} {γ : Lifetime} (h : SubtypeDTF D Δ Γ Α a b) (Α' : LftSet)
    (hγ : γ ∉ Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes) (hca : a.Callable D Δ)
    (hcb : b.Callable D Δ) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ) :
    SubtypeDTF D Δ (Γ.freshBelow γ) Α' (a.mapOptLifetimes (Γ.substDead γ))
      (b.mapOptLifetimes (Γ.substDead γ)) :=
  have ⟨_, hH⟩ := h.hasHeight
  (SubtypeDTFH.replaceDead hD hH Α' hγ hca hcb hwa hwb).erase

/-- `SubtypeDTF.replaceDead`, for shared subtyping. -/
theorem SharedDTF.replaceDead {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {a b : Value} {γ : Lifetime} (h : SharedDTF D Δ Γ a b)
    (hγ : γ ∉ Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes) (hca : a.Callable D Δ)
    (hcb : b.Callable D Δ) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ) :
    SharedDTF D Δ (Γ.freshBelow γ) (a.mapOptLifetimes (Γ.substDead γ))
      (b.mapOptLifetimes (Γ.substDead γ)) :=
  have ⟨_, hH⟩ := h.hasHeight
  (SharedDTFH.replaceDead hD hH hγ hca hcb hwa hwb).erase

/-- `SubtypeDTF.replaceDead`, variance-indexed. -/
theorem SubtypeVDTF.replaceDead {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {q : Variance} {a b : Value} {γ : Lifetime} (h : SubtypeVDTF D Δ Γ q a b)
    (hγ : γ ∉ Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes) (hca : a.Callable D Δ)
    (hcb : b.Callable D Δ) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ) :
    SubtypeVDTF D Δ (Γ.freshBelow γ) q (a.mapOptLifetimes (Γ.substDead γ))
      (b.mapOptLifetimes (Γ.substDead γ)) := by
  obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
  cases h with
  | covariant h => exact .covariant (h.replaceDead hD ∅ hγ hca hcb hwa hwb)
  | contravariant h =>
      exact .contravariant (h.replaceDead hD ∅ (fresh_join hγΓ hγb hγa) hcb hca hwb hwa)
  | invariant h₁ h₂ =>
      exact .invariant (h₁.replaceDead hD ∅ hγ hca hcb hwa hwb)
        (h₂.replaceDead hD ∅ (fresh_join hγΓ hγb hγa) hcb hca hwb hwa)

/-- `SharedDTF.replaceDead`, variance-indexed. -/
theorem SharedVDTF.replaceDead {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {q : Variance} {a b : Value} {γ : Lifetime} (h : SharedVDTF D Δ Γ q a b)
    (hγ : γ ∉ Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes) (hca : a.Callable D Δ)
    (hcb : b.Callable D Δ) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ) :
    SharedVDTF D Δ (Γ.freshBelow γ) q (a.mapOptLifetimes (Γ.substDead γ))
      (b.mapOptLifetimes (Γ.substDead γ)) := by
  obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
  cases h with
  | covariant h => exact .covariant (h.replaceDead hD hγ hca hcb hwa hwb)
  | contravariant h =>
      exact .contravariant (h.replaceDead hD (fresh_join hγΓ hγb hγa) hcb hca hwb hwa)
  | invariant h₁ h₂ =>
      exact .invariant (h₁.replaceDead hD hγ hca hcb hwa hwb)
        (h₂.replaceDead hD (fresh_join hγΓ hγb hγa) hcb hca hwb hwa)

/-- **`Subtype-FnPtr` (deep) from premises of the uninstantiated shape** (same arity, both
    pointers opened at `β⃗`, compared in `Γ''`): instantiate at `ι⃗ := β⃗`
    (`fnPtr_deep_of_same`). -/
theorem SubtypeDTF.fnPtr_sameD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v w : Value} {n : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value}
    {τ τ' : Value} (hv : v = .fnPtr n C τs τ) (hw : w = .fnPtr n C' τs' τ')
    (hcs : Value.Callable D Δ v) (hcs' : Value.Callable D Δ w)
    (hlen : τs.length = τs'.length) (L : Finset Lifetime)
    (hc : (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C')) ∧
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C)) ∧
        ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).SatisfiesList
          (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C))))
    (hs : (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        ∀ k (hk : k < τs.length),
        SubtypeDTF D Δ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))) ∅
          ((τs'[k].mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
          ((τs[k].mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))))
    (hr : (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        SubtypeDTF D Δ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))) ∅
          ((τ.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
          ((τ'.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))))
    (hwN : Value.WellFormed D Δ w) : SubtypeDTF D Δ Γ Α v w := by
  obtain ⟨ιf, h₁, h₂, h₃⟩ := fnPtr_deep_of_same (R := fun Θ a b => SubtypeDTF D Δ Θ ∅ a b)
    (fun ρ h => by have h' := h.renameU ρ; rwa [Finset.image_empty] at h')
    (fun h hδ ha hb => h.weakenX (Ctx.LeExcept.freshBelow_self _ _)
      (fun _ hz => Finset.mem_singleton.mp hz ▸ hδ) (fun _ hz => Finset.mem_singleton.mp hz ▸ ha)
      (fun _ hz => Finset.mem_singleton.mp hz ▸ hb) (fun z _ hm => by simp [LftSet.lifetimes] at hm))
    hv hw hlen L hc hs hr
  exact .fnPtr hv hw hcs hcs' hlen L ιf h₁ h₂ h₃ hwN

/-- **`SharedSubtype-FnPtr` (deep) from premises of the uninstantiated shape**: instantiate
    at `ι⃗ := β⃗` (`fnPtr_deep_of_same`). -/
theorem SharedDTF.fnPtr_sameD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value} {n : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value}
    {τ τ' : Value} (hv : v = .fnPtr n C τs τ) (hw : w = .fnPtr n C' τs' τ')
    (hcs : Value.Callable D Δ v) (hcs' : Value.Callable D Δ w)
    (hlen : τs.length = τs'.length) (L : Finset Lifetime)
    (hc : (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C')) ∧
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C)) ∧
        ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).SatisfiesList
          (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C))))
    (hs : (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        ∀ k (hk : k < τs.length),
        SharedDTF D Δ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C')))
          ((τs'[k].mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
          ((τs[k].mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))))
    (hr : (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v.allLifetimes ∪ w.allLifetimes → ∀ βs,
        Fresh n βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v.allLifetimes ∪ w.allLifetimes) →
        SharedDTF D Δ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C')))
          ((τ.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
          ((τ'.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))))
    (hwN : Value.WellFormed D Δ w) : SharedDTF D Δ Γ v w := by
  obtain ⟨ιf, h₁, h₂, h₃⟩ := fnPtr_deep_of_same (R := SharedDTF D Δ)
    (fun ρ h => h.renameU ρ)
    (fun h hδ ha hb => h.weakenX (Ctx.LeExcept.freshBelow_self _ _)
      (fun _ hz => Finset.mem_singleton.mp hz ▸ hδ) (fun _ hz => Finset.mem_singleton.mp hz ▸ ha)
      (fun _ hz => Finset.mem_singleton.mp hz ▸ hb))
    hv hw hlen L hc hs hr
  exact .fnPtr hv hw hcs hcs' hlen L ιf h₁ h₂ h₃ hwN

end BorrowCheck.BC

end
