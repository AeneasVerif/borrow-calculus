module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceMatch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceLayout
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatementMap

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Instantiation of a set of variants, in `Option.map` form. -/
theorem instantiateValueWithSymbolicIds_variants (ν : SymbolicId → SymbolicId)
    (σ : BC.RenSubst) (T : String) (τs : List BC.Ty) (V : List (Option (List BC.Ty))) :
    instantiateValueWithSymbolicIds ν σ (.variants T τs V) =
      .variants T (τs.map (BC.Ty.subst σ))
        (V.map (Option.map (List.map (instantiateValueWithSymbolicIds ν σ)))) := by
  simp only [instantiateValueWithSymbolicIds, BC.Ty.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? <;> rfl

/-- BC `Eval-Match-Variants` simulated by LLBCα: the matched place holds,
    physically or behind a shared borrow, a value of an actual constructor `c` of
    the set (`matchPlace_variants`); the write of the BC branch entry
    `T.C_c⟨τs⟩ V(c)` is realized by a checked refinement
    (`refinePlace_frameTransport_matchVariants`: physically, `Subtype-Variants-Cons`
    at the place; behind a shared borrow,
    `refinePlace_frameTransport_variantsView`). -/
theorem source_match_variants
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {E : Env}
    {ν : SymbolicId → SymbolicId} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    (S : Finset SymbolicId) (hD : D.WellFormed)
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ [] E)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (ha : BC.Env.PlaceProj Γ (E.toBCWithSymbolicIds ν) p .immut (.variants T τs V) π)
    (hd : D.HasTypeDecl T T_d) :
    ∃ (c : Nat) (υs : List BC.Ty) (v : Value) (π_v : Path),
      BC.Variants.lookup V c = some υs ∧
      Place Γ E p .immut v π_v ∧
      ((∃ (cons : Bool) (αs' : Option AdtHeader) (τs' : List BC.Ty) (vs : List Value)
          (φ : Bool), v = .adt T c cons αs' τs' vs [] none φ) ∨
        ∃ (τs' : List BC.Ty) (vs : List Value) (V' : List (Option (List BC.Ty))),
          v = .variants T c τs' vs V') ∧
      ∀ Ω_r, BC.Env.Write (E.toBCWithSymbolicIds ν) π (.cons T c τs υs) Ω_r →
        ∃ E' η, Refine D Δ Γ E E' ∧ Env.SimInvariant D Δ Γ [] E' ∧
          Function.Injective η ∧ NamespaceAgrees S ν η ∧
          BC.Env.LayoutEquivalent D (E'.toBCWithSymbolicIds η) Ω_r ∧
          (∀ b ∈ E'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
          FrameTransport E.outFrames E'.outFrames ∧
          (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → Env.KillCarry D Δ L Φ Γ E Γ E') ∧
          ∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L Γ E Γ E' := by
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hinj S
  rw [← hinput] at ha
  have ha₀ := ha.substSymbolicIds η.symm
  rw [toBCWithSymbolicIds_perm_pullback, BC.Ty.substSymbolicIds_variants] at ha₀
  have hplace := matchPlace_variants hi ha₀
  have hc : ∃ c υs μs v π_v, BC.Variants.lookup V c = some υs ∧
      υs.map (BC.Ty.substSymbolicIds η.symm) = μs ∧ Place Γ E p .immut v π_v ∧
      ((∃ cons αs' τs' vs φ, v = .adt T c cons αs' τs' vs [] none φ) ∨
        ∃ τs' vs V', v = .variants T c τs' vs V') := by
    rcases hplace with ⟨c, μs, cons, αs₀, τs₀, vs, π_v, φ, hlk, hp, -⟩ |
      ⟨c, μs, τs₀, vs, V', π_v, hlk, hp, -⟩
    · obtain ⟨υs, hυ, hμ⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hlk
      exact ⟨c, υs, μs, _, π_v, hυ, hμ, hp, Or.inl ⟨cons, αs₀, τs₀, vs, φ, rfl⟩⟩
    · obtain ⟨υs, hυ, hμ⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hlk
      exact ⟨c, υs, μs, _, π_v, hυ, hμ, hp, Or.inr ⟨τs₀, vs, V', rfl⟩⟩
  obtain ⟨c, υs, μs, v, π_v, hυ, hμ, hp, hshape⟩ := hc
  refine ⟨c, υs, v, π_v, hυ, hp, hshape, ?_⟩
  intro Ω_r hw
  rw [← hinput] at hw
  have hw₀ := hw.substSymbolicIds η.symm
  rw [toBCWithSymbolicIds_perm_pullback] at hw₀
  simp only [BC.Ty.substSymbolicIds, hμ] at hw₀
  have hlk : BC.Variants.lookup (V.map (Option.map (List.map (BC.Ty.substSymbolicIds η.symm))))
      c = some μs := by
    rw [BC.Variants.lookup_map_optMap, hυ, Option.map_some, hμ]
  obtain ⟨E', href, hi', hb', hv', hf', hk'⟩ :=
    refinePlace_frameTransport_matchVariants hD hi hv ha₀ hd hlk hp hshape hw₀
  refine ⟨E', η, href, hi', η.injective, hagree, ?_, hv', hf', hk'⟩
  rw [Env.toBCWithSymbolicIds, hb', env_substSymbolicIds_perm_symm]
  exact BC.Env.LayoutEquivalent.refl _

/-- The callee-source write of a branch entry of `Eval-Match-Variants`, transported to a
    layout-equivalent actual environment (as `source_folded_branch`). -/
theorem source_variants_branch
    {D : BC.DeclCtx} {Δ_s : BC.TyVarCtx} {Ξ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {ts us υs υs_a : List BC.Ty} {c : Nat}
    {V : List (Option (List BC.Ty))} {Ω Ω' Ω_a : BC.Env}
    {p : BC.Place} {π : BC.Path}
    (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a ∈ Δ_s.names,
      (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s)
    (ha : BC.Env.PlaceProj Ξ Ω p .immut (.variants T ts V) π)
    (hυ : BC.Variants.lookup V c = some υs)
    (hlenτ : us.length = (ts.map (BC.Ty.subst σ)).length)
    (hτ : ∀ i (hi : i < us.length) (hi' : i < (ts.map (BC.Ty.subst σ)).length),
      BC.Compat D us[i] (ts.map (BC.Ty.subst σ))[i])
    (hlenυ : υs_a.length = (υs.map (instantiateValueWithSymbolicIds ν σ)).length)
    (hfields : ∀ k (hk : k < υs_a.length)
      (hk' : k < (υs.map (instantiateValueWithSymbolicIds ν σ)).length),
      BC.Ty.LayoutEquivalent D υs_a[k] (υs.map (instantiateValueWithSymbolicIds ν σ))[k])
    (hb : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbolicIds ν σ Ω))
    (he : BC.Env.Write Ω π (.cons T c ts υs) Ω') :
    ∃ Ω_a', BC.Env.Write Ω_a π (.cons T c us υs_a) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (instantiateEnvWithSymbolicIds ν σ Ω') ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ_s) := by
  have hwroot := envAccess_wellFormed hw ha
  have hcompat := cons_variants_compat hd hwroot hυ
  have hwnew := (BC.Compat.wellFormedL_iff hD hcompat).mpr hwroot.toL
  have hwout := envWrite_wellFormed hD he (envAccess_read ha) hw hcompat
  have hwrite := source_env_write ν σ η hη hw hwout hwnew he
  have hnew : BC.Ty.LayoutEquivalent D (.cons T c us υs_a)
      (instantiateValueWithSymbolicIds ν σ (.cons T c ts υs)) := by
    simp only [instantiateValueWithSymbolicIds]
    exact .cons rfl rfl hlenτ (fun i hi => hτ i hi (by omega)) hlenυ
      (fun k hk => hfields k hk (by omega))
  obtain ⟨Ω_a', hwrite', hlayout⟩ := hb.write hnew hwrite
  exact ⟨Ω_a', hwrite', hlayout, hwout⟩

end BorrowCheck.LLBCA.Call

end
