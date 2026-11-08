module

public import BorrowCheck.BC.Proofs.AnnotationEquivalenceCore
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.SigWellFormed
public import BorrowCheck.BC.Proofs.Substitution

@[expose] public section

/-!
# Values differing only in the lifetimes of their layout annotations: signatures
(proof-only)

The instantiated-signature part of `BC.Proofs.AnnotationEquivalenceCore`.
-/

namespace BorrowCheck.BC

/-! ### Instantiated signatures -/

/-- The erasure of the layout annotations of an instantiated signature only depends on
    the erasures of the type arguments. -/
theorem FunDecl.sig_eraseLayout_congr (f_d : FunDecl) (γs : List Lifetime)
    (αs : List (Option Lifetime)) {τs τs' : List Value}
    (h : τs.map Value.eraseLayout = τs'.map Value.eraseLayout) :
    (f_d.sig γs αs τs).eraseLayout = (f_d.sig γs αs τs').eraseLayout := by
  simp only [FunDecl.sig_eq, Value.eraseLayout, Value.closeBody, List.map_map, Function.comp_def,
    Value.eraseLayout_closeLft,
    Value.eraseLayout_substDecl_congr f_d.binders _ (αs.map LftVar.ofOpt) τs τs' h]

/-- The erasure of every lifetime of an instantiated signature only depends on the
    erasures of the type arguments. -/
theorem FunDecl.sig_eraseAllLfts_congr (f_d : FunDecl) {γs γs' : List Lifetime}
    (hγ : γs.length = γs'.length) (αs αs' : List (Option Lifetime)) {τs τs' : List Value}
    (h : τs.map Value.eraseAllLfts = τs'.map Value.eraseAllLfts) :
    (f_d.sig γs αs τs).eraseAllLfts = (f_d.sig γs' αs' τs').eraseAllLfts := by
  simp only [FunDecl.sig_eq, Value.eraseAllLfts, Value.closeBody, List.map_map, Function.comp_def,
    Value.eraseAllLfts_closeLft, hγ,
    Value.eraseAllLfts_substDecl_congr f_d.binders _ (αs.map LftVar.ofOpt)
      (αs'.map LftVar.ofOpt) τs τs' h]

/-- Renaming the bound lifetimes `β⃗` of an instantiated signature to lifetimes `β⃗'`
    fresh for every lifetime of `τ⃗` is renaming, in the type arguments, the lifetimes
    of `β⃗` that closing the signature captures. -/
theorem FunDecl.sig_eq_rename_args (f_d : FunDecl) {βs βs' : List Lifetime}
    {κs : List (Option Lifetime)} {τs : List Value} (ρ : Equiv.Perm Lifetime)
    (hmap : βs.map ρ = βs') (hfix : ∀ x, x ∉ βs → x ∉ βs' → ρ x = x)
    (hκ : ∀ x ∈ βs', some x ∉ κs) (hτ' : ∀ x ∈ βs', ∀ v ∈ τs, x ∉ v.fullLifetimes) :
    f_d.sig βs κs τs =
      f_d.sig βs' (κs.map (Option.map ρ)) (τs.map (Value.substLifetimes ρ)) := by
  rw [← hmap, ← FunDecl.sig_substLifetimes ρ.injective]
  refine (Value.substLifetimes_eq_self fun x hx => hfix x ?_ ?_).symm
  · exact fun h => FunDecl.not_mem_fullLifetimes_sig f_d βs κs τs (Or.inl h) hx
  · exact fun h => FunDecl.not_mem_fullLifetimes_sig f_d βs κs τs
      (Or.inr ⟨hκ x h, fun v hv => hτ' x h v hv⟩) hx

/-- The renaming of `FunDecl.sig_eq_rename_args` keeps the erasure of the layout
    annotations when `β⃗` is fresh for `lifetimes(τ⃗)`. -/
theorem FunDecl.sig_eraseLayout_rename (f_d : FunDecl) {βs βs' : List Lifetime}
    {κs : List (Option Lifetime)} {τs : List Value} (ρ : Equiv.Perm Lifetime)
    (hmap : βs.map ρ = βs') (hfix : ∀ x, x ∉ βs → x ∉ βs' → ρ x = x)
    (hκ : ∀ x ∈ βs', some x ∉ κs) (hτ' : ∀ x ∈ βs', ∀ v ∈ τs, x ∉ v.fullLifetimes)
    (hτ : ∀ x ∈ βs, ∀ v ∈ τs, x ∉ v.lifetimes) :
    (f_d.sig βs κs τs).eraseLayout = (f_d.sig βs' (κs.map (Option.map ρ)) τs).eraseLayout := by
  rw [f_d.sig_eq_rename_args ρ hmap hfix hκ hτ']
  refine FunDecl.sig_eraseLayout_congr f_d βs' _ ?_
  simp only [List.map_map, Function.comp_def]
  exact List.map_congr_left fun v hv => Value.eraseLayout_substLifetimes_eq_self fun x hx =>
    hfix x (fun h => hτ x h v hv hx)
      (fun h => hτ' x h v hv (Value.lifetimes_subset_fullLifetimes v hx))

/-- **Re-choosing the bound lifetimes of an instantiated signature.** The lifetimes
    `β⃗` bound by `sig(β⃗, κ⃗, τ⃗)` need only be fresh for `lifetimes(τ⃗)`: closing them
    may capture lifetimes of the layout annotations of `τ⃗`. Renaming them to `β⃗'`,
    fresh for every lifetime of `τ⃗`, gives a layout-equivalent signature. -/
theorem FunDecl.sig_layoutEquivalent_rename {D : DeclCtx} (hD : D.WellFormed) {f : String}
    {f_d : FunDecl} (hf : D.HasFunDecl f f_d) {Δ : TyVarCtx} {βs βs' : List Lifetime}
    {κs : List (Option Lifetime)} {τs : List Value} (ρ : Equiv.Perm Lifetime)
    (hmap : βs.map ρ = βs') (hfix : ∀ x, x ∉ βs → x ∉ βs' → ρ x = x)
    (hκ : ∀ x ∈ βs', some x ∉ κs) (hτ' : ∀ x ∈ βs', ∀ v ∈ τs, x ∉ v.fullLifetimes)
    (hτ : ∀ x ∈ βs, ∀ v ∈ τs, x ∉ v.lifetimes)
    (hlτ : τs.length = f_d.typeVars.length) (hwτ : ∀ τ ∈ τs, τ.WellFormedLayout D Δ) :
    Value.LayoutEquivalent D (f_d.sig βs κs τs) (f_d.sig βs' (κs.map (Option.map ρ)) τs) := by
  have hwτ₁ : ∀ τ ∈ τs.map (Value.substLifetimes ρ), τ.WellFormedLayout D Δ := by
    intro τ hτm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτm
    rw [Value.substLifetimes_eq_mapOpt]
    exact (hwτ v hv).mapOpt hD _
  have he := f_d.sig_eraseLayout_rename ρ hmap hfix hκ hτ' hτ
  rw [f_d.sig_eq_rename_args ρ hmap hfix hκ hτ'] at he ⊢
  refine Value.LayoutEquivalent.of_erase hD
    (FunDecl.sig_wellFormedLayout hD hf βs' _ (by simpa using hlτ) hwτ₁)
    (FunDecl.sig_wellFormedLayout hD hf βs' _ hlτ hwτ) he
    (FunDecl.sig_eraseAllLfts_congr f_d rfl _ _ ?_)
  simp only [List.map_map, Function.comp_def, Value.eraseAllLfts_substLifetimes]

end BorrowCheck.BC

end
