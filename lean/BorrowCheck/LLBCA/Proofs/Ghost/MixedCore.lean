module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedMeta

/-!
# The core comparison `⊢_ghost τ₀ ≤ˢ^fn τ` (RC-17)

Structural facts on `SharedSubtypeCore`: it contains `⊢_ghost ≤ˢ`, composes with it on the
right, and is preserved by every transformation of the comparison of `τ_m` with `τ` that keeps
the declaration and type-variable contexts (context weakening in particular).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The core comparison is preserved by any transformation of its `⊢_ghost` part. -/
theorem SharedSubtypeCore.imp {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {τ₀ τ τ' : BC.Value} (h : SharedSubtypeCore D Δ Γ τ₀ τ)
    (f : ∀ {τ_m}, SharedSubtypeGhost D Δ Γ τ_m τ → SharedSubtypeGhost D Δ Γ' τ_m τ') :
    SharedSubtypeCore D Δ Γ' τ₀ τ' := by
  obtain ⟨τ_m, he, hc, hw, hs⟩ := h
  exact ⟨τ_m, he, hc, hw, f hs⟩

/-- `⊢_ghost τ₀ ≤ˢ τ` implies the core comparison for a well-formed `τ₀` (`τ_m = τ₀`). -/
theorem SharedSubtypeCore.of_ghost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ₀ τ : BC.Value} (h : SharedSubtypeGhost D Δ Γ τ₀ τ) (hw : τ₀.WellFormed D Δ.toBC) :
    SharedSubtypeCore D Δ Γ τ₀ τ :=
  ⟨τ₀, rfl, .refl rfl, hw, h⟩

/-- The core comparison composes with `⊢_ghost ≤ˢ` on the right. -/
theorem SharedSubtypeCore.transGhost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ₀ τ τ' : BC.Value} (h : SharedSubtypeCore D Δ Γ τ₀ τ)
    (h' : SharedSubtypeGhost D Δ Γ τ τ') : SharedSubtypeCore D Δ Γ τ₀ τ' :=
  h.imp fun hs => .transRule hs h'

/-- `SharedSubtypeCore.transGhost` under the name of the transitivity rule of `≤ˢ`. -/
theorem SharedSubtypeCore.transRule {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ₀ τ τ' : BC.Value} (h : SharedSubtypeCore D Δ Γ τ₀ τ)
    (h' : SharedSubtypeGhost D Δ Γ τ τ') : SharedSubtypeCore D Δ Γ τ₀ τ' :=
  h.transGhost h'

/-- Context weakening of the core comparison (`SharedSubtypeMixed.mono`). -/
theorem SharedSubtypeCore.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {τ₀ τ : BC.Value} (h : SharedSubtypeCore D Δ Γ τ₀ τ)
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet Γ.ghosts) (Γ'.toLftCtx.killSet Γ'.ghosts)) :
    SharedSubtypeCore D Δ Γ' τ₀ τ :=
  h.imp fun hs => hs.mono hΓ hK

/-- The two sides of a core comparison are compatible. -/
theorem SharedSubtypeCore.toCompat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ₀ τ : BC.Value} (h : SharedSubtypeCore D Δ Γ τ₀ τ) (hD : D.WellFormed) :
    BC.Compat D τ₀ τ := by
  obtain ⟨τ_m, -, hc, hwm, hs⟩ := h
  exact hc.trans (hs.wf_compat hD hwm)

/-- The upper side of a core comparison is well formed. -/
theorem SharedSubtypeCore.wf_fwd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ₀ τ : BC.Value} (h : SharedSubtypeCore D Δ Γ τ₀ τ) (hD : D.WellFormed) :
    τ.WellFormed D Δ.toBC := by
  obtain ⟨τ_m, -, -, hwm, hs⟩ := h
  exact hs.wf_fwd hD hwm

/-- The two sides of a core comparison have the same shape. -/
theorem SharedSubtypeCore.toShape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ₀ τ : BC.Value} (h : SharedSubtypeCore D Δ Γ τ₀ τ) : τ₀.shape = τ.shape := by
  obtain ⟨τ_m, -, hc, -, hs⟩ := h
  exact hc.toShape.trans hs.toShape

/-- Erasing the function-pointer types commutes with lifetime substitution. -/
theorem fnErase_substLifetimes (σ : BC.Lifetime → BC.Lifetime) :
    ∀ τ : BC.Value, fnErase (τ.substLifetimes σ) = (fnErase τ).substLifetimes σ
  | .lit _ | .var _ | .symbolic _ _ | .bot _ | .fnPtr _ _ _ _ => by
      simp only [BC.Value.substLifetimes, fnErase, List.map_nil]
  | .tuple τs => by
      simp only [BC.Value.substLifetimes, fnErase, List.map_map]
      congr 1
      exact List.map_congr_left fun τ _ => fnErase_substLifetimes σ τ
  | .mutBorrow α τ_p τ_c => by
      simp only [BC.Value.substLifetimes, fnErase, fnErase_substLifetimes σ τ_p,
        fnErase_substLifetimes σ τ_c]
  | .shrBorrow α τ => by
      simp only [BC.Value.substLifetimes, fnErase, fnErase_substLifetimes σ τ]
  | .mutLoan α τ => by
      simp only [BC.Value.substLifetimes, fnErase, fnErase_substLifetimes σ τ]
  | .shrLoan α τ => by
      simp only [BC.Value.substLifetimes, fnErase, fnErase_substLifetimes σ τ]
  | .resBorrow α τ_p β τ_f => by
      simp only [BC.Value.substLifetimes, fnErase, fnErase_substLifetimes σ τ_p,
        fnErase_substLifetimes σ τ_f]
  | .resLoan α τ_p τ_c β τ_f => by
      simp only [BC.Value.substLifetimes, fnErase, fnErase_substLifetimes σ τ_p,
        fnErase_substLifetimes σ τ_c, fnErase_substLifetimes σ τ_f]
  | .box τ => by simp only [BC.Value.substLifetimes, fnErase, fnErase_substLifetimes σ τ]
  | .adt T αs τs => by
      simp only [BC.Value.substLifetimes, fnErase, List.map_map]
      congr 1
      exact List.map_congr_left fun τ _ => fnErase_substLifetimes σ τ
  | .cons T n τs υs => by
      simp only [BC.Value.substLifetimes, fnErase, List.map_map]
      congr 1
      exact List.map_congr_left fun τ _ => fnErase_substLifetimes σ τ
  | .ifThenElse s τ₀ τ₁ => by
      simp only [BC.Value.substLifetimes, fnErase, fnErase_substLifetimes σ τ₀,
        fnErase_substLifetimes σ τ₁]

end BorrowCheck.LLBCA

end
