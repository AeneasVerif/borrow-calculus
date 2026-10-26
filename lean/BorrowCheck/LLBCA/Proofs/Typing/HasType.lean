module

public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.BC.Proofs.ExtSubtyping
public import BorrowCheck.BC.Proofs.ExtCopy

/-!
# Basic properties of `has_type`

`has_type(𝒟, Δ, Γ, Α, v, τ) ::= ∃ X ⊆ hidden(v). 𝒟, toBC(Δ), ⟨Γ, X, ∅⟩, Α, regular ⊢^∃
toBC(v) ≤ τ` (`doc/Proofs/llbca.typ`, § Basic): introduction from plain and extended
subtyping in `ext(Γ)` (`X = ∅`), and composition with a step of the type.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Typing from an extended subtyping derivation in `ext(Γ)` (no lifetime bound). -/
theorem HasType.of_ext {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (h : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular v.toBC τ) :
    HasType D Δ Γ Α v τ :=
  ⟨∅, Finset.empty_subset _, h⟩

/-- Typing from a plain BC subtyping derivation (`plain ⇒ extended`, `X = ∅`). -/
theorem HasType.of_subtype {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (h : BC.Subtype D Δ.toBC Γ Α v.toBC τ) :
    HasType D Δ Γ Α v τ :=
  .of_ext h.toExt

/-- Typing of a value at its own BC image. -/
theorem HasType.refl {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} (v : Value) :
    HasType D Δ Γ Α v v.toBC :=
  .of_ext (BC.ExtSubtype.refl_ext _)

/-- **Typing along an extended step of the type** (cut with binding): a typing
    followed by a step in `ext(Γ)` whose target does not mention the hidden
    lifetimes of the value. -/
theorem HasType.trans_ext {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ τ' : BC.Value} (h : HasType D Δ Γ Α v τ)
    (h' : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular τ τ')
    (hfree : Disjoint τ'.lifetimes v.hiddenOf) :
    HasType D Δ Γ Α v τ' := by
  obtain ⟨X, hX, h⟩ := h
  refine ⟨X, hX, BC.ExtSubtype.trans_exists h h' ?_⟩
  simp only [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden, Finset.union_empty]
  exact Finset.disjoint_iff_inter_eq_empty.mp (hfree.mono_right hX)

/-- `HasType.trans_ext` along a plain BC subtyping step. -/
theorem HasType.trans_subtype {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ τ' : BC.Value} (h : HasType D Δ Γ Α v τ)
    (h' : BC.Subtype D Δ.toBC Γ Α τ τ')
    (hfree : Disjoint τ'.lifetimes v.hiddenOf) :
    HasType D Δ Γ Α v τ' :=
  h.trans_ext h'.toExt hfree

/-- **Typing relates compatible types** (closed world). -/
theorem HasType.toCompatRec (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {v : Value} {τ : BC.Value} (h : HasType D Δ Γ Α v τ)
    (hw : v.toBC.WellFormedL D Δ.toBC) (hc : v.toBC.Closed := by lcv_close) :
    BC.Compat D v.toBC τ := by
  obtain ⟨X, -, h⟩ := h
  exact h.toCompatRec hD hw hc

/-- A derivation with some bindable set (a pinned view or a typing) relates types of
    the same shape. -/
theorem pinned_toShape {Δ : BC.TyVarCtx} {Γ₀ : BC.LftCtx} {S : Finset Lifetime}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : ∃ X ⊆ S, BC.ExtSubtype D Δ ⟨Γ₀, X, ∅⟩ Α m a b) : a.shape = b.shape := by
  obtain ⟨X, -, h⟩ := h
  exact h.toShape

/-- **Typing relates types of the same shape.** -/
theorem HasType.toShape {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (h : HasType D Δ Γ Α v τ) : v.toBC.shape = τ.shape :=
  pinned_toShape h

/-- Typing relates compatible types (well-formed image). -/
theorem HasType.wf_compat {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (h : HasType D Δ Γ Α v τ) (hD : D.WellFormed)
    (hw : v.toBC.WellFormed D Δ.toBC) : BC.Compat D v.toBC τ := by
  obtain ⟨X, -, h⟩ := h
  exact h.wf_compat hD hw

/-- The type of a value with a well-formed image is well formed. -/
theorem HasType.wf_fwd {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (h : HasType D Δ Γ Α v τ) (hD : D.WellFormed)
    (hw : v.toBC.WellFormed D Δ.toBC) : τ.WellFormed D Δ.toBC := by
  obtain ⟨X, -, h⟩ := h
  exact h.wf_fwd hD hw

/-- A pinned view relates compatible types (closed world). -/
theorem pinned_toCompatRec (hD : D.WellFormed) {Δ : BC.TyVarCtx} {Γ₀ : BC.LftCtx}
    {S : Finset Lifetime} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : ∃ X ⊆ S, BC.ExtSubtype D Δ ⟨Γ₀, X, ∅⟩ Α m a b) (hw : a.WellFormedL D Δ)
    (hc : a.Closed := by lcv_close) : BC.Compat D a b := by
  obtain ⟨X, -, h⟩ := h
  exact h.toCompatRec hD hw hc

/-- A pinned view preserves structural well-formedness (closed world). -/
theorem pinned_wellFormedL_iff (hD : D.WellFormed) {Δ : BC.TyVarCtx} {Γ₀ : BC.LftCtx}
    {S : Finset Lifetime} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : ∃ X ⊆ S, BC.ExtSubtype D Δ ⟨Γ₀, X, ∅⟩ Α m a b) (hc : a.Closed := by lcv_close) :
    a.WellFormedL D Δ ↔ b.WellFormedL D Δ := by
  obtain ⟨X, -, h⟩ := h
  exact h.wellFormedL_iff hD hc

/-- Enlarging the enclosing shared-loan set of a typing. -/
theorem HasType.mono_alpha {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α Α' : BC.LftSet} {v : Value}
    {τ : BC.Value} (h : HasType D Δ Γ Α v τ) (hsub : Α ⊆ Α') : HasType D Δ Γ Α' v τ := by
  obtain ⟨X, hX, h⟩ := h
  exact ⟨X, hX, BC.ExtSubtype.retarget_alpha h (fun _ hβ => Or.inr (Or.inl (hsub hβ)))⟩

/-- The reflexive pinned view (with no bound lifetime). -/
theorem pinned_refl {Δ : BC.TyVarCtx} {Γ₀ : BC.LftCtx} {S : Finset Lifetime}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} (τ : BC.Value) :
    ∃ X ⊆ S, BC.ExtSubtype D Δ ⟨Γ₀, X, ∅⟩ Α m τ τ :=
  ⟨∅, Finset.empty_subset _, BC.ExtSubtype.refl_ext τ⟩

/-- **Relaxed copyability is preserved by going down a typing.** -/
theorem HasType.copyableD {Δ : TyVarCtx} {Δ' : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {v : Value} {τ : BC.Value} (h : HasType D Δ Γ Α v τ) :
    (∀ α : Option Lifetime, BC.LftDead Γ α → Γ.kill α = Γ) →
    τ.CopyableD Γ Δ' → v.toBC.CopyableD Γ Δ' := by
  obtain ⟨X, -, h⟩ := h
  exact h.copyableD (fun _ => nofun)

/-- The target of a pinned view of a well-formed type is well formed. -/
theorem pinned_wf_fwd {Δ : BC.TyVarCtx} {Γ₀ : BC.LftCtx}
    {S : Finset Lifetime} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : ∃ X ⊆ S, BC.ExtSubtype D Δ ⟨Γ₀, X, ∅⟩ Α m a b) (hD : D.WellFormed)
    (hw : a.WellFormed D Δ) : b.WellFormed D Δ := by
  obtain ⟨X, -, h⟩ := h
  exact h.wf_fwd hD hw

/-- Typing depends only on the BC image and the hidden lifetimes of the value. -/
theorem HasType.hwrap_congr {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {v v' : Value} {τ : BC.Value} (heq : v'.toBC = v.toBC)
    (hhid : v'.hiddenOf = v.hiddenOf)
    (h : HasType D Δ Γ Α v τ) : HasType D Δ Γ Α v' τ := by
  unfold HasType at *
  rw [heq, hhid]
  exact h

end BorrowCheck.LLBCA

end
