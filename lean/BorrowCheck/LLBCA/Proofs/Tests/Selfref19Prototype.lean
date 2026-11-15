import BorrowCheck.BC.Proofs.ExtSubtypingErase
import BorrowCheck.BC.Reorganization
import BorrowCheck.BC.Proofs.Rename

/-!
# Scratch prototype for #19, Revision 2: virtual renaming (never imported, never committed)

The two lemmas the review asks to prototype (S2), stated at BC level:

* **L1.** Composing the CMB ghost link `L_g` with a BC ghost step (Reorg-Subtype-Exists on the
  ghost, extended context `⟨Γ₁, A, B, ∅⟩`).
* **L2.** The consumer of the new `EndableTargetFact`: realising `L_g` against the promise as an
  LLBCα first give-back step.

`κ` stands for `ghost_view^u(v_c)`, which LLBCα computes independently of `Γ`. `ρ` is the
virtual-renaming alias.
-/

namespace BorrowCheck.BC.Selfref19

open ExtLftCtx

/-- The context of `L_g`: hide set `H`, empty reveal and consumed sets. -/
def hideCtx (Γ : LftCtx) (H : Finset Lifetime) : ExtLftCtx := ⟨Γ, H, ∅, ∅⟩

/-- The context of a BC ghost step: hide set `A`, reveal set `B`. -/
def stepCtx (Γ : LftCtx) (A B : Finset Lifetime) : ExtLftCtx := ⟨Γ, A, B, ∅⟩

/-- `L_g` up to virtual renaming. An alias `ρ` that moves only hidden lifetimes maps the view
    `κ` into an extended subtype of the ghost `τ`, folding only at hidden lifetimes. -/
def Lg (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (hidden : Finset Lifetime)
    (κ τ : Value) : Prop :=
  ∃ (ρ : Lifetime → Lifetime) (H : Finset Lifetime),
    H ⊆ hidden ∧ (∀ η, η ∉ hidden → ρ η = η) ∧
    ExtSubtype D Δ (hideCtx Γ H) ∅ .regular (κ.substLifetimes ρ) τ

theorem hideCtx_empty (Γ : LftCtx) : hideCtx Γ ∅ = ext Γ := rfl

/-! ## L1, key case proved: no existentials on either side

With `H = A = B = ∅`, both derivations erase to plain subtyping (`ExtSubtype.erase`). Plain
`SubtypeM` has an unsealed `transRule`, and `SubtypeM.toExt` re-embeds the result. -/
theorem Lg_compose_noExists {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {κ τ τ' : Value}
    (h₁ : ExtSubtype D Δ (hideCtx Γ ∅) ∅ .regular κ τ)
    (h₂ : ExtSubtype D Δ (stepCtx Γ ∅ ∅) ∅ .regular τ τ') :
    ExtSubtype D Δ (hideCtx Γ ∅) ∅ .regular κ τ' := by
  have p₁ : SubtypeM D Δ Γ ∅ .regular κ τ := h₁.erase rfl rfl
  have p₂ : SubtypeM D Δ Γ ∅ .regular τ τ' := h₂.erase rfl rfl
  rw [hideCtx_empty]
  exact SubtypeM.toExt (.transRule p₁ p₂)

/-- The same at the level of `Lg`, with the identity alias. -/
theorem Lg.compose_noExists {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {hidden : Finset Lifetime} {κ τ τ' : Value}
    (h₁ : ExtSubtype D Δ (hideCtx Γ ∅) ∅ .regular κ τ)
    (h₂ : ExtSubtype D Δ (stepCtx Γ ∅ ∅) ∅ .regular τ τ') :
    Lg D Δ Γ hidden κ τ' := by
  refine ⟨id, ∅, Finset.empty_subset _, fun _ _ => rfl, ?_⟩
  rw [Value.substLifetimes_id]
  exact Lg_compose_noExists h₁ h₂

/-! ## L1, general statement: open

The general case needs a *cut* lemma for unsealed extended subtyping, which BC lacks:
ExtSubtype-Trans (`BC/ExtSubtyping.lean:172`) composes only sealed derivations. The proof goes
by simultaneous induction on `h₁` and `h₂`; the cases that matter are:

1. **fold-then-unfold** (ExtSubtype-Cons-Adt in `h₁` at `γ ∈ H`, then ExtSubtype-Adt-Struct in
   `h₂` at `β ∈ B`). Set `ρ' = ρ[γ ↦ β]`. This needs:
   - (a) a substitution lemma for `ExtSubtype` along `γ ↦ β`, where `γ` is hidden and
     unconstrained (non-injective: `LftSubstCompat` fails, see `Sim/Reorg/SubstCompat.lean:15`);
   - (b) the field-wise recursive call of this lemma.
2. **hide in `h₂`** (`A ∋ α`). The new `L_g` hide set is `H ∪ A`; requires the `hide_mono` /
   `consumed_anti` analogues (`ExtSubtypingCollapse.lean`).
3. **plain steps on both sides.** Congruence plus the recursive call. Each split context
   (`lxsplit`) in `h₂` must be matched against the split of `h₁`.

Estimate: 1500–2500 lines, the largest single item of the design. -/
theorem Lg.compose {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ₁ : LftCtx}
    {hidden A B : Finset Lifetime} {κ τ τ' : Value}
    (hL : Lg D Δ Γ hidden κ τ)
    (h₂ : ExtSubtype D Δ (stepCtx Γ₁ A B) ∅ .regular τ τ')
    (hΓ : ∀ {a b : Option Lifetime}, LftLe Γ a b → LftLe Γ₁ a b)
    (hB : Disjoint B (hidden ∪ Γ.lifetimes)) :
    Lg D Δ Γ₁ (hidden ∪ A) κ τ' := by
  sorry

/-! ## L2: the consumer of the new `EndableTargetFact`

New fact (MB case): `dead(α) ⇒ Lg (kill Γ) hidden(Γ) (ghost_view^u current) τ_p`.

Key case, proved: identity alias and empty hide set. The fact then erases to plain subtyping,
which is the input of the existing consumer (`pending_mutBorrow_hasFutureType`,
`Schedule.lean:2704`). -/
theorem Lg.toSubtype_noExists {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {κ τ : Value}
    (h : ExtSubtype D Δ (hideCtx Γ ∅) ∅ .regular κ τ) : Subtype D Δ Γ ∅ κ τ :=
  h.erase rfl rfl

/-- General case, open: the O4 fold reflection, extended by the alias.

From `Lg` against `τ_p`, the give-back's first step must produce a value typed at `τ_p`. That
step consists of:
- the phase-entry merge `ρ` (Reorg-EndLifetimes premise);
- an unfold at the now visible lists;
- folds at `H ⊆ hidden(Γ)`, through Subtype-Adt in the unsealed first step.

At BC level this is a factorisation. A hide-only derivation splits into a plain prefix and a
fold-only suffix (each fold at a hidden `γ`, with fields typed at the declaration). The suffix
is then realised node by node by LLBCα Subtype-Adt. Stated here with the plain prefix only; the
suffix predicate is not yet defined. -/
theorem Lg.factor {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {H : Finset Lifetime}
    {κ τ : Value} (h : ExtSubtype D Δ (hideCtx Γ H) ∅ .regular κ τ) :
    ∃ τ_m, Subtype D Δ Γ ∅ κ τ_m ∧ ExtSubtype D Δ (hideCtx Γ H) ∅ .regular τ_m τ := by
  -- Trivial witness `τ_m = κ`: the real content is the *fold-only* shape of the suffix.
  exact ⟨κ, .refl rfl, h⟩

end BorrowCheck.BC.Selfref19
