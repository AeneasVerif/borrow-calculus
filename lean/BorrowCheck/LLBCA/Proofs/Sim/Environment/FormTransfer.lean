module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2Core
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HeaderForms
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.HR.LayoutRename
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Fresh
public import BorrowCheck.LLBCA.Proofs.WfCtxP1

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # Form transfer (E2, R0)

`reports/bc3-hcs-design-v17.md` R27.22 §4.2 (`Env.form_transfer` (a)–(c)), R27.23 §5 (w2 items
1–3) and R27.24 §4 (R0 additions). Proof-only; stated over existing definitions with explicit
`HasType`/`Forgettable` conclusions. No rule, invariant or theorem statement is changed.

* (b) `Env.hctx_le_of_le`: `Env.hctx` is monotone along a weakening of a context in which the
  hidden lifetimes are not live (generalises `Env.hctx_le_hctx_killSet`).
* (a) `HasType.restrict_fresh`: a form depends only on the lifetimes of `w`, `τ_p` and `Α`:
  lifetimes made live that occur in none of them, and kept constraints, keep it.
* (c) `HasType.of_killTie`: a tie made in `Γ_t.killOpt β` transfers to every weakening `Γ'` of
  `Γ_t` in which `β` is dead (`BC.Ctx.Le.kill_of_dead`, `BC.Ctx.Le.killSet_of_dead`).
* Equivariance of forms: `HasType.renameLifetimes` (and `HasType.substLifetimes`,
  `Forgettable.substLifetimes`, `Reorg/Substitution.lean`; `Forgettable.addLive`, `HasType.addLive`,
  `Reorg/Fresh.lean`). -/

/-! ### (b) Weakening the context below `Env.hctx` -/

/-! ### (a) Restriction: forms only see their own lifetimes -/

/-- **`HasType.restrict_fresh`** (R27.22 §4.2 (a)): a form `Γ ⊢ w : τ` (at `Α`) holds in every
    context `Γ'` keeping the constraints of `Γ` whose new live lifetimes occur neither in `w`,
    nor in `τ`, nor in `Α`. In particular adding fresh live lifetimes keeps it. -/
theorem HasType.restrict_fresh {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {w : Value} {τ : BC.Ty}
    (hcon : Γ.constraints ⊆ Γ'.constraints)
    (hfresh : ∀ x ∈ Γ'.live, x ∉ Γ.live →
      x ∉ w.toBC.lifetimes ∧ x ∉ τ.lifetimes ∧ some x ∉ Α)
    (hw : w.toBC.WellFormedL D Δ.toBC) (hcw : w.toBC.Closed) (hcτ : τ.Closed)
    (h : HasType D Δ Γ Α w τ) : HasType D Δ Γ' Α w τ := by
  let S : Finset Lifetime :=
    w.toBC.lifetimes ∪ τ.lifetimes ∪ Α.biUnion (fun β => β.toList.toFinset)
  have hSα : ∀ β, some β ∈ Α → β ∈ S := fun β hβ =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨some β, hβ, by simp⟩)
  refine BC.Subtype.keep (F := Γ.live ∪ S) hD Finset.subset_union_left
    (fun c hc => hcon hc) ?_ (fun β hβ => Finset.mem_union_right _ (hSα β hβ))
    (fun x hx => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
    (fun x hx => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
    hw hcw hcτ h
  intro x hx hnl hl'
  obtain ⟨h₁, h₂, h₃⟩ := hfresh x hl' hnl
  rcases Finset.mem_union.mp hx with hx | hx
  · exact hnl hx
  · simp only [S, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with (hx | hx) | ⟨β, hβ, hm⟩
    · exact h₁ hx
    · exact h₂ hx
    · have : β = some x := by simpa only [List.mem_toFinset, Option.mem_toList] using hm
      subst this
      exact h₃ hβ

/-- `HasType.restrict_fresh` for a well-formed value: the BC view of `w` is well formed and
    closed. -/
theorem HasType.restrict_fresh_wf {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' Γ_w : LftCtx} {Α Α_w : BC.LftSet} {ad : Bool} {w : Value} {τ : BC.Ty}
    (hwf : w.WellFormed D Δ Γ_w Α_w ad)
    (hcon : Γ.constraints ⊆ Γ'.constraints)
    (hfresh : ∀ x ∈ Γ'.live, x ∉ Γ.live →
      x ∉ w.toBC.lifetimes ∧ x ∉ τ.lifetimes ∧ some x ∉ Α)
    (hcτ : τ.Closed) (h : HasType D Δ Γ Α w τ) : HasType D Δ Γ' Α w τ :=
  HasType.restrict_fresh hD hcon hfresh hwf.toBC (hwf.weak hD).toBC_closed hcτ h

/-! ### (c) Kill-context ties -/

/-- A tie made in `Γ_t.killOpt β` (VML, ADT fields at `ζ`, …) transfers to every weakening `Γ'` of
    `Γ_t` in which `β` is dead (A7, A11). -/
theorem HasType.of_killTie {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_t Γ' : LftCtx}
    {β : Option Lifetime} {Α : BC.LftSet} {w : Value} {τ : BC.Ty}
    (h : HasType D Δ (Γ_t.killOpt β) Α w τ) (hle : BC.Ctx.Le Γ_t Γ') (hβ : BC.LftDead Γ' β) :
    HasType D Δ Γ' Α w τ :=
  HasType.mono ((hle.kill β).trans (BC.Ctx.Le.kill_dead hβ)) h

/-- `HasType.of_killTie` for a set of killed lifetimes. -/
theorem HasType.of_killSetTie {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_t Γ' : LftCtx}
    {K : Finset Lifetime} {Α : BC.LftSet} {w : Value} {τ : BC.Ty}
    (h : HasType D Δ (Γ_t.kill K) Α w τ) (hle : BC.Ctx.Le Γ_t Γ')
    (hK : ∀ γ ∈ K, BC.LftDead Γ' (some γ)) : HasType D Δ Γ' Α w τ :=
  HasType.mono (BorrowCheck.BC.Ctx.Le.killSet_of_dead hle hK) h

/-- A tie in `(Γ^Ω).killOpt β` transfers to `Γ'^Ω` for a weakening `Γ'` of `Γ` killing `β`. -/
theorem HasType.hctx_of_killTie {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    {β : Option Lifetime} {Α : BC.LftSet} {w : Value} {τ : BC.Ty} (hhw : Env.HiddenWf Γ Ω)
    (hle : BC.Ctx.Le Γ Γ')
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live → c.longer ∈ Γ'.live)
    (hβ : BC.LftDead (Env.hctx Γ' Ω) β)
    (h : HasType D Δ ((Env.hctx Γ Ω).killOpt β) Α w τ) :
    HasType D Δ (Env.hctx Γ' Ω) Α w τ :=
  HasType.of_killTie h (Env.hctx_le_of_le hhw hle hup_live) hβ

/-! ### Equivariance of forms (R27.24 §3 "renaming / `SubstLifetimes`")

Along a substitution compatible with the context, in the tight substituted context:
`HasType.substLifetimes` (`Reorg/Substitution.lean`); along a renaming, in the renamed context:
`HasType.renameLifetimes` below. Adding a fresh live lifetime: `Forgettable.addLive`,
`HasType.addLive` (`Reorg/Fresh.lean`). -/

/-- Equivariance of forms along a renaming (a bijection), in the plain renamed context
    `σ(Γ)`, from the public BC lemma `BC.subtypeBlock_substLifetimes`. -/
theorem HasType.renameLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime) [BC.LftRenaming σ] {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Ty} (h : HasType D Δ Γ Α v τ) :
    HasType D Δ (BC.LftCtx.substLifetimes σ Γ) (Α.image (Option.map σ))
      (v.substLifetimes σ) (τ.substLifetimes σ) := by
  unfold HasType at h ⊢
  rw [Value.toBC_renameLifetimes]
  exact (BC.subtypeBlock_substLifetimes (D := D) (Δ := Δ.toBC)).2.1 h

end BorrowCheck.LLBCA

end
