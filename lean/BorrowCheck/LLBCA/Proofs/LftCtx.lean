module

public import BorrowCheck.LLBCA.LftCtx

@[expose] public section

/-!
# LLBCα lifetime contexts: the lifted operations on the underlying BC context

Each lifted operation acts on the underlying BC context (`toLftCtx`) as the
corresponding BC operation, and on the ghosts as stated in
`doc/Proofs/llbca.typ`, § Statement evaluation, *Lifetime contexts and ghost
lifetimes*.
-/

namespace BorrowCheck.LLBCA

namespace LftCtx

theorem toLftCtx_ofBC (Γ : BC.LftCtx) : (ofBC Γ).toLftCtx = Γ := rfl
@[simp] theorem ghosts_ofBC (Γ : BC.LftCtx) : (ofBC Γ).ghosts = ∅ := rfl

theorem toLftCtx_freeze (Γ : LftCtx) : Γ.freeze.toLftCtx = Γ.toLftCtx.freeze := rfl
@[simp] theorem ghosts_freeze (Γ : LftCtx) : Γ.freeze.ghosts = Γ.ghosts := rfl

theorem toLftCtx_killSet (Γ : LftCtx) (A : Finset BC.Lifetime) :
    (Γ.killSet A).toLftCtx = Γ.toLftCtx.killSet A := rfl
@[simp] theorem ghosts_killSet (Γ : LftCtx) (A : Finset BC.Lifetime) :
    (Γ.killSet A).ghosts = Γ.ghosts ∩ (Γ.toLftCtx.killSet A).live := rfl

theorem toLftCtx_kill (Γ : LftCtx) (α : Option BC.Lifetime) :
    (Γ.kill α).toLftCtx = Γ.toLftCtx.kill α := rfl
@[simp] theorem ghosts_kill_some (Γ : LftCtx) (α : BC.Lifetime) :
    (Γ.kill (some α)).ghosts = Γ.ghosts ∩ (Γ.toLftCtx.killSet {α}).live := rfl
@[simp] theorem ghosts_kill_none (Γ : LftCtx) : (Γ.kill none).ghosts = Γ.ghosts := by
  simp only [kill, BC.LftCtx.kill]
  exact Finset.inter_eq_left.mpr Γ.ghostsLive

theorem anchors_kill_none (Γ : LftCtx) : (Γ.kill none).anchors = Γ.anchors := by
  simp only [kill, BC.LftCtx.kill]
  exact Finset.filter_true_of_mem fun p hp => Γ.anchorsFrozen p hp

theorem kill_none (Γ : LftCtx) : Γ.kill none = Γ := by
  have h := ghosts_kill_none Γ
  have h' := anchors_kill_none Γ
  cases Γ
  simp_all [kill, BC.LftCtx.kill]

theorem kill_some (Γ : LftCtx) (α : BC.Lifetime) :
    Γ.kill (some α) = Γ.killSet {α} := rfl

theorem toLftCtx_freshBelow (Γ : LftCtx) (γ : BC.Lifetime) :
    (Γ.freshBelow γ).toLftCtx = Γ.toLftCtx.freshBelow γ := rfl
@[simp] theorem ghosts_freshBelow (Γ : LftCtx) (γ : BC.Lifetime) :
    (Γ.freshBelow γ).ghosts = Γ.ghosts := rfl

theorem toLftCtx_addLive (Γ : LftCtx) (α : BC.Lifetime) :
    (Γ.addLive α).toLftCtx = Γ.toLftCtx.addLive α := rfl
@[simp] theorem ghosts_addLive (Γ : LftCtx) (α : BC.Lifetime) :
    (Γ.addLive α).ghosts = Γ.ghosts := rfl

theorem toLftCtx_addConstraint (Γ : LftCtx) (c : BC.LftConstraint)
    (h₁ : c.shorter ∈ Γ.live) (h₂ : c.longer ∈ Γ.live) :
    (Γ.addConstraint c h₁ h₂).toLftCtx = Γ.toLftCtx.addConstraint c h₁ h₂ := rfl
@[simp] theorem ghosts_addConstraint (Γ : LftCtx) (c : BC.LftConstraint)
    (h₁ : c.shorter ∈ Γ.live) (h₂ : c.longer ∈ Γ.live) :
    (Γ.addConstraint c h₁ h₂).ghosts = Γ.ghosts := rfl

theorem toLftCtx_substLifetimes (σ : BC.Lifetime → BC.Lifetime) (Γ : LftCtx) :
    (substLifetimes σ Γ).toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx := rfl
@[simp] theorem ghosts_substLifetimes (σ : BC.Lifetime → BC.Lifetime) (Γ : LftCtx) :
    (substLifetimes σ Γ).ghosts = Γ.ghosts.image σ := rfl

/-- Lifetime ending selects the killed context (`BC.LftCtx.endLifetimes`, lifted). -/
@[reducible]
noncomputable def endLifetimes (Γ : LftCtx) (Alpha : Finset BC.Lifetime) : LftCtx :=
  Γ.killSet Alpha

theorem toLftCtx_endLifetimes (Γ : LftCtx) (A : Finset BC.Lifetime) :
    (Γ.endLifetimes A).toLftCtx = Γ.toLftCtx.endLifetimes A := rfl
@[simp] theorem ghosts_endLifetimes (Γ : LftCtx) (A : Finset BC.Lifetime) :
    (Γ.endLifetimes A).ghosts = Γ.ghosts ∩ (Γ.toLftCtx.killSet A).live := rfl

theorem killGhosts_def (Γ : LftCtx) : Γ.killGhosts = Γ.toLftCtx.killSet Γ.ghosts := rfl

theorem ext' {Γ Γ' : LftCtx} (h₁ : Γ.toLftCtx = Γ'.toLftCtx) (h₂ : Γ.ghosts = Γ'.ghosts)
    (h₃ : Γ.anchors = Γ'.anchors := by first | rfl | assumption) :
    Γ = Γ' := by
  cases Γ
  cases Γ'
  simp_all

theorem Le.toBC {Γ Γ' : LftCtx} (h : Γ.Le Γ') : Γ.toLftCtx.Le Γ'.toLftCtx := h.1

theorem Le.ghosts {Γ Γ' : LftCtx} (h : Γ.Le Γ') : Γ.ghosts = Γ'.ghosts := h.2.1

theorem Le.anchors {Γ Γ' : LftCtx} (h : Γ.Le Γ') : Γ.anchors = Γ'.anchors := h.2.2

/-- A frozen lifetime which `kill(Γ, Α)` keeps live stays frozen there. -/
theorem mem_killSet_frozen {Γ : BC.LftCtx} {A : Finset BC.Lifetime} {r : BC.Lifetime}
    (hr : r ∈ Γ.frozen) (hl : BC.LftLive (Γ.killSet A) r) : r ∈ (Γ.killSet A).frozen := by
  classical
  simp only [BC.LftLive, BC.LftCtx.killSet, Finset.mem_filter] at hl ⊢
  exact ⟨hr, hl.2⟩

/-- `kill(Γ, Α)` keeps the anchors which it keeps live (RC-11b, RC-22: anchors are frozen). -/
theorem mem_anchors_killSet {Γ : LftCtx} {A : Finset BC.Lifetime} {g r : BC.Lifetime}
    (ha : (g, r) ∈ Γ.anchors) (hg : BC.LftLive (Γ.toLftCtx.killSet A) g)
    (hl : BC.LftLive (Γ.toLftCtx.killSet A) r) :
    (g, r) ∈ (Γ.killSet A).anchors :=
  Finset.mem_filter.mpr ⟨ha, mem_killSet_frozen (Γ.anchorsFrozen _ ha).1 hg,
    mem_killSet_frozen (Γ.anchorsFrozen _ ha).2 hl⟩

/-- When `kill(Γ, Α)` ends no frozen lifetime, it keeps all the anchors. -/
theorem anchors_killSet_of_frozen_live {Γ : LftCtx} {A : Finset BC.Lifetime}
    (h : ∀ r ∈ Γ.frozen, BC.LftLive (Γ.toLftCtx.killSet A) r) :
    (Γ.killSet A).anchors = Γ.anchors :=
  Finset.filter_true_of_mem fun p hp =>
    ⟨mem_killSet_frozen (Γ.anchorsFrozen p hp).1 (h _ (Γ.anchorsFrozen p hp).1),
      mem_killSet_frozen (Γ.anchorsFrozen p hp).2 (h _ (Γ.anchorsFrozen p hp).2)⟩

end LftCtx

end BorrowCheck.LLBCA
