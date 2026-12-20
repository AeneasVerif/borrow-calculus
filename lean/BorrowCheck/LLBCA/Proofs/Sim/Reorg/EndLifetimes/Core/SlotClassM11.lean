module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.MovingKitM9
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndPins

/-!
# The moving kit's residue for the subject class (round m11)

The residue of the moving kit is labelled by `Env.OffSlotM10` (`Core/FksExit.lean`). Here, for
the FKS-subject class of the phase start (`ReorgEnd.KSClass`):
* labels L5 and L6 are vacuous at a slot lifetime that is neither frozen in the phase's stored
  context nor hidden (`Env.OffSlotM10.notFrozen_m11`); a class member that is not hidden at the
  phase start is such a lifetime (`ReorgEnd.KSClass.notFrozen_m11`), which settles the
  cyclic-break row (`Env.OffSlotM10.ksClass_m11`);
* a reserved borrow present at the phase start with a live reservation has its initial future
  lifetime protected or not hidden (`ReorgEnd.resBorrow_prot_m11`): hidden lifetimes are
  constrained by no live lifetime outside their anchor chain, so the activation's new borrow is
  not in the class's hidden-unprotected part (`ReorgEnd.ksClass_activation_m11`).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **Off a covered slot, at a lifetime neither frozen nor hidden** (m11): labels L5 and L6 are
    vacuous — L5's payload context freezes `a` into `Ξ` (`NoOutliveFrozen.killSet_frozen`,
    `Env.frozen_subset_hctx`), and `Ξ`'s frozen lifetimes are those of the stored context and
    hidden ones (`Env.hctx_frozen`, `Env.frz_subset_hidden`) — and label L2 is an anonymous
    binding off the forgettability steps (the twin of `Env.OffSlotM10.dead_m10`). -/
theorem Env.OffSlotM10.notFrozen_m11 {D : BC.DeclCtx} {Δ : TyVarCtx} {K Ξ : BC.LftCtx}
    {s : Env} {π : Path} {a : Lifetime} {u : Value} (hW : Env.hctx K s = Ξ)
    (hsrc : Env.PhaseSrcM6 D Δ Ξ s) (hfz : a ∉ K.frozen) (hh : a ∉ s.hidden)
    (hru : EnvRead s π u) (h : Env.OffSlotM10 Ξ s π a) :
    ¬ s.OutsideCurFrame π ∨
      (∃ root, s.bindings[π.pos]? = some (.anon, root) ∧ ¬ root.ForgetAlong π.projs) ∨
      (∃ (x : String) (root : Value), s.bindings[π.pos]? = some (.named x, root) ∧
        ¬ root.ForgetFreeAlong π.projs ∧ ¬ Env.SourceSlotM10 s π) ∨
      (∃ (x : String) (root : Value), s.bindings[π.pos]? = some (.named x, root) ∧
        root.VisibleAlong π.projs) := by
  obtain ⟨hoff, hns⟩ := h
  have hnfz : a ∉ Ξ.frozen := by
    intro hx
    rw [← hW, Env.hctx_frozen] at hx
    rcases Finset.mem_union.mp hx with hk | hr
    · exact hfz hk
    · exact hh (List.mem_toFinset.mp (Env.frz_subset_hidden K s hr))
  obtain ⟨Γ₁, A₁, Ω₁, heq, hri⟩ := hsrc
  rcases hoff with h1 | h2 | ⟨x, root, hb, hff⟩ | h4 | h5 | h6
  · exact .inl h1
  · obtain ⟨b, root, hb⟩ : ∃ b root, s.bindings[π.pos]? = some (b, root) := by
      cases hru with
      | base hl _ =>
          simp only [Env.lookup] at hl
          cases hget : s.bindings[π.pos]? with
          | none => simp [hget] at hl
          | some p => exact ⟨p.1, p.2, rfl⟩
    cases b with
    | named x => exact absurd hb (h2 x root)
    | anon =>
        exact .inr (.inl ⟨root, hb, fun hfa => hns ⟨.anon, root, hb, .inl ⟨rfl, hfa⟩⟩⟩)
  · exact .inr (.inr (.inl ⟨x, root, hb, hff, hns⟩))
  · exact .inr (.inr (.inr h4))
  · have hx : a ∈ (Env.hctx (Γ₁.kill A₁) s).frozen := by
      apply Env.frozen_subset_hctx
      rw [BC.NoOutliveFrozen.killSet_frozen hri.group]
      exact h5 Γ₁ hri.varFrozen
    rw [← heq] at hx
    exact absurd hx hnfz
  · rcases h6 with hx | hx
    · exact absurd hx hnfz
    · exact absurd hx hh

/-- **A class member not hidden at the phase start is not frozen** (m11): KSClass's hidden part
    needs a hidden initial lifetime, its outer part a non-frozen one. -/
theorem ReorgEnd.KSClass.notFrozen_m11 {Γ : BC.LftCtx} {Ω t : Env} {π : Path} {a : Lifetime}
    {o : Option Lifetime} (hc : ReorgEnd.KSClass Γ Ω t π a o) (hh : a ∉ Ω.hidden) :
    a ∉ Γ.frozen := by
  obtain ⟨hab, -⟩ := hc
  rcases hab with ha | ⟨-, ha⟩
  · exact absurd (List.mem_toFinset.mp (Finset.mem_sdiff.mp ha).1) hh
  · exact fun hf => ha.1 (Finset.mem_union_left _ hf)

/-- **The cyclic-break row's residue for the class** (m11): at a step source of the phase, off a
    covered slot, for a class member whose initial lifetime is not hidden at the phase start,
    labels L5 and L6 are vacuous. (A member hidden at the phase start is the class's hidden part,
    whose slot is L6 by definition.) -/
theorem Env.OffSlotM10.ksClass_m11 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω s t : Env} {Ξ : BC.LftCtx} {π ρ : Path} {a : Lifetime}
    {o : Option Lifetime} {u : Value} (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hW : Env.hctx (Γ.kill Alpha) s = Ξ) (hsrc : Env.PhaseSrcM6 D Δ Ξ s)
    (hhid : ∀ x, x ∈ s.hidden ↔ x ∈ Ω.hidden) (hc : ReorgEnd.KSClass Γ Ω t ρ a o)
    (hh : a ∉ Ω.hidden) (hru : EnvRead s π u) (h : Env.OffSlotM10 Ξ s π a) :
    ¬ s.OutsideCurFrame π ∨
      (∃ root, s.bindings[π.pos]? = some (.anon, root) ∧ ¬ root.ForgetAlong π.projs) ∨
      (∃ (x : String) (root : Value), s.bindings[π.pos]? = some (.named x, root) ∧
        ¬ root.ForgetFreeAlong π.projs ∧ ¬ Env.SourceSlotM10 s π) ∨
      (∃ (x : String) (root : Value), s.bindings[π.pos]? = some (.named x, root) ∧
        root.VisibleAlong π.projs) := by
  have hfz : a ∉ (Γ.kill Alpha).frozen := by
    rw [BC.NoOutliveFrozen.killSet_frozen hgroup]
    exact hc.notFrozen_m11 hh
  exact Env.OffSlotM10.notFrozen_m11 hW hsrc hfz (fun hs => hh ((hhid a).mp hs)) hru h

/-- **A reserved borrow with a live reservation protects its hidden initial future lifetime**
    (m11): its well-formedness asks `α₀ ≤ β₀` in `Γ^Ω`, and a hidden lifetime above a `Γ`-live one
    is protected (`Env.prot_of_liveLe`: hidden lifetimes are constrained only through their anchor
    chains, `hidden_wf`). -/
theorem ReorgEnd.resBorrow_prot_m11 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) {ρ : Path} {res : Bool} {ℓ : LoanId}
    {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Ty} {τs : List BC.Ty}
    (hr : EnvRead Ω ρ (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) (hα₀ : α₀ ∈ Γ.live)
    (hβ₀ : β₀ ∈ Ω.hidden) : β₀ ∈ Env.prot Γ Ω := by
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
  exact Env.prot_of_liveLe hhw hα₀ hβ₀ hv.2.2.1

/-- Proof-only (m11, m12): **the reserved borrows of a run state come from the phase start**: a
    reserved borrow at `s` with reservation `α₀` and initial future lifetime `β₀` was, with the
    same pair, a reserved borrow of the phase start `Ω`. TRUE-argued (the phase's steps create no
    reserved borrow and keep the pair along moves and value subtyping, `reports/bc3-w2-m12.md` §3).
    Named residue of the activation's vacuity. (m11 also asked the reservation `Γ`-live; m12 derives
    it, `ReorgEnd.resBorrow_live_m12`.) -/
def ReorgEnd.ResBorrowProvM11 (Ω s : Env) : Prop :=
  ∀ {π : Path} {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime}
    {τ_p τ_f_0 τ_f : BC.Ty} {τs : List BC.Ty},
    EnvRead s π (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) →
    ∃ (ρ : Path) (res' : Bool) (ℓ' : LoanId) (α' : Lifetime)
      (β' : Option Lifetime) (τ_p' τ_f_0' τ_f' : BC.Ty) (τs' : List BC.Ty),
      EnvRead Ω ρ (.resBorrow res' ℓ' α₀ α' τ_p' τs' β₀ β' τ_f_0' τ_f')

/-- **A reserved borrow of a simulation state whose reservation dies in the phase has a live
    reservation** (m12): `all_valid` asks every reserved borrow's reservation live in `Γ^Ω`
    (`Value.AllValidLifetimes`), i.e. `Γ`-live or hidden, and a hidden lifetime is live in the
    phase context, where this one is dead. (The rules force it: an End phase exits only when no
    reserved borrow has a dead reservation, `Value.noLifetimeFor`, `reports/bc3-w2-m12.md` §1.) -/
theorem ReorgEnd.resBorrow_live_m12 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Alpha : Finset Lifetime} (hinv : Env.SimInvariant D Δ Γ [] Ω) {ρ : Path} {res : Bool}
    {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Ty}
    {τs : List BC.Ty} (hr : EnvRead Ω ρ (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f))
    (hdead : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀)) : α₀ ∈ Γ.live := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hnl : α₀ ∉ (Env.hctx (Γ.kill Alpha) Ω).live := by
    cases hdead with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq h => cases hα_eq; exact h
  cases hr with
  | @base root hl hrd =>
      obtain ⟨p, hget, rfl⟩ : ∃ p, Ω.bindings[ρ.pos]? = some p ∧ p.2 = root := by
        simp only [Env.lookup] at hl
        cases hget : Ω.bindings[ρ.pos]? with
        | none => simp [hget] at hl
        | some p =>
            simp only [hget, Option.map_some, Option.some.injEq] at hl
            exact ⟨p, rfl, hl⟩
      have hv := (hwf.allLive _ (List.mem_of_getElem? hget)).read hrd
      have hl₀ : α₀ ∈ (Env.hctx Γ Ω).live := hv.1
      rcases (Env.hctx_live_mem_iff Γ Ω α₀).mp hl₀ with h | h
      · exact h
      · exact absurd ((Env.hctx_live_mem_iff _ Ω α₀).mpr (.inr h)) hnl

/-- **The activation's new borrow is not in the class's hidden-unprotected part** (m11, m12): with
    the provenance of the activated reserved borrow (`ReorgEnd.ResBorrowProvM11`), its
    reservation, dead in the phase, was `Γ`-live at the phase start (`ReorgEnd.resBorrow_live_m12`),
    so its initial future lifetime `β₀`, the new borrow's initial lifetime, is protected there
    whenever it is hidden (`ReorgEnd.resBorrow_prot_m11`). So at ReservedBorrow-Activate, a member
    of KSClass at the new borrow is in its outer part, whose L5/L6 are vacuous by
    `Env.OffSlotM10.dead_m10`. -/
theorem ReorgEnd.ksClass_activation_m11 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω s : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hprov : ReorgEnd.ResBorrowProvM11 Ω s)
    {π_b : Path} {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime}
    {τ_p τ_f_0 τ_f : BC.Ty} {τs : List BC.Ty}
    (hrb : EnvRead s π_b (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f))
    (hdead : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀)) :
    ¬ (β₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω) := by
  intro hm
  obtain ⟨ρ, res', ℓ', α', β', τ_p', τ_f_0', τ_f', τs', hr⟩ := hprov hrb
  have hβ₀ : β₀ ∈ Ω.hidden := List.mem_toFinset.mp (Finset.mem_sdiff.mp hm).1
  exact (Finset.mem_sdiff.mp hm).2
    (ReorgEnd.resBorrow_prot_m11 hinv hr (ReorgEnd.resBorrow_live_m12 hinv hr hdead) hβ₀)

end BorrowCheck.LLBCA

end
