module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RForms297
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CarryR262

/-!
# The reach-tracked kill-step carry of a callee body (round m297A, RET-KS V2)

The reach-tracked forms (`Env.RFormsS_m297A`, `RForms297.lean`) read a subject's kill-step at its
view when the view is in `H` (hidden), at its initial lifetime otherwise. Their carried form splits
them into a family of outer-view kill-step clauses (`Call.Env.CallerKillStepsV`), so that the
context-generic transports of those clauses (shifts, `congr_outFrames`, writes, renamings) serve
them:
- `x = none`: the pairs `α₀ ∈ S`, `a ∈ H`, at the view, in `Θ`;
- `x = some y`: the pairs `α₀ = y ∈ S` (every view), at the view, in `Θ` killed at `y` — the view
  is below `α₀` (`viewLe`), so it is dead there and the clause is the kill-step at `α₀`.
`Env.RFormsX_m297A` is that family; `Env.RFormsX_m297A.ofS` / `.toS` convert at a state whose
views are below their initial lifetimes.

The carry `Env.RCarry_m297A D Δ L Ξ Ω Ξ' Ω'`: for every exempt family `Φ` below `L` with P3-NR
at the source (`Env.TrackedUnexposedR_m210C`, the reach-closed member fact the crossing steps
need), at every depth `k`, for every `F ⊆ L \ Φ k`, the forms at the subjects reached from `F`
(`reach_Ω(F)`, with `H = hidden(Ω)`, both recomputed at the target: hides, reveals, renamings and
Ends change the anchor pairs and the hidden lifetimes) are carried, typed in the step's own context, thawed. It composes along
the N half (`Env.NCarryR_m262B`, which carries P3-NR).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only (round m297A): the pairs of the component `x` of the reach-tracked forms. -/
def Env.rPair_m297A (S H : Finset Lifetime) : Option Lifetime → Lifetime → Lifetime → Prop
  | none => fun α₀ a => α₀ ∈ S ∧ a ∈ H
  | some y => fun α₀ _ => α₀ = y ∧ α₀ ∈ S

/-- Proof-only (round m297A): **the reach-tracked forms, as outer-view clauses**: for every `x`,
    the outer-view kill-steps of the pairs `Env.rPair_m297A S H x`, in `Θ` killed at `x`. -/
def Env.RFormsX_m297A (D : BC.DeclCtx) (Δ : TyVarCtx) (S H : Finset Lifetime) (Θ : LftCtx)
    (E : Env) : Prop :=
  ∀ x : Option Lifetime, Call.Env.CallerKillStepsV D Δ (Env.rPair_m297A S H x) (Θ.killOpt x) E

/-- A view below the killed lifetime is dead. -/
theorem Env.lftDead_kill_of_le_m297A {Θ : LftCtx} {a y : Lifetime}
    (hle : BC.LftLe Θ (some a) (some y)) : BC.LftDead (Θ.killOpt (some y)) (some a) :=
  .dead rfl fun h => (BC.LftLive.kill_some_iff.mp h).2 hle

/-- **From the forms read at `rSel` to the clause family**, at a state whose views are below their
    initial lifetimes in `Θ`. -/
theorem Env.RFormsS_m297A.toX {S H : Finset Lifetime} {Θ : LftCtx} {E : Env}
    (hvl : ∀ {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead E π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → BC.LftLe Θ (some a) (some α₀))
    (h : Env.RFormsS_m297A D Δ S H Θ E) : Env.RFormsX_m297A D Δ S H Θ E := by
  intro x
  cases x with
  | none =>
      intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
      have ht := h π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP.1
      rw [Env.rSel_of_mem_m297A hP.2] at ht
      exact ht
  | some y =>
      intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
      obtain ⟨rfl, hS⟩ := hP
      have ht := h π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hS
      rw [BC.LftCtx.kill_eq_of_dead (Env.lftDead_kill_of_le_m297A (hvl hr))]
      by_cases hH : a ∈ H
      · rw [Env.rSel_of_mem_m297A hH] at ht
        exact (Env.estPair_of_killStep_m107B (hvl hr) ht).2 (Option.some_ne_none _)
      · rwa [Env.rSel_of_not_mem_m297A hH] at ht

/-- **From the clause family to the forms read at `rSel`**, at a state whose views are below their
    initial lifetimes in `Θ`. -/
theorem Env.RFormsX_m297A.toS {S H : Finset Lifetime} {Θ : LftCtx} {E : Env}
    (hvl : ∀ {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead E π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → BC.LftLe Θ (some a) (some α₀))
    (h : Env.RFormsX_m297A D Δ S H Θ E) : Env.RFormsS_m297A D Δ S H Θ E := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hS
  by_cases hH : a ∈ H
  · rw [Env.rSel_of_mem_m297A hH]
    exact h none π ℓ α₀ a τ_p_0 τ_p w hr hnv hout ⟨hS, hH⟩
  · rw [Env.rSel_of_not_mem_m297A hH]
    have ht := h (some α₀) π ℓ α₀ a τ_p_0 τ_p w hr hnv hout ⟨rfl, hS⟩
    rwa [BC.LftCtx.kill_eq_of_dead (Env.lftDead_kill_of_le_m297A (hvl hr))] at ht

/-- Fewer subjects and a weaker typing context keep the clause family. -/
theorem Env.RFormsX_m297A.mono {S S' H H' : Finset Lifetime} {Θ Θ' : LftCtx} {E : Env}
    (h : Env.RFormsX_m297A D Δ S H Θ E) (hS : S' ⊆ S) (hH' : H' ⊆ H) (hle : BC.Ctx.Le Θ Θ') :
    Env.RFormsX_m297A D Δ S' H' Θ' E := by
  intro x
  cases x with
  | none => exact (h none).mono (fun _ _ hP => ⟨hS hP.1, hH' hP.2⟩) (hle.kill none)
  | some y => exact (h (some y)).mono (fun _ _ hP => ⟨hP.1, hS hP.2⟩) (hle.kill _)

/-- The clause family reads only the frames below the current one. -/
theorem Env.RFormsX_m297A.congr_outFrames {S H : Finset Lifetime} {Θ : LftCtx} {E E' : Env}
    (hout : E'.outFrames = E.outFrames) (h : Env.RFormsX_m297A D Δ S H Θ E) :
    Env.RFormsX_m297A D Δ S H Θ E' :=
  fun x => (h x).congr_outFrames hout

/-- `Env.RFormsX_m297A.congr_outFrames` at every depth. -/
theorem Env.RFormsX_m297A.iterate_congr_outFrames {S H : Finset Lifetime} {Θ : LftCtx}
    {E E' : Env} (hout : E'.outFrames = E.outFrames) (k : Nat)
    (h : Env.RFormsX_m297A D Δ S H Θ (Env.outFrames^[k] E)) :
    Env.RFormsX_m297A D Δ S H Θ (Env.outFrames^[k] E') :=
  fun x => (h x).iterate_congr_outFrames hout k

/-! ### The carry -/

/-- Proof-only (round m297A): **the reach-tracked kill-step carry** from `Ω` in `Ξ` to `Ω'` in
    `Ξ'`, for the caller family `L`: given P3-NR at the source for an exempt family `Φ` below `L`,
    at every depth `k`, for every `F ⊆ L \ Φ k`, the clause family at the subjects reached from
    `F` (with the hidden lifetimes as `H`) is carried, typed in the step's own context, thawed. -/
def Env.RCarry_m297A (D : BC.DeclCtx) (Δ : TyVarCtx) (L : Finset Lifetime) (Ξ : LftCtx)
    (Ω : Env) (Ξ' : LftCtx) (Ω' : Env) : Prop :=
  ∀ Φ : Nat → Finset Lifetime, (∀ k, Φ k ⊆ L) → Env.TrackedUnexposedR_m210C D (fun _ => L) Φ Ω →
    ∀ (k : Nat) (F : Finset Lifetime), F ⊆ L \ Φ k →
      Env.RFormsX_m297A D Δ (Ω.reach F) Ω.hidden.toFinset (Env.hctx Ξ.thaw Ω)
        (Env.outFrames^[k] Ω) →
      Env.RFormsX_m297A D Δ (Ω'.reach F) Ω'.hidden.toFinset (Env.hctx Ξ'.thaw Ω')
        (Env.outFrames^[k] Ω')

theorem Env.RCarry_m297A.refl {L : Finset Lifetime} (Ξ : LftCtx) (Ω : Env) :
    Env.RCarry_m297A D Δ L Ξ Ω Ξ Ω :=
  fun _ _ _ _ _ _ h => h

theorem Env.RCarry_m297A.of_eq {L : Finset Lifetime} {Ξ : LftCtx} {Ω Ω' : Env} (h : Ω' = Ω) :
    Env.RCarry_m297A D Δ L Ξ Ω Ξ Ω' := by
  subst h
  exact Env.RCarry_m297A.refl Ξ Ω'

/-- **Composition along the N half**: P3-NR at the intermediate state is the N half's. -/
theorem Env.RCarry_m297A.trans {L : Finset Lifetime} {Ξ Ξ₁ Ξ₂ : LftCtx} {Ω Ω₁ Ω₂ : Env}
    (h₁ : Env.RCarry_m297A D Δ L Ξ Ω Ξ₁ Ω₁) (hN : Env.NCarryR_m262B D L Ω Ω₁)
    (h₂ : Env.RCarry_m297A D Δ L Ξ₁ Ω₁ Ξ₂ Ω₂) : Env.RCarry_m297A D Δ L Ξ Ω Ξ₂ Ω₂ :=
  fun Φ hΦ hR k F hF h =>
    h₂ Φ hΦ (hN L subset_rfl Φ hΦ hR) k F hF (h₁ Φ hΦ hR k F hF h)

/-- A carry for a family is one for a smaller family, its P3-NR premise given by the larger one. -/
theorem Env.RCarry_m297A.mono {L L' : Finset Lifetime} {Ξ Ξ' : LftCtx} {Ω Ω' : Env}
    (h : Env.RCarry_m297A D Δ L Ξ Ω Ξ' Ω') (hL : L' ⊆ L)
    (hR : ∀ Φ : Nat → Finset Lifetime, (∀ k, Φ k ⊆ L') →
      Env.TrackedUnexposedR_m210C D (fun _ => L') Φ Ω →
      ∃ Φ' : Nat → Finset Lifetime, (∀ k, Φ' k ⊆ L) ∧ (∀ k, Φ' k ⊆ Φ k ∪ (L \ L')) ∧
        Env.TrackedUnexposedR_m210C D (fun _ => L) Φ' Ω) :
    Env.RCarry_m297A D Δ L' Ξ Ω Ξ' Ω' := by
  intro Φ hΦ hR' k F hF hx
  obtain ⟨Φ', hΦ', hsub, hR''⟩ := hR Φ hΦ hR'
  refine h Φ' hΦ' hR'' k F (fun a ha => ?_) hx
  obtain ⟨haL, haΦ⟩ := Finset.mem_sdiff.mp (hF ha)
  refine Finset.mem_sdiff.mpr ⟨hL haL, fun h' => ?_⟩
  rcases Finset.mem_union.mp (hsub k h') with h' | h'
  · exact haΦ h'
  · exact (Finset.mem_sdiff.mp h').2 haL

/-- Proof-only (round m297A): **the reach-tracked carry without the P3-NR premise**, for every
    `F ⊆ L` — what the steps that cross no outer borrow give; it composes without the N half and
    gives `Env.RCarry_m297A`. -/
def Env.RCarryF_m297A (D : BC.DeclCtx) (Δ : TyVarCtx) (L : Finset Lifetime) (Ξ : LftCtx)
    (Ω : Env) (Ξ' : LftCtx) (Ω' : Env) : Prop :=
  ∀ (k : Nat) (F : Finset Lifetime), F ⊆ L →
    Env.RFormsX_m297A D Δ (Ω.reach F) Ω.hidden.toFinset (Env.hctx Ξ.thaw Ω)
      (Env.outFrames^[k] Ω) →
    Env.RFormsX_m297A D Δ (Ω'.reach F) Ω'.hidden.toFinset (Env.hctx Ξ'.thaw Ω')
      (Env.outFrames^[k] Ω')

theorem Env.RCarryF_m297A.toR {L : Finset Lifetime} {Ξ Ξ' : LftCtx} {Ω Ω' : Env}
    (h : Env.RCarryF_m297A D Δ L Ξ Ω Ξ' Ω') : Env.RCarry_m297A D Δ L Ξ Ω Ξ' Ω' :=
  fun _ _ _ k F hF hs => h k F (fun _ ha => (Finset.mem_sdiff.mp (hF ha)).1) hs

theorem Env.RCarryF_m297A.refl {L : Finset Lifetime} (Ξ : LftCtx) (Ω : Env) :
    Env.RCarryF_m297A D Δ L Ξ Ω Ξ Ω :=
  fun _ _ _ h => h

theorem Env.RCarryF_m297A.trans {L : Finset Lifetime} {Ξ Ξ₁ Ξ₂ : LftCtx} {Ω Ω₁ Ω₂ : Env}
    (h₁ : Env.RCarryF_m297A D Δ L Ξ Ω Ξ₁ Ω₁) (h₂ : Env.RCarryF_m297A D Δ L Ξ₁ Ω₁ Ξ₂ Ω₂) :
    Env.RCarryF_m297A D Δ L Ξ Ω Ξ₂ Ω₂ :=
  fun k F hF h => h₂ k F hF (h₁ k F hF h)

/-- An `Env.RCarryF_m297A` before an `Env.RCarry_m297A`: P3-NR at the intermediate state from the
    N half. -/
theorem Env.RCarryF_m297A.transR {L : Finset Lifetime} {Ξ Ξ₁ Ξ₂ : LftCtx} {Ω Ω₁ Ω₂ : Env}
    (h₁ : Env.RCarryF_m297A D Δ L Ξ Ω Ξ₁ Ω₁) (hN : Env.NCarryR_m262B D L Ω Ω₁)
    (h₂ : Env.RCarry_m297A D Δ L Ξ₁ Ω₁ Ξ₂ Ω₂) : Env.RCarry_m297A D Δ L Ξ Ω Ξ₂ Ω₂ :=
  h₁.toR.trans hN h₂

/-- **A step keeping the frames below the current one, with no new anchor pair, no new hidden
    lifetime and a weaker context** carries the reach-tracked forms: the subjects at the target are
    subjects at the source (the reach only shrinks), at the same positions with the same
    contents. -/
theorem Env.RCarryF_m297A.of_outFrames {L : Finset Lifetime} {Ξ Ξ' : LftCtx} {Ω Ω' : Env}
    (hout : Ω'.outFrames = Ω.outFrames) (hanc : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden)
    (hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ'.thaw Ω')) :
    Env.RCarryF_m297A D Δ L Ξ Ω Ξ' Ω' :=
  fun k _ _ h =>
    (Env.RFormsX_m297A.iterate_congr_outFrames hout k h).mono
      (Env.reach_mono_of_anchors subset_rfl hanc)
      (fun a ha => List.mem_toFinset.mpr (hhid a (List.mem_toFinset.mp ha))) hle

end BorrowCheck.LLBCA

end
