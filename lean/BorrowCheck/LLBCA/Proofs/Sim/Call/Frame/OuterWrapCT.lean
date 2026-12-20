module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterFormsTouch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossable

/-!
# The outer ⊥-wrap carries with crossing facts in the `Value.CrossTransfer` form (round 41)

The post-phase walk's gate produces its crossing facts as `Value.CrossTransfer` at a context `Θ`
(every context at least as dead as `Θ`), while `Env.KillCarry.outerWrapAtH` and
`Env.KillCarry.outerWrapAt_unc` ask them, and `Env.WrapCrossHAt`, at every context. Their readers
are the carried context `Env.hctx Ξ.thaw Ω` and its kills, so the twins below take the crossing
facts at `Θ` with `BC.Ctx.Le Θ (Env.hctx Ξ.thaw Ω)` (`hΘ`): `Env.KillCarry.outerWrapAtHCT` and
`Env.KillCarry.outerWrapAt_uncCT`, from `Env.KillStepsCarry.outerWrapAtCT`,
`Env.KillStepsCarryV.outerWrapAtCT` and `Env.OuterFormsCarry.outerWrapAt_oftCT`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **`Env.KillCarry` across an outer ⊥-wrap at depth, crossing facts at `Θ`** (the twin of
    `Env.KillCarry.outerWrapAtH`): the crossed borrows whose initial lifetime satisfies `Tr`
    (`hcross`) and the crossed dead borrows with a hidden initial lifetime (`hcrossH`) are retyped
    in every context at least as dead as `Θ`, and `Θ` is below the carried context (`hΘ`). The
    outer forms by `Env.OuterFormsCarry.outerWrapAt_oftCT`. -/
theorem Env.KillCarry.outerWrapAtHCT {L Φ : Nat → Finset Lifetime} {Ξ Θ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c f' : Value} {Tr : Lifetime → Prop} {k : Nat}
    {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {τ_b : BC.Ty}
    (hD : D.WellFormed) (hk : k < vs.length)
    (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hwfv : vs[k].WeakWellFormed D Δ) (hP : vs[k].BoxBorrowAlong P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors)
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
      (Tr α₀ ∨ ∃ b, α = some b ∧ Tr b) → Value.CrossTransfer D Δ Θ w w' τ_p)
    (hL : ∀ k' a, a ∈ L k' → Env.outOffset (k' + 1) Ω ≤ p → Tr a)
    (hcrossH : Env.WrapCrossHAtCT D Δ Θ Ω vs[k] P c τ_b)
    (hΘ : BC.Ctx.Le Θ (Env.hctx Ξ.thaw Ω)) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  have hctx : ∀ Θ' : BC.LftCtx, Env.hctx Θ' Ω' = Env.hctx Θ' Ω := fun Θ' =>
    Env.hctx_congr (fun a => by rw [hh]) (fun p => by rw [ha])
      (by cases hw with | base _ _ he => rw [he]; rfl)
  exact Env.KillCarry.ofOld
    ⟨Env.KillStepsCarry.outerWrapAtCT hk hr hw hrc hwP (hctx Ξ).symm hcross hΘ hL,
      Env.RevealCarry.outerWrapAt hD hk hr hw hwfv hP hrc hwP (hctx Ξ.thaw),
      Env.FrzCarry.walk hr (by simp [Value.IsContentContainer]) hw
        (fun p hp => by rw [ha]; exact hp),
      .ofReal (Env.KillStepsCarryV.outerWrapAtCT hk hr hw hrc hwP (hctx Ξ.thaw) hcross hΘ hL),
      Env.AnchCarryP_m155I.of_envWrite_m167B hr hw
        (fun _ _ _ _ hrd hwr => Value.AnchRootStep_m167B.fold hrd hwr)
        (fun p hp => by rw [ha]; exact hp)⟩
    (Env.OuterFormsCarry.outerWrapAt_oftCT hk hr hw hrc hwP hh ha hcrossH hΘ)

/-- **`Env.KillCarry` across an outer ⊥-wrap at depth with no crossing fact, the hidden crossing
    fact at `Θ`** (the twin of `Env.KillCarry.outerWrapAt_unc`): the kill-steps by `hunc`/`hunc'`
    as there, the outer forms by `Env.OuterFormsCarry.outerWrapAt_oftCT` (no residue). -/
theorem Env.KillCarry.outerWrapAt_uncCT {L Φ : Nat → Finset Lifetime} {Ξ Θ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c f' : Value} {k : Nat} {T : String} {n : Nat}
    {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {τ_b : BC.Ty}
    (hD : D.WellFormed) (hk : k < vs.length)
    (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hwfv : vs[k].WeakWellFormed D Δ) (hP : vs[k].BoxBorrowAlong P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors)
    (hunc : ∀ d, Env.outOffset (d + 1) Ω ≤ p → ∀ (P₁ P₂ : PathElems) (ℓ : LoanId)
      (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      P = P₁ ++ .deref :: P₂ → Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      α₀ ∈ L d → α₀ ∉ Φ d → False)
    (hunc' : ∀ d, Env.outOffset (d + 1) Ω ≤ p → ∀ (P₁ P₂ : PathElems) (ℓ : LoanId)
      (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      P = P₁ ++ .deref :: P₂ → Read vs[k] P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      ((α₀ ∈ L d ∧ α₀ ∉ Φ d) ∨ (a ∈ L d ∧ a ∉ Φ d)) → False)
    (hcrossH : Env.WrapCrossHAtCT D Δ Θ Ω vs[k] P c τ_b)
    (hΘ : BC.Ctx.Le Θ (Env.hctx Ξ.thaw Ω)) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  have hctx : ∀ Θ' : BC.LftCtx, Env.hctx Θ' Ω' = Env.hctx Θ' Ω := fun Θ' =>
    Env.hctx_congr (fun a => by rw [hh]) (fun p => by rw [ha])
      (by cases hw with | base _ _ he => rw [he]; rfl)
  exact Env.KillCarry.ofOld
    ⟨Env.KillStepsCarry.outerWrapAt_unc hk hr hw hrc hwP (hctx Ξ).symm hunc,
      Env.RevealCarry.outerWrapAt hD hk hr hw hwfv hP hrc hwP (hctx Ξ.thaw),
      Env.FrzCarry.walk hr (by simp [Value.IsContentContainer]) hw
        (fun p hp => by rw [ha]; exact hp),
      .ofReal (Env.KillStepsCarryV.outerWrapAt_unc hk hr hw hrc hwP (hctx Ξ.thaw) hunc'),
      Env.AnchCarryP_m155I.of_envWrite_m167B hr hw
        (fun _ _ _ _ hrd hwr => Value.AnchRootStep_m167B.fold hrd hwr)
        (fun p hp => by rw [ha]; exact hp)⟩
    (Env.OuterFormsCarry.outerWrapAt_oftCT hk hr hw hrc hwP hh ha hcrossH hΘ)

end BorrowCheck.LLBCA.Call

end
