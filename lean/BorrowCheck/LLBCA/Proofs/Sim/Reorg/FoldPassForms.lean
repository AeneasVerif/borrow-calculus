module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterFormsTouch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDSame
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWalkEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.InsideFolded

@[expose] public section

/-! # The outer forms of the fold pass's own outer steps (proof layer)

Round 53 (`reports/bc3-w1-r53.md`): the outer-forms slice (`Call.Env.OuterFormsCarry`) of the
former `structWrap` and `norm` fields of the pass's crossing record was derived from narrower facts.

* **structWrap** (`Env.WrapStepAtDepthF.outerForms_fp`): the ⊥-wrap at depth along any
  structural path is `Call.Env.OuterFormsCarry.outerWrapAt_oft`, given the crossing fact of the
  crossed dead hidden-`α₀` borrows (`Env.OuterWrapCrossH`). No reader since round m175A (the field
  was deleted); kept for reference.
* **norm**: `Env.NormStepAt`, the data of a NORM at depth (read by `Env.NormStepGuarded_m172A`).
  Round m188B: the NORM-form route (`Env.NormCrossH`, `Env.NormNewForm`, `Env.NormNewFormLive`,
  `Env.NormProtA`, `Env.NormStepAtDepthFA`, `Env.NormStepAtDepthF.outerForms_fp` and its helpers)
  is deleted: the guarded outer NORM carries the whole `Env.FoldPassCarryX` from its guard alone
  (`Env.NormStepAtDepthF.killCarry_guard_m188B`, `Reorg/FoldPassGuardCarry.lean`). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only: **the data of a NORM at depth** (the body of `Env.NormStepAtDepthF`, round 55): the
    step's own data, so that facts about the normed borrow can be stated over them. -/
def Env.NormStepAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat) (Ω Ω' : Env)
    (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w f' : Value) (act : Bool) : Prop :=
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong act P ∧ (act = true → BC.LftDead (Env.hctx Γ Ω) α) ∧
    Read vs[k] P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    Write vs[k] P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) f' ∧
    (Ω.curFrame.bindings.length ≤ i → ∀ P' S x, P = P' ++ S → Read vs[k] P' x →
      vs[k].ForgetFreeAlong P' → ∀ a ∈ x.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    (.mutBorrow ℓ α₀ α τ_p_0 τ_p w : Value).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Ω' = Ω.update i out

/-- **The outer forms across a ⊥-wrap at depth along any structural path**
    (`Call.Env.OuterFormsCarry.outerWrapAt_oft`), given the crossing fact of the crossed dead
    hidden-`α₀` borrows. -/
theorem Env.WrapStepAtDepthF.outerForms_fp {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.WrapStepAtDepthF D Δ Γ Ω Ω') (hH : Env.OuterWrapCrossH D Δ Ω Ω')
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) (L : Nat → Finset Lifetime)
    (Ξ : LftCtx) : Call.Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
    hrK, hw, -, -, hrc, hwP, -, -, -, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact Call.Env.OuterFormsCarry.outerWrapAt_oft hk (p := i) (Q := Q) (.base hl hrK)
    (.base hl hw rfl) hrc hwP hh ha
    (hH i x root out Q T n _ τs vs ηs ζ φ k hk P c f' τ_b hget hrK hw rfl hrc hwP)

end BorrowCheck.LLBCA

end
