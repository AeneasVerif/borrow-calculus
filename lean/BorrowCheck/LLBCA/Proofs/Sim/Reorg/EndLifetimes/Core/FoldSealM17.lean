module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OrcLoanForgettable

/-!
# The fold seal: kill-forms of the mutable-borrow fields of a folded value (round m17)

A folded value types its fields against their declared types (`Value.WellFormed`'s ADT clause,
`HasType D Δ (Γ.killOpt ζ) Α vs[k] τf[k]`). When the declared type of field `k` is a mutable-borrow
type `&β mut X` (promise = current) and the value has no fold anchor, a mutable borrow
`&α mut (τ_p | w)` stored there has its kill-form `kill(Ξ, α) ⊢ w : τ_p`
(`Env.foldSeal_killForm_m17`). Subtype-MutableBorrow gives `X ≤ τ_p` and `w ≤ X` (the latter at
the index filtered below `α`, which is dead after killing `α`); Subtype-MutableBorrow-Dead-Right
gives the forgettability of the field, hence its kill-step. This discharges the kept members of
gap G2 (`reports/bc3-atk-g1g2-m16.md` §1). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (m17): **a fold-sealed position**: `ρ` is the field `k` of a folded value without
    fold anchor read at `π_f`, whose declared type is a mutable-borrow type with the same promise
    and current. -/
def Env.FoldSealAtM17 (D : BC.DeclCtx) (s : Env) (ρ : Path) : Prop :=
  ∃ (π_f : Path) (k : Nat) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (T_d : BC.TypeDecl)
    (β : Option BC.LftVar) (X : BC.Ty),
    ρ = π_f ++ [PathElem.field k] ∧
    EnvRead s π_f (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    D.HasTypeDecl T T_d ∧
    (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some (.mutBorrow β X X)

/-- **The fold seal** (m17): a mutable borrow at a fold-sealed position has its kill-form. -/
theorem Env.foldSeal_killForm_m17 {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx} {s : Env}
    {ρ : Path} (hD : D.WellFormed) (hwf : Env.WellFormed D Δ Ξ s true) (hΞ : Env.hctx Ξ s = Ξ)
    (h : Env.FoldSealAtM17 D s ρ) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hr : EnvRead s ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  obtain ⟨π_f, k, T, n, αs, θ₀, τs, vs, ηs, φ, T_d, β, X, rfl, hrf, hT, hk⟩ := h
  obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π_f.projs) (π₁ := [PathElem.field k])
    (pos := π_f.pos) hr
  obtain rfl := EnvRead.det hv₁ hrf
  obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hrx
  cases Read.det hcr (.base rfl rfl)
  simp only [Value.childAt] at hc
  obtain ⟨Α, hvwf⟩ := hwf.readValue_ext hΞ hrf
  simp only [Value.WellFormed, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    Option.getD_some] at hvwf
  obtain ⟨T_d', hT', -, -, -, -, -, -, -, -, hty, -⟩ := hvwf
  obtain rfl := BC.DeclCtx.HasTypeDecl.unique hT' hT
  obtain ⟨hkf, hkτ⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨hkv, hkc⟩ := List.getElem?_eq_some_iff.mp hc
  have hsub := hty trivial k hkv hkf
  rw [hkc, hkτ] at hsub
  unfold HasType at hsub
  simp only [Value.toBC, BC.LftCtx.killOpt, BC.LftVar.monadLift_eq_ofOpt] at hsub
  obtain ⟨Α', hmbwf⟩ := hwf.readValue_ext hΞ hr
  have hwτ : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC :=
    (Value.WellFormed.toBC (v := .mutBorrow ℓ α₀ α τ_p_0 τ_p w) hmbwf).toWF
      (Value.WellFormed.toBC_closed (v := .mutBorrow ℓ α₀ α τ_p_0 τ_p w) hmbwf)
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hwτ
  have hle : BC.Ctx.Le Ξ (Ξ.killOpt α) := BC.Ctx.Le.kill_self Ξ α
  unfold HasType
  cases BC.Subtype.toTransFree hD hwτ hsub with
  | refl he =>
      simp only [BC.Ty.mutBorrow.injEq] at he
      obtain ⟨-, rfl, rfl⟩ := he
      exact .reflOld rfl
  | mutBorrow h0 h1 hge hp hcur hwp =>
      simp only [BC.Ty.mutBorrow.injEq, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at h0 h1
      obtain ⟨rfl, rfl, rfl⟩ := h0
      obtain ⟨-, rfl, rfl⟩ := h1
      have hc' : BC.SubtypeTF D Δ.toBC (Ξ.killOpt α) ∅ w.toBC X :=
        (hcur.mono hle).retarget_alpha fun b hb =>
          Or.inl (BC.LftDead.of_le_kill (hle.lftLe (BC.LftSet.le_of_mem_filterLe hb)))
      exact hc'.toSubtype.trans (hp.mono hle).toSubtype
  | mutBorrowDeadRight h1 hd hf hc₁ hc₂ =>
      refine Env.landedKillForm_of_forgettable (ℓ := ℓ) (α₀ := α₀) (τ_p_0 := τ_p_0) hD hf hwτ ?_
        (BC.Ctx.Le.refl _)
      simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]
      exact .nil
  | _ => simp_all

end BorrowCheck.LLBCA

end
