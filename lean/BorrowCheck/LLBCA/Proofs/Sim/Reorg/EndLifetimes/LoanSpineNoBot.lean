module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.LoanSpineNorm
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLower

/-!
# Loan spines pass no `⊥` (R0′ item 4)

A loan spine (`Value.LoanSpineAlong`, the path of `Env.NormStepAtDepthF`, `Env.ActNormStep` and
`Env.LowerStepAtDepthF`) enters only tuples, boxes, mutable borrows, constructed ADTs, fake mutable
loans, shared loans, reserved loans with a current, conditionals and activated nodes. None of them,
nor its end (a mutable borrow, or a folded value), has a `⊥` BC view; a hidden shared loan is
transparent, and its content is again a node of the spine or its end. So no node of the spine, from
the root to the end, is `⊥` or has a `⊥` BC view (`Value.LoanSpineAlong.toBC_ne_bot`). In
particular the residue "a crossed borrow with no header-ful ancestor before a `⊥`" is vacuous for
these steps: every node between the folded value and a crossed borrow is a spine node. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The root of a loan spine whose end has no `⊥` view has no `⊥` view.** -/
theorem Value.LoanSpineAlong.root_toBC_ne_bot {act : Bool} :
    ∀ (P : PathElems) {v m : Value}, v.LoanSpineAlong act P → Read v P m →
      (∀ τ, m.toBC ≠ .bot τ) → ∀ τ, v.toBC ≠ .bot τ
  | [], v, m, _, hr, hm => by
      cases Read.det hr (.base rfl rfl)
      exact hm
  | e :: P, v, m, h, hr, hm => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have ihc := Value.LoanSpineAlong.root_toBC_ne_bot P (h.child hc).1 hrc hm
      intro τ hτ
      cases v with
      | shrLoan vis ℓ α w =>
          cases vis with
          | true => simp [Value.toBC] at hτ
          | false =>
              cases e with
              | loan =>
                  simp only [Value.childAt, Option.some.injEq] at hc
                  subst hc
                  exact ihc τ (by simpa [Value.toBC] using hτ)
              | _ => simp [Value.childAt] at hc
      | tuple vs => simp [Value.toBC] at hτ
      | variants => simp [Value.toBC] at hτ
      | box w => simp [Value.toBC] at hτ
      | mutBorrow => simp [Value.toBC] at hτ
      | fakeMutLoan => simp [Value.toBC] at hτ
      | activatedResBorrow => simp [Value.toBC] at hτ
      | activatedResLoan => simp [Value.toBC] at hτ
      | ifThenElse s b =>
          cases b with
          | true => simp [Value.toBC] at hτ
          | false => simp [Value.toBC] at hτ
      | resLoan res =>
          cases res with
          | true => simp [Value.toBC] at hτ
          | false => simp [Value.LoanSpineAlong] at h
      | adt T n cons =>
          cases cons with
          | true => simp [Value.toBC] at hτ
          | false => simp [Value.LoanSpineAlong] at h
      | _ => simp [Value.LoanSpineAlong] at h

/-- **No node of a loan spine has a `⊥` view** (from the root to the end), when its end has none:
    in particular no node is an LLBCα `⊥`. -/
theorem Value.LoanSpineAlong.toBC_ne_bot {act : Bool} {v m : Value} {P : PathElems}
    (h : v.LoanSpineAlong act P) (hr : Read v P m) (hm : ∀ τ, m.toBC ≠ .bot τ)
    {P₁ P₂ : PathElems} (hP : P = P₁ ++ P₂) {x : Value} (hx : Read v P₁ x) :
    (∀ τ, x.toBC ≠ .bot τ) ∧ ∀ o τ, x ≠ .bot o τ := by
  subst hP
  obtain ⟨y, hy, hyr⟩ := Read.split hr
  cases Read.det hy hx
  have hb := Value.LoanSpineAlong.root_toBC_ne_bot P₂ (Value.LoanSpineAlong.read_suffix P₁ h hx)
    hyr hm
  exact ⟨hb, fun o τ he => hb τ (by rw [he]; simp [Value.toBC])⟩

/-- **NORM at depth passes no `⊥`.** -/
theorem Env.NormStepAtDepthF.spine_no_bot {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.NormStepAtDepthF D Δ Γ i Ω Ω') :
    ∃ (f f' : Value) (P : PathElems) (act : Bool), Env.FieldSpineAt Ω Ω' i f f' ∧
      f.LoanSpineAlong act P ∧
      ∀ P₁ P₂ x, P = P₁ ++ P₂ → Read f P₁ x → (∀ τ, x.toBC ≠ .bot τ) ∧ ∀ o τ, x ≠ .bot o τ := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
    f', act, hget, -, hrK, hwK, -, hP, -, hrc, -, -, -, -, hΩ⟩ := h
  exact ⟨vs[k], f', P, act,
    ⟨x, root, out, Q, T, n, _, τs, vs, ηs, ζ, φ, k, hk, hget, hrK, rfl, hwK, hΩ⟩, hP,
    fun P₁ P₂ y hPe hy =>
    hP.toBC_ne_bot hrc (fun τ hτ => by simp [Value.toBC] at hτ) hPe hy⟩

/-- **ActNorm passes no `⊥`** inside the activated content. -/
theorem Env.ActNormStep.spine_no_bot {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.ActNormStep D Δ Γ i Ω Ω') :
    ∃ (c c' : Value) (P : PathElems), Env.ActSpineAt Ω Ω' i c c' ∧ c.LoanSpineAlong false P ∧
      ∀ P₁ P₂ x, P = P₁ ++ P₂ → Read c P₁ x → (∀ τ, x.toBC ≠ .bot τ) ∧ ∀ o τ, x ≠ .bot o τ := by
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, -,
    hc, -, hP, hrc, -, -, -, -, -, hΩ⟩ := h
  exact ⟨c, c', P, ⟨x, root, out, Q, u, hget, hrK, hc, hwK, hΩ⟩, hP, fun P₁ P₂ y hPe hy =>
    hP.toBC_ne_bot hrc (fun τ hτ => by simp [Value.toBC] at hτ) hPe hy⟩

/-- **LOWER at depth passes no `⊥`.** -/
theorem Env.LowerStepAtDepthF.spine_no_bot {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.LowerStepAtDepthF D Δ Γ i Ω Ω') :
    ∃ (f f' : Value) (P : PathElems), Env.FieldSpineAt Ω Ω' i f f' ∧
      f.LoanSpineAlong false P ∧
      ∀ P₁ P₂ x, P = P₁ ++ P₂ → Read f P₁ x → (∀ τ, x.toBC ≠ .bot τ) ∧ ∀ o τ, x ≠ .bot o τ := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, hP, hrc, -, -, -, -, -, -, -, hΩ⟩ := h
  exact ⟨vs[k], f', P, ⟨x, root, out, Q, T, n, _, τs, vs, ηs, ζ, φ, k, hk, hget, hrK, rfl, hwK, hΩ⟩,
    hP, fun P₁ P₂ y hPe hy =>
    hP.toBC_ne_bot hrc (fun τ hτ => by simp [Value.toBC] at hτ) hPe hy⟩

end BorrowCheck.LLBCA

end
