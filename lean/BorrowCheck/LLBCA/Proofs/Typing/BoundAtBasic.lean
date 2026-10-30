/-
  BorrowCheck.LLBCA.Proofs.Typing.BoundAtBasic — relocation of the bounds of the bounded shared
  views (Lean-only proof device).

  `Value.BoundAtLoan Ω U l` only mentions the shared loans of `Ω` and its jump targets (the
  cyclic mutable borrows and the cyclic reserved loans): it is kept by every environment change
  which relocates them unchanged. `Value.BoundAtLoan.toBoundAt` recovers the bounds
  `Value.BoundAt` of the loan's content. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedHiddenConstraints
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeBoundedDef

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The positional bounds `Value.BoundAtLoan` -/

/-- A read below a shared loan either is empty or enters the loan. -/
theorem Read.of_shrLoan {vis : Bool} {ℓ : LoanId} {ρ : Option Lifetime} {w x : Value} :
    ∀ {P : PathElems}, Read (.shrLoan vis ℓ ρ w) P x →
      (P = [] ∧ x = .shrLoan vis ℓ ρ w) ∨ ∃ P', P = .loan :: P' ∧ Read w P' x
  | [], hr => Or.inl ⟨rfl, Read.det hr (Read.base rfl rfl)⟩
  | e :: P, hr => by
      obtain ⟨c, hce, hr'⟩ := Read.cons_iff.mp hr
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hce
          subst hce
          exact Or.inr ⟨P, rfl, hr'⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hce

/-- A logical read starting at a shared loan either is empty or starts by entering the loan. -/
theorem HiddenLogicalRead.of_shrLoan {Γ : BC.LftCtx} {Ω : Env} {«λ» : Lifetime} {vis : Bool}
    {ℓ : LoanId} {ρ : Option Lifetime} {w x : Value}
    (h : HiddenLogicalRead Γ Ω «λ» (.shrLoan vis ℓ ρ w) x) :
    x = .shrLoan vis ℓ ρ w ∨ HiddenLogicalRead Γ Ω «λ» w x := by
  have hc : (Value.shrLoan vis ℓ ρ w).childAt .loan = some w := rfl
  cases h with
  | read hr hP =>
      rcases Read.of_shrLoan hr with ⟨-, hx⟩ | ⟨P', rfl, hr'⟩
      · exact Or.inl hx
      · exact Or.inr (.read hr' (ShcPath.tail hc hP))
  | cml hr hP hb hrest =>
      rcases Read.of_shrLoan hr with ⟨-, hx⟩ | ⟨P', rfl, hr'⟩
      · exact absurd hx (by simp)
      · exact Or.inr (.cml hr' (ShcPath.tail hc hP) hb hrest)
  | crb hr hP hl hβ hrest =>
      rcases Read.of_shrLoan hr with ⟨-, hx⟩ | ⟨P', rfl, hr'⟩
      · exact absurd hx (by simp)
      · exact Or.inr (.crb hr' (ShcPath.tail hc hP) hl hβ hrest)

/-- The path conditions are kept by entering a shared loan at the end of the path. -/
theorem ShcPath.snocShrLoan {Γ : BC.LftCtx} {«λ» : Lifetime} {v₀ : Value} {P : PathElems}
    {vis : Bool} {ℓ : LoanId} {ρ : Option Lifetime} {v : Value}
    (hr : Read v₀ P (.shrLoan vis ℓ ρ v)) (h : ShcPath Γ «λ» v₀ P) :
    ShcPath Γ «λ» v₀ (P ++ [PathElem.loan]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P₁ P₂ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hP hb
    rcases List.eq_nil_or_concat P₂ with hP₂ | ⟨L, b, hP₂⟩
    · subst hP₂
      have := (List.append_inj' hP rfl).2
      simp at this
    · subst hP₂
      have h' : P ++ [PathElem.loan] = (P₁ ++ PathElem.cycle :: L) ++ [b] := by
        rw [hP]; simp
      exact h.1 P₁ L ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c (List.append_inj' h' rfl).1 hb
  · intro P₁ P₂ vis' ℓ' Α_c β₀ β τ_f τs v_c hP hb
    rcases List.eq_nil_or_concat P₂ with hP₂ | ⟨L, b, hP₂⟩
    · subst hP₂
      have hPP : P = P₁ := (List.append_inj' hP rfl).1
      subst hPP
      exact absurd (Read.det hr hb) (by simp)
    · subst hP₂
      have h' : P ++ [PathElem.loan] = (P₁ ++ PathElem.loan :: L) ++ [b] := by
        rw [hP]; simp
      exact h.2.1 P₁ L vis' ℓ' Α_c β₀ β τ_f τs v_c (List.append_inj' h' rfl).1 hb
  · intro P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP hb
    rcases List.eq_nil_or_concat P₂ with hP₂ | ⟨L, b, hP₂⟩
    · subst hP₂
      have := (List.append_inj' hP rfl).2
      simp at this
    · subst hP₂
      have h' : P ++ [PathElem.loan] = (P₁ ++ PathElem.deref :: L) ++ [b] := by
        rw [hP]; simp
      exact h.2.2.1 P₁ L ℓ' α₀ α τ_p_0 τ_p v_c (List.append_inj' h' rfl).1 hb
  · intro P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hP hb
    rcases List.eq_nil_or_concat P₂ with hP₂ | ⟨L, b, hP₂⟩
    · subst hP₂
      have hPP : P = P₁ := (List.append_inj' hP rfl).1
      subst hPP
      exact absurd (Read.det hr hb) (by simp)
    · subst hP₂
      have h' : P ++ [PathElem.loan] = (P₁ ++ PathElem.loan :: L) ++ [b] := by
        rw [hP]; simp
      exact h.2.2.2 P₁ L res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs (List.append_inj' h' rfl).1 hb

/-- A logical read ending at a shared loan extends into the loan's content. -/
theorem HiddenLogicalRead.snocShrLoan {Γ : BC.LftCtx} {Ω : Env} {«λ» : Lifetime} {v₀ : Value}
    {vis : Bool} {ℓ : LoanId} {ρ : Option Lifetime} {v : Value}
    (h : HiddenLogicalRead Γ Ω «λ» v₀ (.shrLoan vis ℓ ρ v)) : HiddenLogicalRead Γ Ω «λ» v₀ v := by
  generalize hx : Value.shrLoan vis ℓ ρ v = x at h
  induction h with
  | read hr hP =>
      subst hx
      exact .read (Read.append hr (Read.cons_iff.mpr ⟨v, rfl, Read.base rfl rfl⟩))
        (ShcPath.snocShrLoan hr hP)
  | cml hr hP hb _ ih => exact .cml hr hP hb (ih hx)
  | crb hr hP hl hβ _ ih => exact .crb hr hP hl hβ (ih hx)

/-- The positional bounds of a shared loan are bounds of its content. -/
theorem Value.BoundAtLoan.toBoundAt {Ω : Env} {U : List (Option Lifetime)} {vis : Bool}
    {ℓ : LoanId} {β : Option Lifetime} {v : Value}
    (h : Value.BoundAtLoan Ω U (.shrLoan vis ℓ β v)) : Value.BoundAt Ω U v := by
  obtain ⟨π_o, vis_o, ℓ_o, ρ_o, w, hr, hρo, hlog⟩ := h
  refine ⟨π_o, vis_o, ℓ_o, ρ_o, w, hr, hρo, fun Γ ρ hρ => ?_⟩
  rcases (hlog Γ ρ hρ).of_shrLoan with heq | hlog'
  · cases heq
    exact .read (Read.base rfl rfl) ShcPath.nil
  · exact hlog'.snocShrLoan

/-- The positional bounds are kept by an environment change relocating the shared loans and the
    jump targets unchanged. -/
theorem Value.BoundAtLoan.relocate {Ω Ω' : Env} {U : List (Option Lifetime)} {v : Value}
    (hl : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {ρ : Option Lifetime} {v_l : Value},
      EnvRead Ω π (.shrLoan vis ℓ ρ v_l) → ∃ π', EnvRead Ω' π' (.shrLoan vis ℓ ρ v_l))
    (hj : Env.JumpsIn Ω Ω') (h : Value.BoundAtLoan Ω U v) : Value.BoundAtLoan Ω' U v := by
  obtain ⟨π_o, vis, ℓ, ρ_o, w, hr, hρo, hlog⟩ := h
  obtain ⟨π', hr'⟩ := hl hr
  exact ⟨π', vis, ℓ, ρ_o, w, hr', hρo, fun Γ ρ hρ => (hlog Γ ρ hρ).of_jumpsIn hj⟩

/-- The positional bounds are kept by an environment change relocating every read unchanged. -/
theorem Value.BoundAtLoan.relocateAll {Ω Ω' : Env} {U : List (Option Lifetime)} {v : Value}
    (hr : ∀ {π : Path} {x : Value}, EnvRead Ω π x → ∃ π', EnvRead Ω' π' x)
    (h : Value.BoundAtLoan Ω U v) : Value.BoundAtLoan Ω' U v :=
  h.relocate (fun h => hr h) ⟨fun h => hr h, fun h => hr h⟩

/-- A shared loan is its own bounding loan, for every bound list containing its lifetime. -/
theorem Value.BoundAtLoan.loanSelf {Ω : Env} {π_l : Path} {vis : Bool} {ℓ : LoanId}
    {ρ_l : Option Lifetime} {v : Value} (hl : EnvRead Ω π_l (.shrLoan vis ℓ ρ_l v))
    {U : List (Option Lifetime)} (hU : ρ_l ∈ U) : Value.BoundAtLoan Ω U (.shrLoan vis ℓ ρ_l v) :=
  ⟨π_l, vis, ℓ, ρ_l, v, hl, hU, fun _ _ _ => .read (Read.base rfl rfl) ShcPath.nil⟩

end BorrowCheck.LLBCA

end
