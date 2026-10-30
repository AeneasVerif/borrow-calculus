module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenSaturated

@[expose] public section

/-! Counterexample (exadt-w3, Session 45): `hidden_constraints_valid` is not preserved by the
lifetime-ending phase when a justification path enters a cyclic mutable borrow directly
(Read-CyclicMutableBorrow, no path condition).

Pre-state (closed cycle, the cyclic mutable borrow under a live shared loan):
```
l ↦ SL ℓs ρ (CMB ℓ ∅ ∅ … ( S{η}, MB ℓ₂ α₂ … (CML ℓ …) ))
y ↦ ML ℓ₂ α₂ …
s ↦ SB ℓs λ …
```
with `λ ≤ ρ`, `λ ≤ η` a hidden constraint (`η` the hidden lifetime of `S`). Ending `α₂`:
ReorgEnd-MutableBorrow-Kill moves `CML ℓ` to `y` (the cycle is broken) and
ReorgEnd-CyclicMutableBorrow writes the content at the loan's place `y`. Post-state:
```
l ↦ SL ℓs ρ (DMB …)
y ↦ FML ∅ (FML ∅ ( S{η}, DMB … ))
s ↦ SB ℓs λ …
```
`λ` survives (nothing relates it to `α₂`), so `λ ≤ η` stays in `kill(Γ, {α₂})` and in every
hidden extension, while no shared loan lies above `S{η}` any more. -/

namespace BorrowCheck.LLBCA.Tests.HcValidCyclicEntry

variable (ℓs ℓ ℓ₂ : LoanId) (ρ «λ» η α₂ : Lifetime) (τ : BC.Value)

/-- The folded ADT `S{η}` (no fields). -/
def adtS : Value := .adt "S" 0 false (some []) [] [] [η]

def preEnv : Env :=
  ⟨[.binding (.named "l")
      (.shrLoan true ℓs (some ρ)
        (.cyclicMutBorrow ℓ ∅ none τ τ τ τ
          (.tuple [adtS η, .mutBorrow ℓ₂ α₂ (some α₂) τ τ (.cyclicMutLoan true ℓ ∅ none τ [])]))),
    .binding (.named "y") (.mutLoan true ℓ₂ α₂ α₂ τ []),
    .binding (.named "s") (.shrBorrow ℓs «λ» τ (some «λ») τ)]⟩

def postEnv : Env :=
  ⟨[.binding (.named "l") (.shrLoan true ℓs (some ρ) (.deadMutBorrow none τ τ τ τ [η])),
    .binding (.named "y")
      (.fakeMutLoan none (.fakeMutLoan none (.tuple [adtS η, .deadMutBorrow none τ τ τ τ []]))),
    .binding (.named "s") (.shrBorrow ℓs «λ» τ (some «λ») τ)]⟩

/-- Before: `λ ≤ η` is justified by the shared loan `ℓs`, entering the cyclic mutable borrow
    directly (no path condition applies). -/
example (Γ : LftCtx) (hρ : BC.LftLe Γ (some «λ») (some ρ)) :
    HiddenConstraintJustified Γ (preEnv ℓs ℓ ℓ₂ ρ «λ» η α₂ τ) ⟨«λ», η⟩ := by
  refine ⟨⟨0, []⟩, true, ℓs, some ρ, _, adtS η, .base rfl (.base rfl rfl), hρ,
    ⟨_, _, _, _, _, _, _, rfl, List.mem_singleton_self η⟩, .read (P_n := [.cycle, .field 0]) ?_ ?_⟩
  · exact Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩⟩
  · constructor
    · intro P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP hr
      exfalso
      rcases P₁ with _ | ⟨e₁, P₁⟩
      · cases hP
      · rcases P₁ with _ | ⟨e₂, P₁⟩
        · cases hP
        · rcases P₁ with _ | ⟨e₃, P₁⟩
          · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hP
            obtain ⟨rfl, rfl, -⟩ := hP
            obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
            simp only [Value.childAt, List.getElem?_cons_zero, Option.some.injEq] at hc'
            subst hc'
            have := Read.leaf_eq (fun e => by cases e <;> rfl) hr'
            cases this
          · simp only [List.cons_append, List.cons.injEq] at hP
            obtain ⟨-, -, hP⟩ := hP
            cases hP
    · intro P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hP _
      exfalso
      rcases P₁ with _ | ⟨e₁, P₁⟩
      · cases hP
      · rcases P₁ with _ | ⟨e₂, P₁⟩
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hP
          obtain ⟨-, hP, -⟩ := hP
          cases hP
        · simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨-, -, hP⟩ := hP
          cases P₁ <;> cases hP

/-- After: no shared loan justifies `λ ≤ η` (in any context). -/
example (Γ : LftCtx) :
    ¬ HiddenConstraintJustified Γ (postEnv ℓs ρ «λ» η τ) ⟨«λ», η⟩ := by
  rintro ⟨π_l, vis, ℓ', ρ', v_l, v, ⟨hlook, hread⟩, -, ⟨T, n, cons, αs?, τs, vs, ηs, rfl, -⟩, hlog⟩
  obtain ⟨pos, projs⟩ := π_l
  have hDMB : ∀ (S : PathElems) r, Read (.deadMutBorrow none τ τ τ τ [η]) S r →
      r = .deadMutBorrow none τ τ τ τ [η] := fun S r h =>
    Read.leaf_eq (fun e => by cases e <;> rfl) h
  match pos, hlook with
  | 0, hlook =>
      simp only [postEnv, Env.lookup, Env.bindings, List.filterMap_cons, List.filterMap_nil,
        List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hlook
      subst hlook
      have hvl : v_l = .deadMutBorrow none τ τ τ τ [η] := by
        rcases projs with _ | ⟨e, P⟩
        · have := hread.det (.base rfl rfl)
          cases this
          rfl
        · obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hread
          cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at hc
          subst hc
          cases hDMB _ _ hr
      subst hvl
      cases hlog with
      | read hr _ => cases hDMB _ _ hr
      | cml hr _ _ _ => cases hDMB _ _ hr
      | crb hr _ _ _ _ => cases hDMB _ _ hr
  | 1, hlook =>
      simp only [postEnv, Env.lookup, Env.bindings, List.filterMap_cons, List.filterMap_nil,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq] at hlook
      subst hlook
      rcases projs with _ | ⟨e, _ | ⟨e', _ | ⟨e'', P⟩⟩⟩
      · cases hread.det (.base rfl rfl)
      · obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hread
        cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at hc
        subst hc
        cases hr.det (.base rfl rfl)
      · obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hread
        cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at hc
        subst hc
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        cases e' <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at hc
        subst hc
        cases hr.det (.base rfl rfl)
      · obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hread
        cases e <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at hc
        subst hc
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        cases e' <;> simp only [Value.childAt, Option.some.injEq, reduceCtorEq] at hc
        subst hc
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        cases e'' <;> simp only [Value.childAt, reduceCtorEq] at hc
        rename_i i
        rcases i with _ | _ | i
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
          subst hc
          cases Read.leaf_eq (fun e => by cases e <;> rfl) hr
        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc
          subst hc
          cases Read.leaf_eq (fun e => by cases e <;> rfl) hr
        · simp at hc
  | 2, hlook =>
      simp only [postEnv, Env.lookup, Env.bindings, List.filterMap_cons, List.filterMap_nil,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq] at hlook
      subst hlook
      cases Read.leaf_eq (fun e => by cases e <;> rfl) hread
  | n + 3, hlook =>
      simp [postEnv, Env.lookup, Env.bindings] at hlook

end BorrowCheck.LLBCA.Tests.HcValidCyclicEntry

end
