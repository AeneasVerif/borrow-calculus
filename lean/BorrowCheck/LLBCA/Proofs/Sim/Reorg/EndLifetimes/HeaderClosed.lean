module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OutOffset

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # Header-less positions below closed nodes (proof layer)

Helpers on BC headers below a node that no visibility enters (a pinned mutable borrow), and on
writes keeping the BC views at and above them. They were introduced with the outer
`bad_header_frozen` carry across the End-phase steps (R27.17 §1), deleted with that conjunct
(R27.27 §1a). -/

/-! ### Header-less positions below a node entered by no visibility -/

/-- **No BC header strictly below a node that neither visibility enters** (and which is no folded
    value with a header): a visible path, or a folded header's path up to its fold or within its
    field, would enter it. -/
theorem Env.BCHeaderAt.not_below_closed {D : BC.DeclCtx} {Ω : Env} {π : Path} {K : Value}
    (hK : EnvRead Ω π K) (hv : ∀ e S, ¬ K.VisibleAlong (e :: S))
    (hu : ∀ e S, ¬ K.VisibleAlongUpToFolded (e :: S))
    (hnf : ∀ T n αs θ₀ τs vs ηs φ, K ≠ .adt T n false (some (αs, θ₀)) τs vs ηs none φ)
    (e : PathElem) (S : PathElems) {β : Option Lifetime} {P C : BC.Value} :
    ¬ Ω.BCHeaderAt D (π ++ (e :: S)) β P C := by
  intro h
  cases h with
  | visible hvp _ _ => exact hv e S ((EnvRead.visibleInBinding_append hK (e :: S)).mp hvp).2
  | @folded π_f k R T n αs θ₀ τs vs ηs φ v T_d τf hpos hprojs hvf hrf hk hvR _ _ _ =>
      obtain ⟨πp, πs⟩ := π
      obtain ⟨fp, fs⟩ := π_f
      change πp = fp at hpos
      change πs ++ e :: S = fs ++ .field k :: R.toLLBCA at hprojs
      subst hpos
      rcases List.append_eq_append_iff.mp hprojs with ⟨a', hfs, -⟩ | ⟨c', hπs, hc'⟩
      · subst hfs
        cases a' with
        | nil =>
            have hrf' : EnvRead Ω ⟨πp, πs⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) := by
              simpa using hrf
            exact hnf _ _ _ _ _ _ _ _ (EnvRead.det hK hrf')
        | cons e' a'' =>
            have hvf' : Ω.VisibleUpToFoldedInBinding ((⟨πp, πs⟩ : Path) ++ (e' :: a'')) := hvf
            exact hu e' a'' ((EnvRead.visibleUpToFoldedInBinding_append hK (e' :: a'')).mp hvf').2
      · subst hπs
        cases c' with
        | nil =>
            have hK' : EnvRead Ω ⟨πp, fs⟩ K := by simpa using hK
            exact hnf _ _ _ _ _ _ _ _ (EnvRead.det hK' hrf)
        | cons e₁ c'' =>
            simp only [List.cons_append, List.cons.injEq] at hc'
            obtain ⟨rfl, hR⟩ := hc'
            obtain ⟨u, hu₁, hu₂⟩ := EnvRead.split (π₀ := fs) (π₁ := .field k :: c'') hK
            obtain rfl := EnvRead.det hu₁ hrf
            obtain ⟨c, hc, hcK⟩ := Read.cons_iff.mp hu₂
            simp only [Value.childAt] at hc
            rw [hk] at hc
            cases hc
            rw [hR] at hvR
            exact hv e S (Value.visibleAlong_append_read hvR hcK)

/-- A pinned mutable borrow is entered by no visibility. -/
theorem Value.pinned_closed {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Value} {v_c : Value} :
    (∀ e S, ¬ (Value.pinnedMutBorrow ℓ α₀ α τ_p_0 τ_p τ_c v_c).VisibleAlong (e :: S)) ∧
      ∀ e S, ¬ (Value.pinnedMutBorrow ℓ α₀ α τ_p_0 τ_p τ_c v_c).VisibleAlongUpToFolded (e :: S) := by
  refine ⟨fun e S h => ?_, fun e S h => ?_⟩
  · obtain ⟨c', hc, -⟩ := Value.visibleAlong_cons.mp h
    simp [Value.visibleChildAt] at hc
  · simp [Value.VisibleAlongUpToFolded] at h

/-- **A write whose new node has the BC view of the old one keeps the BC view of every position at
    or above it** (the `hvis` premise of `Env.BCHeaderAt.of_write`). -/
theorem Env.visAbove_of_toBC_eq {Ω Ω' : Env} {π : Path} {old nv : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nv Ω') (hbc : nv.toBC = old.toBC) :
    ∀ ρ' v', Ω'.VisibleInBinding ρ' → (ρ' = π ∨ ∃ S : PathElems, S ≠ [] ∧ π = ρ' ++ S) →
      EnvRead Ω' ρ' v' → ∃ v, EnvRead Ω ρ' v ∧ v.toBC = v'.toBC := by
  intro ρ' v' _ hρ hr'
  rcases hρ with rfl | ⟨S, -, rfl⟩
  · obtain rfl := EnvRead.det hr' hw.read_written
    exact ⟨old, hr, hbc.symm⟩
  · obtain ⟨ρp, ρs⟩ := ρ'
    obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := EnvWrite.split (π₀ := ρs) (π₁ := S) hw
    obtain rfl := EnvRead.det hr' hw₀.read_written
    obtain ⟨m, hm, hmS⟩ := EnvRead.split (π₀ := ρs) (π₁ := S) hr
    obtain rfl := EnvRead.det hm hr₁
    exact ⟨m, hm, (Write.toBC_congr hw₁ hmS hbc).symm⟩

end BorrowCheck.LLBCA

end
