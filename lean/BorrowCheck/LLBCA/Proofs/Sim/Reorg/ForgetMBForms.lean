module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitAPS
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetMBWf

/-!
# Forms of the mutable borrows below a forgettable value, through type-variable payloads (R-DF-FMB)

`reports/bc3-inv-anon-phi.md` (the descent along a `Forgettable` derivation, w3's `W3APS.*`),
`reports/bc3-inv-fold-unfold.md` (side finding on #13). The descent of `W3APS.descend` stops at
type-variable payloads. In a context where the value is also well formed, it passes them:
Forgettable-Var needs the type variable's forget constraint (`TyVarForget`), and the well-formedness
of a payload records its forgettability under that constraint. So a mutable borrow read anywhere
in a forgettable, well-formed, anchor-closed value has its form at its own view, read off its own
Forgettable-MutableBorrow node. No BC header is used. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- One step below a forgettable, well-formed, anchor-closed value, at any child. -/
theorem ForgetMB.step {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx} {Α : BC.LftSet}
    {inside : Bool} {v c : Value} {e : PathElem} {Α' : BC.LftSet} {a : Bool}
    (hf : Forgettable D Δ K Α inside v) (hwf : v.WellFormed D Δ K Α' a)
    (hlive : ∀ η ∈ v.hidden, η ∈ K.live) (hanc : v.AnchorClosed K)
    (hc : v.childAt e = some c) :
    ∃ Α'' inside', Forgettable D Δ K Α'' inside' c := by
  by_cases hnv : e = .var
  · subst hnv
    cases v with
    | var name inner =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        have htv : TyVarForget Δ name := by
          cases hf with
          | var h ht =>
              cases h
              exact ht
          | _ => simp_all
        obtain ⟨_, _, _, _, _, _, hforget, _⟩ := hwf
        exact ⟨∅, false, hforget htv⟩
    | _ => simp [Value.childAt] at hc
  · exact W3APS.step hf hwf hlive hanc hc hnv

/-- Descent along any path below a forgettable, well-formed, anchor-closed value. -/
theorem ForgetMB.descend {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx} (hD : D.WellFormed) :
    ∀ {P : PathElems} {v y : Value} {Α Α' : BC.LftSet} {inside a : Bool},
    Forgettable D Δ K Α inside v → v.WellFormed D Δ K Α' a →
    (∀ η ∈ v.hidden, η ∈ K.live) → v.AnchorClosed K →
    Read v P y → ∃ Α'' inside', Forgettable D Δ K Α'' inside' y
  | [], v, y, Α, _, inside, _, hf, _, _, _, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact ⟨Α, inside, hf⟩
  | e :: P, v, y, Α, Α', inside, a, hf, hwf, hlive, hanc, hr => by
      obtain ⟨c, hc, hcy⟩ := Read.cons_iff.mp hr
      have hr1 : Read v [e] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
      obtain ⟨Α₁, i₁, hfc⟩ := ForgetMB.step hf hwf hlive hanc hc
      exact ForgetMB.descend hD hfc (hwf.read_at hr1)
        (fun η hη => hlive η (hr1.hidden_subset η hη)) (hanc.read hr1) hcy

/-- **The form of a mutable borrow below a forgettable value**, along any path: its kill-step at
    its own view (its full form when dead). -/
theorem ForgetMB.forms {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx} (hD : D.WellFormed)
    {v : Value} {Α Α' : BC.LftSet} {inside a : Bool}
    (hf : Forgettable D Δ K Α inside v) (hwf : v.WellFormed D Δ K Α' a)
    (hlive : ∀ η ∈ v.hidden, η ∈ K.live) (hanc : v.AnchorClosed K)
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {w : Value} (hr : Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (K.kill α) ∅ w τ_p := by
  obtain ⟨_, _, hmb⟩ := ForgetMB.descend hD hf hwf hlive hanc hr
  exact (Forgettable.mutBorrow_inv hmb).1

end BorrowCheck.LLBCA

end
