module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.KillStepBlocked
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetMBValues
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorClosed
public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport

/-!
# Forms of the mutable borrows reached by an LLBCα `Forgettable` derivation (KI-b)

w3's copy of `APS.anonDroppable_forms_core` (`reports/bc3-inv-anon-phi.md` §4, kernel-checked
there), under distinct names (`W3APS.*`), to be deduplicated with w1's copy at merge. A mutable
borrow read, along a path avoiding type-variable payloads, in a value with a forgettability
derivation has its form at its own view: Forgettable-Adt's field premises do not depend on `φ`,
and Forgettable-MutableBorrow's premise is the form. Proof-side.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- One step below a forgettable, anchor-closed value, at any child but a type-variable payload,
    including the fields of an anchored (`φ = true`) fold. -/
theorem W3APS.step {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx} {Α : BC.LftSet}
    {inside : Bool} {v c : Value} {e : PathElem} {Α' : BC.LftSet} {a : Bool}
    (hf : Forgettable D Δ K Α inside v) (hwf : v.WellFormed D Δ K Α' a)
    (hlive : ∀ η ∈ v.hidden, η ∈ K.live) (hanc : v.AnchorClosed K)
    (hc : v.childAt e = some c) (hnv : e ≠ .var) :
    ∃ Α'' inside', Forgettable D Δ K Α'' inside' c := by
  cases hfc : v.forgetChildAt e with
  | some d =>
      obtain rfl : d = c :=
        Option.some.inj ((Value.childAt_of_forgetChildAt hfc).symm.trans hc)
      exact hf.forgetChild hfc hwf hlive
  | none =>
      rcases Value.forgetBlocked_cases' hc hfc with ⟨name, rfl⟩ |
          ⟨T, n, cons, αs, τs, υs, ηs, z, φ, rfl⟩ |
          ⟨ℓ, α₀, β_c, τ_p_0, τ_p, τ_c, rfl, rfl⟩ |
          ⟨ℓ, Α_c, β, τ_p_0, τ_p, τ_c_0, τ_c, rfl, rfl⟩ | ⟨T, n, τs, vs, V, rfl, hle⟩
      · cases e with
        | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
        | var => ?_
        simp [Value.childAt] at hc
        exact absurd rfl hnv
      · cases e with
        | deref | loan | bot | var | cycle | ifThenElse => simp [Value.childAt] at hc
        | field => ?_
        simp [Value.childAt] at hc
        rename_i k
        obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hc
        obtain ⟨_, _, _, _, _, _, _, hfields⟩ := Forgettable.inv_adt hf
        have hηs : ∀ η ∈ ηs, η ∈ K.live := fun η hη => hlive η (by simp [Value.hidden, hη])
        have h := hfields k hk
        rw [hanc.extend_eq hηs] at h
        exact ⟨_, _, h⟩
      · exact ⟨∅, true, hf.pinnedMutBorrow_content⟩
      · exact ⟨∅, true, hf.cyclicMutBorrow_content⟩
      · exact absurd hwf.variants_lt_length_ksb (by omega)

/-- Descent along any path avoiding type-variable payloads. -/
theorem W3APS.descend {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx} (hD : D.WellFormed) :
    ∀ {P : PathElems} {v y : Value} {Α Α' : BC.LftSet} {inside a : Bool},
    Forgettable D Δ K Α inside v → v.WellFormed D Δ K Α' a →
    (∀ η ∈ v.hidden, η ∈ K.live) → v.AnchorClosed K → (∀ e ∈ P, e ≠ .var) →
    Read v P y → ∃ Α'' inside', Forgettable D Δ K Α'' inside' y
  | [], v, y, Α, _, inside, _, hf, _, _, _, _, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact ⟨Α, inside, hf⟩
  | e :: P, v, y, Α, Α', inside, a, hf, hwf, hlive, hanc, hnv, hr => by
      obtain ⟨c, hc, hcy⟩ := Read.cons_iff.mp hr
      have hr1 : Read v [e] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
      obtain ⟨Α₁, i₁, hfc⟩ := W3APS.step hf hwf hlive hanc hc (hnv e (by simp))
      exact W3APS.descend hD hfc (hwf.read_at hr1)
        (fun η hη => hlive η (hr1.hidden_subset η hη)) (hanc.read hr1)
        (fun e' he' => hnv e' (by simp [he'])) hcy

/-- **The form of a mutable borrow below a forgettable value**: read along a path avoiding
    type-variable payloads, it has its kill-step at its own view (its full form when dead). -/
theorem W3APS.forms {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx} (hD : D.WellFormed)
    {v : Value} {Α Α' : BC.LftSet} {inside a : Bool}
    (hf : Forgettable D Δ K Α inside v) (hwf : v.WellFormed D Δ K Α' a)
    (hlive : ∀ η ∈ v.hidden, η ∈ K.live) (hanc : v.AnchorClosed K)
    {P : PathElems} (hnv : ∀ e ∈ P, e ≠ .var)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (K.killOpt α) ∅ w τ_p := by
  obtain ⟨_, _, hmb⟩ := W3APS.descend hD hf hwf hlive hanc hnv hr
  exact (Forgettable.mutBorrow_inv hmb).1

end BorrowCheck.LLBCA

end
