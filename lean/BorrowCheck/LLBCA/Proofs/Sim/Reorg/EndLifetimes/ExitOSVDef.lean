module

public import BorrowCheck.LLBCA.Proofs.Typing.BotRegionPin
public import BorrowCheck.LLBCA.HiddenCtx
public import BorrowCheck.LLBCA.Anchors

@[expose] public section

/-!
# OSV: no outer-frame structural violator below a visible activated anchor (round m146D)

`reports/bc3-wI-m143.md` Checkpoint 2 (statement (G1), its mechanizable form OSV) and
`reports/bc3-wI-m145.md` (the attack: not refuted; call entry a theorem, `Env.osv_callEntry_m145I`
in `Tests/M145IOSVScratch.lean` of `bcsr-par/int`). `Env.OuterStructViews_m146D` is m145's
`Env.OuterStructViews_m145I` (= m143's `Env.OuterStructViews_m143I`), letter for letter.

It is a proof-side carried fact of the End exit pass, not an invariant conjunct: asserted once at
the pass's start state by the residue row `outerStruct_m146D` (deleted in round m151D: OSV now comes from the stored conjunct `outer_anchor`), kept along the
pass by every step (`ExitOSV.lean`), read by the walk through the field `Env.WalkViolator.osv`.
-/

namespace BorrowCheck.LLBCA

/-- Proof-only (round m146D; m143's (G1), m145's form): **OSV**. In a frame below the current one,
    a mutable borrow `M` at a structural path `R` of the given-back value `v` of a visible
    activated reserved loan `ARL(…, FML(γ, v))`, at a position pinnable for its initial lifetime
    `α₀`, with `α₀` hidden, has `α₀` frozen-reached (`Env.frz`; then protected,
    `Env.frz_subset_prot`, so `M` is no walk violator). At a call entry this is `hidden_pinned` 2
    of the caller (`prot` of the caller is `frz` of the body). -/
def Env.OuterStructViews_m146D (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (Q R : PathElems) (a : Option Lifetime)
    (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) →
    root.VisibleAlong Q →
    Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)) →
    v.StructAlong R → Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Ω.PinnablePath α₀ ⟨i, Q ++ .loan :: .loan :: R⟩ →
    α₀ ∈ Ω.hidden → α₀ ∈ Env.frz Γ Ω

/-- OSV is monotone in the frozen lifetimes (m145: a nested call entry keeps it). -/
theorem Env.OuterStructViews_m146D.mono {Γ Γ' : BC.LftCtx} {Ω : Env}
    (h : Env.OuterStructViews_m146D Γ Ω) (hf : Γ.frozen ⊆ Γ'.frozen) :
    Env.OuterStructViews_m146D Γ' Ω := by
  intro i x root Q R a τ_p₁ τ_c₁ β τ_f γ v ℓ α₀ α τ_p_0 τ_p w hi hget hvis hrK hR hrM hpin hh
  have h₀ := h i x root Q R a τ_p₁ τ_c₁ β τ_f γ v ℓ α₀ α τ_p_0 τ_p w hi hget hvis hrK hR hrM hpin hh
  simp only [Env.frz, Env.reach, Finset.mem_filter] at h₀ ⊢
  obtain ⟨hm, ζ, hζ, ht⟩ := h₀
  exact ⟨hm, ζ, hf hζ, ht⟩

end BorrowCheck.LLBCA

end
