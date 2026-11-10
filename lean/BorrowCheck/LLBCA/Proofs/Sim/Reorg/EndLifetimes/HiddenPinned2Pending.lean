module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.InitLfts
public import BorrowCheck.LLBCA.Proofs.ProtWP2

/-!
# L7.2 with the exit pins pending (design v17.1 §2.10, lemma 23)

After `Reorg-EndLifetimes`, policy P-NP (design v17.1 §3.4) pins every unpinned mutable borrow of
the current frame at a position pinnable for its hidden, unprotected initial lifetime (the set
`PendingPins`, T1a). Until then L7.2 (`Env.HiddenPinned2`) holds except at those borrows:
`Env.HiddenPinned2Pending`. Once no pin is pending it is L7.2
(`Env.HiddenPinned2Pending.hiddenPinned2`), and a pin, a write of the current frame keeping the
hidden lifetimes and the anchor pairs, keeps it (`Env.HiddenPinned2Pending.write_cur`).
Proof-layer only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **L7.2 up to the pending exit pins**: an unpinned mutable borrow at a position pinnable for its
    hidden initial lifetime `α₀` has `α₀` protected, or lies in the current frame (where P-NP pins
    it). -/
def Env.HiddenPinned2Pending (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Value)
    (w : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Ω.PinnablePath α₀ π → α₀ ∈ Ω.hidden →
      α₀ ∉ Env.prot Γ Ω → ¬ Ω.OutsideCurFrame π

/-- L7.2 leaves no pin pending. -/
theorem Env.HiddenPinned2.pending {Γ : BC.LftCtx} {Ω : Env} (h : Env.HiddenPinned2 Γ Ω) :
    Env.HiddenPinned2Pending Γ Ω :=
  fun π ℓ α₀ α τ_p_0 τ_p w hr hp hh hnp => absurd (h π ℓ α₀ α τ_p_0 τ_p w hr hp hh) hnp

/-- **Once no exit pin is pending, L7.2 holds.** -/
theorem Env.HiddenPinned2Pending.hiddenPinned2 {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.HiddenPinned2Pending Γ Ω)
    (hdone : ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Value) (w : Value),
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Ω.PinnablePath α₀ π → α₀ ∈ Ω.hidden →
        ¬ Ω.OutsideCurFrame π → α₀ ∈ Env.prot Γ Ω) :
    Env.HiddenPinned2 Γ Ω := by
  intro π ℓ α₀ α τ_p_0 τ_p w hr hp hh
  by_contra hnp
  exact hnp (hdone π ℓ α₀ α τ_p_0 τ_p w hr hp hh (h π ℓ α₀ α τ_p_0 τ_p w hr hp hh hnp))

/-- **A write of the current frame keeps the pending form** when it keeps the hidden lifetimes and
    the anchor pairs (a pin of P-NP): the borrows outside the current frame, their roots, and the
    protected lifetimes and chains are those of the source. -/
theorem Env.HiddenPinned2Pending.write_cur {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {nt : Value}
    (h : Env.HiddenPinned2Pending Γ Ω) (hw : EnvWrite Ω π nt Ω')
    (hcur : π.pos < Ω.curFrame.bindings.length)
    (hh : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (ha : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.HiddenPinned2Pending Γ Ω' := by
  have hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    obtain ⟨-, -, hΩ'⟩ := hw
    subst hΩ'
    rw [Env.curFrame_bindings_length_update]
  have hprot : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl ha
  have hchain : ∀ α₀, Env.chain Ω' α₀ = Env.chain Ω α₀ := Env.chain_congr_perm hh ha
  intro ρ ℓ α₀ α τ_p_0 τ_p w hr hp hhid hnp hout
  have hout₀ : Ω.OutsideCurFrame ρ := by
    unfold Env.OutsideCurFrame at hout ⊢
    omega
  have hne : ρ.pos ≠ π.pos := by
    unfold Env.OutsideCurFrame at hout₀
    omega
  have hb := hw.bindings_getElem?_ne hne
  have hr₀ : EnvRead Ω ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd =>
        refine .base ?_ hrd
        unfold Env.lookup at hl ⊢
        rw [← hb]
        exact hl
  have hp₀ : Ω.PinnablePath α₀ ρ := by
    obtain ⟨x, root, hget, hal⟩ := hp
    refine ⟨x, root, by rw [← hb]; exact hget, ?_⟩
    rw [hchain] at hal
    exact hal
  exact h ρ ℓ α₀ α τ_p_0 τ_p w hr₀ hp₀ ((hh α₀).mp hhid) (by rw [← hprot]; exact hnp) hout₀

end BorrowCheck.LLBCA

end
