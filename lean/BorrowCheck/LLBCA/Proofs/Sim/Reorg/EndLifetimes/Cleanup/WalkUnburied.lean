module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeepBot

/-!
# Crossings of a walk step are unburied; the global outermost witness (F6″ WP-10)

`reports/bc3-atk-cnmk.md` F-CK2 (ADOPTED, replacing `CrossedGated` of
`reports/bc3-design-f6b.md` §9.3.4): every mutable borrow a walk step crosses in an outer frame is
neither deep below ⊥ nor in the content of an activated reserved node (`Env.CrossedUnburied`). Its
producer (CK-7) takes the landing witness of the trigger **globally** outermost — minimal over all
anchors and all ⊥s at prefixes, and topmost among those (CK-9) — `Value.BelowBotD.outermostGlobal`.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (F-CK2): **the mutable borrows a walk step crosses are unburied**: at an
    outer-frame anchor, a borrow read at `P₁` with the step's leaf path `Pleaf` (root-relative)
    below its dereference is not deep below ⊥ and not in the content of an activated reserved
    node. -/
def Env.CrossedUnburied (D : BC.DeclCtx) (Ω : Env) (i : Nat) (root : Value)
    (Pleaf : PathElems) : Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Value)
    (w : Value), Pleaf = P₁ ++ .deref :: P₂ → Read root P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Ω.curFrame.bindings.length ≤ i → ¬ root.BelowBotD D P₁ ∧ ¬ root.InArlArbContent P₁

/-- **The globally outermost witness of deep below ⊥** (F-CK2, CK-7, CK-9): among all witnesses of
    `Value.BelowBotD D root S`, one whose ⊥ (`Q ++ S₁`) is shortest, and, among those, whose
    anchor `Q` is topmost. -/
theorem Value.BelowBotD.outermostGlobal {root : Value} {S : PathElems}
    (h : root.BelowBotD D S) :
    ∃ (Q : PathElems) (v : Value) (τ : BC.Value) (S₁ S₂ : PathElems) (A : BC.Value),
      S = Q ++ S₁ ++ S₂ ∧ root.TypeAnchor D Q v τ ∧ Value.StructAtD D true v τ S₁ (.bot A) ∧
      ∀ (Q' : PathElems) (v' : Value) (τ' : BC.Value) (S₁' S₂' : PathElems) (A' : BC.Value),
        S = Q' ++ S₁' ++ S₂' → root.TypeAnchor D Q' v' τ' →
        Value.StructAtD D true v' τ' S₁' (.bot A') →
        (Q ++ S₁).length ≤ (Q' ++ S₁').length ∧
          ((Q ++ S₁).length = (Q' ++ S₁').length → Q.length ≤ Q'.length) := by
  classical
  let W : Nat → Nat → Prop := fun n m =>
    ∃ (Q : PathElems) (v : Value) (τ : BC.Value) (S₁ S₂ : PathElems) (A : BC.Value),
      S = Q ++ S₁ ++ S₂ ∧ root.TypeAnchor D Q v τ ∧ Value.StructAtD D true v τ S₁ (.bot A) ∧
      (Q ++ S₁).length = n ∧ Q.length = m
  have hex : ∃ n m, W n m := by
    obtain ⟨Q, v, τ, S₁, S₂, A, hS, hanc, hst⟩ := h
    exact ⟨_, _, Q, v, τ, S₁, S₂, A, hS, hanc, hst, rfl, rfl⟩
  have hm : ∃ m, W (Nat.find hex) m := Nat.find_spec hex
  obtain ⟨Q, v, τ, S₁, S₂, A, hS, hanc, hst, hn, hq⟩ := Nat.find_spec hm
  refine ⟨Q, v, τ, S₁, S₂, A, hS, hanc, hst, fun Q' v' τ' S₁' S₂' A' hS' hanc' hst' => ?_⟩
  have hle : Nat.find hex ≤ (Q' ++ S₁').length :=
    Nat.find_min' hex ⟨_, Q', v', τ', S₁', S₂', A', hS', hanc', hst', rfl, rfl⟩
  refine ⟨by rw [hn]; exact hle, fun heq => ?_⟩
  have hW : W (Nat.find hex) Q'.length :=
    ⟨Q', v', τ', S₁', S₂', A', hS', hanc', hst', by rw [← heq, hn], rfl⟩
  rw [hq]
  exact Nat.find_min' hm hW

end BorrowCheck.LLBCA

end
