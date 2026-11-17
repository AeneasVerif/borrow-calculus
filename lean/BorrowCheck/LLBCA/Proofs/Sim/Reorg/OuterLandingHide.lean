module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLandingKit
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PromiseKit

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # The stored (outer-frame) landing clauses across a current-frame step (round m90I)

`reports/bc3-wI-m90.md`. Since round m90I `sim_inv` stores `loans_landed` / `promise_landed` only for
the frames below the current one (`Env.LoansLandedOuter`, `Env.PromiseLandedOuter`). A step that
writes in the current frame keeps the bindings below it; it may hide new lifetimes (Reorg-Fold,
Reorg-Forget-MutableBorrow: newly hidden lifetimes are live and not frozen), change the context
(the hides kill `γ⃗`) and grow the anchor chains. These two lemmas transport the stored clauses
across such a step; they replace, for the hides, the typing residue `Env.FoldedSubjectsAvoid_m59D`
(whose loan half `Env.FoldedLoansBot_m59D` is FALSE, crates TA / NS, and whose promise half
`Env.FoldedPromiseAbove_m59D` is FALSE, crate PAB2), which only the current-frame clauses read. -/

variable {D : BC.DeclCtx}

/-- **The stored `loans_landed` across a step keeping the frames below.** Same length of the
    current frame, same bindings below it; a hidden lifetime of the target was hidden in the source
    or is not frozen in the source context; a lifetime not frozen in the target context is not
    frozen in the source context; the anchor chains grow. -/
theorem Env.LoansLandedOuter.of_outer_m90I {Γ₀ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.LoansLandedOuter D Γ₀ Ω)
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hH : ∀ a, a ∈ Ω'.hidden → a ∈ Ω.hidden ∨ a ∉ Γ₀.frozen)
    (hfr : ∀ a, a ∉ Γ'.frozen → a ∉ Γ₀.frozen)
    (hC : ∀ a, Env.chain Ω a ⊆ Env.chain Ω' a) :
    Env.LoansLandedOuter D Γ' Ω' := by
  intro j x root P α₀ hb hs hle hc
  rw [hlen] at hle
  rw [hout j hle] at hb
  have hc₀ : α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ₀.frozen := by
    rcases hc with hh | hf
    · exact hH α₀ hh
    · exact .inr (hfr α₀ hf)
  exact (h j x root P α₀ hb hs hle hc₀).of_chain_m18 (hC α₀)

/-- **The stored `promise_landed` across a step keeping the frames below** (hypotheses as
    `Env.LoansLandedOuter.of_outer_m90I`; a newly hidden lifetime is live and not frozen in the
    source context, and the target context's live lifetimes are live in the source context). -/
theorem Env.PromiseLandedOuter.of_outer_m90I {Γ₀ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.PromiseLandedOuter D Γ₀ Ω)
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hH : ∀ a, a ∈ Ω'.hidden → a ∈ Ω.hidden ∨ (a ∈ Γ₀.live ∧ a ∉ Γ₀.frozen))
    (hfr : ∀ a, a ∉ Γ'.frozen → a ∉ Γ₀.frozen)
    (hlv : ∀ a, a ∈ Γ'.live → a ∈ Γ₀.live)
    (hC : ∀ a, Env.chain Ω a ⊆ Env.chain Ω' a) :
    Env.PromiseLandedOuter D Γ' Ω' := by
  intro j x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr hle hsub hexp hl ha
  rw [hlen] at hle
  rw [hout j hle] at hb
  have hsub₀ : Env.PromiseSubject Γ₀ Ω j α₀ α := by
    rcases hsub with (hh | ⟨b, hbα, hbh⟩) | ⟨-, ⟨hl', hf⟩ | ⟨b, hbα, hl', hf⟩⟩
    · rcases hH α₀ hh with hh₀ | ⟨hl₀, hf₀⟩
      · exact .inl (.inl hh₀)
      · exact .inr ⟨hle, .inl ⟨hl₀, hf₀⟩⟩
    · rcases hH b hbh with hh₀ | ⟨hl₀, hf₀⟩
      · exact .inl (.inr ⟨b, hbα, hh₀⟩)
      · exact .inr ⟨hle, .inr ⟨b, hbα, hl₀, hf₀⟩⟩
    · exact .inr ⟨hle, .inl ⟨hlv α₀ hl', hfr α₀ hf⟩⟩
    · exact .inr ⟨hle, .inr ⟨b, hbα, hlv b hl', hfr b hf⟩⟩
  have ha₀ : a ∈ Ω.hidden ∨ a ∉ Γ₀.frozen := by
    rcases ha with hh | hf
    · rcases hH a hh with hh₀ | ⟨-, hf₀⟩
      · exact .inl hh₀
      · exact .inr hf₀
    · exact .inr (hfr a hf)
  exact (h j x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr hle hsub₀ hexp hl ha₀).of_chain (hC a)

end BorrowCheck.LLBCA

end
