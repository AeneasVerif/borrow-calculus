module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFreeKit315
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerFresh

/-!
# The tracked-free fact at a call body's entry: the depth-`0` piece (round m315B)

`Env.TrackedFree_m312A.depth0_avoids_m315B` (twin of `Env.TrackedUnexposed.depth0_avoids`): a
lifetime fresh at the call (`Env.FreshAtCall_m304A`: no hard head, no header names it) is named by
no node of the frames below the body's; `EvalOp.chain_avoidsHdr_m315B` carries the header half
along the argument chain. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **The body's depth-`0` piece from freshness at the call** (twin of
    `Env.TrackedUnexposed.depth0_avoids`): a lifetime that is no hard head of the frames below the
    body's (`Env.AvoidsHard`; a live reservation's `α₀`, `β₀` are hard heads) and is named by no
    header of their named bindings (`Env.AvoidsHdr_m304A`) is named by no node there. -/
theorem Env.TrackedFree_m312A.depth0_avoids_m315B {L₀ : Finset Lifetime}
    {Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : ∀ a ∈ L₀, a ∉ Φ 0 → Ω.outFrames.AvoidsHard a ∧ Ω.outFrames.AvoidsHdr_m304A a) :
    Env.TrackedFree_m312A D (fun k => if k = 0 then L₀ else ∅) Φ Ω := by
  intro k π x root v a hout hb hr hn hL hΦ
  cases k with
  | succ k => simp at hL
  | zero =>
      simp only [if_true, Function.iterate_zero, id] at hL hout hb hΦ
      rw [Env.bindings_eq_curFrame_append, List.getElem?_append_right hout] at hb
      have hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings := by
        rw [Env.outFrames_bindings]
        exact List.mem_of_getElem? hb
      obtain ⟨hH, hD⟩ := h a hL hΦ
      exfalso
      cases v with
      | adt T n c hd τs vs ηs ζ φ =>
          cases hd with
          | none => simp [Value.SpineNames_m312A] at hn
          | some p =>
              obtain ⟨αs, θ⟩ := p
              obtain ⟨h₁, h₂⟩ := hD x root hmem π.projs T n c αs θ τs vs ηs ζ φ hr
              rcases hn with hm | ⟨τ, hτ, ha⟩
              · exact h₁ hm
              · exact h₂ τ hτ ha
      | resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f ts =>
          cases res with
          | false => simp [Value.SpineNames_m312A] at hn
          | true =>
              have hh := ((hH _ hmem) π.projs _ hr).1
              simp only [Value.hardInitLfts, if_true] at hh
              rcases hn with rfl | rfl
              · exact hh (by simp)
              · exact hh (by simp)
      | _ => simp [Value.SpineNames_m312A] at hn

/-- **No header names a lifetime fresh at the call, along the argument chain** (the twin of
    `EvalOp.chain_avoidsHard` for `Env.AvoidsHdr_m304A`). -/
theorem EvalOp.chain_avoidsHdr_m315B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {a : Lifetime} {ops : List BC.Operand} {Ωs : Nat → Env} {υs : Nat → Value} (h0 : Ωs 0 = Ω)
    (hchain : ∀ k < ops.length, ∀ op_k, ops[k]? = some op_k →
      EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)) op_k (υs k)
        (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1))))
    (hΩ : Ω.AvoidsHdr_m304A a) :
    ∀ k ≤ ops.length, (Ωs k).AvoidsHdr_m304A a := by
  intro k
  induction k with
  | zero =>
      intro _
      rw [h0]
      exact hΩ
  | succ k ih =>
      intro hk
      have hop : ops[k]? = some ops[k] := List.getElem?_eq_getElem (by omega)
      exact Env.AvoidsHdr_m304A.consAnonList.mp ((hchain k (by omega) _ hop).avoidsHdr_m304A
        (Env.AvoidsHdr_m304A.consAnonList.mpr (ih (by omega))))

end BorrowCheck.LLBCA

end
