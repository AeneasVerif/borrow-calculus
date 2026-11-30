module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassCur326
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapViaMB362

/-!
# The fold pass's X6 slice (B) at any node: WRAP-MB (round m362B, R1)

`reports/bc3-wB-m362.md`; investigator m361I's move WRAP-MB (`reports/bc3-wI-m361.md`).

The slice "(B) Subtype-Bot ending the field descent at a NON-mutable-borrow node forgettable only
at the descent's index" of `fold_pass_residual_open_m326A` (m326A's index obstruction) is a
current-frame `⊥`-wrap candidate `Env.FoldCurBotWrap_m326A` at the first mutable borrow below the
node (`Env.FoldDescBotP_m362B.curBotWrap`), so the wrapper's `hbw` refutes it.
`Env.FoldDescBotP_m362B` is the CURRENT-frame Subtype-Bot outcome of the descent
`Value.fieldDesc_of_wf_fwv` on the subject's `SLPathFP` path in a field of an unanchored folded
value, at ANY node of the path (the subject included), with no forgettability clause.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- Proof-only (round m362B, R1): **a current-frame Subtype-Bot outcome of the field descent on the
    subject's path** — the subject `M = MB(ℓ, α₀, α, …)` at `π_b` (current frame) is read at the
    `SLPathFP` path `Q` (BC image `Q'`) of the field `k` (value `f`) of the unanchored folded value
    read at `Q₀`, and the descent of the field typing along `Q'` (`Value.fieldDesc_of_wf_fwv`) has a
    Subtype-Bot outcome (`BC.SubtypeTF.FieldDescBot_m362B`: `M` reached at a `⊥`, or Subtype-Bot
    at any node of a prefix). No forgettability of the node at its own LLBCα index is asked. -/
def Env.FoldDescBotP_m362B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π_b : Path) : Prop :=
  ∃ (Q₀ Q : PathElems) (k : Nat) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (f : Value)
    (Q' : BC.PathElems) (T_d : BC.TypeDecl) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value),
    π_b.pos < Ω.curFrame.bindings.length ∧ π_b.projs = Q₀ ++ .field k :: Q ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
    f.SLPathFP Q Q' ∧ Read f Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ D.HasTypeDecl T T_d ∧
    ∃ _hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      BC.SubtypeTF.FieldDescBot_m362B D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f.toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q'
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC

/-- **A Subtype-Bot outcome of the descent at any node is a current-frame `⊥`-wrap candidate**
    (round m362B, R1; WRAP-MB): the node `N` of the outcome (`Value.SLPathFP.descBot_node_m362B`)
    lies above the subject along an `SLPathFP` segment, so the first mutable borrow `C` below `N`
    is wrapped (`Env.wrapViaMB_of_bot_m362B`): `C`'s forgettability is index-free, the field
    re-checks by the descent's rebuild at `N`. -/
theorem Env.FoldDescBotP_m362B.curBotWrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {π_b : Path}
    {x : String} {root : Value} (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hpa : root.PinAlong π_b.projs) (h : Env.FoldDescBotP_m362B D Δ Γ Ω root π_b) :
    Env.FoldCurBotWrap_m326A D Δ Γ Ω root π_b := by
  obtain ⟨Q₀, Q, k, T, n, αs, θ₀, τs, vs, ηs, φ, f, Q', T_d, ℓ, α₀, α, τ_p_0, τ_p, w, hcur, hπ,
    hrK, hf, hsQ, hrM, hT, hk', hbot⟩ := h
  obtain ⟨R₁, R₂, P₁, P₂, N, A, Α', rfl, hs₁, hrN, hs₂, hrNM, hj, hreb⟩ :=
    hsQ.descBot_node_m362B hrM hbot
  have hpa₀ : root.PinAlong (Q₀ ++ .field k :: (R₁ ++ R₂)) := hπ ▸ hpa
  have hQ₀ : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
  obtain ⟨Rm, R₃, c, f', rfl, hsp, hrc, hwc, hforg, hcomp, hwC, hre⟩ :=
    Env.wrapViaMB_of_bot_m362B hwf hhw hget hQ₀ hrK hf hs₁ hrN hs₂ hrNM hT hk' hj hreb
  exact ⟨Q₀, R₁ ++ Rm, R₃, k, T, n, αs, θ₀, τs, vs, ηs, φ, f, c, c.toBC, f', hcur,
    by rw [hπ]; simp, hrK, hf, hsp, hrc, hwc, hcomp, hwC, hforg, hre⟩

end BorrowCheck.LLBCA

end
