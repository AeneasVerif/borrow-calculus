module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesMeasure

@[expose] public section

/-! # The decomposition of a fold drop into rows: first cases (round m72D, S1)

`reports/bc3-wD-m72.md` (S1). The open selection obligation `Env.DropSelect_m72D` asks, for every
fold drop of an unrealized hidden subject (`Value.FoldDrop_m70D`: the field's own view reflects
the subject's lifetime along its path, the declared field type does not), for a row of
`Env.DropRow_m72D`. The proof goes by the rule of the field typing met on the subject's path.
This file proves the cases whose row exists (all additive, with no open obligation; nothing is used by the
build):

* `BC.SubtypeTF.mutLoanTarget_inv_m72D`: the **one-sided loan steps**: a trans-free subtyping
  into a mutable-loan type is Subtype-MutableLoan-RightForget (its two premises), or one of the
  cases of `BC.MutLoanTargetRest_m72D` (reflexivity, the congruence, MutableLoan-Right, the
  Dead-Left rules, Shared-Subsumed, ReservedLoan-Activate, a symbolic or literal source);
* `Env.dropRow_rightForget_loan_m72D`: at a node reached through loans of the field
  (`Value.SLPathFP`) and related by congruences down to it (`BC.LoanCongrFP`), a one-sided
  RightForget at a live lifetime has the row `wrapvOpen` at an open site, and every other
  one-sided loan step is a named residual case;
* `Env.dropRow_rightForget_struct_m72D`: at a node reached structurally (any node, a nested fold
  included), where the declared field type has a live `mut_loan ρ` layer (the target escapes the
  structural walk there), the field typing gives the row `drs` (a Dead-Right crossing above the
  node), the row `wrapvOpen` (RightForget), or another one-sided loan step
  (`BC.MutLoanTargetRest_m72D`; e.g. MutableLoan-Right: the relation continues below the layer).

The other cases are verdicts in the report (S1 table).
-/

namespace BorrowCheck.BC

/-- Proof-only (round m72D): **the one-sided loan steps other than RightForget** into the mutable
    loan type `mut_loan b τ'` (what remains of a trans-free subtyping `σ ≤ mut_loan b τ'` once
    Subtype-MutableLoan-RightForget is set aside). Every case is transparent for the selection
    (the relation continues below, at the same value node or at its content) except `resLeft`
    (a reservation shape, rows `dres` / `arl`) and the sources that hold no loan. -/
inductive MutLoanTargetRest_m72D (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (σ : Ty) (b : Option Lifetime) (τ' : Ty) : Prop
  /-- Subtype-Refl. -/
  | refl : σ = .mutLoan b τ' → MutLoanTargetRest_m72D D Δ Γ Α σ b τ'
  /-- Subtype-MutableLoan (the congruence). -/
  | congr {a : Option Lifetime} {σ₂ : Ty} : σ = .mutLoan a σ₂ → LftLe Γ a b →
      SubtypeTF D Δ Γ Α σ₂ τ' → MutLoanTargetRest_m72D D Δ Γ Α σ b τ'
  /-- Subtype-MutableLoan-Right (no kill, no forgettability). -/
  | right : SubtypeTF D Δ Γ Α σ τ' → MutLoanTargetRest_m72D D Δ Γ Α σ b τ'
  /-- Subtype-MutableLoan-Dead-Left. -/
  | mutDeadLeft {a : Option Lifetime} {σ₂ : Ty} : σ = .mutLoan a σ₂ → LftDead Γ a →
      SubtypeTF D Δ Γ Α σ₂ (.mutLoan b τ') → MutLoanTargetRest_m72D D Δ Γ Α σ b τ'
  /-- Subtype-SharedLoan-Dead-Left. -/
  | shrDeadLeft {a : Option Lifetime} {σ₂ : Ty} : σ = .shrLoan a σ₂ → LftDead Γ a →
      SubtypeTF D Δ Γ Α σ₂ (.mutLoan b τ') → MutLoanTargetRest_m72D D Δ Γ Α σ b τ'
  /-- Subtype-SharedLoan-Subsumed. -/
  | shrSubsumed {a c : Option Lifetime} {σ₂ : Ty} : σ = .shrLoan a σ₂ → c ∈ Α → LftLe Γ a c →
      SubtypeTF D Δ Γ Α σ₂ (.mutLoan b τ') → MutLoanTargetRest_m72D D Δ Γ Α σ b τ'
  /-- Subtype-ReservedLoan-Activate (the focused `resLoanLeft`). -/
  | resLeft {a c : Option Lifetime} {τ_p τ_c τ_f : Ty} : σ = .resLoan a τ_p τ_c c τ_f →
      MutLoanTargetRest_m72D D Δ Γ Α σ b τ'
  /-- A reserved-borrow source of dead lifetime (focused `resBorrowLeft`: read as its mutable
      borrow). -/
  | resBorrowLeft {a c : Option Lifetime} {τ_p τ_f : Ty} : σ = .resBorrow a τ_p c τ_f →
      LftDead Γ a → SubtypeTF D Δ Γ Α (.mutBorrow c τ_f τ_p) (.mutLoan b τ') →
      MutLoanTargetRest_m72D D Δ Γ Α σ b τ'
  /-- A symbolic source (focused symbolic elimination). -/
  | symbolic {s : SymbolicId} {τ_lit : Literal.Ty} : σ = .symbolic s τ_lit →
      MutLoanTargetRest_m72D D Δ Γ Α σ b τ'
  /-- A literal source. -/
  | literal {lit : Literal.Val} : σ = .lit (.val lit) → MutLoanTargetRest_m72D D Δ Γ Α σ b τ'

/-- **The one-sided loan steps** (round m72D): a trans-free subtyping into a mutable-loan type is
    Subtype-MutableLoan-RightForget (with its two premises: the killed typing and the
    forgettability of the source) or one of the cases of `MutLoanTargetRest_m72D`. -/
theorem SubtypeTF.mutLoanTarget_inv_m72D {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {σ τ' : Ty} {b : Option Lifetime} (h : SubtypeTF D Δ Γ Α σ (.mutLoan b τ')) :
    (SubtypeTF D Δ (Γ.killOpt b) Α σ τ' ∧ Forgettable D Δ Γ Α true σ) ∨
      MutLoanTargetRest_m72D D Δ Γ Α σ b τ' := by
  cases h with
  | refl he => exact .inr (.refl he)
  | mutLoanRightForget h0 h1 hsub hf =>
      subst h0
      simp only [Ty.mutLoan.injEq] at h1
      obtain ⟨e, rfl⟩ := h1
      have e' := congrArg LftVar.toFree? e
      simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e'
      subst e'
      exact .inl ⟨hsub, hf⟩
  | mutLoanRight h0 h1 hsub =>
      subst h0
      simp only [Ty.mutLoan.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      exact .inr (.right hsub)
  | mutLoan h0 h1 hle hsub =>
      simp only [Ty.mutLoan.injEq] at h1
      obtain ⟨e, rfl⟩ := h1
      have e' := congrArg LftVar.toFree? e
      simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e'
      subst e'
      exact .inr (.congr h0 hle hsub)
  | mutLoanDeadLeft h0 h1 hd hsub =>
      subst h1
      exact .inr (.mutDeadLeft h0 hd hsub)
  | shrLoanDeadLeft h0 h1 hd hsub =>
      subst h1
      exact .inr (.shrDeadLeft h0 hd hsub)
  | shrLoanSubsumed h0 h1 hmem hle hsub =>
      subst h1
      exact .inr (.shrSubsumed h0 hmem hle hsub)
  | resLoanLeft h0 => exact .inr (.resLeft h0)
  | resBorrowLeft h0 hd hsub => exact .inr (.resBorrowLeft h0 hd hsub)
  | symbolicLeft h0 => exact .inr (.symbolic h0)
  | literalValue h0 => exact .inr (.literal h0)
  | _ => simp_all

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## RightForget on a loan path -/

/-- **The RightForget case on a loan path, as a row** (round m72D, S1). In the current-frame
    binding `i`, below the folded value `K` at the folded spine `Q`, the node `N` of the field `k`
    at the loan path `R` (`Value.SLPathFP R P'`) is reached by a congruent decomposition of the
    field typing (`BC.LoanCongrFP`, down to the index `Α₁`) where the declared field type has
    `mut_loan ρ τ'`, `ρ` live, and the site is open. Then either the node's relation is
    Subtype-MutableLoan-RightForget, and the EC wrap of `N` is the row `wrapvOpen`, or it is one
    of the other one-sided loan steps (`BC.MutLoanTargetRest_m72D`). Round m493B: outside R10.3
    only (`hnff`; no caller — the rows carry their R10.3 data under R10.3). -/
theorem Env.dropRow_rightForget_loan_m72D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} {R : PathElems}
    {P' : BC.PathElems} {N : Value} {ρ : Lifetime} {τ' : BC.Ty} {Α₁ : BC.LftSet}
    {T_d : BC.TypeDecl}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsP : vs[k].SLPathFP R P') (hrN : Read vs[k] R N) (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hcg : BC.LoanCongrFP D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P' N.toBC
      (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') Α₁)
    (hop : Env.WrapSiteOpen_m72D Ω i (Q ++ .field k :: R))
    (hnff : ¬ Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) :
    Env.DropRow_m72D D Δ Γ Ω i ∨
      BC.MutLoanTargetRest_m72D D Δ.toBC (Env.hctx Γ Ω) Α₁ N.toBC (some ρ) τ' := by
  have hleaf := hcg.leaf
  rcases BC.SubtypeTF.mutLoanTarget_inv_m72D (b := some ρ) hleaf with ⟨hkill, hfN⟩ | hrest
  · have hcg' : ∀ T_d', D.HasTypeDecl T T_d' →
        ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.LoanCongrFP D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
            vs[k].toBC (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] P' N.toBC
            (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') Α₁ := by
      intro T_d' hT' hk''
      cases hT.unique hT'
      exact hcg
    obtain ⟨out, hat⟩ := Env.realRightForget_wrapV_loan_m72D (Mb := fun _ => True) hs.1 hs.2.1
      hcur hget hQ hrK hk hsP hrN hρ hcg' hkill hfN trivial
    exact .inl (.inr (.inr (.inl ⟨_, i, _, hat, hop, fun hff => absurd hff hnff⟩)))
  · exact .inr hrest

/-! ## RightForget at a structural escape -/

/-- **The RightForget case at a structurally reached node, as a row** (round m72D, S1). In the
    current-frame binding `i`, below the folded value `K` at the folded spine `Q`, the node `N` of
    the field `k` is at the structural path `R`, and the declared field type has the layer
    `mut_loan ρ τ_N` at `R` with `ρ` live (the target leaves the structural walk there; crate F1;
    `N` may be any node, e.g. a nested folded ADT: TA ∘ RF). The field typing, inverted along `R`
    (`BC.SubtypeTF.structPath_inv`), gives: a structural Dead-Right crossing above `N` (row
    `drs`), or the node relation Subtype-MutableLoan-RightForget (row `wrapvOpen`, the self-typed
    EC wrap `VML(ρ, ρ, N, toBC N, [])` at an open site), or another one-sided loan step
    (`BC.MutLoanTargetRest_m72D`, returned: e.g. MutableLoan-Right, where the relation
    `toBC N ≤ τ_N` continues below the layer). Round m493B: outside R10.3 only (`hnff`; no
    caller). -/
theorem Env.dropRow_rightForget_struct_m72D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} {R : PathElems} {N : Value}
    {ρ : Lifetime} {τ_N : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hR : vs[k].StructAlong R) (hrN : Read vs[k] R N)
    (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hτ : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS R)
          (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N))
    (hop : Env.WrapSiteOpen_m72D Ω i (Q ++ .field k :: R))
    (hnff : ¬ Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) :
    Env.DropRow_m72D D Δ Γ Ω i ∨
      BC.MutLoanTargetRest_m72D D Δ.toBC (Env.hctx Γ Ω) (BC.Ty.alphaS (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC (PathElems.toBCS R)) N.toBC (some ρ)
        τ_N := by
  have hwf := hs.1
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwfK
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  have hsubBC : BC.Subtype D Δ.toBC Γh ΑK vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := hty trivial k hk hk'
  have hτk := hτ T_d hT hk'
  have hσP := Read.structAt_toBC hrN hR
  rcases BC.SubtypeTF.structPath_inv hσP hfwf (hsubBC.toTransFree hD hfwf) with
    ⟨τu, hstu, hleaf, hrepc⟩ | ⟨Q₁, e, Q₂, τ₂, hQe, hst₁, hn⟩ | hdr
  rotate_left
  · rw [hQe] at hτk
    exact absurd (hτk.prefix_structHead hst₁) hn
  · exact .inl (.inl (.inr (.inl ⟨x, root, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R, T_d, hk',
      hget, hQ, hrK, hR, hT, hdr, fun hff => absurd hff hnff⟩)))
  cases hstu.det hτk
  rcases BC.SubtypeTF.mutLoanTarget_inv_m72D (b := some ρ) hleaf with ⟨hkTF, hfTF⟩ | hrest
  · obtain ⟨out, hat⟩ := Env.FoldWrapVStepEC_m72D.of_selfTyped_m72D (Mb := fun _ => True) hwf
      hs.2.1 hcur hget hQ hrK hk (Value.StructAlong.loanSpine R hR) hrN hρ hfTF
      (fun T_d' hT' hk'' f' hwP => by
        cases hT.unique hT'
        have hrep := Write.toBC_replaceAt_struct R hR hrN hwP
        have hv : (Value.virtualMutLoan ρ ρ N N.toBC []).toBC =
            .mutLoan (BC.LftVar.ofOpt (some ρ)) N.toBC := by
          simp [Value.toBC, latestFuture]
        rw [hv] at hrep
        exact (hrepc _ _ hrep (BC.SubtypeTF.selfRecheck_fwv hkTF hfTF)).toSubtype)
      trivial
    exact .inl (.inr (.inr (.inl ⟨_, i, _, hat, hop, fun hff => absurd hff hnff⟩)))
  · exact .inr hrest

end BorrowCheck.LLBCA

end
