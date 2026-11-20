module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx101

@[expose] public section

/-! # Materializing a shared loan in a folded field (round m109C)

Proof-only. Additive.

The class `Env.FoldFieldRewriteAt_m109C` (a rewrite of a folded field whose LLBCα subtyping is
asked at the actual loan set) and its congruences are in `HidingShapesIdx111At.lean` (moved there
by round m111C, so that the restricted step classes carry it as `rewriteAt`). This file keeps:

* `Env.realMaterializeShr_m109C`: materializing a visible shared loan above a node of a
  current-frame folded field (Subtype-SharedLoan-Right) is such a rewrite and a REAL step;
* `Env.realMaterializeShr_step_m111C` (round m111C): it is a step of the restricted classes
  `Env.RealStepClass_m75D` (constructor `rewriteAt`), i.e. a legal step of the pass. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- The borrows read in a materialized visible shared loan `SL(β){w}` are read in `w`. -/
theorem Value.materializeShr_reads_m109C {ℓ : LoanId} {β : Option Lifetime} {w : Value}
    {R : PathElems} {y : Value} (hr : Read (.shrLoan true ℓ β w) R y) :
    ((∀ ℓ' a₀ a p0 p w', y ≠ .mutBorrow ℓ' a₀ a p0 p w') ∧
      (∀ ℓ' a₀ t₀ a t, y ≠ .shrBorrow ℓ' a₀ t₀ a t)) ∨ ∃ R', Read w R' y := by
  cases R with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact .inl ⟨fun _ _ _ _ _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h)⟩
  | cons e R =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr ⟨R, hrc⟩
      | var | deref | field | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- **Materializing a visible shared loan above a node of a current-frame folded field is a
    REAL step** (round m109C, proved): in the field `k` of the folded value `K` read at the
    folded spine `Q₀` of the current binding `i`, the node `N` read at the loan spine `P` is
    replaced by `SL(β){N}` for a fresh loan `ℓ ∉ Ω.loanSet` — LLBCα's Subtype-SharedLoan-Right,
    asked at the actual loan set `Ω.loanSet` (where `ℓ` is fresh; it is not fresh at every loan
    set, hence `Env.FoldFieldRewriteAt_m109C` rather than `Env.FoldFieldRewrite`). The new node
    is well formed: `N`, well formed at its index, is well formed at the larger index holding `β`
    (`Value.WellFormed.retarget` along `BC.AlphaRetarget.self_insert`). The field re-check `hre`
    is a premise. -/
theorem Env.realMaterializeShr_m109C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {N : Value} {ℓ : LoanId}
    {β : Option Lifetime}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P N)
    (hℓ : ℓ ∉ Ω.loanSet) (hβ : BC.LftValid (Env.hctx Γ Ω) β)
    (hre : ∀ f', Write vs[k] P (.shrLoan true ℓ β N) f' → ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ Ω', Env.FoldFieldRewriteAt_m109C D Δ Γ N (.shrLoan true ℓ β N) Ω Ω' ∧
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      ∃ (root' : Value), Ω'.bindings[i]? = some (.named x, root') ∧
        Read root' (Q₀ ++ .field k :: P) (.shrLoan true ℓ β N) := by
  obtain ⟨hNwf, hNal, hNhl⟩ := Env.spineNode_wf_m81D hs hget hQ₀ hrK hk hP hrN
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.shrLoan true ℓ β N)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hNΛ : N.loanSet ⊆ Ω.loanSet :=
    (EnvRead.base (π := ⟨i, Q₀ ++ .field k :: P⟩) hl
      (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN))).loanSet_subset
  have hℓN : ℓ ∉ N.loanSet := fun h => hℓ (hNΛ h)
  have huwf : (Value.shrLoan true ℓ β N).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P) := by
    refine ⟨fun hf => Bool.noConfusion hf, ?_⟩
    simpa only [if_true] using hNwf.retarget (BC.AlphaRetarget.self_insert (α := β)) hNhl
  have hFR : Env.FoldFieldRewriteAt_m109C D Δ Γ N (.shrLoan true ℓ β N) Ω (Ω.update i out) :=
    ⟨i, x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', hcur, hget, hQ₀, hrK, hwK,
      hP, hrN, hwP, .shrLoanRight rfl rfl hℓ hℓN (fun hf => Bool.noConfusion hf) (.refl rfl),
      huwf, ⟨hβ, hNal⟩, fun T_d' hT' hk' => hre f' hwP T_d' hT' hk',
      fun hN => .of_wrap_m269A hN (fun e c hc => by
          cases e with
          | loan => exact (Option.some.inj hc).symm
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
        (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h), rfl⟩
  have hbundle := hFR.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
    (fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using h⟩)
  obtain ⟨hreorg, hs', hrel⟩ := hFR.realStep hs hbundle
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
  refine ⟨_, hFR, hreorg, hs', hrel, out, ?_, ?_⟩
  · rw [Env.bindings_update Ω i out hget]
    simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]
  · exact (Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP)
      hwK).readback

/-- **The materialization is a step of the restricted classes** (round m111C, plan item A2a of
    `reports/bc3-wC-m109.md`): `Env.realMaterializeShr_m109C`'s rewrite meets the side conditions of
    the class `rewriteAt` of `Env.RealStepClass_m75D` (the new loan holds no borrow, has no fold
    anchor and keeps the node's unreserved loans), so it is a legal step of the realization pass. -/
theorem Env.realMaterializeShr_step_m111C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {N : Value} {ℓ : LoanId}
    {β : Option Lifetime}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P N)
    (hℓ : ℓ ∉ Ω.loanSet) (hβ : BC.LftValid (Env.hctx Γ Ω) β)
    (hre : ∀ f', Write vs[k] P (.shrLoan true ℓ β N) f' → ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ Ω', Env.RealStepClass_m75D D Δ Γ Ω Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧
      Env.RealRel_m68D Ω Ω' ∧
      ∃ (root' : Value), Ω'.bindings[i]? = some (.named x, root') ∧
        Read root' (Q₀ ++ .field k :: P) (.shrLoan true ℓ β N) := by
  obtain ⟨Ω', hFR, -, hs', hrel, root', hget', hrd⟩ :=
    Env.realMaterializeShr_m109C hs hcur hget hQ₀ hrK hk hP hrN hℓ hβ hre
  exact ⟨Ω', .rewriteAt hFR
    (fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    (Value.MbFoldBack_m119D.shrWrap_m119D.toK_m126D _), hs', hrel, root', hget', hrd⟩

end BorrowCheck.LLBCA

end
