module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.PathInversion
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitDemote
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Demote

/-!
# Path inversion at a reserved loan with a current: the P-DEMOTE leaf premises

`reports/bc3-w3-carry-run554.md` Checkpoint 8. The continuation of `Env.pathInversion` through a
reserved loan's current (loan contents): at a reserved loan `RL(true, …)` reached by the path
inversion, its BC view `RL(α, τ_p, v_c, β, τ_f)` is below the image `τu`; a trans-free derivation
reaches Subtype-ReservedLoan-Left through `τu`'s loan wrappers (the data D1 asks), or a
reserved-loan type (RL-RL, crate `W1PCrateRR`), or a `⊥` (`BC.SubtypeTF.resLoan_future_inv`).

From the Subtype-ReservedLoan-Left data in the context and at index `∅`, the leaf premises of
`Env.DemoteStepAtDepthF` hold: the LLBCα Subtype-ReservedLoan step to the demoted node at any
index, and the demoted node's well-formedness (`Value.demoteLeaf`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The path inversion at a reserved loan with a current** (`BC.SubtypeTF.resLoan_future_inv`
    in the derivation's own context): Subtype-ReservedLoan-Left data in a context `Γ'` below `Θ`
    (kills of the target's forgetting loan wrappers) at the reservation's filter of an index `Α'`,
    or an RL-RL image, or a `⊥` image, through the loan wrappers of the image. -/
theorem BC.SubtypeTF.resLoanLeaf_inv {Θ : BC.LftCtx} {Α : BC.LftSet} {α β : Option Lifetime}
    {τ_p τ_c τ_f τu : BC.Ty} (h : BC.SubtypeTF D Δ.toBC Θ Α (.resLoan α τ_p τ_c β τ_f) τu) :
    ∃ (Γ' : BC.LftCtx) (Α' : BC.LftSet) (i : BC.Ty), BC.CtxBelow Θ Γ' ∧ BC.Ty.LoanWrap τu i ∧
      ((∃ e, BC.Subtype D Δ.toBC Γ' (BC.LftSet.filterLe Γ' α Α') τ_c e ∧ BC.Compat D τ_c e ∧
          BC.Forgettable D Δ.toBC Γ' ∅ false (.mutBorrow none τ_p e) ∧
          BC.SubtypeTF D Δ.toBC Γ' Α' (.mutLoan β τ_f) i) ∨
        (∃ α' τ'_p τ'_c β' τ'_f, i = .resLoan α' τ'_p τ'_c β' τ'_f) ∨
        (∃ τ_b, i = .bot τ_b) ∨
        (∃ (β' : Option Lifetime) (p' c' : BC.Ty), i = .mutBorrow β' p' c' ∧ BC.LftDead Γ' β') ∨
        ∃ (β' : Option Lifetime) (τ' : BC.Ty), i = .shrBorrow β' τ' ∧ BC.LftDead Γ' β') :=
  BC.SubtypeTF.resLoan_future_inv (sizeOf τu + 1) Θ Α τu (Nat.lt_succ_self _)
    (BC.CtxBelow.refl Θ) h

/-- **The demoted reserved loan is well formed** given the `res = false` premises
    (`σ ≤ τ_p` at `∅`, `Forgettable ∅ true v_c`): `α = ∅` is below `α₀` and dead, `vis = true`,
    every other conjunct is the reserved loan's own. -/
theorem Value.WellFormed.demoted {Γ : BC.LftCtx} {Α : BC.LftSet} {ad : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c : Value} {vis : Bool}
    (hwf : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).WellFormed D Δ Γ Α ad)
    (hty : HasType D Δ Γ ∅ v_c τ_p) (hfl : Forgettable D Δ Γ ∅ true v_c) :
    (Value.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs).WellFormed D Δ Γ Α ad := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7, -, -, h10, h11, h12⟩ := hwf
  exact ⟨.deadLe (.emptyDead rfl), h2, h3, h4, h5, h6, h7, fun _ => ⟨(.emptyDead rfl), hty, hfl⟩,
    fun h => absurd h (by decide), h10, h11, h12⟩

/-- **The P-DEMOTE leaf premises from the path inversion** (D1 at a position): from the reserved
    loan's well-formedness at the position and its Subtype-ReservedLoan-Left data in `Γ` at index
    `∅` (`BC.SubtypeTF.resLoanLeaf_inv` with `Γ' = Γ`, `Α' = ∅`), the LLBCα Subtype-ReservedLoan
    to the demoted node holds at the position's index for every loan set, and the demoted node is
    well formed there — the two leaf conjuncts of `Env.DemoteStepAtDepthF`. -/
theorem Value.demoteLeaf (hD : D.WellFormed) {Γ : BC.LftCtx} {Α : BC.LftSet} {ad : Bool}
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c : Value} {vis : Bool}
    (hwf : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).WellFormed D Δ Γ Α ad)
    {adc : Bool} (hwfc : v_c.WellFormed D Δ Γ ∅ adc) {Γv : BC.LftCtx}
    (hval : v_c.AllValidLifetimes Γv) (hHL : v_c.HiddenLive Γ) (hanc : v_c.AnchorsDead Γ)
    {e : BC.Ty} (hsub : BC.Subtype D Δ.toBC Γ ∅ v_c.toBC e) (hce : BC.Compat D v_c.toBC e)
    (hforg : BC.Forgettable D Δ.toBC Γ ∅ false (.mutBorrow none τ_p e)) :
    (∀ Λ, Subtype D Δ Γ Α Λ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
        (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs)) ∧
      (Value.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs).WellFormed D Δ Γ Α ad := by
  obtain ⟨-, -, -, -, hct, -, hseq, -, -, hwp, -, -⟩ := id hwf
  have hpc : BC.Compat D τ_p v_c.toBC := by
    unfold CompatType at hct
    exact .symm hct
  have hdem := fun (Λ : Finset LoanId) => Value.demote_of_fieldTyping (Λ := Λ) (ℓ := ℓ)
    (α₀ := α₀) (β₀ := β₀) (α := α) (β := β) (vis := vis) hD hwfc hval hHL hanc hseq hwp hsub hce
    hpc hforg
  obtain ⟨-, hty, hfl⟩ := hdem ∅
  exact ⟨fun Λ => (hdem Λ).1, hwf.demoted hty hfl⟩

/-- **Path inversion down to a reserved loan with a current** (`Env.pathInversion_empty` then
    `BC.SubtypeTF.resLoanLeaf_inv`): in a binding of `Ω`, below the field `k` of a folded value
    typed at `∅`, at a structural path `R` reading `RL(true, …)`, either the field type leaves the
    structural heads strictly above the reserved loan, or its image `τu` there is reached, through
    its loan wrappers, by Subtype-ReservedLoan-Left (the D1 data, in a context below `Γ^Ω`), by a
    reserved-loan type (RL-RL), or by a `⊥`. -/
theorem Env.pathInversion_resLoan (hD : D.WellFormed) {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) {i : Nat} {b : Binder} {root : Value}
    (hget : Ω.bindings[i]? = some (b, root)) {ad : Bool}
    (hwf : root.WellFormed D Δ (Env.hctx Γ Ω) ∅ ad) {Q : PathElems} (hbot : PathElem.bot ∉ Q)
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hsrc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedFieldsLocal D Δ
        (Env.hctx Γ Ω) ∨
      ∀ β ∈ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q, BC.LftDead (Env.hctx Γ Ω) β)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d) {k : Nat} (hk : k < vs.length)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) {R : PathElems}
    (hR : vs[k].StructAlong R) {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v_c : Value} {vis : Bool}
    (hru : Read vs[k] R (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f)) :
    (∃ Q₁ e Q₂ τ₁, PathElems.toBCS R = Q₁ ++ e :: Q₂ ∧
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q₁ τ₁ ∧ ¬ τ₁.StructHead) ∨
      (∃ τu, BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS R) τu ∧
        ∃ (Γ' : BC.LftCtx) (Α' : BC.LftSet) (i : BC.Ty), BC.CtxBelow (Env.hctx Γ Ω) Γ' ∧
          BC.Ty.LoanWrap τu i ∧
          ((∃ e, BC.Subtype D Δ.toBC Γ' (BC.LftSet.filterLe Γ' α Α') v_c.toBC e ∧
              BC.Compat D v_c.toBC e ∧
              BC.Forgettable D Δ.toBC Γ' ∅ false (.mutBorrow none τ_p e) ∧
              BC.SubtypeTF D Δ.toBC Γ' Α' (.mutLoan β (latestFuture τ_f τs_f)) i) ∨
            (∃ α' τ'_p τ'_c β' τ'_f, i = .resLoan α' τ'_p τ'_c β' τ'_f) ∨
            (∃ τ_b, i = .bot τ_b) ∨
            (∃ (β' : Option Lifetime) (p' c' : BC.Ty), i = .mutBorrow β' p' c' ∧
              BC.LftDead Γ' β') ∨
            ∃ (β' : Option Lifetime) (τ' : BC.Ty), i = .shrBorrow β' τ' ∧ BC.LftDead Γ' β')) ∨
      BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω) ∅ vs[k].toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS R) := by
  obtain ⟨-, -, hinv⟩ := Env.pathInversion_empty hD hhw hget hwf hbot hrK hsrc hT hk hk' hR hru
  rcases hinv with ⟨τu, hst, hsub, -⟩ | hout | hdr
  · exact .inr (.inl ⟨τu, hst, BC.SubtypeTF.resLoanLeaf_inv (by simpa only [Value.toBC] using hsub)⟩)
  · exact .inl hout
  · exact .inr (.inr hdr)

end BorrowCheck.LLBCA

end
