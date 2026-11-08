/-
  BorrowCheck.BC.Proofs.EndLifetimesLegacy — the ending judgement with its
  former End-FnPtr rule.

  The definition layer states End-FnPtr as in the reference: the opened
  constraints are the coercion `open(βs, C) = ↑C_o` of the constraints `C_o`
  which are ended, and the lengths of the argument lists are chained
  `|τs| = |τs'| = |τs''|`. The proofs were written against an earlier
  presentation (`closed(open(βs, C))`, `end_Γ'(open_free(βs, C))`, lengths
  `|τs| = |τs''|` and `|τs| = |τs'|`). This module restates End-FnPtr as a lemma
  (`Value.EndLifetimes.fnPtrOld`) and provides eliminators with the former rule
  (`Value.EndLifetimes.legacyRec`, `Value.EndLifetimes.legacyCases`, registered
  as the default `induction` and `cases` eliminators).
-/
module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.WfVarianceLegacy

@[expose] public section

namespace BorrowCheck.BC

variable {D : DeclCtx}

/-- End-FnPtr, with its former premises. -/
theorem Value.EndLifetimes.fnPtrOld {Γ Γ' : LftCtx} {τ τ' τ₀ τ'₀ τ''₀ : Value} {n : Nat}
    {C C' : List LftVarConstraint} {τs τs' τs'' : List Value} {βs : List Lifetime}
    (he : τ = .fnPtr n C τs τ₀) (he' : τ' = .fnPtr n C' τs' τ'₀)
    (hfr : Fresh n βs (Γ.lifetimes ∪ τ.lifetimes)) (hΓ' : Γ' = Γ.addLives βs)
    (hlen : τs.length = τs''.length) (hlen' : τs.length = τs'.length)
    (hτs : ∀ k (hk : k < τs.length),
      EndLifetimes D Γ' (τs[k].openBody (βs.map some)) τs''[k])
    (hτs' : ∀ k (hk : k < τs.length), τs'[k] = τs''[k].closeBody βs)
    (hτ : EndLifetimes D Γ' (τ₀.openBody (βs.map some)) τ''₀)
    (hτ' : τ'₀ = τ''₀.closeBody βs)
    (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C))
    (hC' : C' = LftOptConstraint.closeBody βs
      (endConstraints Γ' (LftVarConstraint.openFree (βs.map some) C))) :
    EndLifetimes D Γ τ τ' := by
  subst he
  exact .fnPtr rfl he' hfr hΓ' hlen' (hlen'.symm.trans hlen) hτs hτs' hτ hτ'
    (LftVarConstraint.openBody_eq_map_openFree hC) hC'

/-- `Value.EndLifetimes`, eliminated with its former rules. -/
@[induction_eliminator]
theorem Value.EndLifetimes.legacyRec
    {motive : (Γ : LftCtx) → (τ τ' : Value) → Value.EndLifetimes D Γ τ τ' → Prop}
    (lit : ∀ {Γ : LftCtx} {τ τ' : Value} {l : Literal.Ty} (he : τ = .lit l) (he' : τ' = .lit l),
      motive Γ τ τ' (.lit he he'))
    (var : ∀ {Γ : LftCtx} {τ τ' : Value} {name : String} (he : τ = .var name)
      (he' : τ' = .var name), motive Γ τ τ' (.var he he'))
    (tuple : ∀ {Γ : LftCtx} {τ τ' : Value} {τs τs' : List Value} (he : τ = .tuple τs)
      (he' : τ' = .tuple τs') (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length), Value.EndLifetimes D Γ τs[i] τs'[i]),
      (∀ i (hi : i < τs.length), motive Γ τs[i] τs'[i] (h i hi)) →
      motive Γ τ τ' (.tuple he he' hlen h))
    (adt : ∀ {Γ : LftCtx} {τ τ' : Value} {T : String} {αs αs' : List (Option Lifetime)}
      {τs τs' : List Value} (he : τ = .adt T (αs.map LftVar.ofOpt) τs)
      (he' : τ' = .adt T (αs'.map LftVar.ofOpt) τs') (hlenα : αs.length = αs'.length)
      (hα : ∀ i (hi : i < αs.length), αs'[i] = Γ.endLft αs[i])
      (hlen : τs.length = τs'.length)
      (h : ∀ j (hj : j < τs.length), Value.EndLifetimes D Γ τs[j] τs'[j]),
      (∀ j (hj : j < τs.length), motive Γ τs[j] τs'[j] (h j hj)) →
      motive Γ τ τ' (.adt he he' hlenα hα hlen h))
    (cons : ∀ {Γ : LftCtx} {τ τ' : Value} {T : String} {n : Nat} {τs τs' υs υs' : List Value}
      (he : τ = .cons T n τs υs) (he' : τ' = .cons T n τs' υs')
      (hlenτ : τs.length = τs'.length) (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
      (hlenυ : υs.length = υs'.length)
      (h : ∀ k (hk : k < υs.length), Value.EndLifetimes D Γ υs[k] υs'[k]),
      (∀ k (hk : k < υs.length), motive Γ υs[k] υs'[k] (h k hk)) →
      motive Γ τ τ' (.cons he he' hlenτ hc hlenυ h))
    (mutBorrowDead : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime}
      {τ_p τ_c τ'_p τ'_c : Value} (he : τ = .mutBorrow α τ_p τ_c)
      (he' : τ' = .mutBorrow none τ'_p τ'_c) (hd : LftDead Γ α)
      (hp : Value.EndLifetimes D Γ τ_p τ'_p) (hc : Value.EndLifetimes D Γ τ_c τ'_c),
      motive Γ τ_p τ'_p hp → motive Γ τ_c τ'_c hc →
      motive Γ τ τ' (.mutBorrowDead he he' hd hp hc))
    (mutBorrowLive : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime}
      {τ_p τ_c τ'_p τ'_c : Value} (he : τ = .mutBorrow α τ_p τ_c)
      (he' : τ' = .mutBorrow α τ'_p τ'_c) (hl : LftLiveNonempty Γ α)
      (hp : Value.EndLifetimes D Γ τ_p τ'_p) (hc : Value.EndLifetimes D Γ τ_c τ'_c),
      motive Γ τ_p τ'_p hp → motive Γ τ_c τ'_c hc →
      motive Γ τ τ' (.mutBorrowLive he he' hl hp hc))
    (shrBorrowDead : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime} {τ₀ τ'₀ : Value}
      (he : τ = .shrBorrow α τ₀) (he' : τ' = .shrBorrow none τ'₀) (hd : LftDead Γ α)
      (h : Value.EndLifetimes D Γ τ₀ τ'₀),
      motive Γ τ₀ τ'₀ h → motive Γ τ τ' (.shrBorrowDead he he' hd h))
    (shrBorrowLive : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime} {τ₀ τ'₀ : Value}
      (he : τ = .shrBorrow α τ₀) (he' : τ' = .shrBorrow α τ'₀) (hl : LftLiveNonempty Γ α)
      (h : Value.EndLifetimes D Γ τ₀ τ'₀),
      motive Γ τ₀ τ'₀ h → motive Γ τ τ' (.shrBorrowLive he he' hl h))
    (mutLoanDead : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime} {τ₀ τ'₀ : Value}
      (he : τ = .mutLoan α τ₀) (he' : τ' = .mutLoan none τ'₀) (hd : LftDead Γ α)
      (h : Value.EndLifetimes D Γ τ₀ τ'₀),
      motive Γ τ₀ τ'₀ h → motive Γ τ τ' (.mutLoanDead he he' hd h))
    (mutLoanLive : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime} {τ₀ τ'₀ : Value}
      (he : τ = .mutLoan α τ₀) (he' : τ' = .mutLoan α τ'₀) (hl : LftLiveNonempty Γ α)
      (h : Value.EndLifetimes D Γ τ₀ τ'₀),
      motive Γ τ₀ τ'₀ h → motive Γ τ τ' (.mutLoanLive he he' hl h))
    (shrLoanDead : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime} {τ₀ τ'₀ : Value}
      (he : τ = .shrLoan α τ₀) (he' : τ' = .shrLoan none τ'₀) (hd : LftDead Γ α)
      (h : Value.EndLifetimes D Γ τ₀ τ'₀),
      motive Γ τ₀ τ'₀ h → motive Γ τ τ' (.shrLoanDead he he' hd h))
    (shrLoanLive : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime} {τ₀ τ'₀ : Value}
      (he : τ = .shrLoan α τ₀) (he' : τ' = .shrLoan α τ'₀) (hl : LftLiveNonempty Γ α)
      (h : Value.EndLifetimes D Γ τ₀ τ'₀),
      motive Γ τ₀ τ'₀ h → motive Γ τ τ' (.shrLoanLive he he' hl h))
    (resBorrow : ∀ {Γ : LftCtx} {τ τ' τ_p τ'_p τ_f τ'_f : Value} {α α' β β' : Option Lifetime}
      (he : τ = .resBorrow α τ_p β τ_f) (he' : τ' = .resBorrow α' τ'_p β' τ'_f)
      (hα : α' = Γ.endLft α) (hβ : β' = Γ.endLft β)
      (hp : Value.EndLifetimes D Γ τ_p τ'_p) (hf : Value.EndLifetimes D Γ τ_f τ'_f),
      motive Γ τ_p τ'_p hp → motive Γ τ_f τ'_f hf →
      motive Γ τ τ' (.resBorrow he he' hα hβ hp hf))
    (resLoan : ∀ {Γ : LftCtx} {τ τ' τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
      {α α' β β' : Option Lifetime}
      (he : τ = .resLoan α τ_p τ_c β τ_f) (he' : τ' = .resLoan α' τ'_p τ'_c β' τ'_f)
      (hα : α' = Γ.endLft α) (hβ : β' = Γ.endLft β)
      (hp : Value.EndLifetimes D Γ τ_p τ'_p) (hc : Value.EndLifetimes D Γ τ_c τ'_c)
      (hf : Value.EndLifetimes D Γ τ_f τ'_f),
      motive Γ τ_p τ'_p hp → motive Γ τ_c τ'_c hc → motive Γ τ_f τ'_f hf →
      motive Γ τ τ' (.resLoan he he' hα hβ hp hc hf))
    (box : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Value} (he : τ = .box τ₀) (he' : τ' = .box τ'₀)
      (h : Value.EndLifetimes D Γ τ₀ τ'₀),
      motive Γ τ₀ τ'₀ h → motive Γ τ τ' (.box he he' h))
    (bot : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Value} (he : τ = .bot τ₀) (he' : τ' = .bot τ'₀)
      (hc : Compat D τ₀ τ'₀), motive Γ τ τ' (.bot he he' hc))
    (fnPtr : ∀ {Γ Γ' : LftCtx} {τ τ' τ₀ τ'₀ τ''₀ : Value} {n : Nat}
      {C C' : List LftVarConstraint} {τs τs' τs'' : List Value} {βs : List Lifetime}
      (he : τ = .fnPtr n C τs τ₀) (he' : τ' = .fnPtr n C' τs' τ'₀)
      (hfr : Fresh n βs (Γ.lifetimes ∪ τ.lifetimes)) (hΓ' : Γ' = Γ.addLives βs)
      (hlen : τs.length = τs''.length) (hlen' : τs.length = τs'.length)
      (hτs : ∀ k (hk : k < τs.length),
        Value.EndLifetimes D Γ' (τs[k].openBody (βs.map some)) τs''[k])
      (hτs' : ∀ k (hk : k < τs.length), τs'[k] = τs''[k].closeBody βs)
      (hτ : Value.EndLifetimes D Γ' (τ₀.openBody (βs.map some)) τ''₀)
      (hτ' : τ'₀ = τ''₀.closeBody βs)
      (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C))
      (hC' : C' = LftOptConstraint.closeBody βs
        (endConstraints Γ' (LftVarConstraint.openFree (βs.map some) C))),
      (∀ k (hk : k < τs.length), motive Γ' _ _ (hτs k hk)) →
      motive Γ' _ _ hτ →
      motive Γ τ τ' (.fnPtrOld he he' hfr hΓ' hlen hlen' hτs hτs' hτ hτ' hC hC'))
    (symbolic : ∀ {Γ : LftCtx} {τ τ' : Value} {s : SymbolId} {τ_lit : Literal.Ty}
      (he : τ = .symbolic s τ_lit) (he' : τ' = .symbolic s τ_lit),
      motive Γ τ τ' (.symbolic he he'))
    (ifThenElse : ∀ {Γ : LftCtx} {τ τ' τ₀ τ₁ τ'₀ τ'₁ : Value} {s : SymbolId}
      (he : τ = .ifThenElse s τ₀ τ₁) (he' : τ' = .ifThenElse s τ'₀ τ'₁)
      (h₀ : Value.EndLifetimes D Γ τ₀ τ'₀) (h₁ : Value.EndLifetimes D Γ τ₁ τ'₁),
      motive Γ τ₀ τ'₀ h₀ → motive Γ τ₁ τ'₁ h₁ →
      motive Γ τ τ' (.ifThenElse he he' h₀ h₁))
    {Γ : LftCtx} {τ τ' : Value} (h : Value.EndLifetimes D Γ τ τ') : motive Γ τ τ' h := by
  induction h using Value.EndLifetimes.rec with
  | lit he he' => exact lit he he'
  | var he he' => exact var he he'
  | box he he' h ih => exact box he he' h ih
  | mutBorrowDead he he' hd hp hc ihp ihc => exact mutBorrowDead he he' hd hp hc ihp ihc
  | mutBorrowLive he he' hl hp hc ihp ihc => exact mutBorrowLive he he' hl hp hc ihp ihc
  | shrBorrowDead he he' hd h ih => exact shrBorrowDead he he' hd h ih
  | shrBorrowLive he he' hl h ih => exact shrBorrowLive he he' hl h ih
  | resBorrow he he' hα hβ hp hf ihp ihf => exact resBorrow he he' hα hβ hp hf ihp ihf
  | mutLoanDead he he' hd h ih => exact mutLoanDead he he' hd h ih
  | mutLoanLive he he' hl h ih => exact mutLoanLive he he' hl h ih
  | shrLoanDead he he' hd h ih => exact shrLoanDead he he' hd h ih
  | shrLoanLive he he' hl h ih => exact shrLoanLive he he' hl h ih
  | resLoan he he' hα hβ hp hc hf ihp ihc ihf => exact resLoan he he' hα hβ hp hc hf ihp ihc ihf
  | bot he he' hc => exact bot he he' hc
  | fnPtr he he' hfr hΓ' hlen hlen' hτs hτs' hτ hτ' hCo hC' ihs ih =>
      obtain ⟨hC, hfree⟩ := LftVarConstraint.openFree_of_openBody_eq hCo
      subst he
      exact fnPtr rfl he' hfr hΓ' (hlen.trans hlen') hlen hτs hτs' hτ hτ' hC (hfree ▸ hC') ihs ih
  | tuple he he' hlen h ih => exact tuple he he' hlen h ih
  | adt he he' hlenα hα hlen h ih => exact adt he he' hlenα hα hlen h ih
  | cons he he' hlenτ hc hlenυ h ih => exact cons he he' hlenτ hc hlenυ h ih
  | symbolic he he' => exact symbolic he he'
  | ifThenElse he he' h₀ h₁ ih₀ ih₁ => exact ifThenElse he he' h₀ h₁ ih₀ ih₁

/-- Case analysis on `Value.EndLifetimes` with its former rules. -/
@[cases_eliminator]
theorem Value.EndLifetimes.legacyCases
    {motive : (Γ : LftCtx) → (τ τ' : Value) → Value.EndLifetimes D Γ τ τ' → Prop}
    (lit : ∀ {Γ : LftCtx} {τ τ' : Value} {l : Literal.Ty} (he : τ = .lit l) (he' : τ' = .lit l),
      motive Γ τ τ' (.lit he he'))
    (var : ∀ {Γ : LftCtx} {τ τ' : Value} {name : String} (he : τ = .var name)
      (he' : τ' = .var name), motive Γ τ τ' (.var he he'))
    (tuple : ∀ {Γ : LftCtx} {τ τ' : Value} {τs τs' : List Value} (he : τ = .tuple τs)
      (he' : τ' = .tuple τs') (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length), Value.EndLifetimes D Γ τs[i] τs'[i]),
      motive Γ τ τ' (.tuple he he' hlen h))
    (adt : ∀ {Γ : LftCtx} {τ τ' : Value} {T : String} {αs αs' : List (Option Lifetime)}
      {τs τs' : List Value} (he : τ = .adt T (αs.map LftVar.ofOpt) τs)
      (he' : τ' = .adt T (αs'.map LftVar.ofOpt) τs') (hlenα : αs.length = αs'.length)
      (hα : ∀ i (hi : i < αs.length), αs'[i] = Γ.endLft αs[i])
      (hlen : τs.length = τs'.length)
      (h : ∀ j (hj : j < τs.length), Value.EndLifetimes D Γ τs[j] τs'[j]),
      motive Γ τ τ' (.adt he he' hlenα hα hlen h))
    (cons : ∀ {Γ : LftCtx} {τ τ' : Value} {T : String} {n : Nat} {τs τs' υs υs' : List Value}
      (he : τ = .cons T n τs υs) (he' : τ' = .cons T n τs' υs')
      (hlenτ : τs.length = τs'.length) (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
      (hlenυ : υs.length = υs'.length)
      (h : ∀ k (hk : k < υs.length), Value.EndLifetimes D Γ υs[k] υs'[k]),
      motive Γ τ τ' (.cons he he' hlenτ hc hlenυ h))
    (mutBorrowDead : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime}
      {τ_p τ_c τ'_p τ'_c : Value} (he : τ = .mutBorrow α τ_p τ_c)
      (he' : τ' = .mutBorrow none τ'_p τ'_c) (hd : LftDead Γ α)
      (hp : Value.EndLifetimes D Γ τ_p τ'_p) (hc : Value.EndLifetimes D Γ τ_c τ'_c),
      motive Γ τ τ' (.mutBorrowDead he he' hd hp hc))
    (mutBorrowLive : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime}
      {τ_p τ_c τ'_p τ'_c : Value} (he : τ = .mutBorrow α τ_p τ_c)
      (he' : τ' = .mutBorrow α τ'_p τ'_c) (hl : LftLiveNonempty Γ α)
      (hp : Value.EndLifetimes D Γ τ_p τ'_p) (hc : Value.EndLifetimes D Γ τ_c τ'_c),
      motive Γ τ τ' (.mutBorrowLive he he' hl hp hc))
    (shrBorrowDead : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime} {τ₀ τ'₀ : Value}
      (he : τ = .shrBorrow α τ₀) (he' : τ' = .shrBorrow none τ'₀) (hd : LftDead Γ α)
      (h : Value.EndLifetimes D Γ τ₀ τ'₀), motive Γ τ τ' (.shrBorrowDead he he' hd h))
    (shrBorrowLive : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime} {τ₀ τ'₀ : Value}
      (he : τ = .shrBorrow α τ₀) (he' : τ' = .shrBorrow α τ'₀) (hl : LftLiveNonempty Γ α)
      (h : Value.EndLifetimes D Γ τ₀ τ'₀), motive Γ τ τ' (.shrBorrowLive he he' hl h))
    (mutLoanDead : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime} {τ₀ τ'₀ : Value}
      (he : τ = .mutLoan α τ₀) (he' : τ' = .mutLoan none τ'₀) (hd : LftDead Γ α)
      (h : Value.EndLifetimes D Γ τ₀ τ'₀), motive Γ τ τ' (.mutLoanDead he he' hd h))
    (mutLoanLive : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime} {τ₀ τ'₀ : Value}
      (he : τ = .mutLoan α τ₀) (he' : τ' = .mutLoan α τ'₀) (hl : LftLiveNonempty Γ α)
      (h : Value.EndLifetimes D Γ τ₀ τ'₀), motive Γ τ τ' (.mutLoanLive he he' hl h))
    (shrLoanDead : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime} {τ₀ τ'₀ : Value}
      (he : τ = .shrLoan α τ₀) (he' : τ' = .shrLoan none τ'₀) (hd : LftDead Γ α)
      (h : Value.EndLifetimes D Γ τ₀ τ'₀), motive Γ τ τ' (.shrLoanDead he he' hd h))
    (shrLoanLive : ∀ {Γ : LftCtx} {τ τ' : Value} {α : Option Lifetime} {τ₀ τ'₀ : Value}
      (he : τ = .shrLoan α τ₀) (he' : τ' = .shrLoan α τ'₀) (hl : LftLiveNonempty Γ α)
      (h : Value.EndLifetimes D Γ τ₀ τ'₀), motive Γ τ τ' (.shrLoanLive he he' hl h))
    (resBorrow : ∀ {Γ : LftCtx} {τ τ' τ_p τ'_p τ_f τ'_f : Value} {α α' β β' : Option Lifetime}
      (he : τ = .resBorrow α τ_p β τ_f) (he' : τ' = .resBorrow α' τ'_p β' τ'_f)
      (hα : α' = Γ.endLft α) (hβ : β' = Γ.endLft β)
      (hp : Value.EndLifetimes D Γ τ_p τ'_p) (hf : Value.EndLifetimes D Γ τ_f τ'_f),
      motive Γ τ τ' (.resBorrow he he' hα hβ hp hf))
    (resLoan : ∀ {Γ : LftCtx} {τ τ' τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
      {α α' β β' : Option Lifetime}
      (he : τ = .resLoan α τ_p τ_c β τ_f) (he' : τ' = .resLoan α' τ'_p τ'_c β' τ'_f)
      (hα : α' = Γ.endLft α) (hβ : β' = Γ.endLft β)
      (hp : Value.EndLifetimes D Γ τ_p τ'_p) (hc : Value.EndLifetimes D Γ τ_c τ'_c)
      (hf : Value.EndLifetimes D Γ τ_f τ'_f),
      motive Γ τ τ' (.resLoan he he' hα hβ hp hc hf))
    (box : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Value} (he : τ = .box τ₀) (he' : τ' = .box τ'₀)
      (h : Value.EndLifetimes D Γ τ₀ τ'₀), motive Γ τ τ' (.box he he' h))
    (bot : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Value} (he : τ = .bot τ₀) (he' : τ' = .bot τ'₀)
      (hc : Compat D τ₀ τ'₀), motive Γ τ τ' (.bot he he' hc))
    (fnPtr : ∀ {Γ Γ' : LftCtx} {τ τ' τ₀ τ'₀ τ''₀ : Value} {n : Nat}
      {C C' : List LftVarConstraint} {τs τs' τs'' : List Value} {βs : List Lifetime}
      (he : τ = .fnPtr n C τs τ₀) (he' : τ' = .fnPtr n C' τs' τ'₀)
      (hfr : Fresh n βs (Γ.lifetimes ∪ τ.lifetimes)) (hΓ' : Γ' = Γ.addLives βs)
      (hlen : τs.length = τs''.length) (hlen' : τs.length = τs'.length)
      (hτs : ∀ k (hk : k < τs.length),
        Value.EndLifetimes D Γ' (τs[k].openBody (βs.map some)) τs''[k])
      (hτs' : ∀ k (hk : k < τs.length), τs'[k] = τs''[k].closeBody βs)
      (hτ : Value.EndLifetimes D Γ' (τ₀.openBody (βs.map some)) τ''₀)
      (hτ' : τ'₀ = τ''₀.closeBody βs)
      (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C))
      (hC' : C' = LftOptConstraint.closeBody βs
        (endConstraints Γ' (LftVarConstraint.openFree (βs.map some) C))),
      motive Γ τ τ' (.fnPtrOld he he' hfr hΓ' hlen hlen' hτs hτs' hτ hτ' hC hC'))
    (symbolic : ∀ {Γ : LftCtx} {τ τ' : Value} {s : SymbolId} {τ_lit : Literal.Ty}
      (he : τ = .symbolic s τ_lit) (he' : τ' = .symbolic s τ_lit),
      motive Γ τ τ' (.symbolic he he'))
    (ifThenElse : ∀ {Γ : LftCtx} {τ τ' τ₀ τ₁ τ'₀ τ'₁ : Value} {s : SymbolId}
      (he : τ = .ifThenElse s τ₀ τ₁) (he' : τ' = .ifThenElse s τ'₀ τ'₁)
      (h₀ : Value.EndLifetimes D Γ τ₀ τ'₀) (h₁ : Value.EndLifetimes D Γ τ₁ τ'₁),
      motive Γ τ τ' (.ifThenElse he he' h₀ h₁))
    {Γ : LftCtx} {τ τ' : Value} (h : Value.EndLifetimes D Γ τ τ') : motive Γ τ τ' h := by
  induction h using Value.EndLifetimes.legacyRec with
  | lit he he' => exact lit he he'
  | var he he' => exact var he he'
  | tuple he he' hlen h => exact tuple he he' hlen h
  | adt he he' hlenα hα hlen h => exact adt he he' hlenα hα hlen h
  | cons he he' hlenτ hc hlenυ h => exact cons he he' hlenτ hc hlenυ h
  | mutBorrowDead he he' hd hp hc => exact mutBorrowDead he he' hd hp hc
  | mutBorrowLive he he' hl hp hc => exact mutBorrowLive he he' hl hp hc
  | shrBorrowDead he he' hd h => exact shrBorrowDead he he' hd h
  | shrBorrowLive he he' hl h => exact shrBorrowLive he he' hl h
  | mutLoanDead he he' hd h => exact mutLoanDead he he' hd h
  | mutLoanLive he he' hl h => exact mutLoanLive he he' hl h
  | shrLoanDead he he' hd h => exact shrLoanDead he he' hd h
  | shrLoanLive he he' hl h => exact shrLoanLive he he' hl h
  | resBorrow he he' hα hβ hp hf => exact resBorrow he he' hα hβ hp hf
  | resLoan he he' hα hβ hp hc hf => exact resLoan he he' hα hβ hp hc hf
  | box he he' h => exact box he he' h
  | bot he he' hc => exact bot he he' hc
  | fnPtr he he' hfr hΓ' hlen hlen' hτs hτs' hτ hτ' hC hC' =>
      exact fnPtr he he' hfr hΓ' hlen hlen' hτs hτs' hτ hτ' hC hC'
  | symbolic he he' => exact symbolic he he'
  | ifThenElse he he' h₀ h₁ => exact ifThenElse he he' h₀ h₁

end BorrowCheck.BC

end
