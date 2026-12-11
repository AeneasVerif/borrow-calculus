/-
  BorrowCheck.BC.Proofs.StrongEndLegacy — the strong ending judgement with its
  former rules.

  The definition layer states StrongEnd-MutLoan-Dead and StrongEnd-SharedLoan-Dead
  without the equation premise `τ' = τ'₀`, and StrongEnd-FnPtr-Live with the
  coercion encoding `open(βs, C) = ↑C_o` of the opened constraints and chained
  lengths `|τs| = |τs'| = |τs''|`, as in the reference. The proofs were written
  against an earlier presentation. This module restates those rules as lemmas
  (`…Old`) and provides eliminators with the former rules
  (`Ty.StrongEndLifetimes.legacyRec`, `Ty.StrongEndLifetimes.legacyCases`,
  registered as the default `induction` and `cases` eliminators).
-/
module

public import BorrowCheck.BC.StrongReorganization
public import BorrowCheck.BC.Proofs.EndLifetimesLegacy
public import BorrowCheck.Tactics.RestrictRec

@[expose] public section

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

theorem Ty.StrongEndLifetimes.mutLoanDeadOld {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Ty}
    {α : Option Lifetime} (h0 : τ = .mutLoan α τ₀) (h1 : τ' = τ'₀) (h2 : LftDead Γ α)
    (h3 : Ty.StrongEndLifetimes D Δ Γ τ₀ τ'₀) : Ty.StrongEndLifetimes D Δ Γ τ τ' := by
  subst h1
  exact .mutLoanDead h0 h2 h3

theorem Ty.StrongEndLifetimes.shrLoanDeadOld {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Ty}
    {α : Option Lifetime} (h0 : τ = .shrLoan α τ₀) (h1 : τ' = τ'₀) (h2 : LftDead Γ α)
    (h3 : Ty.StrongEndLifetimes D Δ Γ τ₀ τ'₀) : Ty.StrongEndLifetimes D Δ Γ τ τ' := by
  subst h1
  exact .shrLoanDead h0 h2 h3

theorem Ty.StrongEndLifetimes.fnPtrLiveOld {Γ Γ' : LftCtx} {τ τ' τ₀ τ'₀ τ''₀ : Ty}
    {n : Nat} {C C' : List LftVarConstraint} {τs τs' τs'' : List Ty} {βs : List Lifetime}
    (h0 : τ = .fnPtr n C τs τ₀) (h1 : τ' = .fnPtr n C' τs' τ'₀)
    (h2 : ¬ (Ty.fnPtr n C τs τ₀).HasDeadBorrow D Γ)
    (h3 : Fresh n βs (Γ.lifetimes ∪ τ.lifetimes)) (h4 : Γ' = Γ.addLives βs)
    (hlen : τs.length = τs''.length) (hlen' : τs.length = τs'.length)
    (h7 : ∀ k (hk : k < τs.length),
      Ty.StrongEndLifetimes D Δ Γ' (τs[k].open (βs.map some)) τs''[k])
    (h8 : ∀ k (hk : k < τs.length), τs'[k] = τs''[k].close βs)
    (h9 : Ty.StrongEndLifetimes D Δ Γ' (τ₀.open (βs.map some)) τ''₀)
    (h10 : τ'₀ = τ''₀.close βs)
    (h11 : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C))
    (h12 : C' = LftOptConstraint.close βs
      (endConstraints Γ' (LftVarConstraint.openFree (βs.map some) C))) :
    Ty.StrongEndLifetimes D Δ Γ τ τ' := by
  subst h0
  exact .fnPtrLive rfl h1 h2 h3 h4 hlen' (hlen'.symm.trans hlen) h7 h8 h9 h10
    (LftVarConstraint.openBody_eq_map_openFree h11) h12

/-- The minor premise of `StrongEnd-Variants` in `Ty.StrongEndLifetimes.legacyRec`. -/
def Ty.StrongEndLifetimes.LegacyMinor.variants
    (motive : (Γ : LftCtx) → (τ τ' : Ty) → Ty.StrongEndLifetimes D Δ Γ τ τ' → Prop) : Prop :=
  ∀ {Γ : LftCtx} {τ τ' : Ty} {T : String} {τs τs' : List Ty}
    {V V' : List (Option (List Ty))} (he : τ = .variants T τs V)
    (he' : τ' = .variants T τs' V') (hlenτ : τs.length = τs'.length)
    (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) (hlenV : V.length = V'.length)
    (hnone : ∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none)
    (hlenυ : ∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
      υs.length = υs'.length)
    (h : ∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
      ∀ k (hk : k < υs.length) (hk' : k < υs'.length),
        Ty.StrongEndLifetimes D Δ Γ υs[k] υs'[k]),
    (∀ n υs υs' (hυs : Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs')
      k (hk : k < υs.length) (hk' : k < υs'.length),
      motive Γ υs[k] υs'[k] (h n υs υs' hυs k hk hk')) →
    motive Γ τ τ' (.variants he he' hlenτ hc hlenV hnone hlenυ h)

/-- The case `StrongEnd-Variants` of `Ty.StrongEndLifetimes.legacyCases`. -/
def Ty.StrongEndLifetimes.LegacyCase.variants
    (motive : (Γ : LftCtx) → (τ τ' : Ty) → Ty.StrongEndLifetimes D Δ Γ τ τ' → Prop) : Prop :=
  ∀ {Γ : LftCtx} {τ τ' : Ty} {T : String} {τs τs' : List Ty}
    {V V' : List (Option (List Ty))} (he : τ = .variants T τs V)
    (he' : τ' = .variants T τs' V') (hlenτ : τs.length = τs'.length)
    (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) (hlenV : V.length = V'.length)
    (hnone : ∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none)
    (hlenυ : ∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
      υs.length = υs'.length)
    (h : ∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
      ∀ k (hk : k < υs.length) (hk' : k < υs'.length),
        Ty.StrongEndLifetimes D Δ Γ υs[k] υs'[k]),
    motive Γ τ τ' (.variants he he' hlenτ hc hlenV hnone hlenυ h)

theorem Ty.StrongEndLifetimes.legacyRecRaw
    {motive : (Γ : LftCtx) → (τ τ' : Ty) → Ty.StrongEndLifetimes D Δ Γ τ τ' → Prop}
    (lit : ∀ {Γ : LftCtx} {τ τ' : Ty} {l : Literal.Ty} (h0 : τ = .lit l) (h1 : τ' = .lit l),
      motive Γ τ τ' (.lit h0 h1))
    (var : ∀ {Γ : LftCtx} {τ τ' : Ty} {name : String} (h0 : τ = .var name) (h1 : τ' = .var name),
      motive Γ τ τ' (.var h0 h1))
    (tuple : ∀ {Γ : LftCtx} {τ τ' : Ty} {τs τs' : List Ty} (h0 : τ = .tuple τs) (h1 : τ' = .tuple τs') (hlen : τs.length = τs'.length) (h3 : ∀ i (hi : i < τs.length), Ty.StrongEndLifetimes D Δ Γ τs[i] τs'[i]),
      (∀ i (hi : i < τs.length), motive Γ τs[i] τs'[i] (h3 i hi)) → motive Γ τ τ' (.tuple h0 h1 hlen h3))
    (box : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Ty} (h0 : τ = .box τ₀) (h1 : τ' = .box τ'₀) (h2 : Ty.StrongEndLifetimes D Δ Γ τ₀ τ'₀),
      motive Γ τ₀ τ'₀ h2 → motive Γ τ τ' (.box h0 h1 h2))
    (adtDead : ∀ {Γ : LftCtx} {τ τ' τ_b : Ty} {T : String} {αs : List (Option Lifetime)} {τs : List Ty} (h0 : τ = .adt T (αs.map LftVar.ofOpt) τs) (h1 : τ' = .bot τ_b) (h2 : (Ty.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ) (h3 : Compat D τ_b (.adt T (αs.map LftVar.ofOpt) τs)),
      motive Γ τ τ' (.adtDead h0 h1 h2 h3))
    (adt : ∀ {Γ : LftCtx} {τ τ' : Ty} {T : String} {αs : List (Option Lifetime)} {τs τs' : List Ty} (h0 : τ = .adt T (αs.map LftVar.ofOpt) τs) (h1 : τ' = .adt T (αs.map LftVar.ofOpt) τs') (h2 : ¬ (Ty.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ) (hlen : τs.length = τs'.length) (h4 : ∀ j (hj : j < τs.length), Ty.StrongEndLifetimes D Δ Γ τs[j] τs'[j]),
      (∀ j (hj : j < τs.length), motive Γ τs[j] τs'[j] (h4 j hj)) → motive Γ τ τ' (.adt h0 h1 h2 hlen h4))
    (cons : ∀ {Γ : LftCtx} {τ τ' : Ty} {T : String} {n : Nat} {τs τs' υs υs' : List Ty} (h0 : τ = .cons T n τs υs) (h1 : τ' = .cons T n τs' υs') (hlenτ : τs.length = τs'.length) (h3 : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) (hlenυ : υs.length = υs'.length) (h5 : ∀ k (hk : k < υs.length), Ty.StrongEndLifetimes D Δ Γ υs[k] υs'[k]),
      (∀ k (hk : k < υs.length), motive Γ υs[k] υs'[k] (h5 k hk)) → motive Γ τ τ' (.cons h0 h1 hlenτ h3 hlenυ h5))
    (mutBorrowDead : ∀ {Γ : LftCtx} {τ τ' τ_p τ_c τ_b : Ty} {α : Option Lifetime} (h0 : τ = .mutBorrow α τ_p τ_c) (h1 : τ' = .bot τ_b) (h2 : (Ty.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ) (h3 : Compat D τ_b (.mutBorrow α τ_p τ_c)),
      motive Γ τ τ' (.mutBorrowDead h0 h1 h2 h3))
    (mutBorrowLive : ∀ {Γ : LftCtx} {τ τ' τ_p τ_c τ'_p τ'_c : Ty} {α : Option Lifetime} (h0 : τ = .mutBorrow α τ_p τ_c) (h1 : τ' = .mutBorrow α τ'_p τ'_c) (h2 : ¬ (Ty.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ) (h3 : Ty.StrongEndLifetimes D Δ Γ τ_p τ'_p) (h4 : Ty.StrongEndLifetimes D Δ Γ τ_c τ'_c),
      motive Γ τ_p τ'_p h3 → motive Γ τ_c τ'_c h4 → motive Γ τ τ' (.mutBorrowLive h0 h1 h2 h3 h4))
    (shrBorrowDead : ∀ {Γ : LftCtx} {τ τ' τ₀ τ_b : Ty} {α : Option Lifetime} (h0 : τ = .shrBorrow α τ₀) (h1 : τ' = .bot τ_b) (h2 : (Ty.shrBorrow α τ₀).HasDeadBorrow D Γ) (h3 : Compat D τ_b (.shrBorrow α τ₀)),
      motive Γ τ τ' (.shrBorrowDead h0 h1 h2 h3))
    (shrBorrowLive : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Ty} {α : Option Lifetime} (h0 : τ = .shrBorrow α τ₀) (h1 : τ' = .shrBorrow α τ'₀) (h2 : ¬ (Ty.shrBorrow α τ₀).HasDeadBorrow D Γ) (h3 : Ty.StrongEndLifetimes D Δ Γ τ₀ τ'₀),
      motive Γ τ₀ τ'₀ h3 → motive Γ τ τ' (.shrBorrowLive h0 h1 h2 h3))
    (mutLoanDead : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Ty} {α : Option Lifetime} (h0 : τ = .mutLoan α τ₀) (h1 : τ' = τ'₀) (h2 : LftDead Γ α) (h3 : Ty.StrongEndLifetimes D Δ Γ τ₀ τ'₀),
      motive Γ τ₀ τ'₀ h3 → motive Γ τ τ' (.mutLoanDeadOld h0 h1 h2 h3))
    (mutLoanLive : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Ty} {α : Option Lifetime} (h0 : τ = .mutLoan α τ₀) (h1 : τ' = .mutLoan α τ'₀) (h2 : LftLiveOpt Γ α) (h3 : Ty.StrongEndLifetimes D Δ Γ τ₀ τ'₀),
      motive Γ τ₀ τ'₀ h3 → motive Γ τ τ' (.mutLoanLive h0 h1 h2 h3))
    (shrLoanDead : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Ty} {α : Option Lifetime} (h0 : τ = .shrLoan α τ₀) (h1 : τ' = τ'₀) (h2 : LftDead Γ α) (h3 : Ty.StrongEndLifetimes D Δ Γ τ₀ τ'₀),
      motive Γ τ₀ τ'₀ h3 → motive Γ τ τ' (.shrLoanDeadOld h0 h1 h2 h3))
    (shrLoanLive : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Ty} {α : Option Lifetime} (h0 : τ = .shrLoan α τ₀) (h1 : τ' = .shrLoan α τ'₀) (h2 : LftLiveOpt Γ α) (h3 : Ty.StrongEndLifetimes D Δ Γ τ₀ τ'₀),
      motive Γ τ₀ τ'₀ h3 → motive Γ τ τ' (.shrLoanLive h0 h1 h2 h3))
    (resBorrowActivate : ∀ {Γ : LftCtx} {τ τ' τ_p τ_f : Ty} {α β : Option Lifetime} (h0 : τ = .resBorrow α τ_p β τ_f) (h1 : LftDead Γ α) (h2 : Ty.StrongEndLifetimes D Δ Γ (.mutBorrow β τ_f τ_p) τ'),
      motive Γ (.mutBorrow β τ_f τ_p) τ' h2 → motive Γ τ τ' (.resBorrowActivate h0 h1 h2))
    (resBorrowDead : ∀ {Γ : LftCtx} {τ τ' τ_p τ_f τ_b : Ty} {α β : Option Lifetime} (h0 : τ = .resBorrow α τ_p β τ_f) (h1 : τ' = .bot τ_b) (h2 : LftLiveOpt Γ α) (h3 : (Ty.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ) (h4 : Compat D τ_b (.resBorrow α τ_p β τ_f)),
      motive Γ τ τ' (.resBorrowDead h0 h1 h2 h3 h4))
    (resBorrowLive : ∀ {Γ : LftCtx} {τ τ' τ_p τ'_p τ_f τ'_f : Ty} {α β : Option Lifetime} (h0 : τ = .resBorrow α τ_p β τ_f) (h1 : τ' = .resBorrow α τ'_p β τ'_f) (h2 : LftLiveOpt Γ α) (h3 : ¬ (Ty.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ) (h4 : Ty.StrongEndLifetimes D Δ Γ τ_p τ'_p) (h5 : Ty.StrongEndLifetimes D Δ Γ τ_f τ'_f),
      motive Γ τ_p τ'_p h4 → motive Γ τ_f τ'_f h5 → motive Γ τ τ' (.resBorrowLive h0 h1 h2 h3 h4 h5))
    (resLoanActivate : ∀ {Γ : LftCtx} {τ τ' τ_p τ_c τ_f : Ty} {α β : Option Lifetime} (h0 : τ = .resLoan α τ_p τ_c β τ_f) (h1 : LftDead Γ α) (h2 : Ty.StrongEndLifetimes D Δ Γ (.mutLoan β τ_f) τ'),
      motive Γ (.mutLoan β τ_f) τ' h2 → motive Γ τ τ' (.resLoanActivate h0 h1 h2))
    (resLoanLive : ∀ {Γ : LftCtx} {τ τ' τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty} {α β : Option Lifetime} (h0 : τ = .resLoan α τ_p τ_c β τ_f) (h1 : τ' = .resLoan α τ'_p τ'_c β τ'_f) (h2 : LftLiveOpt Γ α) (h3 : Ty.StrongEndLifetimes D Δ Γ τ_p τ'_p) (h4 : Ty.StrongEndLifetimes D Δ Γ τ_c τ'_c) (h5 : Ty.StrongEndLifetimes D Δ Γ τ_f τ'_f),
      motive Γ τ_p τ'_p h3 → motive Γ τ_c τ'_c h4 → motive Γ τ_f τ'_f h5 → motive Γ τ τ' (.resLoanLive h0 h1 h2 h3 h4 h5))
    (bot : ∀ {Γ : LftCtx} {τ τ' τ_b τ'_b : Ty} (h0 : τ = .bot τ_b) (h1 : τ' = .bot τ'_b) (h2 : Compat D τ_b τ'_b),
      motive Γ τ τ' (.bot h0 h1 h2))
    (fnPtrDead : ∀ {Γ : LftCtx} {τ τ' τ₀ τ_b : Ty} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} (h0 : τ = .fnPtr n C τs τ₀) (h1 : τ' = .bot τ_b) (h2 : (Ty.fnPtr n C τs τ₀).HasDeadBorrow D Γ) (h3 : Compat D τ_b (.fnPtr n C τs τ₀)),
      motive Γ τ τ' (.fnPtrDead h0 h1 h2 h3))
    (fnPtrLive : ∀ {Γ : LftCtx} {Γ' : LftCtx} {τ τ' τ₀ τ'₀ τ''₀ : Ty} {n : Nat} {C C' : List LftVarConstraint} {τs τs' τs'' : List Ty} {βs : List Lifetime} (h0 : τ = .fnPtr n C τs τ₀) (h1 : τ' = .fnPtr n C' τs' τ'₀) (h2 : ¬ (Ty.fnPtr n C τs τ₀).HasDeadBorrow D Γ) (h3 : Fresh n βs (Γ.lifetimes ∪ τ.lifetimes)) (h4 : Γ' = Γ.addLives βs) (hlen : τs.length = τs''.length) (hlen' : τs.length = τs'.length) (h7 : ∀ k (hk : k < τs.length), Ty.StrongEndLifetimes D Δ Γ' (τs[k].open (βs.map some)) τs''[k]) (h8 : ∀ k (hk : k < τs.length), τs'[k] = τs''[k].close βs) (h9 : Ty.StrongEndLifetimes D Δ Γ' (τ₀.open (βs.map some)) τ''₀) (h10 : τ'₀ = τ''₀.close βs) (h11 : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C)) (h12 : C' = LftOptConstraint.close βs (endConstraints Γ' (LftVarConstraint.openFree (βs.map some) C))),
      (∀ k (hk : k < τs.length), motive Γ' (τs[k].open (βs.map some)) τs''[k] (h7 k hk)) → motive Γ' (τ₀.open (βs.map some)) τ''₀ h9 → motive Γ τ τ' (.fnPtrLiveOld h0 h1 h2 h3 h4 hlen hlen' h7 h8 h9 h10 h11 h12))
    (symbolic : ∀ {Γ : LftCtx} {τ τ' : Ty} {s : SymbolicId} {τ_lit : Literal.Ty} (h0 : τ = .symbolic s τ_lit) (h1 : τ' = .symbolic s τ_lit),
      motive Γ τ τ' (.symbolic h0 h1))
    (ifThenElse : ∀ {Γ : LftCtx} {τ τ' τ₀ τ₁ τ'₀ τ'₁ : Ty} {s : SymbolicId} (h0 : τ = .ifThenElse s τ₀ τ₁) (h1 : τ' = .ifThenElse s τ'₀ τ'₁) (h2 : Ty.StrongEndLifetimes D Δ Γ τ₀ τ'₀) (h3 : Ty.StrongEndLifetimes D Δ Γ τ₁ τ'₁),
      motive Γ τ₀ τ'₀ h2 → motive Γ τ₁ τ'₁ h3 → motive Γ τ τ' (.ifThenElse h0 h1 h2 h3))
    (variants : Ty.StrongEndLifetimes.LegacyMinor.variants motive)
    {Γ : LftCtx} {τ τ' : Ty} (h : Ty.StrongEndLifetimes D Δ Γ τ τ') : motive Γ τ τ' h := by
  induction h using Ty.StrongEndLifetimes.rec with
  | lit h0 h1 => exact lit h0 h1
  | var h0 h1 => exact var h0 h1
  | tuple h0 h1 hlen h3 ih0 => exact tuple h0 h1 hlen h3 ih0
  | box h0 h1 h2 ih0 => exact box h0 h1 h2 ih0
  | adtDead h0 h1 h2 h3 => exact adtDead h0 h1 h2 h3
  | adt h0 h1 h2 hlen h4 ih0 => exact adt h0 h1 h2 hlen h4 ih0
  | cons h0 h1 hlenτ h3 hlenυ h5 ih0 => exact cons h0 h1 hlenτ h3 hlenυ h5 ih0
  | mutBorrowDead h0 h1 h2 h3 => exact mutBorrowDead h0 h1 h2 h3
  | mutBorrowLive h0 h1 h2 h3 h4 ih0 ih1 => exact mutBorrowLive h0 h1 h2 h3 h4 ih0 ih1
  | shrBorrowDead h0 h1 h2 h3 => exact shrBorrowDead h0 h1 h2 h3
  | shrBorrowLive h0 h1 h2 h3 ih0 => exact shrBorrowLive h0 h1 h2 h3 ih0
  | mutLoanDead he hd h ih => exact mutLoanDead he rfl hd h ih
  | mutLoanLive h0 h1 h2 h3 ih0 => exact mutLoanLive h0 h1 h2 h3 ih0
  | shrLoanDead he hd h ih => exact shrLoanDead he rfl hd h ih
  | shrLoanLive h0 h1 h2 h3 ih0 => exact shrLoanLive h0 h1 h2 h3 ih0
  | resBorrowActivate h0 h1 h2 ih0 => exact resBorrowActivate h0 h1 h2 ih0
  | resBorrowDead h0 h1 h2 h3 h4 => exact resBorrowDead h0 h1 h2 h3 h4
  | resBorrowLive h0 h1 h2 h3 h4 h5 ih0 ih1 => exact resBorrowLive h0 h1 h2 h3 h4 h5 ih0 ih1
  | resLoanActivate h0 h1 h2 ih0 => exact resLoanActivate h0 h1 h2 ih0
  | resLoanLive h0 h1 h2 h3 h4 h5 ih0 ih1 ih2 => exact resLoanLive h0 h1 h2 h3 h4 h5 ih0 ih1 ih2
  | bot h0 h1 h2 => exact bot h0 h1 h2
  | fnPtrDead h0 h1 h2 h3 => exact fnPtrDead h0 h1 h2 h3
  | fnPtrLive he he' hnd hfr hΓ' hlen hlen' hτs hτs' hτ hτ' hCo hC' ihs ih =>
      obtain ⟨hC, hfree⟩ := LftVarConstraint.openFree_of_openBody_eq hCo
      subst he
      exact fnPtrLive rfl he' hnd hfr hΓ' (hlen.trans hlen') hlen hτs hτs' hτ hτ' hC
        (hfree ▸ hC') ihs ih
  | symbolic h0 h1 => exact symbolic h0 h1
  | ifThenElse h0 h1 h2 h3 ih0 ih1 => exact ifThenElse h0 h1 h2 h3 ih0 ih1
  | variants he he' hlenτ hc hlenV hnone hlenυ h ih =>
      exact variants he he' hlenτ hc hlenV hnone hlenυ h ih

/- `Ty.StrongEndLifetimes`, eliminated with its former rules (`Ty.StrongEndLifetimes.legacyRecRaw`,
with its
   minor premises spelled out). -/
derive_unfolded Ty.StrongEndLifetimes.legacyRec from Ty.StrongEndLifetimes.legacyRecRaw
  unfolding [Ty.StrongEndLifetimes.LegacyMinor]

attribute [induction_eliminator] Ty.StrongEndLifetimes.legacyRec

theorem Ty.StrongEndLifetimes.legacyCasesRaw
    {motive : (Γ : LftCtx) → (τ τ' : Ty) → Ty.StrongEndLifetimes D Δ Γ τ τ' → Prop}
    (lit : ∀ {Γ : LftCtx} {τ τ' : Ty} {l : Literal.Ty} (h0 : τ = .lit l) (h1 : τ' = .lit l),
      motive Γ τ τ' (.lit h0 h1))
    (var : ∀ {Γ : LftCtx} {τ τ' : Ty} {name : String} (h0 : τ = .var name) (h1 : τ' = .var name),
      motive Γ τ τ' (.var h0 h1))
    (tuple : ∀ {Γ : LftCtx} {τ τ' : Ty} {τs τs' : List Ty} (h0 : τ = .tuple τs) (h1 : τ' = .tuple τs') (hlen : τs.length = τs'.length) (h3 : ∀ i (hi : i < τs.length), Ty.StrongEndLifetimes D Δ Γ τs[i] τs'[i]),
      motive Γ τ τ' (.tuple h0 h1 hlen h3))
    (box : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Ty} (h0 : τ = .box τ₀) (h1 : τ' = .box τ'₀) (h2 : Ty.StrongEndLifetimes D Δ Γ τ₀ τ'₀),
      motive Γ τ τ' (.box h0 h1 h2))
    (adtDead : ∀ {Γ : LftCtx} {τ τ' τ_b : Ty} {T : String} {αs : List (Option Lifetime)} {τs : List Ty} (h0 : τ = .adt T (αs.map LftVar.ofOpt) τs) (h1 : τ' = .bot τ_b) (h2 : (Ty.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ) (h3 : Compat D τ_b (.adt T (αs.map LftVar.ofOpt) τs)),
      motive Γ τ τ' (.adtDead h0 h1 h2 h3))
    (adt : ∀ {Γ : LftCtx} {τ τ' : Ty} {T : String} {αs : List (Option Lifetime)} {τs τs' : List Ty} (h0 : τ = .adt T (αs.map LftVar.ofOpt) τs) (h1 : τ' = .adt T (αs.map LftVar.ofOpt) τs') (h2 : ¬ (Ty.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ) (hlen : τs.length = τs'.length) (h4 : ∀ j (hj : j < τs.length), Ty.StrongEndLifetimes D Δ Γ τs[j] τs'[j]),
      motive Γ τ τ' (.adt h0 h1 h2 hlen h4))
    (cons : ∀ {Γ : LftCtx} {τ τ' : Ty} {T : String} {n : Nat} {τs τs' υs υs' : List Ty} (h0 : τ = .cons T n τs υs) (h1 : τ' = .cons T n τs' υs') (hlenτ : τs.length = τs'.length) (h3 : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) (hlenυ : υs.length = υs'.length) (h5 : ∀ k (hk : k < υs.length), Ty.StrongEndLifetimes D Δ Γ υs[k] υs'[k]),
      motive Γ τ τ' (.cons h0 h1 hlenτ h3 hlenυ h5))
    (mutBorrowDead : ∀ {Γ : LftCtx} {τ τ' τ_p τ_c τ_b : Ty} {α : Option Lifetime} (h0 : τ = .mutBorrow α τ_p τ_c) (h1 : τ' = .bot τ_b) (h2 : (Ty.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ) (h3 : Compat D τ_b (.mutBorrow α τ_p τ_c)),
      motive Γ τ τ' (.mutBorrowDead h0 h1 h2 h3))
    (mutBorrowLive : ∀ {Γ : LftCtx} {τ τ' τ_p τ_c τ'_p τ'_c : Ty} {α : Option Lifetime} (h0 : τ = .mutBorrow α τ_p τ_c) (h1 : τ' = .mutBorrow α τ'_p τ'_c) (h2 : ¬ (Ty.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ) (h3 : Ty.StrongEndLifetimes D Δ Γ τ_p τ'_p) (h4 : Ty.StrongEndLifetimes D Δ Γ τ_c τ'_c),
      motive Γ τ τ' (.mutBorrowLive h0 h1 h2 h3 h4))
    (shrBorrowDead : ∀ {Γ : LftCtx} {τ τ' τ₀ τ_b : Ty} {α : Option Lifetime} (h0 : τ = .shrBorrow α τ₀) (h1 : τ' = .bot τ_b) (h2 : (Ty.shrBorrow α τ₀).HasDeadBorrow D Γ) (h3 : Compat D τ_b (.shrBorrow α τ₀)),
      motive Γ τ τ' (.shrBorrowDead h0 h1 h2 h3))
    (shrBorrowLive : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Ty} {α : Option Lifetime} (h0 : τ = .shrBorrow α τ₀) (h1 : τ' = .shrBorrow α τ'₀) (h2 : ¬ (Ty.shrBorrow α τ₀).HasDeadBorrow D Γ) (h3 : Ty.StrongEndLifetimes D Δ Γ τ₀ τ'₀),
      motive Γ τ τ' (.shrBorrowLive h0 h1 h2 h3))
    (mutLoanDead : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Ty} {α : Option Lifetime} (h0 : τ = .mutLoan α τ₀) (h1 : τ' = τ'₀) (h2 : LftDead Γ α) (h3 : Ty.StrongEndLifetimes D Δ Γ τ₀ τ'₀),
      motive Γ τ τ' (.mutLoanDeadOld h0 h1 h2 h3))
    (mutLoanLive : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Ty} {α : Option Lifetime} (h0 : τ = .mutLoan α τ₀) (h1 : τ' = .mutLoan α τ'₀) (h2 : LftLiveOpt Γ α) (h3 : Ty.StrongEndLifetimes D Δ Γ τ₀ τ'₀),
      motive Γ τ τ' (.mutLoanLive h0 h1 h2 h3))
    (shrLoanDead : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Ty} {α : Option Lifetime} (h0 : τ = .shrLoan α τ₀) (h1 : τ' = τ'₀) (h2 : LftDead Γ α) (h3 : Ty.StrongEndLifetimes D Δ Γ τ₀ τ'₀),
      motive Γ τ τ' (.shrLoanDeadOld h0 h1 h2 h3))
    (shrLoanLive : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Ty} {α : Option Lifetime} (h0 : τ = .shrLoan α τ₀) (h1 : τ' = .shrLoan α τ'₀) (h2 : LftLiveOpt Γ α) (h3 : Ty.StrongEndLifetimes D Δ Γ τ₀ τ'₀),
      motive Γ τ τ' (.shrLoanLive h0 h1 h2 h3))
    (resBorrowActivate : ∀ {Γ : LftCtx} {τ τ' τ_p τ_f : Ty} {α β : Option Lifetime} (h0 : τ = .resBorrow α τ_p β τ_f) (h1 : LftDead Γ α) (h2 : Ty.StrongEndLifetimes D Δ Γ (.mutBorrow β τ_f τ_p) τ'),
      motive Γ τ τ' (.resBorrowActivate h0 h1 h2))
    (resBorrowDead : ∀ {Γ : LftCtx} {τ τ' τ_p τ_f τ_b : Ty} {α β : Option Lifetime} (h0 : τ = .resBorrow α τ_p β τ_f) (h1 : τ' = .bot τ_b) (h2 : LftLiveOpt Γ α) (h3 : (Ty.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ) (h4 : Compat D τ_b (.resBorrow α τ_p β τ_f)),
      motive Γ τ τ' (.resBorrowDead h0 h1 h2 h3 h4))
    (resBorrowLive : ∀ {Γ : LftCtx} {τ τ' τ_p τ'_p τ_f τ'_f : Ty} {α β : Option Lifetime} (h0 : τ = .resBorrow α τ_p β τ_f) (h1 : τ' = .resBorrow α τ'_p β τ'_f) (h2 : LftLiveOpt Γ α) (h3 : ¬ (Ty.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ) (h4 : Ty.StrongEndLifetimes D Δ Γ τ_p τ'_p) (h5 : Ty.StrongEndLifetimes D Δ Γ τ_f τ'_f),
      motive Γ τ τ' (.resBorrowLive h0 h1 h2 h3 h4 h5))
    (resLoanActivate : ∀ {Γ : LftCtx} {τ τ' τ_p τ_c τ_f : Ty} {α β : Option Lifetime} (h0 : τ = .resLoan α τ_p τ_c β τ_f) (h1 : LftDead Γ α) (h2 : Ty.StrongEndLifetimes D Δ Γ (.mutLoan β τ_f) τ'),
      motive Γ τ τ' (.resLoanActivate h0 h1 h2))
    (resLoanLive : ∀ {Γ : LftCtx} {τ τ' τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty} {α β : Option Lifetime} (h0 : τ = .resLoan α τ_p τ_c β τ_f) (h1 : τ' = .resLoan α τ'_p τ'_c β τ'_f) (h2 : LftLiveOpt Γ α) (h3 : Ty.StrongEndLifetimes D Δ Γ τ_p τ'_p) (h4 : Ty.StrongEndLifetimes D Δ Γ τ_c τ'_c) (h5 : Ty.StrongEndLifetimes D Δ Γ τ_f τ'_f),
      motive Γ τ τ' (.resLoanLive h0 h1 h2 h3 h4 h5))
    (bot : ∀ {Γ : LftCtx} {τ τ' τ_b τ'_b : Ty} (h0 : τ = .bot τ_b) (h1 : τ' = .bot τ'_b) (h2 : Compat D τ_b τ'_b),
      motive Γ τ τ' (.bot h0 h1 h2))
    (fnPtrDead : ∀ {Γ : LftCtx} {τ τ' τ₀ τ_b : Ty} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} (h0 : τ = .fnPtr n C τs τ₀) (h1 : τ' = .bot τ_b) (h2 : (Ty.fnPtr n C τs τ₀).HasDeadBorrow D Γ) (h3 : Compat D τ_b (.fnPtr n C τs τ₀)),
      motive Γ τ τ' (.fnPtrDead h0 h1 h2 h3))
    (fnPtrLive : ∀ {Γ : LftCtx} {Γ' : LftCtx} {τ τ' τ₀ τ'₀ τ''₀ : Ty} {n : Nat} {C C' : List LftVarConstraint} {τs τs' τs'' : List Ty} {βs : List Lifetime} (h0 : τ = .fnPtr n C τs τ₀) (h1 : τ' = .fnPtr n C' τs' τ'₀) (h2 : ¬ (Ty.fnPtr n C τs τ₀).HasDeadBorrow D Γ) (h3 : Fresh n βs (Γ.lifetimes ∪ τ.lifetimes)) (h4 : Γ' = Γ.addLives βs) (hlen : τs.length = τs''.length) (hlen' : τs.length = τs'.length) (h7 : ∀ k (hk : k < τs.length), Ty.StrongEndLifetimes D Δ Γ' (τs[k].open (βs.map some)) τs''[k]) (h8 : ∀ k (hk : k < τs.length), τs'[k] = τs''[k].close βs) (h9 : Ty.StrongEndLifetimes D Δ Γ' (τ₀.open (βs.map some)) τ''₀) (h10 : τ'₀ = τ''₀.close βs) (h11 : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C)) (h12 : C' = LftOptConstraint.close βs (endConstraints Γ' (LftVarConstraint.openFree (βs.map some) C))),
      motive Γ τ τ' (.fnPtrLiveOld h0 h1 h2 h3 h4 hlen hlen' h7 h8 h9 h10 h11 h12))
    (symbolic : ∀ {Γ : LftCtx} {τ τ' : Ty} {s : SymbolicId} {τ_lit : Literal.Ty} (h0 : τ = .symbolic s τ_lit) (h1 : τ' = .symbolic s τ_lit),
      motive Γ τ τ' (.symbolic h0 h1))
    (ifThenElse : ∀ {Γ : LftCtx} {τ τ' τ₀ τ₁ τ'₀ τ'₁ : Ty} {s : SymbolicId} (h0 : τ = .ifThenElse s τ₀ τ₁) (h1 : τ' = .ifThenElse s τ'₀ τ'₁) (h2 : Ty.StrongEndLifetimes D Δ Γ τ₀ τ'₀) (h3 : Ty.StrongEndLifetimes D Δ Γ τ₁ τ'₁),
      motive Γ τ τ' (.ifThenElse h0 h1 h2 h3))
    (variants : Ty.StrongEndLifetimes.LegacyCase.variants motive)
    {Γ : LftCtx} {τ τ' : Ty} (h : Ty.StrongEndLifetimes D Δ Γ τ τ') : motive Γ τ τ' h := by
  induction h using Ty.StrongEndLifetimes.legacyRec with
  | lit h0 h1 => exact lit h0 h1
  | var h0 h1 => exact var h0 h1
  | tuple h0 h1 hlen h3 => exact tuple h0 h1 hlen h3
  | box h0 h1 h2 => exact box h0 h1 h2
  | adtDead h0 h1 h2 h3 => exact adtDead h0 h1 h2 h3
  | adt h0 h1 h2 hlen h4 => exact adt h0 h1 h2 hlen h4
  | cons h0 h1 hlenτ h3 hlenυ h5 => exact cons h0 h1 hlenτ h3 hlenυ h5
  | mutBorrowDead h0 h1 h2 h3 => exact mutBorrowDead h0 h1 h2 h3
  | mutBorrowLive h0 h1 h2 h3 h4 => exact mutBorrowLive h0 h1 h2 h3 h4
  | shrBorrowDead h0 h1 h2 h3 => exact shrBorrowDead h0 h1 h2 h3
  | shrBorrowLive h0 h1 h2 h3 => exact shrBorrowLive h0 h1 h2 h3
  | mutLoanDead h0 h1 h2 h3 => exact mutLoanDead h0 h1 h2 h3
  | mutLoanLive h0 h1 h2 h3 => exact mutLoanLive h0 h1 h2 h3
  | shrLoanDead h0 h1 h2 h3 => exact shrLoanDead h0 h1 h2 h3
  | shrLoanLive h0 h1 h2 h3 => exact shrLoanLive h0 h1 h2 h3
  | resBorrowActivate h0 h1 h2 => exact resBorrowActivate h0 h1 h2
  | resBorrowDead h0 h1 h2 h3 h4 => exact resBorrowDead h0 h1 h2 h3 h4
  | resBorrowLive h0 h1 h2 h3 h4 h5 => exact resBorrowLive h0 h1 h2 h3 h4 h5
  | resLoanActivate h0 h1 h2 => exact resLoanActivate h0 h1 h2
  | resLoanLive h0 h1 h2 h3 h4 h5 => exact resLoanLive h0 h1 h2 h3 h4 h5
  | bot h0 h1 h2 => exact bot h0 h1 h2
  | fnPtrDead h0 h1 h2 h3 => exact fnPtrDead h0 h1 h2 h3
  | fnPtrLive h0 h1 h2 h3 h4 hlen hlen' h7 h8 h9 h10 h11 h12 => exact fnPtrLive h0 h1 h2 h3 h4 hlen hlen' h7 h8 h9 h10 h11 h12
  | symbolic h0 h1 => exact symbolic h0 h1
  | ifThenElse h0 h1 h2 h3 => exact ifThenElse h0 h1 h2 h3
  | variants he he' hlenτ hc hlenV hnone hlenυ h =>
      exact variants he he' hlenτ hc hlenV hnone hlenυ h

/- Case analysis on `Ty.StrongEndLifetimes` with its former rules
(`Ty.StrongEndLifetimes.legacyCasesRaw`,
   with its cases spelled out). -/
derive_unfolded Ty.StrongEndLifetimes.legacyCases from Ty.StrongEndLifetimes.legacyCasesRaw
  unfolding [Ty.StrongEndLifetimes.LegacyCase]

attribute [cases_eliminator] Ty.StrongEndLifetimes.legacyCases

end BorrowCheck.BC

end
