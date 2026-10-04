module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans

/-!
Persistence of `Value.GuardsKnown` (every physical conditional's selected
branch is recorded by the symbol facts) along LLBCα subtyping. Every
conditional of a subtyping target is either carried over from the source with
the same guard (`Subtype-IfThenElse`) or introduced by `IfThenElse-Known-Intro`,
whose guard premise records exactly the selected branch.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Value.GuardsKnown.child {S : SymbolFacts} {v c : Value} {e : PathElem}
    (h : Value.GuardsKnown S v) (hc : v.childAt e = some c) : Value.GuardsKnown S c := by
  intro π s b v' τ hr
  exact h (Read.cons_iff.mpr ⟨c, hc, hr⟩)

theorem Value.GuardsKnown.read {S : SymbolFacts} {v w : Value} {π : PathElems}
    (h : Value.GuardsKnown S v) (hr : Read v π w) : Value.GuardsKnown S w :=
  fun hr' => h (hr.append hr')

theorem Value.GuardsKnown.head {S : SymbolFacts} {s : SymbolId} {b : Bool} {v : Value}
    {τ : BC.Value} (h : Value.GuardsKnown S (.ifThenElse s b v τ)) : S.guard s = some b :=
  h (.base rfl rfl)

theorem Value.GuardsKnown.intro {S : SymbolFacts} {v : Value}
    (hhead : ∀ {s b w τ}, v = .ifThenElse s b w τ → S.guard s = some b)
    (hch : ∀ {e c}, v.childAt e = some c → Value.GuardsKnown S c) :
    Value.GuardsKnown S v := by
  intro π s b v' τ hr
  cases π with
  | nil => exact hhead (hr.det (.base rfl rfl)).symm
  | cons e P =>
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      exact hch hc hr'

theorem Value.GuardsKnown.of_child {S : SymbolFacts} {w x : Value}
    (hne : ∀ {s b u τ}, w ≠ .ifThenElse s b u τ)
    (hch : ∀ {e c}, w.childAt e = some c → x = c) (hx : Value.GuardsKnown S x) :
    Value.GuardsKnown S w :=
  Value.GuardsKnown.intro (fun h => absurd h hne) (fun hc => (hch hc) ▸ hx)

theorem Value.GuardsKnown.leaf {S : SymbolFacts} {w : Value}
    (hne : ∀ {s b u τ}, w ≠ .ifThenElse s b u τ)
    (hch : ∀ {e c}, w.childAt e = some c → False) : Value.GuardsKnown S w :=
  Value.GuardsKnown.intro (fun h => absurd h hne) (fun hc => (hch hc).elim)

theorem Value.GuardsKnown.ifThenElse {S : SymbolFacts} {s : SymbolId} {b : Bool}
    {v : Value} {τ : BC.Value} (hg : S.guard s = some b) (hv : Value.GuardsKnown S v) :
    Value.GuardsKnown S (.ifThenElse s b v τ) := by
  refine Value.GuardsKnown.intro (fun h => ?_) (fun {e c} hc => ?_)
  · injection h with hs hb
    subst hs
    subst hb
    exact hg
  · cases e with
    | ifThenElse =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hv
    | deref | loan | bot | var | cycle | field _ => simp [Value.childAt] at hc

theorem Value.GuardsKnown.list {S : SymbolFacts} {w : Value} {vs : List Value}
    (hne : ∀ {s b u τ}, w ≠ .ifThenElse s b u τ)
    (hch : ∀ {e c}, w.childAt e = some c → ∃ i : Nat, vs[i]? = some c)
    (hvs : ∀ i (hi : i < vs.length), Value.GuardsKnown S vs[i]) :
    Value.GuardsKnown S w := by
  refine Value.GuardsKnown.intro (fun h => absurd h hne) (fun hc => ?_)
  obtain ⟨i, hi⟩ := hch hc
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hi
  exact heq ▸ hvs i hlt

local macro "gk_ne" : tactic => `(tactic| (intro s b u τ h; cases h))
local macro "gk_child" : tactic =>
  `(tactic| (intro e c hc; cases e with
    | deref | loan | bot | var | cycle | field _ | ifThenElse =>
        first
        | (simp [Value.childAt] at hc; done)
        | simpa [Value.childAt] using hc))
local macro "gk_leaf" : tactic =>
  `(tactic| (intro e c hc; cases e with
    | deref | loan | bot | var | cycle | field _ | ifThenElse =>
        simp [Value.childAt] at hc))

/-- Subtyping preserves the knownness of every physical conditional guard. -/
theorem Subtype.guardsKnown {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {S : SymbolFacts} {v v' : Value}
    (h : Subtype D Δ Γ Α Λ S v v') (hv : Value.GuardsKnown S v) :
    Value.GuardsKnown S v' := by
  revert hv
  apply Subtype.rec (t := h)
    (motive_1 := fun _ _ S v w _ => Value.GuardsKnown S v → Value.GuardsKnown S w)
    (motive_2 := fun _ _ _ _ => True)
  case refl => intros; subst_vars; assumption
  case transRule =>
    intro Α Λ S₀ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hsrc
    exact ih₁ (ih₀ hsrc)
  case literalValue | symbolicElim | symbolicSubtype | shrBorrow | mutLoan | cyclicMutLoan
      | resBorrow | cyclicResBorrow | botBotEmpty =>
    intros; subst_vars
    exact Value.GuardsKnown.leaf (by gk_ne) (by gk_leaf)
  case mutBorrow =>
    intros; subst_vars
    rename_i ih hsrc
    exact Value.GuardsKnown.of_child (by gk_ne) (by gk_child) (ih (hsrc.child (e := .deref) rfl))
  case deadMutBorrow =>
    intro Α Λ S₀ source target α β p p' c c' inner hs ht ha hp hc hsrc
    subst hs; subst ht
    cases inner with
    | none => exact Value.GuardsKnown.leaf (by gk_ne) (by gk_leaf)
    | some u => exact Value.GuardsKnown.of_child (by gk_ne) (by gk_child) (hsrc.child (e := .bot) rfl)
  case deadShrBorrow =>
    intro Α Λ S₀ source target α β τ τ' inner hs ht ha htau hsrc
    subst hs; subst ht
    cases inner with
    | none => exact Value.GuardsKnown.leaf (by gk_ne) (by gk_leaf)
    | some u => exact Value.GuardsKnown.of_child (by gk_ne) (by gk_child) (hsrc.child (e := .bot) rfl)
  case cyclicMutBorrow =>
    intros; subst_vars
    rename_i hsrc
    exact Value.GuardsKnown.of_child (by gk_ne) (by gk_child) (hsrc.child (e := .cycle) rfl)
  case cyclicResLoan =>
    intros; subst_vars
    rename_i hsrc
    exact Value.GuardsKnown.of_child (by gk_ne) (by gk_child) (hsrc.child (e := .loan) rfl)
  case virtualMutLoan | resLoan =>
    intros; subst_vars
    rename_i ih _ hsrc
    exact Value.GuardsKnown.of_child (by gk_ne) (by gk_child) (ih (hsrc.child (e := .loan) rfl))
  case fakeMutLoan | shrLoan | activatedResBorrow | activatedResLoan =>
    intros; subst_vars
    rename_i ih hsrc
    exact Value.GuardsKnown.of_child (by gk_ne) (by gk_child) (ih (hsrc.child (e := .loan) rfl))
  case fakeMutLoanDeadLeft | shrLoanDeadLeft | activatedResBorrowLeft
      | activatedResLoanLeft =>
    intros; subst_vars
    rename_i ih hsrc
    exact ih (hsrc.child (e := .loan) rfl)
  case activatedResBorrowRight | activatedResLoanRight | mutBorrowDeadRight
      | shrBorrowDeadRight =>
    intros; subst_vars
    rename_i hsrc
    exact Value.GuardsKnown.of_child (by gk_ne) (by gk_child) hsrc
  case virtualMutLoanDeadLeft =>
    intro Α Λ S₀ source target c a₀ α f ts vl hs hd hlen hfirst hlast hsubs htos ih hsrc
    subst hs
    have hchain : ∀ i (hi : i ≤ (f :: ts).length),
        Value.GuardsKnown S₀ (vl[i]'(by omega)) := by
      intro i hi'
      induction i with
      | zero => exact hfirst ▸ hsrc.child (e := .loan) rfl
      | succ i ih' => exact ih i (by omega) (ih' (by omega))
    subst hlast
    exact @hchain _ le_rfl
  case box =>
    intros; subst_vars
    rename_i ih hsrc
    exact Value.GuardsKnown.of_child (by gk_ne) (by gk_child) (ih (hsrc.child (e := .deref) rfl))
  case bot | virtualMutLoanRight =>
    intros; subst_vars
    rename_i ih _ hsrc
    exact Value.GuardsKnown.of_child (by gk_ne) (by gk_child) (ih hsrc)
  case shrLoanRight =>
    intro Α Λ S₀ source target inner inner' vis ℓ α hs ht hΛ hloans hvis hsub ih hsrc
    subst hs; subst ht
    exact Value.GuardsKnown.of_child (by gk_ne) (by gk_child) (ih hsrc)
  case fakeMutLoanRight =>
    intros; subst_vars
    rename_i ih hsrc
    exact Value.GuardsKnown.of_child (by gk_ne) (by gk_child) (ih hsrc)
  case botBotValue =>
    intros; subst_vars
    rename_i ih _ hsrc
    exact Value.GuardsKnown.of_child (by gk_ne) (by gk_child) (ih (hsrc.child (e := .bot) rfl))
  case tuple =>
    intros; subst_vars
    rename_i hlen hcomp ih hsrc
    refine Value.GuardsKnown.list (vs := _) (by gk_ne) (fun {e c} hc => ?_) (fun i hi =>
      ih i (hlen ▸ hi) (hsrc.child (e := .field i) (by simp [Value.childAt, hlen ▸ hi])))
    cases e with
    | field i => exact ⟨i, by simpa [Value.childAt] using hc⟩
    | deref | loan | bot | var | cycle | ifThenElse => simp [Value.childAt] at hc
  case adt =>
    intros; subst_vars
    rename_i hlen hfields hfold ih hsrc
    refine Value.GuardsKnown.list (vs := _) (by gk_ne) (fun {e c} hc => ?_) (fun i hi =>
      ih i (hlen ▸ hi) (hsrc.child (e := .field i) (by simp [Value.childAt, hlen ▸ hi])))
    cases e with
    | field i => exact ⟨i, by simpa [Value.childAt] using hc⟩
    | deref | loan | bot | var | cycle | ifThenElse => simp [Value.childAt] at hc
  case ifThenElse =>
    intros; subst_vars
    rename_i ih hsrc
    exact Value.GuardsKnown.ifThenElse hsrc.head (ih (hsrc.child (e := .ifThenElse) rfl))
  case ifThenElseElim | ifThenElseKnownElim =>
    intros; subst_vars
    rename_i ih hsrc
    exact ih (hsrc.child (e := .ifThenElse) rfl)
  case ifThenElseKnownIntro =>
    intros; subst_vars
    rename_i hg hsub hc hw hval ih hsrc
    exact Value.GuardsKnown.ifThenElse hg (ih hsrc)
  case lit | var | tuple | adt | mutBorrow | deadMutBorrow | shrBorrow | deadShrBorrow
  | mutLoan | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan
  | box | bot | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | ifThenElse => intros; trivial

end BorrowCheck.LLBCA

end
