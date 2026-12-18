module

public import BorrowCheck.PL.Logic.Assign

public import BorrowCheck.BC.Proofs.PartialMap

@[expose] public section

namespace BorrowCheck.PL.Logic

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF]

/-- Switch: `P` gives the literal at the place, known to satisfy `Lv`, and is kept; the
    branch of every such literal runs from `P`. -/
theorem wp_switch {D : BC.DeclCtx} {p : BC.Place}
    {branches : BC.PartialMap BC.Literal.Val BC.Block} {fallback : Option BC.Block}
    {P : IProp GF} {Φ : BC.Result → IProp GF} {Lv : BC.Literal.Val → Prop}
    (hplace : ∀ S, ⊢@{IProp GF} stateInterp D S -∗ P ={⊤}=∗
      ⌜∃ lv π, Place D S p (.lit lv) π ∧ Lv lv⌝ ∗ stateInterp D S ∗ P)
    (hbranch : ∀ lv (h : lv ∈ branches), Lv lv → P ⊢@{IProp GF} wpB D branches[lv] Φ)
    (hother : ∀ lv b, Lv lv → lv ∉ branches → fallback = some b →
      P ⊢@{IProp GF} wpB D b Φ)
    (hcover : ∀ lv, Lv lv → lv ∈ branches ∨ fallback ≠ none) :
    P ⊢@{IProp GF} wp D (.switch p branches fallback) Φ := by
  unfold wp
  unfold wpB at hbranch hother
  iintro HP
  iapply wp_lift rfl
  iintro %S HS
  imod hplace S $$ HS HP with ⟨%hlv, HS, HP⟩
  obtain ⟨lv, π, hpl, hLv⟩ := hlv
  imodintro
  isplitr
  · ipureintro
    by_cases hmem : lv ∈ branches
    · exact ⟨_, .switchBranch hpl (dite_eq_left hmem)⟩
    · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp ((hcover lv hLv).resolve_left hmem)
      subst hb
      exact ⟨_, .switchFallback hpl hmem⟩
  · iintro !> %c' %S' %hstep -
    imodintro
    cases hstep with
    | switchBranch hpl' hb =>
      obtain ⟨hv, -⟩ := hpl.deterministic hpl'
      cases hv
      obtain ⟨hmem, rfl⟩ := BC.PartialMap.getElem?_eq_some_iff.mp hb
      iframe HS
      iapply hbranch lv hmem hLv $$ HP
    | switchFallback hpl' hnm =>
      obtain ⟨hv, -⟩ := hpl.deterministic hpl'
      cases hv
      iframe HS
      iapply hother lv _ hLv hnm rfl $$ HP

end

end BorrowCheck.PL.Logic

end
