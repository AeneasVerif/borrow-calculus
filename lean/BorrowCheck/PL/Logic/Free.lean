module

public import BorrowCheck.PL.Logic.Assign

@[expose] public section

namespace BorrowCheck.PL.Logic

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF]

/-- Free: from the state interpretation and `P`, obtain the pointer at the place and the
    cell of the block it points to; `Q` is what is left. -/
theorem wp_free {D : BC.DeclCtx} {p : BC.Place} {P Q : IProp GF}
    {Φ : BC.Result → IProp GF}
    (h : ∀ S, ⊢@{IProp GF} stateInterp D S -∗ P ={⊤}=∗
      ∃ (id_block : BlockId) (τ : BC.Ty) (π : Path) (v : Value),
        ⌜Place D S p (.ptr ⟨id_block, []⟩ τ) π⌝ ∗ stateInterp D S ∗
        pointsTo .heap ⟨id_block, []⟩ v ∗ Q) :
    P ∗ (Q -∗ Φ .unit) ⊢@{IProp GF} wp D (.free p) Φ := by
  unfold wp
  iintro ⟨HP, HΦ⟩
  iapply wp_lift rfl
  iintro %S HS
  imod h S $$ HS HP with ⟨%b, %τ, %π, %v, %hpl, HS, Hpt, HQ⟩
  icases +keep pointsTo_read $$ HS Hpt with %hread
  icases +keep pointsTo_heap_unbound rfl $$ HS Hpt with %hunb
  imod (pointsTo_free (D := D) (k := CellKind.heap) hunb (by decide)) $$ HS Hpt with HS
  have hl : S.heap.lookup b = some (.value v) := by
    obtain ⟨hπ, hl, hr⟩ := hread
    cases hπ
    cases hr with
    | empty _ hw => subst hw; exact hl
    | _ => simp_all
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, .free hpl hl hunb⟩
  · iintro !> %c' %S' %hstep -
    cases hstep with
    | free hpl' hl' hunb' =>
      obtain ⟨hv, -⟩ := hpl.deterministic hpl'
      cases hv
      imodintro
      iframe HS
      iapply wp_final
      simp only [finalPost]
      iapply HΦ $$ HQ



/-- Free at a tracked block, its token handed over: from the state interpretation and `P`, obtain the pointer at the place and the
    cell of the block it points to; `Q` is what is left. -/
theorem wp_free_tracked {D : BC.DeclCtx} {p : BC.Place} {P Q : IProp GF}
    {Φ : BC.Result → IProp GF}
    (h : ∀ S, ⊢@{IProp GF} stateInterp D S -∗ P ={⊤}=∗
      ∃ (id_block : BlockId) (τ : BC.Ty) (π : Path) (v : Value),
        ⌜Place D S p (.ptr ⟨id_block, []⟩ τ) π⌝ ∗ stateInterp D S ∗
        pointsTo .tracked ⟨id_block, []⟩ v ∗ allocTok id_block ∗ Q) :
    P ∗ (Q -∗ Φ .unit) ⊢@{IProp GF} wp D (.free p) Φ := by
  unfold wp
  iintro ⟨HP, HΦ⟩
  iapply wp_lift rfl
  iintro %S HS
  imod h S $$ HS HP with ⟨%b, %τ, %π, %v, %hpl, HS, Hpt, Htk, HQ⟩
  icases +keep pointsTo_read $$ HS Hpt with %hread
  icases +keep allocTok_unbound $$ HS Htk with %hunb
  imod pointsTo_free_tracked $$ HS Hpt Htk with HS
  have hl : S.heap.lookup b = some (.value v) := by
    obtain ⟨hπ, hl, hr⟩ := hread
    cases hπ
    cases hr with
    | empty _ hw => subst hw; exact hl
    | _ => simp_all
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, .free hpl hl hunb⟩
  · iintro !> %c' %S' %hstep -
    cases hstep with
    | free hpl' hl' hunb' =>
      obtain ⟨hv, -⟩ := hpl.deterministic hpl'
      cases hv
      imodintro
      iframe HS
      iapply wp_final
      simp only [finalPost]
      iapply HΦ $$ HQ


end

end BorrowCheck.PL.Logic

end
