module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SnapshotSource
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Stage7Env
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport

/-!
# The existentials of an unanchored fold are reached by no anchor pair (R0″ item 1)

`Env.existentialRegion_not_bad` assumes that no anchor pair ends at the existential `η`. This
follows from the first conjunct of `hidden_wf` alone (`Env.HiddenWf`: `hidden(Ω)` has no
duplicates): `hidden(Ω)` is the concatenation of the hidden lists of all folds of `Ω`
(`Env.hidden_eq_folds`), and an anchor pair `(ζ, η)` comes from a fold anchored at `ζ` listing `η`
(`Env.mem_anchors`). An unanchored fold listing `η` is a different fold, and both list `η`.
No new conjunct is needed. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- **No anchor pair ends at an existential of an unanchored fold** (`hidden_wf`, Nodup). -/
theorem Env.unanchored_no_anchor {Γ : LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {ηs : List Lifetime} (hf : (ηs, none) ∈ Ω.folds) {η : Lifetime} (hη : η ∈ ηs) :
    ∀ z, (z, η) ∉ Ω.anchors := by
  intro z hz
  obtain ⟨ηs', hf', hη'⟩ := Env.mem_anchors.mp hz
  have hnd := hhw.1
  rw [Env.hidden_eq_folds, List.nodup_flatMap] at hnd
  have hne : (ηs, (none : Option Lifetime)) ≠ (ηs', some z) := by simp
  have : Std.Symm (Function.onFun List.Disjoint fun x : List Lifetime × Option Lifetime => x.1) :=
    ⟨fun _ _ h => List.Disjoint.symm h⟩
  have hdis := hnd.2.forall hf hf' hne
  exact hdis hη hη'

/-- A folded value read in `Ω` is one of its folds. -/
theorem EnvRead.mem_folds {Ω : Env} {π : Path} {T : String} {n : Nat} {cons : Bool}
    {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (h : EnvRead Ω π (.adt T n cons hdr τs vs ηs ζ φ)) :
    (ηs, ζ) ∈ Ω.folds := by
  cases h with
  | base hl hr =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hl
      exact List.mem_flatMap.mpr ⟨_, hmem, hr.folds_subset _ (by simp [Value.folds])⟩

/-- **`existentialRegion_not_bad` for a fold read in `Ω`**: its anchor-freedom premise
    discharged by `hidden_wf`, the chain premise by the target not being
    `InsideFoldedHidingChain` below the fold. -/
theorem Env.existentialRegion_not_bad_of_fold {Γ : LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {π π_f : Path} {α₀ a : Lifetime} {e : PathElem} {S : PathElems} {Tau : String} {n : Nat}
    {αs : Option AdtHeader} {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime}
    {φ : Bool} (hpos : π_f.pos = π.pos) (hprojs : π.projs = π_f.projs ++ e :: S)
    (hK : EnvRead Ω π_f (.adt Tau n false αs τs υs ηs none φ))
    (hnot : ¬ Ω.InsideFoldedHidingChain π α₀) {η : Lifetime} (hη : η ∈ ηs)
    (hα₀_up : ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe (Env.hctx Γ Ω) (some c.longer) (some α₀))
    (haα : BC.LftLe (Env.hctx Γ Ω) (some a) (some α₀)) {x : Option Lifetime}
    (hx : BC.LftLe (Env.hctx Γ Ω) x (some η)) :
    ¬ BC.NormBad (Env.hctx Γ Ω) a x :=
  Env.existentialRegion_not_bad hhw (hK.hidden_subset η (by simp [Value.hidden, hη]))
    (Env.unanchored_no_anchor hhw hK.mem_folds hη) hα₀_up haα
    (Env.existential_not_chain hpos hprojs hK hnot hη) hx

end BorrowCheck.LLBCA

end
