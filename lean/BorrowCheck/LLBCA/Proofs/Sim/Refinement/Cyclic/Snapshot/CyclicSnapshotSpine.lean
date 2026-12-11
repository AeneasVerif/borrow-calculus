module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshot
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SpineFixed

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # The cyclic snapshot is spine-fixed

Producer obligation of `DirectRefine.cyclic`'s premise `Value.SpineFixed` at the snapshot
(fix F-A′, `reports/bc3-atk-cycrepr.md` §4; ported from the kernel-checked scratch
`AtkCycFixScratch`). -/

/-- **The cyclic snapshot at `hidden = false` is spine-fixed** (`reports/bc3-atk-cycrepr.md` §4,
    producer obligation of `DirectRefine.cyclic` at the snapshot): below a cyclic, pinned or cyclic
    reserved node the snapshot recurses at `hidden = true`, which the inert pair does not inspect;
    the headers of activated reserved nodes and ADT values are kept at `hidden = false`. -/
theorem Value.cyclicSnapshot_spineFixed (bases : SnapTable) : ∀ (A : BC.LftSet) (v : Value),
    Value.SpineFixed v (v.cyclicSnapshot bases false A)
  | A, .box c => by
      simpa only [Value.cyclicSnapshot] using
        Value.SpineFixed.box (Value.cyclicSnapshot_spineFixed bases A c)
  | A, .mutBorrow _ _ _ _ _ c => by
      simpa only [Value.cyclicSnapshot] using
        Value.SpineFixed.mutBorrow (Value.cyclicSnapshot_spineFixed bases _ c)
  | A, .fakeMutLoan _ c => by
      simpa only [Value.cyclicSnapshot] using
        Value.SpineFixed.fakeMutLoan (Value.cyclicSnapshot_spineFixed bases A c)
  | A, .shrLoan _ _ _ c => by
      simpa only [Value.cyclicSnapshot] using
        Value.SpineFixed.shrLoan (Value.cyclicSnapshot_spineFixed bases _ c)
  | A, .resLoan _ _ _ _ _ c _ _ _ _ _ => by
      simpa only [Value.cyclicSnapshot] using
        Value.SpineFixed.resLoan (Value.cyclicSnapshot_spineFixed bases _ c)
  | A, .activatedResLoan _ _ _ _ _ c => by
      simpa only [Value.cyclicSnapshot, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using
        Value.SpineFixed.activatedResLoan (Value.cyclicSnapshot_spineFixed bases A c)
  | A, .activatedResBorrow _ _ _ _ c => by
      simpa only [Value.cyclicSnapshot, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using
        Value.SpineFixed.activatedResBorrow (Value.cyclicSnapshot_spineFixed bases A c)
  | A, .ifThenElse _ _ c _ _ => by
      simpa only [Value.cyclicSnapshot] using
        Value.SpineFixed.ifThenElse (Value.cyclicSnapshot_spineFixed bases A c)
  | A, .tuple cs => by
      simp only [Value.cyclicSnapshot]
      refine .tuple (Values.cyclicSnapshot_length bases false A cs).symm (fun i h₁ _ => ?_)
      rw [Values.cyclicSnapshot_get bases false A cs i h₁]
      have := List.sizeOf_lt_of_mem (List.getElem_mem h₁)
      exact Value.cyclicSnapshot_spineFixed bases A cs[i]
  | A, .adt T n c h τs cs ηs ζ φ => by
      simp only [Value.cyclicSnapshot, Bool.false_and, Bool.or_false, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, SnapTable.realizeFields_of_not bases _ (.inr (.inl rfl))]
      refine .adt (Values.cyclicSnapshot_length bases false A cs).symm (fun i h₁ _ => ?_)
      rw [Values.cyclicSnapshot_get bases false A cs i h₁]
      have := List.sizeOf_lt_of_mem (List.getElem_mem h₁)
      exact Value.cyclicSnapshot_spineFixed bases A cs[i]
  | A, .variants T n τs cs V => by
      simp only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte]
      refine .variants (Values.cyclicSnapshot_length bases false A cs).symm (fun i h₁ _ => ?_)
      rw [Values.cyclicSnapshot_get bases false A cs i h₁]
      have := List.sizeOf_lt_of_mem (List.getElem_mem h₁)
      exact Value.cyclicSnapshot_spineFixed bases A cs[i]
  | A, .mutLoan .. => by simpa only [Value.cyclicSnapshot] using Value.SpineFixed.refl _
  | A, .lit .. => by simpa only [Value.cyclicSnapshot] using Value.SpineFixed.refl _
  | A, .fnPtr .. => by simpa only [Value.cyclicSnapshot] using Value.SpineFixed.refl _
  | A, .deadMutBorrow .. => .inert (fun e h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h)
      (fun e h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.cyclicSnapshot, Value.FoldedSpineAlong] at h)
      (fun _ => by simp [Value.LoanHeadSF, Value.cyclicSnapshot])
      (fun _ => by simp [Value.SoftHeadSF, Value.cyclicSnapshot])
      (fun _ => by simp [Value.RbHeadSF_m402A, Value.cyclicSnapshot])
  | A, .deadShrBorrow .. => .inert (fun e h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h)
      (fun e h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.cyclicSnapshot, Value.FoldedSpineAlong] at h)
      (fun _ => by simp [Value.LoanHeadSF, Value.cyclicSnapshot])
      (fun _ => by simp [Value.SoftHeadSF, Value.cyclicSnapshot])
      (fun _ => by simp [Value.RbHeadSF_m402A, Value.cyclicSnapshot])
  | A, .shrBorrow .. => by
      simpa only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte] using
        Value.SpineFixed.refl _
  | A, .resBorrow .. => by
      simpa only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte] using
        Value.SpineFixed.refl _
  | A, .cyclicResBorrow .. => by
      simpa only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte] using
        Value.SpineFixed.refl _
  | A, .var _ c => .inert (fun e h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h)
      (fun e h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.cyclicSnapshot, Value.FoldedSpineAlong] at h)
      (fun _ => by simp [Value.LoanHeadSF, Value.cyclicSnapshot])
      (fun _ => by simp [Value.SoftHeadSF, Value.cyclicSnapshot])
      (fun _ => by simp [Value.RbHeadSF_m402A, Value.cyclicSnapshot])
  | A, .cyclicMutBorrow .. => .inert (fun e h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h)
      (fun e h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.cyclicSnapshot, Value.FoldedSpineAlong] at h)
      (fun _ => by simp [Value.LoanHeadSF, Value.cyclicSnapshot])
      (fun _ => by simp [Value.SoftHeadSF, Value.cyclicSnapshot])
      (fun _ => by simp [Value.RbHeadSF_m402A, Value.cyclicSnapshot])
  | A, .pinnedMutBorrow .. => .inert (fun e h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h)
      (fun e h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.cyclicSnapshot, Value.FoldedSpineAlong] at h)
      (fun _ => by simp [Value.LoanHeadSF, Value.cyclicSnapshot])
      (fun _ => by simp [Value.SoftHeadSF, Value.cyclicSnapshot])
      (fun _ => by simp [Value.RbHeadSF_m402A, Value.cyclicSnapshot])
  | A, .cyclicResLoan .. => .inert (fun e h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h)
      (fun e h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.cyclicSnapshot, Value.FoldedSpineAlong] at h)
      (fun _ => by simp [Value.LoanHeadSF, Value.cyclicSnapshot])
      (fun _ => by simp [Value.SoftHeadSF, Value.cyclicSnapshot])
      (fun _ => by simp [Value.RbHeadSF_m402A, Value.cyclicSnapshot])
  | A, .cyclicMutLoan .. => .inert (fun e h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h)
      (fun e h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.cyclicSnapshot, Value.FoldedSpineAlong] at h)
      (fun _ => by simp [Value.LoanHeadSF, Value.cyclicSnapshot])
      (fun _ => by simp [Value.SoftHeadSF, Value.cyclicSnapshot])
      (fun _ => by simp [Value.RbHeadSF_m402A, Value.cyclicSnapshot])
  | A, .bot .. => .inert (fun e h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h)
      (fun e h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.cyclicSnapshot, Value.FoldedSpineAlong] at h)
      (fun _ => by simp [Value.LoanHeadSF, Value.cyclicSnapshot])
      (fun _ => by simp [Value.SoftHeadSF, Value.cyclicSnapshot])
      (fun _ => by simp [Value.RbHeadSF_m402A, Value.cyclicSnapshot])
  | A, .virtualMutLoan α₀ α c τ_f τs => .inert
      (fun e h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at h)
      (fun e h => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.cyclicSnapshot, Value.FoldedSpineAlong] at h)
      (fun _ => by simp [Value.LoanHeadSF, Value.cyclicSnapshot])
      (fun _ => by simp [Value.SoftHeadSF, Value.cyclicSnapshot])
      (fun _ => by simp [Value.RbHeadSF_m402A, Value.cyclicSnapshot])
termination_by _ v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals omega

end BorrowCheck.LLBCA

end
