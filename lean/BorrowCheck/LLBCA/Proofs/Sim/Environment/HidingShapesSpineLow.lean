module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitValue
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitHiddenWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Spines
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WriteLandingKit

@[expose] public section

/-! # Value-level reads, folded spines and folds across a node rewrite (low layer)

Proof-only. Round m203A moved these lemmas here, unchanged and under their names, from
`Reorg/FoldResFlip.lean` (`Read.head_cases_frf`), `Environment/HidingShapesReal.lean`
(`Value.FoldedSpineAlong.suffix_m68D`), `Environment/HidingShapesDescent.lean`
(`Value.FoldedSpineAlong.prefix_m73D`) and `Environment/HidingShapesKeepFks.lean`
(`Value.InsideFoldedHidingIn.nonext_m77B`, `Write.fold_fwd_strictPrefix_m77B`,
`Value.not_visibleAlong_ext_m77B`, `Value.not_visibleAlong_foldField_m77B`), so that the F‴ₕ
transport across a node rewrite (`Env.FksViewHidUnprot_m112D.rewrite_m119D`,
`HidingShapesRewriteLow.lean`) can be imported by `Reorg/RetargetOne.lean` and the fold-pass
files below `HidingShapesKeepHid119.lean` (plan round K3, `reports/bc3-wC-m193.md`).
-/

namespace BorrowCheck.LLBCA

/-- A read is the node itself or a read below one of its children. -/
theorem Read.head_cases_frf {x y : Value} {R : PathElems} (hr : Read x R y) :
    (R = [] ∧ y = x) ∨ ∃ (e : PathElem) (R' : PathElems) (c : Value),
      R = e :: R' ∧ x.childAt e = some c ∧ Read c R' y := by
  cases R with
  | nil => exact .inl ⟨rfl, Read.det hr (.base rfl rfl)⟩
  | cons e R' =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      exact .inr ⟨e, R', c, rfl, hc, hcr⟩

/-- The rest of a folded spine below a node read on it is a folded spine of that node. -/
theorem Value.FoldedSpineAlong.suffix_m68D : ∀ {A B : PathElems} {v u : Value},
    v.FoldedSpineAlong (A ++ B) → Read v A u → u.FoldedSpineAlong B
  | [], _, _, _, h, hr => by
      cases Read.det hr (.base rfl rfl)
      exact h
  | _ :: _, _, _, _, h, hr => by
      obtain ⟨-, c, hc, h'⟩ := Value.foldedSpineAlong_cons_iff.mp h
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      rw [hc] at hc'
      cases hc'
      exact Value.FoldedSpineAlong.suffix_m68D h' hr'

/-- Folded spines are prefix closed. -/
theorem Value.FoldedSpineAlong.prefix_m73D : ∀ {A B : PathElems} {v : Value},
    v.FoldedSpineAlong (A ++ B) → v.FoldedSpineAlong A
  | [], _, _, _ => trivial
  | _ :: _, _, _, h => by
      obtain ⟨hh, c, hc, h'⟩ := Value.foldedSpineAlong_cons_iff.mp h
      exact Value.foldedSpineAlong_cons_iff.mpr ⟨hh, c, hc, Value.FoldedSpineAlong.prefix_m73D h'⟩

section NodeRewrite

variable {root out N nt : Value} {π : PathElems}

/-- A fold above a position not extending the rewrite position is kept (any rewrite; the
    argument of `Value.InsideFoldedHidingIn.hiddenWrap_nonext`). -/
theorem Value.InsideFoldedHidingIn.nonext_m77B {α₀ : Lifetime} {ch : Finset Lifetime}
    (hW : Write root π nt out) (hr : Read root π N)
    {S : PathElems} (hS : ∀ T, S ≠ π ++ T) (h : root.InsideFoldedHidingIn α₀ ch S) :
    out.InsideFoldedHidingIn α₀ ch S := by
  obtain ⟨Q_f, e, S', T, n, αs, τs, υs, ηs, ζ, φ, rfl, hrf, hη⟩ := h
  have hQf : ∀ U, Q_f ≠ π ++ U := fun U hU => hS (U ++ e :: S') (by rw [hU]; simp)
  obtain ⟨r', hr', hrel⟩ := hW.read_fwd_nonext hr hQf hrf
  rcases hrel with rfl | ⟨T', hQ, hw, -⟩
  · exact ⟨Q_f, e, S', T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr', hη⟩
  · cases T' with
    | nil => exact absurd (by simpa using hQ.symm) (hQf [])
    | cons e₀ S₀ =>
        obtain ⟨vs', rfl⟩ := Write.adt_fwd hw (by simp)
        exact ⟨Q_f, e, S', T, n, αs, τs, vs', ηs, ζ, φ, rfl, hr', hη⟩

/-- A fold read at a strict prefix of the rewrite position is kept, same metadata. -/
theorem Write.fold_fwd_strictPrefix_m77B (hW : Write root π nt out) (hr : Read root π N)
    {Q_f : PathElems} (hQf : ∀ U, Q_f ≠ π ++ U) {T : String} {n : Nat} {αs : Option AdtHeader}
    {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrf : Read root Q_f (.adt T n false αs τs υs ηs ζ φ)) :
    ∃ υs', Read out Q_f (.adt T n false αs τs υs' ηs ζ φ) := by
  obtain ⟨r', hr', hrel⟩ := hW.read_fwd_nonext hr hQf hrf
  rcases hrel with rfl | ⟨T', hQ, hw, -⟩
  · exact ⟨υs, hr'⟩
  · cases T' with
    | nil => exact absurd (by simpa using hQ.symm) (hQf [])
    | cons e₀ S₀ =>
        obtain ⟨vs', rfl⟩ := Write.adt_fwd hw (by simp)
        exact ⟨vs', hr'⟩

/-- Below an invisible position nothing is visible. -/
theorem Value.not_visibleAlong_ext_m77B (hr : Read root π N) (hnv : ¬ root.VisibleAlong π)
    (T : PathElems) : ¬ root.VisibleAlong (π ++ T) :=
  fun hv => hnv ((Read.visibleAlong_append hr T).mp hv).1

end NodeRewrite

/-- A position inside a field of a folded value is not visible. -/
theorem Value.not_visibleAlong_foldField_m77B {root : Value} {Q P : PathElems} {T : String}
    {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ)) :
    ¬ root.VisibleAlong (Q ++ .field k :: P) := by
  intro hv
  have h2 := ((Read.visibleAlong_append hrK (.field k :: P)).mp hv).2
  simp [Value.VisibleAlong] at h2

end BorrowCheck.LLBCA

end
