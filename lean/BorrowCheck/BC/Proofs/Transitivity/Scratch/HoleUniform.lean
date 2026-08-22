/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleUniform —
  **a scratch measurement, not part of the construction.**

  ⚠⚠ **`Scratch/GlobalCoverage.lean` IS ABSENT FROM THIS CLONE** — the re-sync
  did not land here (see `reports/report-hole67.md` §1).  So `Gen.IsCmp` is
  **restated** below rather than imported.  ⚠ It is a verbatim copy of
  `GlobalCoverage.lean:301-306` as read from `bc-snap-cov`; if that definition
  has since changed, this file is measuring the wrong thing and must be rebased.

  ## What this file establishes

  **HOLE 6 (`cmp_view_agree`) is TRUE, and its content is a CONSTRUCTOR CLASH,
  not an inversion.**  `Gen.IsCmp` is a seven-way disjunction over the seven
  uniform-walk views.  Six of those seven force the shared endpoint `m` to have a
  head constructor *other than* `.mutLoan`; the tail's `asMutLoan?` forces it to
  be `.mutLoan`.  So six disjuncts die on a constructor clash and the seventh
  **is** the goal.

  ⚠ That is why the seven-fold repetition is cheap rather than expensive: the
  only per-view content is *"this view pins this endpoint constructor"*, one line
  each (§1).  See the report for the judgement on abstracting fourteen
  statements into one.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import BorrowCheck.BC.Proofs.Transitivity

namespace BorrowCheck.BC
namespace HoleUniform

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a m b : Value}

/-- Verbatim restatement of `GlobalCoverage.Gen.IsCmp` (that file is absent from
    this clone).  **The element is a comparison** — readable by a *uniform-walk*
    view. -/
def IsCmp (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none) : Prop :=
  (g.asBoxB? hnr).isSome = true ∨ (g.asTupleB? hnr).isSome = true ∨
  g.asAdtHeader?.isSome = true ∨
  g.asMutLoanB?.isSome = true ∨ g.asShrLoanB?.isSome = true ∨
  g.asMutBorrowB?.isSome = true ∨ g.asShrBorrowB?.isSome = true

/-! ## §1 — the seven "this view pins this endpoint constructor" facts

Each is one `obtain` and one projection, index-free.  **This is the whole
per-view cost of HOLE 6**, and it is what makes the "other six are identical"
remark true rather than a concealment. -/

theorem box_right (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none)
    (h : (g.asBoxB? hnr).isSome = true) : ∃ τ', b = .box τ' := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨_, τ', _, ⟨hb⟩, _⟩ := w
  exact ⟨τ', hb⟩

theorem tuple_right (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none)
    (h : (g.asTupleB? hnr).isSome = true) : ∃ σs', b = .tuple σs' := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨_, σs', _, ⟨hb⟩, _⟩ := w
  exact ⟨σs', hb⟩

theorem mutLoanB_right (g : Gen D Δ Γ p a b)
    (h : g.asMutLoanB?.isSome = true) : ∃ β τ', b = .mutLoan β τ' := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨_, _, β, τ', _, ⟨hb⟩, _⟩ := w
  exact ⟨β, τ', hb⟩

theorem shrLoanB_right (g : Gen D Δ Γ p a b)
    (h : g.asShrLoanB?.isSome = true) : ∃ β τ', b = .shrLoan β τ' := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨_, _, β, τ', _, ⟨hb⟩, _⟩ := w
  exact ⟨β, τ', hb⟩

theorem mutBorrowB_right (g : Gen D Δ Γ p a b)
    (h : g.asMutBorrowB?.isSome = true) :
    ∃ β τ'_p τ'_c, b = .mutBorrow β τ'_p τ'_c := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨_, _, _, β, τ'_p, τ'_c, _, ⟨hb⟩, _⟩ := w
  exact ⟨β, τ'_p, τ'_c, hb⟩

theorem shrBorrowB_right (g : Gen D Δ Γ p a b)
    (h : g.asShrBorrowB?.isSome = true) : ∃ β τ_b, b = .shrBorrow β τ_b := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨_, _, β, τ_b, _, ⟨hb⟩, _⟩ := w
  exact ⟨β, τ_b, hb⟩

/-- The tail's chain view pins the SHARED endpoint `m`. -/
theorem chain_mutLoan_left (t : GenChain D Δ Γ p m b)
    (h : t.asMutLoan?.isSome = true) : ∃ α τ, m = .mutLoan α τ := by
  obtain ⟨v, _⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨α, τ, _, _, ⟨ha⟩, _⟩ := v
  exact ⟨α, τ, ha⟩

/-- ⚠ `asAdtHeader?` pins its endpoint only up to `Value.HasAdtArgs`, which is
    `v = .adt … ∨ ∃ n υs, v = .cons …` (`Step/Adt.lean:27`) — **not** a single
    constructor.  I checked this rather than assuming a `PLift`: if `HasAdtArgs`
    had admitted a `.mutLoan`, HOLE 6 would be **false**.  It does not, so both
    disjuncts still clash. -/
theorem adtHeader_right (g : Gen D Δ Γ p a b)
    (h : g.asAdtHeader?.isSome = true) :
    ∃ T αs' τs', b.HasAdtArgs T αs' τs' := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
  exact ⟨w.T, w.αs', w.τs', w.hb⟩

/-! ## §2 — ✅✅ HOLE 6, CLOSED

`cmp_view_agree`, with **exactly** the signature it carries in
`GlobalCoverage.lean:491-495` (modulo `IsCmp` being the local restatement). -/

/-- ✅✅ **HOLE 6 — adjacent comparisons agree on their view.**

    Six of `IsCmp`'s seven disjuncts pin the shared endpoint `m` to a head
    constructor other than `.mutLoan`; the tail's `asMutLoan?` pins it to
    `.mutLoan`.  Six constructor clashes, and the seventh disjunct **is** the
    goal.  No inversion, no well-formedness, no `GenChain.wellFormed_iff`. -/
theorem cmp_view_agree (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : g.isRefl? = none)
    (hg : IsCmp g hnr) (ht : t.asMutLoan?.isSome = true) :
    g.asMutLoanB?.isSome = true := by
  obtain ⟨α, τ, hm⟩ := chain_mutLoan_left t ht
  rcases hg with h | h | h | h | h | h | h
  · obtain ⟨_, hb⟩ := box_right g hnr h
    exact absurd (hb.symm.trans hm) (by simp)
  · obtain ⟨_, hb⟩ := tuple_right g hnr h
    exact absurd (hb.symm.trans hm) (by simp)
  · obtain ⟨T, αs', τs', hb⟩ := adtHeader_right g h
    rw [hm] at hb
    rcases hb with hb | ⟨n, υs, hb⟩ <;> exact absurd hb (by simp)
  · exact h
  · obtain ⟨_, _, hb⟩ := shrLoanB_right g h
    exact absurd (hb.symm.trans hm) (by simp)
  · obtain ⟨_, _, _, hb⟩ := mutBorrowB_right g h
    exact absurd (hb.symm.trans hm) (by simp)
  · obtain ⟨_, _, hb⟩ := shrBorrowB_right g h
    exact absurd (hb.symm.trans hm) (by simp)

end HoleUniform
end BorrowCheck.BC
