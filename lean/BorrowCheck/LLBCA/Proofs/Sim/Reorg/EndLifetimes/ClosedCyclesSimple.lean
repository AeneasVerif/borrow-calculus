module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.TransformGiveBack

@[expose] public section

/-!
# The simple-end run preserves closed cycles

Phase 4 of the extended `Reorg-EndLifetimes` schedule re-runs `Env.simpleEndRun`
after the cycle-dissolution phase, because a dissolve may write back a value
carrying a dead lifetime of `Alpha`. That trailing run must not undo phase 3's
achievement, `Env.ClosedCycles`.

It does not: every `DirectSimpleEnd` rule reads a value at `π`, drops one
`Option Lifetime` header field to `none`, and writes the result back at the very
same `π`. Such a write

* preserves `Value.childAt` at every path element, so every read elsewhere
  survives in both directions with the same value;
* turns a cyclic mutable loan only into a cyclic mutable loan with the *same*
  identifier (`ReorgEnd-CyclicMutableLoan`), and a cyclic mutable borrow only
  into a cyclic mutable borrow with the same identifier
  (`ReorgEnd-CyclicMutableBorrow-Keep`).

`Env.closedCycles_header_write` isolates exactly those three facts; the eight
rules then discharge them mechanically.
-/

namespace BorrowCheck.LLBCA

private theorem Path.append_nil (π : Path) :
    π ++ ([] : PathElems) = π := by
  obtain ⟨pos, projs⟩ := π
  show Path.mk pos (projs ++ []) = Path.mk pos projs
  rw [List.append_nil]

/-- A write whose old and new values have the same children transports a cyclic
    mutable borrow forward, keeping its identifier.

    Three positions are possible for the write path `π` relative to the borrow's
    path `π_b`: disjoint (the borrow is untouched), at or above `π_b` (the read
    goes through `old`, hence through `new`, unless it stops at `π_b` itself,
    which is the `hcmb` hypothesis), or strictly below `π_b` (the write lands in
    the borrow's retained value, and `Write.cyclicMutBorrow_target` shows the
    borrow header survives). -/
private theorem Env.cyclicMutBorrow_push
    {Ω Ω' : Env} {π π_b : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hchild : ∀ e : PathElem, old.childAt e = new.childAt e)
    (hcmb : ∀ {ℓ : LoanId} {β : Option Lifetime} {τ_p τ_c : BC.Value}
      {v : Value},
      old = .cyclicMutBorrow ℓ β τ_p τ_c v →
      ∃ (β' : Option Lifetime) (τ'_p τ'_c : BC.Value) (v' : Value),
        new = .cyclicMutBorrow ℓ β' τ'_p τ'_c v')
    {ℓ : LoanId} {β : Option Lifetime} {τ_p τ_c : BC.Value} {v_c : Value}
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ β τ_p τ_c v_c)) :
    ∃ (β' : Option Lifetime) (τ'_p τ'_c : BC.Value) (v'_c : Value),
      EnvRead Ω' π_b (.cyclicMutBorrow ℓ β' τ'_p τ'_c v'_c) := by
  obtain ⟨pos, P⟩ := π
  obtain ⟨pos_b, P_b⟩ := π_b
  by_cases hpos : pos = pos_b
  · subst hpos
    rcases Classical.em (P <+: P_b) with ⟨S, hS⟩ | hnot
    · subst hS
      obtain ⟨w, hw, hinner⟩ := EnvRead.split hborrow
      obtain rfl : w = old := EnvRead.det hw hread
      cases S with
      | nil =>
          obtain ⟨β', τ'_p, τ'_c, v'_c, hnew⟩ :=
            hcmb (Read.det hinner (Read.base rfl rfl)).symm
          refine ⟨β', τ'_p, τ'_c, v'_c, ?_⟩
          rw [← hnew]
          exact (EnvWrite.read_append hwrite).mpr (Read.base rfl rfl)
      | cons e S' =>
          obtain ⟨c, hc, hbelow⟩ := Read.cons_iff.mp hinner
          rw [hchild e] at hc
          exact ⟨β, τ_p, τ_c, v_c,
            (EnvWrite.read_append hwrite).mpr
              (Read.cons_iff.mpr ⟨c, hc, hbelow⟩)⟩
    · rcases Classical.em (P_b <+: P) with ⟨S, hS⟩ | hnot'
      · subst hS
        have hSne : S ≠ [] := by
          rintro rfl
          exact hnot (by simp)
        obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := EnvWrite.split hwrite
        obtain rfl : v₁ = Value.cyclicMutBorrow ℓ β τ_p τ_c v_c :=
          EnvRead.det hr₁ hborrow
        obtain ⟨R, v'_c, hSeq, hv₁', hwriteInner⟩ :=
          Write.cyclicMutBorrow_target hSne hw₁
        refine ⟨β, τ_p, τ_c, v'_c, ?_⟩
        rw [← hv₁']
        simpa using (EnvWrite.read_append hw₀).mpr (Read.base rfl rfl)
      · exact ⟨β, τ_p, τ_c, v_c,
          (EnvWrite.read_disjoint hwrite
            ⟨fun h => hnot h.2, fun h => hnot' h.2⟩).mpr hborrow⟩
  · exact ⟨β, τ_p, τ_c, v_c,
      (EnvWrite.read_disjoint hwrite
        ⟨fun h => hpos h.1, fun h => hpos h.1.symm⟩).mpr hborrow⟩

/-- A write that only rewrites a header field preserves `Env.ClosedCycles`. -/
private theorem Env.closedCycles_header_write
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hchild : ∀ e : PathElem, old.childAt e = new.childAt e)
    (hcml : ∀ {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      new = .cyclicMutLoan vis ℓ α τ_f τs →
      ∃ (vis' : Bool) (α' : Option Lifetime) (τ'_f : BC.Value)
        (τ's : List BC.Value),
        old = .cyclicMutLoan vis' ℓ α' τ'_f τ's)
    (hcmb : ∀ {ℓ : LoanId} {β : Option Lifetime} {τ_p τ_c : BC.Value}
      {v : Value},
      old = .cyclicMutBorrow ℓ β τ_p τ_c v →
      ∃ (β' : Option Lifetime) (τ'_p τ'_c : BC.Value) (v' : Value),
        new = .cyclicMutBorrow ℓ β' τ'_p τ'_c v')
    (hclosed : Ω.ClosedCycles) :
    Ω'.ClosedCycles := by
  intro π_l vis ℓ α τ_f τs hloan'
  have hback :
      ∃ (vis' : Bool) (α' : Option Lifetime) (τ'_f : BC.Value)
        (τ's : List BC.Value),
        EnvRead Ω π_l (.cyclicMutLoan vis' ℓ α' τ'_f τ's) := by
    rcases hwrite.read_cases hloan' with
      ⟨_, hsource⟩ | ⟨S, hπ, hnew⟩ | ⟨S, _, hSne, w, _, hwriteAnc⟩
    · exact ⟨vis, α, τ_f, τs, hsource⟩
    · subst hπ
      cases S with
      | nil =>
          obtain ⟨vis', α', τ'_f, τ's, hold⟩ :=
            hcml (Read.det hnew (Read.base rfl rfl)).symm
          rw [hold] at hread
          refine ⟨vis', α', τ'_f, τ's, ?_⟩
          rw [Path.append_nil]
          exact hread
      | cons e S' =>
          obtain ⟨c, hc, hbelow⟩ := Read.cons_iff.mp hnew
          rw [← hchild e] at hc
          exact ⟨vis, α, τ_f, τs,
            hread.append (Read.cons_iff.mpr ⟨c, hc, hbelow⟩)⟩
    · exact absurd hwriteAnc (fun h =>
        Write.cyclicMutLoan_not_ancestor hSne h)
  obtain ⟨vis', α', τ'_f, τ's, hloan⟩ := hback
  obtain ⟨π_b, β, τ_p, τ_c, v_c, hborrow, hprefix⟩ := hclosed hloan
  obtain ⟨β', τ'_p, τ'_c, v'_c, hborrow'⟩ :=
    Env.cyclicMutBorrow_push hread hwrite hchild hcmb hborrow
  exact ⟨π_b, β', τ'_p, τ'_c, v'_c, hborrow', hprefix⟩

/-- **W9a** — one simple-end step preserves `Env.ClosedCycles`. -/
private theorem DirectSimpleEnd.closedCycles {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (hclosed : Ω.ClosedCycles)
    (hstep : DirectSimpleEnd Γ Alpha Ω Ω') :
    Ω'.ClosedCycles := by
  cases hstep with
  | deadMutBorrow hread hmem hwrite =>
      rename_i π α τ_p τ_c inner
      refine Env.closedCycles_header_write hread hwrite ?_ ?_ ?_ hclosed
      · intro e
        cases inner with
        | none =>
            cases e with
            | deref => rfl
            | loan => rfl
            | bot => rfl
            | var => rfl
            | cycle => rfl
            | field i => rfl
        | some w =>
            cases e with
            | deref => rfl
            | loan => rfl
            | bot => rfl
            | var => rfl
            | cycle => rfl
            | field i => rfl
      · intro _ _ _ _ _ h
        simp at h
      · intro _ _ _ _ _ h
        simp at h
  | deadShrBorrow hread hmem hwrite =>
      rename_i π α τ inner
      refine Env.closedCycles_header_write hread hwrite ?_ ?_ ?_ hclosed
      · intro e
        cases inner with
        | none =>
            cases e with
            | deref => rfl
            | loan => rfl
            | bot => rfl
            | var => rfl
            | cycle => rfl
            | field i => rfl
        | some w =>
            cases e with
            | deref => rfl
            | loan => rfl
            | bot => rfl
            | var => rfl
            | cycle => rfl
            | field i => rfl
      · intro _ _ _ _ _ h
        simp at h
      · intro _ _ _ _ _ h
        simp at h
  | shrBorrowKeep hread hmem hdead hlive hwrite =>
      refine Env.closedCycles_header_write hread hwrite ?_ ?_ ?_ hclosed
      · intro e
        cases e with
        | deref => rfl
        | loan => rfl
        | bot => rfl
        | var => rfl
        | cycle => rfl
        | field i => rfl
      · intro _ _ _ _ _ h
        simp at h
      · intro _ _ _ _ _ h
        simp at h
  | shrLoan hread hmem hdead hwrite =>
      refine Env.closedCycles_header_write hread hwrite ?_ ?_ ?_ hclosed
      · intro e
        cases e with
        | deref => rfl
        | loan => rfl
        | bot => rfl
        | var => rfl
        | cycle => rfl
        | field i => rfl
      · intro _ _ _ _ _ h
        simp at h
      · intro _ _ _ _ _ h
        simp at h
  | mutBorrowKeep hread hmem hdead hlive hwrite =>
      refine Env.closedCycles_header_write hread hwrite ?_ ?_ ?_ hclosed
      · intro e
        cases e with
        | deref => rfl
        | loan => rfl
        | bot => rfl
        | var => rfl
        | cycle => rfl
        | field i => rfl
      · intro _ _ _ _ _ h
        simp at h
      · intro _ _ _ _ _ h
        simp at h
  | cyclicMutBorrowKeep hread hmem hwrite =>
      rename_i π ℓ β τ_p τ_c v
      refine Env.closedCycles_header_write hread hwrite ?_ ?_ ?_ hclosed
      · intro e
        cases e with
        | deref => rfl
        | loan => rfl
        | bot => rfl
        | var => rfl
        | cycle => rfl
        | field i => rfl
      · intro _ _ _ _ _ h
        simp at h
      · intro _ _ _ _ _ h
        cases h
        exact ⟨none, τ_p, τ_c, v, rfl⟩
  | fakeMutLoan hread hmem hdead hwrite =>
      refine Env.closedCycles_header_write hread hwrite ?_ ?_ ?_ hclosed
      · intro e
        cases e with
        | deref => rfl
        | loan => rfl
        | bot => rfl
        | var => rfl
        | cycle => rfl
        | field i => rfl
      · intro _ _ _ _ _ h
        simp at h
      · intro _ _ _ _ _ h
        simp at h
  | cyclicMutLoan hread hmem hdead hwrite =>
      rename_i π vis ℓ α τ_f τs
      refine Env.closedCycles_header_write hread hwrite ?_ ?_ ?_ hclosed
      · intro e
        cases e with
        | deref => rfl
        | loan => rfl
        | bot => rfl
        | var => rfl
        | cycle => rfl
        | field i => rfl
      · intro _ _ _ _ _ h
        cases h
        exact ⟨vis, α, τ_f, τs, rfl⟩
      · intro _ _ _ _ _ h
        simp at h

/-- **W9b** — hence the whole simple-end run preserves `Env.ClosedCycles`. -/
theorem SimpleReorgEnd.closedCycles {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (hclosed : Ω.ClosedCycles)
    (hsteps : SimpleReorgEnd Γ Alpha Ω Ω') :
    Ω'.ClosedCycles := by
  induction hsteps with
  | refl => exact hclosed
  | tail _ hlast ih => exact hlast.closedCycles ih

end BorrowCheck.LLBCA

end
