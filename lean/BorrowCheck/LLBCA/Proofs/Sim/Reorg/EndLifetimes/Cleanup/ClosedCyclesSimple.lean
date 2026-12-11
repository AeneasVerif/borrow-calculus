module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.Cleanup
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBack

@[expose] public section

/-!
# The simple-end run preserves closed cycles

Phase 4 of the extended `Reorg-EndLifetimes` schedule re-runs `Env.simpleEndRun`
after the cycle-dissolution phase, because a dissolve may write back a value
carrying a target-dead lifetime. That trailing run must not undo phase 3's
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

The same argument preserves the CRL/CRB family, retaining its real lifetime
as well as its identifier.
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
    (hcmb : ∀ {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
      {v : Value},
      old = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v →
      ∃ (β' : Option Lifetime) (τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Ty) (v' : Value),
        new = .cyclicMutBorrow ℓ Α_c β' τ'_p_0 τ'_p τ'_c_0 τ'_c v')
    {ℓ : LoanId} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ (β' : Option Lifetime) (τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Ty) (v'_c : Value),
      EnvRead Ω' π_b (.cyclicMutBorrow ℓ Α_c β' τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c) := by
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
          obtain ⟨β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, hnew⟩ :=
            hcmb (Read.det hinner (Read.base rfl rfl)).symm
          refine ⟨β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, ?_⟩
          rw [← hnew]
          exact (EnvWrite.read_append hwrite).mpr (Read.base rfl rfl)
      | cons e S' =>
          obtain ⟨c, hc, hbelow⟩ := Read.cons_iff.mp hinner
          rw [hchild e] at hc
          exact ⟨β, τ_p_0, τ_p, τ_c_0, τ_c, v_c,
            (EnvWrite.read_append hwrite).mpr
              (Read.cons_iff.mpr ⟨c, hc, hbelow⟩)⟩
    · rcases Classical.em (P_b <+: P) with ⟨S, hS⟩ | hnot'
      · subst hS
        have hSne : S ≠ [] := by
          rintro rfl
          exact hnot (by simp)
        obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := EnvWrite.split hwrite
        obtain rfl : v₁ = Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c :=
          EnvRead.det hr₁ hborrow
        obtain ⟨R, v'_c, hSeq, hv₁', hwriteInner⟩ :=
          Write.cyclicMutBorrow_target hSne hw₁
        refine ⟨β, τ_p_0, τ_p, τ_c_0, τ_c, v'_c, ?_⟩
        rw [← hv₁']
        simpa using (EnvWrite.read_append hw₀).mpr (Read.base rfl rfl)
      · exact ⟨β, τ_p_0, τ_p, τ_c_0, τ_c, v_c,
          (EnvWrite.read_disjoint hwrite
            ⟨fun h => hnot h.2, fun h => hnot' h.2⟩).mpr hborrow⟩
  · exact ⟨β, τ_p_0, τ_p, τ_c_0, τ_c, v_c,
      (EnvWrite.read_disjoint hwrite
        ⟨fun h => hpos h.1, fun h => hpos h.1.symm⟩).mpr hborrow⟩

private theorem Write.cyclicResLoan_target
    {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime} {f : BC.Ty}
    {ts : List BC.Ty} {c new target : Value} {P : PathElems}
    (hn : P ≠ [])
    (hw : Write (.cyclicResLoan vis ℓ Α_c β₀ β f ts c) P new target) :
    ∃ c', target = .cyclicResLoan vis ℓ Α_c β₀ β f ts c' := by
  cases hw with
  | base hp ht => exact (hn hp).elim
  | cyclicResLoan hv hp ht hi =>
      cases hv
      exact ⟨_, ht⟩
  | var hv | resLoan hv | activatedResLoan hv | activatedResBorrow hv
  | derefBox hv | derefMutBorrow hv | pinnedMutBorrow hv
  | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
  | bot hv | deadMutBorrow hv | deadShrBorrow hv
  | fieldTuple hv | fieldAdt hv | fieldVariants hv | ifThenElse hv => cases hv

private theorem Env.cyclicResLoan_push
    {Ω Ω' : Env} {π π_l : Path} {old new : Value}
    (hread : EnvRead Ω π old) (hwrite : EnvWrite Ω π new Ω')
    (hchild : ∀ e : PathElem, old.childAt e = new.childAt e)
    (hcrl : ∀ {vis ℓ Α_c β₀ β f ts c}, old = .cyclicResLoan vis ℓ Α_c β₀ β f ts c →
      ∃ vis' β' f' ts' c', new = .cyclicResLoan vis' ℓ Α_c β₀ β' f' ts' c')
    {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime} {f : BC.Ty}
    {ts : List BC.Ty} {c : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β f ts c)) :
    ∃ vis' β' f' ts' c', EnvRead Ω' π_l (.cyclicResLoan vis' ℓ Α_c β₀ β' f' ts' c') := by
  obtain ⟨pos, P⟩ := π
  obtain ⟨pos_l, P_l⟩ := π_l
  by_cases hpos : pos = pos_l
  · subst pos_l
    rcases Classical.em (P <+: P_l) with ⟨S, hS⟩ | hnot
    · subst P_l
      obtain ⟨w, hw, hi⟩ := EnvRead.split hloan
      obtain rfl : w = old := hw.det hread
      cases S with
      | nil =>
          obtain ⟨vis', β', f', ts', c', he⟩ := hcrl (hi.det (.base rfl rfl)).symm
          refine ⟨vis', β', f', ts', c', ?_⟩
          rw [← he]
          exact hwrite.read_append.mpr (.base rfl rfl)
      | cons e S =>
          obtain ⟨w, hc, hr⟩ := Read.cons_iff.mp hi
          rw [hchild] at hc
          exact ⟨vis, β, f, ts, c, hwrite.read_append.mpr
            (Read.cons_iff.mpr ⟨w, hc, hr⟩)⟩
    · rcases Classical.em (P_l <+: P) with ⟨S, hS⟩ | hnot'
      · subst P
        have hn : S ≠ [] := by
          rintro rfl
          exact hnot (by simp)
        obtain ⟨w, w', hr, hw, hw₀⟩ := EnvWrite.split hwrite
        obtain rfl : w = .cyclicResLoan vis ℓ Α_c β₀ β f ts c := hr.det hloan
        obtain ⟨c', he⟩ := hw.cyclicResLoan_target hn
        refine ⟨vis, β, f, ts, c', ?_⟩
        rw [← he]
        simpa using hw₀.read_append.mpr (.base rfl rfl)
      · exact ⟨vis, β, f, ts, c, (hwrite.read_disjoint
          ⟨fun h => hnot h.2, fun h => hnot' h.2⟩).mpr hloan⟩
  · exact ⟨vis, β, f, ts, c, (hwrite.read_disjoint
      ⟨fun h => hpos h.1, fun h => hpos h.1.symm⟩).mpr hloan⟩

private theorem Write.cyclicResBorrow_not_ancestor
    {source new : Value} {P : PathElems} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {f₀ f p : BC.Ty} {ts : List BC.Ty}
    (hn : P ≠ []) (hw : Write source P new (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts)) :
    False := by
  cases hw with
  | base hp ht => exact hn hp
  | var hv hp ht | resLoan hv hp ht | cyclicResLoan hv hp ht
  | activatedResLoan hv hp ht | activatedResBorrow hv hp ht
  | derefBox hv hp ht | derefMutBorrow hv hp ht | pinnedMutBorrow hv hp ht
  | cyclicMutBorrow hv hp ht | virtualMutLoan hv hp ht
  | fakeMutLoan hv hp ht | shrLoan hv hp ht | bot hv hp ht
  | deadMutBorrow hv hp ht | deadShrBorrow hv hp ht
  | fieldTuple hv hg hp ht | fieldAdt hv hg hp ht | fieldVariants hv hg hp ht
      | ifThenElse hv hp ht => cases ht

/-- A write that only rewrites a header field preserves `Env.ClosedCycles`. -/
private theorem Env.closedCycles_header_write
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hchild : ∀ e : PathElem, old.childAt e = new.childAt e)
    (hcml : ∀ {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
      new = .cyclicMutLoan vis ℓ Α_c α τ_f τs →
      ∃ (vis' : Bool) (α' : Option Lifetime) (τ'_f : BC.Ty)
        (τ's : List BC.Ty),
        old = .cyclicMutLoan vis' ℓ Α_c α' τ'_f τ's)
    (hcmb : ∀ {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
      {v : Value},
      old = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v →
      ∃ (β' : Option Lifetime) (τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Ty) (v' : Value),
        new = .cyclicMutBorrow ℓ Α_c β' τ'_p_0 τ'_p τ'_c_0 τ'_c v')
    (hcrb : ∀ {ℓ Α_c β₀ β f₀ f p ts}, new = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts →
      ∃ β' f₀' f' p' ts', old = .cyclicResBorrow ℓ Α_c β₀ β' f₀' f' p' ts')
    (hcrl : ∀ {vis ℓ Α_c β₀ β f ts c}, old = .cyclicResLoan vis ℓ Α_c β₀ β f ts c →
      ∃ vis' β' f' ts' c', new = .cyclicResLoan vis' ℓ Α_c β₀ β' f' ts' c')
    (hclosed : Ω.ClosedCycles) :
    Ω'.ClosedCycles := by
  constructor
  case left =>
    intro π_l vis ℓ Α_c α τ_f τs hloan'
    have hback :
      ∃ (vis' : Bool) (α' : Option Lifetime) (τ'_f : BC.Ty)
        (τ's : List BC.Ty),
        EnvRead Ω π_l (.cyclicMutLoan vis' ℓ Α_c α' τ'_f τ's) := by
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
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, hprefix⟩ := hclosed.1 hloan
    obtain ⟨β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, hborrow'⟩ :=
      Env.cyclicMutBorrow_push hread hwrite hchild hcmb hborrow
    exact ⟨π_b, β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, hborrow', hprefix⟩
  case right =>
    intro π_b ℓ Α_c β₀ β f₀ f p ts hborrow'
    have hback : ∃ β' f₀' f' p' ts',
        EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β' f₀' f' p' ts') := by
      rcases hwrite.read_cases hborrow' with
        ⟨_, hr⟩ | ⟨S, he, hi⟩ | ⟨S, _, hn, w, _, hw⟩
      · exact ⟨β, f₀, f, p, ts, hr⟩
      · subst π_b
        cases S with
        | nil =>
            obtain ⟨β', f₀', f', p', ts', he⟩ := hcrb (hi.det (.base rfl rfl)).symm
            rw [he] at hread
            exact ⟨β', f₀', f', p', ts', by simpa only [Path.append_nil] using hread⟩
        | cons e S =>
            obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hi
            rw [← hchild] at hc
            exact ⟨β, f₀, f, p, ts, hread.append (Read.cons_iff.mpr ⟨c, hc, hr⟩)⟩
      · exact (hw.cyclicResBorrow_not_ancestor hn).elim
    obtain ⟨β', f₀', f', p', ts', hr⟩ := hback
    obtain ⟨π_l, vis, β_l, f_l, fs, c, hl, hpre⟩ := hclosed.2 hr
    obtain ⟨vis', β_l', f_l', fs', c', hl'⟩ :=
      Env.cyclicResLoan_push hread hwrite hchild hcrl hl
    exact ⟨π_l, vis', β_l', f_l', fs', c', hl', hpre⟩

/-- **W9a** — one simple-end step preserves `Env.ClosedCycles`. -/
private theorem DirectSimpleEnd.closedCycles {Γ : BC.LftCtx}
    {Ω Ω' : Env}
    (hclosed : Ω.ClosedCycles)
    (hstep : DirectSimpleEnd Γ Ω Ω') :
    Ω'.ClosedCycles := by
  cases hstep with
  | deadMutBorrow hread hmem hwrite =>
      rename_i π α τ_p τ_c ov
      cases ov with
      | none =>
          refine Env.closedCycles_header_write hread hwrite ?_ ?_ ?_
            (by intro _ _ _ _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ _ _ _ h; cases h) hclosed
          · intro e
            cases e with
            | deref => rfl
            | loan => rfl
            | bot => rfl
            | var => rfl
            | cycle => rfl
            | field i | ifThenElse => rfl
          · intro _ _ _ _ _ _ h
            simp at h
          · intro _ _ _ _ _ _ _ _ h
            simp at h
      | some w =>
          refine Env.closedCycles_header_write hread hwrite ?_ ?_ ?_
            (by intro _ _ _ _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ _ _ _ h; cases h) hclosed
          · intro e
            cases e with
            | deref => rfl
            | loan => rfl
            | bot => rfl
            | var => rfl
            | cycle => rfl
            | field i | ifThenElse => rfl
          · intro _ _ _ _ _ _ h
            simp at h
          · intro _ _ _ _ _ _ _ _ h
            simp at h
  | deadShrBorrow hread hmem hwrite =>
      rename_i π α τ ov
      cases ov with
      | none =>
          refine Env.closedCycles_header_write hread hwrite ?_ ?_ ?_
            (by intro _ _ _ _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ _ _ _ h; cases h) hclosed
          · intro e
            cases e with
            | deref => rfl
            | loan => rfl
            | bot => rfl
            | var => rfl
            | cycle => rfl
            | field i | ifThenElse => rfl
          · intro _ _ _ _ _ _ h
            simp at h
          · intro _ _ _ _ _ _ _ _ h
            simp at h
      | some w =>
          refine Env.closedCycles_header_write hread hwrite ?_ ?_ ?_
            (by intro _ _ _ _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ _ _ _ h; cases h) hclosed
          · intro e
            cases e with
            | deref => rfl
            | loan => rfl
            | bot => rfl
            | var => rfl
            | cycle => rfl
            | field i | ifThenElse => rfl
          · intro _ _ _ _ _ _ h
            simp at h
          · intro _ _ _ _ _ _ _ _ h
            simp at h
  | shrBorrowKeep hread hmem hdead hlive hwrite =>
      refine Env.closedCycles_header_write hread hwrite ?_ ?_ ?_
        (by intro _ _ _ _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ _ _ _ h; cases h) hclosed
      · intro e
        cases e with
        | deref => rfl
        | loan => rfl
        | bot => rfl
        | var => rfl
        | cycle => rfl
        | field i | ifThenElse => rfl
      · intro _ _ _ _ _ _ h
        simp at h
      · intro _ _ _ _ _ _ _ _ h
        simp at h
  | shrLoan hread hmem hdead hwrite =>
      refine Env.closedCycles_header_write hread hwrite ?_ ?_ ?_
        (by intro _ _ _ _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ _ _ _ h; cases h) hclosed
      · intro e
        cases e with
        | deref => rfl
        | loan => rfl
        | bot => rfl
        | var => rfl
        | cycle => rfl
        | field i | ifThenElse => rfl
      · intro _ _ _ _ _ _ h
        simp at h
      · intro _ _ _ _ _ _ _ _ h
        simp at h
  | mutBorrowKeep hread hmem hdead hlive hwrite =>
      refine Env.closedCycles_header_write hread hwrite ?_ ?_ ?_
        (by intro _ _ _ _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ _ _ _ h; cases h) hclosed
      · intro e
        cases e with
        | deref => rfl
        | loan => rfl
        | bot => rfl
        | var => rfl
        | cycle => rfl
        | field i | ifThenElse => rfl
      · intro _ _ _ _ _ _ h
        simp at h
      · intro _ _ _ _ _ _ _ _ h
        simp at h
  | cyclicMutBorrowKeep hread hmem hwrite =>
      rename_i π ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v
      refine Env.closedCycles_header_write hread hwrite ?_ ?_ ?_
        (by intro _ _ _ _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ _ _ _ h; cases h) hclosed
      · intro e
        cases e with
        | deref => rfl
        | loan => rfl
        | bot => rfl
        | var => rfl
        | cycle => rfl
        | field i | ifThenElse => rfl
      · intro _ _ _ _ _ _ h
        simp at h
      · intro _ _ _ _ _ _ _ _ h
        cases h
        exact ⟨none, τ_p_0, τ_p, τ_c_0, τ_c, v, rfl⟩
  | pinnedMutBorrowReset hread hdead hwrite =>
      refine Env.closedCycles_header_write hread hwrite ?_
        (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ _ _ _ h; cases h)
        (by intro _ _ _ _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ _ _ _ h; cases h) hclosed
      intro e
      cases e with
      | deref | loan | bot | var | cycle | field i | ifThenElse => rfl
  | fakeMutLoan hread hmem hdead hwrite =>
      refine Env.closedCycles_header_write hread hwrite ?_ ?_ ?_
        (by intro _ _ _ _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ _ _ _ h; cases h) hclosed
      · intro e
        cases e with
        | deref => rfl
        | loan => rfl
        | bot => rfl
        | var => rfl
        | cycle => rfl
        | field i | ifThenElse => rfl
      · intro _ _ _ _ _ _ h
        simp at h
      · intro _ _ _ _ _ _ _ _ h
        simp at h
  | cyclicMutLoan hread hmem hdead hwrite =>
      rename_i π vis ℓ Α_c α τ_f τs
      refine Env.closedCycles_header_write hread hwrite ?_ ?_ ?_
        (by intro _ _ _ _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ _ _ _ h; cases h) hclosed
      · intro e
        cases e with
        | deref => rfl
        | loan => rfl
        | bot => rfl
        | var => rfl
        | cycle => rfl
        | field i | ifThenElse => rfl
      · intro _ _ _ _ _ _ h
        cases h
        exact ⟨vis, α, τ_f, τs, rfl⟩
      · intro _ _ _ _ _ _ _ _ h
        simp at h

  | resLoanKeep hr hd hl hw | resBorrowKeep hr hd hl hw
  | activatedResLoan hr hd hw | activatedResBorrow hr hd hw =>
      refine Env.closedCycles_header_write hr hw ?_
        (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ _ _ _ h; cases h)
        (by intro _ _ _ _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ _ _ _ h; cases h) hclosed
      intro e
      cases e with
      | deref | loan | bot | var | cycle | field i | ifThenElse => rfl
  | cyclicResBorrowKeep hr hd hl hw =>
      refine Env.closedCycles_header_write hr hw ?_
        (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ _ _ _ _ _ h; cases h)
        ?_ (by intro _ _ _ _ _ _ _ _ h; cases h) hclosed
      · intro e
        cases e with
        | deref | loan | bot | var | cycle | field i | ifThenElse => rfl
      · intro _ _ _ _ _ _ _ _ h
        cases h
        exact ⟨_, _, _, _, _, rfl⟩

/-- **W9b** — hence the whole simple-end run preserves `Env.ClosedCycles`. -/
theorem SimpleReorgEnd.closedCycles {Γ : BC.LftCtx}
    {Ω Ω' : Env}
    (hclosed : Ω.ClosedCycles)
    (hsteps : SimpleReorgEnd Γ Ω Ω') :
    Ω'.ClosedCycles := by
  induction hsteps with
  | refl => exact hclosed
  | tail _ hlast ih => exact hlast.closedCycles ih

end BorrowCheck.LLBCA

end
