module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.DissolvePath
public import BorrowCheck.LLBCA.Proofs.Typing.TransportLiveSubtypeBackward
public import BorrowCheck.LLBCA.Proofs.Typing.TransportSubtypeBackward
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenCtx
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

/-!
# The restored sequence of a cyclic mutable borrow

`Env.ReorgInvariant.restore_cyclicMutBorrow` is to
`ReorgEnd-CyclicMutableBorrow` what `Env.ReorgInvariant.restore_mutBorrow`
(`Restore.lean`) is to `ReorgEnd-MutableBorrow-Kill`: given the borrow, it
produces the partner loan, the path dichotomy, and the backward-transported
value the rule writes at the loan's place.

It is *shorter* than its ordinary counterpart, because
`Env.WellFormed.cmbToCml` already carries the cross-value typing link
`HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) v_c τ_f` — so no `hfuture` premise is needed —
and because a cyclic mutable borrow has no fixed lifetime to match against the
loan's.

This module is separate from `Restore.lean` on purpose: it consumes
`EnvRead.cyclicMutLoan_disjoint_or_inside` from `DissolvePath.lean`, which
itself imports `Restore.lean`.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- The stored set of a cyclic mutable pair is subsumed by the descent index
    of the loan's place: every live member of `Α_c` lies below a member of
    `Ω.alphaAt _ π_l`. This is what lets the retained content, well formed at
    the stored `Α_c`, be written back at the loan's place. -/
theorem Env.ReorgInvariant.cyclicMutBorrow_set_alphaAt {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α_l β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c : Value}
    (_hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs)) :
    ∀ γ ∈ Α_c, BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) γ ∨
      ∃ γ' ∈ Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l, BC.LftLe (Env.hctx (Γ.killSet Alpha) Ω) γ γ' := by
  intro γ hγ
  cases γ with
  | none => exact .inl .empty
  | some g =>
      /- The coverage conjunct of the cyclic mutable loan, read at its place. -/
      rcases (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf).2.1 g hγ with
        hdead | ⟨x, hx, hle, -⟩
      · exact .inl hdead.2
      · exact .inr ⟨x, hx, hle⟩

/-- The reserved counterpart of `cyclicMutBorrow_set_alphaAt`: the stored set
    of a cyclic reserved pair is subsumed by the borrow's replay index. -/
theorem Env.ReorgInvariant.cyclicResLoan_set_replay {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value}
    {current : Value}
    (_hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b)) :
    ∀ γ ∈ Α_c, BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) γ ∨
      ∃ γ' ∈ BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀)
          (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b),
        BC.LftLe (Env.hctx (Γ.killSet Alpha) Ω) γ γ' := by
  intro γ hγ
  cases γ with
  | none => exact .inl .empty
  | some g =>
      /- The coverage conjunct of the cyclic reserved borrow, read at its place,
         is stated inside `filterLe β₀` already. -/
      rcases (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf).2.1 g hγ with
        hdead | ⟨x, hx, hle, -⟩
      · exact .inl hdead.2
      · exact .inr ⟨x, hx, hle⟩

/-- **W3** — the backward transport feeding `ReorgEnd-CyclicMutableBorrow`.

    The dichotomy is stated with the loan's path first
    (`Path.Disjoint π_l π_b`), matching `restore_mutBorrow` and
    `EnvRead.cyclicMutLoan_disjoint_or_inside`; note that the rule itself wants
    the other orientation, `Path.Disjoint π_b π_l`.

    The fields after `v_f` are `RestoredSequenceAt`'s, spelled out. -/
theorem Env.ReorgInvariant.restore_cyclicMutBorrow_at {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b : Path} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ π_l vis α_l τ_f τs,
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs) ∧
      (Path.Disjoint π_l π_b ∨
        Path.IsPrefix (π_b ++ [PathElem.cycle]) π_l) ∧
      ∃ v_f : Value,
        subtypedValSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l)
          Ω.loanSet v_c (τ_f :: τs) v_f ∧
        v_f.toBC = latestFuture τ_f τs ∧
        v_f.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l) true ∧
        v_f.AllValidLifetimes (Γ.extend Ω.hidden []) ∧
        (∀ Α : Finset Lifetime,
          (∀ α ∈ Α, BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α)) →
          v_f.hardCount Α ≤ v_c.hardCount Α) ∧
        SequenceLinks D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω.loanSet v_c v_f ∧
        v_c.ACKept v_f := by
  obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, hcurrent⟩ :=
    hinv.wellFormed.cmbToCmlH hborrow
  have hdisj :
      Path.Disjoint π_l π_b ∨
        Path.IsPrefix (π_b ++ [PathElem.cycle]) π_l :=
    EnvRead.cyclicMutLoan_disjoint_or_inside hloan hborrow
  have hsub_c : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ v_c.toBC τ_f := hcurrent
  /- The loan's future sequence and the borrow's retained value are read at two
     *independent* existential indices (`Value.WellFormed.read` cannot pin
     either). They are reconciled here without a join: the cyclic-mutable-borrow
     clause states its payload's well-formedness at `∅` — the payload sits
     behind a borrow indirection — so it lifts to the loan's index by
     `of_empty_alpha`, and `cmbToCml`'s typing is likewise at `∅`. -/
  have hwfLoan :=
    Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  obtain ⟨_, hwfBorrow⟩ :=
    hinv.wellFormed.wellFormed_read_hctx hborrow
  have hseq :
      subtypeSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l)
        v_c.toBC (τ_f :: τs) :=
    ⟨hsub_c.of_empty_alpha, hwfLoan.2.2.1⟩
  have hvalueWf :
      v_c.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l) true :=
    hwfBorrow.2.2.2.1.change_alpha (hHL := (hborrow.hiddenLive_hctx _)) (hinv.cyclicMutBorrow_set_alphaAt hborrow hloan)
  have hvalueValid :=
    (hinv.allValid.read hborrow).2.2.2.2.2.2
  have hroot :=
    hborrow.append
      (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))
  have hloanValid :=
    hinv.allValid.read hloan
  obtain ⟨v_f, hsequence, hto_f, hwf_f,
      hvalidOut, hclean_f, hkeep_f⟩ :=
    transportSubtypeSequenceBackward (hHL := (hborrow.hiddenLive_hctx _))
      (hAD := (hborrow.anchorsContained hinv.hiddenWf.2.2.2.2).1)
      hinv.wellFormed.declsWf
      (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet)
      Finset.Subset.rfl hroot.loanSet_subset
      hvalueWf rfl
      hvalueValid
      (by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hloanValid.2.2.1
        · exact hloanValid.2.2.2 t ht)
      hseq
  exact ⟨π_l, vis, α_l, τ_f, τs, hloan, hdisj,
    v_f, hsequence, by simpa [latestFuture] using hto_f,
    hwf_f, hvalidOut, hclean_f,
    subtypedValSequence.links
      hinv.wellFormed.declsWf hvalueWf hsequence (hborrow.hiddenLive_hctx _), hkeep_f⟩

/-- The index-existential form of
    `Env.ReorgInvariant.restore_cyclicMutBorrow_at`. -/
theorem Env.ReorgInvariant.restore_cyclicMutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b : Path} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ π_l vis α_l τ_f τs,
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs) ∧
      (Path.Disjoint π_l π_b ∨
        Path.IsPrefix (π_b ++ [PathElem.cycle]) π_l) ∧
      RestoredSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω) (Γ.extend Ω.hidden []) Ω v_c τ_f τs := by
  obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, hdisj, v_f, hsequence,
      hto_f, hwf_f, hvalid_f, hclean_f, hlinks_f, hkeep_f⟩ :=
    hinv.restore_cyclicMutBorrow_at hborrow
  exact ⟨π_l, vis, α_l, τ_f, τs, hloan, hdisj, _,
    v_f, hsequence, hto_f, hwf_f, hvalid_f, hclean_f, hlinks_f, hkeep_f⟩

/-- A cyclic reservation returns the owner's retained current through the
    borrow's promise sequence, at the borrow's replay index
    `filterLe (some β₀)` of its position's index. This does not assert that
    inserting the result beneath an opaque variable preserves WF. -/
theorem Env.ReorgInvariant.restore_cyclicResBorrow_at {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hcurrent : HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ current p) :
    ∃ out,
      subtypedValSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b))
        Ω.loanSet current (p :: ts_b) out ∧
      out.toBC = latestFuture p ts_b ∧
      out.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b))
        true ∧
      out.AllValidLifetimes (Γ.extend Ω.hidden []) ∧
      (∀ Α : Finset Lifetime, (∀ α ∈ Α, BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α)) →
        out.hardCount Α ≤ current.hardCount Α) ∧
      SequenceLinks D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω.loanSet current out ∧
      current.ACKept out := by
  have hwLoan := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  have hwBorrow := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
  have hwCurrent := hwLoan.2.2.2.1.change_alpha (hHL := (hloan.hiddenLive_hctx _))
    (Α' := BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b))
    (hinv.cyclicResLoan_set_replay hloan hborrow)
  have hseq : subtypeSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω)
      (BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b))
      current.toBC (p :: ts_b) :=
    ⟨hcurrent.of_empty_alpha, hwBorrow.2.2.2.2.1⟩
  have hroot := hloan.append (Read.cyclicResLoan rfl rfl (.base rfl rfl))
  have hlLoan := hinv.allValid.read hloan
  have hlBorrow := hinv.allValid.read hborrow
  obtain ⟨out, hs, ht, hw, hl, hn, hkeep⟩ := transportSubtypeSequenceBackward (hHL := (hloan.hiddenLive_hctx _))
    (hAD := (hloan.anchorsContained hinv.hiddenWf.2.2.2.2).1)
    hinv.wellFormed.declsWf (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet)
    Finset.Subset.rfl hroot.loanSet_subset hwCurrent rfl
    hlLoan.2.2.2.1
    (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hlBorrow.2.2.2.2.2.1
      · exact hlBorrow.2.2.2.2.2.2 t ht)
    hseq
  exact ⟨out, hs, by simpa [latestFuture] using ht, hw, hl, hn,
    subtypedValSequence.links hinv.wellFormed.declsWf hwCurrent hs (hloan.hiddenLive_hctx _), hkeep⟩

/-- The cyclic-dissolution caller supplies no-hard support for the retained
    current. It permits independent original/frozen validity without using
    the unrestricted ending-transport admission. -/
theorem Env.ReorgInvariant.restore_cyclicMutBorrow_at_noHard {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b : Path} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hnh : v_c.NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω)) :
    ∃ π_l vis α_l τ_f τs,
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α_l τ_f τs) ∧
      (Path.Disjoint π_l π_b ∨ Path.IsPrefix (π_b ++ [PathElem.cycle]) π_l) ∧
      ∃ v_f : Value,
        subtypedValSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l)
          Ω.loanSet v_c (τ_f :: τs) v_f ∧
        v_f.toBC = latestFuture τ_f τs ∧
        v_f.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l) true ∧
        v_f.AllValidLifetimes (Γ.extend Ω.hidden []) ∧
        (∀ Α : Finset Lifetime,
          (∀ α ∈ Α, BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α)) →
          v_f.hardCount Α ≤ v_c.hardCount Α) ∧
        SequenceLinks D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω.loanSet v_c v_f ∧
        v_c.ACKept v_f := by
  obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, hcurrent⟩ :=
    hinv.wellFormed.cmbToCmlH hborrow
  have hdisj := EnvRead.cyclicMutLoan_disjoint_or_inside hloan hborrow
  have hwLoan := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  obtain ⟨_, hwBorrow⟩ := hinv.wellFormed.wellFormed_read_hctx hborrow
  have hwCurrent : v_c.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l) true :=
    hwBorrow.2.2.2.1.change_alpha (hHL := (hborrow.hiddenLive_hctx _)) (hinv.cyclicMutBorrow_set_alphaAt hborrow hloan)
  have hseq : subtypeSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l)
      v_c.toBC (τ_f :: τs) := ⟨hcurrent.of_empty_alpha, hwLoan.2.2.1⟩
  have hroot := hborrow.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
  have hlLoan := hinv.allValid.read hloan
  obtain ⟨out, hs, ht, hw, hl, hc, hkept⟩ := transportNoHardSubtypeSequenceBackwardKept (hHL := (hborrow.hiddenLive_hctx _))
    (hAD := (hborrow.anchorsContained hinv.hiddenWf.2.2.2.2).1)
    hinv.wellFormed.declsWf (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet)
    Finset.Subset.rfl hroot.loanSet_subset hwCurrent hnh
    rfl (hinv.allValid.read hborrow).2.2.2.2.2.2
    (by
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact hlLoan.2.2.1
      · exact hlLoan.2.2.2 τ hτ)
    hseq
  exact ⟨π_l, vis, α_l, τ_f, τs, hloan, hdisj, out, hs,
    by simpa [latestFuture] using ht, hw, hl, hc,
    subtypedValSequence.links hinv.wellFormed.declsWf hwCurrent hs (hborrow.hiddenLive_hctx _), hkept.2⟩

/-- Return a no-hard cyclic reservation current through its exact promise
    sequence, retaining the original outer-frame lifetime support. -/
theorem Env.ReorgInvariant.restore_cyclicResBorrow_at_noHard {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hcurrent : HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ current p)
    (hnh : current.NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω)) :
    ∃ out,
      subtypedValSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b))
        Ω.loanSet current (p :: ts_b) out ∧
      out.toBC = latestFuture p ts_b ∧
      out.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b))
        true ∧
      out.AllValidLifetimes (Γ.extend Ω.hidden []) ∧
      (∀ Α : Finset Lifetime, (∀ α ∈ Α, BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α)) →
        out.hardCount Α ≤ current.hardCount Α) ∧
      SequenceLinks D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω.loanSet current out ∧
      current.ACKept out := by
  have hwLoan := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  have hwBorrow := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
  have hwCurrent := hwLoan.2.2.2.1.change_alpha (hHL := (hloan.hiddenLive_hctx _))
    (Α' := BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b))
    (hinv.cyclicResLoan_set_replay hloan hborrow)
  have hseq : subtypeSequence D Δ (Env.hctx (Γ.killSet Alpha) Ω)
      (BC.LftSet.filterLe (Env.hctx (Γ.killSet Alpha) Ω) (some β₀) (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_b))
      current.toBC (p :: ts_b) :=
    ⟨hcurrent.of_empty_alpha, hwBorrow.2.2.2.2.1⟩
  have hroot := hloan.append (Read.cyclicResLoan rfl rfl (.base rfl rfl))
  have hlLoan := hinv.allValid.read hloan
  have hlBorrow := hinv.allValid.read hborrow
  obtain ⟨out, hs, ht, hw, hl, hc, hkept⟩ := transportNoHardSubtypeSequenceBackwardKept (hHL := (hloan.hiddenLive_hctx _))
    (hAD := (hloan.anchorsContained hinv.hiddenWf.2.2.2.2).1)
    hinv.wellFormed.declsWf (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet)
    Finset.Subset.rfl hroot.loanSet_subset hwCurrent hnh
    rfl hlLoan.2.2.2.1
    (by
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact hlBorrow.2.2.2.2.2.1
      · exact hlBorrow.2.2.2.2.2.2 τ hτ)
    hseq
  exact ⟨out, hs, by simpa [latestFuture] using ht, hw, hl, hc,
    subtypedValSequence.links hinv.wellFormed.declsWf hwCurrent hs (hloan.hiddenLive_hctx _), hkept.2⟩

end BorrowCheck.LLBCA

end
