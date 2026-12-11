module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Pending
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Lift
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.SequenceLinks
public import BorrowCheck.LLBCA.Proofs.Typing.TransportLiveSubtypeBackward
public import BorrowCheck.LLBCA.Proofs.Typing.TransportSubtypeBackward
public import BorrowCheck.LLBCA.Proofs.Retarget
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem listChain_getD {α : Type} [Inhabited α]
    {R : α → α → Prop} {xs : List α} {n : Nat}
    {source target : α}
    (hlen : xs.length = n + 1)
    (hfirst : xs[0] = source)
    (hlast : xs[n] = target)
    (hsteps : ∀ i (hi : i < n), R xs[i] xs[i + 1]) :
    xs[0]? = some source ∧ xs[n]? = some target ∧
      ∀ i, i < n →
        R (xs[i]?.getD default) (xs[i + 1]?.getD default) := by
  have hzero : 0 < xs.length := by omega
  have hn : n < xs.length := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem hzero, hfirst]
  · rw [List.getElem?_eq_getElem hn, hlast]
  · intro i hi
    rw [List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)]
    exact hsteps i hi

private theorem Values.MutLoansLive.of_get {Γ : BC.LftCtx}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].MutLoansLive Γ) :
    Values.MutLoansLive Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => by
        convert h (Nat.succ i)
          (by simpa using Nat.succ_lt_succ hi) using 1
        simp only [List.getElem_cons_succ])⟩

private theorem Values.noLifetimeFor_get
    {Γ : BC.LftCtx} {vs : List Value}
    (h : Values.noLifetimeFor Γ vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].noLifetimeFor Γ := by
  simp only [Values.noLifetimeFor] at h
  exact h vs[i] (List.getElem_mem hi)

private theorem subset_accumulatedLoanSet
    (Λ : Finset LoanId) (vs : List Value) (i : Nat) :
    Λ ⊆ accumulatedLoanSet Λ vs i := by
  unfold accumulatedLoanSet
  have foldSubset : ∀ (xs : List Value) (Λ : Finset LoanId),
      Λ ⊆ xs.foldl (fun loans v => loans ∪ v.loanSet) Λ := by
    intro xs
    induction xs with
    | nil => intro Λ; exact subset_rfl
    | cons v xs ih =>
        intro Λ
        exact Finset.Subset.trans Finset.subset_union_left
          (ih (Λ ∪ v.loanSet))
  exact foldSubset (vs.take i) Λ

theorem subtypedValSequence.links (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {source target : Value} {τs : List BC.Ty}
    (hwf : source.WellFormed D Δ Γ Α allowDead)
    (hseq : subtypedValSequence D Δ Γ Α Λ source τs target) (hHL : source.HiddenLive Γ) :
    SequenceLinks D Δ Γ Λ source target := by
  have hwf : source.WellFormed D Δ Γ Α true := hwf.to_allowDead
  obtain ⟨vl, hlen, hfirst, hlast, hsubs, htos⟩ :=
    subtypedValSequence.exists_chain hseq
  have hHLChain : ∀ i (hi : i < vl.length), vl[i].HiddenLive Γ := by
    intro i
    induction i with
    | zero => intro _; rw [hfirst]; exact hHL
    | succ i ihi =>
        intro hi
        exact fun η hη => ihi (by omega) η ((hsubs i (by omega)).hidden_subset η hη)
  have hHLGetD : ∀ i, i < τs.length → (vl[i]?.getD default).HiddenLive Γ := by
    intro i hi
    have hiv : i < vl.length := by omega
    simpa only [List.getElem?_eq_getElem hiv, Option.getD_some] using hHLChain i hiv
  have hwfChain : ∀ i (hi : i < vl.length),
      vl[i].WellFormed D Δ Γ Α true := by
    intro i
    induction i with
    | zero => intro _; rw [hfirst]; exact hwf
    | succ i ihi =>
        intro hi
        exact Value.WellFormed.subtype hD (ihi (by omega))
          (hsubs i (by omega)) (hHLChain i (by omega))
  have hwfGetD : ∀ i, i < τs.length →
      (vl[i]?.getD default).WellFormed D Δ Γ Α true := by
    intro i hi
    have hiv : i < vl.length := by omega
    simpa only [List.getElem?_eq_getElem hiv, Option.getD_some]
      using hwfChain i hiv
  obtain ⟨hfirst', hlast', hsubs'⟩ :=
    listChain_getD hlen hfirst hlast (fun i hi =>
      (hsubs i hi).narrowLoans
        (subset_accumulatedLoanSet Λ vl i))
  exact {
    mutLoanTargets := Value.MutLoanTargets.chain
      hfirst' hlast' (fun i hi =>
        (hsubs' i hi).mutLoanTargets hD (hwfGetD i hi) (hHLGetD i hi))
    mutLoanOrigins := Value.MutLoanOrigins.chain
      hfirst' hlast' (fun i hi =>
        (hsubs' i hi).mutLoanOrigins hD (hwfGetD i hi) (hHLGetD i hi))
    mutBorrowTargets := Value.MutBorrowTargets.chain
      hfirst' hlast' (fun i hi =>
        (hsubs' i hi).mutBorrowTargets hD (hwfGetD i hi) (hHLGetD i hi))
    mutBorrowOrigins := Value.MutBorrowOrigins.chain
      hfirst' hlast' (fun i hi => (hsubs' i hi).mutBorrowOrigins)
    sharedLoanTargets := Value.SharedLoanTargets.chain
      hfirst' hlast'
        (fun i hi => (hsubs' i hi).sharedLoanTargets)
    sharedLoanOriginsOrFresh :=
      Value.SharedLoanOriginsOrFresh.chain
        hfirst' hlast'
          (fun i hi => (hsubs' i hi).sharedLoanOriginsOrFresh)
    sharedBorrowOrigins := Value.SharedBorrowOrigins.chain
      hfirst' hlast' (fun i hi =>
        (hsubs' i hi).sharedBorrowOrigins hD (hwfGetD i hi) (hHLGetD i hi))
    cyclicLinks := Value.CyclicLinks.chain
      hfirst' hlast' (fun i hi => (hsubs' i hi).cyclicLinks)
    reservedRecords := hseq.reservedRecords
    pinnedMutBorrowTargets := Value.PinnedMutBorrowTargets.chain
      hfirst' hlast' (fun i hi => (hsubs' i hi).pinnedMutBorrowTargets)
    pinnedMutBorrowOrigins := Value.PinnedMutBorrowOrigins.chain
      hfirst' hlast' (fun i hi => (hsubs' i hi).pinnedMutBorrowOrigins)
  }

private theorem Value.AllValidLifetimes.mutLoansLive_killSet
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
    ∀ {v : Value}, v.AllValidLifetimes Γ →
      v.noLifetimeFor (Γ.kill Alpha) →
      v.MutLoansLive (Γ.kill Alpha) := by
  intro v hall hnone
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | resLoan res ℓ α₀ α p w vis β₀ β f ts =>
        simp only [Value.noLifetimeFor] at hnone
        change w.MutLoansLive (Γ.kill Alpha)
        exact ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
          hall.2.2.2.2.1 hnone.2.2.2.2 rfl
    | activatedResLoan α p c β f w | activatedResBorrow α p β f w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.MutLoansLive (Γ.kill Alpha)
        exact ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
          hall.2.2.1 hnone.2.2 rfl
    | cyclicResLoan vis ℓ Α_c β₀ β f ts w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.MutLoansLive (Γ.kill Alpha)
        exact ih w.depth (by simp [Value.depth] at hdepth ⊢; omega)
          hall.2.2.2.1 hnone.2.2 rfl
    | resBorrow | cyclicResBorrow => trivial
    | lit | fnPtr =>
        trivial
    | var name v =>
        simp only [Value.AllValidLifetimes, Value.noLifetimeFor] at hall hnone
        exact ih (v := v) v.depth (by
          simp only [Value.depth, Value.var.sizeOf_spec] at hdepth ⊢
          omega) hall hnone rfl
    | tuple vs =>
        simp only [Value.noLifetimeFor] at hnone
        exact Values.MutLoansLive.of_get (fun i hi =>
          ih vs[i].depth (by
            have hlt := Value.getElem_size_lt vs i hi
            simp at hlt
            simp [Value.depth] at hdepth ⊢
            omega)
            (Values.AllValidLifetimes.get hall i hi)
            (Values.noLifetimeFor_get hnone i hi) rfl)
    | mutLoan vis ℓ α₀ α τ_f τs =>
        simp only [Value.noLifetimeFor] at hnone
        exact hnone.2
    | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.MutLoansLive (Γ.kill Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2.2.2.2 hnone.2.2 rfl
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
        cases ov with
        | none => trivial
        | some w =>
            simp only [Value.noLifetimeFor] at hnone
            change w.MutLoansLive (Γ.kill Alpha)
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hall.2.2.2.2.2 hnone.2 rfl
    | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
        trivial
    | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.MutLoansLive (Γ.kill Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2.2.2.2.2.2 hnone.2 rfl
    | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.MutLoansLive (Γ.kill Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2.2.2.2.2 hnone.2.2 rfl
    | virtualMutLoan α₀ α w τ_f τs =>
        simp only [Value.noLifetimeFor] at hnone
        change w.MutLoansLive (Γ.kill Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2.2.1 hnone.2.2 rfl
    | fakeMutLoan α w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.MutLoansLive (Γ.kill Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2 hnone.2 rfl
    | shrLoan vis ℓ α w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.MutLoansLive (Γ.kill Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2 hnone.2 rfl
    | shrBorrow =>
        trivial
    | deadShrBorrow α τ₀ τ ov =>
        cases ov with
        | none => trivial
        | some w =>
            simp only [Value.noLifetimeFor] at hnone
            change w.MutLoansLive (Γ.kill Alpha)
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hall.2.2.2 hnone.2 rfl
    | box w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.MutLoansLive (Γ.kill Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall hnone rfl
    | ifThenElse s b w τ_i_0 τ =>
        simp only [Value.noLifetimeFor] at hnone
        change w.MutLoansLive (Γ.kill Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.1 hnone rfl
    | bot inner τ =>
        cases inner with
        | none => trivial
        | some w =>
            simp only [Value.noLifetimeFor] at hnone
            change w.MutLoansLive (Γ.kill Alpha)
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hall hnone rfl
    | adt T n? cons αs τs vs ηs ζ φ =>
        simp only [Value.noLifetimeFor] at hnone
        have hfields : Values.AllValidLifetimes Γ vs := by
          cases αs with
          | none => exact hall.2
          | some lfts => exact hall.2.2.2.2
        exact Values.MutLoansLive.of_get (fun i hi =>
          ih vs[i].depth (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp [Value.depth] at hdepth ⊢
            omega)
            (Values.AllValidLifetimes.get hfields i hi)
            (Values.noLifetimeFor_get hnone i hi) rfl)
    | variants T n? τs vs V =>
        simp only [Value.noLifetimeFor] at hnone
        exact Values.MutLoansLive.of_get (fun i hi =>
          ih vs[i].depth (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp [Value.depth] at hdepth ⊢
            omega)
            (Values.AllValidLifetimes.get hall.1 i hi)
            (Values.noLifetimeFor_get hnone i hi) rfl)

private theorem BC.LftCtx.killSet_kill_pending
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime}
    (hα : α = none ∨ α ∈ Alpha.image some) :
    (Γ.kill Alpha).killOpt α = Γ.kill Alpha := by
  cases α with
  | none => rfl
  | some α =>
      have hmem : α ∈ Alpha := by
        rcases hα with hnone | hmem
        · simp at hnone
        · simpa using hmem
      exact BC.LftCtx.kill_eq_of_dead (BC.LftCtx.dead_killSet hmem)

/-- What the backward transport gives back to `ReorgEnd-MutableBorrow-Kill` and
    `ReorgEnd-VirtualMutableLoan`.

    The transport reports a **hard-obligation bound** rather than
    `value.NoHardPending Alpha` or `value.MutLoansLive Γ`:

    * `value.MutLoansLive Γ` would be dead weight — neither `end_mutBorrow` nor
      `end_virtualMutLoan` has any use for it;
    * `value.NoHardPending Alpha` is not derivable for `end_mutBorrow`, because
      a hard mutable borrow may legitimately retain a value that still holds
      hard obligations (with the borrow graph cyclic there need not be a hard
      borrow whose retained value is hard-free).

    The bound is what `Env.ReorgInvariant.runHard`'s measure needs, and
    `NoHardPending` follows from it whenever the source has it.

    The enclosing-shared-loan index `Α` is quantified **inside** the definition,
    like `Value.MutLoanLinked`'s: it is fixed by the value the restored sequence
    is read from (`∅` under a mutable borrow, the ambient index under a virtual
    mutable loan), so no caller can name it, and the arity of the predicate is
    left unchanged. The well-formedness of the restored value is at the
    permissive mode because that is what `transportSubtypeSequenceBackward`
    concludes at, and `Env.ReorgInvariant` runs at that mode anyway. -/
def RestoredSequenceAt
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γ' : BC.LftCtx)
    (Ω : Env) (Α : BC.LftSet) (source : Value)
    (τ_f : BC.Ty) (τs : List BC.Ty) : Prop :=
  ∃ value : Value,
    subtypedValSequence D Δ Γ Α Ω.loanSet source
      (τ_f :: τs) value ∧
    value.toBC = latestFuture τ_f τs ∧
    value.WellFormed D Δ Γ Α true ∧
    value.AllValidLifetimes Γ' ∧
    (∀ Alpha : Finset Lifetime,
      (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
      value.hardCount Alpha ≤ source.hardCount Alpha) ∧
    SequenceLinks D Δ Γ Ω.loanSet source value ∧
    source.ACKept value

/-- The index-existential form, for consumers that never have to name the
    index. It is definitionally `∃ Α, RestoredSequenceAt … Α …`, so an existing
    destructuring of the seven fields under one extra binder is unchanged. -/
def RestoredSequence
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γ' : BC.LftCtx)
    (Ω : Env) (source : Value)
    (τ_f : BC.Ty) (τs : List BC.Ty) : Prop :=
  ∃ Α : BC.LftSet, RestoredSequenceAt D Δ Γ Γ' Ω Α source τ_f τs
/-- A mutable loan is a *leaf*, so the path of a mutable loan and the path of a
    mutable borrow in the same environment are never merely comparable: they are
    either disjoint, or the loan lies strictly *inside* the borrow, below its
    `deref`.

    This is the general path fact `Env.WellFormed.mlToMb`'s documentation refers
    to. Recursive ADTs make the borrow graph possibly cyclic, so `mlToMb` and
    `mbToMl` do not claim disjointness themselves; a consumer that needs to
    pick between `ReorgEnd-MutableBorrow-Kill` (disjoint) and
    `ReorgEnd-MutableBorrow-Cyclic` (nested) gets the two alternatives here. -/
theorem EnvRead.mutLoan_disjoint_or_inside {Ω : Env} {π_l π_b : Path}
    {vis : Bool} {ℓ ℓ_b : LoanId} {α₀ α_l α_b₀ : Lifetime}
    {α : Option Lifetime} {τ_f τ_p_0 τ_p : BC.Ty}
    {τs : List BC.Ty} {v_c : Value}
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ_b α_b₀ α τ_p_0 τ_p v_c)) :
    Path.Disjoint π_l π_b ∨
      Path.IsPrefix (π_b ++ [PathElem.deref]) π_l := by
  obtain ⟨pos_l, P_l⟩ := π_l
  obtain ⟨pos_b, P_b⟩ := π_b
  by_cases hpos : pos_l = pos_b
  · subst hpos
    rcases Classical.em (P_l <+: P_b) with ⟨Q, hQ⟩ | hnotlb
    · -- the borrow would be reachable *from* the loan, which is a leaf
      subst hQ
      obtain ⟨w, hw, hinner⟩ := EnvRead.split hborrow
      obtain rfl : w = Value.mutLoan vis ℓ α₀ α_l τ_f τs :=
        EnvRead.det hw hloan
      cases hinner with
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv => cases hv
      | base hpath hvalue => simp at hvalue
      | var hvalue _ _ => simp at hvalue
      | derefBox hvalue _ _ => simp at hvalue
      | derefMutBorrow hvalue _ _ => simp at hvalue
      | pinnedMutBorrow hvalue _ _ => simp at hvalue
      | cyclicMutBorrow hvalue _ _ => simp at hvalue
      | virtualMutLoan hvalue _ _ => simp at hvalue
      | fakeMutLoan hvalue _ _ => simp at hvalue
      | bot hvalue _ _ => simp at hvalue
      | deadMutBorrow hvalue _ _ => simp at hvalue
      | deadShrBorrow hvalue _ _ => simp at hvalue
      | shrLoan hvalue _ _ => simp at hvalue
      | fieldTuple hvalue _ _ _ => simp at hvalue
      | fieldAdt hvalue _ _ _ => simp at hvalue
      | fieldVariants hvalue _ _ _ => simp at hvalue
      | ifThenElse hvalue _ _ => simp at hvalue
    · rcases Classical.em (P_b <+: P_l) with ⟨Q, hQ⟩ | hnotbl
      · -- the loan is reachable from the borrow: the first step is `deref`
        subst hQ
        obtain ⟨w, hw, hinner⟩ := EnvRead.split hloan
        obtain rfl : w = Value.mutBorrow ℓ_b α_b₀ α τ_p_0 τ_p v_c :=
          EnvRead.det hw hborrow
        cases Q with
        | nil =>
            cases hinner with
            | base _ hvalue => simp at hvalue
            | _ => simp only [reduceCtorEq] at *
        | cons e Q' =>
            cases hinner with
            | derefMutBorrow hvalue hpath _ =>
                obtain rfl : e = PathElem.deref := by
                  simp only [List.cons.injEq] at hpath
                  exact hpath.1
                exact Or.inr ⟨rfl, ⟨Q', by simp⟩⟩
            | base _ hvalue => simp at hvalue
            | _ => simp only [reduceCtorEq] at *
      · exact Or.inl ⟨fun h => hnotlb h.2, fun h => hnotbl h.2⟩
  · exact Or.inl ⟨fun h => hpos h.1, fun h => hpos h.1.symm⟩

/-- `EnvRead.mutLoan_disjoint_or_inside` for a pinned mutable borrow. -/
theorem EnvRead.mutLoan_disjoint_or_inside_pinned {Ω : Env} {π_l π_b : Path}
    {vis : Bool} {ℓ ℓ_b : LoanId} {α₀ α_l α_b₀ : Lifetime}
    {τ_f τ_p_0 τ_p τ_c : BC.Ty}
    {τs : List BC.Ty} {v_c : Value}
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hborrow : EnvRead Ω π_b (.pinnedMutBorrow ℓ_b α_b₀ β_c τ_p_0 τ_p τ_c v_c)) :
    Path.Disjoint π_l π_b ∨
      Path.IsPrefix (π_b ++ [PathElem.deref]) π_l := by
  obtain ⟨pos_l, P_l⟩ := π_l
  obtain ⟨pos_b, P_b⟩ := π_b
  by_cases hpos : pos_l = pos_b
  · subst hpos
    rcases Classical.em (P_l <+: P_b) with ⟨Q, hQ⟩ | hnotlb
    · -- the borrow would be reachable *from* the loan, which is a leaf
      subst hQ
      obtain ⟨w, hw, hinner⟩ := EnvRead.split hborrow
      obtain rfl : w = Value.mutLoan vis ℓ α₀ α_l τ_f τs :=
        EnvRead.det hw hloan
      cases hinner with
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv => cases hv
      | base hpath hvalue => simp at hvalue
      | var hvalue _ _ => simp at hvalue
      | derefBox hvalue _ _ => simp at hvalue
      | derefMutBorrow hvalue _ _ => simp at hvalue
      | pinnedMutBorrow hvalue _ _ => simp at hvalue
      | cyclicMutBorrow hvalue _ _ => simp at hvalue
      | virtualMutLoan hvalue _ _ => simp at hvalue
      | fakeMutLoan hvalue _ _ => simp at hvalue
      | bot hvalue _ _ => simp at hvalue
      | deadMutBorrow hvalue _ _ => simp at hvalue
      | deadShrBorrow hvalue _ _ => simp at hvalue
      | shrLoan hvalue _ _ => simp at hvalue
      | fieldTuple hvalue _ _ _ => simp at hvalue
      | fieldAdt hvalue _ _ _ => simp at hvalue
      | fieldVariants hvalue _ _ _ => simp at hvalue
      | ifThenElse hvalue _ _ => simp at hvalue
    · rcases Classical.em (P_b <+: P_l) with ⟨Q, hQ⟩ | hnotbl
      · -- the loan is reachable from the borrow: the first step is `deref`
        subst hQ
        obtain ⟨w, hw, hinner⟩ := EnvRead.split hloan
        obtain rfl : w = Value.pinnedMutBorrow ℓ_b α_b₀ β_c τ_p_0 τ_p τ_c v_c :=
          EnvRead.det hw hborrow
        cases Q with
        | nil =>
            cases hinner with
            | base _ hvalue => simp at hvalue
            | _ => simp only [reduceCtorEq] at *
        | cons e Q' =>
            cases hinner with
            | pinnedMutBorrow hvalue hpath _ =>
                obtain rfl : e = PathElem.deref := by
                  simp only [List.cons.injEq] at hpath
                  exact hpath.1
                exact Or.inr ⟨rfl, ⟨Q', by simp⟩⟩
            | base _ hvalue => simp at hvalue
            | _ => simp only [reduceCtorEq] at *
      · exact Or.inl ⟨fun h => hnotlb h.2, fun h => hnotbl h.2⟩
  · exact Or.inl ⟨fun h => hpos h.1, fun h => hpos h.1.symm⟩

/-- The deterministic form: the restored sequence is reported at the index the
    well-formedness descent reaches at the loan's own path, `Env.alphaAt`, which
    is exactly the index a write at that path will ask about. -/
theorem Env.ReorgInvariant.restore_mutBorrow_at {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hα₀ : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀))
    (hfuture : ∀ {vis : Bool} {π_l : Path} {α_l : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ v_c τ_f) :
    ∃ π_l vis α_l τ_f τs,
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) ∧
      (Path.Disjoint π_l π_b ∨
        Path.IsPrefix (π_b ++ [PathElem.deref]) π_l) ∧
      RestoredSequenceAt D Δ (Env.hctx (Γ.kill Alpha) Ω) (Γ.extend Ω.hidden []) Ω
        (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π_l) v_c τ_f τs := by
  obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel⟩ := hinv.wellFormed.mbToMlH hborrow
  have hdisj :
      Path.Disjoint π_l π_b ∨
        Path.IsPrefix (π_b ++ [PathElem.deref]) π_l :=
    EnvRead.mutLoan_disjoint_or_inside hloan hborrow
  have hfixed : α_l₀ = α₀ := hrel.1
  subst α_l₀
  have hcurrent : BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅ v_c.toBC τ_f :=
    hfuture hloan
  have hwfLoan :=
    Env.wellFormed_read_at (hD := hinv.wellFormed.declsWf) hinv.wellFormed.bindingsWf hloan
  have hseq :
      subtypeSequence D Δ (Env.hctx (Γ.kill Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π_l)
        v_c.toBC (τ_f :: τs) :=
    ⟨hcurrent.of_empty_alpha, hwfLoan.2.2.1⟩
  have hvalueWf :
      v_c.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π_l) true :=
    (Env.wellFormed_read_at (hD := hinv.wellFormed.declsWf) hinv.wellFormed.bindingsWf hborrow).2.2.2.1.change_alpha
      (fun _ hβ => Or.inl (BC.LftSet.dead_of_mem_filterLe hα₀ hβ))
      (fun η hη => (Env.hctx_live_mem_iff _ _ η).2 (Or.inr (hborrow.hidden_subset η hη)))
  have hvalueValid :=
    (hinv.allValid.read hborrow).2.2.2.2
  have hroot :=
    hborrow.append
      (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
  have hloanValid :=
    hinv.allValid.read hloan
  obtain ⟨v_f, hsequence, hto_f, hwf_f,
      hvalidOut, hclean_f, hkeep_f⟩ :=
    transportSubtypeSequenceBackward
      (hHL := fun η hη => (Env.hctx_live_mem_iff _ _ η).2 (Or.inr (hborrow.hidden_subset η hη)))
      (hAD := hborrow.mutBorrow_anchorsDead hinv.hiddenWf.2.2.2.2 hα₀)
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
    ⟨v_f, hsequence, by
        simpa [latestFuture] using hto_f,
      hwf_f, hvalidOut, hclean_f,
      hsequence.links hinv.wellFormed.declsWf hvalueWf (hborrow.hiddenLive_hctx _), hkeep_f⟩⟩

/-- `Env.ReorgInvariant.restore_mutBorrow_at` for a pinned mutable borrow, whose loan is given by
    `pinned_links`. -/
theorem Env.ReorgInvariant.restore_pinnedMutBorrow_at {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value}
    (hborrow : EnvRead Ω π_b
      (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c))
    (hα₀ : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀))
    (hfuture : ∀ {vis : Bool} {π_l : Path} {α_l : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ v_c τ_f) :
    ∃ π_l vis α_l τ_f τs,
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) ∧
      (Path.Disjoint π_l π_b ∨
        Path.IsPrefix (π_b ++ [PathElem.deref]) π_l) ∧
      RestoredSequenceAt D Δ (Env.hctx (Γ.kill Alpha) Ω) (Γ.extend Ω.hidden []) Ω
        (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π_l) v_c τ_f τs := by
  obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, -, -⟩ := hinv.pinnedLinks.at_hctx hborrow
  have hdisj :
      Path.Disjoint π_l π_b ∨
        Path.IsPrefix (π_b ++ [PathElem.deref]) π_l :=
    EnvRead.mutLoan_disjoint_or_inside_pinned hloan hborrow
  have hcurrent : BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅ v_c.toBC τ_f :=
    hfuture hloan
  have hwfLoan :=
    Env.wellFormed_read_at (hD := hinv.wellFormed.declsWf) hinv.wellFormed.bindingsWf hloan
  have hseq :
      subtypeSequence D Δ (Env.hctx (Γ.kill Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π_l)
        v_c.toBC (τ_f :: τs) :=
    ⟨hcurrent.of_empty_alpha, hwfLoan.2.2.1⟩
  have hvalueWf :
      v_c.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π_l) true :=
    (Env.wellFormed_read_at (hD := hinv.wellFormed.declsWf) hinv.wellFormed.bindingsWf hborrow).2.2.2.1.change_alpha
      (fun _ hβ => Or.inl (BC.LftSet.dead_of_mem_filterLe hα₀ hβ))
      (fun η hη => (Env.hctx_live_mem_iff _ _ η).2 (Or.inr (hborrow.hidden_subset η hη)))
  have hvalueValid :=
    (hinv.allValid.read hborrow).2.2.2.2.2
  have hroot :=
    hborrow.append
      (Read.pinnedMutBorrow rfl rfl (Read.base rfl rfl))
  have hloanValid :=
    hinv.allValid.read hloan
  obtain ⟨v_f, hsequence, hto_f, hwf_f,
      hvalidOut, hclean_f, hkeep_f⟩ :=
    transportSubtypeSequenceBackward
      (hHL := fun η hη => (Env.hctx_live_mem_iff _ _ η).2 (Or.inr (hborrow.hidden_subset η hη)))
      (hAD := hborrow.pinnedMutBorrow_anchorsDead hinv.hiddenWf.2.2.2.2 hα₀)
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
    ⟨v_f, hsequence, by
        simpa [latestFuture] using hto_f,
      hwf_f, hvalidOut, hclean_f,
      hsequence.links hinv.wellFormed.declsWf hvalueWf (hborrow.hiddenLive_hctx _), hkeep_f⟩⟩

/-- The index-existential form of `Env.ReorgInvariant.restore_mutBorrow_at`. -/
theorem Env.ReorgInvariant.restore_mutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hα₀ : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀))
    (hfuture : ∀ {vis : Bool} {π_l : Path} {α_l : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ v_c τ_f) :
    ∃ π_l vis α_l τ_f τs,
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) ∧
      (Path.Disjoint π_l π_b ∨
        Path.IsPrefix (π_b ++ [PathElem.deref]) π_l) ∧
      RestoredSequence D Δ (Env.hctx (Γ.kill Alpha) Ω) (Γ.extend Ω.hidden []) Ω v_c τ_f τs := by
  obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, hdisj, hrestored⟩ :=
    hinv.restore_mutBorrow_at hborrow hα₀ hfuture
  exact ⟨π_l, vis, α_l, τ_f, τs, hloan, hdisj, _, hrestored⟩

private theorem Env.ReorgInvariant.restore_virtualMutLoan_at_of_kill_eq {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {α₀ α : Lifetime}
    {v : Value} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hread : EnvRead Ω π
      (.virtualMutLoan α₀ α v τ_f τs))
    (hkill : (Env.hctx (Γ.kill Alpha) Ω).killOpt (some α₀) =
      Env.hctx (Γ.kill Alpha) Ω) :
    RestoredSequenceAt D Δ (Env.hctx (Γ.kill Alpha) Ω) (Γ.extend Ω.hidden []) Ω
      (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π) v τ_f τs := by
  have hwf :=
    Env.wellFormed_read_at (hD := hinv.wellFormed.declsWf) hinv.wellFormed.bindingsWf hread
  have hsub_v := hwf.2.2.1
  rw [hkill] at hsub_v
  have hseq :
      subtypeSequence D Δ (Env.hctx (Γ.kill Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π)
        v.toBC (τ_f :: τs) :=
    ⟨hsub_v, hwf.2.2.2.1⟩
  have hvalid :=
    hinv.allValid.read hread
  have hroot :=
    hread.append
      (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨v_f, hsequence, hto_f, hwf_f,
      hvalidOut, hclean_f, hkeep_f⟩ :=
    transportSubtypeSequenceBackward
      (hHL := fun η hη => (Env.hctx_live_mem_iff _ _ η).2 (Or.inr (hread.hidden_subset η hη)))
      (hAD := hkill ▸ (hread.anchorsContained hinv.hiddenWf.2.2.2.2).1)
      hinv.wellFormed.declsWf
      (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet)
      Finset.Subset.rfl hroot.loanSet_subset
      hwf.1 rfl
      hvalid.2.2.1
      (by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hvalid.2.2.2.1
        · exact hvalid.2.2.2.2 t ht)
      hseq
  exact ⟨v_f, hsequence, by
      simpa [latestFuture] using hto_f,
    hwf_f, hvalidOut, hclean_f,
    hsequence.links hinv.wellFormed.declsWf hwf.1 (hread.hiddenLive_hctx _), hkeep_f⟩

/-- The deterministic form of `Env.ReorgInvariant.restore_virtualMutLoan`. -/
theorem Env.ReorgInvariant.restore_virtualMutLoan_at {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {α₀ α : Lifetime}
    {v : Value} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hread : EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs))
    (hα₀ : α₀ ∈ Alpha) (hhid : α₀ ∉ Ω.hidden) :
    RestoredSequenceAt D Δ (Env.hctx (Γ.kill Alpha) Ω) (Γ.extend Ω.hidden []) Ω
      (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π) v τ_f τs := by
  apply hinv.restore_virtualMutLoan_at_of_kill_eq hread
  have hd : BC.LftDead (Γ.kill Alpha) (some α₀) := BC.LftCtx.dead_killSet hα₀
  refine BC.LftCtx.kill_eq_of_dead (.dead rfl fun h => ?_)
  rcases (Env.hctx_live_mem_iff _ _ _).1 h with h | h
  · exact hd.not_live h
  · exact hhid h

/-- Target-death form, also covering predecessors outside the original seeds. -/
theorem Env.ReorgInvariant.restore_virtualMutLoan_at_dead {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {α₀ α : Lifetime}
    {v : Value} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hread : EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs))
    (hdead : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀)) :
    RestoredSequenceAt D Δ (Env.hctx (Γ.kill Alpha) Ω) (Γ.extend Ω.hidden []) Ω
      (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π) v τ_f τs :=
  hinv.restore_virtualMutLoan_at_of_kill_eq hread (BC.LftCtx.kill_eq_of_dead hdead)

/-- The index-existential form of
    `Env.ReorgInvariant.restore_virtualMutLoan_at`. -/
theorem Env.ReorgInvariant.restore_virtualMutLoan {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {α₀ α : Lifetime}
    {v : Value} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hread : EnvRead Ω π
      (.virtualMutLoan α₀ α v τ_f τs))
    (hα₀ : α₀ ∈ Alpha) (hhid : α₀ ∉ Ω.hidden) :
    RestoredSequence D Δ (Env.hctx (Γ.kill Alpha) Ω) (Γ.extend Ω.hidden []) Ω v τ_f τs :=
  ⟨_, hinv.restore_virtualMutLoan_at hread hα₀ hhid⟩

theorem Env.ReorgInvariant.restore_virtualMutLoan_dead {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {α₀ α : Lifetime}
    {v : Value} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hread : EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs))
    (hdead : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀)) :
    RestoredSequence D Δ (Env.hctx (Γ.kill Alpha) Ω) (Γ.extend Ω.hidden []) Ω v τ_f τs :=
  ⟨_, hinv.restore_virtualMutLoan_at_dead hread hdead⟩

/-- Restore an ordinary borrow's actual no-hard current at its partner loan's
    observer index, retaining exact sequence and linkage guarantees. -/
theorem Env.ReorgInvariant.restore_mutBorrow_at_noHard {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hα₀ : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀))
    (hfuture : ∀ {vis : Bool} {π_l : Path} {α_l : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ v_c τ_f)
    (hnh : v_c.NoHardPendingIn (Env.hctx (Γ.kill Alpha) Ω)) :
    ∃ π_l vis α_l τ_f τs,
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) ∧
      (Path.Disjoint π_l π_b ∨ Path.IsPrefix (π_b ++ [PathElem.deref]) π_l) ∧
      RestoredSequenceAt D Δ (Env.hctx (Γ.kill Alpha) Ω) (Γ.extend Ω.hidden []) Ω
        (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π_l) v_c τ_f τs := by
  obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hloan, hrel⟩ := hinv.wellFormed.mbToMlH hborrow
  have hfixed : α_l₀ = α₀ := hrel.1
  subst α_l₀
  have hwLoan := Env.wellFormed_read_at (hD := hinv.wellFormed.declsWf) hinv.wellFormed.bindingsWf hloan
  have hwCurrent : v_c.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π_l) true :=
    (Env.wellFormed_read_at (hD := hinv.wellFormed.declsWf) hinv.wellFormed.bindingsWf hborrow).2.2.2.1.change_alpha
      (fun _ hβ => Or.inl (BC.LftSet.dead_of_mem_filterLe hα₀ hβ))
      (fun η hη => (Env.hctx_live_mem_iff _ _ η).2 (Or.inr (hborrow.hidden_subset η hη)))
  have hseq : subtypeSequence D Δ (Env.hctx (Γ.kill Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π_l)
      v_c.toBC (τ_f :: τs) := ⟨(hfuture hloan).of_empty_alpha, hwLoan.2.2.1⟩
  have hlLoan := hinv.allValid.read hloan
  have hroot := hborrow.append (.derefMutBorrow rfl rfl (.base rfl rfl))
  obtain ⟨out, hs, ht, hw, hl, hc, hkept⟩ := transportNoHardSubtypeSequenceBackwardKept (hHL := (hborrow.hiddenLive_hctx _))
    (hAD := hborrow.mutBorrow_anchorsDead hinv.hiddenWf.2.2.2.2 hα₀)
    hinv.wellFormed.declsWf (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet)
    Finset.Subset.rfl hroot.loanSet_subset hwCurrent hnh
    rfl (hinv.allValid.read hborrow).2.2.2.2
    (by
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact hlLoan.2.2.1
      · exact hlLoan.2.2.2 τ hτ) hseq
  exact ⟨π_l, vis, α_l, τ_f, τs, hloan,
    EnvRead.mutLoan_disjoint_or_inside hloan hborrow, out, hs,
    by simpa [latestFuture] using ht, hw, hl, hc,
    hs.links hinv.wellFormed.declsWf hwCurrent (hborrow.hiddenLive_hctx _), hkept.2⟩

/-- The virtual-loan hard-ending caller already supplies this no-hard current
    certificate; its original and checking lifetime contexts stay separate. The fields of
    `RestoredSequenceAt` but the last, and the restored value keeps the folded values of `v`
    (`Value.FoldsKept`) and its contained fold anchors (`Value.ACKept`). -/
theorem Env.ReorgInvariant.restore_virtualMutLoan_at_dead_noHard {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {α₀ α : Lifetime} {v : Value} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hread : EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs))
    (hdead : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀))
    (hnh : v.NoHardPendingIn (Env.hctx (Γ.kill Alpha) Ω)) :
    ∃ value : Value,
      subtypedValSequence D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π) Ω.loanSet v (τ_f :: τs) value ∧
      value.toBC = latestFuture τ_f τs ∧
      value.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π) true ∧
      value.AllValidLifetimes (Γ.extend Ω.hidden []) ∧
      (∀ Alpha' : Finset Lifetime,
        (∀ α ∈ Alpha', BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α)) →
        value.hardCount Alpha' ≤ v.hardCount Alpha') ∧
      SequenceLinks D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω.loanSet v value ∧
      v.FoldsKept D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π) value ∧
      v.ACKept value := by
  have hw := Env.wellFormed_read_at (hD := hinv.wellFormed.declsWf) hinv.wellFormed.bindingsWf hread
  have htype := hw.2.2.1
  rw [BC.LftCtx.kill_eq_of_dead hdead] at htype
  have hseq : subtypeSequence D Δ (Env.hctx (Γ.kill Alpha) Ω) (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π) v.toBC (τ_f :: τs) :=
    ⟨htype, hw.2.2.2.1⟩
  have hl := hinv.allValid.read hread
  have hroot := hread.append (.virtualMutLoan rfl rfl (.base rfl rfl))
  obtain ⟨out, hs, ht, hw', hl', hc, hkept⟩ := transportNoHardSubtypeSequenceBackwardKept
    (hHL := (hread.hiddenLive_hctx _))
    (hAD := BC.LftCtx.kill_eq_of_dead hdead ▸ (hread.anchorsContained hinv.hiddenWf.2.2.2.2).1)
    hinv.wellFormed.declsWf (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet)
    Finset.Subset.rfl hroot.loanSet_subset hw.1 hnh rfl
    hl.2.2.1
    (by
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact hl.2.2.2.1
      · exact hl.2.2.2.2 τ hτ) hseq
  exact ⟨out, hs, by simpa [latestFuture] using ht, hw', hl', hc,
    hs.links hinv.wellFormed.declsWf hw.1 (hread.hiddenLive_hctx _), hkept.1, hkept.2⟩

end BorrowCheck.LLBCA

end
