import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Pending
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Lift
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Endable
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SequenceLinks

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
    {Alpha : Finset Lifetime} {vs : List Value}
    (h : Values.noLifetimeFor Alpha vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].noLifetimeFor Alpha := by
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

private theorem subtypedValSequence.links (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value} {τs : List BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hwf : source.WellFormed D Δ Γ)
    (hseq : subtypedValSequence D Δ Γ Λ source τs target) :
    SequenceLinks D Δ Γ Λ source target := by
  obtain ⟨vl, hlen, hfirst, hlast, hsubs, htos⟩ :=
    subtypedValSequence.exists_chain hseq
  have hwfChain : ∀ i (hi : i < vl.length),
      vl[i].WellFormed D Δ Γ := by
    intro i
    induction i with
    | zero => intro _; rw [hfirst]; exact hwf
    | succ i ihi =>
        intro hi
        exact Value.WellFormed.subtype hD (ihi (by omega))
          (hsubs i (by omega))
  have hwfGetD : ∀ i, i < τs.length →
      (vl[i]?.getD default).WellFormed D Δ Γ := by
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
        (hsubs' i hi).mutLoanTargets hD (hwfGetD i hi))
    mutLoanOrigins := Value.MutLoanOrigins.chain
      hfirst' hlast' (fun i hi =>
        (hsubs' i hi).mutLoanOrigins hD (hwfGetD i hi))
    mutBorrowTargets := Value.MutBorrowTargets.chain
      hfirst' hlast' (fun i hi =>
        (hsubs' i hi).mutBorrowTargets hD (hwfGetD i hi))
    mutBorrowOrigins := Value.MutBorrowOrigins.chain
      hfirst' hlast' (fun i hi => (hsubs' i hi).mutBorrowOrigins)
    sharedLoanTargets := Value.SharedLoanTargets.chain
      hfirst' hlast'
        (fun i hi => (hsubs' i hi).sharedLoanTargets hΓ)
    sharedLoanOriginsOrFresh :=
      Value.SharedLoanOriginsOrFresh.chain
        hfirst' hlast'
          (fun i hi => (hsubs' i hi).sharedLoanOriginsOrFresh)
    sharedBorrowOrigins := Value.SharedBorrowOrigins.chain hD hwf
      hfirst' hlast' (fun i hi =>
        (hsubs' i hi).sharedBorrowOrigins hD (hwfGetD i hi))
    cyclicLinks := Value.CyclicLinks.chain
      hfirst' hlast' (fun i hi => (hsubs' i hi).cyclicLinks)
  }

theorem Value.AllValidLifetimes.mutLoansLive_killSet
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
    ∀ {v : Value}, v.AllValidLifetimes Γ →
      v.noLifetimeFor Alpha →
      v.MutLoansLive (Γ.killSet Alpha) := by
  intro v hall hnone
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit =>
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
        exact ⟨hall.2.1, hnone.2⟩
    | mutBorrow ℓ α₀ α τ_p w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2.2.2 hnone.2.2 rfl
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none => trivial
        | some w =>
            simp only [Value.noLifetimeFor] at hnone
            change w.MutLoansLive (Γ.killSet Alpha)
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hall.2.2.2 hnone.2 rfl
    | cyclicMutLoan vis ℓ α τ_f τs =>
        trivial
    | cyclicMutBorrow ℓ β τ_p τ_c w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2.2.2 hnone.2 rfl
    | virtualMutLoan α₀ α w τ_f τs =>
        simp only [Value.noLifetimeFor] at hnone
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2.2.1 hnone.2.2 rfl
    | fakeMutLoan α w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2 hnone.2 rfl
    | shrLoan ℓ α w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2 hnone.2 rfl
    | shrBorrow =>
        trivial
    | deadShrBorrow α τ inner =>
        cases inner with
        | none => trivial
        | some w =>
            simp only [Value.noLifetimeFor] at hnone
            change w.MutLoansLive (Γ.killSet Alpha)
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hall.2.2 hnone.2 rfl
    | box w =>
        simp only [Value.noLifetimeFor] at hnone
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall hnone rfl
    | bot inner τ =>
        cases inner with
        | none => trivial
        | some w =>
            simp only [Value.noLifetimeFor] at hnone
            change w.MutLoansLive (Γ.killSet Alpha)
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hall hnone rfl
    | adt T n? cons αs τs vs =>
        simp only [Value.noLifetimeFor] at hnone
        exact Values.MutLoansLive.of_get (fun i hi =>
          ih vs[i].depth (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp [Value.depth] at hdepth ⊢
            omega)
            (Values.AllValidLifetimes.get hall.2.2 i hi)
            (Values.noLifetimeFor_get hnone i hi) rfl)

theorem Value.AllValidLifetimes.mutLoansLive_killSet_of_noHard
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
    ∀ {v : Value}, v.AllValidLifetimes Γ →
      v.NoHardPending Alpha →
      v.MutLoansLive (Γ.killSet Alpha) := by
  intro v hall hhard
  induction hdepth : v.depth using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit =>
        trivial
    | var name v =>
        simp only [Value.AllValidLifetimes, Value.NoHardPending] at hall hhard
        exact ih (v := v) v.depth (by
          simp only [Value.depth, Value.var.sizeOf_spec] at hdepth ⊢
          omega) hall hhard rfl
    | tuple vs =>
        exact Values.MutLoansLive.of_get (fun i hi =>
          ih vs[i].depth (by
            have hlt := Value.getElem_size_lt vs i hi
            simp at hlt
            simp [Value.depth] at hdepth ⊢
            omega)
            (Values.AllValidLifetimes.get hall i hi)
            (Values.NoHardPending.get hhard i hi) rfl)
    | mutLoan vis ℓ α₀ α τ_f τs =>
        exact ⟨hall.2.1, hhard.2⟩
    | mutBorrow ℓ α₀ α τ_p w =>
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2.2.2 hhard.2 rfl
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none => trivial
        | some w =>
            change w.MutLoansLive (Γ.killSet Alpha)
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hall.2.2.2 hhard rfl
    | cyclicMutLoan vis ℓ α τ_f τs =>
        trivial
    | cyclicMutBorrow ℓ β τ_p τ_c w =>
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2.2.2 hhard rfl
    | virtualMutLoan α₀ α w τ_f τs =>
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2.2.1 hhard.2.2 rfl
    | fakeMutLoan α w =>
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2 hhard rfl
    | shrLoan ℓ α w =>
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall.2 hhard rfl
    | shrBorrow =>
        trivial
    | deadShrBorrow α τ inner =>
        cases inner with
        | none => trivial
        | some w =>
            change w.MutLoansLive (Γ.killSet Alpha)
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hall.2.2 hhard rfl
    | box w =>
        change w.MutLoansLive (Γ.killSet Alpha)
        exact ih w.depth (by
          simp [Value.depth] at hdepth ⊢
          omega) hall hhard rfl
    | bot inner τ =>
        cases inner with
        | none => trivial
        | some w =>
            change w.MutLoansLive (Γ.killSet Alpha)
            exact ih w.depth (by
              simp [Value.depth] at hdepth ⊢
              omega) hall hhard rfl
    | adt T n? cons αs τs vs =>
        exact Values.MutLoansLive.of_get (fun i hi =>
          ih vs[i].depth (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp [Value.depth] at hdepth ⊢
            omega)
            (Values.AllValidLifetimes.get hall.2.2 i hi)
            (Values.NoHardPending.get hhard i hi) rfl)

private theorem BC.LftCtx.killSet_kill_pending
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime}
    (hα : α = none ∨ BC.LftMem α Alpha) :
    (Γ.killSet Alpha).kill α = Γ.killSet Alpha := by
  cases α with
  | none => rfl
  | some α =>
      have hmem : α ∈ Alpha := by
        rcases hα with hnone | hmem
        · simp at hnone
        · exact hmem
      cases Γ
      simp [BC.LftCtx.killSet, BC.LftCtx.kill, hmem]

def RestoredSequence
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γ' : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (source : Value)
    (τ_f : BC.Value) (τs : List BC.Value) : Prop :=
  ∃ value,
    subtypedValSequence D Δ Γ Ω.loanSet source
      (τ_f :: τs) value ∧
    ToBC value (latestFuture τ_f τs) ∧
    value.WellFormed D Δ Γ ∧
    value.MutLoansLive Γ ∧
    value.AllValidLifetimes Γ' ∧
    value.NoHardPending Alpha ∧
    SequenceLinks D Δ Γ Ω.loanSet source value
/-- A mutable loan is a *leaf*, so the path of a mutable loan and the path of a
    mutable borrow in the same environment are never merely comparable: they are
    either disjoint, or the loan lies strictly *inside* the borrow, below its
    `deref`.

    This is the general path fact `Env.WellFormed.mlToMb`'s documentation refers
    to.  Since recursive ADTs made the borrow graph possibly cyclic, `mlToMb` and
    `mbToMl` no longer claim disjointness themselves; a consumer that needs to
    pick between `ReorgEnd-MutableBorrow-Kill` (disjoint) and
    `ReorgEnd-MutableBorrow-Cyclic` (nested) gets the two alternatives here. -/
theorem EnvRead.mutLoan_disjoint_or_inside {Ω : Env} {π_l π_b : BC.Path}
    {vis : Bool} {ℓ ℓ_b : LoanId} {α₀ α_l α_b₀ : Lifetime}
    {α : Option Lifetime} {τ_f τ_p : BC.Value}
    {τs : List BC.Value} {v_c : Value}
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ_b α_b₀ α τ_p v_c)) :
    BC.Path.Disjoint π_l π_b ∨
      BC.Path.IsPrefix (π_b ++ [BC.PathElem.deref]) π_l := by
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
      | base hpath hvalue => simp at hvalue
      | var hvalue _ _ => simp at hvalue
      | derefBox hvalue _ _ => simp at hvalue
      | derefMutBorrow hvalue _ _ => simp at hvalue
      | deadMutBorrow hvalue _ _ => simp at hvalue
      | cyclicMutBorrow hvalue _ _ => simp at hvalue
      | deadShrBorrow hvalue _ _ => simp at hvalue
      | virtualMutLoan hvalue _ _ => simp at hvalue
      | fakeMutLoan hvalue _ _ => simp at hvalue
      | bot hvalue _ _ => simp at hvalue
      | shrLoan hvalue _ _ => simp at hvalue
      | fieldTuple hvalue _ _ _ => simp at hvalue
      | fieldAdt hvalue _ _ _ => simp at hvalue
    · rcases Classical.em (P_b <+: P_l) with ⟨Q, hQ⟩ | hnotbl
      · -- the loan is reachable from the borrow: the first step is `deref`
        subst hQ
        obtain ⟨w, hw, hinner⟩ := EnvRead.split hloan
        obtain rfl : w = Value.mutBorrow ℓ_b α_b₀ α τ_p v_c :=
          EnvRead.det hw hborrow
        cases Q with
        | nil =>
            cases hinner with
            | base _ hvalue => simp at hvalue
            | _ => simp_all
        | cons e Q' =>
            cases hinner with
            | derefMutBorrow hvalue hpath _ =>
                obtain rfl : e = BC.PathElem.deref := by
                  simp only [List.cons.injEq] at hpath
                  exact hpath.1
                exact Or.inr ⟨rfl, ⟨Q', by simp⟩⟩
            | base _ hvalue => simp at hvalue
            | _ => simp_all
      · exact Or.inl ⟨fun h => hnotlb h.2, fun h => hnotbl h.2⟩
  · exact Or.inl ⟨fun h => hpos h.1, fun h => hpos h.1.symm⟩

theorem Env.ReorgInvariant.restore_mutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b : BC.Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p v_c))
    (hfuture : ∀ {vis : Bool} {π_l : BC.Path} {α_l : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      HasType D Δ (Γ.killSet Alpha) v_c τ_f)
    (hhard : v_c.NoHardPending Alpha) :
    ∃ π_l vis α_l τ_f τs,
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) ∧
      (BC.Path.Disjoint π_l π_b ∨
        BC.Path.IsPrefix (π_b ++ [BC.PathElem.deref]) π_l) ∧
      RestoredSequence D Δ (Γ.killSet Alpha) Γ Alpha Ω v_c τ_f τs := by
  obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel⟩ := hinv.2.2.2.2.2.1.mbToMl hborrow
  have hdisj :
      BC.Path.Disjoint π_l π_b ∨
        BC.Path.IsPrefix (π_b ++ [BC.PathElem.deref]) π_l :=
    EnvRead.mutLoan_disjoint_or_inside hloan hborrow
  have hfixed : α_l₀ = α₀ := hrel.1
  subst α_l₀
  obtain ⟨τ_c, hto_c, hcurrent⟩ := hfuture hloan
  have hseq :
      subtypeSequence D Δ (Γ.killSet Alpha)
        τ_c (τ_f :: τs) :=
    ⟨hcurrent,
      (hinv.2.2.2.2.2.1.wellFormed_read hloan).2.2.1⟩
  have hvalueWf :=
    (hinv.2.2.2.2.2.1.wellFormed_read hborrow).2.2.1
  have hvalueValid :=
    (hinv.2.2.2.1.read hborrow).2.2.2
  have hroot :=
    hborrow.append
      (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
  have hloanValid :=
    hinv.2.2.2.1.read hloan
  obtain ⟨v_f, hsequence, hto_f, hwf_f,
      hvalidOut, hclean_f⟩ :=
    transportSubtypeSequenceBackward
      hinv.2.2.2.2.2.1.declsWf
      (BC.IsEndableLftGroup.killSet_wellFormed
        hinv.2.1 hinv.1)
      (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet)
      Finset.Subset.rfl hroot.loanSet_subset
      hvalueWf hto_c
      (BC.LftCtx.UpClosed.killSet Alpha hinv.1.2)
      (fun _ hx => hx.1) hvalueValid
      (by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hloanValid.2.2.1
        · exact hloanValid.2.2.2 t ht)
      hseq
  have hkillWf :=
    BC.IsEndableLftGroup.killSet_wellFormed
      hinv.2.1 hinv.1
  have hcleanOut : v_f.NoHardPending Alpha :=
    hclean_f Alpha hhard
      (fun δ hδ => BC.LftCtx.dead_killSet hδ)
  /- The transport no longer reports `MutLoansLive`, because it may answer a BC
     step by hiding a loan. It is recovered here from the transported value's own
     validity in `Γ` together with the absence of hard pending obligations: a loan
     that survives in `Γ.killSet Alpha` mentions no lifetime of `Alpha`, so it is
     still live there. -/
  have hml_f : v_f.MutLoansLive (Γ.killSet Alpha) :=
    hvalidOut.mutLoansLive_killSet_of_noHard hcleanOut
  exact ⟨π_l, vis, α_l, τ_f, τs, hloan, hdisj,
    ⟨v_f, hsequence, by
        simpa [latestFuture] using hto_f,
      hwf_f, hml_f, hvalidOut, hcleanOut,
      hsequence.links hinv.2.2.2.2.2.1.declsWf hkillWf hvalueWf⟩⟩

theorem Env.ReorgInvariant.restore_virtualMutLoan {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : BC.Path} {α₀ α : Lifetime}
    {v : Value} {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π
      (.virtualMutLoan α₀ α v τ_f τs))
    (hα₀ : α₀ ∈ Alpha)
    (hhard : v.NoHardPending Alpha) :
    RestoredSequence D Δ (Γ.killSet Alpha) Γ Alpha Ω v τ_f τs := by
  have hwf :=
    hinv.2.2.2.2.2.1.wellFormed_read hread
  obtain ⟨τ_v, hto_v, hsub_v⟩ := hwf.2.2.1
  have hkill :
      (Γ.killSet Alpha).kill (some α₀) =
        Γ.killSet Alpha :=
    BC.LftCtx.killSet_kill_pending (Or.inr hα₀)
  rw [hkill] at hsub_v
  have hseq :
      subtypeSequence D Δ (Γ.killSet Alpha)
        τ_v (τ_f :: τs) :=
    ⟨hsub_v, hwf.2.2.2.1⟩
  have hvalid :=
    hinv.2.2.2.1.read hread
  have hroot :=
    hread.append
      (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨v_f, hsequence, hto_f, hwf_f,
      hvalidOut, hclean_f⟩ :=
    transportSubtypeSequenceBackward
      hinv.2.2.2.2.2.1.declsWf
      (BC.IsEndableLftGroup.killSet_wellFormed
        hinv.2.1 hinv.1)
      (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet)
      Finset.Subset.rfl hroot.loanSet_subset
      hwf.1 hto_v
      (BC.LftCtx.UpClosed.killSet Alpha hinv.1.2)
      (fun _ hx => hx.1) hvalid.2.2.1
      (by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hvalid.2.2.2.1
        · exact hvalid.2.2.2.2 t ht)
      hseq
  have hkillWf :=
    BC.IsEndableLftGroup.killSet_wellFormed
      hinv.2.1 hinv.1
  have hcleanOut : v_f.NoHardPending Alpha :=
    hclean_f Alpha hhard
      (fun δ hδ => BC.LftCtx.dead_killSet hδ)
  /- As in `restore_mutBorrow`: recover `MutLoansLive` from the transported
     value's validity in `Γ` and its lack of hard pending obligations. -/
  have hml_f : v_f.MutLoansLive (Γ.killSet Alpha) :=
    hvalidOut.mutLoansLive_killSet_of_noHard hcleanOut
  exact ⟨v_f, hsequence, by
      simpa [latestFuture] using hto_f,
    hwf_f, hml_f, hvalidOut, hcleanOut,
    hsequence.links hinv.2.2.2.2.2.1.declsWf hkillWf hwf.1⟩

end BorrowCheck.LLBCA
