module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.VarFrozenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Typing.WeakViewWellFormed
public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveGiveBack
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformVirtualToFake
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Restore
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.LocalCleanup
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.CyclicPair
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.CheckedTrace
public import BorrowCheck.LLBCA.Proofs.WfCtxP3
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.KillStepAnchored

@[expose] public section

namespace BorrowCheck.LLBCA

open scoped Classical

private theorem BC.Ty.EndLifetimes.shrBorrow_none_left
    {Ξ : BC.LftCtx} {α : Option Lifetime}
    {τ target : BC.Ty}
    (hdead : BC.LftDead Ξ α)
    (h : BC.Ty.EndLifetimes D Ξ
      (.shrBorrow α τ) target) :
    BC.Ty.EndLifetimes D Ξ
      (.shrBorrow none τ) target := by
  cases h with
  | symbolic hv | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv => cases hv
  | var hsource htarget => cases hsource
  | shrBorrowDead hsource htarget hdead' hinner =>
      injection hsource with hα hτ
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hτ htarget
      exact .shrBorrowDead (α := none) rfl rfl (.emptyDead rfl) hinner
  | shrBorrowLive hsource htarget hnot hinner =>
      injection hsource with hα
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα
      exact (hnot.not_dead hdead).elim
  | lit hsource htarget => cases hsource
  | fnPtr hsource => cases hsource
  | tuple hsource htarget hlen hcomponents => cases hsource
  | mutBorrowDead hsource htarget hmem' hp hc => cases hsource
  | mutBorrowLive hsource htarget hnot hp hc => cases hsource
  | mutLoanDead hsource htarget hmem' hinner => cases hsource
  | mutLoanLive hsource htarget hnot hinner => cases hsource
  | shrLoanDead hsource htarget hmem' hinner => cases hsource
  | shrLoanLive hsource htarget hnot hinner => cases hsource
  | box hsource htarget hinner => cases hsource
  | bot hsource htarget => cases hsource
  | adt | variants =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *

theorem BC.Ty.EndLifetimes.mutLoan_none_left
    {Ξ : BC.LftCtx} {α : Option Lifetime}
    {τ target : BC.Ty}
    (hdead : BC.LftDead Ξ α)
    (h : BC.Ty.EndLifetimes D Ξ
      (.mutLoan α τ) target) :
    BC.Ty.EndLifetimes D Ξ
      (.mutLoan none τ) target := by
  cases h with
  | symbolic hv | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv => cases hv
  | var hsource htarget => cases hsource
  | mutLoanDead hsource htarget hdead' hinner =>
      injection hsource with hα hτ
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hτ htarget
      exact .mutLoanDead (α := none) rfl rfl (.emptyDead rfl) hinner
  | mutLoanLive hsource htarget hnot hinner =>
      injection hsource with hα
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα
      exact (hnot.not_dead hdead).elim
  | lit hsource htarget => cases hsource
  | fnPtr hsource => cases hsource
  | tuple hsource htarget hlen hcomponents => cases hsource
  | mutBorrowDead hsource htarget hmem' hp hc => cases hsource
  | mutBorrowLive hsource htarget hnot hp hc => cases hsource
  | shrBorrowDead hsource htarget hmem' hinner => cases hsource
  | shrBorrowLive hsource htarget hnot hinner => cases hsource
  | shrLoanDead hsource htarget hmem' hinner => cases hsource
  | shrLoanLive hsource htarget hnot hinner => cases hsource
  | box hsource htarget hinner => cases hsource
  | bot hsource htarget => cases hsource
  | adt | variants =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *

theorem BC.Ty.EndLifetimes.mutBorrow_none_left
    {Ξ : BC.LftCtx} {α : Option Lifetime}
    {τ_p τ_c target : BC.Ty}
    (hdead : BC.LftDead Ξ α)
    (h : BC.Ty.EndLifetimes D Ξ
      (.mutBorrow α τ_p τ_c) target) :
    BC.Ty.EndLifetimes D Ξ
      (.mutBorrow none τ_p τ_c) target := by
  cases h with
  | symbolic hv | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv => cases hv
  | var hsource htarget => cases hsource
  | mutBorrowDead hsource htarget hdead' hp hc =>
      injection hsource with hα hτp hτc
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hτp hτc htarget
      exact .mutBorrowDead (α := none) rfl rfl (.emptyDead rfl) hp hc
  | mutBorrowLive hsource htarget hnot hp hc =>
      injection hsource with hα
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα
      exact (hnot.not_dead hdead).elim
  | lit hsource htarget => cases hsource
  | fnPtr hsource => cases hsource
  | tuple hsource htarget hlen hcomponents => cases hsource
  | shrBorrowDead hsource htarget hmem' hinner => cases hsource
  | shrBorrowLive hsource htarget hnot hinner => cases hsource
  | mutLoanDead hsource htarget hmem' hinner => cases hsource
  | mutLoanLive hsource htarget hnot hinner => cases hsource
  | shrLoanDead hsource htarget hmem' hinner => cases hsource
  | shrLoanLive hsource htarget hnot hinner => cases hsource
  | box hsource htarget hinner => cases hsource
  | bot hsource htarget => cases hsource
  | adt | variants =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *

/-! ### The `OuterSharedLoans` walk that realizes `Env.alphaAt`

`ReorgEnd-MutableBorrow-Kill`, `ReorgEnd-CyclicMutableBorrow` and
`ReorgEnd-VirtualMutableLoan` state their `subtypedValSequence` premise at the
set of enclosing *visible* shared loans that an `OuterSharedLoans` walk reaches
the loan's path with, while the restore lemmas of `Restore.lean` produce it at
`Env.alphaAt` — the index the well-formedness descent reaches. The two agree:
`Value.alphaAt` is exactly the accumulator of that walk, and every path element
it threads or resets on has a matching `OuterSharedLoans` rule *except* the
type-variable wrapper, whose payload is `Frozen`. -/

theorem path_append_nil (π : Path) :
    π ++ ([] : PathElems) = π := by
  cases π with
  | mk pos projs =>
      show (⟨pos, projs ++ []⟩ : Path) = ⟨pos, projs⟩
      rw [List.append_nil]

theorem path_append_cons (π : Path) (e : PathElem) (Pi : PathElems) :
    (π ++ [e]) ++ Pi = π ++ (e :: Pi) := by
  cases π with
  | mk pos projs =>
      show (⟨pos, (projs ++ [e]) ++ Pi⟩ : Path) = ⟨pos, projs ++ (e :: Pi)⟩
      rw [List.append_assoc, List.cons_append, List.nil_append]

/-- Every cyclic mutable borrow has its partner loan, and every cyclic reserved
    loan its partner borrow, somewhere in `Ω` — the parts of
    `Env.WellFormed.cmbToCml` and `Env.WellFormed.crlToCrb` that
    `OuterSharedLoans.cyclicMutLoan` and `OuterSharedLoans.cyclicResBorrow` need
    to enter a cycle's content at its stored set. -/
def Env.CmbHasCml (Ω : Env) : Prop :=
  (∀ {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value},
    EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
    ∃ π_l vis α τ_f τs, EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) ∧
  (∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β_l : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value},
    EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c) →
    ∃ π_b β_b τ_b_0 τ_b τ_p τs',
      EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs'))

theorem Env.WellFormed.cmbHasCml {Δ : TyVarCtx} {Γ : BC.LftCtx} {allowDead : Bool}
    {Ω : Env} (hwf : Env.WellFormed D Δ Γ Ω allowDead) : Ω.CmbHasCml := by
  refine ⟨?_, ?_⟩
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hb
    obtain ⟨π_l, vis, α, τ_f, τs, hl, _⟩ := hwf.cmbToCmlH hb
    exact ⟨π_l, vis, α, τ_f, τs, hl⟩
  · intro π_l vis ℓ Α_c β₀ β_l τ_f τs v_c hl
    obtain ⟨π_b, β_b, τ_b_0, τ_b, τ_p, τs', hb, _⟩ := hwf.crlToCrbH hl
    exact ⟨π_b, β_b, τ_b_0, τ_b, τ_p, τs', hb⟩

/-- The value-level step of `Env.outerSharedLoans_alphaAt`: a read is either
    mirrored by an `OuterSharedLoans` walk from the current position, or by one
    restarted at a borrow indirection — where `Value.alphaAt` resets to `∅`, so
    a fresh walk reaches exactly the same index — or it crosses a type-variable
    wrapper, in which case everything below is `Frozen`. -/
theorem Read.outerSharedLoans_alphaAt {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v r : Value} {P : PathElems}
    (hcmb : Env.CmbHasCml Ω)
    (hread : Read v P r) :
    ∀ {Α : BC.LftSet} {π : Path}, EnvRead Ω π v →
      v.WellFormed D Δ Γ Α true →
      (∃ P_src : Projs,
        OuterSharedLoans Γ Ω Α π v P_src (Value.alphaAt Γ Α v P) (π ++ P)) ∨
      (∃ (π_src : Path) (v_src : Value) (P_src : Projs),
        EnvRead Ω π_src v_src ∧
        OuterSharedLoans Γ Ω ∅ π_src v_src P_src
          (Value.alphaAt Γ Α v P) (π ++ P)) ∨
      (PathElem.var ∈ P ∧ r.Frozen Γ) := by
  induction hread with
  | ifThenElse hv hP hi ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      have hchild := hbase.append (.ifThenElse rfl rfl (.base rfl rfl))
      rcases ih hchild hwf.1 with ⟨P_src, hwalk⟩ |
        ⟨π_src, v_src, P_src, hsrc, hwalk⟩ | hfrozen
      · refine .inl ⟨P_src, ?_⟩
        rw [← path_append_cons]
        exact .ifThenElse rfl hwalk
      · refine .inr (.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        rw [← path_append_cons]
        exact hwalk
      · exact .inr (.inr ⟨List.mem_cons_of_mem _ hfrozen.1, hfrozen.2⟩)
  | resLoan hv hP hi ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      have hchild : EnvRead Ω (π ++ [PathElem.loan]) _ :=
        hbase.append (Read.cons_iff.mpr ⟨_, rfl, Read.base rfl rfl⟩)
      rcases ih hchild hwf.2.2.2.1 with
        ⟨P_src, hwalk⟩ | ⟨π_src, v_src, P_src, hsrc, hwalk⟩ | hfroz
      · refine .inl ⟨P_src, ?_⟩
        simp only [Value.alphaAt]
        rw [← path_append_cons]
        exact .enterResLoan rfl hwalk
      · refine .inr (.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        simpa only [Value.alphaAt, path_append_cons] using hwalk
      · exact .inr (.inr ⟨List.mem_cons_of_mem _ hfroz.1, hfroz.2⟩)
  | cyclicResLoan hv hP hi ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      have hchild : EnvRead Ω (π ++ [PathElem.loan]) _ :=
        hbase.append (Read.cons_iff.mpr ⟨_, rfl, Read.base rfl rfl⟩)
      rcases ih hchild hwf.2.2.2.1 with
        ⟨P_src, hwalk⟩ | ⟨π_src, v_src, P_src, hsrc, hwalk⟩ | hfroz
      · obtain ⟨π_b, _, _, _, _, _, hcrb⟩ := hcmb.2 hbase
        refine Or.inr (Or.inl ⟨π_b, _, BC.Proj.deref :: P_src, hcrb, ?_⟩)
        simp only [Value.alphaAt]
        rw [← path_append_cons]
        exact .cyclicResBorrow rfl rfl hbase hwalk
      · refine .inr (.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        simpa only [Value.alphaAt, path_append_cons] using hwalk
      · exact .inr (.inr ⟨List.mem_cons_of_mem _ hfroz.1, hfroz.2⟩)
  | activatedResLoan hv hP hi ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      have hchild := hbase.append (.activatedResLoan rfl rfl (.base rfl rfl))
      rcases ih hchild hwf.2.2.1 with
        ⟨P_src, hwalk⟩ | ⟨π_src, v_src, P_src, hsrc, hwalk⟩ | hfroz
      · refine .inl ⟨P_src, ?_⟩
        rw [← path_append_cons]
        exact .enterActivatedResLoan rfl hwalk
      · refine .inr (.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        rw [← path_append_cons]
        exact hwalk
      · exact .inr (.inr ⟨List.mem_cons_of_mem _ hfroz.1, hfroz.2⟩)
  | activatedResBorrow hv hP hi ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      have hchild := hbase.append (.activatedResBorrow rfl rfl (.base rfl rfl))
      rcases ih hchild hwf.2.1 with
        ⟨P_src, hwalk⟩ | ⟨π_src, v_src, P_src, hsrc, hwalk⟩ | hfroz
      · refine .inl ⟨P_src, ?_⟩
        rw [← path_append_cons]
        exact .enterActivatedResBorrow rfl hwalk
      · refine .inr (.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        rw [← path_append_cons]
        exact hwalk
      · exact .inr (.inr ⟨List.mem_cons_of_mem _ hfroz.1, hfroz.2⟩)
  | base hP _ =>
      intro Α π _ _
      subst hP
      refine Or.inl ⟨[], ?_⟩
      rw [path_append_nil]
      exact OuterSharedLoans.base rfl
  | var hv hP hinner _ =>
      intro Α π _ hwf
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      obtain ⟨_, _, _, _, hfrozen, _, _⟩ := hwf
      exact Or.inr (Or.inr ⟨List.mem_cons_self, hfrozen.read hinner⟩)
  | derefBox hv hP _ ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      have hchild := hbase.append (Read.derefBox rfl rfl (Read.base rfl rfl))
      rcases ih hchild hwf with ⟨P_src, hwalk⟩ | hrestart | hfroz
      · refine Or.inl ⟨BC.Proj.deref :: P_src, ?_⟩
        rw [← path_append_cons]
        exact OuterSharedLoans.derefBox rfl rfl hwalk
      · obtain ⟨π_src, v_src, P_src, hsrc, hwalk⟩ := hrestart
        refine Or.inr (Or.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        rw [← path_append_cons]
        exact hwalk
      · exact Or.inr (Or.inr ⟨List.mem_cons_of_mem _ hfroz.1, hfroz.2⟩)
  | derefMutBorrow hv hP _ ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      have hchild :=
        hbase.append (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
      rcases ih hchild hwf.2.2.2.1 with
        ⟨P_src, hwalk⟩ | hrestart | hfroz
      · refine Or.inl ⟨BC.Proj.deref :: P_src, ?_⟩
        simp only [Value.alphaAt]
        rw [← path_append_cons]
        exact .derefMutBorrow rfl rfl hwalk
      · obtain ⟨π_src, v_src, P_src, hsrc, hwalk⟩ := hrestart
        refine Or.inr (Or.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        rw [← path_append_cons]
        exact hwalk
      · exact Or.inr (Or.inr ⟨List.mem_cons_of_mem _ hfroz.1, hfroz.2⟩)
  | pinnedMutBorrow hv hP _ ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      have hchild :=
        hbase.append (Read.pinnedMutBorrow rfl rfl (Read.base rfl rfl))
      rcases ih hchild hwf.2.2.2.1 with
        ⟨P_src, hwalk⟩ | hrestart | hfroz
      · refine Or.inl ⟨BC.Proj.deref :: P_src, ?_⟩
        simp only [Value.alphaAt]
        rw [← path_append_cons]
        exact .derefPinnedMutBorrow rfl rfl hwalk
      · obtain ⟨π_src, v_src, P_src, hsrc, hwalk⟩ := hrestart
        refine Or.inr (Or.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        rw [← path_append_cons]
        exact hwalk
      · exact Or.inr (Or.inr ⟨List.mem_cons_of_mem _ hfroz.1, hfroz.2⟩)
  | cyclicMutBorrow hv hP _ ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      have hchild :=
        hbase.append (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))
      rcases ih hchild hwf.2.2.2.1 with
        ⟨P_src, hwalk⟩ | hrestart | hfroz
      · obtain ⟨π_l, _, _, _, _, hloan⟩ := hcmb.1 hbase
        refine Or.inr (Or.inl ⟨π_l, _, P_src, hloan, ?_⟩)
        rw [← path_append_cons]
        exact .cyclicMutLoan rfl hbase hwalk
      · obtain ⟨π_src, v_src, P_src, hsrc, hwalk⟩ := hrestart
        refine Or.inr (Or.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        rw [← path_append_cons]
        exact hwalk
      · exact Or.inr (Or.inr ⟨List.mem_cons_of_mem _ hfroz.1, hfroz.2⟩)
  | virtualMutLoan hv hP _ ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      have hchild :=
        hbase.append (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
      rcases ih hchild hwf.1 with ⟨P_src, hwalk⟩ | hrestart | hfroz
      · refine Or.inl ⟨P_src, ?_⟩
        rw [← path_append_cons]
        exact OuterSharedLoans.enterVirtualMutLoan rfl hwalk
      · obtain ⟨π_src, v_src, P_src, hsrc, hwalk⟩ := hrestart
        refine Or.inr (Or.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        rw [← path_append_cons]
        exact hwalk
      · exact Or.inr (Or.inr ⟨List.mem_cons_of_mem _ hfroz.1, hfroz.2⟩)
  | fakeMutLoan hv hP _ ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      have hchild :=
        hbase.append (Read.fakeMutLoan rfl rfl (Read.base rfl rfl))
      rcases ih hchild hwf with ⟨P_src, hwalk⟩ | hrestart | hfroz
      · refine Or.inl ⟨P_src, ?_⟩
        rw [← path_append_cons]
        exact OuterSharedLoans.enterFakeMutLoan rfl hwalk
      · obtain ⟨π_src, v_src, P_src, hsrc, hwalk⟩ := hrestart
        refine Or.inr (Or.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        rw [← path_append_cons]
        exact hwalk
      · exact Or.inr (Or.inr ⟨List.mem_cons_of_mem _ hfroz.1, hfroz.2⟩)
  | bot hv hP _ ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      have hchild := hbase.append (Read.bot rfl rfl (Read.base rfl rfl))
      rcases ih hchild hwf.2.2.1 with ⟨P_src, hwalk⟩ | hrestart | hfroz
      · refine Or.inl ⟨P_src, ?_⟩
        rw [← path_append_cons]
        exact OuterSharedLoans.enterVirtualBottom rfl hwalk
      · obtain ⟨π_src, v_src, P_src, hsrc, hwalk⟩ := hrestart
        refine Or.inr (Or.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        rw [← path_append_cons]
        exact hwalk
      · exact Or.inr (Or.inr ⟨List.mem_cons_of_mem _ hfroz.1, hfroz.2⟩)
  | deadShrBorrow hv hP _ ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      have hchild := hbase.append (Read.deadShrBorrow rfl rfl (Read.base rfl rfl))
      rcases ih hchild hwf.2.2.2.2.2.2 with ⟨P_src, hwalk⟩ | hrestart | hfroz
      · refine Or.inl ⟨P_src, ?_⟩
        rw [← path_append_cons]
        exact OuterSharedLoans.enterDeadShrBorrow rfl hwalk
      · obtain ⟨π_src, v_src, P_src, hsrc, hwalk⟩ := hrestart
        refine Or.inr (Or.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        rw [← path_append_cons]
        exact hwalk
      · exact Or.inr (Or.inr ⟨List.mem_cons_of_mem _ hfroz.1, hfroz.2⟩)
  | deadMutBorrow hv hP _ ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      have hchild := hbase.append (Read.deadMutBorrow rfl rfl (Read.base rfl rfl))
      rcases ih hchild hwf.2.2.2.2.2.2.2.2.2 with ⟨P_src, hwalk⟩ | hrestart | hfroz
      · refine Or.inl ⟨P_src, ?_⟩
        rw [← path_append_cons]
        exact OuterSharedLoans.enterDeadMutBorrow rfl hwalk
      · obtain ⟨π_src, v_src, P_src, hsrc, hwalk⟩ := hrestart
        refine Or.inr (Or.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        rw [← path_append_cons]
        exact hwalk
      · exact Or.inr (Or.inr ⟨List.mem_cons_of_mem _ hfroz.1, hfroz.2⟩)
  | shrLoan hv hP _ ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      have hchild := hbase.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
      rcases ih hchild hwf.2 with ⟨P_src, hwalk⟩ | hrestart | hfroz
      · refine Or.inl ⟨P_src, ?_⟩
        rw [← path_append_cons]
        exact OuterSharedLoans.enterSharedLoan rfl hwalk
      · obtain ⟨π_src, v_src, P_src, hsrc, hwalk⟩ := hrestart
        refine Or.inr (Or.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        rw [← path_append_cons]
        exact hwalk
      · exact Or.inr (Or.inr ⟨List.mem_cons_of_mem _ hfroz.1, hfroz.2⟩)
  | fieldTuple hv hlookup hP _ ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      have hchild :=
        hbase.append (Read.fieldTuple rfl hlookup rfl (Read.base rfl rfl))
      rcases ih hchild (Values.WellFormed.get hwf _ hi) with
        ⟨P_src, hwalk⟩ | hrestart | hfroz
      · rw [← path_append_cons]
        refine Or.inl ⟨_, OuterSharedLoans.fieldTuple (Q := P_src) rfl hlookup rfl ?_⟩
        simp only [Value.alphaAt, hlookup]
        exact hwalk
      · obtain ⟨π_src, v_src, P_src, hsrc, hwalk⟩ := hrestart
        refine Or.inr (Or.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        rw [← path_append_cons]
        simp only [Value.alphaAt, hlookup]
        exact hwalk
      · exact Or.inr (Or.inr ⟨List.mem_cons_of_mem _ hfroz.1, hfroz.2⟩)
  | fieldAdt hv hlookup hP _ ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      have hchild :=
        hbase.append (Read.fieldAdt rfl hlookup rfl (Read.base rfl rfl))
      rcases ih hchild (Values.WellFormed.get hwf.adt_values _ hi) with
        ⟨P_src, hwalk⟩ | hrestart | hfroz
      · rw [← path_append_cons]
        refine Or.inl ⟨_, OuterSharedLoans.fieldAdt (Q := P_src) rfl hlookup rfl ?_⟩
        simp only [Value.alphaAt, hlookup]
        exact hwalk
      · obtain ⟨π_src, v_src, P_src, hsrc, hwalk⟩ := hrestart
        refine Or.inr (Or.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        rw [← path_append_cons]
        simp only [Value.alphaAt, hlookup]
        exact hwalk
      · exact Or.inr (Or.inr ⟨List.mem_cons_of_mem _ hfroz.1, hfroz.2⟩)
  | fieldVariants hv hlookup hP _ ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      have hchild :=
        hbase.append (Read.fieldVariants rfl hlookup rfl (Read.base rfl rfl))
      rcases ih hchild (Values.WellFormed.get hwf.2.2 _ hi) with
        ⟨P_src, hwalk⟩ | hrestart | hfroz
      · rw [← path_append_cons]
        refine Or.inl ⟨_, OuterSharedLoans.fieldVariants (Q := P_src) rfl hlookup rfl ?_⟩
        simp only [Value.alphaAt, hlookup]
        exact hwalk
      · obtain ⟨π_src, v_src, P_src, hsrc, hwalk⟩ := hrestart
        refine Or.inr (Or.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        rw [← path_append_cons]
        simp only [Value.alphaAt, hlookup]
        exact hwalk
      · exact Or.inr (Or.inr ⟨List.mem_cons_of_mem _ hfroz.1, hfroz.2⟩)

/-- `Env.alphaAt` is realized by an `OuterSharedLoans` walk: the index the
    well-formedness descent reaches at `π` is the one the walk that never
    dereferences a borrow accumulates on its way to `π`, starting either at the
    binding root or at the last borrow indirection. The single exception is a
    path that crosses a type-variable wrapper, whose payload — and hence the
    value read — is `Frozen`. -/
theorem Env.outerSharedLoans_alphaAt {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {allowDead : Bool} {Ω : Env}
    (hbindings : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅ allowDead)
    (hcmb : Ω.CmbHasCml)
    {π : Path} {v : Value} (hread : EnvRead Ω π v)
    (hD : D.WellFormed := by assumption) :
    (∃ (π_src : Path) (v_src : Value) (P_src : Projs),
      EnvRead Ω π_src v_src ∧
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src (Ω.alphaAt Γ π) π) ∨
    v.Frozen Γ := by
  cases hread with
  | @base root hlook hinner =>
      obtain ⟨b_mem, h_mem⟩ := Env.mem_bindings_of_lookup hlook
      have hrootWf := hbindings (b_mem, _) h_mem
      have hrootRead : EnvRead Ω ⟨π.pos, []⟩ root := .base hlook (.base rfl rfl)
      have hpath : (⟨π.pos, []⟩ : Path) ++ π.projs = π := by
        cases π with
        | mk pos projs =>
            show (⟨pos, [] ++ projs⟩ : Path) = ⟨pos, projs⟩
            rw [List.nil_append]
      rcases hinner.outerSharedLoans_alphaAt hcmb (Α := ∅) (π := ⟨π.pos, []⟩)
        hrootRead hrootWf.to_allowDead with ⟨P_src, hwalk⟩ | hrestart | hfroz
      · rw [hpath] at hwalk
        exact Or.inl ⟨⟨π.pos, []⟩, root, P_src, hrootRead, by
          simpa only [Env.alphaAt, hlook] using hwalk⟩
      · obtain ⟨π_src, v_src, P_src, hsrc, hwalk⟩ := hrestart
        rw [hpath] at hwalk
        exact Or.inl ⟨π_src, v_src, P_src, hsrc, by
          simpa only [Env.alphaAt, hlook] using hwalk⟩
      · exact Or.inr hfroz.2

/-- `Env.outerSharedLoans_alphaAt` off type-variable wrappers: a path that
    never crosses a `var` projection always has an `OuterSharedLoans` walk. -/
theorem Env.outerSharedLoans_alphaAt_of_noVar {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {allowDead : Bool} {Ω : Env}
    (hbindings : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅ allowDead)
    (hcmb : Ω.CmbHasCml)
    {π : Path} {v : Value} (hread : EnvRead Ω π v) (hnoVar : PathElem.var ∉ π.projs)
    (hD : D.WellFormed := by assumption) :
    ∃ (π_src : Path) (v_src : Value) (P_src : Projs),
      EnvRead Ω π_src v_src ∧
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src (Ω.alphaAt Γ π) π := by
  cases hread with
  | @base root hlook hinner =>
      obtain ⟨b_mem, h_mem⟩ := Env.mem_bindings_of_lookup hlook
      have hrootWf := hbindings (b_mem, _) h_mem
      have hrootRead : EnvRead Ω ⟨π.pos, []⟩ root := .base hlook (.base rfl rfl)
      have hpath : (⟨π.pos, []⟩ : Path) ++ π.projs = π := by
        cases π with
        | mk pos projs =>
            show (⟨pos, [] ++ projs⟩ : Path) = ⟨pos, projs⟩
            rw [List.nil_append]
      rcases hinner.outerSharedLoans_alphaAt hcmb (Α := ∅) (π := ⟨π.pos, []⟩)
        hrootRead hrootWf.to_allowDead with ⟨P_src, hwalk⟩ | hrestart | hfroz
      · rw [hpath] at hwalk
        exact ⟨⟨π.pos, []⟩, root, P_src, hrootRead, by
          simpa only [Env.alphaAt, hlook] using hwalk⟩
      · obtain ⟨π_src, v_src, P_src, hsrc, hwalk⟩ := hrestart
        rw [hpath] at hwalk
        exact ⟨π_src, v_src, P_src, hsrc, by
          simpa only [Env.alphaAt, hlook] using hwalk⟩
      · exact (hnoVar hfroz.1).elim

/-! ### Local inversion of `Forgettable` at the loan shapes -/

private theorem Forgettable.mutLoan_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : Forgettable D Δ Γ Α inside (.mutLoan vis ℓ α₀ α τ_f τs)) :
    BC.Forgettable D Δ.toBC Γ Α inside
      (.mutLoan (some α) (latestFuture τ_f τs)) := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | mutLoan htarget hbc =>
      injection htarget with _ _ _ hα hτf hτs
      subst hα
      subst hτf
      subst hτs
      exact hbc
  | var htarget _ => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget _ => simp at htarget
  | mutBorrow htarget _ _ => simp at htarget
  | deadMutBorrow htarget _ => simp at htarget
  | cyclicMutLoan htarget _ => simp at htarget
  | cyclicMutBorrow htarget _ _ => simp at htarget
  | pinnedMutBorrow htarget _ _ => simp at htarget
  | virtualMutLoan htarget _ _ => simp at htarget
  | fakeMutLoan htarget _ _ => simp at htarget
  | shrLoan htarget _ _ => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget _ => simp at htarget
  | adt htarget _ _ _ _ _ _ _ => simp at htarget
  | bot htarget => simp at htarget
  | variants htarget _ _ => simp at htarget

/-- The fields of a forgettable ADT value are forgettable in its field context. -/
private theorem Forgettable.adt_fields {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {inside : Bool} {T : String} {n : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h : Forgettable D Δ Γ Α inside (.adt T n cons αs τs vs ηs ζ φ)) :
    ∀ k (hk : k < vs.length), Forgettable D Δ (Γ.extend ηs
        (ζ.toList.flatMap fun ζ => ηs.map fun η => (⟨some ζ, some η⟩ : BC.LftOptConstraint)))
      Α inside vs[k] := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | adt htarget _ _ _ _ _ _ hΓh hfields =>
      injection htarget
      subst_vars
      exact hfields
  | var htarget _ => cases htarget
  | lit htarget => cases htarget
  | tuple htarget _ => cases htarget
  | mutBorrow htarget _ _ => cases htarget
  | deadMutBorrow htarget _ => cases htarget
  | mutLoan htarget _ => cases htarget
  | cyclicMutLoan htarget _ => cases htarget
  | cyclicMutBorrow htarget _ _ => cases htarget
  | pinnedMutBorrow htarget _ _ => cases htarget
  | virtualMutLoan htarget _ _ => cases htarget
  | fakeMutLoan htarget _ _ => cases htarget
  | shrLoan htarget _ _ => cases htarget
  | shrBorrow htarget => cases htarget
  | deadShrBorrow htarget => cases htarget
  | box htarget _ => cases htarget
  | bot htarget => cases htarget
  | variants htarget _ _ => cases htarget

/-- A path through a bottom splits at its last bottom. -/
private theorem PathElems.split_last_bot :
    ∀ {R : PathElems}, PathElem.bot ∈ R →
      ∃ Q R', R = Q ++ PathElem.bot :: R' ∧ PathElem.bot ∉ R'
  | x :: xs, h => by
      by_cases hx : PathElem.bot ∈ xs
      · obtain ⟨Q, R', rfl, hR'⟩ := PathElems.split_last_bot hx
        exact ⟨x :: Q, R', rfl, hR'⟩
      · have hxb : x = PathElem.bot := by
          rcases List.mem_cons.mp h with h | h
          · exact h.symm
          · exact (hx h).elim
        exact ⟨[], xs, by simp [hxb], hx⟩

/-- The child of a value at a bottom projection is the content of a bottom or the retained
    value of a dead borrow. -/
private theorem Value.childAt_bot_some {y d : Value} (h : y.childAt .bot = some d) :
    (∃ τ, y = .bot (some d) τ) ∨
      (∃ α τ_p_0 τ_p τ_c_0 τ_c, y = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some d)) ∨
      (∃ α τ₀ τ, y = .deadShrBorrow α τ₀ τ (some d)) := by
  cases y with
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | box | adt | fnPtr | ifThenElse | variants =>
      simp only [Value.childAt, reduceCtorEq] at h
  | bot o τ =>
    cases o with
    | none => simp [Value.childAt] at h
    | some w =>
        simp only [Value.childAt, Option.some.injEq] at h
        exact .inl ⟨τ, by rw [h]⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c o =>
    cases o with
    | none => simp [Value.childAt] at h
    | some w =>
        simp only [Value.childAt, Option.some.injEq] at h
        exact .inr (.inl ⟨α, τ_p_0, τ_p, τ_c_0, τ_c, by rw [h]⟩)
  | deadShrBorrow α τ₀ τ o =>
    cases o with
    | none => simp [Value.childAt] at h
    | some w =>
        simp only [Value.childAt, Option.some.injEq] at h
        exact .inr (.inr ⟨α, τ₀, τ, by rw [h]⟩)

/-- **The latest future of a loan read along a forgettable value is BC-forgettable**
    (`reports/bc3-assess-s4-betaprime.md` §5.2, step 1). LLBCα forgettability descends along a
    bottom-free path down to a mutable loan whose initial lifetime is dead, and the loan's
    Forgettable-MutableLoan premise gives its latest future view (Subtype-MutableLoan-Right; at
    `inside = true` the index is inert). The steps forgettability does not take itself:
    - a folded value's fields are forgettable in its field context, which is the context itself
      (hidden lifetimes live, anchor dead: no bottom on the path);
    - a var payload is frozen, which the loan, whose initial lifetime is dead, is not;
    - the content of a pinned or cyclic mutable borrow is typed at the stored view, which is
      BC-forgettable, hence forgettable itself (`transportForgettableBackward`, with the content's
      own hidden-live and anchors-dead facts).

    A path crossing a bottom is not descended: the anchors below a bottom need not be dead. -/
private theorem Forgettable.mutLoanLatest_of_read {Δ : TyVarCtx} {K : BC.LftCtx}
    (hD : D.WellFormed) {Γv : BC.LftCtx} {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} (hα₀ : BC.LftDead K (some α₀)) :
    ∀ {R : PathElems} {c : Value} {Α Α' : BC.LftSet} {inside a : Bool},
    Forgettable D Δ K Α inside c → c.WellFormed D Δ K Α' a → c.HiddenLive K →
    c.AnchorsDead K → c.AllValidLifetimes Γv →
    Read c R (.mutLoan vis ℓ α₀ α_l τ_f τs) →
    BC.Forgettable D Δ.toBC K ∅ true (latestFuture τ_f τs) ∨ PathElem.bot ∈ R
  | R, c, Α, Α', inside, a, hf, hwf, hHL, hAD, hval, hR => by
      by_cases hbot : PathElem.bot ∈ R
      · exact .inr hbot
      left
      have hlat : ∀ {Α₁ : BC.LftSet} {inside₁ : Bool},
          Forgettable D Δ K Α₁ inside₁ (.mutLoan vis ℓ α₀ α_l τ_f τs) →
          BC.Forgettable D Δ.toBC K ∅ true (latestFuture τ_f τs) := by
        intro Α₁ inside₁ h
        have h' : BC.Forgettable D Δ.toBC K Α₁ inside₁ (latestFuture τ_f τs) :=
          .subtype (.mutLoanRightOld (α := some α_l) rfl rfl (.reflOld rfl))
            (Forgettable.mutLoan_inv h)
        cases inside₁ with
        | true => exact h'.change_alpha_inside
        | false => exact h'.inside_true.change_alpha_inside
      rcases Read.forgetAlong_cover' hR with hFA | ⟨Q, e, R', y, d, rfl, hFQ, hy, hyd, hyf, hdR⟩
      · obtain ⟨Α₁, inside₁, hfl⟩ := hf.forgetAlong_read hD hwf hHL hFA hR
        exact hlat hfl
      obtain ⟨Α₁, inside₁, hfy⟩ := hf.forgetAlong_read hD hwf hHL hFQ hy
      have hbotQ : PathElem.bot ∉ Q := fun h => hbot (by simp [h])
      have hbotR' : PathElem.bot ∉ R' := fun h => hbot (by simp [h])
      have hbote : PathElem.bot ∉ [e] := fun h => hbot (by simp_all)
      have hwfy := hwf.read_at hy
      have hHLy : y.HiddenLive K := fun η hη => hHL η (hy.hidden_subset η hη)
      have hADy : y.AnchorsDead K := hy.anchorsDead hbotQ hAD
      have hvaly := hval.read hy
      have hrd : Read y [e] d := Read.cons_iff.mpr ⟨d, hyd, .base rfl rfl⟩
      have hHLd : d.HiddenLive K := fun η hη => hHLy η (hrd.hidden_subset η hη)
      have hADd : d.AnchorsDead K := hrd.anchorsDead hbote hADy
      have hvald := hvaly.read hrd
      have hwfd := hwfy.read_at hrd
      have hrec : ∀ {Α₂ : BC.LftSet} {inside₂ : Bool}, Forgettable D Δ K Α₂ inside₂ d →
          BC.Forgettable D Δ.toBC K ∅ true (latestFuture τ_f τs) := fun hfd =>
        (Forgettable.mutLoanLatest_of_read hD hα₀ hfd hwfd hHLd hADd hvald hdR).resolve_right
          hbotR'
      rcases Value.forgetBlocked_cases' hyd hyf with ⟨name, rfl⟩ |
          ⟨T, n', cons, αs, τs', υs, ηs, z, φ, rfl⟩ |
          ⟨ℓ', α₀', β_c, τ_p_0', τ_p', τ_c, rfl, rfl⟩ | ⟨ℓ', Α_c, β, τ_p_0', τ_p', τ_c_0, τ_c, rfl, rfl⟩ |
          ⟨T, n', τs', vs, V, rfl, hle⟩
      · obtain ⟨-, -, -, -, hfrz, -⟩ := hwfy
        have hfl := Value.Frozen.read hfrz hdR
        simp only [Value.Frozen] at hfl
        exact (hα₀.not_live (K.frozenLive hfl.1)).elim
      · cases e with
        | field k =>
            simp only [Value.childAt] at hyd
            obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hyd
            have hηs : ∀ η ∈ ηs, η ∈ K.live := fun η hη => hHLy η (List.mem_append_left _ hη)
            have hfd := hfy.adt_fields k hk
            rw [BC.LftCtx.extend_anchor_eq_of_live hηs hADy.1] at hfd
            exact hrec hfd
        | _ => simp [Value.childAt] at hyd
      · -- Forgettable-PinnedMutableBorrow forgets the retained value itself
        exact hrec hfy.pinnedMutBorrow_content
      · exact hrec hfy.cyclicMutBorrow_content
      · exact absurd hwfy.variants_lt_length_ksb (by omega)
termination_by R => R.length
decreasing_by all_goals (subst_vars; simp only [List.length_append, List.length_cons]; omega)

/-- The latest future of a mutable loan with a forgettability source is BC-forgettable: from
    LLBCα forgettability by Forgettable-MutableLoan, from a forgettable BC view by
    Forgettable-Subtype (and Subtype-MutableLoan-Right for a visible loan). -/
private theorem Value.ForgetSource.mutLoanLatest {Δ : TyVarCtx} {K : BC.LftCtx}
    {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hs : (Value.mutLoan vis ℓ α₀ α_l τ_f τs).ForgetSource D Δ K) :
    BC.Forgettable D Δ.toBC K ∅ true (latestFuture τ_f τs) := by
  rcases hs with ⟨Α₁, inside₁, h⟩ | ⟨τ, hfτ, hty⟩
  · have h' : BC.Forgettable D Δ.toBC K Α₁ inside₁ (latestFuture τ_f τs) :=
      .subtype (.mutLoanRightOld (α := some α_l) rfl rfl (.reflOld rfl)) (Forgettable.mutLoan_inv h)
    cases inside₁ with
    | true => exact h'.change_alpha_inside
    | false => exact h'.inside_true.change_alpha_inside
  · have hbc := BC.Forgettable.of_subtypeRecCS hty hfτ
    cases vis with
    | true =>
        simp only [Value.toBC] at hbc
        exact .subtype (.mutLoanRightOld (α := some α_l) rfl rfl (.reflOld rfl)) hbc
    | false =>
        simpa only [Value.toBC] using hbc

private theorem Forgettable.virtualMutLoan_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {β₀ β : Lifetime} {v : Value}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : Forgettable D Δ Γ Α inside (.virtualMutLoan β₀ β v τ_f τs)) :
    BC.Forgettable D Δ.toBC Γ Α inside
        (.mutLoan (some β) (latestFuture τ_f τs)) ∧
      Forgettable D Δ Γ Α inside v := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | virtualMutLoan htarget hbc hinner =>
      injection htarget with _ hβ hv hf hs
      subst hβ
      subst hv
      subst hf
      subst hs
      exact ⟨hbc, hinner⟩
  | var htarget _ => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget _ => simp at htarget
  | mutBorrow htarget _ _ => simp at htarget
  | deadMutBorrow htarget _ => simp at htarget
  | mutLoan htarget _ => simp at htarget
  | cyclicMutLoan htarget _ => simp at htarget
  | cyclicMutBorrow htarget _ _ => simp at htarget
  | pinnedMutBorrow htarget _ _ => simp at htarget
  | fakeMutLoan htarget _ _ => simp at htarget
  | shrLoan htarget _ _ => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget _ => simp at htarget
  | adt htarget _ _ _ _ _ _ _ => simp at htarget
  | bot htarget => simp at htarget
  | variants htarget _ _ => simp at htarget

/-- A write keeps the validity of an environment whose hidden lifetimes it keeps (as a set). -/
private theorem EnvWrite.allValid_hidden {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {new : Value} (hval : Env.AllValidLifetimes Γ Ω)
    (hnew : new.AllValidLifetimes (Γ.extend Ω.hidden [])) (hw : EnvWrite Ω π new Ω')
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) :
    Env.AllValidLifetimes Γ Ω' := by
  unfold Env.AllValidLifetimes at hval ⊢
  simp only [Value.AllValidLifetimes.hctx_iff] at hval ⊢
  rw [BC.LftCtx.extend_nil_congr Γ hhid]
  exact hw.allValid_in hval hnew

/-- A simple-end trace deciding deadness in `Ξ` keeps a BC ending in any `Γ` where every
    lifetime dead in `Ξ` is dead. -/
theorem SimpleReorgEnd.endTargetOf {Ξ Γ : BC.LftCtx} {Ω Ω' : Env} {Ω_r : BC.Env}
    (hsteps : SimpleReorgEnd Ξ Ω Ω')
    (hΞ : ∀ α, BC.LftDead Ξ α → BC.LftDead Γ α)
    (hend : BC.Env.EndLifetimes D Γ Ω.toBC Ω_r) :
    BC.Env.EndLifetimes D Γ Ω'.toBC Ω_r := by
  induction hsteps with
  | refl => exact hend
  | tail _ hlast ih => exact hlast.endTargetOf hΞ ih

/-- The phase invariant's well-formedness, in the context where `ReorgEnd` decides deadness. -/
private theorem Env.ReorgInvariant.wellFormedH {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) :
    Env.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω true :=
  hinv.wellFormed.congr_hctx (Env.hctx_idem _ _).symm
        (TyVarCtx.WellFormed.hctx_of_declsWf hinv.wellFormed.declsWf (Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha)
          hinv.wellFormed.tyVarsWf)

/-- The same constructed virtual-loan endpoint, retaining intermediate WF. -/
def CheckedVmlEndResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Ω'_r : BC.Env) (π : Path) : Prop :=
  ∃ env value lifetime,
    ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.kill Alpha) Ω) Γ Alpha Ω env ∧
    EnvRead env π (Value.fakeMutLoan lifetime value) ∧
    Env.AllValidLifetimes Γ env ∧
    (Value.fakeMutLoan lifetime value).noLifetimeFor (Env.hctx (Γ.kill Alpha) Ω) ∧
    env.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) < Ω.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) ∧
    BC.Env.EndLifetimes D (Γ.kill Alpha) env.toBC Ω'_r ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r env ∧
    env.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) env)

theorem Env.ReorgInvariant.end_virtualMutLoan_dead_checked {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {α₀ α : Lifetime}
    {v : Value} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hread : EnvRead Ω π
      (.virtualMutLoan α₀ α v τ_f τs))
    (hα₀ : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀))
    (hhard : v.NoHardPendingIn (Env.hctx (Γ.kill Alpha) Ω))
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω)) :
    CheckedVmlEndResult D Δ Γ Alpha Ω Ω'_r π := by
  obtain ⟨v_r, hsequence, hto_r, hwf_r,
      hvalid_r, hclean_r, hlinks_r, hkept_r, hac_r⟩ :=
    hinv.restore_virtualMutLoan_at_dead_noHard hread hα₀ hhard
  /- `ReorgEnd-VirtualMutableLoan` asks for the enclosing visible shared loans
     of the loan's position as an `OuterSharedLoans` walk; `Env.alphaAt` — the
     index the restore lemma reports — is exactly what such a walk accumulates.
     A path crossing a type-variable wrapper would make the loan `Frozen`, which
     its target-dead initial lifetime forbids. -/
  obtain ⟨π_src, v_src, P_src, hsrc, houter⟩ :
      ∃ (π_src : Path) (v_src : Value) (P_src : Projs),
        EnvRead Ω π_src v_src ∧
        OuterSharedLoans (Env.hctx (Γ.kill Alpha) Ω) Ω ∅ π_src v_src P_src (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π) π := by
    rcases Env.outerSharedLoans_alphaAt (Γ := (Env.hctx (Γ.kill Alpha) Ω))
        hinv.wellFormed.bindingsWf hinv.wellFormed.cmbHasCml hread hinv.wellFormed.declsWf with hwalk | hfroz
    · exact hwalk
    · simp only [Value.Frozen] at hfroz
      exact (hα₀.not_live ((Env.hctx (Γ.kill Alpha) Ω).frozenLive hfroz.1)).elim
  have hD := hinv.wellFormed.declsWf
  /- Forgettability of the restored value at an index `Α'` unrelated to the
     write position's own index, which is exactly what `ForgetSide` reconciles:
     `inside = true` makes the index inert, a `Frozen` source is impossible
     here because the initial anchor is target-dead, and the remaining disjunct is
     `Value.WellFormed.change_alpha`'s premise verbatim. BC's forgettability of the
     restored value's image only speaks of the headers of its folded values; their
     fields are those of the old content `v` (`Value.FoldsKept`), forgettable by the
     old content's own forgettability. Their anchors need not be dead: below a
     bottom, Reorg-Forget-MutableBorrow leaves a fold anchored at a live lifetime
     (`reports/bc3-assess-hwfend-bottom.md`, counterexample B). -/
  have hforget_r : ∀ {Γe : BC.LftCtx},
      EndFieldCtx ((Env.hctx (Γ.kill Alpha) Ω).kill ∅)
        ((Env.hctx (Γ.kill Alpha) Ω).kill ∅) Γe →
      ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide (Env.hctx (Γ.kill Alpha) Ω) ∅ (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π) Α' inside
        (Value.virtualMutLoan α₀ α v τ_f τs) →
      BC.Forgettable D Δ.toBC Γe Α' inside
        (latestFuture τ_f τs) →
      Forgettable D Δ Γe Α' inside v →
      Forgettable D Δ Γe Α' inside v_r := by
    intro Γe hΓe Α' inside hside hbc hsrc
    have hle : BC.Ctx.Le (Env.hctx (Γ.kill Alpha) Ω) Γe :=
      hΓe.ctxLe_empty
    have hlive : ∀ x ∈ (Env.hctx (Γ.kill Alpha) Ω).live, x ∈ Γe.live :=
      fun x hx => hΓe.2.2.1 x (by rwa [BC.LftCtx.killSet_empty])
    have hHL_r : v_r.HiddenLive (Env.hctx (Γ.kill Alpha) Ω) := by
      intro η hη
      rw [hsequence.hidden_eq] at hη
      exact hread.hiddenLive_hctx _ η hη
    have hHLE : v_r.HiddenLive Γe := by
      have h := hΓe.hiddenLive (v := v_r)
      rw [BC.LftCtx.killSet_empty] at h
      exact h hHL_r
    have hwfE := hwf_r.mono hD hle
      (fun _ hx => by rw [hΓe.2.1, BC.LftCtx.killSet_empty]; exact hx)
      (fun _ _ hd => by have h := hΓe.dead_back hd; rwa [BC.LftCtx.killSet_empty] at h)
      (fun η hη _ => hHLE η hη)
    rcases hside with hins | hfroz | hretarget
    · subst hins
      have hok : v_r.FoldsOk D Δ Γe Α' true :=
        hkept_r hle hlive (fun _ _ => Or.inl rfl) hsrc.foldsOk
      exact (transportForgettableBackwardFolds hD hwfE hvalid_r hto_r
        hbc.change_alpha_inside hHLE hok.change_alpha_inside).change_alpha_inside
    · rw [BC.LftCtx.killSet_empty] at hfroz
      simp only [Value.Frozen] at hfroz
      exact (hα₀.not_live ((Env.hctx (Γ.kill Alpha) Ω).frozenLive hfroz.1)).elim
    · have hcover : ∀ β ∈ Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π,
          BC.LftDead Γe β ∨ ∃ γ ∈ Α', BC.LftLe Γe β γ := fun β hβ =>
        (hretarget β hβ).imp hΓe.ctxLe.lftDead fun ⟨γ, hγ, hl⟩ => ⟨γ, hγ, hΓe.ctxLe.lftLe hl⟩
      exact transportForgettableBackwardFolds hD
        (hwfE.change_alpha (hHL := hHLE) hcover) hvalid_r hto_r hbc hHLE
        (hkept_r hle hlive (fun β hβ => Or.inr (hcover β hβ)) hsrc.foldsOk)
  /- The transport reports the hard-obligation *bound*; the virtual mutable
     loan's own retained value is hard-free by `hhard`, so the transported value
     is too. -/
  have hhard_r : v_r.NoHardPendingIn (Env.hctx (Γ.kill Alpha) Ω) := by
    have hle := Value.hardCountIn_le_of_forall hclean_r
    have hzero : v.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) = 0 :=
      Value.hardCountIn_eq_zero_iff_noHard.mpr hhard
    exact Value.hardCountIn_eq_zero_iff_noHard.mp
      (show v_r.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) = 0 by omega)
  have hendable_r :
      (Value.virtualMutLoan α₀ α v τ_f τs).Endable
        D Δ (Env.hctx (Γ.kill Alpha) Ω) →
      (Value.fakeMutLoan none v_r).Endable
        D Δ (Env.hctx (Γ.kill Alpha) Ω) := by
    intro hold
    have hv : v_r.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) := by
      have h := Value.Endable.of_toBC (Γ := Env.hctx (Γ.kill Alpha) Ω) (Alpha := ∅)
        hto_r (subset_refl _) hwf_r
        (fun α hα => by
          rw [BC.LftCtx.killSet_empty]
          exact (Env.hctx (Γ.kill Alpha) Ω).frozenLive hα)
        (by rw [BC.LftCtx.killSet_empty]; simpa only [Value.Endable] using hold)
      rwa [BC.LftCtx.killSet_empty] at h
    simpa only [Value.Endable] using hv
  obtain ⟨v_c, hclean, hvalid_c, hhard_c, hnone_c⟩ :=
    Value.simpleEndRun hvalid_r hhard_r (hhard_r.pendingFuturesValid hwf_r)
  obtain ⟨Ω_r, hto, hend⟩ :=
    hinv.bcEnd
  rw [← hto] at hend
  by_cases hα : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α)
  · let α' : Option Lifetime := none
    obtain ⟨Ω₁, hwrite⟩ :=
      hread.write_exists (new := .fakeMutLoan α' v_r)
    have hstep : DirectReorgEnd D Δ
        (Env.hctx (Γ.kill Alpha) Ω) Ω Ω₁ :=
      .virtualMutLoan hread hα₀
        (Or.inr ⟨hα, rfl⟩)
        hsrc houter hsequence hwrite
    have hroot₁ : EnvRead Ω₁ π (.fakeMutLoan α' v_r) :=
      hwrite.read_written
    have hwrapped :
        SimpleValueEnd (Env.hctx (Γ.kill Alpha) Ω)
          (.fakeMutLoan α' v_r) (.fakeMutLoan α' v_c) :=
      hclean.fakeMutLoan
    obtain ⟨Ω₂, hcleanEnv, hroot₂, hbalanceClean⟩ :=
      hwrapped.lift hroot₁
    have hctx₁ : Env.hctx (Γ.kill Alpha) Ω₁ = Env.hctx (Γ.kill Alpha) Ω :=
      id (ReorgEnd.hctx_eq (.single hstep))
    have hcleanEnv₁ : SimpleReorgEnd (Env.hctx (Γ.kill Alpha) Ω₁) Ω₁ Ω₂ := by
      rw [hctx₁]
      exact hcleanEnv
    have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ := by
      have hnew :
          (Value.fakeMutLoan α' v_r).AllValidLifetimes (Γ.extend Ω.hidden []) :=
        ⟨(Or.inl rfl), hvalid_r⟩
      exact hwrite.allValid_hidden hinv.allValid hnew
        (fun _ => hstep.hidden_perm.mem_iff)
    have hvalid₂ := hcleanEnv.allValid hvalid₁
    have hbalanceFirst :=
      Env.hardCount_write_balance
        (Γ := (Env.hctx (Γ.kill Alpha) Ω)) hread hwrite
    have holdPos :
        0 < (Value.virtualMutLoan α₀ α v τ_f τs).hardCountIn (Env.hctx (Γ.kill Alpha) Ω) := by
      simp only [Value.hardCountIn_virtualMutLoan, hα₀.not_live, not_false_eq_true, ↓reduceIte]
      omega
    have hnewZero :
        (Value.fakeMutLoan α' v_r).hardCountIn (Env.hctx (Γ.kill Alpha) Ω) = 0 :=
      Value.hardCountIn_eq_zero_iff_noHard.mpr hhard_r
    have hcleanLe :=
      hcleanEnv.hardCount_le (Γ' := (Env.hctx (Γ.kill Alpha) Ω))
    have htarget₁ :
        BC.Env.EndLifetimes D (Γ.kill Alpha) Ω₁.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
          intro target hold
          simp only [Value.toBC]
          rw [hto_r]
          have hold' :
              BC.Ty.EndLifetimes D (Γ.kill Alpha)
                (.mutLoan (some α) (latestFuture τ_f τs))
                target := by
            simpa only [Value.toBC] using hold
          simpa [α', hα, Value.toBC] using
            BC.Ty.EndLifetimes.mutLoan_none_left (BC.LftDead.of_extend_nil (BC.LftDead.hctx_iff.mp hα)) hold')
    have htarget₂ :=
      hcleanEnv.endTargetOf (fun _ h => BC.LftDead.of_extend_nil (BC.LftDead.hctx_iff.mp h)) htarget₁
    have hsourceWf :=
      Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
    have hlocalTransform :=
      Value.EndTransform.virtualMutLoan_fakeMutLoan_general (β := none)
        hinv.wellFormed.declsWf
        hsourceWf hwf_r hsequence hto_r hlinks_r
        (BC.LftLe.deadLe (.emptyDead rfl)) (hread.hiddenLive_hctx _)
    have hnewForget : ∀ {Γe : BC.LftCtx},
        EndFieldCtx ((Env.hctx (Γ.kill Alpha) Ω).kill ∅)
          ((Env.hctx (Γ.kill Alpha) Ω).kill ∅) Γe →
        ∀ {Α' : BC.LftSet} {inside : Bool},
        ForgetSide (Env.hctx (Γ.kill Alpha) Ω) ∅ (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π) Α' inside
          (Value.virtualMutLoan α₀ α v τ_f τs) →
        Forgettable D Δ Γe Α' inside
          (Value.virtualMutLoan α₀ α v τ_f τs) →
        Forgettable D Δ Γe Α' inside
          (Value.fakeMutLoan α' v_r) := by
      intro Γe hΓe Α' inside hside hf
      obtain ⟨hbc, hsrc⟩ := Forgettable.virtualMutLoan_inv hf
      exact .fakeMutLoan rfl (Or.inr (.emptyDead rfl))
        (hforget_r hΓe hside (.subtype (.mutLoanRightOld (α := some α) rfl rfl .refl) hbc) hsrc)
    /- The BC step back is read off the two `toBC` images directly: both are
       mutable loans of the same future type, and the new one's lifetime is
       below the old one's. -/
    have hback :
        BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅
          (Value.fakeMutLoan α' v_r).toBC
          (Value.virtualMutLoan α₀ α v τ_f τs).toBC := by
      simp only [Value.toBC]
      rw [hto_r]
      exact .mutLoan (β := some α) rfl rfl (BC.LftLe.deadLe (.emptyDead rfl)) (.refl)
    obtain ⟨hinv₁, hnosb₁⟩ :=
      hinv.preserve_end_write hnosb hread hwrite hstep
        (.virtualMutLoan hread hα₀ hsequence hac_r hwrite)
        (fun _ => hlocalTransform) hnewForget
        (fun hΓe => hback.mono (hΓe.ctxLe_empty)) hendable_r (by
          intro hfrozen
          simp only [Value.Frozen] at hfrozen
          exact (hα₀.not_live ((Env.hctx (Γ.kill Alpha) Ω).frozenLive hfrozen.1)).elim)
        (fun _ => by simpa only [Value.NoHardPendingIn] using hhard_r)
        (fun _ _ => Value.NoHardPendingIn.hardCovered
          (by simpa only [Value.NoHardPendingIn] using hhard_r))
        (fun _ hk => (hk.elim rfl).elim) hvalid₁
        htarget₁
        (hinv.wellFormed.envRead_no_var_of_not_frozen_hctx hread
          (fun hf => hα₀.not_live ((Env.hctx (Γ.kill Alpha) Ω).frozenLive hf.1)))
        (by simpa only [Call.varPayloads] using Call.sequence_varPayloads hsequence)
    obtain ⟨hinv₂, hnosb₂⟩ :=
      hcleanEnv₁.preserve hinv₁ hnosb₁
    exact ⟨Ω₂, v_c, α',
      (ReorgEnd.CheckedAt.single hinv.wellFormedH hinv.cyclicResPairsUnderVar hstep hinv).trans
        (by rw [← hctx₁]; exact hcleanEnv₁.checkedAt hinv₁ hnosb₁),
      hroot₂, hvalid₂, by
        simp only [Value.noLifetimeFor]
        exact ⟨(Or.inl rfl), hnone_c⟩, by
        omega,
      htarget₂, hinv₂, hnosb₂
    ⟩
  · let α' : Option Lifetime := some α
    have hαlive : BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α :=
      BC.LftLiveOpt.of_not_dead (α := some α) hα
    obtain ⟨Ω₁, hwrite⟩ :=
      hread.write_exists (new := .fakeMutLoan α' v_r)
    have hstep : DirectReorgEnd D Δ
        (Env.hctx (Γ.kill Alpha) Ω) Ω Ω₁ :=
      .virtualMutLoan hread hα₀
        (Or.inl ⟨hαlive, rfl⟩)
        hsrc houter hsequence hwrite
    have hroot₁ : EnvRead Ω₁ π (.fakeMutLoan α' v_r) :=
      hwrite.read_written
    have hwrapped :
        SimpleValueEnd (Env.hctx (Γ.kill Alpha) Ω)
          (.fakeMutLoan α' v_r) (.fakeMutLoan α' v_c) :=
      hclean.fakeMutLoan
    obtain ⟨Ω₂, hcleanEnv, hroot₂, hbalanceClean⟩ :=
      hwrapped.lift hroot₁
    have hctx₁ : Env.hctx (Γ.kill Alpha) Ω₁ = Env.hctx (Γ.kill Alpha) Ω :=
      id (ReorgEnd.hctx_eq (.single hstep))
    have hcleanEnv₁ : SimpleReorgEnd (Env.hctx (Γ.kill Alpha) Ω₁) Ω₁ Ω₂ := by
      rw [hctx₁]
      exact hcleanEnv
    have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ := by
      have hnew :
          (Value.fakeMutLoan α' v_r).AllValidLifetimes (Γ.extend Ω.hidden []) :=
        ⟨(BC.LftValid_some.mpr ((hinv.allValid.read hread).2.1)), hvalid_r⟩
      exact hwrite.allValid_hidden hinv.allValid hnew
        (fun _ => hstep.hidden_perm.mem_iff)
    have hvalid₂ := hcleanEnv.allValid hvalid₁
    have hbalanceFirst :=
      Env.hardCount_write_balance
        (Γ := (Env.hctx (Γ.kill Alpha) Ω)) hread hwrite
    have holdPos :
        0 < (Value.virtualMutLoan α₀ α v τ_f τs).hardCountIn (Env.hctx (Γ.kill Alpha) Ω) := by
      simp only [Value.hardCountIn_virtualMutLoan, hα₀.not_live, not_false_eq_true, ↓reduceIte]
      omega
    have hα'valid : BC.LftValid (Env.hctx (Γ.kill Alpha) Ω) α' := (BC.LftValid_some.mpr (hαlive))
    have hnewZero :
        (Value.fakeMutLoan α' v_r).hardCountIn (Env.hctx (Γ.kill Alpha) Ω) = 0 :=
      Value.hardCountIn_eq_zero_iff_noHard.mpr hhard_r
    have hcleanLe :=
      hcleanEnv.hardCount_le (Γ' := (Env.hctx (Γ.kill Alpha) Ω))
    have htarget₁ :
        BC.Env.EndLifetimes D (Γ.kill Alpha) Ω₁.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
          intro target hold
          simp only [Value.toBC]
          rw [hto_r]
          simpa [α', hα, Value.toBC] using hold)
    have htarget₂ :=
      hcleanEnv.endTargetOf (fun _ h => BC.LftDead.of_extend_nil (BC.LftDead.hctx_iff.mp h)) htarget₁
    have hsourceWf :=
      Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
    have hlocalTransform :=
      Value.EndTransform.virtualMutLoan_fakeMutLoan_general (β := some α)
        hinv.wellFormed.declsWf
        hsourceWf hwf_r hsequence hto_r hlinks_r
        (BC.LftLe.refl) (hread.hiddenLive_hctx _)
    have hnewForget : ∀ {Γe : BC.LftCtx},
        EndFieldCtx ((Env.hctx (Γ.kill Alpha) Ω).kill ∅)
          ((Env.hctx (Γ.kill Alpha) Ω).kill ∅) Γe →
        ∀ {Α' : BC.LftSet} {inside : Bool},
        ForgetSide (Env.hctx (Γ.kill Alpha) Ω) ∅ (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π) Α' inside
          (Value.virtualMutLoan α₀ α v τ_f τs) →
        Forgettable D Δ Γe Α' inside
          (Value.virtualMutLoan α₀ α v τ_f τs) →
        Forgettable D Δ Γe Α' inside
          (Value.fakeMutLoan α' v_r) := by
      intro Γe hΓe Α' inside hside hf
      obtain ⟨hbc, hsrc⟩ := Forgettable.virtualMutLoan_inv hf
      obtain ⟨hbcInner, hallow⟩ := bcForgettable_mutLoanLatest_inside_inv (α := some α)
        hinv.wellFormed.declsWf hsourceWf.2.2.2.2.2.1 hsourceWf.2.2.2.2.2.2 hbc
      exact .fakeMutLoan rfl hallow (hforget_r hΓe hside hbcInner hsrc)
    have hback :
        BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅
          (Value.fakeMutLoan α' v_r).toBC
          (Value.virtualMutLoan α₀ α v τ_f τs).toBC := by
      simp only [Value.toBC]
      rw [hto_r]
      exact .mutLoan rfl rfl (BC.LftLe.refl) (.refl)
    obtain ⟨hinv₁, hnosb₁⟩ :=
      hinv.preserve_end_write hnosb hread hwrite hstep
        (.virtualMutLoan hread hα₀ hsequence hac_r hwrite)
        (fun _ => hlocalTransform) hnewForget
        (fun hΓe => hback.mono (hΓe.ctxLe_empty)) (fun hold => by
          simpa only [Value.Endable] using
            hendable_r hold) (by
          intro hfrozen
          simp only [Value.Frozen] at hfrozen
          exact (hα₀.not_live ((Env.hctx (Γ.kill Alpha) Ω).frozenLive hfrozen.1)).elim)
        (fun _ => by simpa only [Value.NoHardPendingIn] using hhard_r)
        (fun _ _ => Value.NoHardPendingIn.hardCovered
          (by simpa only [Value.NoHardPendingIn] using hhard_r))
        (fun _ hk => (hk.elim rfl).elim) hvalid₁
        htarget₁
        (hinv.wellFormed.envRead_no_var_of_not_frozen_hctx hread
          (fun hf => hα₀.not_live ((Env.hctx (Γ.kill Alpha) Ω).frozenLive hf.1)))
        (by simpa only [Call.varPayloads] using Call.sequence_varPayloads hsequence)
    obtain ⟨hinv₂, hnosb₂⟩ :=
      hcleanEnv₁.preserve hinv₁ hnosb₁
    exact ⟨Ω₂, v_c, α',
      (ReorgEnd.CheckedAt.single hinv.wellFormedH hinv.cyclicResPairsUnderVar hstep hinv).trans
        (by rw [← hctx₁]; exact hcleanEnv₁.checkedAt hinv₁ hnosb₁),
      hroot₂, hvalid₂, by
        simp only [Value.noLifetimeFor]
        exact ⟨hα'valid, hnone_c⟩, by
        omega,
      htarget₂, hinv₂, hnosb₂
    ⟩

/-- The constructed give-back endpoint with its actual checked trace. -/
def CheckedMutBorrowEndResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Ω'_r : BC.Env) (π_b π_l : Path) : Prop :=
  ∃ env value lifetime τ_p_0 τ_p τ_c_0 τ_c,
    ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.kill Alpha) Ω) Γ Alpha Ω env ∧
    EnvRead env π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) ∧
    (EnvRead env π_l (.fakeMutLoan lifetime value) ∨
      (lifetime = none ∧ EnvRead env π_l value)) ∧
    Env.AllValidLifetimes Γ env ∧
    env.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) < Ω.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) ∧
    BC.Env.EndLifetimes D (Γ.kill Alpha) env.toBC Ω'_r ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r env ∧
    env.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) env)

/-- The constructed cyclic endpoint with its actual checked trace. -/
def CheckedMutBorrowCyclicResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Ω'_r : BC.Env) (π_b : Path) : Prop :=
  ∃ env ℓ τ_p_0 τ_p τ_c_0 τ_c v_c,
    ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.kill Alpha) Ω) Γ Alpha Ω env ∧
    EnvRead env π_b (.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p τ_c_0 τ_c v_c) ∧
    Env.AllValidLifetimes Γ env ∧
    env.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) < Ω.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) ∧
    BC.Env.EndLifetimes D (Γ.kill Alpha) env.toBC Ω'_r ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r env ∧
    env.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) env)

/-- The cross-value obligations of `Env.WellFormed`, plus `NoHardShrBorrow`, for
    the one environment write that *creates* a cyclic pair
    (`ReorgEnd-MutableBorrow-Cyclic`).

    The whole transport family that discharges them — the path relation
    `Env.CycledPath` and its origin/target transports — lives in
    `Sim/Reorg/EndLifetimes/Cyclic/CyclicPair.lean`; this is the packaging
    `Env.ReorgInvariant.end_mutBorrow` consumes. -/
private theorem Env.cyclicPairCreated_wellFormed {Δ : TyVarCtx}
    {Ξ : BC.LftCtx}
    {Ω Ω₁ : Env} {π_b : Path} {P_l : PathElems}
    {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty} {v v'_c b : Value}
    (hwf : Env.WellFormed D Δ Ξ Ω true)
    (hcl : Env.hctx Ξ Ω = Ξ)
    (hnosb : Ω.NoHardShrBorrow Ξ)
    (hbindings : ∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ Ξ ∅ true)
    (hborrow : EnvRead Ω π_b b)
    (hloan : EnvRead Ω (π_b ++ (PathElem.deref :: P_l))
      (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hfixed : BC.LftDead Ξ (some α₀))
    (hcore : (v.sharedCore D) = τ_c_0)
    (hfuture : HasType D Δ Ξ ∅ v'_c τ_f)
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    (hdataInner : EndWriteData D Δ Ξ ∅
      (.mutLoan vis ℓ α₀ α_l τ_f τs)
      (.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs) true)
    (hdataOuter : EndWriteData D Δ Ξ ∅ b
      (.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p τ_c_0 τ_c v'_c) true)
    (hcl₁ : Env.hctx Ξ Ω₁ = Ξ)
    (hgb : Value.GiveBackBorrow ℓ α₀ τ_p_0 τ_p v b := by giveBack_borrow) :
    Env.WellFormed D Δ Ξ Ω₁ true ∧ Ω₁.NoHardShrBorrow Ξ := by
  rw [← BC.LftCtx.killSet_empty Ξ] at hwf hcl hnosb hbindings hfixed hfuture hcl₁ ⊢
  exact Env.cyclicPairCreated hwf hcl hnosb hbindings hborrow hloan
    hfixed hcore hfuture hwriteInner hwrite hdataInner hdataOuter rfl hcl₁

private theorem Env.ReorgInvariant.end_mutBorrow_dead_checked_from_restored {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b π_l : Path} {ℓ : LoanId} {α₀ α_l : Lifetime} {vis : Bool}
    {α : Option Lifetime} {τ_p_0 τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hα₀ : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀))
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hdichotomy : Path.Disjoint π_l π_b ∨ Path.IsPrefix (π_b ++ [PathElem.deref]) π_l)
    (hcyclicFuture : ¬ Path.Disjoint π_l π_b → HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ v τ_f)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω))
    (hrestored : RestoredSequenceAt D Δ (Env.hctx (Γ.kill Alpha) Ω) (Γ.extend Ω.hidden []) Ω (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π_l) v τ_f τs) :
    (Path.Disjoint π_l π_b → CheckedMutBorrowEndResult D Δ Γ Alpha Ω Ω'_r π_b π_l) ∧
    (¬ Path.Disjoint π_l π_b → CheckedMutBorrowCyclicResult D Δ Γ Alpha Ω Ω'_r π_b) := by
  obtain ⟨v_r, hsequence, hto_r, hwf_r,
      hvalid_r, hclean_r, hlinks_r, hac_r⟩ :=
    hrestored
  /- `ReorgEnd-MutableBorrow-Kill` asks for the enclosing visible shared loans
     of the loan's position as an `OuterSharedLoans` walk; `Env.alphaAt` — the
     index the restore lemma reports — is exactly what such a walk accumulates.
     A path crossing a type-variable wrapper would make the loan `Frozen`, which
     its target-dead initial lifetime forbids. -/
  obtain ⟨π_src, v_src, P_src, hsrc, houter⟩ :
      ∃ (π_src : Path) (v_src : Value) (P_src : Projs),
        EnvRead Ω π_src v_src ∧
        OuterSharedLoans (Env.hctx (Γ.kill Alpha) Ω) Ω ∅ π_src v_src P_src (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π_l) π_l := by
    rcases Env.outerSharedLoans_alphaAt (Γ := (Env.hctx (Γ.kill Alpha) Ω))
        hinv.wellFormed.bindingsWf hinv.wellFormed.cmbHasCml hloan hinv.wellFormed.declsWf with hwalk | hfroz
    · exact hwalk
    · simp only [Value.Frozen] at hfroz
      exact (hα₀.not_live ((Env.hctx (Γ.kill Alpha) Ω).frozenLive hfroz.1)).elim
  have hendable_r :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable
        D Δ (Env.hctx (Γ.kill Alpha) Ω) →
      v_r.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) := by
    intro hold
    simp only [Value.Endable] at hold
    have h := Value.Endable.of_toBC (Γ := Env.hctx (Γ.kill Alpha) Ω) (Alpha := ∅)
      hto_r (subset_refl _) hwf_r
      (fun α hα => by
        rw [BC.LftCtx.killSet_empty]
        exact (Env.hctx (Γ.kill Alpha) Ω).frozenLive hα)
      (by rw [BC.LftCtx.killSet_empty]; exact hold)
    rwa [BC.LftCtx.killSet_empty] at h
  /- The hard-obligation bound the backward transport reports: the value given
     back to the loan carries no more hard obligations than the value the borrow
     retained. This is what makes `Env.hardCountIn` decrease. -/
  have hclean_v := Value.hardCountIn_le_of_forall hclean_r
  let τ_c := v.toBC
  let τ_c_0 := (v.sharedCore D)
  obtain ⟨Ω_r, hto, hend⟩ :=
    hinv.bcEnd
  rw [← hto] at hend
  have hαPending : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α :=
    .leDead hα₀ (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf).1
  have hvWeak : v.WeakWellFormed D Δ :=
    (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf).2.2.2.1.weak
      hinv.wellFormed.declsWf
  by_cases hdisj : Path.Disjoint π_l π_b
  case neg =>
    /- **`ReorgEnd-MutableBorrow-Cyclic`.**  The mutable loan does not sit
       beside its borrow but strictly *inside* it, so the borrowed value cannot
       be given back: the pair becomes cyclic instead. The whole rule is a
       **single** environment write at `π_b`; the loan is turned into a cyclic
       mutable loan at the *value* level, before the environment ever sees a
       cyclic mutable borrow. -/
    refine ⟨fun hp => (hdisj hp).elim, fun _ => ?_⟩
    have hinside : Path.IsPrefix (π_b ++ [PathElem.deref]) π_l :=
      hdichotomy.resolve_left hdisj
    have hprefix : Path.IsPrefix π_b π_l :=
      ⟨hinside.1, List.IsPrefix.trans ⟨[PathElem.deref], rfl⟩ hinside.2⟩
    have hne : π_l ≠ π_b := by
      intro heq
      subst π_l
      have hvalue := EnvRead.det hborrow hloan
      simp at hvalue
    obtain ⟨P_l, hπ_l, hreadInner⟩ :=
      hborrow.mutBorrow_prefix_inner hloan hprefix hne
    have hD := hinv.wellFormed.declsWf
    have hloanWf := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
    have hborrowWf := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
    have hborrowValid := hinv.allValid.read hborrow
    have hvHL : v.HiddenLive (Env.hctx (Γ.kill Alpha) Ω) := hborrow.hiddenLive_hctx _
    have hvAD : v.AnchorsDead (Env.hctx (Γ.kill Alpha) Ω) :=
      Value.AnchorsDead.hctx_iff_hctx.mp
        (hborrow.mutBorrow_anchorsDead hinv.hiddenWf.2.2.2.2 (Iff.rfl.mp hα₀))
    have hvWf : v.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ true :=
      hborrowWf.2.2.2.1.change_alpha (hHL := hvHL)
        fun _ hβ => Or.inl (BC.LftSet.dead_of_mem_filterLe hα₀ hβ)
    /- The live/dead split on the loan's current lifetime, identical to the
       `-Kill` branch. -/
    obtain ⟨α'_l, hsplit, hα'valid, hα'le⟩ :
        ∃ α'_l : Option Lifetime,
          ((BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α_l ∧ α'_l = some α_l) ∨
            (BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α_l) ∧ α'_l = none)) ∧
          BC.LftValid (Env.hctx (Γ.kill Alpha) Ω) α'_l ∧
          BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α'_l (some α_l) := by
      by_cases hα_l : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α_l)
      · exact ⟨none, Or.inr ⟨hα_l, rfl⟩,
          (Or.inl rfl), BC.LftLe.deadLe (.emptyDead rfl)⟩
      · have hlive : BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α_l :=
          BC.LftLiveOpt.of_not_dead (α := some α_l) hα_l
        exact ⟨some α_l, Or.inl ⟨hlive, rfl⟩,
          (BC.LftValid_some.mpr (hlive)), BC.LftLe.refl⟩
    /- Step 1: rewrite the loan into a cyclic mutable loan *inside* `v`. -/
    obtain ⟨v'_c, hwriteInner⟩ :=
      read_write_exists hreadInner (.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs)
    /- The replacement is *not* well formed at `∅` — its future sequence lives
       at the index the descent into `v` reaches — so the transport form of
       `Value.endWrite_preserves`, which states the obligation at exactly that
       index, is the one that applies. -/
    have hcmlWf : ∀ {Α : BC.LftSet},
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).WellFormed
          D Δ (Env.hctx (Γ.kill Alpha) Ω) Α true →
        (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).WellFormed
          D Δ (Env.hctx (Γ.kill Alpha) Ω) Α true := by
      intro Α hold
      refine ⟨?_, fun _ h => absurd h (Finset.notMem_empty _), hold.2.2.1,
        hold.2.2.2.1, hold.2.2.2.2⟩
      intro hhidden
      exact BC.LftDead.leDead (hold.2.1 hhidden) hα'le
    have hcmlForget : ∀ {Α' : BC.LftSet} {inside : Bool},
        Forgettable D Δ (Env.hctx (Γ.kill Alpha) Ω) Α' inside
          (Value.mutLoan vis ℓ α₀ α_l τ_f τs) →
        Forgettable D Δ (Env.hctx (Γ.kill Alpha) Ω) Α' inside
          (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs) := by
      intro Α' inside hold
      exact .cyclicMutLoan rfl
        (.subtype (.mutLoan rfl rfl hα'le (.refl)) (Forgettable.mutLoan_inv hold))
    have hcmlEnd :
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) →
        (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) := by
      intro h
      simpa only [Value.Endable] using h
    have hcmlFrozen :
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Frozen (Env.hctx (Γ.kill Alpha) Ω) →
        (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).Frozen (Env.hctx (Γ.kill Alpha) Ω) := by
      intro hfrozen
      simp only [Value.Frozen] at hfrozen
      exact (hα₀.not_live ((Env.hctx (Γ.kill Alpha) Ω).frozenLive hfrozen.1)).elim
    have hcmlSub :
        BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅
          (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).toBC
          (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact .mutLoan rfl rfl hα'le (.refl)
      | false =>
          simp only [Value.toBC]
          exact .refl
    have hloanValid := hinv.allValid.read hloan
    have hα'Live : BC.LftValid (Γ.extend Ω.hidden []) α'_l := by
      rcases hsplit with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (BC.LftValid_some.mpr (hloanValid.2.1))
      · trivial
    have hk0 := BC.LftCtx.killSet_empty (Env.hctx (Γ.kill Alpha) Ω)
    have hpres :=
      Value.endWrite_preserves_transport (hidden := true)
        (Γ := Env.hctx (Γ.kill Alpha) Ω) (Alpha := ∅)
        hD (EndFieldCtx.self _) (by rw [hk0]; exact hvWf) (by simp) hreadInner hwriteInner
        (fun {mode} hm => by
          have hmt : mode = true := hm rfl
          subst hmt
          rw [hk0]
          exact hcmlWf) (fun {_} hΓe {_} {_} hold => .cyclicMutLoan rfl
            (.subtype (.mutLoan rfl rfl
              (hΓe.ctxLe_empty.lftLe hα'le) (.reflOld rfl))
              (Forgettable.mutLoan_inv hold))) (by rw [hk0]; exact hcmlEnd)
        (by rw [hk0]; exact hcmlFrozen)
        (fun hΓe => hcmlSub.mono (hΓe.ctxLe_empty))
        hborrowValid.2.2.2.2 ⟨hα'Live, fun _ h => by simp at h, hloanValid.2.2.1, hloanValid.2.2.2⟩
        (fun η h => by
          rw [hk0]
          exact (Env.hctx_live_mem_iff _ _ η).2 (Or.inr (hborrow.hidden_subset η h)))
    have hv'Wf : v'_c.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ true := by
      have h := hpres.wellFormed
      rwa [hk0] at h
    have hpresSub :
        BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅ v'_c.toBC v.toBC := by
      have h := hpres.subtype
      rwa [hk0] at h
    have hv'Valid : v'_c.AllValidLifetimes (Γ.extend Ω.hidden []) :=
      Value.AllValidLifetimes.write hborrowValid.2.2.2.2 hwriteInner
        ⟨hα'Live, fun _ h => by simp at h, hloanValid.2.2.1, hloanValid.2.2.2⟩
    have hv'HL : v'_c.HiddenLive (Env.hctx (Γ.kill Alpha) Ω) := fun η hη => by
      rcases hwriteInner.hidden_subset η hη with h | h
      · exact hvHL η h
      · simp [Value.hidden] at h
    have hv'AD : v'_c.AnchorsDead (Env.hctx (Γ.kill Alpha) Ω) :=
      hwriteInner.anchorsDead (by simp [Value.AnchorsDead]) hvAD
    /- Step 2: the single environment write that creates the pair. -/
    obtain ⟨Ω₁, hwrite_b⟩ :=
      hborrow.write_exists
        (new := .cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) v'_c.toBC v'_c)
    have hstep : DirectReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω₁ :=
      .mutBorrowCyclic hborrow (hπ_l ▸ hloan)
        hα₀ hsplit hwriteInner hwrite_b
    /- The stored types and the well-formedness of the new value. -/
    have hcmbSub :
        BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅
          (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) v'_c.toBC v'_c).toBC
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).toBC := by
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hαPending) (.refl)
        (hpresSub.mono_alpha (Finset.empty_subset _))
    have hcurrentCompat : BC.Compat D v.toBC τ_p := hborrowWf.2.1
    have hretainedCompat : BC.Compat D v'_c.toBC τ_p :=
      BC.Compat.trans (hpresSub.toCompatRec hD hv'Wf.toBC hv'Wf.toBC_closed) hcurrentCompat
    /- The pinned initial current view is the shared core of the original
       borrowed value: it is a shared view of the original image, which is
       below the image of the rebuilt value (the loan's lifetime only moves
       to a dead one). -/
    have hcmlUp :
        BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅
          (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC
          (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).toBC := by
      have hle : BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) (some α_l) α'_l := by
        rcases hsplit with ⟨_, rfl⟩ | ⟨hdead, rfl⟩
        · exact BC.LftLe.refl
        · exact BC.LftLe.deadLe hdead
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact .mutLoan rfl rfl hle (.refl)
      | false =>
          simp only [Value.toBC]
          exact .refl
    have hvUp : BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅ v.toBC v'_c.toBC :=
      Value.write_subtype_forward hreadInner hwriteInner hcmlUp hvWf.annotationsWf
    have hcoreBC := Value.sharedCore_toBC hD hvWf
    have hcoreWf : BC.Ty.WellFormed D Δ.toBC (v.sharedCore D) :=
      (hvWf.weak hD).sharedCore_wf hD
    have hcoreShared :
        BC.SharedSubtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) (v.sharedCore D) v'_c.toBC :=
      BC.SubtypeM.trans hcoreBC (hvUp.toSharedRec)
    have hcmbWf :
        (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) v'_c.toBC v'_c).WellFormed
          D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ true :=
      ⟨hretainedCompat.symm, (.emptyDead rfl),
        BC.SubtypeM.refl, hv'Wf,
        hborrowWf.2.2.2.2, (hv'Wf.weak hD).toBCWF, hborrowWf.2.2.1, hcoreShared, hcoreWf⟩
    have hcmbEnd :
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) →
        (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) v'_c.toBC v'_c).Endable
          D Δ (Env.hctx (Γ.kill Alpha) Ω) := by
      intro hold
      simp only [Value.Endable] at hold ⊢
      /- `Value.Endable` of a cyclic mutable borrow is the BC endability of its
         projection, and the projection's current type is `v'_c.toBC`. The
         give-back half comes from the borrow's own; the recursive half is the
         retained value's endability, replayed at `hidden = false` and pushed
         through `Value.Endable.toBC`. -/
      refine .mutBorrow (α := none) rfl
        (fun _ => BC.Subtype.trans hpresSub (hold.1 hαPending)) ?_
      have hpresEnd :=
        Value.endWrite_preserves_transport (hidden := false)
          (Γ := Env.hctx (Γ.kill Alpha) Ω) (Alpha := ∅)
          hD (EndFieldCtx.self _) (by rw [hk0]; exact hvWf) (fun _ => by rw [hk0]; exact hold.2) hreadInner hwriteInner
          (fun {mode} hm => by
            have hmt : mode = true := hm rfl
            subst hmt
            rw [hk0]
            exact hcmlWf) (fun {_} hΓe {_} {_} hold => .cyclicMutLoan rfl
            (.subtype (.mutLoan rfl rfl
              (hΓe.ctxLe_empty.lftLe hα'le) (.reflOld rfl))
              (Forgettable.mutLoan_inv hold))) (by rw [hk0]; exact hcmlEnd)
          (by rw [hk0]; exact hcmlFrozen)
        (fun hΓe => hcmlSub.mono (hΓe.ctxLe_empty))
          hborrowValid.2.2.2.2 ⟨hα'Live, fun _ h => by simp at h, hloanValid.2.2.1, hloanValid.2.2.2⟩
        (fun η h => by
          rw [hk0]
          exact (Env.hctx_live_mem_iff _ _ η).2 (Or.inr (hborrow.hidden_subset η h)))
      have hend' := Value.Endable.toBC hv'Wf (hpresEnd.endable rfl)
      rwa [hk0] at hend'
    have hcmbFrozen :
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).Frozen (Env.hctx (Γ.kill Alpha) Ω) →
        (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) v'_c.toBC v'_c).Frozen
          (Env.hctx (Γ.kill Alpha) Ω) := by
      intro hfrozen
      simp only [Value.Frozen] at hfrozen
      exact (hα₀.not_live ((Env.hctx (Γ.kill Alpha) Ω).frozenLive hfrozen.1)).elim
    /- The cyclic mutable borrow *is* well formed at `∅`, so its index-generic
       and forgettability obligations both come from that one fact. -/
    have hcmbWfAt : ∀ {Α : BC.LftSet},
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).WellFormed
          D Δ (Env.hctx (Γ.kill Alpha) Ω) Α true →
        (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) v'_c.toBC v'_c).WellFormed
          D Δ (Env.hctx (Γ.kill Alpha) Ω) Α true :=
      fun _ => hcmbWf.of_empty_alpha
    have hcmbValid :
        (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) v'_c.toBC v'_c).AllValidLifetimes
          (Γ.extend Ω.hidden []) :=
      ⟨(Or.inl rfl), fun _ h => by simp at h, hborrowValid.2.2.1, hborrowValid.2.2.2.1,
        Value.sharedCore_allLive hborrowValid.2.2.2.2,
        toBC_allLive (hv'Wf.weak hD) hv'Valid rfl, hv'Valid⟩
    /- Forgettable-CyclicMutableBorrow forgets the retained value itself: the write of the
       cyclic loan keeps the borrow's content forgettable (`Value.endWrite_preserves_transport`,
       the cyclic loan carrying the mutable loan's premise). -/
    have hpresF :=
      Value.endWrite_preserves_transport (hidden := true)
        (Γ := Env.hctx (Γ.kill Alpha) Ω) (Alpha := ∅)
        hD (EndFieldCtx.self _) (by rw [hk0]; exact hvWf) (fun h => by cases h) hreadInner
        hwriteInner
        (fun {mode} hm => by
          have hmt : mode = true := hm rfl
          subst hmt
          rw [hk0]
          exact hcmlWf) (fun {_} hΓe {_} {_} hold => .cyclicMutLoan rfl
          (.subtype (.mutLoan rfl rfl
            (hΓe.ctxLe_empty.lftLe hα'le) (.reflOld rfl))
            (Forgettable.mutLoan_inv hold))) (by rw [hk0]; exact hcmlEnd)
        (by rw [hk0]; exact hcmlFrozen)
      (fun hΓe => hcmlSub.mono (hΓe.ctxLe_empty))
        hborrowValid.2.2.2.2 ⟨hα'Live, fun _ h => by simp at h, hloanValid.2.2.1, hloanValid.2.2.2⟩
      (fun η h => by
        rw [hk0]
        exact (Env.hctx_live_mem_iff _ _ η).2 (Or.inr (hborrow.hidden_subset η h)))
    have hcmbForgetE : ∀ {Γe : BC.LftCtx},
        EndFieldCtx ((Env.hctx (Γ.kill Alpha) Ω).kill ∅)
          ((Env.hctx (Γ.kill Alpha) Ω).kill ∅) Γe →
        ∀ {Α : BC.LftSet} {inside : Bool},
        Forgettable D Δ Γe Α inside (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v) →
        Forgettable D Δ Γe Α inside
          (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) v'_c.toBC v'_c) := by
      intro Γe hΓe Α inside hf
      have hle := hΓe.ctxLe_empty
      obtain ⟨hsubKill, hfv⟩ := Forgettable.mutBorrow_inv hf
      rw [BC.LftCtx.kill_eq_of_dead (hle.lftDead hαPending)] at hsubKill
      exact .cyclicMutBorrow rfl (BC.Subtype.trans (hpresSub.mono hle) hsubKill)
        (hpresF.forgettable hΓe ForgetSide.inside hfv).change_alpha_inside
    have hcmbForget : ∀ {Α : BC.LftSet} {inside : Bool},
        Forgettable D Δ (Env.hctx (Γ.kill Alpha) Ω) Α inside
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v) →
        Forgettable D Δ (Env.hctx (Γ.kill Alpha) Ω) Α inside
          (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) v'_c.toBC v'_c) :=
      hcmbForgetE (by rw [hk0]; exact EndFieldCtx.self _)
    /- The kill side: the write transported in `Ξ` with the endability of the source lifted
       there (`Env.ReorgInvariant.endableOrNoHardΞ`). The borrow's head dies; its kill-step cover
       moves to the retained value, whose dying loan becomes a cyclic one. -/
    have hcmlCov : v.HardCovered D Δ
        (Env.hctx (Γ.kill Alpha) Ω) →
        v'_c.HardCovered D Δ
          (Env.hctx (Γ.kill Alpha) Ω) := fun hcov =>
      Value.HardCovered.write hwriteInner hcmlSub
        (fun h _ => (hα₀.not_live h).elim) (fun _ hk => (hk.elim rfl).elim) hreadInner
        hvWf.annotationsWf hcov
    have hpresB := EnvWrite.endWrite_preserves_transport_side
        (Γ := Env.hctx (Γ.kill Alpha) Ω) (Alpha := ∅)
        (Γh := Env.hctx (Γ.kill Alpha) Ω)
        hD (EndFieldCtx.self _) (by rw [hk0]; exact hinv.wellFormed.bindingsWf)
        (by rw [hk0]; exact hinv.endableOrNoHardΞ) (by rw [hk0]; exact hinv.anonDroppable)
        hborrow hwrite_b
        (fun {mode} hm => by
          have hmt : mode = true := hm rfl
          subst hmt
          rw [hk0]
          exact hcmbWfAt)
        (fun {_} hΓe {_} {_} _ hf => hcmbForgetE hΓe hf)
        (by rw [hk0]; exact hcmbEnd) (fun h => (hα₀.not_live h.1).elim)
        (fun h _ => (hα₀.not_live h).elim) hcmbSub
        (fun _ hk => by
          rcases hk with ⟨w, _, _, _, _, _, heq, -, hw⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩, -⟩ |
            ⟨_, _, _, _, _, _, _, _, _, ⟨⟩, -⟩
          injection heq with _ _ _ _ _ hw'
          subst hw'
          exact .node trivial fun e c hc _ => by
            cases e with
            | cycle =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                exact hcmlCov hw
            | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc)
        (by rw [hk0]; exact hcmbFrozen)
        (fun hΓe => hcmbSub.mono hΓe.ctxLe_empty) hinv.allValid hcmbValid
        (by
          rw [hk0]
          exact fun x hx => (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx))
    have hbindings₁ :
        ∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ true := by
      have h := hpresB.bindingsWf
      rwa [hk0] at h
    have hallΞ₁ : Env.EndableOrNoHard D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (Env.hctx (Γ.kill Alpha) Ω) Ω₁ := by
      have h : Env.EndableOrNoHard D Δ ((Env.hctx (Γ.kill Alpha) Ω).kill ∅)
          (Env.hctx (Γ.kill Alpha) Ω) Ω₁ := fun {_} {_} hm => hpresB.endable hm
      rwa [hk0] at h
    have hdropΞ₁ : Env.AnonDroppable D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω₁ := by
      have h : Env.AnonDroppable D Δ ((Env.hctx (Γ.kill Alpha) Ω).kill ∅) Ω₁ :=
        fun {_} {_} hm hb => hpresB.anonDroppable hm hb
      rwa [hk0] at h
    obtain ⟨hhidMem, hhw₁⟩ := Env.HiddenWfEnd.directReorgEnd_selfref_hctx hstep
      (.cyclicBorrow hborrow hwrite_b hreadInner hwriteInner (fun _ h => h) fun h => by
        have hd := h.1
        rw [BC.LftCtx.kill_eq_of_dead hα₀] at hd
        exact ⟨hd, h.2⟩) hinv.hiddenWf
    have hctx₁ : Env.hctx (Γ.kill Alpha) Ω₁ = Env.hctx (Γ.kill Alpha) Ω :=
      id (ReorgEnd.hctx_eq (.single hstep))
    have hliveΞ : ∀ x ∈ Ω.hidden, x ∈ (Env.hctx (Γ.kill Alpha) Ω).live :=
      fun x hx => (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx)
    /- Lifetime validity. -/
    have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ :=
      hwrite_b.allValid_hidden hinv.allValid hcmbValid hhidMem
    /- The hard-obligation count strictly decreases: the borrow's own `α₀` and
       the loan's `α₀` both go, and the cyclic loan's lifetime is not hard. -/
    have hinnerLt :
        v'_c.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) < v.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) := by
      refine Value.hardCount_write_lt hreadInner hwriteInner ?_
      simp only [Value.hardCountIn_mutLoan, Value.hardCountIn_cyclicMutLoan,
        hα₀.not_live, hα'valid, not_false_eq_true, not_true_eq_false, ↓reduceIte]
      omega
    have hlt : Ω₁.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) < Ω.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) := by
      refine Env.hardCount_write_lt hborrow hwrite_b ?_
      simp only [Value.hardCountIn_mutBorrow, Value.hardCountIn_cyclicMutBorrow,
        hα₀.not_live, not_false_eq_true, ↓reduceIte]
      omega
    /- The BC step is the same `End-MutableBorrow` the `-Kill` branch takes. -/
    have hcmlSameEnd : ∀ {target : BC.Ty},
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC.EndLifetimes D (Γ.kill Alpha) target →
        (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).toBC.EndLifetimes
          D (Γ.kill Alpha) target := by
      intro target hold
      cases vis with
      | false =>
          simpa only [Value.toBC] using hold
      | true =>
          rcases hsplit with ⟨hlive, rfl⟩ | ⟨hdead, rfl⟩
          · simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some, BC.LftVar.ofOpt_none] using hold
          · have hold' :
                BC.Ty.EndLifetimes D (Γ.kill Alpha)
                  (.mutLoan (some α_l) (latestFuture τ_f τs)) target := by
              simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some,
                  BC.LftVar.ofOpt_none] using hold
            simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some, BC.LftVar.ofOpt_none] using
              BC.Ty.EndLifetimes.mutLoan_none_left (BC.LftDead.of_extend_nil (BC.LftDead.hctx_iff.mp hdead)) hold'
    have htarget₁ :
        BC.Env.EndLifetimes D (Γ.kill Alpha) Ω₁.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        hend hborrow hwrite_b (by
          intro target hold
          have hold' :
              BC.Ty.EndLifetimes D (Γ.kill Alpha)
                (.mutBorrow none τ_p v.toBC) target := by
            exact BC.Ty.EndLifetimes.mutBorrow_none_left (BC.LftDead.of_extend_nil (BC.LftDead.hctx_iff.mp hαPending))
              (by simpa only [Value.toBC] using hold)
          cases hold' with
          | symbolic hv | ifThenElse hv => cases hv
          | resLoan hv | resBorrow hv => cases hv
          | mutBorrowDead hsource htarget hmem hp hc =>
              injection hsource with hαx hpx hcx
              simp only [BC.LftVar.none_eq_monadLift] at hαx
              subst hαx
              subst hpx
              subst hcx
              simp only [Value.toBC]
              exact .mutBorrowDead rfl htarget (.emptyDead rfl) hp
                (BC.Ty.EndLifetimes.write_left_llbca
                  hc hreadInner hwriteInner hcmlSameEnd)
          | mutBorrowLive hsource htarget hnot hp hc =>
              injection hsource with hαx hpx hcx
              simp only [BC.LftVar.none_eq_monadLift] at hαx
              subst hαx
              exact hnot.elim
          | var hsource _ => cases hsource
          | lit hsource _ => cases hsource
          | fnPtr hsource => cases hsource
          | tuple hsource _ _ _ => cases hsource
          | shrBorrowDead hsource _ _ _ => cases hsource
          | shrBorrowLive hsource _ _ _ => cases hsource
          | mutLoanDead hsource _ _ _ => cases hsource
          | mutLoanLive hsource _ _ _ => cases hsource
          | shrLoanDead hsource _ _ _ => cases hsource
          | shrLoanLive hsource _ _ _ => cases hsource
          | box hsource _ _ => cases hsource
          | bot hsource _ => cases hsource
          | adt | variants => simp only [reduceCtorEq] at *
          | cons => simp_all)
    obtain ⟨hwf₁Ξ, hnosb₁Ξ⟩ :=
      Env.cyclicPairCreated_wellFormed
        hinv.wellFormedH (Env.hctx_idem _ _) hnosb
        hbindings₁ hborrow (hπ_l ▸ hloan)
        hα₀ rfl
        (BC.Subtype.trans hpresSub (hcyclicFuture hdisj))
        hwriteInner hwrite_b
        ⟨(fun {_} {mode} hm => by
            have hmt : mode = true := hm rfl
            subst hmt
            rw [hk0]
            exact hcmlWf),
          (by rw [hk0]; exact hcmlForget), (by rw [hk0]; exact hcmlEnd),
          (by rw [hk0]; exact hcmlFrozen), (by rw [hk0]; exact hcmlSub)⟩
        ⟨(fun {_} {mode} hm => by
            have hmt : mode = true := hm rfl
            subst hmt
            rw [hk0]
            exact hcmbWfAt),
          (by rw [hk0]; exact hcmbForget), (by rw [hk0]; exact hcmbEnd),
          (by rw [hk0]; exact hcmbFrozen), (by rw [hk0]; exact hcmbSub)⟩
        (Env.hctx_hctx_of_hctx_eq _ (ReorgEnd.hctx_eq (.single hstep)))
    have hX₁ : ∀ x ∈ Ω₁.hidden, x ∉ (Γ.kill Alpha).live := fun x hx =>
      Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha x ((hhidMem x).1 hx)
    have hwf₁ : Env.WellFormed D Δ (Γ.kill Alpha) Ω₁ true :=
      hwf₁Ξ.congr_hctx ((Env.hctx_hctx_of_hctx_eq _ (ReorgEnd.hctx_eq (.single hstep))).trans hctx₁.symm)
        hinv.wellFormed.tyVarsWf
    have hnosb₁ : Ω₁.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω₁) := by
      rw [hctx₁]
      exact hnosb₁Ξ
    have hendable₁ : Env.EndableOrNoHard D Δ (Env.hctx (Γ.kill Alpha) Ω₁)
        (Env.hctx (Γ.kill Alpha) Ω₁) Ω₁ :=
      Env.EndableOrNoHard.of_hctx_eq hctx₁ hallΞ₁
    have hdrop₁ : Env.AnonDroppable D Δ (Env.hctx (Γ.kill Alpha) Ω₁) Ω₁ := by
      rw [hctx₁]
      exact hdropΞ₁
    have hπb : PathElem.var ∉ π_b.projs :=
      hinv.wellFormed.envRead_no_var_of_not_frozen_hctx hborrow
        (fun hf => hα₀.not_live ((Env.hctx (Γ.kill Alpha) Ω).frozenLive hf.1))
    have hpayb : Call.varPayloads
        (.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) v'_c.toBC v'_c) =
        Call.varPayloads (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) := by
      simp only [Call.varPayloads]
      exact hwriteInner.varPayloads_eq_of_no_var hreadInner
        ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).read_no_var
          (hborrow.append (.derefMutBorrow rfl rfl (.base rfl rfl))) hreadInner
          (fun hf => (BC.LftDead.of_extend_nil (BC.LftDead.hctx_iff.mp hα₀)).not_live ((Γ.kill Alpha).frozenLive hf.1)))
        (by simp only [Call.varPayloads])
    exact ⟨Ω₁, ℓ, τ_p_0, τ_p, (v.sharedCore D), v'_c.toBC, v'_c,
      ReorgEnd.CheckedAt.single hinv.wellFormedH hinv.cyclicResPairsUnderVar hstep hinv, hwrite_b.read_written,
      hvalid₁, hlt, htarget₁,
      Env.ReorgInvariant.PreFlip.toReorgV (hvf := hinv.varFrozen.write_samePayloads hborrow
          hwrite_b hπb hpayb) ⟨hinv.group, hendable₁, hvalid₁,
        ⟨Ω₁.toBC, rfl, htarget₁⟩, hwf₁, hdrop₁,
        Env.CyclicResPairsUnderVar.envWrite_no_var hinv.cyclicResPairsUnderVar
          hinv.wellFormed hwf₁ hborrow hwrite_b hπb hpayb,
        hstep.borrowDepAcyclic hinv.borrowDepAcyclic, hhw₁,
        by
          have h := Env.cyclicPair_pinnedLinksAt (Γ := Env.hctx (Γ.kill Alpha) Ω)
            (Alpha := ∅) hinv.wellFormed.declsWf (by rw [hk0]; exact hinv.wellFormedH)
            (by rw [hk0]; exact Env.hctx_idem _ _) hborrow (hπ_l ▸ hloan) hwriteInner hwrite_b
            ⟨(fun {_} {mode} hm => by
                have hmt : mode = true := hm rfl
                subst hmt
                rw [hk0]
                exact hcmlWf),
              (by rw [hk0]; exact hcmlForget), (by rw [hk0]; exact hcmlEnd),
              (by rw [hk0]; exact hcmlFrozen), (by rw [hk0]; exact hcmlSub)⟩
            ⟨(fun {_} {mode} hm => by
                have hmt : mode = true := hm rfl
                subst hmt
                rw [hk0]
                exact hcmbWfAt),
              (by rw [hk0]; exact hcmbForget), (by rw [hk0]; exact hcmbEnd),
              (by rw [hk0]; exact hcmbFrozen), (by rw [hk0]; exact hcmbSub)⟩
            (by rw [hk0]; exact hinv.pinnedLinks.at_hctx)
          rw [hk0, ← hctx₁] at h
          exact h.toPinnedLinks_hctx, hstep.anchorsAcyclicW hinv.anchorsAcyclic, hstep.upWfPair hinv.upWf⟩,
      hnosb₁⟩
  refine ⟨fun _ => ?_, fun hn => (hn hdisj).elim⟩
  by_cases hα_l : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α_l)
  · let α'_l : Option Lifetime := none
    obtain ⟨Ω₁, hwrite_b⟩ :=
      hborrow.write_exists
        (new := .deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none)
    have hloan₁ : EnvRead Ω₁ π_l
        (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
      (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
    obtain ⟨Ω₂, hwrite_l⟩ :=
      hloan₁.write_exists
        (new := if vis then Value.fakeMutLoan α'_l v_r else v_r)
    have hstep : DirectReorgEnd D Δ
        (Env.hctx (Γ.kill Alpha) Ω) Ω Ω₂ :=
      .mutBorrowKill hborrow hloan hdisj.symm
        hα₀ (Or.inr ⟨hα_l, rfl⟩)
        hwrite_b hsrc houter hsequence hwrite_l
    have hroot₂ : EnvRead Ω₂ π_l
        (if vis then Value.fakeMutLoan α'_l v_r else v_r) :=
      hwrite_l.read_written
    have hborrow₂ : EnvRead Ω₂ π_b
        (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) :=
      (EnvWrite.read_disjoint hwrite_l hdisj).mpr
        hwrite_b.read_written
    have hvalid₁ : ∀ p ∈ Ω₁.bindings, p.2.AllValidLifetimes (Γ.extend Ω.hidden []) := by
      have hold := hinv.allValid.read hborrow
      have hnew :
          (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).AllValidLifetimes
            (Γ.extend Ω.hidden []) :=
        ⟨(Or.inl rfl), hold.2.2.1, hold.2.2.2.1, Value.sharedCore_allLive hold.2.2.2.2,
          toBC_allLive hvWeak hold.2.2.2.2 rfl⟩
      exact hwrite_b.allValid_in
        (fun r hr => Value.AllValidLifetimes.hctx_iff.mp (hinv.allValid r hr)) hnew
    have hvalid₂ : Env.AllValidLifetimes Γ Ω₂ := by
      have hnew :
          (if vis then Value.fakeMutLoan α'_l v_r else v_r).AllValidLifetimes
            (Γ.extend Ω.hidden []) := by
        cases vis with
        | true =>
            show (Value.fakeMutLoan α'_l v_r).AllValidLifetimes (Γ.extend Ω.hidden [])
            exact ⟨(Or.inl rfl), hvalid_r⟩
        | false =>
            show v_r.AllValidLifetimes (Γ.extend Ω.hidden [])
            exact hvalid_r
      unfold Env.AllValidLifetimes
      simp only [Value.AllValidLifetimes.hctx_iff]
      rw [BC.LftCtx.extend_nil_congr Γ
        (fun _ => hstep.hidden_perm.mem_iff)]
      exact hwrite_l.allValid_in hvalid₁ hnew
    have hbalanceBorrow :=
      Env.hardCount_write_balance
        (Γ := (Env.hctx (Γ.kill Alpha) Ω)) hborrow hwrite_b
    have hdeadZero :
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).hardCountIn (Env.hctx (Γ.kill Alpha) Ω) = 0 := by
      rfl
    rw [hdeadZero] at hbalanceBorrow
    have hbalanceLoan :=
      Env.hardCount_write_balance
        (Γ := (Env.hctx (Γ.kill Alpha) Ω)) hloan₁ hwrite_l
    have hborrowCount :
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).hardCountIn (Env.hctx (Γ.kill Alpha) Ω) =
          1 + v.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) := by
      simp only [Value.hardCountIn_mutBorrow, hα₀.not_live, not_false_eq_true, ↓reduceIte]
    have hloanPos :
        0 < (Value.mutLoan vis ℓ α₀ α_l τ_f τs).hardCountIn (Env.hctx (Γ.kill Alpha) Ω) := by
      simp only [Value.hardCountIn_mutLoan, hα₀.not_live, not_false_eq_true, ↓reduceIte]
      omega
    have hgivenCount :
        (if vis then Value.fakeMutLoan α'_l v_r else v_r).hardCountIn (Env.hctx (Γ.kill Alpha) Ω) =
          v_r.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) := by
      cases vis with
      | true => rfl
      | false => rfl
    have htarget₁ :
        BC.Env.EndLifetimes D (Γ.kill Alpha) Ω₁.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        hend hborrow hwrite_b (by
          intro target hold
          have hold' :
              BC.Ty.EndLifetimes D (Γ.kill Alpha)
                (.mutBorrow α τ_p v.toBC) target := by
            simpa only [τ_c, Value.toBC] using hold
          simpa [τ_c, Value.toBC] using
            BC.Ty.EndLifetimes.mutBorrow_none_left (BC.LftDead.of_extend_nil (BC.LftDead.hctx_iff.mp hαPending)) hold')
    have htarget₂ :
        BC.Env.EndLifetimes D (Γ.kill Alpha) Ω₂.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        htarget₁ hloan₁ hwrite_l (by
          intro target hold
          cases vis with
          | true =>
              /- `toBC`'s visible-ML case: the loan is a mutable loan in the BC
                 view, and so is the fake mutable loan given back, so
                 `End-MutableLoan-Dead` relates the two. -/
              show BC.Ty.EndLifetimes D (Γ.kill Alpha)
                (Value.fakeMutLoan α'_l v_r).toBC target
              simp only [Value.toBC]
              rw [hto_r]
              have hold' :
                  BC.Ty.EndLifetimes D (Γ.kill Alpha)
                    (.mutLoan (some α_l) (latestFuture τ_f τs))
                    target := by
                simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some,
                    BC.LftVar.ofOpt_none] using hold
              simpa [α'_l, hα_l, Value.toBC] using
                BC.Ty.EndLifetimes.mutLoan_none_left (BC.LftDead.of_extend_nil (BC.LftDead.hctx_iff.mp hα_l)) hold'
          | false =>
              /- `toBC`'s hidden-ML case: the loan is absent from the BC view, and
                 the bare value written back converts to exactly the loan's own
                 BC image `latestFuture τ_f τ̄s`, so the BC end point does not
                 move at all. -/
              show BC.Ty.EndLifetimes D (Γ.kill Alpha) v_r.toBC target
              rw [hto_r]
              simpa only [Value.toBC] using hold)
    obtain ⟨hinv₂, hnosb₂⟩ :=
      hinv.preserve_giveBack_dead hnosb
        hborrow hloan hdisj hα₀ hαPending
        rfl rfl hwrite_b hsequence hto_r
        hwf_r hendable_r hlinks_r
        (BC.LftLe.deadLe (.emptyDead rfl)) hwrite_l
        hstep hac_r hvalid₂ htarget₂
    exact ⟨Ω₂, v_r, α'_l, τ_p_0, τ_p, τ_c_0, τ_c,
      ReorgEnd.CheckedAt.single hinv.wellFormedH hinv.cyclicResPairsUnderVar hstep hinv,
      hborrow₂, by
        cases vis with
        | true =>
            exact Or.inl hroot₂
        | false =>
            exact Or.inr ⟨rfl, hroot₂⟩,
      hvalid₂, by omega,
      htarget₂, hinv₂, hnosb₂⟩
  · let α'_l : Option Lifetime := some α_l
    have hα_l_live : BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α_l :=
      BC.LftLiveOpt.of_not_dead (α := some α_l) hα_l
    /- The loan is visible here: its current lifetime is target-live, whereas
       well-formedness requires a hidden loan's current lifetime to be dead. -/
    have hvisible : vis = true := by
      cases vis with
      | true => rfl
      | false =>
          exact (LftCtxWellFormed.not_live_of_dead
              ((Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf).2.1 rfl)
              hα_l_live).elim
    subst hvisible
    obtain ⟨Ω₁, hwrite_b⟩ :=
      hborrow.write_exists
        (new := .deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none)
    have hloan₁ : EnvRead Ω₁ π_l
        (.mutLoan true ℓ α₀ α_l τ_f τs) :=
      (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
    obtain ⟨Ω₂, hwrite_l⟩ :=
      hloan₁.write_exists (new := .fakeMutLoan α'_l v_r)
    have hstep : DirectReorgEnd D Δ
        (Env.hctx (Γ.kill Alpha) Ω) Ω Ω₂ :=
      .mutBorrowKill hborrow hloan hdisj.symm
        hα₀
        (Or.inl ⟨hα_l_live, rfl⟩)
        hwrite_b hsrc houter hsequence hwrite_l
    have hroot₂ : EnvRead Ω₂ π_l (.fakeMutLoan α'_l v_r) :=
      hwrite_l.read_written
    have hborrow₂ : EnvRead Ω₂ π_b
        (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) :=
      (EnvWrite.read_disjoint hwrite_l hdisj).mpr
        hwrite_b.read_written
    have hvalid₁ : ∀ p ∈ Ω₁.bindings, p.2.AllValidLifetimes (Γ.extend Ω.hidden []) := by
      have hold := hinv.allValid.read hborrow
      have hnew :
          (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).AllValidLifetimes
            (Γ.extend Ω.hidden []) :=
        ⟨(Or.inl rfl), hold.2.2.1, hold.2.2.2.1, Value.sharedCore_allLive hold.2.2.2.2,
          toBC_allLive hvWeak hold.2.2.2.2 rfl⟩
      exact hwrite_b.allValid_in
        (fun r hr => Value.AllValidLifetimes.hctx_iff.mp (hinv.allValid r hr)) hnew
    have hvalid₂ : Env.AllValidLifetimes Γ Ω₂ := by
      have hnew :
          (Value.fakeMutLoan α'_l v_r).AllValidLifetimes (Γ.extend Ω.hidden []) :=
        ⟨(BC.LftValid_some.mpr ((hinv.allValid.read hloan).2.1)), hvalid_r⟩
      unfold Env.AllValidLifetimes
      simp only [Value.AllValidLifetimes.hctx_iff]
      rw [BC.LftCtx.extend_nil_congr Γ
        (fun _ => hstep.hidden_perm.mem_iff)]
      exact hwrite_l.allValid_in hvalid₁ hnew
    have hbalanceBorrow :=
      Env.hardCount_write_balance
        (Γ := (Env.hctx (Γ.kill Alpha) Ω)) hborrow hwrite_b
    have hdeadZero :
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).hardCountIn (Env.hctx (Γ.kill Alpha) Ω) = 0 := by
      rfl
    rw [hdeadZero] at hbalanceBorrow
    have hbalanceLoan :=
      Env.hardCount_write_balance
        (Γ := (Env.hctx (Γ.kill Alpha) Ω)) hloan₁ hwrite_l
    have hborrowCount :
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).hardCountIn (Env.hctx (Γ.kill Alpha) Ω) =
          1 + v.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) := by
      simp only [Value.hardCountIn_mutBorrow, hα₀.not_live, not_false_eq_true, ↓reduceIte]
    have hloanPos :
        0 < (Value.mutLoan true ℓ α₀ α_l τ_f τs).hardCountIn (Env.hctx (Γ.kill Alpha) Ω) := by
      simp only [Value.hardCountIn_mutLoan, hα₀.not_live, not_false_eq_true, ↓reduceIte]
      omega
    have hgivenCount :
        (Value.fakeMutLoan α'_l v_r).hardCountIn (Env.hctx (Γ.kill Alpha) Ω) =
          v_r.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) := rfl
    have htarget₁ :
        BC.Env.EndLifetimes D (Γ.kill Alpha) Ω₁.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        hend hborrow hwrite_b (by
          intro target hold
          have hold' :
              BC.Ty.EndLifetimes D (Γ.kill Alpha)
                (.mutBorrow α τ_p v.toBC) target := by
            simpa only [τ_c, Value.toBC] using hold
          simpa [τ_c, Value.toBC] using
            BC.Ty.EndLifetimes.mutBorrow_none_left (BC.LftDead.of_extend_nil (BC.LftDead.hctx_iff.mp hαPending)) hold')
    have htarget₂ :
        BC.Env.EndLifetimes D (Γ.kill Alpha) Ω₂.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        htarget₁ hloan₁ hwrite_l (by
          intro target hold
          simp only [Value.toBC]
          rw [hto_r]
          simpa [α'_l, hα_l, Value.toBC] using hold)
    obtain ⟨hinv₂, hnosb₂⟩ :=
      hinv.preserve_giveBack_dead hnosb
        hborrow hloan hdisj hα₀ hαPending
        rfl rfl hwrite_b hsequence hto_r
        hwf_r hendable_r hlinks_r
        (BC.LftLe.refl) hwrite_l
        hstep hac_r hvalid₂ htarget₂
    exact ⟨Ω₂, v_r, α'_l, τ_p_0, τ_p, τ_c_0, τ_c,
      ReorgEnd.CheckedAt.single hinv.wellFormedH hinv.cyclicResPairsUnderVar hstep hinv,
      hborrow₂, Or.inl hroot₂, hvalid₂, by omega,
      htarget₂, hinv₂, hnosb₂⟩

/-- Disjoint return consumes the actual physical sequence. Old folded-view
    HasType is not a rule premise and is needed only by the separate cycle case. -/
theorem Env.ReorgInvariant.end_mutBorrow_disjoint_restored_checked {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b π_l : Path} {ℓ : LoanId} {α₀ α_l : Lifetime} {vis : Bool}
    {α : Option Lifetime} {τ_p_0 τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v : Value}
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hα₀ : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀))
    (hdisj : Path.Disjoint π_l π_b)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω))
    (hrestored : RestoredSequenceAt D Δ (Env.hctx (Γ.kill Alpha) Ω) (Γ.extend Ω.hidden []) Ω (Ω.alphaAt (Env.hctx (Γ.kill Alpha) Ω) π_l) v τ_f τs) :
    CheckedMutBorrowEndResult D Δ Γ Alpha Ω Ω'_r π_b π_l := by
  exact (hinv.end_mutBorrow_dead_checked_from_restored hborrow hα₀ hloan
    (.inl hdisj) (fun hn => (hn hdisj).elim) hnosb hrestored).1 hdisj

/-- A no-hard current supplies its physical restoration without generic
    transport; the complete ordinary/cyclic ending construction is shared. -/
theorem Env.ReorgInvariant.end_mutBorrow_dead_noHard_checked {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v : Value}
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hα₀ : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀))
    (hfuture : ∀ {vis : Bool} {π_l : Path} {α_l : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ v τ_f)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω))
    (hnh : v.NoHardPendingIn (Env.hctx (Γ.kill Alpha) Ω)) :
    (∃ π_l, CheckedMutBorrowEndResult D Δ Γ Alpha Ω Ω'_r π_b π_l) ∨
    CheckedMutBorrowCyclicResult D Δ Γ Alpha Ω Ω'_r π_b := by
  obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, hdichotomy, hrestored⟩ :=
    hinv.restore_mutBorrow_at_noHard hborrow hα₀ hfuture hnh
  by_cases hdisj : Path.Disjoint π_l π_b
  · exact .inl ⟨π_l, hinv.end_mutBorrow_disjoint_restored_checked
      hborrow hloan hα₀ hdisj hnosb hrestored⟩
  · exact .inr ((hinv.end_mutBorrow_dead_checked_from_restored hborrow hα₀ hloan
      hdichotomy (fun _ => hfuture hloan) hnosb hrestored).2 hdisj)

/-- Give back the selected borrow using the unrestricted source contract. -/
theorem Env.ReorgInvariant.end_mutBorrow_dead_checked {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hα₀ : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀))
    (hfuture : ∀ {vis : Bool} {π_l : Path} {α_l : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ v τ_f)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω)) :
    (∃ π_l,
      CheckedMutBorrowEndResult D Δ Γ Alpha Ω Ω'_r π_b π_l) ∨
    CheckedMutBorrowCyclicResult D Δ Γ Alpha Ω Ω'_r π_b := by
  classical
  by_cases hnh : v.NoHardPendingIn (Env.hctx (Γ.kill Alpha) Ω)
  · exact hinv.end_mutBorrow_dead_noHard_checked hborrow hα₀ hfuture hnosb hnh
  · obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, hdichotomy, hrestored⟩ :=
      hinv.restore_mutBorrow_at hborrow hα₀ hfuture
    have h := hinv.end_mutBorrow_dead_checked_from_restored hborrow hα₀ hloan
      hdichotomy (fun _ => hfuture hloan) hnosb hrestored
    by_cases hdisj : Path.Disjoint π_l π_b
    · exact .inl ⟨π_l, h.1 hdisj⟩
    · exact .inr (h.2 hdisj)

/-- `ReorgEnd-PinnedMutableBorrow-Cyclic`: the pinned analogue of the cyclic branch of
    `end_mutBorrow_dead_checked_from_restored`. The cyclic borrow keeps the pinned content type
    `τ_c`, which the rebuilt retained value still inhabits. -/
theorem Env.ReorgInvariant.end_pinnedMutBorrow_cyclic_checked {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b π_l : Path} {ℓ : LoanId} {α₀ α_l : Lifetime} {β_c : Option Lifetime} {vis : Bool}
    {τ_p_0 τ_p τ_c τ_f : BC.Ty} {τs : List BC.Ty} {v : Value}
    (hborrow : EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v))
    (hα₀ : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀))
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hinside : Path.IsPrefix (π_b ++ [PathElem.deref]) π_l)
    (hfuture : HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ v τ_f)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω)) :
    CheckedMutBorrowCyclicResult D Δ Γ Alpha Ω Ω'_r π_b := by
  obtain ⟨Ω_r, hto, hend⟩ :=
    hinv.bcEnd
  rw [← hto] at hend
  have hprefix : Path.IsPrefix π_b π_l :=
    ⟨hinside.1, List.IsPrefix.trans ⟨[PathElem.deref], rfl⟩ hinside.2⟩
  have hne : π_l ≠ π_b := by
    intro heq
    subst π_l
    have hvalue := EnvRead.det hborrow hloan
    simp at hvalue
  obtain ⟨P_l, hπ_l, hreadInner⟩ :=
    hborrow.mutBorrow_prefix_inner hloan hprefix hne
  have hD := hinv.wellFormed.declsWf
  have hloanWf := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
  have hborrowWf := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
  have hborrowValid := hinv.allValid.read hborrow
  have hvHL : v.HiddenLive (Env.hctx (Γ.kill Alpha) Ω) := hborrow.hiddenLive_hctx _
  have hvAD : v.AnchorsDead (Env.hctx (Γ.kill Alpha) Ω) :=
    Value.AnchorsDead.hctx_iff_hctx.mp
      (hborrow.pinnedMutBorrow_anchorsDead hinv.hiddenWf.2.2.2.2 (Iff.rfl.mp hα₀))
  have hvWf : v.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ true :=
    hborrowWf.2.2.2.1.change_alpha (hHL := hvHL)
      fun _ hβ => Or.inl (BC.LftSet.dead_of_mem_filterLe hα₀ hβ)
  /- The live/dead split on the loan's current lifetime, identical to the
     `-Kill` branch. -/
  obtain ⟨α'_l, hsplit, hα'valid, hα'le⟩ :
      ∃ α'_l : Option Lifetime,
        ((BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α_l ∧ α'_l = some α_l) ∨
          (BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α_l) ∧ α'_l = none)) ∧
        BC.LftValid (Env.hctx (Γ.kill Alpha) Ω) α'_l ∧
        BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α'_l (some α_l) := by
    by_cases hα_l : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α_l)
    · exact ⟨none, Or.inr ⟨hα_l, rfl⟩,
        Or.inl rfl, BC.LftLe.deadLe (.emptyDead rfl)⟩
    · have hlive : BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α_l :=
        BC.LftLiveOpt.of_not_dead (α := some α_l) hα_l
      exact ⟨some α_l, Or.inl ⟨hlive, rfl⟩,
        BC.LftValid_some.mpr hlive, BC.LftLe.reflOld rfl⟩
  /- Step 1: rewrite the loan into a cyclic mutable loan *inside* `v`. -/
  obtain ⟨v'_c, hwriteInner⟩ :=
    read_write_exists hreadInner (.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs)
  /- The replacement is *not* well formed at `∅` — its future sequence lives
     at the index the descent into `v` reaches — so the transport form of
     `Value.endWrite_preserves`, which states the obligation at exactly that
     index, is the one that applies. -/
  have hcmlWf : ∀ {Α : BC.LftSet},
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).WellFormed
        D Δ (Env.hctx (Γ.kill Alpha) Ω) Α true →
      (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).WellFormed
        D Δ (Env.hctx (Γ.kill Alpha) Ω) Α true := by
    intro Α hold
    refine ⟨?_, fun _ h => absurd h (Finset.notMem_empty _), hold.2.2.1,
      hold.2.2.2.1, hold.2.2.2.2⟩
    intro hhidden
    exact BC.LftDead.leDead (hold.2.1 hhidden) hα'le
  have hcmlForget : ∀ {Α' : BC.LftSet} {inside : Bool},
      Forgettable D Δ (Env.hctx (Γ.kill Alpha) Ω) Α' inside
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs) →
      Forgettable D Δ (Env.hctx (Γ.kill Alpha) Ω) Α' inside
        (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs) := by
    intro Α' inside hold
    exact .cyclicMutLoan rfl
      (.subtype (.mutLoan rfl rfl hα'le (.reflOld rfl)) (Forgettable.mutLoan_inv hold))
  have hcmlEnd :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) →
      (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) := by
    intro h
    simpa only [Value.Endable] using h
  have hcmlFrozen :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Frozen (Env.hctx (Γ.kill Alpha) Ω) →
      (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).Frozen (Env.hctx (Γ.kill Alpha) Ω) := by
    intro hfrozen
    simp only [Value.Frozen] at hfrozen
    exact (hα₀.not_live ((Env.hctx (Γ.kill Alpha) Ω).frozenLive hfrozen.1)).elim
  have hcmlSub :
      BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅
        (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).toBC
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
    cases vis with
    | true =>
        simp only [Value.toBC]
        exact .mutLoan rfl rfl hα'le (.reflOld rfl)
    | false =>
        simp only [Value.toBC]
        exact .reflOld rfl
  have hloanValid := hinv.allValid.read hloan
  have hα'Live : BC.LftValid (Γ.extend Ω.hidden []) α'_l := by
    rcases hsplit with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact BC.LftValid_some.mpr hloanValid.2.1
    · exact Or.inl rfl
  have hk0 := BC.LftCtx.killSet_empty (Env.hctx (Γ.kill Alpha) Ω)
  have hpres :=
    Value.endWrite_preserves_transport (hidden := true)
      (Γ := Env.hctx (Γ.kill Alpha) Ω) (Alpha := ∅)
      hD (EndFieldCtx.self _) (by rw [hk0]; exact hvWf) (by simp) hreadInner hwriteInner
      (fun {mode} hm => by
        have hmt : mode = true := hm rfl
        subst hmt
        rw [hk0]
        exact hcmlWf) (fun {_} hΓe {_} {_} hold => .cyclicMutLoan rfl
            (.subtype (.mutLoan rfl rfl
              (hΓe.ctxLe_empty.lftLe hα'le) (.reflOld rfl))
              (Forgettable.mutLoan_inv hold))) (by rw [hk0]; exact hcmlEnd)
      (by rw [hk0]; exact hcmlFrozen)
        (fun hΓe => hcmlSub.mono (hΓe.ctxLe_empty))
      hborrowValid.2.2.2.2.2 ⟨hα'Live, fun _ h => by simp at h, hloanValid.2.2.1, hloanValid.2.2.2⟩
        (fun η h => by
          rw [hk0]
          exact (Env.hctx_live_mem_iff _ _ η).2 (Or.inr (hborrow.hidden_subset η h)))
  have hv'Wf : v'_c.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ true := by
    have h := hpres.wellFormed
    rwa [hk0] at h
  have hpresSub :
      BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅ v'_c.toBC v.toBC := by
    have h := hpres.subtype
    rwa [hk0] at h
  have hv'Valid : v'_c.AllValidLifetimes (Γ.extend Ω.hidden []) :=
    Value.AllValidLifetimes.write hborrowValid.2.2.2.2.2 hwriteInner
      ⟨hα'Live, fun _ h => by simp at h, hloanValid.2.2.1, hloanValid.2.2.2⟩
  have hv'HL : v'_c.HiddenLive (Env.hctx (Γ.kill Alpha) Ω) := fun η hη => by
    rcases hwriteInner.hidden_subset η hη with h | h
    · exact hvHL η h
    · simp [Value.hidden] at h
  have hv'AD : v'_c.AnchorsDead (Env.hctx (Γ.kill Alpha) Ω) :=
    hwriteInner.anchorsDead (by simp [Value.AnchorsDead]) hvAD
  /- Step 2: the single environment write that creates the pair. -/
  obtain ⟨Ω₁, hwrite_b⟩ :=
    hborrow.write_exists
      (new := .cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) τ_c v'_c)
  have hstep : DirectReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω₁ :=
    .pinnedMutBorrowCyclic hborrow (hπ_l ▸ hloan)
      hα₀ hsplit hwriteInner hwrite_b
  /- The stored types and the well-formedness of the new value. -/
  have hβdead : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) β_c :=
    hborrowWf.2.2.2.2.2.2
  have hcmbSub :
      BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅
        (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) τ_c v'_c).toBC
        (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v).toBC := by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.deadLe hβdead) (.reflOld rfl) (.reflOld rfl)
  have hcoreWf : BC.Ty.WellFormed D Δ.toBC (v.sharedCore D) :=
    (hvWf.weak hD).sharedCore_wf hD
  have hcoreShared :
      BC.SharedSubtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) (v.sharedCore D) τ_c :=
    BC.SharedSubtype.trans hD hcoreWf (Value.sharedCore_toBC hD hvWf) hborrowWf.2.2.1.toShared
  have hcmbWf :
      (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) τ_c v'_c).WellFormed
        D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ true :=
    ⟨hborrowWf.2.1, .emptyDead rfl, BC.Subtype.trans hpresSub hborrowWf.2.2.1, hv'Wf,
      hborrowWf.2.2.2.2.1, hborrowWf.2.2.2.2.2.1, hborrowWf.1, hcoreShared, hcoreWf⟩
  have hcmbEnd :
      (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v).Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) →
      (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) τ_c v'_c).Endable
        D Δ (Env.hctx (Γ.kill Alpha) Ω) := by
    intro hold
    simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at hold ⊢
    obtain ⟨hdβ, hc⟩ := BC.Ty.Endable_mutBorrow.mp hold
    exact BC.Ty.Endable_mutBorrow.mpr ⟨fun _ => hdβ hβdead, hc⟩
  have hcmbFrozen :
      (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v).Frozen (Env.hctx (Γ.kill Alpha) Ω) →
      (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) τ_c v'_c).Frozen
        (Env.hctx (Γ.kill Alpha) Ω) :=
    fun hfrozen => hfrozen.1.elim
  /- The cyclic mutable borrow *is* well formed at `∅`, so its index-generic
     and forgettability obligations both come from that one fact. -/
  have hcmbWfAt : ∀ {Α : BC.LftSet},
      (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v).WellFormed
        D Δ (Env.hctx (Γ.kill Alpha) Ω) Α true →
      (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) τ_c v'_c).WellFormed
        D Δ (Env.hctx (Γ.kill Alpha) Ω) Α true :=
    fun _ => hcmbWf.of_empty_alpha
  have hcmbValid :
      (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) τ_c v'_c).AllValidLifetimes
        (Γ.extend Ω.hidden []) :=
    ⟨Or.inl rfl, fun _ h => by simp at h, hborrowValid.2.2.1, hborrowValid.2.2.2.1,
      Value.sharedCore_allLive hborrowValid.2.2.2.2.2, hborrowValid.2.2.2.2.1, hv'Valid⟩
  have hcmbForgetE : ∀ {Γe : BC.LftCtx},
      EndFieldCtx ((Env.hctx (Γ.kill Alpha) Ω).kill ∅)
        ((Env.hctx (Γ.kill Alpha) Ω).kill ∅) Γe →
      ∀ {Α : BC.LftSet} {inside : Bool},
      Forgettable D Δ Γe Α inside (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v) →
      Forgettable D Δ Γe Α inside
        (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) τ_c v'_c) := by
    intro Γe hΓe Α inside hf
    /- The pinned borrow's own premises; the content's forgettability survives the write of
       the cyclic loan. -/
    have hle := hΓe.ctxLe_empty
    obtain ⟨hsub, hfv⟩ := Forgettable.pinnedMutBorrow_inv hf
    exact .cyclicMutBorrow rfl
      (hsub.mono (BC.Ctx.Le.kill_dead (hle.lftDead hβdead)))
      (hpres.forgettable hΓe ForgetSide.inside hfv).change_alpha_inside
  have hcmbForget : ∀ {Α : BC.LftSet} {inside : Bool},
      Forgettable D Δ (Env.hctx (Γ.kill Alpha) Ω) Α inside
        (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v) →
      Forgettable D Δ (Env.hctx (Γ.kill Alpha) Ω) Α inside
        (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) τ_c v'_c) :=
    hcmbForgetE (by rw [hk0]; exact EndFieldCtx.self _)
  /- The kill side: the write transported in `Ξ` with the endability of the source lifted
     there (`Env.ReorgInvariant.endableOrNoHardΞ`). A pinned borrow has no hard head; its
     content's cover moves to the retained value, whose dying loan becomes a cyclic one. -/
  have hcmlCov : v.HardCovered D Δ
      (Env.hctx (Γ.kill Alpha) Ω) →
      v'_c.HardCovered D Δ
        (Env.hctx (Γ.kill Alpha) Ω) := fun hcov =>
    Value.HardCovered.write hwriteInner hcmlSub
      (fun h _ => (hα₀.not_live h).elim) (fun _ hk => (hk.elim rfl).elim) hreadInner
      hvWf.annotationsWf hcov
  have hpresB := EnvWrite.endWrite_preserves_transport_side
      (Γ := Env.hctx (Γ.kill Alpha) Ω) (Alpha := ∅)
      (Γh := Env.hctx (Γ.kill Alpha) Ω)
      hD (EndFieldCtx.self _) (by rw [hk0]; exact hinv.wellFormed.bindingsWf)
      (by rw [hk0]; exact hinv.endableOrNoHardΞ) (by rw [hk0]; exact hinv.anonDroppable)
      hborrow hwrite_b
      (fun {mode} hm => by
        have hmt : mode = true := hm rfl
        subst hmt
        rw [hk0]
        exact hcmbWfAt)
      (fun {_} hΓe {_} {_} _ hf => hcmbForgetE hΓe hf)
      (by rw [hk0]; exact hcmbEnd) (fun h => (hα₀.not_live h.1).elim)
      (fun _ hch => by
        exact .node trivial fun e c hc _ => by
          cases e with
          | cycle =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact hcmlCov (hch .deref v rfl rfl)
          | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc)
      hcmbSub (fun h _ => (h trivial).elim)
      (by rw [hk0]; exact hcmbFrozen)
      (fun hΓe => hcmbSub.mono hΓe.ctxLe_empty) hinv.allValid hcmbValid
      (by
        rw [hk0]
        exact fun x hx => (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx))
  have hbindings₁ :
      ∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ true := by
    have h := hpresB.bindingsWf
    rwa [hk0] at h
  have hallΞ₁ : Env.EndableOrNoHard D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Env.hctx (Γ.kill Alpha) Ω) Ω₁ := by
    have h : Env.EndableOrNoHard D Δ ((Env.hctx (Γ.kill Alpha) Ω).kill ∅)
        (Env.hctx (Γ.kill Alpha) Ω) Ω₁ := fun {_} {_} hm => hpresB.endable hm
    rwa [hk0] at h
  have hdropΞ₁ : Env.AnonDroppable D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω₁ := by
    have h : Env.AnonDroppable D Δ ((Env.hctx (Γ.kill Alpha) Ω).kill ∅) Ω₁ :=
      fun {_} {_} hm hb => hpresB.anonDroppable hm hb
    rwa [hk0] at h
  obtain ⟨hhidMem, hhw₁⟩ := Env.HiddenWfEnd.directReorgEnd_selfref_hctx hstep
    (.cyclicBorrow hborrow hwrite_b hreadInner hwriteInner (fun _ h => h) fun h => by
      have hd := h.1
      rw [BC.LftCtx.kill_eq_of_dead hα₀] at hd
      exact ⟨hd, h.2⟩) hinv.hiddenWf
  have hctx₁ : Env.hctx (Γ.kill Alpha) Ω₁ = Env.hctx (Γ.kill Alpha) Ω :=
    id (ReorgEnd.hctx_eq (.single hstep))
  have hliveΞ : ∀ x ∈ Ω.hidden, x ∈ (Env.hctx (Γ.kill Alpha) Ω).live :=
    fun x hx => (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx)
  /- Lifetime validity. -/
  have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ :=
    hwrite_b.allValid_hidden hinv.allValid hcmbValid hhidMem
  /- The hard-obligation count strictly decreases: the borrow's own `α₀` and
     the loan's `α₀` both go, and the cyclic loan's lifetime is not hard. -/
  have hinnerLt :
      v'_c.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) < v.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) := by
    refine Value.hardCount_write_lt hreadInner hwriteInner ?_
    simp only [Value.hardCountIn_mutLoan, Value.hardCountIn_cyclicMutLoan,
      hα₀.not_live, hα'valid, not_false_eq_true, not_true_eq_false, ↓reduceIte]
    omega
  have hlt : Ω₁.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) < Ω.hardCountIn (Env.hctx (Γ.kill Alpha) Ω) := by
    refine Env.hardCount_write_lt hborrow hwrite_b ?_
    simp only [Value.hardCountIn_pinnedMutBorrow, Value.hardCountIn_cyclicMutBorrow,
      hα₀.not_live, not_false_eq_true, ↓reduceIte]
    omega
  have htarget₁ :
      BC.Env.EndLifetimes D (Γ.kill Alpha) Ω₁.toBC Ω'_r :=
    BC.Env.EndLifetimes.write_left_llbca hend hborrow hwrite_b (by
      intro target hold
      have hold' :
          BC.Ty.EndLifetimes D (Γ.kill Alpha) (.mutBorrow β_c τ_p τ_c) target := by
        simpa only [Value.toBC] using hold
      simpa [Value.toBC] using
        BC.Ty.EndLifetimes.mutBorrow_none_left (BC.LftDead.of_extend_nil (BC.LftDead.hctx_iff.mp hβdead)) hold')
  obtain ⟨hwf₁Ξ, hnosb₁Ξ⟩ :=
    Env.cyclicPairCreated_wellFormed
      hinv.wellFormedH (Env.hctx_idem _ _) hnosb
      hbindings₁ hborrow (hπ_l ▸ hloan)
      hα₀ rfl
      (BC.Subtype.trans hpresSub hfuture)
      hwriteInner hwrite_b
      ⟨(fun {_} {mode} hm => by
          have hmt : mode = true := hm rfl
          subst hmt
          rw [hk0]
          exact hcmlWf),
        (by rw [hk0]; exact hcmlForget), (by rw [hk0]; exact hcmlEnd),
        (by rw [hk0]; exact hcmlFrozen), (by rw [hk0]; exact hcmlSub)⟩
      ⟨(fun {_} {mode} hm => by
          have hmt : mode = true := hm rfl
          subst hmt
          rw [hk0]
          exact hcmbWfAt),
        (by rw [hk0]; exact hcmbForget), (by rw [hk0]; exact hcmbEnd),
        (by rw [hk0]; exact hcmbFrozen), (by rw [hk0]; exact hcmbSub)⟩
      (Env.hctx_hctx_of_hctx_eq _ (ReorgEnd.hctx_eq (.single hstep)))
  have hX₁ : ∀ x ∈ Ω₁.hidden, x ∉ (Γ.kill Alpha).live := fun x hx =>
    Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha x ((hhidMem x).1 hx)
  have hwf₁ : Env.WellFormed D Δ (Γ.kill Alpha) Ω₁ true :=
    hwf₁Ξ.congr_hctx ((Env.hctx_hctx_of_hctx_eq _ (ReorgEnd.hctx_eq (.single hstep))).trans hctx₁.symm)
        hinv.wellFormed.tyVarsWf
  have hnosb₁ : Ω₁.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω₁) := by
    rw [hctx₁]
    exact hnosb₁Ξ
  have hendable₁ : Env.EndableOrNoHard D Δ (Env.hctx (Γ.kill Alpha) Ω₁)
      (Env.hctx (Γ.kill Alpha) Ω₁) Ω₁ :=
    Env.EndableOrNoHard.of_hctx_eq hctx₁ hallΞ₁
  have hdrop₁ : Env.AnonDroppable D Δ (Env.hctx (Γ.kill Alpha) Ω₁) Ω₁ := by
    rw [hctx₁]
    exact hdropΞ₁
  have hπb : PathElem.var ∉ π_b.projs :=
    hinv.wellFormed.envRead_no_var_of_not_frozen_hctx hborrow (fun hf => hf.1)
  have hpayb : Call.varPayloads
      (.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) τ_c v'_c) =
      Call.varPayloads (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v) := by
    simp only [Call.varPayloads]
    exact hwriteInner.varPayloads_eq_of_no_var hreadInner
      ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).read_no_var
        (hborrow.append (.pinnedMutBorrow rfl rfl (.base rfl rfl))) hreadInner
        (fun hf => (BC.LftDead.of_extend_nil (BC.LftDead.hctx_iff.mp hα₀)).not_live ((Γ.kill Alpha).frozenLive hf.1)))
      (by simp only [Call.varPayloads])
  exact ⟨Ω₁, ℓ, τ_p_0, τ_p, (v.sharedCore D), τ_c, v'_c,
    ReorgEnd.CheckedAt.single hinv.wellFormedH hinv.cyclicResPairsUnderVar hstep hinv, hwrite_b.read_written,
    hvalid₁, hlt, htarget₁,
    Env.ReorgInvariant.PreFlip.toReorgV (hvf := hinv.varFrozen.write_samePayloads hborrow
        hwrite_b hπb hpayb) ⟨hinv.group, hendable₁, hvalid₁,
      ⟨Ω₁.toBC, rfl, htarget₁⟩, hwf₁, hdrop₁,
      Env.CyclicResPairsUnderVar.envWrite_no_var hinv.cyclicResPairsUnderVar
        hinv.wellFormed hwf₁ hborrow hwrite_b hπb hpayb,
      hstep.borrowDepAcyclic hinv.borrowDepAcyclic, hhw₁,
      by
        have h := Env.cyclicPair_pinnedLinksAt (Γ := Env.hctx (Γ.kill Alpha) Ω)
          (Alpha := ∅) hinv.wellFormed.declsWf (by rw [hk0]; exact hinv.wellFormedH)
          (by rw [hk0]; exact Env.hctx_idem _ _) hborrow (hπ_l ▸ hloan) hwriteInner hwrite_b
          ⟨(fun {_} {mode} hm => by
              have hmt : mode = true := hm rfl
              subst hmt
              rw [hk0]
              exact hcmlWf),
            (by rw [hk0]; exact hcmlForget), (by rw [hk0]; exact hcmlEnd),
            (by rw [hk0]; exact hcmlFrozen), (by rw [hk0]; exact hcmlSub)⟩
          ⟨(fun {_} {mode} hm => by
              have hmt : mode = true := hm rfl
              subst hmt
              rw [hk0]
              exact hcmbWfAt),
            (by rw [hk0]; exact hcmbForget), (by rw [hk0]; exact hcmbEnd),
            (by rw [hk0]; exact hcmbFrozen), (by rw [hk0]; exact hcmbSub)⟩
          (by rw [hk0]; exact hinv.pinnedLinks.at_hctx)
        rw [hk0, ← hctx₁] at h
        exact h.toPinnedLinks_hctx, hstep.anchorsAcyclicW hinv.anchorsAcyclic, hstep.upWfPair hinv.upWf⟩,
    hnosb₁⟩

end BorrowCheck.LLBCA

end
