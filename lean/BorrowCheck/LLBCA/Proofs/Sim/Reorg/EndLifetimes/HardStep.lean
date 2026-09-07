module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.PreserveGiveBack
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.TransformVirtualToFake
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Restore
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.LocalCleanup
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.CyclicPair

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem BC.Value.EndLifetimes.shrBorrow_none_left
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    {τ target : BC.Value}
    (hmem : BC.LftMem α Alpha)
    (h : BC.Value.EndLifetimes D Alpha
      (.shrBorrow α τ) target) :
    BC.Value.EndLifetimes D Alpha
      (.shrBorrow none τ) target := by
  cases h with
  | var hsource htarget => cases hsource
  | shrBorrowDead hsource htarget hmem' hinner =>
      injection hsource
      subst_vars
      exact .shrBorrowLive rfl rfl
        (by simp [BC.LftMem]) hinner
  | shrBorrowLive hsource htarget hnot hinner =>
      injection hsource
      subst_vars
      exact (hnot hmem).elim
  | lit hsource htarget => cases hsource
  | tuple hsource htarget hlen hcomponents => cases hsource
  | mutBorrowDead hsource htarget hmem' hp hc => cases hsource
  | mutBorrowLive hsource htarget hnot hp hc => cases hsource
  | mutLoanDead hsource htarget hmem' hinner => cases hsource
  | mutLoanLive hsource htarget hnot hinner => cases hsource
  | shrLoanDead hsource htarget hmem' hinner => cases hsource
  | shrLoanLive hsource htarget hnot hinner => cases hsource
  | box hsource htarget hinner => cases hsource
  | bot hsource htarget => cases hsource
  | adt =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *

private theorem BC.Value.EndLifetimes.mutLoan_none_left
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    {τ target : BC.Value}
    (hmem : BC.LftMem α Alpha)
    (h : BC.Value.EndLifetimes D Alpha
      (.mutLoan α τ) target) :
    BC.Value.EndLifetimes D Alpha
      (.mutLoan none τ) target := by
  cases h with
  | var hsource htarget => cases hsource
  | mutLoanDead hsource htarget hmem' hinner =>
      injection hsource
      subst_vars
      exact .mutLoanLive rfl rfl
        (by simp [BC.LftMem]) hinner
  | mutLoanLive hsource htarget hnot hinner =>
      injection hsource
      subst_vars
      exact (hnot hmem).elim
  | lit hsource htarget => cases hsource
  | tuple hsource htarget hlen hcomponents => cases hsource
  | mutBorrowDead hsource htarget hmem' hp hc => cases hsource
  | mutBorrowLive hsource htarget hnot hp hc => cases hsource
  | shrBorrowDead hsource htarget hmem' hinner => cases hsource
  | shrBorrowLive hsource htarget hnot hinner => cases hsource
  | shrLoanDead hsource htarget hmem' hinner => cases hsource
  | shrLoanLive hsource htarget hnot hinner => cases hsource
  | box hsource htarget hinner => cases hsource
  | bot hsource htarget => cases hsource
  | adt =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *

theorem BC.Value.EndLifetimes.mutBorrow_none_left
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    {τ_p τ_c target : BC.Value}
    (hmem : BC.LftMem α Alpha)
    (h : BC.Value.EndLifetimes D Alpha
      (.mutBorrow α τ_p τ_c) target) :
    BC.Value.EndLifetimes D Alpha
      (.mutBorrow none τ_p τ_c) target := by
  cases h with
  | var hsource htarget => cases hsource
  | mutBorrowDead hsource htarget hmem' hp hc =>
      injection hsource
      subst_vars
      exact .mutBorrowLive rfl rfl
        (by simp [BC.LftMem]) hp hc
  | mutBorrowLive hsource htarget hnot hp hc =>
      injection hsource
      subst_vars
      exact (hnot hmem).elim
  | lit hsource htarget => cases hsource
  | tuple hsource htarget hlen hcomponents => cases hsource
  | shrBorrowDead hsource htarget hmem' hinner => cases hsource
  | shrBorrowLive hsource htarget hnot hinner => cases hsource
  | mutLoanDead hsource htarget hmem' hinner => cases hsource
  | mutLoanLive hsource htarget hnot hinner => cases hsource
  | shrLoanDead hsource htarget hmem' hinner => cases hsource
  | shrLoanLive hsource htarget hnot hinner => cases hsource
  | box hsource htarget hinner => cases hsource
  | bot hsource htarget => cases hsource
  | adt =>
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

/-- The value-level step of `Env.outerSharedLoans_alphaAt`: a read is either
    mirrored by an `OuterSharedLoans` walk from the current position, or by one
    restarted at a borrow indirection — where `Value.alphaAt` resets to `∅`, so
    a fresh walk reaches exactly the same index — or it crosses a type-variable
    wrapper, in which case everything below is `Frozen`. -/
theorem Read.outerSharedLoans_alphaAt {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v r : Value} {P : PathElems}
    (hread : Read v P r) :
    ∀ {Α : BC.LftSet} {π : Path}, EnvRead Ω π v →
      v.WellFormed D Δ Γ Α true →
      (∃ P_src : Projs,
        OuterSharedLoans Ω Α π v P_src (Value.alphaAt Α v P) (π ++ P)) ∨
      (∃ (π_src : Path) (v_src : Value) (P_src : Projs),
        EnvRead Ω π_src v_src ∧
        OuterSharedLoans Ω ∅ π_src v_src P_src
          (Value.alphaAt Α v P) (π ++ P)) ∨
      r.Frozen Γ := by
  induction hread with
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
      exact Or.inr (Or.inr (hfrozen.read hinner))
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
      · exact Or.inr (Or.inr hfroz)
  | derefMutBorrow hv hP _ ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      have hchild :=
        hbase.append (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
      rcases ih (Α := ∅) hchild hwf.2.2.1 with
        ⟨P_src, hwalk⟩ | hrestart | hfroz
      · refine Or.inr (Or.inl ⟨_, _, P_src, hchild, ?_⟩)
        rw [← path_append_cons]
        exact hwalk
      · obtain ⟨π_src, v_src, P_src, hsrc, hwalk⟩ := hrestart
        refine Or.inr (Or.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        rw [← path_append_cons]
        exact hwalk
      · exact Or.inr (Or.inr hfroz)
  | deadMutBorrow hv hP _ ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      have hchild :=
        hbase.append (Read.deadMutBorrow rfl rfl (Read.base rfl rfl))
      rcases ih hchild hwf.2.2.2.2.1 with ⟨P_src, hwalk⟩ | hrestart | hfroz
      · refine Or.inl ⟨P_src, ?_⟩
        rw [← path_append_cons]
        exact OuterSharedLoans.enterDeadMutBorrow rfl hwalk
      · obtain ⟨π_src, v_src, P_src, hsrc, hwalk⟩ := hrestart
        refine Or.inr (Or.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        rw [← path_append_cons]
        exact hwalk
      · exact Or.inr (Or.inr hfroz)
  | deadShrBorrow hv hP _ ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      have hchild :=
        hbase.append (Read.deadShrBorrow rfl rfl (Read.base rfl rfl))
      rcases ih hchild hwf.2.2.2.1 with ⟨P_src, hwalk⟩ | hrestart | hfroz
      · refine Or.inl ⟨P_src, ?_⟩
        rw [← path_append_cons]
        exact OuterSharedLoans.enterDeadShrBorrow rfl hwalk
      · obtain ⟨π_src, v_src, P_src, hsrc, hwalk⟩ := hrestart
        refine Or.inr (Or.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        rw [← path_append_cons]
        exact hwalk
      · exact Or.inr (Or.inr hfroz)
  | cyclicMutBorrow hv hP _ ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      have hchild :=
        hbase.append (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))
      rcases ih (Α := ∅) hchild hwf.2.2.2.1 with
        ⟨P_src, hwalk⟩ | hrestart | hfroz
      · refine Or.inr (Or.inl ⟨_, _, P_src, hchild, ?_⟩)
        rw [← path_append_cons]
        exact hwalk
      · obtain ⟨π_src, v_src, P_src, hsrc, hwalk⟩ := hrestart
        refine Or.inr (Or.inl ⟨π_src, v_src, P_src, hsrc, ?_⟩)
        rw [← path_append_cons]
        exact hwalk
      · exact Or.inr (Or.inr hfroz)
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
      · exact Or.inr (Or.inr hfroz)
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
      · exact Or.inr (Or.inr hfroz)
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
      · exact Or.inr (Or.inr hfroz)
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
      · exact Or.inr (Or.inr hfroz)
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
      · exact Or.inr (Or.inr hfroz)
  | fieldAdt hv hlookup hP _ ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      have hchild :=
        hbase.append (Read.fieldAdt rfl hlookup rfl (Read.base rfl rfl))
      rcases ih hchild (Values.WellFormed.get hwf.2.1 _ hi) with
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
      · exact Or.inr (Or.inr hfroz)

/-- `Env.alphaAt` is realized by an `OuterSharedLoans` walk: the index the
    well-formedness descent reaches at `π` is the one the walk that never
    dereferences a borrow accumulates on its way to `π`, starting either at the
    binding root or at the last borrow indirection. The single exception is a
    path that crosses a type-variable wrapper, whose payload — and hence the
    value read — is `Frozen`. -/
theorem Env.outerSharedLoans_alphaAt {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {allowDead : Bool} {Ω : Env}
    (hbindings : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅ allowDead)
    {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    (∃ (π_src : Path) (v_src : Value) (P_src : Projs),
      EnvRead Ω π_src v_src ∧
      OuterSharedLoans Ω ∅ π_src v_src P_src (Ω.alphaAt π) π) ∨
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
      rcases hinner.outerSharedLoans_alphaAt (Α := ∅) (π := ⟨π.pos, []⟩)
        hrootRead hrootWf.to_allowDead with ⟨P_src, hwalk⟩ | hrestart | hfroz
      · rw [hpath] at hwalk
        exact Or.inl ⟨⟨π.pos, []⟩, root, P_src, hrootRead, by
          simpa only [Env.alphaAt, hlook] using hwalk⟩
      · obtain ⟨π_src, v_src, P_src, hsrc, hwalk⟩ := hrestart
        rw [hpath] at hwalk
        exact Or.inl ⟨π_src, v_src, P_src, hsrc, by
          simpa only [Env.alphaAt, hlook] using hwalk⟩
      · exact Or.inr hfroz

/-! ### Local inversion of `Forgettable` at the loan shapes -/

private theorem Forgettable.mutLoan_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : Forgettable D Δ Γ Α inside (.mutLoan vis ℓ α₀ α τ_f τs)) :
    BC.Forgettable D Δ.toBC Γ Α inside
      (.mutLoan (some α) (latestFuture τ_f τs)) := by
  cases h with
  | mutLoan htarget hbc =>
      injection htarget with _ _ _ hα hτf hτs
      subst hα
      subst hτf
      subst hτs
      exact hbc
  | var htarget _ _ => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget _ => simp at htarget
  | mutBorrow htarget _ _ _ => simp at htarget
  | deadMutBorrow htarget _ => simp at htarget
  | cyclicMutLoan htarget _ => simp at htarget
  | cyclicMutBorrow htarget _ _ => simp at htarget
  | virtualMutLoan htarget _ _ => simp at htarget
  | fakeMutLoan htarget _ _ => simp at htarget
  | shrLoan htarget _ _ => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget _ => simp at htarget
  | adt htarget _ _ _ _ _ _ _ => simp at htarget
  | bot htarget => simp at htarget

private theorem Forgettable.virtualMutLoan_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {β₀ β : Lifetime} {v : Value}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : Forgettable D Δ Γ Α inside (.virtualMutLoan β₀ β v τ_f τs)) :
    BC.Forgettable D Δ.toBC Γ Α inside
        (.mutLoan (some β) (latestFuture τ_f τs)) ∧
      Forgettable D Δ Γ Α inside v := by
  cases h with
  | virtualMutLoan htarget hbc hinner =>
      injection htarget with _ hβ hv hf hs
      subst hβ
      subst hv
      subst hf
      subst hs
      exact ⟨hbc, hinner⟩
  | var htarget _ _ => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget _ => simp at htarget
  | mutBorrow htarget _ _ _ => simp at htarget
  | deadMutBorrow htarget _ => simp at htarget
  | mutLoan htarget _ => simp at htarget
  | cyclicMutLoan htarget _ => simp at htarget
  | cyclicMutBorrow htarget _ _ => simp at htarget
  | fakeMutLoan htarget _ _ => simp at htarget
  | shrLoan htarget _ _ => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget _ => simp at htarget
  | adt htarget _ _ _ _ _ _ _ => simp at htarget
  | bot htarget => simp at htarget

private theorem BC.Forgettable.mutLoan_inv {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option Lifetime} {τ : BC.Value}
    (h : BC.Forgettable D Δ Γ Α inside (.mutLoan β τ)) :
    BC.Forgettable D Δ Γ Α inside τ ∧ (inside = true ∨ BC.LftDead Γ β) := by
  cases h with
  | mutLoan htarget hinner hallow =>
      injection htarget with hβ hτ
      subst hβ
      subst hτ
      exact ⟨hinner, hallow⟩
  | var htarget _ _ => simp at htarget
  | box htarget _ => simp at htarget
  | tuple htarget _ => simp at htarget
  | lit htarget => simp at htarget
  | mutBorrow htarget _ _ => simp at htarget
  | shrBorrow htarget => simp at htarget
  | shrLoan htarget _ _ => simp at htarget
  | adt htarget _ _ _ _ _ _ => simp at htarget
  | cons htarget _ _ _ _ _ => simp at htarget
  | struct htarget _ _ _ _ _ => simp at htarget
  | bot htarget => simp at htarget

def ShrBorrowEndResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Ω'_r : BC.Env) (π : Path) : Prop :=
  ∃ env τ,
    ReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω env ∧
    EnvRead env π (.deadShrBorrow none τ none) ∧
    Env.AllValidLifetimes Γ env ∧
    env.hardCount Alpha < Ω.hardCount Alpha ∧
    BC.Env.EndLifetimes D Alpha env.toBC Ω'_r

private theorem Env.ReorgInvariant.end_shrBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ : BC.Value}
    (hread : EnvRead Ω π
      (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hα₀ : α₀ ∈ Alpha) :
    ShrBorrowEndResult D Δ Γ Alpha Ω Ω'_r π := by
  obtain ⟨Ω', hwrite⟩ :=
    hread.write_exists (new := .deadShrBorrow none τ none)
  have hvalid := hinv.allValid.read hread
  have hnewValid :
      (Value.deadShrBorrow none τ none).AllValidLifetimes Γ :=
    ⟨trivial, hvalid.2.2.2⟩
  have hbalance :=
    Env.hardCount_write_balance
      (Alpha := Alpha) hread hwrite
  have holdPos :
      0 < (Value.shrBorrow ℓ P α₀ τ₀ α τ).hardCount Alpha := by
    simp only [Value.hardCount, hα₀, ↓reduceIte]
    omega
  have hnewZero :
      (Value.deadShrBorrow none τ none).hardCount Alpha = 0 := by
    rfl
  obtain ⟨Ω_r, hto, hend⟩ :=
    hinv.bcEnd
  rw [← hto] at hend
  have hαPending : α = none ∨ BC.LftMem α Alpha := by
    cases α with
    | none =>
        exact Or.inl rfl
    | some β =>
        by_cases hβ : β ∈ Alpha
        · exact Or.inr hβ
        · have hvalid := hinv.allValid.read hread
          have hβLive : BC.LftLive
              (Γ.killSet Alpha) β :=
            ⟨hvalid.2.2.1, hβ⟩
          have hfixedDead :=
            BC.LftCtx.dead_killSet (Γ := Γ) hα₀
          have hβDead : BC.LftDead
              (Γ.killSet Alpha) (some β) :=
            .leDead hfixedDead
              (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread).1
          exact (BC.IsEndableLftGroup.killSet_wellFormed
            hinv.group hinv.lftCtxWf).not_live_of_dead
              hβDead hβLive |>.elim
  have htarget :
      BC.Env.EndLifetimes D Alpha Ω'.toBC Ω'_r :=
    BC.Env.EndLifetimes.write_left_llbca
      hend hread hwrite (by
        intro target hold
        rcases hαPending with hnone | hmem
        · subst α
          simpa [Value.toBC, BC.Value.EndLifetimes]
            using hold
        · have hold' :
              BC.Value.EndLifetimes D Alpha
                (.shrBorrow α τ) target := by
            simpa only [Value.toBC] using hold
          simpa only [Value.toBC] using
            BC.Value.EndLifetimes.shrBorrow_none_left hmem hold')
  exact ⟨Ω', τ, ReorgEnd.single
      (.shrBorrowKill hread
        (BC.LftCtx.dead_killSet hα₀) hwrite),
    hwrite.read_written,
    hwrite.allValid hinv.allValid hread hnewValid, by
      rw [hnewZero] at hbalance
      omega,
    htarget⟩

def VmlEndResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Ω'_r : BC.Env) (π : Path) : Prop :=
  ∃ env value lifetime,
    ReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω env ∧
    EnvRead env π (Value.fakeMutLoan lifetime value) ∧
    Env.AllValidLifetimes Γ env ∧
    (Value.fakeMutLoan lifetime value).noLifetimeFor Alpha ∧
    env.hardCount Alpha < Ω.hardCount Alpha ∧
    BC.Env.EndLifetimes D Alpha env.toBC Ω'_r ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r env ∧
    env.NoHardShrBorrow Alpha

theorem Env.ReorgInvariant.end_virtualMutLoan {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {α₀ α : Lifetime}
    {v : Value} {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π
      (.virtualMutLoan α₀ α v τ_f τs))
    (hα₀ : α₀ ∈ Alpha)
    (hhard : v.NoHardPending Alpha)
    (hnosb : Ω.NoHardShrBorrow Alpha) :
    VmlEndResult D Δ Γ Alpha Ω Ω'_r π := by
  obtain ⟨v_r, hsequence, hto_r, hwf_r,
      hvalid_r, hclean_r, hlinks_r⟩ :=
    hinv.restore_virtualMutLoan_at hread hα₀
  /- `ReorgEnd-VirtualMutableLoan` asks for the enclosing visible shared loans
     of the loan's position as an `OuterSharedLoans` walk; `Env.alphaAt` — the
     index the restore lemma reports — is exactly what such a walk accumulates.
     A path crossing a type-variable wrapper would make the loan `Frozen`, which
     its pending initial lifetime `α₀ ∈ Alpha` forbids. -/
  obtain ⟨π_src, v_src, P_src, hsrc, houter⟩ :
      ∃ (π_src : Path) (v_src : Value) (P_src : Projs),
        EnvRead Ω π_src v_src ∧
        OuterSharedLoans Ω ∅ π_src v_src P_src (Ω.alphaAt π) π := by
    rcases Env.outerSharedLoans_alphaAt (Γ := Γ.killSet Alpha)
        hinv.wellFormed.bindingsWf hread with hwalk | hfroz
    · exact hwalk
    · simp only [Value.Frozen] at hfroz
      exact (hfroz.1.2 hα₀).elim
  have hD := hinv.wellFormed.declsWf
  /- Forgettability of the restored value at an index `Α'` unrelated to the
     write position's own index, which is exactly what `ForgetSide` reconciles:
     `inside = true` makes the index inert, a `Frozen` source is impossible
     here because `α₀ ∈ Alpha` is pending, and the remaining disjunct is
     `Value.WellFormed.change_alpha`'s premise verbatim. -/
  have hforget_r : ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha (Ω.alphaAt π) Α' inside
        (Value.virtualMutLoan α₀ α v τ_f τs) →
      BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α' inside
        (latestFuture τ_f τs) →
      Forgettable D Δ (Γ.killSet Alpha) Α' inside v_r := by
    intro Α' inside hside hbc
    rcases hside with hins | hfroz | hretarget
    · subst hins
      exact (transportForgettableBackward hD hwf_r hto_r
        hbc.change_alpha_inside).change_alpha (fun _ _ => Or.inl rfl)
    · simp only [Value.Frozen] at hfroz
      exact (hfroz.1.2 hα₀).elim
    · exact transportForgettableBackward hD
        (hwf_r.change_alpha hretarget) hto_r hbc
  /- The transport reports the hard-obligation *bound*; the virtual mutable
     loan's own retained value is hard-free by `hhard`, so the transported value
     is too. -/
  have hhard_r : v_r.NoHardPending Alpha := by
    have hle :=
      hclean_r Alpha (fun δ hδ => BC.LftCtx.dead_killSet hδ)
    have hzero : v.hardCount Alpha = 0 :=
      Value.hardCount_eq_zero.mpr hhard
    exact Value.hardCount_eq_zero.mp (by omega)
  have hendable_r :
      (Value.virtualMutLoan α₀ α v τ_f τs).Endable
        D Δ Γ Alpha →
      (Value.fakeMutLoan none v_r).Endable
        D Δ Γ Alpha := by
    intro hold
    have hv : v_r.Endable D Δ Γ Alpha :=
      Value.Endable.of_toBC hto_r
        (fun γ hmem => by
          change γ ∈ Γ.frozen \ (Alpha : Set Lifetime) at hmem
          exact hmem.1) hwf_r hinv.group (by
        simpa only [Value.Endable] using hold)
    simpa only [Value.Endable] using hv
  obtain ⟨v_c, hclean, hvalid_c, hhard_c, hnone_c⟩ :=
    Value.simpleEndRun hvalid_r hhard_r
  obtain ⟨Ω_r, hto, hend⟩ :=
    hinv.bcEnd
  rw [← hto] at hend
  by_cases hα : α ∈ Alpha
  · let α' : Option Lifetime := none
    obtain ⟨Ω₁, hwrite⟩ :=
      hread.write_exists (new := .fakeMutLoan α' v_r)
    have hstep : DirectReorgEnd D Δ
        (Γ.killSet Alpha) Alpha Ω Ω₁ :=
      .virtualMutLoan hread
        (BC.LftCtx.dead_killSet hα₀)
        (Or.inr ⟨BC.LftCtx.dead_killSet hα, rfl⟩)
        hsrc houter hsequence hwrite
    have hroot₁ : EnvRead Ω₁ π (.fakeMutLoan α' v_r) :=
      hwrite.read_written
    have hwrapped :
        SimpleValueEnd (Γ.killSet Alpha) Alpha
          (.fakeMutLoan α' v_r) (.fakeMutLoan α' v_c) :=
      hclean.fakeMutLoan
    obtain ⟨Ω₂, hcleanEnv, hroot₂, hbalanceClean⟩ :=
      hwrapped.lift hroot₁
    have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ := by
      have hnew :
          (Value.fakeMutLoan α' v_r).AllValidLifetimes Γ :=
        ⟨trivial, hvalid_r⟩
      exact hwrite.allValid hinv.allValid hread hnew
    have hvalid₂ := hcleanEnv.allValid hvalid₁
    have hbalanceFirst :=
      Env.hardCount_write_balance
        (Alpha := Alpha) hread hwrite
    have holdPos :
        0 < (Value.virtualMutLoan α₀ α v τ_f τs).hardCount Alpha := by
      simp only [Value.hardCount, hα₀, ↓reduceIte]
      omega
    have hnewZero :
        (Value.fakeMutLoan α' v_r).hardCount Alpha = 0 :=
      Value.hardCount_eq_zero.mpr hhard_r
    have hcleanLe :=
      hcleanEnv.hardCount_le (Alpha' := Alpha)
    have htarget₁ :
        BC.Env.EndLifetimes D Alpha Ω₁.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
          intro target hold
          simp only [Value.toBC]
          rw [hto_r.toBC_eq]
          have hmem : BC.LftMem (some α) Alpha := by
            simpa [BC.LftMem] using hα
          have hold' :
              BC.Value.EndLifetimes D Alpha
                (.mutLoan (some α) (latestFuture τ_f τs))
                target := by
            simpa only [Value.toBC] using hold
          simpa [α', hα, Value.toBC] using
            BC.Value.EndLifetimes.mutLoan_none_left hmem hold')
    have htarget₂ :=
      hcleanEnv.endTarget htarget₁
    have hsourceWf :=
      Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread
    have hlocalTransform :=
      Value.EndTransform.virtualMutLoan_fakeMutLoan_general
        hinv.wellFormed.declsWf
        (BC.IsEndableLftGroup.killSet_wellFormed
          hinv.group hinv.lftCtxWf)
        hsourceWf hwf_r hsequence hto_r hlinks_r
        (BC.LftLe.deadLe .empty)
    have hnewForget : ∀ {Α' : BC.LftSet} {inside : Bool},
        ForgetSide Γ Alpha (Ω.alphaAt π) Α' inside
          (Value.virtualMutLoan α₀ α v τ_f τs) →
        Forgettable D Δ (Γ.killSet Alpha) Α' inside
          (Value.virtualMutLoan α₀ α v τ_f τs) →
        Forgettable D Δ (Γ.killSet Alpha) Α' inside
          (Value.fakeMutLoan α' v_r) := by
      intro Α' inside hside hf
      obtain ⟨hbc, _⟩ := Forgettable.virtualMutLoan_inv hf
      obtain ⟨hbcInner, _⟩ := BC.Forgettable.mutLoan_inv hbc
      exact .fakeMutLoan rfl (Or.inr .empty) (hforget_r hside hbcInner)
    /- The BC step back is read off the two `toBC` images directly: both are
       mutable loans of the same future type, and the new one's lifetime is
       below the old one's. -/
    have hback :
        BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
          (Value.fakeMutLoan α' v_r).toBC
          (Value.virtualMutLoan α₀ α v τ_f τs).toBC := by
      simp only [Value.toBC]
      rw [hto_r.toBC_eq]
      exact .mutLoan rfl rfl (BC.LftLe.deadLe .empty) (.refl rfl)
    obtain ⟨hinv₁, hnosb₁⟩ :=
      hinv.preserve_end_write hnosb hread hwrite
        (fun _ => hlocalTransform) hnewForget hback hendable_r (by
          intro hfrozen
          simp only [Value.Frozen] at hfrozen
          exact (hfrozen.1.2 hα₀).elim) hvalid₁
        (hinv.outerFrozen.envWrite hread hwrite
          (fun hold => (hinv.group.2.1 α₀ hα₀ hold.1).elim))
        htarget₁
    obtain ⟨hinv₂, hnosb₂⟩ :=
      hcleanEnv.preserve hinv₁ hnosb₁
    exact ⟨Ω₂, v_c, α',
      (ReorgEnd.single hstep).trans hcleanEnv.toReorgEnd,
      hroot₂, hvalid₂, by
        simp only [Value.noLifetimeFor]
        exact ⟨by simp [α', BC.LftMem], hnone_c⟩, by
        omega,
      htarget₂, hinv₂, hnosb₂
    ⟩
  · let α' : Option Lifetime := some α
    have hαlive : BC.LftLive (Γ.killSet Alpha) α :=
      ⟨(hinv.allValid.read hread).2.1, hα⟩
    obtain ⟨Ω₁, hwrite⟩ :=
      hread.write_exists (new := .fakeMutLoan α' v_r)
    have hstep : DirectReorgEnd D Δ
        (Γ.killSet Alpha) Alpha Ω Ω₁ :=
      .virtualMutLoan hread
        (BC.LftCtx.dead_killSet hα₀)
        (Or.inl ⟨hαlive, rfl⟩)
        hsrc houter hsequence hwrite
    have hroot₁ : EnvRead Ω₁ π (.fakeMutLoan α' v_r) :=
      hwrite.read_written
    have hwrapped :
        SimpleValueEnd (Γ.killSet Alpha) Alpha
          (.fakeMutLoan α' v_r) (.fakeMutLoan α' v_c) :=
      hclean.fakeMutLoan
    obtain ⟨Ω₂, hcleanEnv, hroot₂, hbalanceClean⟩ :=
      hwrapped.lift hroot₁
    have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ := by
      have hnew :
          (Value.fakeMutLoan α' v_r).AllValidLifetimes Γ :=
        ⟨(hinv.allValid.read hread).2.1, hvalid_r⟩
      exact hwrite.allValid hinv.allValid hread hnew
    have hvalid₂ := hcleanEnv.allValid hvalid₁
    have hbalanceFirst :=
      Env.hardCount_write_balance
        (Alpha := Alpha) hread hwrite
    have holdPos :
        0 < (Value.virtualMutLoan α₀ α v τ_f τs).hardCount Alpha := by
      simp only [Value.hardCount, hα₀, ↓reduceIte]
      omega
    have hα'mem : ¬ BC.LftMem α' Alpha := by
      simpa [α', BC.LftMem] using hα
    have hnewZero :
        (Value.fakeMutLoan α' v_r).hardCount Alpha = 0 :=
      Value.hardCount_eq_zero.mpr hhard_r
    have hcleanLe :=
      hcleanEnv.hardCount_le (Alpha' := Alpha)
    have htarget₁ :
        BC.Env.EndLifetimes D Alpha Ω₁.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
          intro target hold
          simp only [Value.toBC]
          rw [hto_r.toBC_eq]
          simpa [α', hα, Value.toBC] using hold)
    have htarget₂ :=
      hcleanEnv.endTarget htarget₁
    have hsourceWf :=
      Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread
    have hlocalTransform :=
      Value.EndTransform.virtualMutLoan_fakeMutLoan_general
        hinv.wellFormed.declsWf
        (BC.IsEndableLftGroup.killSet_wellFormed
          hinv.group hinv.lftCtxWf)
        hsourceWf hwf_r hsequence hto_r hlinks_r
        (BC.LftLe.refl rfl)
    have hnewForget : ∀ {Α' : BC.LftSet} {inside : Bool},
        ForgetSide Γ Alpha (Ω.alphaAt π) Α' inside
          (Value.virtualMutLoan α₀ α v τ_f τs) →
        Forgettable D Δ (Γ.killSet Alpha) Α' inside
          (Value.virtualMutLoan α₀ α v τ_f τs) →
        Forgettable D Δ (Γ.killSet Alpha) Α' inside
          (Value.fakeMutLoan α' v_r) := by
      intro Α' inside hside hf
      obtain ⟨hbc, _⟩ := Forgettable.virtualMutLoan_inv hf
      obtain ⟨hbcInner, hallow⟩ := BC.Forgettable.mutLoan_inv hbc
      exact .fakeMutLoan rfl hallow (hforget_r hside hbcInner)
    have hback :
        BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
          (Value.fakeMutLoan α' v_r).toBC
          (Value.virtualMutLoan α₀ α v τ_f τs).toBC := by
      simp only [Value.toBC]
      rw [hto_r.toBC_eq]
      exact .mutLoan rfl rfl (BC.LftLe.refl rfl) (.refl rfl)
    obtain ⟨hinv₁, hnosb₁⟩ :=
      hinv.preserve_end_write hnosb hread hwrite
        (fun _ => hlocalTransform) hnewForget hback (fun hold => by
          simpa only [Value.Endable] using
            hendable_r hold) (by
          intro hfrozen
          simp only [Value.Frozen] at hfrozen
          exact (hfrozen.1.2 hα₀).elim) hvalid₁
        (hinv.outerFrozen.envWrite hread hwrite
          (fun hold => (hinv.group.2.1 α₀ hα₀ hold.1).elim))
        htarget₁
    obtain ⟨hinv₂, hnosb₂⟩ :=
      hcleanEnv.preserve hinv₁ hnosb₁
    exact ⟨Ω₂, v_c, α',
      (ReorgEnd.single hstep).trans hcleanEnv.toReorgEnd,
      hroot₂, hvalid₂, by
        simp only [Value.noLifetimeFor]
        exact ⟨hα'mem, hnone_c⟩, by
        omega,
      htarget₂, hinv₂, hnosb₂
    ⟩

def MutBorrowEndResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Ω'_r : BC.Env)
    (π_b π_l : Path) : Prop :=
  ∃ env value lifetime τ_p τ_c,
    ReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω env ∧
    EnvRead env π_b (.deadMutBorrow none τ_p τ_c none) ∧
    /- `ReorgEnd-MutableBorrow-Kill` gives the restored value back wrapped in a
       fake mutable loan only when the ended loan was visible; a hidden loan is
       absent from the BC view, so the bare value is written instead. -/
    (EnvRead env π_l (.fakeMutLoan lifetime value) ∨
      (lifetime = none ∧ EnvRead env π_l value)) ∧
    Env.AllValidLifetimes Γ env ∧
    /- The value written back is **not** claimed to be free of pending
       lifetimes: `Env.ReorgInvariant.end_mutBorrow` carries no `NoHardPending`
       premise, so `Value.simpleEndRun` does not apply to it.
       The global simple-end run of `reorganization_endLifetimes_sim` clears
       whatever is left. -/
    env.hardCount Alpha < Ω.hardCount Alpha ∧
    BC.Env.EndLifetimes D Alpha env.toBC Ω'_r ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r env ∧
    env.NoHardShrBorrow Alpha


/-- The result of `ReorgEnd-MutableBorrow-Cyclic`: no value is given back, so
    there is no `π_l` to speak of and no restored value. What the schedule
    needs is exactly the common core — a `ReorgEnd` sequence, a strictly smaller
    hard-obligation count, the BC end point, and the invariant. -/
def MutBorrowCyclicResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Ω'_r : BC.Env)
    (π_b : Path) : Prop :=
  ∃ env ℓ τ_p τ_c v_c,
    ReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω env ∧
    EnvRead env π_b (.cyclicMutBorrow ℓ none τ_p τ_c v_c) ∧
    Env.AllValidLifetimes Γ env ∧
    env.hardCount Alpha < Ω.hardCount Alpha ∧
    BC.Env.EndLifetimes D Alpha env.toBC Ω'_r ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r env ∧
    env.NoHardShrBorrow Alpha

/-- The cross-value obligations of `Env.WellFormed`, plus `NoHardShrBorrow`, for
    the one environment write that *creates* a cyclic pair
    (`ReorgEnd-MutableBorrow-Cyclic`).

    The whole transport family that discharges them — the path relation
    `Env.CycledPath` and its origin/target transports — lives in
    `Sim/Reorg/EndLifetimes/CyclicPair.lean`; this is the packaging
    `Env.ReorgInvariant.end_mutBorrow` consumes. -/
private theorem Env.cyclicPairCreated_wellFormed {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ : Env} {π_b : Path} {P_l : PathElems}
    {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {α α'_l : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value} {v v'_c : Value}
    (hΓ : LftCtxWellFormed (Γ.killSet Alpha))
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω true)
    (hvalid : Env.AllValidLifetimes Γ Ω)
    (hnosb : Ω.NoHardShrBorrow Alpha)
    (hbindings : ∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true)
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p v))
    (hloan : EnvRead Ω (π_b ++ (PathElem.deref :: P_l))
      (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hfixed : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hfuture : HasType D Δ (Γ.killSet Alpha) ∅ v'_c τ_f)
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ none τ_p τ_c v'_c) Ω₁)
    (hdataInner : EndWriteData D Δ Γ Alpha
      (.mutLoan vis ℓ α₀ α_l τ_f τs)
      (.cyclicMutLoan vis ℓ α'_l τ_f τs) true)
    (hdataOuter : EndWriteData D Δ Γ Alpha
      (.mutBorrow ℓ α₀ α τ_p v)
      (.cyclicMutBorrow ℓ none τ_p τ_c v'_c) true) :
    Env.WellFormed D Δ (Γ.killSet Alpha) Ω₁ true ∧
      Ω₁.NoHardShrBorrow Alpha :=
  Env.cyclicPairCreated hΓ hwf hvalid hnosb hbindings hborrow hloan
    hfixed hfuture hwriteInner hwrite hdataInner hdataOuter

theorem Env.ReorgInvariant.end_mutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p v))
    (hα₀ : α₀ ∈ Alpha)
    (hfuture : ∀ {vis : Bool} {π_l : Path} {α_l : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      HasType D Δ (Γ.killSet Alpha) ∅ v τ_f)
    (hnosb : Ω.NoHardShrBorrow Alpha) :
    (∃ π_l,
      MutBorrowEndResult D Δ Γ Alpha Ω Ω'_r π_b π_l) ∨
    MutBorrowCyclicResult D Δ Γ Alpha Ω Ω'_r π_b := by
  obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, hdichotomy,
      v_r, hsequence, hto_r, hwf_r,
      hvalid_r, hclean_r, hlinks_r⟩ :=
    hinv.restore_mutBorrow_at hborrow hfuture
  /- `ReorgEnd-MutableBorrow-Kill` asks for the enclosing visible shared loans
     of the loan's position as an `OuterSharedLoans` walk; `Env.alphaAt` — the
     index the restore lemma reports — is exactly what such a walk accumulates.
     A path crossing a type-variable wrapper would make the loan `Frozen`, which
     its pending initial lifetime `α₀ ∈ Alpha` forbids. -/
  obtain ⟨π_src, v_src, P_src, hsrc, houter⟩ :
      ∃ (π_src : Path) (v_src : Value) (P_src : Projs),
        EnvRead Ω π_src v_src ∧
        OuterSharedLoans Ω ∅ π_src v_src P_src (Ω.alphaAt π_l) π_l := by
    rcases Env.outerSharedLoans_alphaAt (Γ := Γ.killSet Alpha)
        hinv.wellFormed.bindingsWf hloan with hwalk | hfroz
    · exact hwalk
    · simp only [Value.Frozen] at hfroz
      exact (hfroz.1.2 hα₀).elim
  have hendable_r :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable
        D Δ Γ Alpha →
      v_r.Endable D Δ Γ Alpha := by
    intro hold
    simp only [Value.Endable] at hold
    exact Value.Endable.of_toBC hto_r
      (fun γ hmem => by
        change γ ∈ Γ.frozen \ (Alpha : Set Lifetime) at hmem
        exact hmem.1) hwf_r hinv.group hold
  /- The hard-obligation bound the backward transport reports: the value given
     back to the loan carries no more hard obligations than the value the borrow
     retained. This is what makes `Env.hardCount` decrease. -/
  have hclean_v :=
    hclean_r Alpha (fun δ hδ => BC.LftCtx.dead_killSet hδ)
  let τ_c := v.toBC
  obtain ⟨Ω_r, hto, hend⟩ :=
    hinv.bcEnd
  rw [← hto] at hend
  have hαPending : α = none ∨ BC.LftMem α Alpha := by
    cases α with
    | none =>
        exact Or.inl rfl
    | some β =>
        by_cases hβ : β ∈ Alpha
        · exact Or.inr hβ
        · have hvalid :=
            hinv.allValid.read hborrow
          have hβLive : BC.LftLive
              (Γ.killSet Alpha) β :=
            ⟨hvalid.2.1, hβ⟩
          have hfixedDead :=
            BC.LftCtx.dead_killSet (Γ := Γ) hα₀
          have hβDead : BC.LftDead
              (Γ.killSet Alpha) (some β) :=
            .leDead hfixedDead
              (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow).1
          exact (BC.IsEndableLftGroup.killSet_wellFormed
            hinv.group hinv.lftCtxWf).not_live_of_dead
              hβDead hβLive |>.elim
  by_cases hdisj : Path.Disjoint π_l π_b
  case neg =>
    /- **`ReorgEnd-MutableBorrow-Cyclic`.**  The mutable loan does not sit
       beside its borrow but strictly *inside* it, so the borrowed value cannot
       be given back: the pair becomes cyclic instead. The whole rule is a
       **single** environment write at `π_b`; the loan is turned into a cyclic
       mutable loan at the *value* level, before the environment ever sees a
       cyclic mutable borrow. -/
    refine Or.inr ?_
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
    have hloanWf := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan
    have hborrowWf := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow
    have hborrowValid := hinv.allValid.read hborrow
    have hvWf : v.WellFormed D Δ (Γ.killSet Alpha) ∅ true := hborrowWf.2.2.1
    /- The live/dead split on the loan's current lifetime, identical to the
       `-Kill` branch. -/
    obtain ⟨α'_l, hsplit, hα'notmem, hα'le⟩ :
        ∃ α'_l : Option Lifetime,
          ((BC.LftLive (Γ.killSet Alpha) α_l ∧ α'_l = some α_l) ∨
            (BC.LftDead (Γ.killSet Alpha) (some α_l) ∧ α'_l = none)) ∧
          ¬ BC.LftMem α'_l Alpha ∧
          BC.LftLe (Γ.killSet Alpha) α'_l (some α_l) := by
      by_cases hα_l : α_l ∈ Alpha
      · exact ⟨none, Or.inr ⟨BC.LftCtx.dead_killSet hα_l, rfl⟩,
          by simp [BC.LftMem], BC.LftLe.deadLe .empty⟩
      · exact ⟨some α_l,
          Or.inl ⟨⟨(hinv.allValid.read hloan).2.1, hα_l⟩, rfl⟩,
          by simpa [BC.LftMem] using hα_l, BC.LftLe.refl rfl⟩
    /- Step 1: rewrite the loan into a cyclic mutable loan *inside* `v`. -/
    obtain ⟨v'_c, hwriteInner⟩ :=
      read_write_exists hreadInner (.cyclicMutLoan vis ℓ α'_l τ_f τs)
    /- The replacement is *not* well formed at `∅` — its future sequence lives
       at the index the descent into `v` reaches — so the transport form of
       `Value.endWrite_preserves`, which states the obligation at exactly that
       index, is the one that applies. -/
    have hcmlWf : ∀ {Α : BC.LftSet},
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).WellFormed
          D Δ (Γ.killSet Alpha) Α true →
        (Value.cyclicMutLoan vis ℓ α'_l τ_f τs).WellFormed
          D Δ (Γ.killSet Alpha) Α true := by
      intro Α hold
      refine ⟨?_, hold.2.2.1, hold.2.2.2.1, hold.2.2.2.2⟩
      intro hhidden
      exact BC.LftDead.leDead (hold.2.1 hhidden) hα'le
    have hcmlForget : ∀ {Α' : BC.LftSet} {inside : Bool},
        Forgettable D Δ (Γ.killSet Alpha) Α' inside
          (Value.mutLoan vis ℓ α₀ α_l τ_f τs) →
        Forgettable D Δ (Γ.killSet Alpha) Α' inside
          (Value.cyclicMutLoan vis ℓ α'_l τ_f τs) := by
      intro Α' inside hold
      obtain ⟨hbcInner, hallow⟩ :=
        BC.Forgettable.mutLoan_inv (Forgettable.mutLoan_inv hold)
      refine .cyclicMutLoan rfl (.mutLoan rfl hbcInner ?_)
      rcases hallow with hins | hdead
      · exact Or.inl hins
      · exact Or.inr (BC.LftDead.leDead hdead hα'le)
    have hcmlEnd :
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable D Δ Γ Alpha →
        (Value.cyclicMutLoan vis ℓ α'_l τ_f τs).Endable D Δ Γ Alpha := by
      intro h
      simpa only [Value.Endable] using h
    have hcmlFrozen :
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Frozen (Γ.killSet Alpha) →
        (Value.cyclicMutLoan vis ℓ α'_l τ_f τs).Frozen (Γ.killSet Alpha) := by
      intro hfrozen
      simp only [Value.Frozen] at hfrozen
      exact (hfrozen.1.2 hα₀).elim
    have hcmlSub :
        BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
          (Value.cyclicMutLoan vis ℓ α'_l τ_f τs).toBC
          (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact .mutLoan rfl rfl hα'le (.refl rfl)
      | false =>
          simp only [Value.toBC]
          exact .refl rfl
    have hpres :=
      Value.endWrite_preserves_transport (hidden := true) (Alpha := Alpha)
        hD hvWf (by simp) hreadInner hwriteInner
        (fun {mode} hm => by
        have hmt : mode = true := hm rfl
        subst hmt
        exact hcmlWf) hcmlForget hcmlEnd hcmlFrozen hcmlSub
    have hv'Wf : v'_c.WellFormed D Δ (Γ.killSet Alpha) ∅ true :=
      hpres.wellFormed
    have hloanValid := hinv.allValid.read hloan
    have hα'Live : BC.LftLiveOpt Γ α'_l := by
      rcases hsplit with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hloanValid.2.1
      · trivial
    have hv'Valid : v'_c.AllValidLifetimes Γ :=
      Value.AllValidLifetimes.write hborrowValid.2.2.2 hwriteInner
        ⟨hα'Live, hloanValid.2.2.1, hloanValid.2.2.2⟩
    have hto_c : ToBC v'_c v'_c.toBC :=
      ToBC.total (v := v'_c) (Value.WellFormed.consIndexed _ hv'Wf)
    /- Step 2: the single environment write that creates the pair. -/
    obtain ⟨Ω₁, hwrite_b⟩ :=
      hborrow.write_exists
        (new := .cyclicMutBorrow ℓ none τ_p v'_c.toBC v'_c)
    have hstep : DirectReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω Ω₁ :=
      .mutBorrowCyclic hborrow (hπ_l ▸ hloan)
        (BC.LftCtx.dead_killSet hα₀) hsplit hwriteInner hto_c hwrite_b
    /- The stored types and the well-formedness of the new value. -/
    have hdeadCurrent : BC.LftDead (Γ.killSet Alpha) α := by
      rcases hαPending with hnone | hmem
      · subst α
        exact .empty
      · cases α with
        | none => simp [BC.LftMem] at hmem
        | some α => exact BC.LftCtx.dead_killSet hmem
    have hcmbSub :
        BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
          (Value.cyclicMutBorrow ℓ none τ_p v'_c.toBC v'_c).toBC
          (Value.mutBorrow ℓ α₀ α τ_p v).toBC := by
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hdeadCurrent) (.refl rfl)
        hpres.subtype
    have hcurrentCompat : BC.Compat D v.toBC τ_p := by
      obtain ⟨σ, htoσ, hcompatσ⟩ := hborrowWf.2.1
      rw [htoσ.toBC_eq]
      exact hcompatσ
    have hretainedCompat : BC.Compat D v'_c.toBC τ_p :=
      BC.Compat.trans (hpres.subtype.toCompat hD hv'Wf.toBC) hcurrentCompat
    have hcmbWf :
        (Value.cyclicMutBorrow ℓ none τ_p v'_c.toBC v'_c).WellFormed
          D Δ (Γ.killSet Alpha) ∅ true :=
      ⟨hretainedCompat.symm, .empty,
        ⟨v'_c.toBC, hto_c, BC.Subtype.refl rfl⟩, hv'Wf,
        hborrowWf.2.2.2, hv'Wf.toBC⟩
    have hcmbEnd :
        (Value.mutBorrow ℓ α₀ α τ_p v).Endable D Δ Γ Alpha →
        (Value.cyclicMutBorrow ℓ none τ_p v'_c.toBC v'_c).Endable
          D Δ Γ Alpha := by
      intro hold
      simp only [Value.Endable, BC.Value.Endable] at hold ⊢
      obtain ⟨σ, htoσ, hsubσ⟩ := hold.1 hαPending
      rw [← htoσ.toBC_eq] at hsubσ
      /- `Value.Endable` of a cyclic mutable borrow is the BC endability of its
         projection, and the projection's current type is `v'_c.toBC`. The
         give-back half comes from the borrow's own; the recursive half is the
         retained value's endability, replayed at `hidden = false` and pushed
         through `Value.Endable.toBC`. -/
      refine ⟨fun _ => BC.Subtype.trans hpres.subtype hsubσ, ?_⟩
      have hpresEnd :=
        Value.endWrite_preserves_transport (hidden := false) (Alpha := Alpha)
          hD hvWf (fun _ => hold.2) hreadInner hwriteInner
          (fun {mode} hm => by
        have hmt : mode = true := hm rfl
        subst hmt
        exact hcmlWf) hcmlForget hcmlEnd hcmlFrozen hcmlSub
      exact (hpresEnd.endable rfl).toBC hv'Wf
    have hcmbFrozen :
        (Value.mutBorrow ℓ α₀ α τ_p v).Frozen (Γ.killSet Alpha) →
        (Value.cyclicMutBorrow ℓ none τ_p v'_c.toBC v'_c).Frozen
          (Γ.killSet Alpha) := by
      intro hfrozen
      simp only [Value.Frozen] at hfrozen
      rcases hαPending with hnone | hmem
      · subst α
        exact hfrozen.2.1.elim
      · cases α with
        | none => simp [BC.LftMem] at hmem
        | some α => exact (hfrozen.2.1.2 hmem).elim
    /- The cyclic mutable borrow *is* well formed at `∅`, so its index-generic
       and forgettability obligations both come from that one fact. -/
    have hcmbWfAt : ∀ {Α : BC.LftSet},
        (Value.mutBorrow ℓ α₀ α τ_p v).WellFormed
          D Δ (Γ.killSet Alpha) Α true →
        (Value.cyclicMutBorrow ℓ none τ_p v'_c.toBC v'_c).WellFormed
          D Δ (Γ.killSet Alpha) Α true :=
      fun _ => hcmbWf.of_empty_alpha
    have hcmbForget : ∀ {Α : BC.LftSet} {inside : Bool},
        Forgettable D Δ (Γ.killSet Alpha) Α inside
          (Value.mutBorrow ℓ α₀ α τ_p v) →
        Forgettable D Δ (Γ.killSet Alpha) Α inside
          (Value.cyclicMutBorrow ℓ none τ_p v'_c.toBC v'_c) := by
      intro Α inside hf
      exact transportForgettableBackward hD hcmbWf.of_empty_alpha
        (ToBC.total (v := Value.cyclicMutBorrow ℓ none τ_p v'_c.toBC v'_c)
          (Value.WellFormed.consIndexed _ hcmbWf))
        (BC.Subtype.forgettable_left hD hcmbWf.toBC
          hcmbSub.of_empty_alpha hf.toBC)
    have hlocal :=
      hwrite_b.endWrite_preserves hD
        hinv.wellFormed.bindingsWf hinv.endable
        hinv.anonDroppable hborrow
        hcmbWf (fun hold => hcmbEnd hold) hcmbFrozen hcmbSub
    /- Lifetime validity. -/
    have hcmbValid :
        (Value.cyclicMutBorrow ℓ none τ_p v'_c.toBC v'_c).AllValidLifetimes Γ :=
      ⟨trivial, hborrowValid.2.2.1,
        toBC_allLive hv'Valid hto_c, hv'Valid⟩
    have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ :=
      hwrite_b.allValid hinv.allValid hborrow hcmbValid
    /- The hard-obligation count strictly decreases: the borrow's own `α₀` and
       the loan's `α₀` both go, and the cyclic loan's lifetime is not hard. -/
    have hinnerLt : v'_c.hardCount Alpha < v.hardCount Alpha := by
      refine Value.hardCount_write_lt hreadInner hwriteInner ?_
      simp only [Value.hardCount, hα₀, ↓reduceIte]
      have : ¬ BC.LftMem α'_l Alpha := hα'notmem
      simp only [this, ↓reduceIte]
      omega
    have hlt : Ω₁.hardCount Alpha < Ω.hardCount Alpha := by
      refine Env.hardCount_write_lt hborrow hwrite_b ?_
      simp only [Value.hardCount, hα₀, ↓reduceIte]
      omega
    /- The BC step is the same `End-MutableBorrow` the `-Kill` branch takes. -/
    have hcmlSameEnd : ∀ {target : BC.Value},
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC.EndLifetimes D Alpha target →
        (Value.cyclicMutLoan vis ℓ α'_l τ_f τs).toBC.EndLifetimes
          D Alpha target := by
      intro target hold
      cases vis with
      | false =>
          simpa only [Value.toBC] using hold
      | true =>
          rcases hsplit with ⟨hlive, rfl⟩ | ⟨hdead, rfl⟩
          · simpa only [Value.toBC] using hold
          · have hmem : BC.LftMem (some α_l) Alpha := by
              by_contra hnot
              exact (BC.IsEndableLftGroup.killSet_wellFormed
                hinv.group hinv.lftCtxWf).not_live_of_dead hdead
                ⟨(hinv.allValid.read hloan).2.1, by
                  simpa [BC.LftMem] using hnot⟩
            have hold' :
                BC.Value.EndLifetimes D Alpha
                  (.mutLoan (some α_l) (latestFuture τ_f τs)) target := by
              simpa only [Value.toBC] using hold
            simpa only [Value.toBC] using
              BC.Value.EndLifetimes.mutLoan_none_left hmem hold'
    have htarget₁ :
        BC.Env.EndLifetimes D Alpha Ω₁.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        hend hborrow hwrite_b (by
          intro target hold
          have hold' :
              BC.Value.EndLifetimes D Alpha
                (.mutBorrow none τ_p v.toBC) target := by
            rcases hαPending with hnone | hmem
            · subst α
              simpa only [Value.toBC] using hold
            · exact BC.Value.EndLifetimes.mutBorrow_none_left hmem
                (by simpa only [Value.toBC] using hold)
          cases hold' with
          | mutBorrowDead hsource htarget hmem hp hc =>
              injection hsource with hαx hpx hcx
              subst hαx
              simp [BC.LftMem] at hmem
          | mutBorrowLive hsource htarget hnot hp hc =>
              injection hsource with hαx hpx hcx
              subst hαx
              subst hpx
              subst hcx
              simp only [Value.toBC]
              exact .mutBorrowLive rfl htarget hnot hp
                (BC.Value.EndLifetimes.write_left_llbca
                  hc hreadInner hwriteInner hcmlSameEnd)
          | var hsource _ => cases hsource
          | lit hsource _ => cases hsource
          | tuple hsource _ _ _ => cases hsource
          | shrBorrowDead hsource _ _ _ => cases hsource
          | shrBorrowLive hsource _ _ _ => cases hsource
          | mutLoanDead hsource _ _ _ => cases hsource
          | mutLoanLive hsource _ _ _ => cases hsource
          | shrLoanDead hsource _ _ _ => cases hsource
          | shrLoanLive hsource _ _ _ => cases hsource
          | box hsource _ _ => cases hsource
          | bot hsource _ => cases hsource
          | adt => simp only [reduceCtorEq] at *
          | cons => simp_all)
    obtain ⟨hwf₁, hnosb₁⟩ :=
      Env.cyclicPairCreated_wellFormed
        (BC.IsEndableLftGroup.killSet_wellFormed hinv.group hinv.lftCtxWf)
        hinv.wellFormed hinv.allValid hnosb
        hlocal.bindingsWf hborrow (hπ_l ▸ hloan)
        (BC.LftCtx.dead_killSet hα₀)
        (by
          obtain ⟨σ, htoσ, hsubσ⟩ := hfuture hloan
          exact ⟨v'_c.toBC, hto_c,
            BC.Subtype.trans hpres.subtype
              (by rw [htoσ.toBC_eq]; exact hsubσ)⟩)
        hwriteInner hwrite_b
        ⟨(fun {_} {mode} hm => by
            have hmt : mode = true := hm rfl
            subst hmt
            exact hcmlWf),
          hcmlForget, hcmlEnd, hcmlFrozen, hcmlSub⟩
        ⟨(fun {_} {mode} hm => by
            have hmt : mode = true := hm rfl
            subst hmt
            exact hcmbWfAt),
          hcmbForget, hcmbEnd, hcmbFrozen, hcmbSub⟩
    exact ⟨Ω₁, ℓ, τ_p, v'_c.toBC, v'_c,
      ReorgEnd.single hstep, hwrite_b.read_written,
      hvalid₁, hlt, htarget₁,
      ⟨hinv.lftCtxWf, hinv.group, hlocal.endable, hvalid₁,
        hinv.outerFrozen.envWrite hborrow hwrite_b
          (fun hold => (hinv.group.2.1 α₀ hα₀ hold.1).elim),
        ⟨Ω₁.toBC, rfl, htarget₁⟩, hwf₁, hlocal.anonDroppable,
        /- `ReorgEnd-MutableBorrow-Cyclic` writes one binding, and the pair it
           creates lives entirely inside that binding. -/
        Env.CyclicPairsSameFrame.envWrite hinv.cyclicPairsSameFrame
          hinv.wellFormed hwf₁ hwrite_b⟩,
      hnosb₁⟩
  refine Or.inl ?_
  by_cases hα_l : α_l ∈ Alpha
  · let α'_l : Option Lifetime := none
    obtain ⟨Ω₁, hwrite_b⟩ :=
      hborrow.write_exists
        (new := .deadMutBorrow none τ_p τ_c none)
    have hloan₁ : EnvRead Ω₁ π_l
        (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
      (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
    obtain ⟨Ω₂, hwrite_l⟩ :=
      hloan₁.write_exists
        (new := if vis then Value.fakeMutLoan α'_l v_r else v_r)
    have hstep : DirectReorgEnd D Δ
        (Γ.killSet Alpha) Alpha Ω Ω₂ :=
      .mutBorrowKill hborrow hloan hdisj.symm
        (BC.LftCtx.dead_killSet hα₀)
        (Or.inr ⟨BC.LftCtx.dead_killSet hα_l, rfl⟩)
        (ToBC.total (v := v) (by
          have h' := Value.WellFormed.consIndexed _
            (Env.wellFormed_read_at
              hinv.wellFormed.bindingsWf hborrow).2.2.1
          exact h')) hwrite_b hsrc houter hsequence hwrite_l
    have hroot₂ : EnvRead Ω₂ π_l
        (if vis then Value.fakeMutLoan α'_l v_r else v_r) :=
      hwrite_l.read_written
    have hborrow₂ : EnvRead Ω₂ π_b
        (.deadMutBorrow none τ_p τ_c none) :=
      (EnvWrite.read_disjoint hwrite_l hdisj).mpr
        hwrite_b.read_written
    have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ := by
      have hold := hinv.allValid.read hborrow
      have hnew :
          (Value.deadMutBorrow none τ_p τ_c none).AllValidLifetimes Γ :=
        ⟨trivial, hold.2.2.1,
          toBC_allLive hold.2.2.2 (ToBC.total (v := v) (by
          have h' := Value.WellFormed.consIndexed _
            (Env.wellFormed_read_at
              hinv.wellFormed.bindingsWf hborrow).2.2.1
          exact h'))⟩
      exact hwrite_b.allValid hinv.allValid hborrow hnew
    have hvalid₂ : Env.AllValidLifetimes Γ Ω₂ := by
      have hnew :
          (if vis then Value.fakeMutLoan α'_l v_r else v_r).AllValidLifetimes
            Γ := by
        cases vis with
        | true =>
            show (Value.fakeMutLoan α'_l v_r).AllValidLifetimes Γ
            exact ⟨trivial, hvalid_r⟩
        | false =>
            show v_r.AllValidLifetimes Γ
            exact hvalid_r
      exact hwrite_l.allValid hvalid₁ hloan₁ hnew
    have hbalanceBorrow :=
      Env.hardCount_write_balance
        (Alpha := Alpha) hborrow hwrite_b
    have hdeadZero :
        (Value.deadMutBorrow none τ_p τ_c none).hardCount Alpha = 0 := by
      rfl
    rw [hdeadZero] at hbalanceBorrow
    have hbalanceLoan :=
      Env.hardCount_write_balance
        (Alpha := Alpha) hloan₁ hwrite_l
    have hborrowCount :
        (Value.mutBorrow ℓ α₀ α τ_p v).hardCount Alpha =
          1 + v.hardCount Alpha := by
      simp only [Value.hardCount, hα₀, ↓reduceIte]
    have hloanPos :
        0 < (Value.mutLoan vis ℓ α₀ α_l τ_f τs).hardCount Alpha := by
      simp only [Value.hardCount, hα₀, hα_l, ↓reduceIte]
      omega
    have hgivenCount :
        (if vis then Value.fakeMutLoan α'_l v_r else v_r).hardCount Alpha =
          v_r.hardCount Alpha := by
      cases vis with
      | true => rfl
      | false => rfl
    have htarget₁ :
        BC.Env.EndLifetimes D Alpha Ω₁.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        hend hborrow hwrite_b (by
          intro target hold
          rcases hαPending with hnone | hmem
          · subst α
            simpa [τ_c, Value.toBC,
              BC.Value.EndLifetimes] using hold
          · have hold' :
                BC.Value.EndLifetimes D Alpha
                  (.mutBorrow α τ_p v.toBC) target := by
              simpa only [τ_c, Value.toBC] using hold
            simpa [τ_c, Value.toBC] using
              BC.Value.EndLifetimes.mutBorrow_none_left hmem hold')
    have htarget₂ :
        BC.Env.EndLifetimes D Alpha Ω₂.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        htarget₁ hloan₁ hwrite_l (by
          intro target hold
          cases vis with
          | true =>
              /- `ToBc-MutLoan-Visible`: the loan is a mutable loan in the BC
                 view, and so is the fake mutable loan given back, so
                 `End-MutableLoan-Dead` relates the two. -/
              show BC.Value.EndLifetimes D Alpha
                (Value.fakeMutLoan α'_l v_r).toBC target
              simp only [Value.toBC]
              rw [hto_r.toBC_eq]
              have hmem : BC.LftMem (some α_l) Alpha := by
                simpa [BC.LftMem] using hα_l
              have hold' :
                  BC.Value.EndLifetimes D Alpha
                    (.mutLoan (some α_l) (latestFuture τ_f τs))
                    target := by
                simpa only [Value.toBC] using hold
              simpa [α'_l, hα_l, Value.toBC] using
                BC.Value.EndLifetimes.mutLoan_none_left hmem hold'
          | false =>
              /- `ToBc-MutLoan-Hidden`: the loan is absent from the BC view, and
                 the bare value written back converts to exactly the loan's own
                 BC image `latestFuture τ_f τ̄s`, so the BC end point does not
                 move at all. -/
              show BC.Value.EndLifetimes D Alpha v_r.toBC target
              rw [hto_r.toBC_eq]
              simpa only [Value.toBC] using hold)
    obtain ⟨hinv₂, hnosb₂⟩ :=
      hinv.preserve_giveBack hnosb
        hborrow hloan hdisj hα₀ hαPending
        (ToBC.total (v := v) (by
          have h' := Value.WellFormed.consIndexed _
            (Env.wellFormed_read_at
              hinv.wellFormed.bindingsWf hborrow).2.2.1
          exact h')) hwrite_b hsequence hto_r
        hwf_r hendable_r hlinks_r
        (BC.LftLe.deadLe .empty) hwrite_l
        hvalid₂ htarget₂
    exact ⟨π_l, Ω₂, v_r, α'_l, τ_p, τ_c,
      ReorgEnd.single hstep,
      hborrow₂, by
        cases vis with
        | true =>
            exact Or.inl hroot₂
        | false =>
            exact Or.inr ⟨rfl, hroot₂⟩,
      hvalid₂, by omega,
      htarget₂, hinv₂, hnosb₂⟩
  · let α'_l : Option Lifetime := some α_l
    have hα_l_live : BC.LftLive (Γ.killSet Alpha) α_l :=
      ⟨(hinv.allValid.read hloan).2.1, hα_l⟩
    /- The loan is visible here: a hidden loan's current lifetime is dead by
       well-formedness in `Γ ∖ Alpha`, while `α_l ∉ Alpha` keeps it live there. -/
    have hvisible : vis = true := by
      cases vis with
      | true => rfl
      | false =>
          exact ((BC.IsEndableLftGroup.killSet_wellFormed
            hinv.group hinv.lftCtxWf).not_live_of_dead
              ((Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan).2.1 rfl)
              hα_l_live).elim
    subst hvisible
    obtain ⟨Ω₁, hwrite_b⟩ :=
      hborrow.write_exists
        (new := .deadMutBorrow none τ_p τ_c none)
    have hloan₁ : EnvRead Ω₁ π_l
        (.mutLoan true ℓ α₀ α_l τ_f τs) :=
      (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
    obtain ⟨Ω₂, hwrite_l⟩ :=
      hloan₁.write_exists (new := .fakeMutLoan α'_l v_r)
    have hstep : DirectReorgEnd D Δ
        (Γ.killSet Alpha) Alpha Ω Ω₂ :=
      .mutBorrowKill hborrow hloan hdisj.symm
        (BC.LftCtx.dead_killSet hα₀)
        (Or.inl ⟨hα_l_live, rfl⟩)
        (ToBC.total (v := v) (by
          have h' := Value.WellFormed.consIndexed _
            (Env.wellFormed_read_at
              hinv.wellFormed.bindingsWf hborrow).2.2.1
          exact h')) hwrite_b hsrc houter hsequence hwrite_l
    have hroot₂ : EnvRead Ω₂ π_l (.fakeMutLoan α'_l v_r) :=
      hwrite_l.read_written
    have hborrow₂ : EnvRead Ω₂ π_b
        (.deadMutBorrow none τ_p τ_c none) :=
      (EnvWrite.read_disjoint hwrite_l hdisj).mpr
        hwrite_b.read_written
    have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ := by
      have hold := hinv.allValid.read hborrow
      have hnew :
          (Value.deadMutBorrow none τ_p τ_c none).AllValidLifetimes Γ :=
        ⟨trivial, hold.2.2.1,
          toBC_allLive hold.2.2.2 (ToBC.total (v := v) (by
          have h' := Value.WellFormed.consIndexed _
            (Env.wellFormed_read_at
              hinv.wellFormed.bindingsWf hborrow).2.2.1
          exact h'))⟩
      exact hwrite_b.allValid hinv.allValid hborrow hnew
    have hvalid₂ : Env.AllValidLifetimes Γ Ω₂ := by
      have hnew :
          (Value.fakeMutLoan α'_l v_r).AllValidLifetimes Γ :=
        ⟨(hinv.allValid.read hloan).2.1, hvalid_r⟩
      exact hwrite_l.allValid hvalid₁ hloan₁ hnew
    have hbalanceBorrow :=
      Env.hardCount_write_balance
        (Alpha := Alpha) hborrow hwrite_b
    have hdeadZero :
        (Value.deadMutBorrow none τ_p τ_c none).hardCount Alpha = 0 := by
      rfl
    rw [hdeadZero] at hbalanceBorrow
    have hbalanceLoan :=
      Env.hardCount_write_balance
        (Alpha := Alpha) hloan₁ hwrite_l
    have hborrowCount :
        (Value.mutBorrow ℓ α₀ α τ_p v).hardCount Alpha =
          1 + v.hardCount Alpha := by
      simp only [Value.hardCount, hα₀, ↓reduceIte]
    have hloanPos :
        0 < (Value.mutLoan true ℓ α₀ α_l τ_f τs).hardCount Alpha := by
      simp only [Value.hardCount, hα₀, ↓reduceIte]
      omega
    have hgivenCount :
        (Value.fakeMutLoan α'_l v_r).hardCount Alpha =
          v_r.hardCount Alpha := rfl
    have htarget₁ :
        BC.Env.EndLifetimes D Alpha Ω₁.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        hend hborrow hwrite_b (by
          intro target hold
          rcases hαPending with hnone | hmem
          · subst α
            simpa [τ_c, Value.toBC,
              BC.Value.EndLifetimes] using hold
          · have hold' :
                BC.Value.EndLifetimes D Alpha
                  (.mutBorrow α τ_p v.toBC) target := by
              simpa only [τ_c, Value.toBC] using hold
            simpa [τ_c, Value.toBC] using
              BC.Value.EndLifetimes.mutBorrow_none_left hmem hold')
    have htarget₂ :
        BC.Env.EndLifetimes D Alpha Ω₂.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        htarget₁ hloan₁ hwrite_l (by
          intro target hold
          simp only [Value.toBC]
          rw [hto_r.toBC_eq]
          simpa [α'_l, hα_l, Value.toBC] using hold)
    obtain ⟨hinv₂, hnosb₂⟩ :=
      hinv.preserve_giveBack hnosb
        hborrow hloan hdisj hα₀ hαPending
        (ToBC.total (v := v) (by
          have h' := Value.WellFormed.consIndexed _
            (Env.wellFormed_read_at
              hinv.wellFormed.bindingsWf hborrow).2.2.1
          exact h')) hwrite_b hsequence hto_r
        hwf_r hendable_r hlinks_r
        (BC.LftLe.refl rfl) hwrite_l
        hvalid₂ htarget₂
    exact ⟨π_l, Ω₂, v_r, α'_l, τ_p, τ_c,
      ReorgEnd.single hstep,
      hborrow₂, Or.inl hroot₂, hvalid₂, by omega,
      htarget₂, hinv₂, hnosb₂⟩

end BorrowCheck.LLBCA

end
