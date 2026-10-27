module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant

@[expose] public section

namespace BorrowCheck.LLBCA

open scoped Classical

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
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
    EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
    ∃ π_l vis α τ_f τs, EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) ∧
  (∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β_l : Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {v_c : Value},
    EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c) →
    ∃ π_b β_b τ_b_0 τ_b τ_p τs',
      EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs'))

theorem Env.WellFormed.cmbHasCml {Δ : TyVarCtx} {Γ : LftCtx} {allowDead : Bool}
    {Ω : Env} (hwf : Env.WellFormed D Δ Γ Ω allowDead) : Ω.CmbHasCml := by
  refine ⟨?_, ?_⟩
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hb
    obtain ⟨π_l, vis, α, τ_f, τs, hl, _⟩ := hwf.cmbToCml hb
    exact ⟨π_l, vis, α, τ_f, τs, hl⟩
  · intro π_l vis ℓ Α_c β₀ β_l τ_f τs v_c hl
    obtain ⟨π_b, β_b, τ_b_0, τ_b, τ_p, τs', hb, _⟩ := hwf.crlToCrb hl
    exact ⟨π_b, β_b, τ_b_0, τ_b, τ_p, τs', hb⟩

/-- The value-level step of `Env.outerSharedLoans_alphaAt`: a read is either
    mirrored by an `OuterSharedLoans` walk from the current position, or by one
    restarted at a borrow indirection — where `Value.alphaAt` resets to `∅`, so
    a fresh walk reaches exactly the same index — or it crosses a type-variable
    wrapper, in which case everything below is `Frozen`. -/
theorem Read.outerSharedLoans_alphaAt {Δ : TyVarCtx} {Γ : LftCtx}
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
      (PathElem.var ∈ P ∧ r.FrozenValue Γ) := by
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
  | ghost hv hP hi ih =>
      intro Α π hbase hwf
      subst hv
      subst hP
      have hchild := hbase.append (.ghost rfl rfl (.base rfl rfl))
      rcases ih hchild hwf with
        ⟨P_src, hwalk⟩ | ⟨π_src, v_src, P_src, hsrc, hwalk⟩ | hfroz
      · refine .inl ⟨P_src, ?_⟩
        rw [← path_append_cons]
        exact .enterGhost rfl hwalk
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
      · exact Or.inr (Or.inr ⟨List.mem_cons_of_mem _ hfroz.1, hfroz.2⟩)

/-- `Env.alphaAt` is realized by an `OuterSharedLoans` walk: the index the
    well-formedness descent reaches at `π` is the one the walk that never
    dereferences a borrow accumulates on its way to `π`, starting either at the
    binding root or at the last borrow indirection. The single exception is a
    path that crosses a type-variable wrapper, whose payload — and hence the
    value read — is `Frozen`. -/
theorem Env.outerSharedLoans_alphaAt {Δ : TyVarCtx} {Γ : LftCtx}
    {allowDead : Bool} {Ω : Env}
    (hbindings : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅ allowDead)
    (hcmb : Ω.CmbHasCml)
    {π : Path} {v : Value} (hread : EnvRead Ω π v)
    (hD : D.WellFormed := by assumption) :
    (∃ (π_src : Path) (v_src : Value) (P_src : Projs),
      EnvRead Ω π_src v_src ∧
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src (Ω.alphaAt Γ π) π) ∨
    v.FrozenValue Γ := by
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
theorem Env.outerSharedLoans_alphaAt_of_noVar {Δ : TyVarCtx} {Γ : LftCtx}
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

/-- A cover of `Α_c` by `X` (`cyclic_sets_covered`'s clause) is a cover by `Y` when every
    member of `X` is kept in `Y` or dead. -/
theorem CyclicSetsCovered.clause_retarget {Γ : LftCtx} {Α_c X Y : BC.LftSet}
    (hc : ∀ γ ∈ Α_c, BC.LftDead Γ γ ∨ γ ∈ X ∨
      ∃ x, some x ∈ X ∧ BC.LftLe Γ γ (some x) ∧ x ∈ Γ.toBC.live)
    (hXY : ∀ β ∈ X, β ∈ Y ∨ BC.LftDead Γ β) :
    ∀ γ ∈ Α_c, BC.LftDead Γ γ ∨ γ ∈ Y ∨
      ∃ x, some x ∈ Y ∧ BC.LftLe Γ γ (some x) ∧ x ∈ Γ.toBC.live := by
  intro γ hγ
  rcases hc γ hγ with hd | hm | ⟨x, hx, hle, hlive⟩
  case inl => exact Or.inl hd
  case inr.inl =>
    rcases hXY γ hm with hk | hd
    case inl => exact Or.inr (Or.inl hk)
    case inr => exact Or.inl hd
  case inr.inr =>
    rcases hXY (some x) hx with hk | hd
    case inl => exact Or.inr (Or.inr ⟨x, hk, hle, hlive⟩)
    case inr => exact absurd (LftCtx.live_of_toBC_live hlive) hd.not_live

end BorrowCheck.LLBCA

end
