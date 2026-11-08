module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBack
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.NoHardShrBorrow

@[expose] public section

/-! # The mutable layer of the transport family for `ReorgEnd-CyclicMutableBorrow`

`DirectReorgEnd.cyclicMutBorrow` — the *dissolve* — performs the same two writes
as `ReorgEnd-MutableBorrow-Kill`:

| | give-back (`mutBorrowKill`) | dissolve (`cyclicMutBorrow`) |
|---|---|---|
| old at `π_b` | `MB ℓ₀ α₀ α_b τ_p v_c` | `CMB ℓ₀ β_b τ_p τ_c v_c` |
| new at `π_b` | `DMB none τ_p τ_c none` | `DMB none τ_p τ_c none` — the same |
| old at `π_l` | `ML vis₀ ℓ₀ α₀ α_l τ_f τs` | `CML vis₀ ℓ₀ α_l τ_f τs` |
| new at `π_l` | `if vis then FML α'_l v_f else v_f` | `if vis then FML α_l v_f else v_f` |
| `π_b`'s child reached by | `PathElem.deref` | `PathElem.cycle` |

Everything in `TransformGiveBack.lean` that depends only on the *written*
values — `EnvWrite.read_cases`, the `Write.*` inversions, the six
`EnvWrite.returnBorrow_*Origin` pull-backs, `Read.givenBack_inner_return` /
`_intro`, `PathElems.branches_givenBack`, `EnvWrite.mutBorrowTarget_outside`,
`EnvWrite.cyclicMutBorrowTarget_subtype`, `EndWriteData` — is therefore reused
verbatim. What this module adds is everything that depends on the two
*sources*.

The roles of the two halves of `Env.WellFormed` are **swapped** relative to the
give-back: there the destroyed pair is `(MB ℓ₀, ML ℓ₀)`, so `mlToMb`/`mbToMl`
are the transports that must show the destroyed identifier does not survive and
`cmlToCmb`/`cmbToCml` are pure transports; here it is the other way round. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
  {Alpha : Finset Lifetime} {Λ : Finset LoanId}

/-! ## The path relation -/

/-- How a path in the environment after `ReorgEnd-CyclicMutableBorrow` relates
    to a path before it: either the value did not move, or it travelled from
    inside the dissolved borrow's retained value — entered through `cycle`, not
    `deref` — to inside the value restored at the loan's path. The restored
    value is a fake mutable loan around `v_f` for a visible loan and the bare
    `v_f` for a hidden one, so the target path's tail is left unconstrained
    apart from its branch structure. -/
inductive Env.Dissolved
    (π_b π_l source target : Path) : Prop where
  | same :
      target = source →
      Env.Dissolved π_b π_l source target
  | moved : ∀ {Q Q' : PathElems},
      source = π_b ++ (.cycle :: Q) →
      target = π_l ++ Q' →
      PathElems.branches Q' = PathElems.branches Q →
      Env.Dissolved π_b π_l source target

/-- The `borrowTrace` refinement of `Env.Dissolved`, available whenever the
    value transported is a *borrow*. -/
inductive Env.DissolvedTrace
    (π_b π_l source target : Path) : Prop where
  | same :
      target = source →
      Env.DissolvedTrace π_b π_l source target
  | moved : ∀ {Q Q' : PathElems},
      source = π_b ++ (.cycle :: Q) →
      target = π_l ++ Q' →
      PathElems.borrowTrace Q' = PathElems.borrowTrace Q →
      Env.DissolvedTrace π_b π_l source target

private theorem Env.DissolvedTrace.toDissolved
    {π_b π_l source target : Path}
    (h : Env.DissolvedTrace π_b π_l source target) :
    Env.Dissolved π_b π_l source target := by
  cases h with
  | same hsame => exact .same hsame
  | moved hsource htarget htrace =>
      exact .moved hsource htarget
        (PathElems.branches_eq_of_borrowTrace_eq htrace)

/-! ## Routing a read under `π_b` into the retained value -/

/-- The `.cycle` analogue of `EnvRead.mutBorrow_prefix_inner`: every read
    strictly below a cyclic mutable borrow enters its retained value through
    the `cycle` step. -/
theorem EnvRead.cyclicMutBorrow_prefix_inner
    {Ω : Env} {π_b π : Path}
    {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c r : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hread : EnvRead Ω π r)
    (hprefix : Path.IsPrefix π_b π)
    (hne : π ≠ π_b) :
    ∃ R, π = π_b ++ (.cycle :: R) ∧ Read v_c R r := by
  obtain ⟨S, hprojs⟩ := hprefix.2
  have hS : S ≠ [] := by
    rintro rfl
    simp only [List.append_nil] at hprojs
    apply hne
    cases π
    cases π_b
    cases hprefix.1
    cases hprojs
    rfl
  cases hborrow with
  | base hlook hborrowValue =>
      cases hread with
      | base hlook' hreadValue =>
          rw [hprefix.1, hlook'] at hlook
          injection hlook
          subst_vars
          rw [← hprojs] at hreadValue
          obtain ⟨mid, hhead, htail⟩ := hreadValue.split
          have hmid := Read.det hhead hborrowValue
          subst mid
          cases S with
          | nil => exact (hS rfl).elim
          | cons e R =>
              rw [Read.cons_iff] at htail
              obtain ⟨child, hchild, hinner⟩ := htail
              cases e with
              | var => simp [Value.childAt] at hchild
              | deref => simp [Value.childAt] at hchild
              | loan => simp [Value.childAt] at hchild
              | bot => simp [Value.childAt] at hchild
              | cycle =>
                  simp only [Value.childAt,
                    Option.some.injEq] at hchild
                  subst child
                  exact ⟨R, by
                    cases π
                    cases π_b
                    cases hprefix.1
                    cases hprojs
                    rfl,
                    hinner⟩
              | field i | ifThenElse => simp [Value.childAt] at hchild

/-- Nothing can be read at a path that the dissolve emptied: the retained value
    of the borrow was replaced by a childless dead borrow. -/
private theorem Env.dissolve_no_read_at_moved_source
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {α_l : Option Lifetime}
    {v_f r : Value} {Q : PathElems}
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hread : EnvRead Ω₂ (π_b ++ (.cycle :: Q)) r) :
    False := by
  have hdisj' :
      Path.Disjoint π_l (π_b ++ (.cycle :: Q)) := by
    constructor
    · intro hp
      have hbase :
          Path.IsPrefix π_b (π_b ++ (.cycle :: Q)) :=
        ⟨rfl, ⟨.cycle :: Q, rfl⟩⟩
      have hpaths :=
        List.prefix_or_prefix_of_prefix hp.2 hbase.2
      rcases hpaths with hlb | hbl
      · exact hdisj.1 ⟨hp.1, hlb⟩
      · exact hdisj.2 ⟨hp.1.symm, hbl⟩
    · intro hp
      exact hdisj.2 ⟨hp.1,
        List.IsPrefix.trans
          ⟨.cycle :: Q, rfl⟩ hp.2⟩
  have hread₁ :=
    (EnvWrite.read_disjoint hwrite_l hdisj').mp hread
  have hinside :
      Read (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c)
        (.cycle :: Q) r :=
    (hwrite_b.read_append (π' := .cycle :: Q)).mp hread₁
  have hpath := hinside.deadMutBorrow_none_eq
  simp at hpath

/-- Two paths of the *same* origin, after a dissolve, agree on position and
    branch structure. -/
private theorem Env.dissolve_target_pos_branches
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π₀ π π' : Path}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {α_l : Option Lifetime}
    {v_f r r' : Value} {vis_l : Bool}
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hread : EnvRead Ω₂ π r)
    (hread' : EnvRead Ω₂ π' r')
    (hret : Env.Dissolved π_b π_l π₀ π)
    (hret' : Env.Dissolved π_b π_l π₀ π') :
    π.pos = π'.pos ∧
      PathElems.branches π.projs = PathElems.branches π'.projs := by
  cases hret with
  | same hsame =>
      subst π
      cases hret' with
      | same hsame' => subst π'; exact ⟨rfl, rfl⟩
      | @moved Q Q' hsource htarget hbranches =>
          rw [hsource] at hread
          exact (Env.dissolve_no_read_at_moved_source
            hdisj hwrite_b hwrite_l hread).elim
  | @moved Q Q' hsource htarget hbranches =>
      cases hret' with
      | same hsame' =>
          rw [hsame', hsource] at hread'
          exact (Env.dissolve_no_read_at_moved_source
            hdisj hwrite_b hwrite_l hread').elim
      | @moved R R' hsource' htarget' hbranches' =>
          have hQR : R = Q := by
            have hp := congrArg Path.projs (hsource'.symm.trans hsource)
            have hp' := List.append_cancel_left (as := π_b.projs) hp
            injection hp'
          subst R
          subst π
          subst π'
          refine ⟨rfl, ?_⟩
          show PathElems.branches (π_l.projs ++ Q') =
            PathElems.branches (π_l.projs ++ R')
          rw [PathElems.branches_append, PathElems.branches_append,
            hbranches, hbranches']

/-- `Env.dissolve_target_pos_branches` with the finer `borrowTrace` bound. -/
private theorem Env.dissolve_target_pos_trace
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π₀ π π' : Path}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {α_l : Option Lifetime}
    {v_f r r' : Value} {vis_l : Bool}
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hread : EnvRead Ω₂ π r)
    (hread' : EnvRead Ω₂ π' r')
    (hret : Env.DissolvedTrace π_b π_l π₀ π)
    (hret' : Env.DissolvedTrace π_b π_l π₀ π') :
    π.pos = π'.pos ∧
      PathElems.borrowTrace π'.projs = PathElems.borrowTrace π.projs := by
  cases hret with
  | same hsame =>
      subst π
      cases hret' with
      | same hsame' => subst π'; exact ⟨rfl, rfl⟩
      | @moved Q Q' hsource htarget htrace =>
          rw [hsource] at hread
          exact (Env.dissolve_no_read_at_moved_source
            hdisj hwrite_b hwrite_l hread).elim
  | @moved Q Q' hsource htarget htrace =>
      cases hret' with
      | same hsame' =>
          rw [hsame', hsource] at hread'
          exact (Env.dissolve_no_read_at_moved_source
            hdisj hwrite_b hwrite_l hread').elim
      | @moved R R' hsource' htarget' htrace' =>
          have hQR : R = Q := by
            have hp := congrArg Path.projs (hsource'.symm.trans hsource)
            have hp' := List.append_cancel_left (as := π_b.projs) hp
            injection hp'
          subst R
          subst π
          subst π'
          refine ⟨rfl, ?_⟩
          show PathElems.borrowTrace (π_l.projs ++ R') =
            PathElems.borrowTrace (π_l.projs ++ Q')
          rw [PathElems.borrowTrace_append, PathElems.borrowTrace_append,
            htrace, htrace']

/-! ## Origins: pulling a read in `Ω₂` back to `Ω` -/

private theorem Env.dissolve_mutLoanOrigin
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c v_f : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    {vis : Bool} {ℓ : LoanId} {γ₀ γ : Lifetime}
    {σ_f : BC.Value} {σs : List BC.Value}
    (hread : EnvRead Ω₂ π
      (.mutLoan vis ℓ γ₀ γ σ_f σs)) :
    ∃ π₀ vis₀ δ δs,
      EnvRead Ω π₀ (.mutLoan vis₀ ℓ γ₀ δ σ_f δs) ∧
      BC.LftLe Γ (some δ) (some γ) ∧
      (∃ Α : BC.LftSet, BC.Subtype D Δ.toBC Γ Α (latestFuture σ_f δs)
        (latestFuture σ_f σs)) ∧
      Env.Dissolved π_b π_l π₀ π := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · exact ⟨π, vis, γ, σs,
      hwrite_b.returnBorrow_mutLoanOrigin hsource,
      .refl rfl, Exists.intro (∅ : BC.LftSet) (BC.SubtypeM.refl rfl),
      .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    obtain ⟨R₀, vis₀, δ, δs, hsource, hbranches,
        hle, hsub⟩ :=
      hlinks.mutLoanOrigins.read hinner
    exact ⟨π_b ++ (.cycle :: R₀), vis₀, δ, δs,
      hborrow.append (.cyclicMutBorrow rfl rfl hsource),
      hle, hsub, .moved rfl hπ
        ((PathElems.branches_givenBack vis_l R).trans
          hbranches.symm)⟩
  · exact (hwriteOld.mutLoan_not_ancestor hS).elim

private theorem Env.dissolve_mutBorrowOrigin
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c v_f : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    {ℓ : LoanId} {γ₀ : Lifetime} {γ : Option Lifetime}
    {σ_p_0 σ_p : BC.Value} {current : Value}
    (hread : EnvRead Ω₂ π
      (.mutBorrow ℓ γ₀ γ σ_p_0 σ_p current)) :
    ∃ π₀ δ₀ δ θ_p sourceCurrent,
      EnvRead Ω π₀
        (.mutBorrow ℓ δ₀ δ σ_p_0 θ_p sourceCurrent) ∧
      Env.Dissolved π_b π_l π₀ π := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · obtain ⟨sourceCurrent, hsource₀⟩ :=
      hwrite_b.returnBorrow_mutBorrowOrigin hsource
    exact ⟨π, γ₀, γ, σ_p, sourceCurrent,
      hsource₀, .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    obtain ⟨R₀, δ₀, δ, θ_p, sourceCurrent,
        hsource, htrace⟩ :=
      hlinks.mutBorrowOrigins.read hinner
    exact ⟨π_b ++ (.cycle :: R₀),
      δ₀, δ, θ_p, sourceCurrent,
      hborrow.append (.cyclicMutBorrow rfl rfl hsource),
      .moved rfl hπ
        ((PathElems.branches_givenBack vis_l R).trans
          (PathElems.branches_eq_of_borrowTrace_eq htrace.symm))⟩
  · obtain ⟨sourceCurrent, holdEq⟩ :=
      hwriteOld.mutBorrow_ancestor hS
    subst old
    obtain ⟨sourceCurrent₀, hsource₀⟩ :=
      hwrite_b.returnBorrow_mutBorrowOrigin hold
    exact ⟨π, γ₀, γ, σ_p, sourceCurrent₀,
      hsource₀, .same rfl⟩

/-- `Env.dissolve_mutBorrowOrigin` with the fixed lifetime and the promise type
    pinned down, which is what `Env.WellFormed.mbToMl` needs. -/
private theorem Env.dissolve_mutBorrowOriginFull {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    {ℓ : LoanId} {γ₀ : Lifetime} {γ : Option Lifetime}
    {σ_p_0 σ_p : BC.Value} {current : Value}
    (hread : EnvRead Ω₂ π
      (.mutBorrow ℓ γ₀ γ σ_p_0 σ_p current)) :
    ∃ π₀ δ₀ δ θ_p sourceCurrent,
      EnvRead Ω π₀
        (.mutBorrow ℓ δ₀ δ σ_p_0 θ_p sourceCurrent) ∧
      δ₀ = γ₀ ∧
      BC.Subtype D Δ.toBC Γ ∅ σ_p θ_p ∧
      Env.Dissolved π_b π_l π₀ π := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · obtain ⟨sourceCurrent, hsource₀⟩ :=
      hwrite_b.returnBorrow_mutBorrowOrigin hsource
    exact ⟨π, γ₀, γ, σ_p, sourceCurrent,
      hsource₀, rfl, .refl rfl, .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    have hsourceUnique : v_c.MutBorrowUnique := by
      intro Q Q' k δ₀ δ'₀ δ δ' θ_p_0 θ'_p_0 θ_p θ'_p
          w w' hread₀ hread₁
      have hpath :=
        hwf.mbUnique
          (hborrow.append
            (.cyclicMutBorrow rfl rfl hread₀))
          (hborrow.append
            (.cyclicMutBorrow rfl rfl hread₁))
      have hp := congrArg Path.projs hpath
      have hp' :=
        List.append_cancel_left (as := π_b.projs) hp
      exact List.cons.inj hp' |>.2
    obtain ⟨R₀, δ₀, δ, θ_p, sourceCurrent,
        hsource, hfixed, hpromise, htrace⟩ :=
      hlinks.mutBorrowOriginFull hsourceUnique hinner
    exact ⟨π_b ++ (.cycle :: R₀),
      δ₀, δ, θ_p, sourceCurrent,
      hborrow.append (.cyclicMutBorrow rfl rfl hsource),
      hfixed, hpromise, .moved rfl hπ
        ((PathElems.branches_givenBack vis_l R).trans
          (PathElems.branches_eq_of_borrowTrace_eq htrace))⟩
  · obtain ⟨sourceCurrent, holdEq⟩ :=
      hwriteOld.mutBorrow_ancestor hS
    subst old
    obtain ⟨sourceCurrent₀, hsource₀⟩ :=
      hwrite_b.returnBorrow_mutBorrowOrigin hold
    exact ⟨π, γ₀, γ, σ_p, sourceCurrent₀,
      hsource₀, rfl, .refl rfl, .same rfl⟩

private theorem Env.dissolve_shrLoanOriginOrFresh
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c v_f : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    {vis : Bool} {ℓ : LoanId} {γ : Option Lifetime} {inner : Value}
    (hread : EnvRead Ω₂ π (.shrLoan vis ℓ γ inner)) :
    (∃ π₀ vis₀ δ sourceInner,
      EnvRead Ω π₀ (.shrLoan vis₀ ℓ δ sourceInner) ∧
      Env.Dissolved π_b π_l π₀ π) ∨
    ℓ ∉ Λ := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · obtain ⟨sourceInner, hsource₀⟩ :=
      hwrite_b.returnBorrow_shrLoanOrigin hsource
    exact Or.inl ⟨π, _, γ, sourceInner, hsource₀, .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    rcases hlinks.sharedLoanOriginsOrFresh.read hinner with
      ⟨R₀, vis₀, δ, sourceInner, hsource, hbranches⟩ | hfresh
    · exact Or.inl ⟨π_b ++ (.cycle :: R₀), vis₀, δ, sourceInner,
        hborrow.append (.cyclicMutBorrow rfl rfl hsource),
        .moved rfl hπ
          ((PathElems.branches_givenBack vis_l R).trans
            hbranches.symm)⟩
    · exact Or.inr hfresh
  · obtain ⟨sourceInner, holdEq⟩ :=
      hwriteOld.shrLoan_ancestor hS
    subst old
    obtain ⟨sourceInner₀, hsource₀⟩ :=
      hwrite_b.returnBorrow_shrLoanOrigin hold
    exact Or.inl ⟨π, _, γ, sourceInner₀, hsource₀, .same rfl⟩

/-- The shared borrows of the environment after a dissolve all come from shared
    borrows of the environment before it: the dissolve creates none. -/
theorem Env.dissolve_shrBorrowOrigin
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c v_f : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    {ℓ : LoanId} {γ₀ : Lifetime}
    {τ₀ : BC.Value} {γ : Option Lifetime} {τ : BC.Value}
    (hread : EnvRead Ω₂ π
      (.shrBorrow ℓ γ₀ τ₀ γ τ)) :
    ∃ π₀ δ σ,
      EnvRead Ω π₀ (.shrBorrow ℓ γ₀ τ₀ δ σ) ∧
      BC.LftLe Γ γ δ ∧
      BC.SharedSubtype D Δ.toBC Γ σ τ ∧
      Env.Dissolved π_b π_l π₀ π := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · exact ⟨π, γ, τ,
      hwrite_b.returnBorrow_shrBorrowOrigin hsource,
      .refl rfl, .refl rfl, .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    obtain ⟨R₀, δ, σ, hsource, hbranches, hle, hsub⟩ :=
      hlinks.sharedBorrowOrigins.read hinner
    exact ⟨π_b ++ (.cycle :: R₀), δ, σ,
      hborrow.append (.cyclicMutBorrow rfl rfl hsource),
      hle, hsub, .moved rfl hπ
        ((PathElems.branches_givenBack vis_l R).trans
          hbranches.symm)⟩
  · exact (hwriteOld.shrBorrow_not_ancestor hS).elim

private theorem Env.dissolve_cyclicMutLoanOrigin
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c v_f : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    {vis : Bool} {ℓ : LoanId} {γ : Option Lifetime}
    {σ_f : BC.Value} {σs : List BC.Value}
    (hread : EnvRead Ω₂ π (.cyclicMutLoan vis ℓ Α_c γ σ_f σs)) :
    ∃ π₀ vis₀ δ δs,
      EnvRead Ω π₀ (.cyclicMutLoan vis₀ ℓ Α_c δ σ_f δs) ∧
      Env.Dissolved π_b π_l π₀ π := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · exact ⟨π, vis, γ, σs,
      hwrite_b.returnBorrow_cyclicMutLoanOrigin hsource, .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    obtain ⟨R₀, vis₀, δ, δs, hsource, hbranches⟩ :=
      hlinks.cyclicLinks.loanOrigin hinner
    exact ⟨π_b ++ (.cycle :: R₀), vis₀, δ, δs,
      hborrow.append (.cyclicMutBorrow rfl rfl hsource),
      .moved rfl hπ
        ((PathElems.branches_givenBack vis_l R).trans
          hbranches.symm)⟩
  · exact (hwriteOld.cyclicMutLoan_not_ancestor hS).elim

private theorem Env.dissolve_cyclicMutBorrowOriginTrace
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c v_f : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    {ℓ : LoanId} {γ : Option Lifetime}
    {σ_p_0 σ_p σ_c_0 σ_c : BC.Value} {w_c : Value}
    (hread : EnvRead Ω₂ π (.cyclicMutBorrow ℓ Α_c γ σ_p_0 σ_p σ_c_0 σ_c w_c)) :
    ∃ π₀ δ θ_p_0 θ_p θ_c_0 θ_c u_c,
      EnvRead Ω π₀ (.cyclicMutBorrow ℓ Α_c δ θ_p_0 θ_p θ_c_0 θ_c u_c) ∧
      Env.DissolvedTrace π_b π_l π₀ π := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · obtain ⟨u_c, hsource₀⟩ :=
      hwrite_b.returnBorrow_cyclicMutBorrowOrigin hsource
    exact ⟨π, γ, σ_p_0, σ_p, σ_c_0, σ_c, u_c, hsource₀, .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    obtain ⟨R₀, δ, θ_p_0, θ_p, θ_c_0, θ_c, hsource, htrace⟩ :=
      hlinks.cyclicLinks.borrowOrigin hinner
    refine ⟨π_b ++ (.cycle :: R₀), δ, θ_p_0, θ_p, θ_c_0, θ_c, w_c,
      hborrow.append (.cyclicMutBorrow rfl rfl hsource),
      .moved rfl hπ ?_⟩
    cases vis_l with
    | true => simpa using htrace.symm
    | false => simpa using htrace.symm
  · obtain ⟨R, u_c, hSeq, holdEq, hinner⟩ :=
      hwriteOld.cyclicMutBorrow_ancestor hS
    subst old
    obtain ⟨u'_c, hsource₀⟩ :=
      hwrite_b.returnBorrow_cyclicMutBorrowOrigin hold
    exact ⟨π, γ, σ_p_0, σ_p, σ_c_0, σ_c, u'_c, hsource₀, .same rfl⟩

private theorem Env.dissolve_cyclicMutBorrowOrigin
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c v_f : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    {ℓ : LoanId} {γ : Option Lifetime}
    {σ_p_0 σ_p σ_c_0 σ_c : BC.Value} {w_c : Value}
    (hread : EnvRead Ω₂ π (.cyclicMutBorrow ℓ Α_c γ σ_p_0 σ_p σ_c_0 σ_c w_c)) :
    ∃ π₀ δ θ_p_0 θ_p θ_c_0 θ_c u_c,
      EnvRead Ω π₀ (.cyclicMutBorrow ℓ Α_c δ θ_p_0 θ_p θ_c_0 θ_c u_c) ∧
      Env.Dissolved π_b π_l π₀ π := by
  obtain ⟨π₀, δ, θ_p_0, θ_p, θ_c_0, θ_c, u_c, hsource, htrace⟩ :=
    Env.dissolve_cyclicMutBorrowOriginTrace hborrow hwrite_b hwrite_l
      hlinks hread
  exact ⟨π₀, δ, θ_p_0, θ_p, θ_c_0, θ_c, u_c, hsource, htrace.toDissolved⟩

/-! ## Targets: pushing a read in `Ω` forward to `Ω₂` -/

private theorem Env.dissolve_mutLoanTarget
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c v_f : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l
      (.cyclicMutLoan vis₀ ℓ₀ Α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    {vis : Bool} {ℓ : LoanId} {γ₀ γ : Lifetime}
    {σ_f : BC.Value} {σs : List BC.Value}
    (hread : EnvRead Ω π (.mutLoan vis ℓ γ₀ γ σ_f σs)) :
    ∃ π' vis' δ δs,
      EnvRead Ω₂ π' (.mutLoan vis' ℓ γ₀ δ σ_f δs) ∧
      BC.LftLe Γ (some γ) (some δ) ∧
      (∃ Α : BC.LftSet, BC.Subtype D Δ.toBC Γ Α (latestFuture σ_f σs)
        (latestFuture σ_f δs)) ∧
      Env.Dissolved π_b π_l π π' := by
  by_cases hprefix : Path.IsPrefix π_b π
  · have hneq : π ≠ π_b := by
      intro heq
      subst π
      have hvalue := EnvRead.det hborrow hread
      simp at hvalue
    obtain ⟨R, hpath, hinner⟩ :=
      hborrow.cyclicMutBorrow_prefix_inner hread hprefix hneq
    obtain ⟨R', vis', δ, δs, htarget, hbranches,
        hle, hsub⟩ :=
      hlinks.mutLoanTargets.read hinner
    exact ⟨π_l ++ (if vis_l then PathElem.loan :: R' else R'),
      vis', δ, δs,
      hwrite_l.read_written.append
        (Read.givenBack_inner_intro htarget),
      hle, hsub, .moved hpath rfl
        ((PathElems.branches_givenBack vis_l R').trans hbranches)⟩
  · have hnotAncestor : ¬ Path.IsPrefix π π_b := by
      intro hp
      have hvalue := (hread.mutLoan_prefix_eq hborrow hp).2
      simp at hvalue
    have hdisjBorrow : Path.Disjoint π_b π :=
      ⟨hprefix, hnotAncestor⟩
    have hread₁ :=
      (EnvWrite.read_disjoint hwrite_b hdisjBorrow).mpr hread
    have hloan₁ :=
      (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
    have hnotLoanPrefix : ¬ Path.IsPrefix π_l π := by
      intro hp
      have hvalue := (hloan₁.cyclicMutLoan_prefix_eq hread₁ hp).2
      simp at hvalue
    have hnotReadPrefix : ¬ Path.IsPrefix π π_l := by
      intro hp
      have hvalue := (hread₁.mutLoan_prefix_eq hloan₁ hp).2
      simp at hvalue
    exact ⟨π, vis, γ, σs,
      (EnvWrite.read_disjoint hwrite_l
        ⟨hnotLoanPrefix, hnotReadPrefix⟩).mpr hread₁,
      .refl rfl, Exists.intro (∅ : BC.LftSet) (BC.SubtypeM.refl rfl),
      .same rfl⟩

private theorem Env.dissolve_mutBorrowTarget
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c v_f : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l
      (.cyclicMutLoan vis₀ ℓ₀ Α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    {ℓ : LoanId} {γ₀ : Lifetime} {γ : Option Lifetime}
    {σ_p_0 σ_p : BC.Value} {current : Value}
    (hread : EnvRead Ω π
      (.mutBorrow ℓ γ₀ γ σ_p_0 σ_p current)) :
    ∃ π' δ σ'_p current',
      EnvRead Ω₂ π'
        (.mutBorrow ℓ γ₀ δ σ_p_0 σ'_p current') ∧
      BC.LftGe Γ γ δ ∧
      BC.Subtype D Δ.toBC Γ ∅ σ'_p σ_p ∧
      Env.Dissolved π_b π_l π π' := by
  by_cases hprefix : Path.IsPrefix π_b π
  · have hneq : π ≠ π_b := by
      intro heq
      subst π
      have hvalue := EnvRead.det hborrow hread
      simp at hvalue
    obtain ⟨R, hpath, hinner⟩ :=
      hborrow.cyclicMutBorrow_prefix_inner hread hprefix hneq
    obtain ⟨R', δ, σ'_p, current',
        htarget, htrace, hle, hpromise, hsteps⟩ :=
      hlinks.mutBorrowTargets.read hinner
    exact ⟨π_l ++ (if vis_l then PathElem.loan :: R' else R'),
      δ, σ'_p, current',
      hwrite_l.read_written.append
        (Read.givenBack_inner_intro htarget),
      hle, hpromise,
      .moved hpath rfl
        ((PathElems.branches_givenBack vis_l R').trans
          (PathElems.branches_eq_of_borrowTrace_eq htrace))⟩
  · obtain ⟨sourceCurrent, hborrow₁⟩ :=
      hwrite_b.mutBorrowTarget_outside hread hprefix
    have hnotLoanPrefix : ¬ Path.IsPrefix π_l π := by
      intro hp
      have hloan₁ :=
        (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
      have hvalue := (hloan₁.cyclicMutLoan_prefix_eq hborrow₁ hp).2
      simp at hvalue
    obtain ⟨targetCurrent, hborrow₂⟩ :=
      hwrite_l.mutBorrowTarget_outside
        hborrow₁ hnotLoanPrefix
    exact ⟨π, γ, σ_p, targetCurrent, hborrow₂,
      .refl rfl, .refl rfl, .same rfl⟩

/-- A cyclic mutable loan *other than the dissolved one* survives a dissolve.
    Unlike the give-back's cyclic transport, this one needs `hnotOuter`: the
    loan at `π_l` is exactly the one the dissolve destroys. -/
private theorem Env.dissolve_cyclicMutLoanTarget
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c v_f : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l
      (.cyclicMutLoan vis₀ ℓ₀ Α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    {vis : Bool} {ℓ : LoanId} {γ : Option Lifetime}
    {σ_f : BC.Value} {σs : List BC.Value}
    (hread : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c γ σ_f σs))
    (hnotOuter : π ≠ π_l) :
    ∃ π' vis' δ δs,
      EnvRead Ω₂ π' (.cyclicMutLoan vis' ℓ Α_c δ σ_f δs) ∧
      Env.Dissolved π_b π_l π π' := by
  by_cases hprefix : Path.IsPrefix π_b π
  · have hneq : π ≠ π_b := by
      intro heq
      subst π
      have hvalue := EnvRead.det hborrow hread
      simp at hvalue
    obtain ⟨R, hpath, hinner⟩ :=
      hborrow.cyclicMutBorrow_prefix_inner hread hprefix hneq
    obtain ⟨R', vis', δ, δs, htarget, hbranches⟩ :=
      hlinks.cyclicLinks.loanTarget hinner
    exact ⟨π_l ++ (if vis_l then PathElem.loan :: R' else R'),
      vis', δ, δs,
      hwrite_l.read_written.append
        (Read.givenBack_inner_intro htarget),
      .moved hpath rfl
        ((PathElems.branches_givenBack vis_l R').trans hbranches)⟩
  · have hnotAncestor : ¬ Path.IsPrefix π π_b := by
      intro hp
      have hvalue := (hread.cyclicMutLoan_prefix_eq hborrow hp).2
      simp at hvalue
    have hdisjBorrow : Path.Disjoint π_b π :=
      ⟨hprefix, hnotAncestor⟩
    have hread₁ :=
      (EnvWrite.read_disjoint hwrite_b hdisjBorrow).mpr hread
    have hloan₁ :=
      (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
    have hnotLoanPrefix : ¬ Path.IsPrefix π_l π := by
      intro hp
      exact hnotOuter (hloan₁.cyclicMutLoan_prefix_eq hread₁ hp).1
    have hnotReadPrefix : ¬ Path.IsPrefix π π_l := by
      intro hp
      exact hnotOuter (hread₁.cyclicMutLoan_prefix_eq hloan₁ hp).1.symm
    exact ⟨π, vis, γ, σs,
      (EnvWrite.read_disjoint hwrite_l
        ⟨hnotLoanPrefix, hnotReadPrefix⟩).mpr hread₁,
      .same rfl⟩

/-- A cyclic mutable borrow *other than the dissolved one* survives a dissolve,
    with its identifier fixed and its retained value's BC image still subtyping
    the old one. -/
private theorem Env.dissolve_cyclicMutBorrowTarget {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c v_f : Value}
    (hD : D.WellFormed)
    {Γw Γw₁ : BC.LftCtx}
    (hbindingsWf :
      ∀ x ∈ Ω.bindings, x.2.WellFormed D Δ Γw ∅ allowDead)
    (hbindingsWf₁ :
      ∀ x ∈ Ω₁.bindings, x.2.WellFormed D Δ Γw₁ ∅ allowDead)
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l
      (.cyclicMutLoan vis₀ ℓ₀ Α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    (hdata_b :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).toBC
        (Value.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c).toBC)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hdata_l :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
        (if vis_l then Value.fakeMutLoan α_l v_f else v_f).toBC
        (Value.cyclicMutLoan vis₀ ℓ₀ Α₀ α_l τ_f τs).toBC)
    (hlinks : SequenceLinks D Δ (Γ.killSet Alpha) Λ v_c v_f)
    {ℓ : LoanId} {γ : Option Lifetime}
    {σ_p_0 σ_p σ_c_0 σ_c : BC.Value} {w_c : Value}
    (hread : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c γ σ_p_0 σ_p σ_c_0 σ_c w_c))
    (hnotOuter : π ≠ π_b) :
    ∃ π' δ θ_p_0 θ_p θ_c_0 θ_c w'_c,
      EnvRead Ω₂ π' (.cyclicMutBorrow ℓ Α_c δ θ_p_0 θ_p θ_c_0 θ_c w'_c) ∧
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ w'_c.toBC w_c.toBC ∧
      Env.Dissolved π_b π_l π π' := by
  by_cases hprefix : Path.IsPrefix π_b π
  · obtain ⟨R, hpath, hinner⟩ :=
      hborrow.cyclicMutBorrow_prefix_inner hread hprefix hnotOuter
    obtain ⟨R', δ, θ_p_0, θ_p, θ_c_0, θ_c, htarget, htrace⟩ :=
      hlinks.cyclicLinks.borrowTarget hinner
    exact ⟨π_l ++ (if vis_l then PathElem.loan :: R' else R'),
      δ, θ_p_0, θ_p, θ_c_0, θ_c, w_c,
      hwrite_l.read_written.append
        (Read.givenBack_inner_intro htarget),
      .refl rfl,
      .moved hpath rfl
        ((PathElems.branches_givenBack vis_l R').trans
          (PathElems.branches_eq_of_borrowTrace_eq htrace))⟩
  · obtain ⟨w₁_c, hread₁, hsub₁⟩ :=
      hwrite_b.cyclicMutBorrowTarget_subtype hD hbindingsWf
        hborrow hdata_b hread hprefix
    have hloan₁ :=
      (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
    have hnotLoanPrefix : ¬ Path.IsPrefix π_l π := by
      intro hp
      have hvalue := (hloan₁.cyclicMutLoan_prefix_eq hread₁ hp).2
      simp at hvalue
    obtain ⟨w₂_c, hread₂, hsub₂⟩ :=
      hwrite_l.cyclicMutBorrowTarget_subtype hD hbindingsWf₁
        hloan₁ hdata_l hread₁ hnotLoanPrefix
    exact ⟨π, γ, σ_p_0, σ_p, σ_c_0, σ_c, w₂_c, hread₂,
      BC.Subtype.trans hsub₂ hsub₁, .same rfl⟩

/-! ## The dissolved identifier does not survive

These are the dissolve's counterparts of `Env.giveBack_no_outer_mutLoan` and
`Env.giveBack_no_outer_mutBorrow`. The give-back needs them for the *ordinary*
pair; the dissolve needs them for the *cyclic* one. -/

theorem Env.dissolve_no_outer_cyclicMutLoan {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l
      (.cyclicMutLoan vis₀ ℓ₀ Α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    {vis : Bool} {γ : Option Lifetime}
    {σ_f : BC.Value} {σs : List BC.Value}
    (hread : EnvRead Ω₂ π (.cyclicMutLoan vis ℓ₀ Α_c γ σ_f σs)) :
    False := by
  obtain ⟨π₀, vis₁, δ, δs, hsource, hreturned⟩ :=
    Env.dissolve_cyclicMutLoanOrigin hborrow hwrite_b hwrite_l hlinks hread
  have hsourcePath : π₀ = π_l := hwf.cmlUnique hloan hsource
  cases hreturned with
  | same htargetEq =>
      subst π
      subst π₀
      cases vis_l with
      | true =>
          /- `toBC`'s visible-ML case: the value restored is a fake mutable loan,
             which is not a cyclic mutable loan. -/
          have hinside :
              Read (Value.fakeMutLoan α_l v_f) []
                (.cyclicMutLoan vis ℓ₀ Α_c γ σ_f σs) :=
            (hwrite_l.read_append (π' := [])).mp (by simpa using hread)
          have heq := Read.det hinside (.base rfl rfl)
          simp at heq
      | false =>
          /- The bare restored value is written back and may itself be a cyclic
             mutable loan, but then its id comes from a cyclic mutable loan
             inside the dissolved borrow, whose path is disjoint from the
             loan's. -/
          have hinside :
              Read v_f [] (.cyclicMutLoan vis ℓ₀ Α_c γ σ_f σs) :=
            (hwrite_l.read_append (π' := [])).mp (by simpa using hread)
          obtain ⟨R₀, _, _, _, hsource₀, _⟩ :=
            hlinks.cyclicLinks.loanOrigin hinside
          have hpath := hwf.cmlUnique hloan
            (hborrow.append (.cyclicMutBorrow rfl rfl hsource₀))
          apply hdisj.2
          rw [← hpath]
          exact ⟨rfl, ⟨.cycle :: R₀, rfl⟩⟩
  | @moved Q Q' hsourceEq htargetEq hbranches =>
      rw [hsourcePath] at hsourceEq
      apply hdisj.2
      rw [hsourceEq]
      exact ⟨rfl, ⟨.cycle :: Q, rfl⟩⟩

theorem Env.dissolve_no_outer_cyclicMutBorrow {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    {γ : Option Lifetime} {σ_p_0 σ_p σ_c_0 σ_c : BC.Value} {w_c : Value}
    (hread : EnvRead Ω₂ π (.cyclicMutBorrow ℓ₀ Α_c γ σ_p_0 σ_p σ_c_0 σ_c w_c)) :
    False := by
  obtain ⟨π₀, δ, θ_p_0, θ_p, θ_c_0, θ_c, u_c, hsource, hreturned⟩ :=
    Env.dissolve_cyclicMutBorrowOrigin hborrow hwrite_b hwrite_l hlinks hread
  have hsourcePath : π₀ = π_b := hwf.cmbUnique hborrow hsource
  cases hreturned with
  | same htargetEq =>
      subst π
      subst π₀
      have hread₁ : EnvRead Ω₁ π_b
          (.cyclicMutBorrow ℓ₀ Α_c γ σ_p_0 σ_p σ_c_0 σ_c w_c) :=
        (EnvWrite.read_disjoint hwrite_l hdisj).mp hread
      have hinside :
          Read (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) []
            (.cyclicMutBorrow ℓ₀ Α_c γ σ_p_0 σ_p σ_c_0 σ_c w_c) :=
        (hwrite_b.read_append (π' := [])).mp (by simpa using hread₁)
      have heq := Read.det hinside (.base rfl rfl)
      simp at heq
  | @moved Q Q' hsourceEq htargetEq hbranches =>
      rw [hsourcePath] at hsourceEq
      have hp := congrArg Path.projs hsourceEq
      simp at hp

/-! ## The per-kind UNICITY fields across a dissolve -/

private theorem Env.dissolve_mlUnique {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f) :
    ∀ {π π' : Path} {vis vis' : Bool} {ℓ : LoanId}
      {γ₀ γ γ'₀ γ' : Lifetime}
      {σ_f σ'_f : BC.Value} {σs σs' : List BC.Value},
      EnvRead Ω₂ π (.mutLoan vis ℓ γ₀ γ σ_f σs) →
      EnvRead Ω₂ π' (.mutLoan vis' ℓ γ'₀ γ' σ'_f σs') →
      π' = π := by
  intro π π' vis vis' ℓ γ₀ γ γ'₀ γ' σ_f σ'_f σs σs'
    hread hread'
  obtain ⟨sourcePath, vis₁, δ, δs, hsource, hle, hsub, hret⟩ :=
    Env.dissolve_mutLoanOrigin hborrow hwrite_b hwrite_l hlinks hread
  obtain ⟨sourcePath', vis₂, δ', δs', hsource', hle', hsub', hret'⟩ :=
    Env.dissolve_mutLoanOrigin hborrow hwrite_b hwrite_l hlinks hread'
  have hsourceEq : sourcePath' = sourcePath :=
    hwf.mlUnique hsource hsource'
  cases hret with
  | same htargetEq =>
      subst π
      cases hret' with
      | same htargetEq' =>
          subst π'
          exact hsourceEq
      | @moved Q Q' hsourceMoved htargetMoved hbranches =>
          have hsourcePathMoved :
              sourcePath = π_b ++ (.cycle :: Q) :=
            hsourceEq.symm.trans hsourceMoved
          rw [hsourcePathMoved] at hread
          exact (Env.dissolve_no_read_at_moved_source
            hdisj hwrite_b hwrite_l hread).elim
  | @moved Q Q' hsourceMoved htargetMoved hbranches =>
      cases hret' with
      | same htargetEq' =>
          have htargetPathMoved :
              π' = π_b ++ (.cycle :: Q) :=
            htargetEq'.trans
              (hsourceEq.trans hsourceMoved)
          rw [htargetPathMoved] at hread'
          exact (Env.dissolve_no_read_at_moved_source
            hdisj hwrite_b hwrite_l hread').elim
      | @moved R R' hsourceMoved' htargetMoved' hbranches' =>
          have hsourcePathEq :
              π_b ++ (.cycle :: R) =
                π_b ++ (.cycle :: Q) :=
            hsourceMoved'.symm.trans
                (hsourceEq.trans hsourceMoved)
          subst sourcePath'
          have hsourceQ : R = Q := by
            have hp := congrArg Path.projs hsourcePathEq
            have hp' :=
              List.append_cancel_left (as := π_b.projs) hp
            injection hp'
          subst R
          subst sourcePath
          subst π
          subst π'
          have htargetBranches :
              PathElems.branches R' =
                PathElems.branches Q' :=
            hbranches'.trans hbranches.symm
          exact EnvRead.mutLoan_paths_eq_of_branches
            hread hread' rfl (by
              show PathElems.branches (π_l.projs ++ Q') =
                PathElems.branches (π_l.projs ++ R')
              rw [PathElems.branches_append,
                PathElems.branches_append, htargetBranches])

private theorem Env.dissolve_cmlUnique {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f) :
    ∀ {π π' : Path} {vis vis' : Bool} {ℓ : LoanId} {Α_c Α'_c : BC.LftSet}
      {γ γ' : Option Lifetime} {σ_f σ'_f : BC.Value}
      {σs σs' : List BC.Value},
      EnvRead Ω₂ π (.cyclicMutLoan vis ℓ Α_c γ σ_f σs) →
      EnvRead Ω₂ π' (.cyclicMutLoan vis' ℓ Α'_c γ' σ'_f σs') →
      π' = π := by
  intro π π' vis vis' ℓ Α_c Α'_c γ γ' σ_f σ'_f σs σs' hread hread'
  obtain ⟨π₀, vis₀, δ, δs, hsource, hret⟩ :=
    Env.dissolve_cyclicMutLoanOrigin hborrow hwrite_b hwrite_l hlinks hread
  obtain ⟨π₀', vis₀', δ', δs', hsource', hret'⟩ :=
    Env.dissolve_cyclicMutLoanOrigin hborrow hwrite_b hwrite_l hlinks hread'
  have hsourceEq : π₀' = π₀ := hwf.cmlUnique hsource hsource'
  subst hsourceEq
  obtain ⟨hpos, hbranches⟩ :=
    Env.dissolve_target_pos_branches hdisj hwrite_b hwrite_l
      hread hread' hret hret'
  exact EnvRead.cyclicMutLoan_paths_eq_of_branches hread hread' hpos hbranches

private theorem Env.dissolve_cmbUnique {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f) :
    ∀ {π π' : Path} {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {γ γ' : Option Lifetime}
      {σ_p_0 σ_p σ_c_0 σ_c σ'_p_0 σ'_p σ'_c_0 σ'_c : BC.Value} {w_c w'_c : Value},
      EnvRead Ω₂ π (.cyclicMutBorrow ℓ Α_c γ σ_p_0 σ_p σ_c_0 σ_c w_c) →
      EnvRead Ω₂ π' (.cyclicMutBorrow ℓ Α'_c γ' σ'_p_0 σ'_p σ'_c_0 σ'_c w'_c) →
      π' = π := by
  intro π π' ℓ Α_c Α'_c γ γ' σ_p_0 σ_p σ_c_0 σ_c σ'_p_0 σ'_p σ'_c_0 σ'_c w_c w'_c hread hread'
  obtain ⟨π₀, δ, _, θ_p, _, θ_c, u_c, hsource, hret⟩ :=
    Env.dissolve_cyclicMutBorrowOriginTrace hborrow hwrite_b hwrite_l
      hlinks hread
  obtain ⟨π₀', δ', _, θ'_p, _, θ'_c, u'_c, hsource', hret'⟩ :=
    Env.dissolve_cyclicMutBorrowOriginTrace hborrow hwrite_b hwrite_l
      hlinks hread'
  have hsourceEq : π₀' = π₀ := hwf.cmbUnique hsource hsource'
  subst hsourceEq
  obtain ⟨hpos, htrace⟩ :=
    Env.dissolve_target_pos_trace hdisj hwrite_b hwrite_l
      hread hread' hret hret'
  exact EnvRead.cyclicMutBorrow_paths_eq_of_trace hread hread' hpos htrace

private theorem Env.dissolve_mbUnique {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f) :
    ∀ {π π' : Path} {ℓ : LoanId}
      {γ₀ γ'₀ : Lifetime} {γ γ' : Option Lifetime}
      {σ_p_0 σ_p σ'_p_0 σ'_p : BC.Value} {current current' : Value},
      EnvRead Ω₂ π (.mutBorrow ℓ γ₀ γ σ_p_0 σ_p current) →
      EnvRead Ω₂ π' (.mutBorrow ℓ γ'₀ γ' σ'_p_0 σ'_p current') →
      π' = π := by
  intro π π' ℓ γ₀ γ'₀ γ γ' σ_p_0 σ'_p_0 σ_p σ'_p current current'
    hread hread'
  obtain ⟨sourcePath, δ₀, δ, θ_p, sourceCurrent,
      hsource, hfixed, hpromise, hret⟩ :=
    Env.dissolve_mutBorrowOriginFull hwf hborrow
      hwrite_b hwrite_l hlinks hread
  obtain ⟨sourcePath', δ'₀, δ', θ'_p, sourceCurrent',
      hsource', hfixed', hpromise', hret'⟩ :=
    Env.dissolve_mutBorrowOriginFull hwf hborrow
      hwrite_b hwrite_l hlinks hread'
  have hsourceEq : sourcePath' = sourcePath :=
    hwf.mbUnique hsource hsource'
  cases hret with
  | same htargetEq =>
      subst π
      cases hret' with
      | same htargetEq' =>
          subst π'
          exact hsourceEq
      | @moved Q Q' hsourceMoved htargetMoved hbranches =>
          have hsourcePathMoved :
              sourcePath = π_b ++ (.cycle :: Q) :=
            hsourceEq.symm.trans hsourceMoved
          rw [hsourcePathMoved] at hread
          exact (Env.dissolve_no_read_at_moved_source
            hdisj hwrite_b hwrite_l hread).elim
  | @moved Q Q' hsourceMoved htargetMoved hbranches =>
      cases hret' with
      | same htargetEq' =>
          have htargetPathMoved :
              π' = π_b ++ (.cycle :: Q) :=
            htargetEq'.trans
              (hsourceEq.trans hsourceMoved)
          rw [htargetPathMoved] at hread'
          exact (Env.dissolve_no_read_at_moved_source
            hdisj hwrite_b hwrite_l hread').elim
      | @moved R R' hsourceMoved' htargetMoved' hbranches' =>
          have hsourcePathEq :
              π_b ++ (.cycle :: R) =
                π_b ++ (.cycle :: Q) :=
            hsourceMoved'.symm.trans
              (hsourceEq.trans hsourceMoved)
          subst sourcePath'
          have hsourceQ : R = Q := by
            have hp := congrArg Path.projs hsourcePathEq
            have hp' :=
              List.append_cancel_left (as := π_b.projs) hp
            injection hp'
          subst R
          subst sourcePath
          subst π
          subst π'
          have hsourceUnique : v_c.MutBorrowUnique := by
            intro S S' k ε₀ ε'₀ ε ε' ρ_p_0 ρ'_p_0 ρ_p ρ'_p
                w w' hread₀ hread₁
            have hpath :=
              hwf.mbUnique
                (hborrow.append
                  (.cyclicMutBorrow rfl rfl hread₀))
                (hborrow.append
                  (.cyclicMutBorrow rfl rfl hread₁))
            have hp := congrArg Path.projs hpath
            have hp' :=
              List.append_cancel_left (as := π_b.projs) hp
            exact List.cons.inj hp' |>.2
          have htargetUnique : v_f.MutBorrowUnique := by
            intro S S' k ε₀ ε'₀ ε ε' ρ_p_0 ρ'_p_0 ρ_p ρ'_p
                w w' hread₀ hread₁
            obtain ⟨S₀, ζ₀, ζ, κ_p, u, hsource₀, htrace₀⟩ :=
              hlinks.mutBorrowOrigins.read hread₀
            obtain ⟨S₁, ζ'₀, ζ', κ'_p, u', hsource₁, htrace₁⟩ :=
              hlinks.mutBorrowOrigins.read hread₁
            have hsourceLocalEq :=
              hsourceUnique hsource₀ hsource₁
            have htraceEq :
                PathElems.borrowTrace S' =
                  PathElems.borrowTrace S :=
              htrace₁.symm.trans
                ((congrArg PathElems.borrowTrace hsourceLocalEq).trans
                  htrace₀)
            have hbranchEq :=
              PathElems.branches_eq_of_borrowTrace_eq htraceEq
            have hcomparable :=
              hread₀.comparable_of_branches_comparable hread₁
                (Or.inl (by rw [hbranchEq]))
            exact Read.mutBorrow_paths_eq_of_comparable_trace
              hread₀ hread₁ hcomparable htraceEq
          obtain ⟨Q₀, rfl, htargetLocal⟩ :=
            hwrite_l.read_written.givenBack_inner_read hread (by simp)
          obtain ⟨R₀, rfl, htargetLocal'⟩ :=
            hwrite_l.read_written.givenBack_inner_read hread' (by simp)
          have hlocalEq := htargetUnique htargetLocal htargetLocal'
          exact congrArg
            (fun S => π_l ++
              (if vis_l then PathElem.loan :: S else S)) hlocalEq

private theorem Env.dissolve_slUnique {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hΛ : Ω.loanSet ⊆ Λ)
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    (htargetUnique : v_f.SharedLoanUnique) :
    ∀ {π π' : Path} {vis vis' : Bool} {ℓ : LoanId}
      {γ γ' : Option Lifetime} {inner inner' : Value},
      EnvRead Ω₂ π (.shrLoan vis ℓ γ inner) →
      EnvRead Ω₂ π' (.shrLoan vis' ℓ γ' inner') →
      π' = π := by
  intro π π' vis vis' ℓ γ γ' inner inner' hread hread'
  have hfreshInner : ∀ {ρ : Path} {visρ : Bool} {δ : Option Lifetime}
      {v : Value},
      EnvRead Ω₂ ρ (.shrLoan visρ ℓ δ v) →
      ℓ ∉ Λ →
      ∃ Q, ρ = π_l ++ (if vis_l then PathElem.loan :: Q else Q) ∧
        Read v_f Q (.shrLoan visρ ℓ δ v) := by
    intro ρ visρ δ v htarget hfresh
    rcases hwrite_l.read_cases htarget with
      ⟨hdisjTarget, hsource⟩ |
      ⟨S, hρ, hnew⟩ |
      ⟨S, hρ, hS, old, hold, hwriteOld⟩
    · obtain ⟨sourceInner, hsource₀⟩ :=
        hwrite_b.returnBorrow_shrLoanOrigin hsource
      exact (hfresh (hΛ
        (hsource₀.loanSet_subset
          (by simp [Value.loanSet, Value.loans])))).elim
    · obtain ⟨R, rfl, hinner⟩ :=
        hnew.givenBack_inner_return (by simp)
      exact ⟨R, hρ, hinner⟩
    · obtain ⟨sourceInner, holdEq⟩ :=
        hwriteOld.shrLoan_ancestor hS
      subst old
      obtain ⟨sourceInner₀, hsource₀⟩ :=
        hwrite_b.returnBorrow_shrLoanOrigin hold
      exact (hfresh (hΛ
        (hsource₀.loanSet_subset
          (by simp [Value.loanSet, Value.loans])))).elim
  rcases Env.dissolve_shrLoanOriginOrFresh hborrow
      hwrite_b hwrite_l hlinks hread with
    ⟨sourcePath, vis₀, δ, sourceInner, hsource, hret⟩ | hfresh
  · rcases Env.dissolve_shrLoanOriginOrFresh hborrow
        hwrite_b hwrite_l hlinks hread' with
      ⟨sourcePath', vis₀', δ', sourceInner', hsource', hret'⟩ | hfresh'
    · have hsourceEq := hwf.slUnique hsource hsource'
      cases hret with
      | same htargetEq =>
          subst π
          cases hret' with
          | same htargetEq' =>
              subst π'
              exact hsourceEq
          | @moved Q Q' hsourceMoved htargetMoved hbranches =>
              have hsourcePathMoved :
                  sourcePath = π_b ++ (.cycle :: Q) :=
                hsourceEq.symm.trans hsourceMoved
              rw [hsourcePathMoved] at hread
              exact (Env.dissolve_no_read_at_moved_source
                hdisj hwrite_b hwrite_l hread).elim
      | @moved Q Q' hsourceMoved htargetMoved hbranches =>
          cases hret' with
          | same htargetEq' =>
              have htargetPathMoved :
                  π' = π_b ++ (.cycle :: Q) :=
                htargetEq'.trans
                  (hsourceEq.trans hsourceMoved)
              rw [htargetPathMoved] at hread'
              exact (Env.dissolve_no_read_at_moved_source
                hdisj hwrite_b hwrite_l hread').elim
          | @moved R R' hsourceMoved' htargetMoved' hbranches' =>
              rw [htargetMoved] at hread
              rw [htargetMoved'] at hread'
              obtain ⟨Q₀, rfl, hinner⟩ :=
                hwrite_l.read_written.givenBack_inner_read hread (by simp)
              obtain ⟨R₀, rfl, hinner'⟩ :=
                hwrite_l.read_written.givenBack_inner_read hread' (by simp)
              have hlocalEq := htargetUnique hinner hinner'
              exact htargetMoved'.trans
                ((congrArg
                  (fun S => π_l ++
                    (if vis_l then PathElem.loan :: S else S))
                  hlocalEq).trans htargetMoved.symm)
    · exact (hfresh' (hΛ
        (hsource.loanSet_subset
          (by simp [Value.loanSet, Value.loans])))).elim
  · rcases Env.dissolve_shrLoanOriginOrFresh hborrow
        hwrite_b hwrite_l hlinks hread' with
      ⟨sourcePath', vis₀', δ', sourceInner', hsource', hret'⟩ | hfresh'
    · exact (hfresh (hΛ
        (hsource'.loanSet_subset
          (by simp [Value.loanSet, Value.loans])))).elim
    · obtain ⟨Q, hpath, hinner⟩ :=
        hfreshInner hread hfresh
      obtain ⟨Q', hpath', hinner'⟩ :=
        hfreshInner hread' hfresh'
      have hlocalEq := htargetUnique hinner hinner'
      rw [hpath, hpath', hlocalEq]

/-! ## The merged UNICITY fields across a dissolve

Unlike the give-back's, these are written out constructor pair by constructor
pair rather than with a `<;> first | …` broadcast, per the repository's
explicit-cases rule. The cross-kind pairs are contradictory because both reads
pull back to the *same* path in `Ω`, where a value has one constructor. -/

private theorem Value.nonreserved_loan_cases {v : Value} {ℓ : LoanId}
    (hid : v.loanId = some ℓ) (hn : v.reservedDescriptor = none) :
    (∃ vis a₀ a f ts, v = .mutLoan vis ℓ a₀ a f ts) ∨
    (∃ vis A a f ts, v = .cyclicMutLoan vis ℓ A a f ts) ∨
    (∃ vis a w, v = .shrLoan vis ℓ a w) := by
  rcases Value.loanId_eq_some_iff.mp hid with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · obtain ⟨res, a₀, a, p, c, vis, b₀, b, f, ts, rfl⟩ := h
    cases hn
  · obtain ⟨vis, A, b₀, b, f, ts, c, rfl⟩ := h
    cases hn

/-- A pinned mutable borrow after a dissolve comes from a pinned mutable borrow before it, with
    the same identifier and initial view. -/
private theorem Env.dissolve_pinnedOriginTrace
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c v_f : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    {ℓ : LoanId} {γ₀ : Lifetime} {β_c : Option Lifetime}
    {σ_p_0 σ_p σ_c : BC.Value} {w_c : Value}
    (hread : EnvRead Ω₂ π (.pinnedMutBorrow ℓ γ₀ β_c σ_p_0 σ_p σ_c w_c)) :
    ∃ π₀ δ₀ β'_c θ_p θ_c u_c,
      EnvRead Ω π₀ (.pinnedMutBorrow ℓ δ₀ β'_c σ_p_0 θ_p θ_c u_c) ∧
      Env.DissolvedTrace π_b π_l π₀ π := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · obtain ⟨u_c, hsource₀⟩ :=
      hwrite_b.returnBorrow_pinnedMutBorrowOrigin hsource
    exact ⟨π, γ₀, _, σ_p, σ_c, u_c, hsource₀, .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    obtain ⟨R₀, δ₀, δ_c, θ_p, θ_c, u_c, hsource, htrace⟩ :=
      hlinks.pinnedMutBorrowOrigins.read hinner
    refine ⟨π_b ++ (.cycle :: R₀), δ₀, δ_c, θ_p, θ_c, u_c,
      hborrow.append (.cyclicMutBorrow rfl rfl hsource),
      .moved rfl hπ ?_⟩
    cases vis_l with
    | true => simpa using htrace.symm
    | false => simpa using htrace.symm
  · obtain ⟨u_c, holdEq⟩ := hwriteOld.pinnedMutBorrow_ancestor hS
    subst old
    obtain ⟨u'_c, hsource₀⟩ :=
      hwrite_b.returnBorrow_pinnedMutBorrowOrigin hold
    exact ⟨π, γ₀, _, σ_p, σ_c, u'_c, hsource₀, .same rfl⟩

/-- Pinned mutable borrows stay unique across a dissolve. -/
private theorem Env.dissolve_pinnedUnique {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    {ρ ρ' : Path} {ℓ : LoanId} {α₀ α₀' : Lifetime} {β_c β'_c : Option Lifetime}
    {σ_p_0 σ_p σ_c σ'_p_0 σ'_p σ'_c : BC.Value}
    {w w' : Value}
    (hread : EnvRead Ω₂ ρ (.pinnedMutBorrow ℓ α₀ β_c σ_p_0 σ_p σ_c w))
    (hread' : EnvRead Ω₂ ρ' (.pinnedMutBorrow ℓ α₀' β'_c σ'_p_0 σ'_p σ'_c w')) : ρ' = ρ := by
  obtain ⟨π₀, δ₀, _, θ_p, θ_c, u_c, hsource, hret⟩ :=
    Env.dissolve_pinnedOriginTrace hborrow hwrite_b hwrite_l hlinks hread
  obtain ⟨π₀', δ'₀, _, θ'_p, θ'_c, u'_c, hsource', hret'⟩ :=
    Env.dissolve_pinnedOriginTrace hborrow hwrite_b hwrite_l hlinks hread'
  have hsourceEq : π₀' = π₀ := hwf.borrowUnique hsource hsource' rfl rfl
  subst hsourceEq
  obtain ⟨hpos, htrace⟩ :=
    Env.dissolve_target_pos_trace hdisj hwrite_b hwrite_l hread hread' hret hret'
  exact EnvRead.pinnedMutBorrow_paths_eq_of_trace hread hread' hpos htrace

/-- A pinned mutable borrow survives a dissolve, with a smaller promised view. -/
private theorem Env.dissolve_pinnedTarget
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c v_f : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l
      (.cyclicMutLoan vis₀ ℓ₀ Α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    {ℓ : LoanId} {γ₀ : Lifetime} {β_c : Option Lifetime}
    {σ_p_0 σ_p σ_c : BC.Value} {current : Value}
    (hread : EnvRead Ω π (.pinnedMutBorrow ℓ γ₀ β_c σ_p_0 σ_p σ_c current)) :
    ∃ π' β'_c σ'_p σ'_c current',
      EnvRead Ω₂ π' (.pinnedMutBorrow ℓ γ₀ β'_c σ_p_0 σ'_p σ'_c current') ∧
      BC.Subtype D Δ.toBC Γ ∅ σ'_p σ_p := by
  by_cases hprefix : Path.IsPrefix π_b π
  · have hneq : π ≠ π_b := by
      intro heq
      subst π
      have hvalue := EnvRead.det hborrow hread
      simp at hvalue
    obtain ⟨R, hpath, hinner⟩ :=
      hborrow.cyclicMutBorrow_prefix_inner hread hprefix hneq
    obtain ⟨R', β'_c, σ'_p, σ'_c, current', htarget, _, hpromise⟩ :=
      hlinks.pinnedMutBorrowTargets.read hinner
    exact ⟨π_l ++ (if vis_l then PathElem.loan :: R' else R'),
      β'_c, σ'_p, σ'_c, current',
      hwrite_l.read_written.append
        (Read.givenBack_inner_intro htarget),
      hpromise⟩
  · obtain ⟨sourceCurrent, hborrow₁⟩ :=
      hwrite_b.pinnedMutBorrowTarget_outside hread hprefix
    have hnotLoanPrefix : ¬ Path.IsPrefix π_l π := by
      intro hp
      have hloan₁ :=
        (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
      have hvalue := (hloan₁.cyclicMutLoan_prefix_eq hborrow₁ hp).2
      simp at hvalue
    obtain ⟨targetCurrent, hborrow₂⟩ :=
      hwrite_l.pinnedMutBorrowTarget_outside
        hborrow₁ hnotLoanPrefix
    exact ⟨π, β_c, σ_p, σ_c, targetCurrent, hborrow₂, .refl rfl⟩

private theorem Value.nonreserved_borrow_cases {v : Value} {ℓ : LoanId}
    (hid : v.mutBorrowId = some ℓ) (hn : v.reservedDescriptor = none) :
    (∃ a₀ a p₀ p w, v = .mutBorrow ℓ a₀ a p₀ p w) ∨
    (∃ A a p₀ p c₀ c w, v = .cyclicMutBorrow ℓ A a p₀ p c₀ c w) ∨
    (∃ a₀ β_c p₀ p c w, v = .pinnedMutBorrow ℓ a₀ β_c p₀ p c w) := by
  rcases Value.mutBorrowId_eq_some_iff.mp hid with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · obtain ⟨res_b, a₀, a, p, ts, b₀, b, f₀, f, rfl⟩ := h
    cases hn
  · obtain ⟨A, b₀, b, f₀, f, p, ts, rfl⟩ := h
    cases hn
  · exact .inr (.inr h)

private theorem Env.dissolve_reservedLoan_compare {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π π' : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value}
    {v_c v_f v v' : Value} {d : ReservedDescriptor}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) (hΛ : Ω.loanSet ⊆ Λ)
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hwb : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwl : EnvWrite Ω₁ π_l (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    (hr : EnvRead Ω₂ π v) (hd : v.reservedDescriptor = some d)
    (hs : d.Side true) (hr' : EnvRead Ω₂ π' v') (hid' : v'.loanId = some d.loan) :
    π' = π := by
  have hrecords := hlinks.returned_reservedRecords vis_l α_l
  have hc := hb.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
  obtain ⟨q, w, d₀, hw, hd₀, hf, hl, _⟩ :=
    Env.reservedReturn_origin hc hwb hwl hrecords hr hd
  have hs₀ : d₀.Side true := by simpa only [ReservedDescriptor.Side, hf] using hs
  have hid₀ : w.loanId = some d.loan := by
    simpa [Value.reservedSideId, hl] using Value.reservedDescriptor_sideId hd₀ hs₀
  have clash : ∀ {q' w'}, EnvRead Ω q' w' → w'.loanId = some d.loan →
      w'.reservedDescriptor = none → False := by
    intro q' w' hw' hi hn
    have he := hwf.loanUnique hw hw' hid₀ hi
    subst q'
    have hv := hw.det hw'
    rw [hv, hn] at hd₀
    cases hd₀
  rcases Value.loanId_eq_some_iff.mp hid' with
    ⟨vis, a₀, a, f, ts, rfl⟩ | ⟨vis, A, a, f, ts, rfl⟩ | ⟨vis, a, c, rfl⟩ |
    ⟨res, a₀, a, p, c, vis, b₀, b, f, ts, rfl⟩ | ⟨vis, A, b₀, b, f, ts, c, rfl⟩
  · obtain ⟨q', vis', a', ts', hw', _, _, _⟩ :=
      Env.dissolve_mutLoanOrigin hb hwb hwl hlinks hr'
    exact (clash hw' rfl rfl).elim
  · obtain ⟨q', vis', a', ts', hw', _⟩ :=
      Env.dissolve_cyclicMutLoanOrigin hb hwb hwl hlinks hr'
    exact (clash hw' rfl rfl).elim
  · rcases Env.dissolve_shrLoanOriginOrFresh hb hwb hwl hlinks hr' with
      ⟨q', vis', a', c', hw', _⟩ | hnew
    · exact (clash hw' rfl rfl).elim
    · apply False.elim
      apply hnew
      apply hΛ
      apply hw.loanSet_subset
      rcases Value.loanId_eq_some_iff.mp hid₀ with
        ⟨vis, a₀, a, f, ts, he⟩ | ⟨vis, A, a, f, ts, he⟩ | ⟨vis, a, c, he⟩ |
        ⟨res, a₀, a, p, c, vis, b₀, b, f, ts, he⟩ | ⟨vis, A, b₀, b, f, ts, c, he⟩
      · simp [he, Value.loanSet, Value.loans]
      · simp [he, Value.loanSet, Value.loans]
      · simp [he, Value.loanSet, Value.loans]
      · simp [he, Value.loanSet, Value.loans]
      · simp [he, Value.loanSet, Value.loans]
  · exact Env.reservedReturn_unique hwf true hc hwb hwl hrecords hr hr'
      hd rfl hs (by simp [ReservedDescriptor.Side]) rfl
  · exact Env.reservedReturn_unique hwf true hc hwb hwl hrecords hr hr'
      hd rfl hs (by simp [ReservedDescriptor.Side]) rfl

private theorem Env.dissolve_reservedBorrow_compare {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π π' : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value}
    {v_c v_f v v' : Value} {d : ReservedDescriptor}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hwb : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwl : EnvWrite Ω₁ π_l (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    (hr : EnvRead Ω₂ π v) (hd : v.reservedDescriptor = some d)
    (hs : d.Side false) (hr' : EnvRead Ω₂ π' v') (hid' : v'.mutBorrowId = some d.loan) :
    π' = π := by
  have hrecords := hlinks.returned_reservedRecords vis_l α_l
  have hc := hb.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
  obtain ⟨q, w, d₀, hw, hd₀, hf, hl, _⟩ :=
    Env.reservedReturn_origin hc hwb hwl hrecords hr hd
  have hs₀ : d₀.Side false := by simpa only [ReservedDescriptor.Side, hf] using hs
  have hid₀ : w.mutBorrowId = some d.loan := by
    simpa [Value.reservedSideId, hl] using Value.reservedDescriptor_sideId hd₀ hs₀
  have clash : ∀ {q' w'}, EnvRead Ω q' w' → w'.mutBorrowId = some d.loan →
      w'.reservedDescriptor = none → False := by
    intro q' w' hw' hi hn
    have he := hwf.borrowUnique hw hw' hid₀ hi
    subst q'
    have hv := hw.det hw'
    rw [hv, hn] at hd₀
    cases hd₀
  rcases Value.mutBorrowId_eq_some_iff.mp hid' with
    ⟨a₀, a, p₀, p, c, rfl⟩ | ⟨A, a, _, p, _, c, w, rfl⟩ |
    ⟨res_b, a₀, a, p, ts, b₀, b, f₀, f, rfl⟩ | ⟨A, b₀, b, f₀, f, p, ts, rfl⟩ |
    ⟨a₀, _, p₀, p, c, w, rfl⟩
  rotate_left 4
  · obtain ⟨q', _, _, _, _, u, hw', _⟩ := Env.dissolve_pinnedOriginTrace hb hwb hwl hlinks hr'
    exact (clash hw' rfl rfl).elim
  · obtain ⟨q', a₀', a', p', c', hw', _⟩ :=
      Env.dissolve_mutBorrowOrigin hb hwb hwl hlinks hr'
    exact (clash hw' rfl rfl).elim
  · obtain ⟨q', a', _, p', _, c', w', hw', _⟩ :=
      Env.dissolve_cyclicMutBorrowOrigin hb hwb hwl hlinks hr'
    exact (clash hw' rfl rfl).elim
  · exact Env.reservedReturn_unique hwf false hc hwb hwl hrecords hr hr'
      hd rfl hs (by simp [ReservedDescriptor.Side]) rfl
  · exact Env.reservedReturn_unique hwf false hc hwb hwl hrecords hr hr'
      hd rfl hs (by simp [ReservedDescriptor.Side]) rfl

theorem Env.dissolve_loanUnique {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hΛ : Ω.loanSet ⊆ Λ)
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    (htargetUnique : v_f.SharedLoanUnique) :
    ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω₂ π v → EnvRead Ω₂ π' v' →
      v.loanId = some ℓ → v'.loanId = some ℓ → π' = π := by
  have hmlOrigin : ∀ {ρ : Path} {vis : Bool} {ℓ : LoanId} {γ₀ γ : Lifetime}
      {σ_f : BC.Value} {σs : List BC.Value},
      EnvRead Ω₂ ρ (.mutLoan vis ℓ γ₀ γ σ_f σs) →
      ∃ ρ₀ vis₀ δ δs,
        EnvRead Ω ρ₀ (.mutLoan vis₀ ℓ γ₀ δ σ_f δs) := by
    intro ρ vis ℓ γ₀ γ σ_f σs hread
    obtain ⟨ρ₀, vis₀, δ, δs, hsource, _, _, _⟩ :=
      Env.dissolve_mutLoanOrigin hborrow hwrite_b hwrite_l hlinks hread
    exact ⟨ρ₀, vis₀, δ, δs, hsource⟩
  have hcmlOrigin : ∀ {ρ : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {γ : Option Lifetime}
      {σ_f : BC.Value} {σs : List BC.Value},
      EnvRead Ω₂ ρ (.cyclicMutLoan vis ℓ Α_c γ σ_f σs) →
      ∃ ρ₀ vis₀ δ δs,
        EnvRead Ω ρ₀ (.cyclicMutLoan vis₀ ℓ Α_c δ σ_f δs) := by
    intro ρ vis ℓ Α_c γ σ_f σs hread
    obtain ⟨ρ₀, vis₀, δ, δs, hsource, _⟩ :=
      Env.dissolve_cyclicMutLoanOrigin hborrow hwrite_b hwrite_l hlinks hread
    exact ⟨ρ₀, vis₀, δ, δs, hsource⟩
  intro π π' ℓ v v' hread hread' hid hid'
  have hreserved : ∀ {ρ ρ' w w'}, EnvRead Ω₂ ρ w → EnvRead Ω₂ ρ' w' →
      w.loanId = some ℓ → w'.loanId = some ℓ → w.reservedDescriptor ≠ none → ρ' = ρ := by
    intro ρ ρ' w w' hr hr' hi hi' hn
    rcases Value.loanId_eq_some_iff.mp hi with
      ⟨vis, a₀, a, f, ts, rfl⟩ | ⟨vis, A, a, f, ts, rfl⟩ | ⟨vis, a, c, rfl⟩ |
      ⟨res, a₀, a, p, c, vis, b₀, b, f, ts, rfl⟩ | ⟨vis, A, b₀, b, f, ts, c, rfl⟩
    · exact (hn rfl).elim
    · exact (hn rfl).elim
    · exact (hn rfl).elim
    · exact Env.dissolve_reservedLoan_compare hwf hΛ hborrow hwrite_b hwrite_l hlinks
        hr rfl (by simp [ReservedDescriptor.Side]) hr' hi'
    · exact Env.dissolve_reservedLoan_compare hwf hΛ hborrow hwrite_b hwrite_l hlinks
        hr rfl (by simp [ReservedDescriptor.Side]) hr' hi'
  by_cases hn : v.reservedDescriptor = none
  case neg => exact hreserved hread hread' hid hid' hn
  by_cases hn' : v'.reservedDescriptor = none
  case neg => exact (hreserved hread' hread hid' hid hn').symm
  rcases Value.nonreserved_loan_cases hid hn with
    ⟨vis, γ₀, γ, σ_f, σs, rfl⟩ | ⟨vis, A, γ, σ_f, σs, rfl⟩ | ⟨vis, γ, w, rfl⟩
  · rcases Value.nonreserved_loan_cases hid' hn' with
      ⟨vis', γ'₀, γ', σ'_f, σs', rfl⟩ | ⟨vis', A', γ', σ'_f, σs', rfl⟩ |
        ⟨vis', γ', w', rfl⟩
    · exact Env.dissolve_mlUnique hwf hborrow hdisj
        hwrite_b hwrite_l hlinks hread hread'
    · obtain ⟨ρ₀, _, _, _, hsource⟩ := hmlOrigin hread
      obtain ⟨ρ₀', _, _, _, hsource'⟩ := hcmlOrigin hread'
      have hpath := hwf.loanUnique (ℓ := ℓ) hsource hsource'
        (by simp [Value.loanId]) (by simp [Value.loanId])
      subst hpath
      have hvalue := EnvRead.det hsource hsource'
      simp at hvalue
    · rcases Env.dissolve_shrLoanOriginOrFresh hborrow
          hwrite_b hwrite_l hlinks hread' with
        ⟨ρ₀', vis₀', δ', inner', hsource', _⟩ | hfresh'
      · obtain ⟨ρ₀, _, _, _, hsource⟩ := hmlOrigin hread
        have hpath := hwf.loanUnique (ℓ := ℓ) hsource hsource'
          (by simp [Value.loanId]) (by simp [Value.loanId])
        subst hpath
        have hvalue := EnvRead.det hsource hsource'
        simp at hvalue
      · obtain ⟨ρ₀, _, _, _, hsource⟩ := hmlOrigin hread
        exact (hfresh' (hΛ
          (hsource.loanSet_subset
            (by simp [Value.loanSet, Value.loans])))).elim
  · rcases Value.nonreserved_loan_cases hid' hn' with
      ⟨vis', γ'₀, γ', σ'_f, σs', rfl⟩ | ⟨vis', A', γ', σ'_f, σs', rfl⟩ |
        ⟨vis', γ', w', rfl⟩
    · obtain ⟨ρ₀, _, _, _, hsource⟩ := hcmlOrigin hread
      obtain ⟨ρ₀', _, _, _, hsource'⟩ := hmlOrigin hread'
      have hpath := hwf.loanUnique (ℓ := ℓ) hsource hsource'
        (by simp [Value.loanId]) (by simp [Value.loanId])
      subst hpath
      have hvalue := EnvRead.det hsource hsource'
      simp at hvalue
    · exact Env.dissolve_cmlUnique hwf hborrow hdisj
        hwrite_b hwrite_l hlinks hread hread'
    · rcases Env.dissolve_shrLoanOriginOrFresh hborrow
          hwrite_b hwrite_l hlinks hread' with
        ⟨ρ₀', vis₀', δ', inner', hsource', _⟩ | hfresh'
      · obtain ⟨ρ₀, _, _, _, hsource⟩ := hcmlOrigin hread
        have hpath := hwf.loanUnique (ℓ := ℓ) hsource hsource'
          (by simp [Value.loanId]) (by simp [Value.loanId])
        subst hpath
        have hvalue := EnvRead.det hsource hsource'
        simp at hvalue
      · obtain ⟨ρ₀, _, _, _, hsource⟩ := hcmlOrigin hread
        exact (hfresh' (hΛ
          (hsource.loanSet_subset
            (by simp [Value.loanSet, Value.loans])))).elim
  · rcases Value.nonreserved_loan_cases hid' hn' with
      ⟨vis', γ'₀, γ', σ'_f, σs', rfl⟩ | ⟨vis', A', γ', σ'_f, σs', rfl⟩ |
        ⟨vis', γ', w', rfl⟩
    · rcases Env.dissolve_shrLoanOriginOrFresh hborrow
          hwrite_b hwrite_l hlinks hread with
        ⟨ρ₀, vis₀, δ, inner, hsource, _⟩ | hfresh
      · obtain ⟨ρ₀', _, _, _, hsource'⟩ := hmlOrigin hread'
        have hpath := hwf.loanUnique (ℓ := ℓ) hsource hsource'
          (by simp [Value.loanId]) (by simp [Value.loanId])
        subst hpath
        have hvalue := EnvRead.det hsource hsource'
        simp at hvalue
      · obtain ⟨ρ₀', _, _, _, hsource'⟩ := hmlOrigin hread'
        exact (hfresh (hΛ
          (hsource'.loanSet_subset
            (by simp [Value.loanSet, Value.loans])))).elim
    · rcases Env.dissolve_shrLoanOriginOrFresh hborrow
          hwrite_b hwrite_l hlinks hread with
        ⟨ρ₀, vis₀, δ, inner, hsource, _⟩ | hfresh
      · obtain ⟨ρ₀', _, _, _, hsource'⟩ := hcmlOrigin hread'
        have hpath := hwf.loanUnique (ℓ := ℓ) hsource hsource'
          (by simp [Value.loanId]) (by simp [Value.loanId])
        subst hpath
        have hvalue := EnvRead.det hsource hsource'
        simp at hvalue
      · obtain ⟨ρ₀', _, _, _, hsource'⟩ := hcmlOrigin hread'
        exact (hfresh (hΛ
          (hsource'.loanSet_subset
            (by simp [Value.loanSet, Value.loans])))).elim
    · exact Env.dissolve_slUnique hwf hΛ hborrow hdisj
        hwrite_b hwrite_l hlinks htargetUnique hread hread'

theorem Env.dissolve_borrowUnique {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f) :
    ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω₂ π v → EnvRead Ω₂ π' v' →
      v.mutBorrowId = some ℓ → v'.mutBorrowId = some ℓ → π' = π := by
  have hmbOrigin : ∀ {ρ : Path} {ℓ : LoanId} {γ₀ : Lifetime}
      {γ : Option Lifetime} {σ_p_0 σ_p : BC.Value} {current : Value},
      EnvRead Ω₂ ρ (.mutBorrow ℓ γ₀ γ σ_p_0 σ_p current) →
      ∃ ρ₀ δ₀ δ θ_p w,
        EnvRead Ω ρ₀ (.mutBorrow ℓ δ₀ δ σ_p_0 θ_p w) := by
    intro ρ ℓ γ₀ γ σ_p_0 σ_p current hread
    obtain ⟨ρ₀, δ₀, δ, θ_p, w, hsource, _⟩ :=
      Env.dissolve_mutBorrowOrigin hborrow hwrite_b hwrite_l hlinks hread
    exact ⟨ρ₀, δ₀, δ, θ_p, w, hsource⟩
  have hcmbOrigin : ∀ {ρ : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {γ : Option Lifetime}
      {σ_p_0 σ_p σ_c_0 σ_c : BC.Value} {w_c : Value},
      EnvRead Ω₂ ρ (.cyclicMutBorrow ℓ Α_c γ σ_p_0 σ_p σ_c_0 σ_c w_c) →
      ∃ ρ₀ δ θ_p_0 θ_p θ_c_0 θ_c u,
        EnvRead Ω ρ₀ (.cyclicMutBorrow ℓ Α_c δ θ_p_0 θ_p θ_c_0 θ_c u) := by
    intro ρ ℓ Α_c γ σ_p_0 σ_p σ_c_0 σ_c w_c hread
    obtain ⟨ρ₀, δ, θ_p_0, θ_p, θ_c_0, θ_c, u, hsource, _⟩ :=
      Env.dissolve_cyclicMutBorrowOrigin hborrow hwrite_b hwrite_l
        hlinks hread
    exact ⟨ρ₀, δ, θ_p_0, θ_p, θ_c_0, θ_c, u, hsource⟩
  intro π π' ℓ v v' hread hread' hid hid'
  have hreserved : ∀ {ρ ρ' w w'}, EnvRead Ω₂ ρ w → EnvRead Ω₂ ρ' w' →
      w.mutBorrowId = some ℓ → w'.mutBorrowId = some ℓ → w.reservedDescriptor ≠ none → ρ' = ρ := by
    intro ρ ρ' w w' hr hr' hi hi' hn
    rcases Value.mutBorrowId_eq_some_iff.mp hi with
      ⟨a₀, a, p₀, p, c, rfl⟩ | ⟨A, a, _, p, _, c, w, rfl⟩ |
      ⟨res_b, a₀, a, p, ts, b₀, b, f₀, f, rfl⟩ | ⟨A, b₀, b, f₀, f, p, ts, rfl⟩ |
      ⟨_, _, _, _, _, _, rfl⟩
    rotate_left 4
    · exact (hn rfl).elim
    · exact (hn rfl).elim
    · exact (hn rfl).elim
    · exact Env.dissolve_reservedBorrow_compare hwf hborrow hwrite_b hwrite_l hlinks
        hr rfl (by simp [ReservedDescriptor.Side]) hr' hi'
    · exact Env.dissolve_reservedBorrow_compare hwf hborrow hwrite_b hwrite_l hlinks
        hr rfl (by simp [ReservedDescriptor.Side]) hr' hi'
  by_cases hn : v.reservedDescriptor = none
  case neg => exact hreserved hread hread' hid hid' hn
  by_cases hn' : v'.reservedDescriptor = none
  case neg => exact (hreserved hread' hread hid' hid hn').symm
  rcases Value.nonreserved_borrow_cases hid hn with
    ⟨γ₀, γ, σ_p_0, σ_p, w, rfl⟩ | ⟨A, γ, _, σ_p, _, σ_c, w, rfl⟩ | ⟨γ₀, _, σ_p_0, σ_p, σ_c, w, rfl⟩
  rotate_left 2
  · rcases Value.nonreserved_borrow_cases hid' hn' with
      ⟨γ'₀, γ', σ'_p_0, σ'_p, w', rfl⟩ | ⟨A', γ', _, σ'_p, _, σ'_c, w', rfl⟩ |
      ⟨γ'₀, _, σ'_p_0, σ'_p, σ'_c, w', rfl⟩
    · obtain ⟨ρ₀, _, _, _, _, u, hsource, _⟩ :=
        Env.dissolve_pinnedOriginTrace hborrow hwrite_b hwrite_l hlinks hread
      obtain ⟨ρ₀', _, _, _, _, hsource'⟩ := hmbOrigin hread'
      have hpath := hwf.borrowUnique (ℓ := ℓ) hsource hsource'
        (by simp [Value.mutBorrowId]) (by simp [Value.mutBorrowId])
      subst hpath
      have hvalue := EnvRead.det hsource hsource'
      simp at hvalue
    · obtain ⟨ρ₀, _, _, _, _, u, hsource, _⟩ :=
        Env.dissolve_pinnedOriginTrace hborrow hwrite_b hwrite_l hlinks hread
      obtain ⟨ρ₀', _, _, _, _, _, _, hsource'⟩ := hcmbOrigin hread'
      have hpath := hwf.borrowUnique (ℓ := ℓ) hsource hsource'
        (by simp [Value.mutBorrowId]) (by simp [Value.mutBorrowId])
      subst hpath
      have hvalue := EnvRead.det hsource hsource'
      simp at hvalue
    · exact Env.dissolve_pinnedUnique hwf hborrow hdisj hwrite_b hwrite_l hlinks hread hread'
  · rcases Value.nonreserved_borrow_cases hid' hn' with
      ⟨γ'₀, γ', σ'_p_0, σ'_p, w', rfl⟩ | ⟨A', γ', _, σ'_p, _, σ'_c, w', rfl⟩ |
      ⟨γ'₀, _, σ'_p_0, σ'_p, σ'_c, w', rfl⟩
    rotate_left 2
    · obtain ⟨ρ₀, _, _, _, _, hsource⟩ := hmbOrigin hread
      obtain ⟨ρ₀', _, _, _, _, u, hsource', _⟩ :=
        Env.dissolve_pinnedOriginTrace hborrow hwrite_b hwrite_l hlinks hread'
      have hpath := hwf.borrowUnique (ℓ := ℓ) hsource hsource'
        (by simp [Value.mutBorrowId]) (by simp [Value.mutBorrowId])
      subst hpath
      have hvalue := EnvRead.det hsource hsource'
      simp at hvalue
    · exact Env.dissolve_mbUnique hwf hborrow hdisj
        hwrite_b hwrite_l hlinks hread hread'
    · obtain ⟨ρ₀, _, _, _, _, hsource⟩ := hmbOrigin hread
      obtain ⟨ρ₀', _, _, _, _, _, _, hsource'⟩ := hcmbOrigin hread'
      have hpath := hwf.borrowUnique (ℓ := ℓ) hsource hsource'
        (by simp [Value.mutBorrowId]) (by simp [Value.mutBorrowId])
      subst hpath
      have hvalue := EnvRead.det hsource hsource'
      simp at hvalue
  · rcases Value.nonreserved_borrow_cases hid' hn' with
      ⟨γ'₀, γ', σ'_p_0, σ'_p, w', rfl⟩ | ⟨A', γ', _, σ'_p, _, σ'_c, w', rfl⟩ |
      ⟨γ'₀, _, σ'_p_0, σ'_p, σ'_c, w', rfl⟩
    rotate_left 2
    · obtain ⟨ρ₀, _, _, _, _, _, _, hsource⟩ := hcmbOrigin hread
      obtain ⟨ρ₀', _, _, _, _, u, hsource', _⟩ :=
        Env.dissolve_pinnedOriginTrace hborrow hwrite_b hwrite_l hlinks hread'
      have hpath := hwf.borrowUnique (ℓ := ℓ) hsource hsource'
        (by simp [Value.mutBorrowId]) (by simp [Value.mutBorrowId])
      subst hpath
      have hvalue := EnvRead.det hsource hsource'
      simp at hvalue
    · obtain ⟨ρ₀, _, _, _, _, _, _, hsource⟩ := hcmbOrigin hread
      obtain ⟨ρ₀', _, _, _, _, hsource'⟩ := hmbOrigin hread'
      have hpath := hwf.borrowUnique (ℓ := ℓ) hsource hsource'
        (by simp [Value.mutBorrowId]) (by simp [Value.mutBorrowId])
      subst hpath
      have hvalue := EnvRead.det hsource hsource'
      simp at hvalue
    · exact Env.dissolve_cmbUnique hwf hborrow hdisj
        hwrite_b hwrite_l hlinks hread hread'

/-! ## The `Env.WellFormed` cross-link fields across a dissolve

The two ordinary transports are *pure*: the dissolve destroys no mutable
borrow and no mutable loan, so a surviving `ML`/`MB` pair is simply carried
across. The two cyclic ones must first rule out the dissolved identifier. -/

theorem Env.dissolve_mlToMb {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hcl : BC.Ctx.Le (Env.wfCtx Γ Ω) Γ)
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l
      (.cyclicMutLoan vis₀ ℓ₀ Α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f) :
    ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {γ₀ γ : Lifetime}
      {σ_f : BC.Value} {σs : List BC.Value},
      EnvRead Ω₂ π (.mutLoan vis ℓ γ₀ γ σ_f σs) →
      ∃ (π' : Path) (δ₀ : Lifetime)
        (δ : Option Lifetime) (σ_p_0 σ_p : BC.Value)
        (current : Value),
        (EnvRead Ω₂ π' (.mutBorrow ℓ δ₀ δ σ_p_0 σ_p current) ∨
          ∃ τ_c, EnvRead Ω₂ π' (.pinnedMutBorrow ℓ δ₀ δ σ_p_0 σ_p τ_c current)) ∧
        relatedMutb D Δ Γ γ₀ δ₀ σ_f σ_p := by
  intro π vis ℓ γ₀ γ σ_f σs htargetLoan
  obtain ⟨sourceLoan, vis_s, γ_s, σs_s, hsourceLoan,
      hlifetime, hfuture, _⟩ :=
    Env.dissolve_mutLoanOrigin hborrow hwrite_b hwrite_l
      hlinks htargetLoan
  obtain ⟨sourceBorrow, δ₀, δ, σ_p_0, σ_p, sourceCurrent,
      hsourceBorrow, hrelated⟩ :=
    hwf.mlToMb_le hcl hsourceLoan
  rcases hsourceBorrow with hsourceBorrow | ⟨τ_c, hpinned⟩
  rotate_left
  · obtain ⟨ρ', δ', σ'_p, σ'_c, w, htarget, hpromise⟩ :=
      Env.dissolve_pinnedTarget hborrow hloan hdisj hwrite_b hwrite_l hlinks hpinned
    exact ⟨ρ', δ₀, δ', σ_p_0, σ'_p, w, .inr ⟨σ'_c, htarget⟩, hrelated.1,
      BC.Subtype.trans hpromise hrelated.2⟩
  obtain ⟨targetBorrow, δ', σ'_p, targetCurrent,
      htargetBorrow, hleBorrow, hpromise, _⟩ :=
    Env.dissolve_mutBorrowTarget hborrow hloan hdisj
      hwrite_b hwrite_l hlinks hsourceBorrow
  exact ⟨targetBorrow, δ₀, δ', σ_p_0, σ'_p, targetCurrent,
    .inl htargetBorrow,
    hrelated.1,
    BC.Subtype.trans hpromise hrelated.2⟩

/-- A dissolve keeps the loan of every pinned mutable borrow. -/
theorem Env.dissolve_pinnedLoans
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c v_f : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l
      (.cyclicMutLoan vis₀ ℓ₀ Α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    (hpin : Env.PinnedLoans Ω) : Env.PinnedLoans Ω₂ := by
  intro π ℓ γ₀ β_c σ_p_0 σ_p σ_c w_c hread
  obtain ⟨π₀, δ₀, _, θ_p, θ_c, u_c, hsource, -⟩ :=
    Env.dissolve_pinnedOriginTrace hborrow hwrite_b hwrite_l hlinks hread
  obtain ⟨π_m, vis, ε₀, ε, σ_f, σs, hml⟩ := hpin hsource
  obtain ⟨π', vis', δ, δs, hml', -⟩ :=
    Env.dissolve_mutLoanTarget hborrow hloan hdisj hwrite_b hwrite_l hlinks hml
  exact ⟨π', vis', ε₀, δ, σ_f, δs, hml'⟩

theorem Env.dissolve_mbToMl {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c v_f : Value}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hcl : BC.Ctx.Le (Env.wfCtx Γ Ω) Γ)
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l
      (.cyclicMutLoan vis₀ ℓ₀ Α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f) :
    ∀ {π : Path} {ℓ : LoanId} {γ₀ : Lifetime}
      {γ : Option Lifetime} {σ_p_0 σ_p : BC.Value} {current : Value},
      EnvRead Ω₂ π (.mutBorrow ℓ γ₀ γ σ_p_0 σ_p current) →
      ∃ (π' : Path) (vis : Bool) (δ₀ δ : Lifetime)
        (σ_f : BC.Value) (σs : List BC.Value),
        EnvRead Ω₂ π' (.mutLoan vis ℓ δ₀ δ σ_f σs) ∧
        relatedMutb D Δ Γ δ₀ γ₀ σ_f σ_p := by
  intro π ℓ γ₀ γ σ_p_0 σ_p current htargetBorrow
  obtain ⟨sourceBorrow, δ₀, δ, θ_p, sourceCurrent,
      hsourceBorrow, hfixedBorrow, hpromise, _⟩ :=
    Env.dissolve_mutBorrowOriginFull hwf hborrow
      hwrite_b hwrite_l hlinks htargetBorrow
  obtain ⟨sourceLoan, vis_s, ε₀, ε, σ_f, σs,
      hsourceLoan, hrelated⟩ :=
    hwf.mbToMl_le hcl hsourceBorrow
  obtain ⟨targetLoan, vis_t, ε', σs', htargetLoan,
      _, _, _⟩ :=
    Env.dissolve_mutLoanTarget hborrow hloan hdisj
      hwrite_b hwrite_l hlinks hsourceLoan
  exact ⟨targetLoan, vis_t, ε₀, ε', σ_f, σs',
    htargetLoan,
    hrelated.1.trans hfixedBorrow,
    BC.Subtype.trans hpromise hrelated.2⟩

private theorem Value.dissolve_hasType_of_subtype_toBC
    {Α : BC.LftSet} {v w : Value} {τ : BC.Value}
    (hsub : BC.Subtype D Δ.toBC Γ Α v.toBC w.toBC)
    (htype : HasType D Δ Γ Α w τ) :
    HasType D Δ Γ Α v τ := by
  exact BC.Subtype.trans hsub htype

private theorem Value.dissolve_retainedWf {allowDead : Bool}
    {Ω : Env} {π : Path}
    (hbindingsWf :
      ∀ x ∈ Ω.bindings, x.2.WellFormed D Δ Γ ∅ allowDead)
    {ℓ : LoanId} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {w : Value}
    (hread : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w))
    (hD : D.WellFormed := by assumption) :
    ∃ Α : BC.LftSet, w.WellFormed D Δ Γ Α true := by
  have hinnerRead :=
    hread.append (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))
  cases hinnerRead with
  | base hlook hinner =>
      obtain ⟨b_mem, h_mem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hbindingsWf (b_mem, _) h_mem
      exact hroot.read hinner

theorem Env.dissolve_cmlToCmb {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f₀ : BC.Value} {τs₀ : List BC.Value}
    {v_c v_f : Value}
    (hD : D.WellFormed)
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω allowDead)
    (hcl : BC.Ctx.Le (Env.wfCtx (Γ.killSet Alpha) Ω) (Γ.killSet Alpha))
    (hbindingsWf₁ :
      ∀ x ∈ Ω₁.bindings, x.2.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l
      (.cyclicMutLoan vis₀ ℓ₀ Α₀ α_l τ_f₀ τs₀))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    (hdata_b :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).toBC
        (Value.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c).toBC)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hdata_l :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
        (if vis_l then Value.fakeMutLoan α_l v_f else v_f).toBC
        (Value.cyclicMutLoan vis₀ ℓ₀ Α₀ α_l τ_f₀ τs₀).toBC)
    (hlinks : SequenceLinks D Δ (Γ.killSet Alpha) Λ v_c v_f) :
    ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {γ : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω₂ π (.cyclicMutLoan vis ℓ Α_c γ τ_f τs) →
      ∃ (π' : Path) (δ : Option Lifetime) (θ_p_0 θ_p θ_c_0 θ_c : BC.Value)
        (w_c : Value),
        EnvRead Ω₂ π' (.cyclicMutBorrow ℓ Α_c δ θ_p_0 θ_p θ_c_0 θ_c w_c) ∧
        HasType D Δ (Γ.killSet Alpha) ∅ w_c τ_f := by
  intro π vis ℓ Α_c γ τ_f τs hread
  obtain ⟨π₀, vis₀', δ₀, δs, hsource, _⟩ :=
    Env.dissolve_cyclicMutLoanOrigin hborrow hwrite_b hwrite_l hlinks hread
  obtain ⟨π_b₀, δ_b, θ_p_0, θ_p, θ_c_0, θ_c, u_c, hborrow₀, htype₀⟩ :=
    hwf.cmlToCmb_le hcl hsource
  have hnotOuter : π_b₀ ≠ π_b := by
    intro heq
    subst π_b₀
    have hvalue := EnvRead.det hborrow hborrow₀
    injection hvalue with hℓ
    subst hℓ
    exact Env.dissolve_no_outer_cyclicMutLoan hwf hborrow hloan hdisj
      hwrite_b hwrite_l hlinks hread
  obtain ⟨π', δ', θ'_p_0, θ'_p, θ'_c_0, θ'_c, w_c, hborrow', hsub, _⟩ :=
    Env.dissolve_cyclicMutBorrowTarget hD hwf.bindingsWf hbindingsWf₁
      hborrow hloan hdisj hwrite_b hdata_b hwrite_l hdata_l hlinks
      hborrow₀ hnotOuter
  exact ⟨π', δ', θ'_p_0, θ'_p, θ'_c_0, θ'_c, w_c, hborrow',
    Value.dissolve_hasType_of_subtype_toBC hsub htype₀⟩

theorem Env.dissolve_cmbToCml {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f₀ : BC.Value} {τs₀ : List BC.Value}
    {v_c v_f : Value}
    (hD : D.WellFormed)
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω allowDead)
    (hcl : BC.Ctx.Le (Env.wfCtx (Γ.killSet Alpha) Ω) (Γ.killSet Alpha))
    (hbindingsWf₁ :
      ∀ x ∈ Ω₁.bindings, x.2.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l
      (.cyclicMutLoan vis₀ ℓ₀ Α₀ α_l τ_f₀ τs₀))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    (hdata_b :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).toBC
        (Value.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c).toBC)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hdata_l :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
        (if vis_l then Value.fakeMutLoan α_l v_f else v_f).toBC
        (Value.cyclicMutLoan vis₀ ℓ₀ Α₀ α_l τ_f₀ τs₀).toBC)
    (hlinks : SequenceLinks D Δ (Γ.killSet Alpha) Λ v_c v_f) :
    ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {δ : Option Lifetime}
      {θ_p_0 θ_p θ_c_0 θ_c : BC.Value} {w_c : Value},
      EnvRead Ω₂ π (.cyclicMutBorrow ℓ Α_c δ θ_p_0 θ_p θ_c_0 θ_c w_c) →
      ∃ (π' : Path) (vis : Bool) (γ : Option Lifetime)
        (τ_f : BC.Value) (τs : List BC.Value),
        EnvRead Ω₂ π' (.cyclicMutLoan vis ℓ Α_c γ τ_f τs) ∧
        HasType D Δ (Γ.killSet Alpha) ∅ w_c τ_f := by
  intro π ℓ Α_c δ θ_p_0 θ_p θ_c_0 θ_c w_c hread
  obtain ⟨π₀, δ₀, θ₀_p_0, θ₀_p, θ₀_c_0, θ₀_c, u_c, hborrow₀, _⟩ :=
    Env.dissolve_cyclicMutBorrowOriginTrace hborrow hwrite_b hwrite_l
      hlinks hread
  obtain ⟨π_l₀, vis, γ, τ_f, τs, hloan₀, htype₀⟩ :=
    hwf.cmbToCml_le hcl hborrow₀
  have hnotOuterB : π₀ ≠ π_b := by
    intro heq
    subst π₀
    have hvalue := EnvRead.det hborrow hborrow₀
    injection hvalue with hℓ
    subst hℓ
    exact Env.dissolve_no_outer_cyclicMutBorrow hwf hborrow hdisj
      hwrite_b hwrite_l hlinks hread
  have hnotOuterL : π_l₀ ≠ π_l := by
    intro heq
    subst π_l₀
    have hvalue := EnvRead.det hloan hloan₀
    injection hvalue with hvis hℓ
    subst hℓ
    exact Env.dissolve_no_outer_cyclicMutBorrow hwf hborrow hdisj
      hwrite_b hwrite_l hlinks hread
  obtain ⟨π_l', vis', γ', τs', hloan', _⟩ :=
    Env.dissolve_cyclicMutLoanTarget hborrow hloan hdisj
      hwrite_b hwrite_l hlinks hloan₀ hnotOuterL
  obtain ⟨π', δ', θ'_p_0, θ'_p, θ'_c_0, θ'_c, w'_c, hborrow', hsub, _⟩ :=
    Env.dissolve_cyclicMutBorrowTarget hD hwf.bindingsWf hbindingsWf₁
      hborrow hloan hdisj hwrite_b hdata_b hwrite_l hdata_l hlinks
      hborrow₀ hnotOuterB
  have hpath : π' = π :=
    Env.dissolve_cmbUnique hwf hborrow hdisj hwrite_b hwrite_l hlinks
      hread hborrow'
  subst hpath
  have hvalue := EnvRead.det hread hborrow'
  injection hvalue with _ _ _ _ _ _ _ hv
  subst hv
  exact ⟨π_l', vis', γ', τ_f, τs', hloan',
    Value.dissolve_hasType_of_subtype_toBC hsub htype₀⟩

/-- A dissolve creates no shared borrow, so it cannot create a *hard* one. -/
theorem Env.dissolve_noHardShrBorrow
    {Γ' : BC.LftCtx} {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c v_f : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ v_c v_f)
    (hnosb : Ω.NoHardShrBorrow Γ') :
    Ω₂.NoHardShrBorrow Γ' := by
  intro π ℓ γ₀ σ₀ γ σ hread
  obtain ⟨π₀, δ, θ, hsource, _, _, _⟩ :=
    Env.dissolve_shrBorrowOrigin hborrow hwrite_b hwrite_l hlinks hread
  exact hnosb hsource

/-- A pinned mutable borrow is found after a dissolve, with a promised view and a content image
    below the original ones. -/
private theorem Env.dissolve_pinnedTargetC {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
    {v_c v_f : Value}
    (hD : D.WellFormed)
    {Γw Γw₁ : BC.LftCtx}
    (hbindingsWf :
      ∀ x ∈ Ω.bindings, x.2.WellFormed D Δ Γw ∅ allowDead)
    (hbindingsWf₁ :
      ∀ x ∈ Ω₁.bindings, x.2.WellFormed D Δ Γw₁ ∅ allowDead)
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l
      (.cyclicMutLoan vis₀ ℓ₀ Α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    (hdata_b :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).toBC
        (Value.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c).toBC)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hdata_l :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
        (if vis_l then Value.fakeMutLoan α_l v_f else v_f).toBC
        (Value.cyclicMutLoan vis₀ ℓ₀ Α₀ α_l τ_f τs).toBC)
    (hlinks : SequenceLinks D Δ (Γ.killSet Alpha) Λ v_c v_f)
    {ℓ : LoanId} {γ₀ : Lifetime} {β_c : Option Lifetime}
    {σ_p_0 σ_p σ_c : BC.Value} {w_c : Value}
    (hread : EnvRead Ω π (.pinnedMutBorrow ℓ γ₀ β_c σ_p_0 σ_p σ_c w_c)) :
    ∃ π' β'_c θ_p θ_c w'_c,
      EnvRead Ω₂ π' (.pinnedMutBorrow ℓ γ₀ β'_c σ_p_0 θ_p θ_c w'_c) ∧
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ θ_p σ_p ∧
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ w'_c.toBC w_c.toBC := by
  by_cases hprefix : Path.IsPrefix π_b π
  · have hneq : π ≠ π_b := by
      intro heq
      subst π
      have hvalue := EnvRead.det hborrow hread
      simp at hvalue
    obtain ⟨R, -, hinner⟩ :=
      hborrow.cyclicMutBorrow_prefix_inner hread hprefix hneq
    obtain ⟨R', β'_c, θ_p, θ_c, w'_c, htarget, -, hp, hc⟩ :=
      hlinks.pinnedMutBorrowTargets.readC hinner
    exact ⟨π_l ++ (if vis_l then PathElem.loan :: R' else R'),
      β'_c, θ_p, θ_c, w'_c,
      hwrite_l.read_written.append (Read.givenBack_inner_intro htarget), hp, hc⟩
  · obtain ⟨w₁_c, hread₁, hsub₁⟩ :=
      hwrite_b.pinnedMutBorrowTarget_subtype hD hbindingsWf
        hborrow hdata_b hread hprefix
    have hloan₁ :=
      (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
    have hnotLoanPrefix : ¬ Path.IsPrefix π_l π := by
      intro hp
      have hvalue := (hloan₁.cyclicMutLoan_prefix_eq hread₁ hp).2
      simp at hvalue
    obtain ⟨w₂_c, hread₂, hsub₂⟩ :=
      hwrite_l.pinnedMutBorrowTarget_subtype hD hbindingsWf₁
        hloan₁ hdata_l hread₁ hnotLoanPrefix
    exact ⟨π, β_c, σ_p, σ_c, w₂_c, hread₂, .refl rfl, BC.Subtype.trans hsub₂ hsub₁⟩

/-- A dissolve keeps `pinned_links`, given the unicity of borrows afterwards. -/
theorem Env.dissolve_pinnedLinksAt {allowDead : Bool}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {β_b α_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f₀ : BC.Value} {τs₀ : List BC.Value}
    {v_c v_f : Value}
    (hD : D.WellFormed)
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω allowDead)
    (hbindingsWf₁ :
      ∀ x ∈ Ω₁.bindings, x.2.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hloan : EnvRead Ω π_l
      (.cyclicMutLoan vis₀ ℓ₀ Α₀ α_l τ_f₀ τs₀))
    (hdisj : Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁)
    (hdata_b :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).toBC
        (Value.cyclicMutBorrow ℓ₀ Α₀ β_b τ_p_0 τ_p τ_c_0 τ_c v_c).toBC)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan α_l v_f else v_f) Ω₂)
    (hdata_l :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
        (if vis_l then Value.fakeMutLoan α_l v_f else v_f).toBC
        (Value.cyclicMutLoan vis₀ ℓ₀ Α₀ α_l τ_f₀ τs₀).toBC)
    (hlinks : SequenceLinks D Δ (Γ.killSet Alpha) Λ v_c v_f)
    (huniq : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω₂ π v → EnvRead Ω₂ π' v' →
      v.mutBorrowId = some ℓ → v'.mutBorrowId = some ℓ → π' = π)
    (hpin : Env.PinnedLinksAt D Δ (Γ.killSet Alpha) Ω) :
    Env.PinnedLinksAt D Δ (Γ.killSet Alpha) Ω₂ := by
  have hback : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Value}
      {v_c : Value},
      EnvRead Ω₂ π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) →
      ∃ (π₀ : Path) (β₀ : Lifetime) (β_c : Option Lifetime) (σ_p σ_c : BC.Value) (w_c : Value),
        EnvRead Ω π₀ (.pinnedMutBorrow ℓ β₀ β_c τ_p_0 σ_p σ_c w_c) := by
    intro π ℓ γ₀ β_c σ_p_0 σ_p σ_c w_c hr
    obtain ⟨π₀, δ₀, _, θ_p, θ_c, u_c, hsource, -⟩ :=
      Env.dissolve_pinnedOriginTrace hborrow hwrite_b hwrite_l hlinks hr
    exact ⟨π₀, δ₀, _, θ_p, θ_c, u_c, hsource⟩
  have hloanT : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Value}
      {v_c : Value} {π_m : Path} {vis : Bool} {α_m : Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value},
      EnvRead Ω₂ π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) →
      EnvRead Ω π_m (.mutLoan vis ℓ α₀ α_m τ_f τs) →
      ∃ (π'' : Path) (vis' : Bool) (α_l' : Lifetime) (τs' : List BC.Value),
        EnvRead Ω₂ π'' (.mutLoan vis' ℓ α₀ α_l' τ_f τs') := by
    intro π ℓ γ₀ β_c σ_p_0 σ_p σ_c v_c π_m vis α_m τ_f τs _ hml
    obtain ⟨π', vis', δ, δs, hml', -⟩ :=
      Env.dissolve_mutLoanTarget hborrow hloan hdisj hwrite_b hwrite_l hlinks hml
    exact ⟨π', vis', δ, δs, hml'⟩
  exact hpin.transport
    (Env.pinnedOrigin_of_target hback
      (fun hr => Env.dissolve_pinnedTargetC hD hwf.bindingsWf hbindingsWf₁ hborrow hloan hdisj
        hwrite_b hdata_b hwrite_l hdata_l hlinks hr) huniq)
    hloanT

end BorrowCheck.LLBCA

end
