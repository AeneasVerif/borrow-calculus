import BorrowCheck.LLBCA.Proofs.RetargetComplete
import BorrowCheck.LLBCA.Proofs.RetargetLinks
import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique
import BorrowCheck.LLBCA.Proofs.Path
import BorrowCheck.LLBCA.Reorganization

namespace BorrowCheck.LLBCA

theorem BC.Path.disjoint_of_pos_ne {π π' : BC.Path}
    (h : π.pos ≠ π'.pos) :
    BC.Path.Disjoint π π' := by
  exact ⟨fun hprefix => h hprefix.1,
    fun hprefix => h hprefix.1.symm⟩

theorem BC.Path.disjoint_of_projs {i : Nat}
    {P Q : BC.PathElems} (h : BC.PathElems.Disjoint P Q) :
    BC.Path.Disjoint ⟨i, P⟩ ⟨i, Q⟩ := by
  exact ⟨fun hprefix => h.1 hprefix.2,
    fun hprefix => h.2 hprefix.2⟩

private theorem Read.sharedLoan_mem_loanSet
    {v : Value} {Q : BC.PathElems} {ℓ : LoanId}
    {α : Option Lifetime} {v_inner : Value}
    (hread : Read v Q (.shrLoan ℓ α v_inner)) :
    ℓ ∈ v.loanSet := by
  have hmem := hread.loans_subset ℓ (by simp [Value.loans])
  simpa [Value.loanSet] using hmem

private theorem EnvRead.projs_comparable_of_branches
    {Ω : Env} {π π' : BC.Path} {v v' : Value}
    (hread : EnvRead Ω π v) (hread' : EnvRead Ω π' v')
    (hpos : π.pos = π'.pos)
    (hbranches :
      PathElems.branches π.projs <+:
          PathElems.branches π'.projs ∨
        PathElems.branches π'.projs <+:
          PathElems.branches π.projs) :
    π.projs <+: π'.projs ∨ π'.projs <+: π.projs := by
  cases hread with
  | @base source hlook hinner =>
      cases hread' with
      | @base source' hlook' hinner' =>
          rw [hpos] at hlook
          rw [hlook'] at hlook
          injection hlook with hsource
          subst source'
          exact hinner.comparable_of_branches_comparable
            hinner' hbranches

theorem BC.Path.disjoint_of_transport
    {Ω : Env} {π π' ρ ρ' : BC.Path} {v v' : Value}
    (hdisjoint : BC.Path.Disjoint π π')
    (hread : EnvRead Ω π v) (hread' : EnvRead Ω π' v')
    (hpos : ρ.pos = π.pos) (hpos' : ρ'.pos = π'.pos)
    (hbranches :
      PathElems.branches ρ.projs =
        PathElems.branches π.projs)
    (hbranches' :
      PathElems.branches ρ'.projs =
        PathElems.branches π'.projs) :
    BC.Path.Disjoint ρ ρ' := by
  by_cases hposTarget : ρ.pos = ρ'.pos
  · have hposSource : π.pos = π'.pos := by
      rw [← hpos, ← hpos']
      exact hposTarget
    have hnotComparable :
        ¬ (ρ.projs <+: ρ'.projs ∨
          ρ'.projs <+: ρ.projs) := by
      intro hcomparable
      have hbranchComparable :=
        PathElems.branches_comparable_of_comparable hcomparable
      have hsourceBranches :
          PathElems.branches π.projs <+:
              PathElems.branches π'.projs ∨
            PathElems.branches π'.projs <+:
              PathElems.branches π.projs := by
        rw [← hbranches, ← hbranches']
        exact hbranchComparable
      have hsourceComparable :=
        EnvRead.projs_comparable_of_branches
          hread hread' hposSource hsourceBranches
      rcases hsourceComparable with hprefix | hprefix
      · exact hdisjoint.1 ⟨hposSource, hprefix⟩
      · exact hdisjoint.2 ⟨hposSource.symm, hprefix⟩
    exact ⟨fun hprefix =>
      hnotComparable (Or.inl hprefix.2),
      fun hprefix =>
        hnotComparable (Or.inr hprefix.2)⟩
  · exact BC.Path.disjoint_of_pos_ne hposTarget

private theorem Read.mutLoan_path_eq_nil
    {P : BC.PathElems} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {v : Value}
    (hread : Read (.mutLoan vis ℓ α₀ α τ_f τs) P v) :
    P = [] := by
  cases hread with
  | base hpath _ => exact hpath
  | var hvalue _ _ => simp at hvalue
  | derefBox hvalue _ _ => simp at hvalue
  | derefMutBorrow hvalue _ _ => simp at hvalue
  | deadMutBorrow hvalue _ _ => simp at hvalue
  | deadShrBorrow hvalue _ _ => simp at hvalue
  | virtualMutLoan hvalue _ _ => simp at hvalue
  | fakeMutLoan hvalue _ _ => simp at hvalue
  | bot hvalue _ _ => simp at hvalue
  | shrLoan hvalue _ _ => simp at hvalue
  | fieldTuple hvalue _ _ _ => simp at hvalue

  | fieldAdt hvalue _ _ _ => simp at hvalue

private theorem Read.mutLoan_paths_eq_of_comparable
    {v : Value} {P Q : BC.PathElems} {vis vis' : Bool} {ℓ : LoanId}
    {α₀ α α'₀ α' : Lifetime} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value}
    (hread : Read v P (.mutLoan vis ℓ α₀ α τ_f τs))
    (hread' : Read v Q (.mutLoan vis' ℓ α'₀ α' τ'_f τs'))
    (hcomparable : P <+: Q ∨ Q <+: P) :
    Q = P := by
  rcases hcomparable with hprefix | hprefix
  · obtain ⟨suffix, hQ⟩ :=
      PathElems.isPrefix_exists_append hprefix
    subst Q
    obtain ⟨mid, hprefixRead, hsuffixRead⟩ := hread'.split
    have hmid := Read.det hprefixRead hread
    subst mid
    have hsuffix := Read.mutLoan_path_eq_nil hsuffixRead
    subst suffix
    simp
  · obtain ⟨suffix, hP⟩ :=
      PathElems.isPrefix_exists_append hprefix
    subst P
    obtain ⟨mid, hprefixRead, hsuffixRead⟩ := hread.split
    have hmid := Read.det hprefixRead hread'
    subst mid
    have hsuffix := Read.mutLoan_path_eq_nil hsuffixRead
    subst suffix
    simp

theorem EnvRead.mutLoan_paths_eq_of_branches
    {Ω : Env} {π π' : BC.Path} {vis vis' : Bool} {ℓ : LoanId}
    {α₀ α α'₀ α' : Lifetime} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value}
    (hread : EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs))
    (hread' : EnvRead Ω π' (.mutLoan vis' ℓ α'₀ α' τ'_f τs'))
    (hpos : π.pos = π'.pos)
    (hbranches :
      PathElems.branches π.projs =
        PathElems.branches π'.projs) :
    π' = π := by
  cases hread with
  | @base source hlook hinner =>
      cases hread' with
      | @base source' hlook' hinner' =>
          rw [hpos] at hlook
          rw [hlook'] at hlook
          injection hlook with hsource
          subst source'
          have hbranchComparable :
              PathElems.branches π.projs <+:
                  PathElems.branches π'.projs ∨
                PathElems.branches π'.projs <+:
                  PathElems.branches π.projs := by
            exact Or.inl (hbranches ▸ List.prefix_refl _)
          have hcomparable :=
            hinner.comparable_of_branches_comparable
              hinner' hbranchComparable
          have hprojs :=
            Read.mutLoan_paths_eq_of_comparable
              hinner hinner' hcomparable
          exact congrArg₂ BC.Path.mk hpos.symm hprojs

theorem EnvRead.mutBorrow_paths_eq_of_trace
    {Ω : Env} {π π' : BC.Path} {ℓ : LoanId}
    {α₀ α'₀ : Lifetime} {α α' : Option Lifetime}
    {τ_p τ'_p : BC.Value} {v_c v'_c : Value}
    (hread : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v_c))
    (hread' : EnvRead Ω π' (.mutBorrow ℓ α'₀ α' τ'_p v'_c))
    (hpos : π.pos = π'.pos)
    (htrace :
      PathElems.borrowTrace π'.projs =
        PathElems.borrowTrace π.projs) :
    π' = π := by
  cases hread with
  | @base source hlook hinner =>
      cases hread' with
      | @base source' hlook' hinner' =>
          rw [hpos] at hlook
          rw [hlook'] at hlook
          injection hlook with hsource
          subst source'
          have hbranches :=
            PathElems.branches_eq_of_borrowTrace_eq htrace
          have hbranchComparable :
              PathElems.branches π.projs <+:
                  PathElems.branches π'.projs ∨
                PathElems.branches π'.projs <+:
                  PathElems.branches π.projs := by
            exact Or.inl (hbranches.symm ▸ List.prefix_refl _)
          have hcomparable :=
            hinner.comparable_of_branches_comparable
              hinner' hbranchComparable
          have hprojs :=
            Read.mutBorrow_paths_eq_of_comparable_trace
              hinner hinner' hcomparable htrace
          exact congrArg₂ BC.Path.mk hpos.symm hprojs

theorem Subtype.forall₂_refl {Δ : TyVarCtx} {Γ : BC.LftCtx} (Λ : Finset LoanId) :
    ∀ bindings : List (TypedBinder × Value),
      List.Forall₂
        (fun p p' => p.1 = p'.1 ∧ Subtype D Δ Γ Λ p.2 p'.2)
        bindings bindings
  | [] => .nil
  | _ :: bindings =>
      .cons ⟨rfl, .refl rfl⟩ (Subtype.forall₂_refl Λ bindings)

theorem EnvSubtype.update {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {b : TypedBinder} {v out : Value}
    (hget : Ω.bindings[i]? = some (b, v))
    (hsub : Subtype D Δ Γ Ω.loanSet v out) :
    EnvSubtype D Δ Γ Ω (Ω.update i out) := by
  have key : ∀ {bindings : List (TypedBinder × Value)}
      {i : Nat} {b : TypedBinder} {v out : Value},
      bindings[i]? = some (b, v) →
      Subtype D Δ Γ Ω.loanSet v out →
      List.Forall₂
        (fun p p' =>
          p.1 = p'.1 ∧ Subtype D Δ Γ Ω.loanSet p.2 p'.2)
        bindings (bindings.set i (b, out)) := by
    intro bindings
    induction bindings with
    | nil =>
        intro i
        simp
    | cons head tail ih =>
        intro i b v out hget hsub
        cases i with
        | zero =>
            simp only [List.getElem?_cons_zero,
              Option.some.injEq] at hget
            subst head
            simp only [List.set_cons_zero]
            exact .cons ⟨rfl, hsub⟩
              (Subtype.forall₂_refl Ω.loanSet tail)
        | succ i =>
            simp only [List.getElem?_cons_succ] at hget
            simp only [List.set_cons_succ]
            exact .cons ⟨rfl, .refl rfl⟩ (ih hget hsub)
  unfold EnvSubtype
  cases Ω with
  | mk bindings =>
      unfold Env.update
      simp only [hget]
      exact key hget hsub

theorem Env.update_prefix_head
    (pre tail : List (TypedBinder × Value))
    (b : TypedBinder) (v out : Value) :
    (⟨pre ++ (b, v) :: tail⟩ : Env).update pre.length out =
      ⟨pre ++ (b, out) :: tail⟩ := by
  unfold Env.update
  simp

def BindingRetargets (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (source target : TypedBinder × Value) : Prop :=
  source.1 = target.1 ∧
  (source.1.binder = .anon → source.2 = target.2) ∧
  Subtype D Δ Γ Ω.loanSet source.2 target.2 ∧
  Value.AllValidLifetimes Γ target.2 ∧
  Value.WellFormed D Δ Γ target.2 ∧
  target.2.MutLoanLinked D Δ Γ ∧
  target.2.MutBorrowLinked D Δ Γ Ω ∧
  target.2.SharedBorrowLinked D Δ Γ Ω

inductive RetargetedBindings (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Finset LoanId →
    List (TypedBinder × Value) →
    List (TypedBinder × Value) → Prop where
  | nil {Λ : Finset LoanId} :
      RetargetedBindings D Δ Γ Ω Λ [] []
  | anon {Λ : Finset LoanId}
      {source target : TypedBinder × Value}
      {sourceTail targetTail : List (TypedBinder × Value)} :
      source.1.binder = .anon →
      BindingRetargets D Δ Γ Ω source target →
      RetargetedBindings D Δ Γ Ω Λ sourceTail targetTail →
      RetargetedBindings D Δ Γ Ω Λ
        (source :: sourceTail) (target :: targetTail)
  | named {Λ : Finset LoanId}
      {source target : TypedBinder × Value}
      {sourceTail targetTail : List (TypedBinder × Value)}
      {x : String} :
      source.1.binder = .named x →
      BindingRetargets D Δ Γ Ω source target →
      Subtype D Δ Γ Λ source.2 target.2 →
      RetargetedBindings D Δ Γ Ω (Λ ∪ target.2.loanSet)
        sourceTail targetTail →
      RetargetedBindings D Δ Γ Ω Λ
        (source :: sourceTail) (target :: targetTail)

private theorem RetargetedBindings.forall₂ {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {Λ : Finset LoanId}
    {source target : List (TypedBinder × Value)}
    (h : RetargetedBindings D Δ Γ Ω Λ source target) :
    List.Forall₂ (BindingRetargets D Δ Γ Ω) source target := by
  induction h with
  | nil => exact .nil
  | anon _ hhead _ ih => exact .cons hhead ih
  | named _ hhead _ _ ih => exact .cons hhead ih

def BindingsSharedLoanUnique
    (bindings : List (TypedBinder × Value)) : Prop :=
  ∀ {i i' : Nat} {source target : TypedBinder × Value}
    {Q Q' : BC.PathElems} {ℓ : LoanId}
    {α α' : Option Lifetime} {v v' : Value},
    bindings[i]? = some source →
    bindings[i']? = some target →
    Read source.2 Q (.shrLoan ℓ α v) →
    Read target.2 Q' (.shrLoan ℓ α' v') →
    i' = i ∧ Q' = Q

private theorem RetargetedBindings.sharedLoanOriginOrFresh {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {Λ : Finset LoanId}
    {source target : List (TypedBinder × Value)}
    (h : RetargetedBindings D Δ Γ Ω Λ source target)
    {i : Nat} {targetBinding : TypedBinder × Value}
    {Q : BC.PathElems} {ℓ : LoanId} {α : Option Lifetime}
    {v : Value}
    (hget : target[i]? = some targetBinding)
    (hread : Read targetBinding.2 Q (.shrLoan ℓ α v)) :
    (∃ (sourceBinding : TypedBinder × Value)
        (Q₀ : BC.PathElems) (β : Option Lifetime) (w : Value),
      source[i]? = some sourceBinding ∧
      Read sourceBinding.2 Q₀ (.shrLoan ℓ β w) ∧
      PathElems.branches Q₀ = PathElems.branches Q) ∨
    ℓ ∉ Λ := by
  induction h generalizing i targetBinding Q ℓ α v with
  | nil =>
      simp at hget
  | @anon Λ sourceHead targetHead sourceTail targetTail
      hanon hhead htail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst targetBinding
          unfold BindingRetargets at hhead
          have hsourceAnon : sourceHead.1.binder = .anon := hanon
          have hvalue : sourceHead.2 = targetHead.2 :=
            hhead.2.1 hsourceAnon
          exact Or.inl ⟨sourceHead, Q, α, v, rfl,
            hvalue ▸ hread, rfl⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          exact ih hget hread
  | @named Λ sourceHead targetHead sourceTail targetTail
      x hnamed hhead hsub htail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst targetBinding
          rcases hsub.sharedLoanOriginOrFresh hread with
            ⟨Q₀, β, w, hsource, hbranches⟩ | hfresh
          · exact Or.inl ⟨sourceHead, Q₀, β, w,
              rfl, hsource, hbranches⟩
          · exact Or.inr hfresh
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          rcases ih hget hread with horigin | hfresh
          · rcases horigin with
              ⟨sourceBinding, Q₀, β, w,
                hsourceGet, hsourceRead, hbranches⟩
            exact Or.inl ⟨sourceBinding, Q₀, β, w,
              by
                simp only [List.getElem?_cons_succ]
                exact hsourceGet,
              hsourceRead, hbranches⟩
          · exact Or.inr (fun hmem =>
              hfresh (Finset.mem_union_left _ hmem))

private theorem RetargetedBindings.getElem?_source {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {Λ : Finset LoanId}
    {source target : List (TypedBinder × Value)}
    (h : RetargetedBindings D Δ Γ Ω Λ source target) :
    ∀ {i : Nat} {sourceBinding : TypedBinder × Value},
      source[i]? = some sourceBinding →
      ∃ (targetBinding : TypedBinder × Value)
        (Λ' : Finset LoanId),
        target[i]? = some targetBinding ∧
        BindingRetargets D Δ Γ Ω sourceBinding targetBinding ∧
        Subtype D Δ Γ Λ' sourceBinding.2 targetBinding.2 := by
  intro i sourceBinding hget
  induction h generalizing i sourceBinding with
  | nil =>
      simp at hget
  | @anon Λ sourceHead targetHead sourceTail targetTail
      hanon hhead htail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst sourceBinding
          exact ⟨targetHead, Ω.loanSet, rfl, hhead,
            hhead.2.2.1⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          obtain ⟨targetBinding, Λ', htarget,
              hrel, hsub⟩ := ih hget
          exact ⟨targetBinding, Λ',
            by
              simp only [List.getElem?_cons_succ]
              exact htarget,
            hrel, hsub⟩
  | @named Λ sourceHead targetHead sourceTail targetTail
      x hnamed hhead hsub htail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst sourceBinding
          exact ⟨targetHead, Λ, rfl, hhead, hsub⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          obtain ⟨targetBinding, Λ', htarget,
              hrel, hsub'⟩ := ih hget
          exact ⟨targetBinding, Λ',
            by
              simp only [List.getElem?_cons_succ]
              exact htarget,
            hrel, hsub'⟩

private theorem RetargetedBindings.sharedLoanUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {Λ : Finset LoanId}
    {source target : List (TypedBinder × Value)}
    (h : RetargetedBindings D Δ Γ Ω Λ source target)
    (hsource : BindingsSharedLoanUnique source)
    (hloans : ∀ p ∈ source, p.2.loanSet ⊆ Λ) :
    BindingsSharedLoanUnique target := by
  induction h with
  | nil =>
      intro i i' sourceBinding targetBinding
        Q Q' ℓ α α' v v' hget
      simp at hget
  | @anon Λ sourceHead targetHead sourceTail targetTail
      hanon hhead htail ih =>
      have hsourceHeadUnique : sourceHead.2.SharedLoanUnique := by
        intro Q Q' ℓ α α' v v' hread hread'
        exact (hsource
          (i := 0) (i' := 0)
          (source := sourceHead) (target := sourceHead)
          rfl rfl hread hread').2
      have hsourceTailUnique :
          BindingsSharedLoanUnique sourceTail := by
        intro i i' sourceBinding targetBinding
          Q Q' ℓ α α' v v' hget hget' hread hread'
        have hresult := hsource
          (i := i + 1) (i' := i' + 1)
          (source := sourceBinding) (target := targetBinding)
          (by simpa using hget)
          (by simpa using hget')
          hread hread'
        exact ⟨Nat.succ.inj hresult.1, hresult.2⟩
      have hloansTail :
          ∀ p ∈ sourceTail, p.2.loanSet ⊆ Λ := by
        intro p hp
        exact hloans p (List.mem_cons_of_mem _ hp)
      have htargetTailUnique :
          BindingsSharedLoanUnique targetTail := by
        intro i i' sourceBinding targetBinding
          Q Q' ℓ α α' v v' hget hget' hread hread'
        exact (ih hsourceTailUnique hloansTail)
          hget hget' hread hread'
      unfold BindingRetargets at hhead
      have hheadValue : sourceHead.2 = targetHead.2 :=
        hhead.2.1 hanon
      intro i i' sourceBinding targetBinding
        Q Q' ℓ α α' v v' hget hget' hread hread'
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst sourceBinding
          cases i' with
          | zero =>
              simp only [List.getElem?_cons_zero,
                Option.some.injEq] at hget'
              subst targetBinding
              exact ⟨rfl, hsourceHeadUnique
                (hheadValue ▸ hread) (hheadValue ▸ hread')⟩
          | succ i' =>
              simp only [List.getElem?_cons_succ] at hget'
              rcases htail.sharedLoanOriginOrFresh
                  hget' hread' with
                ⟨sourceTailBinding, R, β, w,
                  hsourceGet, hsourceRead, hbranches⟩ | hfresh
              · have hresult := hsource
                  (i := 0) (i' := i' + 1)
                  (source := sourceHead)
                  (target := sourceTailBinding)
                  rfl (by simpa using hsourceGet)
                  (hheadValue ▸ hread) hsourceRead
                simp at hresult
              · have hmem : ℓ ∈ sourceHead.2.loanSet :=
                  (hheadValue ▸ hread).sharedLoan_mem_loanSet
                exact (hfresh
                  (hloans sourceHead List.mem_cons_self hmem)).elim
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          cases i' with
          | zero =>
              simp only [List.getElem?_cons_zero,
                Option.some.injEq] at hget'
              subst targetBinding
              rcases htail.sharedLoanOriginOrFresh
                  hget hread with
                ⟨sourceTailBinding, R, β, w,
                  hsourceGet, hsourceRead, hbranches⟩ | hfresh
              · have hresult := hsource
                  (i := i + 1) (i' := 0)
                  (source := sourceTailBinding)
                  (target := sourceHead)
                  (by simpa using hsourceGet) rfl
                  hsourceRead (hheadValue ▸ hread')
                simp at hresult
              · have hmem : ℓ ∈ sourceHead.2.loanSet :=
                  (hheadValue ▸ hread').sharedLoan_mem_loanSet
                exact (hfresh
                  (hloans sourceHead List.mem_cons_self hmem)).elim
          | succ i' =>
              simp only [List.getElem?_cons_succ] at hget'
              have hresult := htargetTailUnique
                hget hget' hread hread'
              exact ⟨congrArg Nat.succ hresult.1, hresult.2⟩
  | @named Λ sourceHead targetHead sourceTail targetTail
      x hnamed hhead hsub htail ih =>
      have hsourceHeadUnique : sourceHead.2.SharedLoanUnique := by
        intro Q Q' ℓ α α' v v' hread hread'
        exact (hsource
          (i := 0) (i' := 0)
          (source := sourceHead) (target := sourceHead)
          rfl rfl hread hread').2
      have hsourceTailUnique :
          BindingsSharedLoanUnique sourceTail := by
        intro i i' sourceBinding targetBinding
          Q Q' ℓ α α' v v' hget hget' hread hread'
        have hresult := hsource
          (i := i + 1) (i' := i' + 1)
          (source := sourceBinding) (target := targetBinding)
          (by simpa using hget)
          (by simpa using hget')
          hread hread'
        exact ⟨Nat.succ.inj hresult.1, hresult.2⟩
      have hloansTail :
          ∀ p ∈ sourceTail,
            p.2.loanSet ⊆ Λ ∪ targetHead.2.loanSet := by
        intro p hp
        exact Finset.Subset.trans
          (hloans p (List.mem_cons_of_mem _ hp))
          Finset.subset_union_left
      have htargetTailUnique :
          BindingsSharedLoanUnique targetTail := by
        intro i i' sourceBinding targetBinding
          Q Q' ℓ α α' v v' hget hget' hread hread'
        exact (ih hsourceTailUnique hloansTail)
          hget hget' hread hread'
      have htargetHeadUnique : targetHead.2.SharedLoanUnique :=
        hsub.sharedLoanUnique_of_retarget hsourceHeadUnique
      intro i i' sourceBinding targetBinding
        Q Q' ℓ α α' v v' hget hget' hread hread'
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst sourceBinding
          cases i' with
          | zero =>
              simp only [List.getElem?_cons_zero,
                Option.some.injEq] at hget'
              subst targetBinding
              exact ⟨rfl, htargetHeadUnique hread hread'⟩
          | succ i' =>
              simp only [List.getElem?_cons_succ] at hget'
              rcases hsub.sharedLoanOriginOrFresh hread with
                ⟨R₀, β₀, w₀, hsourceHeadRead, hbranches₀⟩ |
                  hfreshHead
              · rcases htail.sharedLoanOriginOrFresh
                    hget' hread' with
                  ⟨sourceTailBinding, R₁, β₁, w₁,
                    hsourceGet, hsourceTailRead, hbranches₁⟩ |
                    hfreshTail
                · have hresult := hsource
                    (i := 0) (i' := i' + 1)
                    (source := sourceHead)
                    (target := sourceTailBinding)
                    rfl (by simpa using hsourceGet)
                    hsourceHeadRead hsourceTailRead
                  simp at hresult
                · exact (hfreshTail
                    (Finset.mem_union_right _
                      hread.sharedLoan_mem_loanSet)).elim
              · rcases htail.sharedLoanOriginOrFresh
                    hget' hread' with
                  ⟨sourceTailBinding, R₁, β₁, w₁,
                    hsourceGet, hsourceTailRead, hbranches₁⟩ |
                    hfreshTail
                · have hmem : ℓ ∈ Λ :=
                    hloans sourceTailBinding
                      (List.mem_cons_of_mem _
                        (List.mem_of_getElem? hsourceGet))
                      hsourceTailRead.sharedLoan_mem_loanSet
                  exact (hfreshHead hmem).elim
                · exact (hfreshTail
                    (Finset.mem_union_right _
                      hread.sharedLoan_mem_loanSet)).elim
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          cases i' with
          | zero =>
              simp only [List.getElem?_cons_zero,
                Option.some.injEq] at hget'
              subst targetBinding
              rcases hsub.sharedLoanOriginOrFresh hread' with
                ⟨R₀, β₀, w₀, hsourceHeadRead, hbranches₀⟩ |
                  hfreshHead
              · rcases htail.sharedLoanOriginOrFresh
                    hget hread with
                  ⟨sourceTailBinding, R₁, β₁, w₁,
                    hsourceGet, hsourceTailRead, hbranches₁⟩ |
                    hfreshTail
                · have hresult := hsource
                    (i := i + 1) (i' := 0)
                    (source := sourceTailBinding)
                    (target := sourceHead)
                    (by simpa using hsourceGet) rfl
                    hsourceTailRead hsourceHeadRead
                  simp at hresult
                · exact (hfreshTail
                    (Finset.mem_union_right _
                      hread'.sharedLoan_mem_loanSet)).elim
              · rcases htail.sharedLoanOriginOrFresh
                    hget hread with
                  ⟨sourceTailBinding, R₁, β₁, w₁,
                    hsourceGet, hsourceTailRead, hbranches₁⟩ |
                    hfreshTail
                · have hmem : ℓ ∈ Λ :=
                    hloans sourceTailBinding
                      (List.mem_cons_of_mem _
                        (List.mem_of_getElem? hsourceGet))
                      hsourceTailRead.sharedLoan_mem_loanSet
                  exact (hfreshHead hmem).elim
                · exact (hfreshTail
                    (Finset.mem_union_right _
                      hread'.sharedLoan_mem_loanSet)).elim
          | succ i' =>
              simp only [List.getElem?_cons_succ] at hget'
              have hresult := htargetTailUnique
                hget hget' hread hread'
              exact ⟨congrArg Nat.succ hresult.1, hresult.2⟩

private theorem Env.WellFormed.bindingsSharedLoanUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (h : Env.WellFormed D Δ Γ Ω) :
    BindingsSharedLoanUnique Ω.bindings := by
  intro i i' source target Q Q' ℓ α α' v v'
    hget hget' hread hread'
  have hlook : Ω.lookup i = some source.2 := by
    unfold Env.lookup
    rw [hget]
    rfl
  have hlook' : Ω.lookup i' = some target.2 := by
    unfold Env.lookup
    rw [hget']
    rfl
  have heq := h.slUnique
    (EnvRead.base (π := ⟨i, Q⟩) hlook hread)
    (EnvRead.base (π := ⟨i', Q'⟩) hlook' hread')
  exact ⟨congrArg BC.Path.pos heq,
    congrArg BC.Path.projs heq⟩

private theorem Env.bindingLoanSet_subset
    {Ω : Env} {p : TypedBinder × Value}
    (hp : p ∈ Ω.bindings) :
    p.2.loanSet ⊆ Ω.loanSet := by
  intro ℓ hℓ
  simp only [Env.loanSet, Env.loans, Value.loanSet,
    List.mem_toFinset] at hℓ ⊢
  exact List.mem_flatMap.mpr ⟨p, hp, hℓ⟩

theorem RetargetedBindings.envSharedLoanUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (h : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings) :
    ∀ {π π' : BC.Path} {ℓ : LoanId}
      {α α' : Option Lifetime} {v v' : Value},
      EnvRead Ω' π (.shrLoan ℓ α v) →
      EnvRead Ω' π' (.shrLoan ℓ α' v') →
      π' = π := by
  have htargetUnique : BindingsSharedLoanUnique Ω'.bindings :=
    h.sharedLoanUnique
      hwf.toWellFormed.bindingsSharedLoanUnique
      (fun p hp => Env.bindingLoanSet_subset hp)
  intro π π' ℓ α α' v v' hread hread'
  cases hread with
  | @base source hlook hinner =>
      cases hread' with
      | @base target hlook' hinner' =>
          obtain ⟨sourceBinding, hsourceGet, hsourceValue⟩ :=
            Option.map_eq_some_iff.mp hlook
          obtain ⟨targetBinding, htargetGet, htargetValue⟩ :=
            Option.map_eq_some_iff.mp hlook'
          rw [← hsourceValue] at hinner
          rw [← htargetValue] at hinner'
          have hresult := htargetUnique
            hsourceGet htargetGet hinner hinner'
          exact congrArg₂ BC.Path.mk hresult.1 hresult.2

private theorem retargetBindingsAux {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (pre suffix : List (TypedBinder × Value))
    (targets : List (String × BC.Value))
    (Λ : Finset LoanId)
    (hD : D.WellFormed)
    (hΩΛ : Ω.loanSet ⊆ Λ)
    (hbindings : Ω.bindings = pre ++ suffix)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbc : List.Forall₂
      (fun p p' =>
        p.1 = p'.1 ∧ BC.Subtype D Δ.toBC Γ p.2 p'.2)
      (bindingsToBC suffix) targets)
    (hall : ∀ p ∈ targets, BC.Value.AllLive Γ p.2) :
    ∃ out,
      RetargetedBindings D Δ Γ Ω Λ suffix out ∧
      bindingsToBC out = targets := by
  induction suffix generalizing pre targets Λ with
  | nil =>
      simp only [bindingsToBC] at hbc
      cases hbc
      exact ⟨[], .nil, rfl⟩
  | cons head tail ih =>
      obtain ⟨b, v⟩ := head
      have hget : Ω.bindings[pre.length]? = some (b, v) := by
        rw [hbindings]
        simp
      have hread : EnvRead Ω ⟨pre.length, []⟩ v :=
        EnvRead.base (by
          unfold Env.lookup
          rw [hget]
          rfl) (Read.base rfl rfl)
      have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.1.1
      have hal_v : Value.AllValidLifetimes Γ v :=
        hwf.allLive_of_envRead hread
      have hwt_v : Value.WellFormed D Δ Γ v :=
        hwf.wellTyped_of_envRead hread
      have hmut_v : v.MutLoanLinked D Δ Γ :=
        hwt_v.mutLoanLinked
      have hborrow_v : v.MutBorrowLinked D Δ Γ Ω :=
        hwf.mutBorrowLinked_of_envRead hread
      have hshared_v : v.SharedBorrowLinked D Δ Γ Ω :=
        hwf.sharedBorrowLinked_of_envRead hread
      cases hb : b.binder with
      | anon =>
          have hbc_tail : List.Forall₂
              (fun p p' =>
                p.1 = p'.1 ∧ BC.Subtype D Δ.toBC Γ p.2 p'.2)
              (bindingsToBC tail) targets := by
            simpa [bindingsToBC, hb] using hbc
          have hbindings_tail :
              Ω.bindings = (pre ++ [(b, v)]) ++ tail := by
            simpa [List.append_assoc] using hbindings
          obtain ⟨out, hout, hto⟩ :=
            ih (pre ++ [(b, v)]) targets Λ hΩΛ hbindings_tail
              hbc_tail hall
          exact ⟨(b, v) :: out,
            .anon hb
              ⟨rfl, fun _ => rfl, .refl rfl, hal_v, hwt_v,
                hmut_v, hborrow_v, hshared_v⟩ hout,
            by simpa [bindingsToBC, hb] using hto⟩
      | named x =>
          simp only [bindingsToBC, List.filterMap_cons, hb] at hbc
          change List.Forall₂ _
            ((x, v.toBC) :: bindingsToBC tail) targets at hbc
          cases hbc with
          | cons hhead htail =>
              rename_i target targets
              obtain ⟨x', τ'⟩ := target
              obtain ⟨hx, hsub⟩ := hhead
              have hx' : x = x' := by
                simpa using hx
              subst x'
              have hal_target : BC.Value.AllLive Γ τ' :=
                hall (x, τ') (by simp)
              obtain ⟨out, hsub_out, hto_out, hal_out,
                  hwt_out, hmut_out, hborrow_out, hshared_out⟩ :=
                BorrowCheck.LLBCA.BC.Subtype.retargetValue
                  hwf.lftWf hsub hwf
                  (ToBC.total (v := v) (by
        consindexed)) hal_v hwt_v hborrow_v hshared_v
                  (Finset.Subset.trans hread.loanSet_subset hΩΛ)
                  hal_target hD
              have hsub_base : Subtype D Δ Γ Ω.loanSet v out :=
                hsub_out.narrowLoans hΩΛ
              have hbindings_tail :
                  Ω.bindings = (pre ++ [(b, v)]) ++ tail := by
                simpa [List.append_assoc] using hbindings
              have hall_tail : ∀ p ∈ targets,
                  BC.Value.AllLive Γ p.2 := by
                intro p hp
                exact hall p (by simp [hp])
              obtain ⟨out_tail, hout_tail, hto_tail⟩ :=
                ih (pre ++ [(b, v)]) targets
                  (Λ ∪ out.loanSet)
                  (Finset.Subset.trans hΩΛ
                    Finset.subset_union_left)
                  hbindings_tail htail hall_tail
              exact ⟨(b, out) :: out_tail,
                .named hb
                  ⟨rfl, (by simp [hb]), hsub_base, hal_out, hwt_out,
                    hmut_out, hborrow_out, hshared_out⟩
                  hsub_out hout_tail,
                by
                  simp only [bindingsToBC, List.filterMap_cons, hb]
                  change (x, out.toBC) :: bindingsToBC out_tail =
                    (x, τ') :: targets
                  rw [hto_out.toBC_eq, hto_tail]⟩

theorem Env.exists_retargeted {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.EnvSubtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.AllLive Γ Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω' : Env,
      RetargetedBindings D Δ Γ Ω Ω.loanSet
        Ω.bindings Ω'.bindings ∧
      Ω'.toBC = Ω_r' := by
  cases Ω_r' with
  | mk targets =>
      change List.Forall₂
        (fun p p' =>
          p.1 = p'.1 ∧ BC.Subtype D Δ.toBC Γ p.2 p'.2)
        (bindingsToBC Ω.bindings) targets at hsub
      obtain ⟨out, hout, hto⟩ :=
        retargetBindingsAux [] Ω.bindings targets Ω.loanSet hD
          Finset.Subset.rfl (by simp) hinv hsub hall
      exact ⟨⟨out⟩, hout,
        congrArg BC.Env.mk hto⟩

private theorem BindingRetargets.envSubtype {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings) :
    EnvSubtype D Δ Γ Ω Ω' := by
  unfold EnvSubtype
  exact h.imp (fun _ _ hhead =>
    ⟨hhead.1, hhead.2.2.1⟩)

private theorem BindingRetargets.bindingsWf {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {source targets : List (TypedBinder × Value)}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) source targets) :
    ∀ p ∈ targets, p.2.WellFormed D Δ Γ := by
  induction h with
  | nil =>
      intro p hp
      simp at hp
  | cons hhead _ ih =>
      intro p hp
      rcases List.mem_cons.mp hp with hp | hp
      · subst p
        exact hhead.2.2.2.2.1
      · exact ih p hp

private theorem BindingRetargets.allValidLifetimes {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env}
    {source targets : List (TypedBinder × Value)}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) source targets) :
    ∀ p ∈ targets, Value.AllValidLifetimes Γ p.2 := by
  induction h with
  | nil =>
      intro p hp
      simp at hp
  | cons hhead _ ih =>
      intro p hp
      rcases List.mem_cons.mp hp with hp | hp
      · subst p
        exact hhead.2.2.2.1
      · exact ih p hp

private theorem BindingRetargets.anonDroppable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env}
    {source targets : List (TypedBinder × Value)}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) source targets)
    (hdrop : ∀ {b : TypedBinder} {v : Value},
      (b, v) ∈ source → b.binder = .anon →
      Forgettable D Δ Γ false v) :
    ∀ {b : TypedBinder} {v : Value},
      (b, v) ∈ targets → b.binder = .anon →
      Forgettable D Δ Γ false v := by
  induction h with
  | nil =>
      intro b v hmem
      simp at hmem
  | @cons sourceHead targetHead sourceTail targetTail
      hhead htail ih =>
      obtain ⟨sourceBinder, sourceValue⟩ := sourceHead
      obtain ⟨targetBinder, targetValue⟩ := targetHead
      unfold BindingRetargets at hhead
      change sourceBinder = targetBinder ∧ _ at hhead
      intro b v hmem hb
      rcases List.mem_cons.mp hmem with hheadMem | htailMem
      · injection hheadMem with hbinder hvalue
        subst hbinder
        subst hvalue
        have hsourceAnon : sourceBinder.binder = BC.Binder.anon := by
          rw [hhead.1]
          exact hb
        have hvalue : sourceValue = v :=
          hhead.2.1 hsourceAnon
        rw [← hvalue]
        exact hdrop (List.mem_cons_self) hsourceAnon
      · exact ih
          (fun hmem hAnon =>
            hdrop (List.mem_cons_of_mem _ hmem) hAnon)
          htailMem hb

private theorem BindingRetargets.getElem?_target {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env}
    {source targets : List (TypedBinder × Value)}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) source targets) :
    ∀ {i : Nat} {target : TypedBinder × Value},
      targets[i]? = some target →
      ∃ sourceBinding,
        source[i]? = some sourceBinding ∧
        BindingRetargets D Δ Γ Ω sourceBinding target := by
  induction h with
  | nil =>
      intro i target hget
      simp at hget
  | cons hhead _ ih =>
      intro i target hget
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst target
          exact ⟨_, rfl, hhead⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          obtain ⟨sourceBinding, hsource, hrel⟩ := ih hget
          exact ⟨sourceBinding, by
            simp only [List.getElem?_cons_succ]
            exact hsource, hrel⟩

private theorem BindingRetargets.getElem?_source {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env}
    {source targets : List (TypedBinder × Value)}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω) source targets) :
    ∀ {i : Nat} {sourceBinding : TypedBinder × Value},
      source[i]? = some sourceBinding →
      ∃ target,
        targets[i]? = some target ∧
        BindingRetargets D Δ Γ Ω sourceBinding target := by
  induction h with
  | nil =>
      intro i sourceBinding hget
      simp at hget
  | cons hhead _ ih =>
      intro i sourceBinding hget
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst sourceBinding
          exact ⟨_, rfl, hhead⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          obtain ⟨target, htarget, hrel⟩ := ih hget
          exact ⟨target, by
            simp only [List.getElem?_cons_succ]
            exact htarget, hrel⟩

theorem BindingRetargets.envRead_mutLoan_target (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwfΩ : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : BC.Path} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs)) :
    ∃ (π' : BC.Path) (vis' : Bool) (β : Lifetime) (τs' : List BC.Value),
      EnvRead Ω' π' (.mutLoan vis' ℓ α₀ β τ_f τs') ∧
      π'.pos = π.pos ∧
      PathElems.branches π'.projs =
        PathElems.branches π.projs ∧
      BC.LftLe Γ (some α) (some β) ∧
      BC.Subtype D Δ.toBC Γ (latestFuture τ_f τs)
        (latestFuture τ_f τs') := by
  cases hread with
  | @base source hlook hinner =>
      obtain ⟨sourceBinding, hsourceGet, hsourceValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨targetBinding, htargetGet, hrel⟩ :=
        BindingRetargets.getElem?_source h hsourceGet
      have htargetLook :
          Ω'.lookup π.pos = some targetBinding.2 := by
        unfold Env.lookup
        rw [htargetGet]
        rfl
      unfold BindingRetargets at hrel
      rw [hsourceValue] at hrel
      obtain ⟨Q', vis', β, τs', htarget, hbranches, hle, hsub⟩ :=
        hrel.2.2.1.mutLoanTarget hD
          (hsourceValue ▸
            hwfΩ sourceBinding (List.mem_of_getElem? hsourceGet)) hinner
      exact ⟨⟨π.pos, Q'⟩, vis', β, τs',
        EnvRead.base htargetLook htarget, rfl,
        hbranches, hle, hsub⟩

theorem BindingRetargets.envRead_mutLoan_origin (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwfΩ : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : BC.Path} {vis' : Bool} {ℓ : LoanId} {α₀ β : Lifetime}
    {τ_f : BC.Value} {τs' : List BC.Value}
    (hread : EnvRead Ω' π (.mutLoan vis' ℓ α₀ β τ_f τs')) :
    ∃ (π₀ : BC.Path) (vis : Bool) (α : Lifetime) (τs : List BC.Value),
      EnvRead Ω π₀ (.mutLoan vis ℓ α₀ α τ_f τs) ∧
      π₀.pos = π.pos ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs ∧
      BC.LftLe Γ (some α) (some β) ∧
      BC.Subtype D Δ.toBC Γ (latestFuture τ_f τs)
        (latestFuture τ_f τs') := by
  cases hread with
  | @base target hlook hinner =>
      obtain ⟨targetBinding, htargetGet, htargetValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨sourceBinding, hsourceGet, hrel⟩ :=
        BindingRetargets.getElem?_target h htargetGet
      have hsourceLook :
          Ω.lookup π.pos = some sourceBinding.2 := by
        unfold Env.lookup
        rw [hsourceGet]
        rfl
      unfold BindingRetargets at hrel
      rw [htargetValue] at hrel
      obtain ⟨Q₀, vis, α, τs, hsource, hbranches, hle, hsub⟩ :=
        hrel.2.2.1.mutLoanOrigin hD
          (hwfΩ sourceBinding (List.mem_of_getElem? hsourceGet)) hinner
      exact ⟨⟨π.pos, Q₀⟩, vis, α, τs,
        EnvRead.base hsourceLook hsource, rfl,
        hbranches, hle, hsub⟩

theorem BindingRetargets.envRead_mutBorrow_target (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwfΩ : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : BC.Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value}
    (hread : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v_c)) :
    ∃ (π' : BC.Path) (β : Option Lifetime)
      (τ'_p : BC.Value) (v'_c : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ β τ'_p v'_c) ∧
      π'.pos = π.pos ∧
      PathElems.borrowTrace π'.projs =
        PathElems.borrowTrace π.projs ∧
      PathElems.branches π'.projs =
        PathElems.branches π.projs ∧
      BC.LftGe Γ α β ∧ BC.Subtype D Δ.toBC Γ τ'_p τ_p ∧
      SubtypeSteps D Δ Γ v_c v'_c := by
  cases hread with
  | @base source hlook hinner =>
      obtain ⟨sourceBinding, hsourceGet, hsourceValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨targetBinding, htargetGet, hrel⟩ :=
        BindingRetargets.getElem?_source h hsourceGet
      have htargetLook :
          Ω'.lookup π.pos = some targetBinding.2 := by
        unfold Env.lookup
        rw [htargetGet]
        rfl
      unfold BindingRetargets at hrel
      rw [hsourceValue] at hrel
      obtain ⟨Q', β, τ'_p, v'_c, htarget,
          htrace, hle, hsub, hsteps⟩ :=
        hrel.2.2.1.mutBorrowTarget hD
          (hsourceValue ▸
            hwfΩ sourceBinding (List.mem_of_getElem? hsourceGet)) hinner
      have hbranches :=
        PathElems.branches_eq_of_borrowTrace_eq htrace
      exact ⟨⟨π.pos, Q'⟩, β, τ'_p, v'_c,
        EnvRead.base htargetLook htarget, rfl,
        htrace, hbranches, hle, hsub, hsteps⟩

theorem BindingRetargets.envRead_mutBorrow_origin {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : BC.Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value}
    (hread : EnvRead Ω' π (.mutBorrow ℓ α₀ α τ_p v_c)) :
    ∃ (π₀ : BC.Path) (β₀ : Lifetime)
      (β : Option Lifetime) (σ_p : BC.Value) (w_c : Value),
      EnvRead Ω π₀ (.mutBorrow ℓ β₀ β σ_p w_c) ∧
      π₀.pos = π.pos ∧
      PathElems.borrowTrace π₀.projs =
        PathElems.borrowTrace π.projs ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs := by
  cases hread with
  | @base target hlook hinner =>
      obtain ⟨targetBinding, htargetGet, htargetValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨sourceBinding, hsourceGet, hrel⟩ :=
        BindingRetargets.getElem?_target h htargetGet
      have hsourceLook :
          Ω.lookup π.pos = some sourceBinding.2 := by
        unfold Env.lookup
        rw [hsourceGet]
        rfl
      unfold BindingRetargets at hrel
      rw [htargetValue] at hrel
      obtain ⟨Q₀, β₀, β, σ_p, w_c,
          hsource, htrace⟩ :=
        hrel.2.2.1.mutBorrowOrigin hinner
      have hbranches :=
        PathElems.branches_eq_of_borrowTrace_eq htrace
      exact ⟨⟨π.pos, Q₀⟩, β₀, β, σ_p, w_c,
        EnvRead.base hsourceLook hsource, rfl,
        htrace, hbranches⟩

theorem BindingRetargets.envRead_sharedLoan_origin_or_fresh {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : BC.Path} {ℓ : LoanId} {α : Option Lifetime}
    {v_inner : Value}
    (hread : EnvRead Ω' π (.shrLoan ℓ α v_inner)) :
    (∃ (π₀ : BC.Path) (β : Option Lifetime) (w_inner : Value),
      EnvRead Ω π₀ (.shrLoan ℓ β w_inner) ∧
      π₀.pos = π.pos ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs) ∨
    ℓ ∉ Ω.loanSet := by
  cases hread with
  | @base target hlook hinner =>
      obtain ⟨targetBinding, htargetGet, htargetValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨sourceBinding, hsourceGet, hrel⟩ :=
        BindingRetargets.getElem?_target h htargetGet
      have hsourceLook :
          Ω.lookup π.pos = some sourceBinding.2 := by
        unfold Env.lookup
        rw [hsourceGet]
        rfl
      unfold BindingRetargets at hrel
      rw [htargetValue] at hrel
      rcases hrel.2.2.1.sharedLoanOriginOrFresh hinner with
        ⟨Q₀, β, w_inner, hsource, hbranches⟩ | hfresh
      · exact Or.inl ⟨⟨π.pos, Q₀⟩, β, w_inner,
          EnvRead.base hsourceLook hsource, rfl, hbranches⟩
      · exact Or.inr hfresh

theorem BindingRetargets.envRead_sharedBorrow_origin (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwfΩ : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : BC.Path} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {β : Option Lifetime} {τ' : BC.Value}
    (hread : EnvRead Ω' π
      (.shrBorrow ℓ P α₀ τ₀ β τ')) :
    ∃ (π₀ : BC.Path) (α : Option Lifetime) (τ : BC.Value),
      EnvRead Ω π₀ (.shrBorrow ℓ P α₀ τ₀ α τ) ∧
      π₀.pos = π.pos ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs ∧
      BC.LftLe Γ β α ∧
      BC.SharedSubtype D Δ.toBC Γ τ τ' := by
  cases hread with
  | @base target hlook hinner =>
      obtain ⟨targetBinding, htargetGet, htargetValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨sourceBinding, hsourceGet, hrel⟩ :=
        BindingRetargets.getElem?_target h htargetGet
      have hsourceLook :
          Ω.lookup π.pos = some sourceBinding.2 := by
        unfold Env.lookup
        rw [hsourceGet]
        rfl
      unfold BindingRetargets at hrel
      rw [htargetValue] at hrel
      obtain ⟨Q₀, α, τ, hsource, hbranches,
          hle, hsub⟩ :=
        hrel.2.2.1.sharedBorrowOrigin hD
          (hwfΩ sourceBinding (List.mem_of_getElem? hsourceGet)) hinner
      exact ⟨⟨π.pos, Q₀⟩, α, τ,
        EnvRead.base hsourceLook hsource, rfl,
        hbranches, hle, hsub⟩

theorem RetargetedBindings.envRead_sharedLoan_target {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {Λ : Finset LoanId}
    (hΓ : LftCtxWellFormed Γ)
    (h : RetargetedBindings D Δ Γ Ω Λ
      Ω.bindings Ω'.bindings)
    {π : BC.Path} {ℓ : LoanId}
    {α : Option Lifetime} {v_inner : Value}
    (hread : EnvRead Ω π (.shrLoan ℓ α v_inner))
    (husable : UsableSharedLifetime Γ α) :
    ∃ (π' : BC.Path) (β : Option Lifetime)
      (v'_inner : Value),
      EnvRead Ω' π' (.shrLoan ℓ β v'_inner) ∧
      π'.pos = π.pos ∧
      PathElems.branches π'.projs =
        PathElems.branches π.projs ∧
      BC.LftLe Γ α β ∧
      SubtypeSteps D Δ Γ v_inner v'_inner := by
  cases hread with
  | @base source hlook hinner =>
      obtain ⟨sourceBinding, hsourceGet, hsourceValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨targetBinding, Λ', htargetGet,
          hrel, hsub⟩ :=
        h.getElem?_source hsourceGet
      have htargetLook :
          Ω'.lookup π.pos = some targetBinding.2 := by
        unfold Env.lookup
        rw [htargetGet]
        rfl
      rw [hsourceValue] at hsub
      obtain ⟨Q', β, v'_inner, htarget,
          hbranches, hle, hsteps⟩ :=
        (hsub.sharedLoanTargets hΓ).read hinner husable
      exact ⟨⟨π.pos, Q'⟩, β, v'_inner,
        EnvRead.base htargetLook htarget, rfl,
        hbranches, hle, hsteps⟩

theorem PlaceEval.retargetEnv {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {Λ : Finset LoanId}
    (hΓ : LftCtxWellFormed Γ)
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hbindings : RetargetedBindings D Δ Γ Ω Λ
      Ω.bindings Ω'.bindings)
    {π π_out ρ : BC.Path} {v out : Value}
    {P : Projs} {capa : Capa}
    (hpe : PlaceEval Γ Ω π v P capa out π_out)
    (hroot : EnvRead Ω ρ v)
    (hcap : capa = .immut ∨ ∃ α, capa = .deref α)
    (pre' : BC.Path) :
    ∃ out' π',
      PlaceEval Γ Ω' pre' v P capa out' π' ∧
      SubtypeSteps D Δ Γ out out' := by
  induction hpe generalizing ρ pre' with
  | base hP hout =>
      exact ⟨_, pre', .base hP hout, .refl⟩
  | derefBox hv hP hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.derefBox rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.deref])
      exact ⟨out', π', .derefBox rfl hP hpe', hsteps⟩
  | derefMutBorrow hv hP hallow hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.deref])
      exact ⟨out', π',
        .derefMutBorrow rfl hP hallow hpe', hsteps⟩
  | derefMutBorrowDerefCapa hv hP hk hle hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.deref])
      exact ⟨out', π',
        .derefMutBorrowDerefCapa rfl hP hk hle hpe',
        hsteps⟩
  | @derefShrBorrow π π_out π_inner v v_l out
      ℓ P_b α₀ τ₀ α β τ P' P_k capa
      hv hloan hPk hallow hinner ih =>
      subst hv
      obtain ⟨π_l₀, π_a₀, β₀, v_l₀, v_a₀,
          hloan₀, hα₀β₀, hprefix₀, hrel₀⟩ :=
        hwf.sbToSl hroot
      have hloan₀' : EnvRead Ω π_l₀
          (.shrLoan ℓ β₀ v_l₀) := by
        simpa [Env.consAnonList] using hloan₀
      have hloan' : EnvRead (Env.consAnonList [] Ω) π_out
          (.shrLoan ℓ β v_l) := by
        simpa [Env.consAnonList] using hloan
      have hpath : π_l₀ = π_out :=
        (hwf.slUnique (π := π_l₀)
          (π' := π_out) hloan₀ hloan').symm
      subst π_out
      have hloanValue := EnvRead.det hloan₀' hloan
      injection hloanValue with hβ hvl
      subst β
      subst v_l
      have hall := hwf.allLive_of_envRead hroot
      have husable : UsableSharedLifetime Γ β₀ :=
        ⟨α₀, hall.1, hα₀β₀⟩
      obtain ⟨π_l', γ, v_l', hloan', hpos,
          hbranches, hβγ, hloanSteps⟩ :=
        hbindings.envRead_sharedLoan_target
          hΓ hloan₀ husable
      have hrootLoan := hloan₀'.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨mid, π_mid, hmid, hsteps₀⟩ :=
        ih hrootLoan hcap
          (π_l' ++ [BC.PathElem.loan])
      obtain ⟨out', π', hout, hsteps₁⟩ :=
        hloanSteps.placeEval_sameEnv hmid hcap
          (π_l' ++ [BC.PathElem.loan])
      exact ⟨out', π',
        .derefShrBorrow rfl hloan' hPk hallow hout,
        .trans hsteps₀ hsteps₁⟩
  | enterDeadMutBorrow hv hallow hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.deadMutBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.bot])
      exact ⟨out', π',
        .enterDeadMutBorrow rfl hallow hpe', hsteps⟩
  | enterDeadShrBorrow hv hallow hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.deadShrBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.bot])
      exact ⟨out', π',
        .enterDeadShrBorrow rfl hallow hpe', hsteps⟩
  | enterSharedLoan hv hk hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.loan])
      exact ⟨out', π',
        .enterSharedLoan rfl hk hpe', hsteps⟩
  | enterVirtualMutLoan hv hallow hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.loan])
      exact ⟨out', π',
        .enterVirtualMutLoan rfl hallow hpe', hsteps⟩
  | enterFakeMutLoan hv hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.fakeMutLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.loan])
      exact ⟨out', π',
        .enterFakeMutLoan rfl hpe', hsteps⟩
  | enterVirtualBottom hv hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.bot rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.bot])
      exact ⟨out', π',
        .enterVirtualBottom rfl hpe', hsteps⟩
  | @fieldTuple π₀ π₁ source component out vs index
      P₀ Q capa hv hlookup hP hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.fieldTuple rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.field _])
      exact ⟨out', π',
        .fieldTuple rfl hlookup hP hpe', hsteps⟩

  | fieldAdt hv hlookup hP hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.fieldAdt rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.field _])
      exact ⟨out', π',
        .fieldAdt rfl hlookup hP hpe', hsteps⟩

theorem PlaceEval.retarget_shared {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {Λ₀ Λ : Finset LoanId}
    (hΓ : LftCtxWellFormed Γ)
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hbindings : RetargetedBindings D Δ Γ Ω Λ₀
      Ω.bindings Ω'.bindings)
    {π π_out ρ : BC.Path} {v v' out : Value}
    {P : Projs} {capa : Capa}
    (hpe : PlaceEval Γ Ω π v P capa out π_out)
    (hroot : EnvRead Ω ρ v)
    (hcap : capa = .immut ∨ ∃ α, capa = .deref α)
    (hsub : Subtype D Δ Γ Λ v v')
    (pre' : BC.Path) :
    ∃ out' π',
      PlaceEval Γ Ω' pre' v' P capa out' π' ∧
      SubtypeSteps D Δ Γ out out' := by
  obtain ⟨mid, π_mid, hmid, hsteps₀⟩ :=
    hpe.retargetEnv hΓ hwf hbindings hroot hcap pre'
  obtain ⟨out', π', hout, hsteps₁⟩ :=
    hsub.placeEval_sameEnv hmid hcap pre'
  exact ⟨out', π', hout,
    .trans hsteps₀ hsteps₁⟩

theorem RetargetedBindings.sbToSl (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {Λ : Finset LoanId}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hbindings : RetargetedBindings D Δ Γ Ω Λ
      Ω.bindings Ω'.bindings) :
    ∀ {π_b' : BC.Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α' : Option Lifetime} {τ' : BC.Value},
      EnvRead Ω' π_b'
        (.shrBorrow ℓ P α₀ τ₀ α' τ') →
      ∃ (π_l' π_a' : BC.Path) (β' : Option Lifetime)
        (v_l' v_a' : Value),
        EnvRead Ω' π_l' (.shrLoan ℓ β' v_l') ∧
        BC.LftLe Γ (some α₀) β' ∧
        PlaceEval Γ Ω' (π_l' ++ [BC.PathElem.loan])
          v_l' P (.deref α₀) v_a' π_a' ∧
        SharedSubtypeVT D Δ Γ v_a' τ₀ := by
  intro π_b' ℓ P α₀ τ₀ α' τ' hborrow'
  have hpointwise :
      List.Forall₂ (BindingRetargets D Δ Γ Ω)
        Ω.bindings Ω'.bindings :=
    hbindings.forall₂
  obtain ⟨π_b, α, τ, hborrow, hposBorrow,
      hbranchesBorrow, hα'α, hττ'⟩ :=
    BindingRetargets.envRead_sharedBorrow_origin hD hwf.bindingsWf
      hpointwise hborrow'
  obtain ⟨π_l, π_a, β, v_l, v_a,
      hloan, hα₀β, hpe, hshared⟩ :=
    hwf.sbToSl hborrow
  have hallBorrow := hwf.allLive_of_envRead hborrow
  have husable : UsableSharedLifetime Γ β :=
    ⟨α₀, hallBorrow.1, hα₀β⟩
  obtain ⟨π_l', γ, v_l', hloan', hposLoan,
      hbranchesLoan, hβγ, hloanSteps⟩ :=
    hbindings.envRead_sharedLoan_target
      hwf.lftWf hloan husable
  have hrootLoan := hloan.append
    (Read.shrLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨mid, π_mid, hmid, hsteps₀⟩ :=
    hpe.retargetEnv hwf.lftWf hwf hbindings
      hrootLoan (Or.inr ⟨α₀, rfl⟩)
      (π_l' ++ [BC.PathElem.loan])
  obtain ⟨v_a', π_a', hpe', hsteps₁⟩ :=
    hloanSteps.placeEval_sameEnv hmid
      (Or.inr ⟨α₀, rfl⟩)
      (π_l' ++ [BC.PathElem.loan])
  have hsteps : SubtypeSteps D Δ Γ v_a v_a' :=
    .trans hsteps₀ hsteps₁
  obtain ⟨ρ_a, hread_a⟩ :=
    hpe.outputEnvRead hrootLoan
  have hwf_a := hwf.wellTyped_of_envRead hread_a
  have hshared' : SharedSubtypeVT D Δ Γ v_a' τ₀ :=
    hsteps.sharedSubtype hwf.declsWf hwf_a hshared
  exact ⟨π_l', π_a', γ, v_l', v_a',
    hloan', .trans hα₀β hβγ,
    hpe', hshared'⟩

theorem BindingRetargets.mlToMbData (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π_l' : BC.Path} {vis' : Bool} {ℓ : LoanId} {α_l₀ α_l' : Lifetime}
    {τ_f : BC.Value} {τs' : List BC.Value}
    (hloan' : EnvRead Ω' π_l'
      (.mutLoan vis' ℓ α_l₀ α_l' τ_f τs')) :
    ∃ (π_b' : BC.Path) (α_b₀ : Lifetime)
      (α_b' : Option Lifetime) (τ_p' : BC.Value)
      (v_c' : Value),
      EnvRead Ω' π_b'
        (.mutBorrow ℓ α_b₀ α_b' τ_p' v_c') ∧
      BC.Path.Disjoint π_l' π_b' ∧
      relatedMutb D Δ Γ α_l₀ α_b₀
        τ_f τ_p' := by
  obtain ⟨π_l, vis, α_l, τs, hloan, hposLoan,
      hbranchesLoan, _, _⟩ :=
    BindingRetargets.envRead_mutLoan_origin hD hwf.bindingsWf h hloan'
  obtain ⟨π_b, α_b₀, α_b, τ_p, v_c,
      hborrow, hdisjoint, hrelated⟩ :=
    hwf.mlToMb hloan
  obtain ⟨π_b', α_b', τ_p', v_c',
      hborrow', hposBorrow, _, hbranchesBorrow, _,
      hpromise, _⟩ :=
    BindingRetargets.envRead_mutBorrow_target hD hwf.bindingsWf h hborrow
  have hdisjoint' : BC.Path.Disjoint π_l' π_b' :=
    BC.Path.disjoint_of_transport hdisjoint hloan hborrow
      hposLoan.symm hposBorrow
      hbranchesLoan.symm hbranchesBorrow
  exact ⟨π_b', α_b₀, α_b', τ_p', v_c', hborrow',
    hdisjoint',
    hrelated.1,
    BC.Subtype.trans
      hpromise hrelated.2⟩

theorem BindingRetargets.mbToMlData (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π_b' : BC.Path} {ℓ : LoanId} {α_b₀ : Lifetime}
    {α_b' : Option Lifetime} {τ_p' : BC.Value} {v_c' : Value}
    (hborrow' : EnvRead Ω' π_b'
      (.mutBorrow ℓ α_b₀ α_b' τ_p' v_c')) :
    ∃ (π_l' : BC.Path) (vis' : Bool) (α_l₀ α_l' : Lifetime)
      (τ_f : BC.Value) (τs' : List BC.Value),
      EnvRead Ω' π_l'
        (.mutLoan vis' ℓ α_l₀ α_l' τ_f τs') ∧
      BC.Path.Disjoint π_l' π_b' ∧
      relatedMutb D Δ Γ α_l₀ α_b₀
        τ_f τ_p' := by
  obtain ⟨π_b, β₀, β, σ_p, w_c, hborrow,
      hposBorrow, _, hbranchesBorrow⟩ :=
    BindingRetargets.envRead_mutBorrow_origin h hborrow'
  obtain ⟨π_l₀, vis₀, γ₀, γ, σ_f, σs,
      hloan₀, hdisjoint₀, hrelated₀⟩ :=
    hwf.mbToMl hborrow
  cases hborrow' with
  | @base target hlook hinner =>
      obtain ⟨targetBinding, htargetGet, htargetValue⟩ :=
        Option.map_eq_some_iff.mp hlook
      obtain ⟨sourceBinding, _, hrel⟩ :=
        BindingRetargets.getElem?_target h htargetGet
      unfold BindingRetargets at hrel
      rw [htargetValue] at hrel
      obtain ⟨π_l, vis_l, α_l₀, α_l, τ_f, τs,
          hloan, hrelated⟩ :=
        hrel.2.2.2.2.2.2.1 hinner
      have hloanEq : π_l = π_l₀ :=
        hwf.mlUnique hloan₀ hloan
      rw [← hloanEq] at hdisjoint₀
      obtain ⟨π_l', vis_l', α_l', τs', hloan',
          hposLoan, hbranchesLoan, _, _⟩ :=
        BindingRetargets.envRead_mutLoan_target hD hwf.bindingsWf h hloan
      have hdisjoint' : BC.Path.Disjoint π_l' π_b' :=
        BC.Path.disjoint_of_transport hdisjoint₀ hloan hborrow
          hposLoan hposBorrow.symm
          hbranchesLoan hbranchesBorrow.symm
      exact ⟨π_l', vis_l', α_l₀, α_l', τ_f, τs', hloan',
        hdisjoint', hrelated⟩

theorem BindingRetargets.mlUnique (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings) :
    ∀ {π π' : BC.Path} {vis vis' : Bool} {ℓ : LoanId}
      {α₀ α α'₀ α' : Lifetime} {τ_f τ'_f : BC.Value}
      {τs τs' : List BC.Value},
      EnvRead Ω' π (.mutLoan vis ℓ α₀ α τ_f τs) →
      EnvRead Ω' π' (.mutLoan vis' ℓ α'₀ α' τ'_f τs') →
      π' = π := by
  intro π π' vis vis' ℓ α₀ α α'₀ α' τ_f τ'_f τs τs'
    hread hread'
  obtain ⟨π₀, vis₀, β, σs, hsource, hpos,
      hbranches, _, _⟩ :=
    BindingRetargets.envRead_mutLoan_origin hD hwf.bindingsWf h hread
  obtain ⟨π₁, vis₁, β', σs', hsource', hpos',
      hbranches', _, _⟩ :=
    BindingRetargets.envRead_mutLoan_origin hD hwf.bindingsWf h hread'
  have hsourceEq : π₁ = π₀ :=
    hwf.mlUnique hsource hsource'
  have htargetPos : π.pos = π'.pos := by
    rw [← hpos, ← hpos']
    exact congrArg BC.Path.pos hsourceEq |>.symm
  have htargetBranches :
      PathElems.branches π.projs =
        PathElems.branches π'.projs := by
    rw [← hbranches, ← hbranches']
    exact congrArg
      (fun path => PathElems.branches path.projs)
      hsourceEq |>.symm
  exact EnvRead.mutLoan_paths_eq_of_branches
    hread hread' htargetPos htargetBranches

theorem BindingRetargets.mbUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings) :
    ∀ {π π' : BC.Path} {ℓ : LoanId}
      {α₀ α'₀ : Lifetime} {α α' : Option Lifetime}
      {τ_p τ'_p : BC.Value} {v v' : Value},
      EnvRead Ω' π (.mutBorrow ℓ α₀ α τ_p v) →
      EnvRead Ω' π' (.mutBorrow ℓ α'₀ α' τ'_p v') →
      π' = π := by
  intro π π' ℓ α₀ α'₀ α α' τ_p τ'_p v v'
    hread hread'
  obtain ⟨π₀, β₀, β, σ_p, w, hsource, hpos,
      htrace, hbranches⟩ :=
    BindingRetargets.envRead_mutBorrow_origin h hread
  obtain ⟨π₁, β'₀, β', σ'_p, w', hsource', hpos',
      htrace', hbranches'⟩ :=
    BindingRetargets.envRead_mutBorrow_origin h hread'
  have hsourceEq : π₁ = π₀ :=
    hwf.mbUnique hsource hsource'
  have htargetPos : π.pos = π'.pos := by
    rw [← hpos, ← hpos']
    exact congrArg BC.Path.pos hsourceEq |>.symm
  have htargetTrace :
      PathElems.borrowTrace π'.projs =
        PathElems.borrowTrace π.projs := by
    calc
      PathElems.borrowTrace π'.projs =
          PathElems.borrowTrace π₁.projs := htrace'.symm
      _ = PathElems.borrowTrace π₀.projs :=
        congrArg
          (fun path => PathElems.borrowTrace path.projs)
          hsourceEq
      _ = PathElems.borrowTrace π.projs := htrace
  exact EnvRead.mutBorrow_paths_eq_of_trace
    hread hread' htargetPos htargetTrace

theorem BindingRetargets.envRead_mutBorrow_origin_steps (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : BC.Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value}
    (hread : EnvRead Ω' π
      (.mutBorrow ℓ α₀ α τ_p v_c)) :
    ∃ (π₀ : BC.Path) (β₀ : Lifetime)
      (β : Option Lifetime) (σ_p : BC.Value) (w_c : Value),
      EnvRead Ω π₀ (.mutBorrow ℓ β₀ β σ_p w_c) ∧
      π₀.pos = π.pos ∧
      PathElems.borrowTrace π₀.projs =
        PathElems.borrowTrace π.projs ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs ∧
      SubtypeSteps D Δ Γ w_c v_c := by
  obtain ⟨π₀, β₀, β, σ_p, w_c, hsource,
      hpos, htrace, hbranches⟩ :=
    BindingRetargets.envRead_mutBorrow_origin h hread
  obtain ⟨π₁, γ, τ'_p, w'_c, htarget,
      hposTarget, htraceTarget, hbranchesTarget,
      hle, hpromise, hsteps⟩ :=
    BindingRetargets.envRead_mutBorrow_target hD hwf.bindingsWf h hsource
  have hpath : π = π₁ :=
    BindingRetargets.mbUnique hwf h htarget hread
  subst π
  have hvalue := EnvRead.det htarget hread
  injection hvalue with hℓ hα₀ hα hτp hcurrent
  subst w'_c
  exact ⟨π₀, β₀, β, σ_p, w_c, hsource,
    hpos, htrace, hbranches, hsteps⟩

theorem DirectBorrowDep.source_mem
    {Ω : Env} {ℓ ℓ' : LoanId}
    (h : DirectBorrowDep Ω ℓ ℓ') :
    ℓ ∈ Ω.loanSet := by
  cases h with
  | mutLoan hsource htarget hread hinner
  | mutBorrow hsource htarget hread hinner =>
      subst_vars
      exact hread.loanSet_subset (by
        simp [Value.loanSet, Value.loans])

theorem BorrowDep.source_mem
    {Ω : Env} {ℓ ℓ' : LoanId}
    (h : BorrowDep Ω ℓ ℓ') :
    ℓ ∈ Ω.loanSet := by
  induction h with
  | single hedge =>
      exact hedge.source_mem
  | tail hprefix hlast ih =>
      exact ih

theorem BindingRetargets.directBorrowDep_origin (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {ℓ ℓ' : LoanId}
    (hdep : DirectBorrowDep Ω' ℓ ℓ') :
    DirectBorrowDep Ω ℓ ℓ' := by
  cases hdep with
  | @mutLoan π Q vis source target α₀ α α'₀ α'
      τ_p τ'_f τs' v hsource htarget houter hinner =>
      subst source
      subst target
      obtain ⟨π₀, β₀, β, σ_p, w_c, houter₀,
          hpos, htrace, hbranches, hsteps⟩ :=
        BindingRetargets.envRead_mutBorrow_origin_steps hD
          hinv.1.1 h houter
      obtain ⟨Q₀, vis₀, γ₀, γ, σ_f, σs, hinner₀⟩ :=
        hsteps.mutLoanOrigin hD
          (hinv.1.1.wellFormed_of_envRead houter₀).2.2.1 hinner
      exact .mutLoan rfl rfl houter₀ hinner₀
  | @mutBorrow π Q source target α₀ β₀ α β
      τ_p τ'_p v v' hsource htarget houter hinner =>
      subst source
      subst target
      obtain ⟨π₀, γ₀, γ, σ_p, w_c, houter₀,
          hpos, htrace, hbranches, hsteps⟩ :=
        BindingRetargets.envRead_mutBorrow_origin_steps hD
          hinv.1.1 h houter
      obtain ⟨Q₀, δ₀, δ, σ'_p, w'_c, hinner₀⟩ :=
        hsteps.mutBorrowOrigin hinner
      exact .mutBorrow rfl rfl houter₀ hinner₀

theorem BindingRetargets.borrowDep_origin (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : List.Forall₂ (BindingRetargets D Δ Γ Ω)
      Ω.bindings Ω'.bindings)
    {ℓ ℓ' : LoanId}
    (hdep : BorrowDep Ω' ℓ ℓ') :
    BorrowDep Ω ℓ ℓ' := by
  induction hdep with
  | single hedge =>
      exact Relation.TransGen.single
        (BindingRetargets.directBorrowDep_origin hD
          hinv h hedge)
  | tail hprefix hlast ih =>
      exact ih.trans (Relation.TransGen.single
        (BindingRetargets.directBorrowDep_origin hD
          hinv h hlast))

theorem RetargetedBindings.borrowAcyclic (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings) :
    Env.BorrowAcyclic Ω' := by
  have hpointwise :
      List.Forall₂ (BindingRetargets D Δ Γ Ω)
        Ω.bindings Ω'.bindings :=
    hbindings.forall₂
  intro ℓ hmem hcycle
  have hsourceCycle :=
    BindingRetargets.borrowDep_origin hD
      hinv hpointwise hcycle
  have hsourceAcyclic : Env.BorrowAcyclic Ω := by
    simpa [Env.consAnonList] using hinv.2
  exact hsourceAcyclic ℓ hsourceCycle.source_mem
    hsourceCycle

theorem RetargetedBindings.wellFormedAndLive (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings) :
    Env.WellFormedAndLive D Δ Γ Ω' := by
  have hpointwise :
      List.Forall₂ (BindingRetargets D Δ Γ Ω)
        Ω.bindings Ω'.bindings :=
    hbindings.forall₂
  exact {
    declsWf := hwf.declsWf
    tyVarsConcrete := hwf.tyVarsConcrete
    tyVarsFrozen := hwf.tyVarsFrozen
    tyVarsCopy := hwf.tyVarsCopy
    tyVarsMove := hwf.tyVarsMove
    tyVarsForget := hwf.tyVarsForget
    bindingsWf := BindingRetargets.bindingsWf hpointwise
    mlToMb := BindingRetargets.mlToMbData hD hwf hpointwise
    mbToMl := BindingRetargets.mbToMlData hD hwf hpointwise
    mlUnique := BindingRetargets.mlUnique hD hwf hpointwise
    mbUnique := BindingRetargets.mbUnique hwf hpointwise
    slUnique := hbindings.envSharedLoanUnique hwf
    sbToSl := hbindings.sbToSl hD hwf
    lftWf := hwf.lftWf
    allLive := BindingRetargets.allValidLifetimes hpointwise
  }

theorem RetargetedBindings.simInvariant (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hpointwise :
      List.Forall₂ (BindingRetargets D Δ Γ Ω)
        Ω.bindings Ω'.bindings :=
    hbindings.forall₂
  refine ⟨⟨hbindings.wellFormedAndLive hD hinv.1.1,
    BindingRetargets.anonDroppable
      hpointwise hinv.1.2⟩, ?_⟩
  simpa [Env.consAnonList] using
    hbindings.borrowAcyclic hD hinv

theorem Env.exists_retargeted_step {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.EnvSubtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.AllLive Γ Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω' : Env,
      Reorg D Δ Γ Ω Γ Ω' ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ Γ) ∧
      Env.AllValidLifetimes Γ Ω' ∧
      Env.AnonDroppable D Δ Γ Ω' ∧
      Ω'.toBC = Ω_r' := by
  obtain ⟨Ω', hretarget, hto⟩ :=
    Env.exists_retargeted hinv hsub hall hD
  have hpointwise :
      List.Forall₂ (BindingRetargets D Δ Γ Ω)
        Ω.bindings Ω'.bindings :=
    hretarget.forall₂
  have henvSubtype : EnvSubtype D Δ Γ Ω Ω' :=
    BindingRetargets.envSubtype hpointwise
  have hall' : Env.AllValidLifetimes Γ Ω' :=
    BindingRetargets.allValidLifetimes hpointwise
  exact ⟨Ω',
    Reorg.single (DirectReorg.subtype rfl henvSubtype hall'),
    BindingRetargets.bindingsWf hpointwise, hall',
    BindingRetargets.anonDroppable hpointwise hinv.1.2, hto⟩

theorem Env.exists_retargeted_sim {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.EnvSubtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.AllLive Γ Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω' : Env,
      Reorg D Δ Γ Ω Γ Ω' ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  obtain ⟨Ω', hbindings, hto⟩ :=
    Env.exists_retargeted hinv hsub hall hD
  have hpointwise :
      List.Forall₂ (BindingRetargets D Δ Γ Ω)
        Ω.bindings Ω'.bindings :=
    hbindings.forall₂
  have henvSubtype : EnvSubtype D Δ Γ Ω Ω' :=
    BindingRetargets.envSubtype hpointwise
  have hall' : Env.AllValidLifetimes Γ Ω' :=
    BindingRetargets.allValidLifetimes hpointwise
  exact ⟨Ω',
    Reorg.single (DirectReorg.subtype
      rfl henvSubtype hall'),
    hbindings.simInvariant hD hinv, hto⟩

end BorrowCheck.LLBCA
