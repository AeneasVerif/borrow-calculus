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

private theorem BC.Path.disjoint_of_transport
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
    {P : BC.PathElems} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {v : Value}
    (hread : Read (.mutLoan ℓ α₀ α τ_f τs) P v) :
    P = [] := by
  cases hread with
  | base hpath _ => exact hpath
  | derefBox hvalue _ _ => simp at hvalue
  | derefMutBorrow hvalue _ _ => simp at hvalue
  | deadMutBorrow hvalue _ _ => simp at hvalue
  | deadShrBorrow hvalue _ _ => simp at hvalue
  | virtualMutLoan hvalue _ _ => simp at hvalue
  | fakeMutLoan hvalue _ _ => simp at hvalue
  | bot hvalue _ _ => simp at hvalue
  | shrLoan hvalue _ _ => simp at hvalue
  | fieldFst hvalue _ _ => simp at hvalue
  | fieldSnd hvalue _ _ => simp at hvalue

private theorem Read.mutLoan_paths_eq_of_comparable
    {v : Value} {P Q : BC.PathElems} {ℓ : LoanId}
    {α₀ α α'₀ α' : Lifetime} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value}
    (hread : Read v P (.mutLoan ℓ α₀ α τ_f τs))
    (hread' : Read v Q (.mutLoan ℓ α'₀ α' τ'_f τs'))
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

private theorem EnvRead.mutLoan_paths_eq_of_branches
    {Ω : Env} {π π' : BC.Path} {ℓ : LoanId}
    {α₀ α α'₀ α' : Lifetime} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value}
    (hread : EnvRead Ω π (.mutLoan ℓ α₀ α τ_f τs))
    (hread' : EnvRead Ω π' (.mutLoan ℓ α'₀ α' τ'_f τs'))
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

private theorem EnvRead.mutBorrow_paths_eq_of_trace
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

theorem Subtype.forall₂_refl {Γ : BC.LftCtx} (Λ : Finset LoanId) :
    ∀ bindings : List (TypedBinder × Value),
      List.Forall₂
        (fun p p' => p.1 = p'.1 ∧ Subtype Γ Λ p.2 p'.2)
        bindings bindings
  | [] => .nil
  | _ :: bindings =>
      .cons ⟨rfl, .refl rfl⟩ (Subtype.forall₂_refl Λ bindings)

theorem EnvSubtype.update {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {b : TypedBinder} {v out : Value}
    (hget : Ω.bindings[i]? = some (b, v))
    (hsub : Subtype Γ Ω.loanSet v out) :
    EnvSubtype Γ Ω (Ω.update i out) := by
  have key : ∀ {bindings : List (TypedBinder × Value)}
      {i : Nat} {b : TypedBinder} {v out : Value},
      bindings[i]? = some (b, v) →
      Subtype Γ Ω.loanSet v out →
      List.Forall₂
        (fun p p' =>
          p.1 = p'.1 ∧ Subtype Γ Ω.loanSet p.2 p'.2)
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

def BindingRetargets (Γ : BC.LftCtx) (Ω : Env)
    (source target : TypedBinder × Value) : Prop :=
  source.1 = target.1 ∧
  (source.1.binder = .anon → source.2 = target.2) ∧
  Subtype Γ Ω.loanSet source.2 target.2 ∧
  Value.AllValidLifetimes Γ target.2 ∧
  Value.WellFormed Γ target.2 ∧
  target.2.MutLoanLinked Γ ∧
  target.2.MutBorrowLinked Γ Ω ∧
  target.2.SharedBorrowLinked Γ Ω

inductive RetargetedBindings (Γ : BC.LftCtx) (Ω : Env) :
    Finset LoanId →
    List (TypedBinder × Value) →
    List (TypedBinder × Value) → Prop where
  | nil {Λ : Finset LoanId} :
      RetargetedBindings Γ Ω Λ [] []
  | anon {Λ : Finset LoanId}
      {source target : TypedBinder × Value}
      {sourceTail targetTail : List (TypedBinder × Value)} :
      source.1.binder = .anon →
      BindingRetargets Γ Ω source target →
      RetargetedBindings Γ Ω Λ sourceTail targetTail →
      RetargetedBindings Γ Ω Λ
        (source :: sourceTail) (target :: targetTail)
  | named {Λ : Finset LoanId}
      {source target : TypedBinder × Value}
      {sourceTail targetTail : List (TypedBinder × Value)}
      {x : String} :
      source.1.binder = .named x →
      BindingRetargets Γ Ω source target →
      Subtype Γ Λ source.2 target.2 →
      RetargetedBindings Γ Ω (Λ ∪ target.2.loanSet)
        sourceTail targetTail →
      RetargetedBindings Γ Ω Λ
        (source :: sourceTail) (target :: targetTail)

private theorem RetargetedBindings.forall₂
    {Γ : BC.LftCtx} {Ω : Env} {Λ : Finset LoanId}
    {source target : List (TypedBinder × Value)}
    (h : RetargetedBindings Γ Ω Λ source target) :
    List.Forall₂ (BindingRetargets Γ Ω) source target := by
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

private theorem RetargetedBindings.sharedLoanOriginOrFresh
    {Γ : BC.LftCtx} {Ω : Env} {Λ : Finset LoanId}
    {source target : List (TypedBinder × Value)}
    (h : RetargetedBindings Γ Ω Λ source target)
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

private theorem RetargetedBindings.getElem?_source
    {Γ : BC.LftCtx} {Ω : Env} {Λ : Finset LoanId}
    {source target : List (TypedBinder × Value)}
    (h : RetargetedBindings Γ Ω Λ source target) :
    ∀ {i : Nat} {sourceBinding : TypedBinder × Value},
      source[i]? = some sourceBinding →
      ∃ (targetBinding : TypedBinder × Value)
        (Λ' : Finset LoanId),
        target[i]? = some targetBinding ∧
        BindingRetargets Γ Ω sourceBinding targetBinding ∧
        Subtype Γ Λ' sourceBinding.2 targetBinding.2 := by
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

private theorem RetargetedBindings.sharedLoanUnique
    {Γ : BC.LftCtx} {Ω : Env} {Λ : Finset LoanId}
    {source target : List (TypedBinder × Value)}
    (h : RetargetedBindings Γ Ω Λ source target)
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
        hsub.sharedLoanUniqueCurrent hsourceHeadUnique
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

private theorem Env.WellFormed.bindingsSharedLoanUnique
    {Γ : BC.LftCtx} {Ω : Env} (h : Env.WellFormed Γ Ω) :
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

theorem RetargetedBindings.envSharedLoanUnique
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (h : RetargetedBindings Γ Ω Ω.loanSet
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

private theorem retargetBindingsAux {Γ : BC.LftCtx} {Ω : Env}
    (pre suffix : List (TypedBinder × Value))
    (targets : List (String × BC.Value))
    (Λ : Finset LoanId)
    (hΩΛ : Ω.loanSet ⊆ Λ)
    (hbindings : Ω.bindings = pre ++ suffix)
    (hinv : Env.SimInvariant Γ [] Ω)
    (hbc : List.Forall₂
      (fun p p' =>
        p.1 = p'.1 ∧ BC.Subtype Γ p.2 p'.2)
      (bindingsToBC suffix) targets)
    (hall : ∀ p ∈ targets, BC.Value.AllLive Γ p.2) :
    ∃ out,
      RetargetedBindings Γ Ω Λ suffix out ∧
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
      have hwf : Env.WellFormedAndLive Γ Ω := hinv.1.1
      have hal_v : Value.AllValidLifetimes Γ v :=
        hwf.allLive_of_envRead hread
      have hwt_v : Value.WellFormed Γ v :=
        hwf.wellTyped_of_envRead hread
      have hmut_v : v.MutLoanLinked Γ :=
        hwt_v.mutLoanLinked
      have hborrow_v : v.MutBorrowLinked Γ Ω :=
        hwf.mutBorrowLinked_of_envRead hread
      have hshared_v : v.SharedBorrowLinked Γ Ω :=
        hwf.sharedBorrowLinked_of_envRead hread
      cases hb : b.binder with
      | anon =>
          have hbc_tail : List.Forall₂
              (fun p p' =>
                p.1 = p'.1 ∧ BC.Subtype Γ p.2 p'.2)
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
                  hwf.lftWf hsub hwf hread
                  (ToBC.total v) hal_v hwt_v hborrow_v hshared_v
                  (Finset.Subset.trans hread.loanSet_subset hΩΛ)
                  hal_target
              have hsub_base : Subtype Γ Ω.loanSet v out :=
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

theorem Env.exists_retargeted {Γ : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hsub : BC.EnvSubtype Γ Ω.toBC Ω_r')
    (hall : BC.Env.AllLive Γ Ω_r') :
    ∃ Ω' : Env,
      RetargetedBindings Γ Ω Ω.loanSet
        Ω.bindings Ω'.bindings ∧
      Ω'.toBC = Ω_r' := by
  cases Ω_r' with
  | mk targets =>
      change List.Forall₂
        (fun p p' =>
          p.1 = p'.1 ∧ BC.Subtype Γ p.2 p'.2)
        (bindingsToBC Ω.bindings) targets at hsub
      obtain ⟨out, hout, hto⟩ :=
        retargetBindingsAux [] Ω.bindings targets Ω.loanSet
          Finset.Subset.rfl (by simp) hinv hsub hall
      exact ⟨⟨out⟩, hout,
        congrArg BC.Env.mk hto⟩

private theorem BindingRetargets.envSubtype {Γ : BC.LftCtx}
    {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets Γ Ω)
      Ω.bindings Ω'.bindings) :
    EnvSubtype Γ Ω Ω' := by
  unfold EnvSubtype
  exact h.imp (fun _ _ hhead =>
    ⟨hhead.1, hhead.2.2.1⟩)

private theorem BindingRetargets.bindingsWf {Γ : BC.LftCtx}
    {Ω : Env} {source targets : List (TypedBinder × Value)}
    (h : List.Forall₂ (BindingRetargets Γ Ω) source targets) :
    ∀ p ∈ targets, p.2.WellFormed Γ := by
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

private theorem BindingRetargets.allValidLifetimes
    {Γ : BC.LftCtx} {Ω : Env}
    {source targets : List (TypedBinder × Value)}
    (h : List.Forall₂ (BindingRetargets Γ Ω) source targets) :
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

private theorem BindingRetargets.anonDroppable
    {Γ : BC.LftCtx} {Ω : Env}
    {source targets : List (TypedBinder × Value)}
    (h : List.Forall₂ (BindingRetargets Γ Ω) source targets)
    (hdrop : ∀ {b : TypedBinder} {v : Value},
      (b, v) ∈ source → b.binder = .anon →
      Forgettable Γ none false v) :
    ∀ {b : TypedBinder} {v : Value},
      (b, v) ∈ targets → b.binder = .anon →
      Forgettable Γ none false v := by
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

private theorem BindingRetargets.getElem?_target
    {Γ : BC.LftCtx} {Ω : Env}
    {source targets : List (TypedBinder × Value)}
    (h : List.Forall₂ (BindingRetargets Γ Ω) source targets) :
    ∀ {i : Nat} {target : TypedBinder × Value},
      targets[i]? = some target →
      ∃ sourceBinding,
        source[i]? = some sourceBinding ∧
        BindingRetargets Γ Ω sourceBinding target := by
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

private theorem BindingRetargets.getElem?_source
    {Γ : BC.LftCtx} {Ω : Env}
    {source targets : List (TypedBinder × Value)}
    (h : List.Forall₂ (BindingRetargets Γ Ω) source targets) :
    ∀ {i : Nat} {sourceBinding : TypedBinder × Value},
      source[i]? = some sourceBinding →
      ∃ target,
        targets[i]? = some target ∧
        BindingRetargets Γ Ω sourceBinding target := by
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

theorem BindingRetargets.envRead_mutLoan_target
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : BC.Path} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π (.mutLoan ℓ α₀ α τ_f τs)) :
    ∃ (π' : BC.Path) (β : Lifetime) (τs' : List BC.Value),
      EnvRead Ω' π' (.mutLoan ℓ α₀ β τ_f τs') ∧
      π'.pos = π.pos ∧
      PathElems.branches π'.projs =
        PathElems.branches π.projs ∧
      BC.LftLe Γ (some α) (some β) ∧
      BC.Subtype Γ (latestFuture τ_f τs)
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
      obtain ⟨Q', β, τs', htarget, hbranches, hle, hsub⟩ :=
        hrel.2.2.1.mutLoanTarget hinner
      exact ⟨⟨π.pos, Q'⟩, β, τs',
        EnvRead.base htargetLook htarget, rfl,
        hbranches, hle, hsub⟩

theorem BindingRetargets.envRead_mutLoan_origin
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets Γ Ω)
      Ω.bindings Ω'.bindings)
    {π : BC.Path} {ℓ : LoanId} {α₀ β : Lifetime}
    {τ_f : BC.Value} {τs' : List BC.Value}
    (hread : EnvRead Ω' π (.mutLoan ℓ α₀ β τ_f τs')) :
    ∃ (π₀ : BC.Path) (α : Lifetime) (τs : List BC.Value),
      EnvRead Ω π₀ (.mutLoan ℓ α₀ α τ_f τs) ∧
      π₀.pos = π.pos ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs ∧
      BC.LftLe Γ (some α) (some β) ∧
      BC.Subtype Γ (latestFuture τ_f τs)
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
      obtain ⟨Q₀, α, τs, hsource, hbranches, hle, hsub⟩ :=
        hrel.2.2.1.mutLoanOrigin hinner
      exact ⟨⟨π.pos, Q₀⟩, α, τs,
        EnvRead.base hsourceLook hsource, rfl,
        hbranches, hle, hsub⟩

theorem BindingRetargets.envRead_mutBorrow_target
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets Γ Ω)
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
      BC.LftGe Γ α β ∧ BC.Subtype Γ τ'_p τ_p ∧
      SubtypeSteps Γ v_c v'_c := by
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
        hrel.2.2.1.mutBorrowTarget hinner
      have hbranches :=
        PathElems.branches_eq_of_borrowTrace_eq htrace
      exact ⟨⟨π.pos, Q'⟩, β, τ'_p, v'_c,
        EnvRead.base htargetLook htarget, rfl,
        htrace, hbranches, hle, hsub, hsteps⟩

theorem BindingRetargets.envRead_mutBorrow_origin
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets Γ Ω)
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

theorem BindingRetargets.envRead_sharedLoan_origin_or_fresh
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets Γ Ω)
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

theorem BindingRetargets.envRead_sharedBorrow_origin
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (BindingRetargets Γ Ω)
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
      BC.SharedSubtype Γ τ τ' := by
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
        hrel.2.2.1.sharedBorrowOrigin hinner
      exact ⟨⟨π.pos, Q₀⟩, α, τ,
        EnvRead.base hsourceLook hsource, rfl,
        hbranches, hle, hsub⟩

theorem RetargetedBindings.envRead_sharedLoan_target
    {Γ : BC.LftCtx} {Ω Ω' : Env} {Λ : Finset LoanId}
    (hΓ : LftCtxWellFormed Γ)
    (h : RetargetedBindings Γ Ω Λ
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
      SubtypeSteps Γ v_inner v'_inner := by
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

theorem PlaceEval.retargetEnv
    {Γ : BC.LftCtx} {Ω Ω' : Env} {Λ : Finset LoanId}
    (hΓ : LftCtxWellFormed Γ)
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hbindings : RetargetedBindings Γ Ω Λ
      Ω.bindings Ω'.bindings)
    {π π_out ρ : BC.Path} {v out : Value}
    {P : Projs} {capa : Capa}
    (hpe : PlaceEval Γ Ω π v P capa out π_out)
    (hroot : EnvRead Ω ρ v)
    (hcap : capa = .immut ∨ ∃ α, capa = .deref α)
    (pre' : BC.Path) :
    ∃ out' π',
      PlaceEval Γ Ω' pre' v P capa out' π' ∧
      SubtypeSteps Γ out out' := by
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
          hloan₀, hdisjoint₀, hα₀β₀, hprefix₀, hrel₀⟩ :=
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
  | enterFakeMutLoan hv hallow hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.fakeMutLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.loan])
      exact ⟨out', π',
        .enterFakeMutLoan rfl hallow hpe', hsteps⟩
  | enterVirtualBottom hv hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.bot rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.bot])
      exact ⟨out', π',
        .enterVirtualBottom rfl hpe', hsteps⟩
  | fieldFst hv hP hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.fieldFst rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.fst])
      exact ⟨out', π', .fieldFst rfl hP hpe', hsteps⟩
  | fieldSnd hv hP hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.fieldSnd rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hsteps⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.snd])
      exact ⟨out', π', .fieldSnd rfl hP hpe', hsteps⟩

theorem PlaceEval.retarget_shared
    {Γ : BC.LftCtx} {Ω Ω' : Env} {Λ₀ Λ : Finset LoanId}
    (hΓ : LftCtxWellFormed Γ)
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hbindings : RetargetedBindings Γ Ω Λ₀
      Ω.bindings Ω'.bindings)
    {π π_out ρ : BC.Path} {v v' out : Value}
    {P : Projs} {capa : Capa}
    (hpe : PlaceEval Γ Ω π v P capa out π_out)
    (hroot : EnvRead Ω ρ v)
    (hcap : capa = .immut ∨ ∃ α, capa = .deref α)
    (hsub : Subtype Γ Λ v v')
    (pre' : BC.Path) :
    ∃ out' π',
      PlaceEval Γ Ω' pre' v' P capa out' π' ∧
      SubtypeSteps Γ out out' := by
  obtain ⟨mid, π_mid, hmid, hsteps₀⟩ :=
    hpe.retargetEnv hΓ hwf hbindings hroot hcap pre'
  obtain ⟨out', π', hout, hsteps₁⟩ :=
    hsub.placeEval_sameEnv hmid hcap pre'
  exact ⟨out', π', hout,
    .trans hsteps₀ hsteps₁⟩

theorem RetargetedBindings.sbToSl
    {Γ : BC.LftCtx} {Ω Ω' : Env} {Λ : Finset LoanId}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hbindings : RetargetedBindings Γ Ω Λ
      Ω.bindings Ω'.bindings) :
    ∀ {π_b' : BC.Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α' : Option Lifetime} {τ' : BC.Value},
      EnvRead Ω' π_b'
        (.shrBorrow ℓ P α₀ τ₀ α' τ') →
      ∃ (π_l' π_a' : BC.Path) (β' : Option Lifetime)
        (v_l' v_a' : Value),
        EnvRead Ω' π_l' (.shrLoan ℓ β' v_l') ∧
        BC.Path.Disjoint π_l' π_b' ∧
        BC.LftLe Γ (some α₀) β' ∧
        PlaceEval Γ Ω' (π_l' ++ [BC.PathElem.loan])
          v_l' P (.deref α₀) v_a' π_a' ∧
        SharedSubtypeVT Γ v_a' τ₀ := by
  intro π_b' ℓ P α₀ τ₀ α' τ' hborrow'
  have hpointwise :
      List.Forall₂ (BindingRetargets Γ Ω)
        Ω.bindings Ω'.bindings :=
    hbindings.forall₂
  obtain ⟨π_b, α, τ, hborrow, hposBorrow,
      hbranchesBorrow, hα'α, hττ'⟩ :=
    BindingRetargets.envRead_sharedBorrow_origin
      hpointwise hborrow'
  obtain ⟨π_l, π_a, β, v_l, v_a,
      hloan, hdisjoint, hα₀β, hpe, hshared⟩ :=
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
  have hsteps : SubtypeSteps Γ v_a v_a' :=
    .trans hsteps₀ hsteps₁
  obtain ⟨ρ_a, hread_a⟩ :=
    hpe.outputEnvRead hrootLoan
  have hwf_a := hwf.wellTyped_of_envRead hread_a
  have hshared' : SharedSubtypeVT Γ v_a' τ₀ :=
    hsteps.sharedSubtype hwf_a hshared
  have hdisjoint' : BC.Path.Disjoint π_l' π_b' :=
    BC.Path.disjoint_of_transport hdisjoint hloan hborrow
      hposLoan hposBorrow.symm
      hbranchesLoan hbranchesBorrow.symm
  exact ⟨π_l', π_a', γ, v_l', v_a',
    hloan', hdisjoint', .trans hα₀β hβγ,
    hpe', hshared'⟩

theorem BindingRetargets.mlToMbData
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (h : List.Forall₂ (BindingRetargets Γ Ω)
      Ω.bindings Ω'.bindings)
    {π_l' : BC.Path} {ℓ : LoanId} {α_l₀ α_l' : Lifetime}
    {τ_f : BC.Value} {τs' : List BC.Value}
    (hloan' : EnvRead Ω' π_l'
      (.mutLoan ℓ α_l₀ α_l' τ_f τs')) :
    ∃ (π_b' : BC.Path) (α_b₀ : Lifetime)
      (α_b' : Option Lifetime) (τ_p' : BC.Value)
      (v_c' : Value),
      EnvRead Ω' π_b'
        (.mutBorrow ℓ α_b₀ α_b' τ_p' v_c') ∧
      BC.Path.Disjoint π_l' π_b' ∧
      relatedMutb Γ α_l₀ α_b₀
        τ_f τ_p' := by
  obtain ⟨π_l, α_l, τs, hloan, hposLoan,
      hbranchesLoan, _, _⟩ :=
    BindingRetargets.envRead_mutLoan_origin h hloan'
  obtain ⟨π_b, α_b₀, α_b, τ_p, v_c,
      hborrow, hdisjoint, hrelated⟩ :=
    hwf.mlToMb hloan
  obtain ⟨π_b', α_b', τ_p', v_c',
      hborrow', hposBorrow, _, hbranchesBorrow, _,
      hpromise, _⟩ :=
    BindingRetargets.envRead_mutBorrow_target h hborrow
  have hdisjoint' : BC.Path.Disjoint π_l' π_b' :=
    BC.Path.disjoint_of_transport hdisjoint hloan hborrow
      hposLoan.symm hposBorrow
      hbranchesLoan.symm hbranchesBorrow
  exact ⟨π_b', α_b₀, α_b', τ_p', v_c', hborrow',
    hdisjoint',
    hrelated.1, BC.Subtype.trans hpromise hrelated.2⟩

theorem BindingRetargets.mbToMlData
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (h : List.Forall₂ (BindingRetargets Γ Ω)
      Ω.bindings Ω'.bindings)
    {π_b' : BC.Path} {ℓ : LoanId} {α_b₀ : Lifetime}
    {α_b' : Option Lifetime} {τ_p' : BC.Value} {v_c' : Value}
    (hborrow' : EnvRead Ω' π_b'
      (.mutBorrow ℓ α_b₀ α_b' τ_p' v_c')) :
    ∃ (π_l' : BC.Path) (α_l₀ α_l' : Lifetime)
      (τ_f : BC.Value) (τs' : List BC.Value),
      EnvRead Ω' π_l'
        (.mutLoan ℓ α_l₀ α_l' τ_f τs') ∧
      BC.Path.Disjoint π_l' π_b' ∧
      relatedMutb Γ α_l₀ α_b₀
        τ_f τ_p' := by
  obtain ⟨π_b, β₀, β, σ_p, w_c, hborrow,
      hposBorrow, _, hbranchesBorrow⟩ :=
    BindingRetargets.envRead_mutBorrow_origin h hborrow'
  obtain ⟨π_l₀, γ₀, γ, σ_f, σs,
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
      obtain ⟨π_l, α_l₀, α_l, τ_f, τs,
          hloan, hrelated⟩ :=
        hrel.2.2.2.2.2.2.1 hinner
      have hloanEq : π_l = π_l₀ :=
        hwf.mlUnique hloan₀ hloan
      rw [← hloanEq] at hdisjoint₀
      obtain ⟨π_l', α_l', τs', hloan',
          hposLoan, hbranchesLoan, _, _⟩ :=
        BindingRetargets.envRead_mutLoan_target h hloan
      have hdisjoint' : BC.Path.Disjoint π_l' π_b' :=
        BC.Path.disjoint_of_transport hdisjoint₀ hloan hborrow
          hposLoan hposBorrow.symm
          hbranchesLoan hbranchesBorrow.symm
      exact ⟨π_l', α_l₀, α_l', τ_f, τs', hloan',
        hdisjoint', hrelated⟩

theorem BindingRetargets.mlUnique
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (h : List.Forall₂ (BindingRetargets Γ Ω)
      Ω.bindings Ω'.bindings) :
    ∀ {π π' : BC.Path} {ℓ : LoanId}
      {α₀ α α'₀ α' : Lifetime} {τ_f τ'_f : BC.Value}
      {τs τs' : List BC.Value},
      EnvRead Ω' π (.mutLoan ℓ α₀ α τ_f τs) →
      EnvRead Ω' π' (.mutLoan ℓ α'₀ α' τ'_f τs') →
      π' = π := by
  intro π π' ℓ α₀ α α'₀ α' τ_f τ'_f τs τs'
    hread hread'
  obtain ⟨π₀, β, σs, hsource, hpos,
      hbranches, _, _⟩ :=
    BindingRetargets.envRead_mutLoan_origin h hread
  obtain ⟨π₁, β', σs', hsource', hpos',
      hbranches', _, _⟩ :=
    BindingRetargets.envRead_mutLoan_origin h hread'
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

theorem BindingRetargets.mbUnique
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (h : List.Forall₂ (BindingRetargets Γ Ω)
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

theorem BindingRetargets.envRead_mutBorrow_origin_steps
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (h : List.Forall₂ (BindingRetargets Γ Ω)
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
      SubtypeSteps Γ w_c v_c := by
  obtain ⟨π₀, β₀, β, σ_p, w_c, hsource,
      hpos, htrace, hbranches⟩ :=
    BindingRetargets.envRead_mutBorrow_origin h hread
  obtain ⟨π₁, γ, τ'_p, w'_c, htarget,
      hposTarget, htraceTarget, hbranchesTarget,
      hle, hpromise, hsteps⟩ :=
    BindingRetargets.envRead_mutBorrow_target h hsource
  have hpath : π = π₁ :=
    BindingRetargets.mbUnique hwf h htarget hread
  subst π
  have hvalue := EnvRead.det htarget hread
  injection hvalue with hℓ hα₀ hα hτp hcurrent
  subst w'_c
  exact ⟨π₀, β₀, β, σ_p, w_c, hsource,
    hpos, htrace, hbranches, hsteps⟩

theorem DirectBorrowDep.source_mem_current
    {Ω : Env} {ℓ ℓ' : LoanId}
    (h : DirectBorrowDep Ω ℓ ℓ') :
    ℓ ∈ Ω.loanSet := by
  cases h with
  | mutLoan hsource htarget hread hinner
  | mutBorrow hsource htarget hread hinner =>
      subst_vars
      exact hread.loanSet_subset (by
        simp [Value.loanSet, Value.loans])

theorem BorrowDep.source_mem_current
    {Ω : Env} {ℓ ℓ' : LoanId}
    (h : BorrowDep Ω ℓ ℓ') :
    ℓ ∈ Ω.loanSet := by
  induction h with
  | single hedge =>
      exact hedge.source_mem_current
  | tail hprefix hlast ih =>
      exact ih

theorem BindingRetargets.directBorrowDep_origin
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (h : List.Forall₂ (BindingRetargets Γ Ω)
      Ω.bindings Ω'.bindings)
    {ℓ ℓ' : LoanId}
    (hdep : DirectBorrowDep Ω' ℓ ℓ') :
    DirectBorrowDep Ω ℓ ℓ' := by
  cases hdep with
  | @mutLoan π Q source target α₀ α α'₀ α'
      τ_p τ'_f τs' v hsource htarget houter hinner =>
      subst source
      subst target
      obtain ⟨π₀, β₀, β, σ_p, w_c, houter₀,
          hpos, htrace, hbranches, hsteps⟩ :=
        BindingRetargets.envRead_mutBorrow_origin_steps
          hinv.1.1 h houter
      obtain ⟨Q₀, γ₀, γ, σ_f, σs, hinner₀⟩ :=
        hsteps.mutLoanOrigin hinner
      exact .mutLoan rfl rfl houter₀ hinner₀
  | @mutBorrow π Q source target α₀ β₀ α β
      τ_p τ'_p v v' hsource htarget houter hinner =>
      subst source
      subst target
      obtain ⟨π₀, γ₀, γ, σ_p, w_c, houter₀,
          hpos, htrace, hbranches, hsteps⟩ :=
        BindingRetargets.envRead_mutBorrow_origin_steps
          hinv.1.1 h houter
      obtain ⟨Q₀, δ₀, δ, σ'_p, w'_c, hinner₀⟩ :=
        hsteps.mutBorrowOrigin hinner
      exact .mutBorrow rfl rfl houter₀ hinner₀

theorem BindingRetargets.borrowDep_origin
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (h : List.Forall₂ (BindingRetargets Γ Ω)
      Ω.bindings Ω'.bindings)
    {ℓ ℓ' : LoanId}
    (hdep : BorrowDep Ω' ℓ ℓ') :
    BorrowDep Ω ℓ ℓ' := by
  induction hdep with
  | single hedge =>
      exact Relation.TransGen.single
        (BindingRetargets.directBorrowDep_origin
          hinv h hedge)
  | tail hprefix hlast ih =>
      exact ih.trans (Relation.TransGen.single
        (BindingRetargets.directBorrowDep_origin
          hinv h hlast))

theorem RetargetedBindings.borrowAcyclic
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hbindings : RetargetedBindings Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings) :
    Env.BorrowAcyclic Ω' := by
  have hpointwise :
      List.Forall₂ (BindingRetargets Γ Ω)
        Ω.bindings Ω'.bindings :=
    hbindings.forall₂
  intro ℓ hmem hcycle
  have hsourceCycle :=
    BindingRetargets.borrowDep_origin
      hinv hpointwise hcycle
  have hsourceAcyclic : Env.BorrowAcyclic Ω := by
    simpa [Env.consAnonList] using hinv.2
  exact hsourceAcyclic ℓ hsourceCycle.source_mem_current
    hsourceCycle

theorem RetargetedBindings.wellFormedAndLive
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hbindings : RetargetedBindings Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings) :
    Env.WellFormedAndLive Γ Ω' := by
  have hpointwise :
      List.Forall₂ (BindingRetargets Γ Ω)
        Ω.bindings Ω'.bindings :=
    hbindings.forall₂
  exact {
    bindingsWf := BindingRetargets.bindingsWf hpointwise
    mlToMb := BindingRetargets.mlToMbData hwf hpointwise
    mbToMl := BindingRetargets.mbToMlData hwf hpointwise
    mlUnique := BindingRetargets.mlUnique hwf hpointwise
    mbUnique := BindingRetargets.mbUnique hwf hpointwise
    slUnique := hbindings.envSharedLoanUnique hwf
    sbToSl := hbindings.sbToSl hwf
    lftWf := hwf.lftWf
    allLive := BindingRetargets.allValidLifetimes hpointwise
  }

theorem RetargetedBindings.simInvariant
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hbindings : RetargetedBindings Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings) :
    Env.SimInvariant Γ [] Ω' := by
  have hpointwise :
      List.Forall₂ (BindingRetargets Γ Ω)
        Ω.bindings Ω'.bindings :=
    hbindings.forall₂
  refine ⟨⟨hbindings.wellFormedAndLive hinv.1.1,
    BindingRetargets.anonDroppable
      hpointwise hinv.1.2⟩, ?_⟩
  simpa [Env.consAnonList] using
    hbindings.borrowAcyclic hinv

theorem Env.exists_retargeted_step {Γ : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hsub : BC.EnvSubtype Γ Ω.toBC Ω_r')
    (hall : BC.Env.AllLive Γ Ω_r') :
    ∃ Ω' : Env,
      Reorg Γ Ω Γ Ω' ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormed Γ) ∧
      Env.AllValidLifetimes Γ Ω' ∧
      Env.AnonDroppable Γ Ω' ∧
      Ω'.toBC = Ω_r' := by
  obtain ⟨Ω', hretarget, hto⟩ :=
    Env.exists_retargeted hinv hsub hall
  have hpointwise :
      List.Forall₂ (BindingRetargets Γ Ω)
        Ω.bindings Ω'.bindings :=
    hretarget.forall₂
  have henvSubtype : EnvSubtype Γ Ω Ω' :=
    BindingRetargets.envSubtype hpointwise
  have hall' : Env.AllValidLifetimes Γ Ω' :=
    BindingRetargets.allValidLifetimes hpointwise
  exact ⟨Ω',
    Reorg.single (DirectReorg.subtype rfl henvSubtype hall'),
    BindingRetargets.bindingsWf hpointwise, hall',
    BindingRetargets.anonDroppable hpointwise hinv.1.2, hto⟩

theorem Env.exists_retargeted_sim {Γ : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hsub : BC.EnvSubtype Γ Ω.toBC Ω_r')
    (hall : BC.Env.AllLive Γ Ω_r') :
    ∃ Ω' : Env,
      Reorg Γ Ω Γ Ω' ∧
      Env.SimInvariant Γ [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  obtain ⟨Ω', hbindings, hto⟩ :=
    Env.exists_retargeted hinv hsub hall
  have hpointwise :
      List.Forall₂ (BindingRetargets Γ Ω)
        Ω.bindings Ω'.bindings :=
    hbindings.forall₂
  have henvSubtype : EnvSubtype Γ Ω Ω' :=
    BindingRetargets.envSubtype hpointwise
  have hall' : Env.AllValidLifetimes Γ Ω' :=
    BindingRetargets.allValidLifetimes hpointwise
  exact ⟨Ω',
    Reorg.single (DirectReorg.subtype
      rfl henvSubtype hall'),
    hbindings.simInvariant hinv, hto⟩

end BorrowCheck.LLBCA

/-
ARCHIVED PRE-REPAIR PROOF BODY

import BorrowCheck.LLBCA.Proofs.ReorganizationFresh
import BorrowCheck.LLBCA.Proofs.RetargetComplete
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc

namespace BorrowCheck.LLBCA

theorem Env.WellFormedAndLive.root_mutLoanUnique {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive Γ Ω) {i : Nat} {v : Value}
    (hlook : Ω.lookup i = some v) :
    v.MutLoanUnique := by
  intro Q Q' ℓ α_s α α'_s α' τ_s τ_f τ'_s τ'_f h₀ h₁
  have heq := h.mlUnique
    (EnvRead.base (π := ⟨i, Q⟩) hlook h₀)
    (EnvRead.base (π := ⟨i, Q'⟩) hlook h₁)
  exact congrArg BC.Path.projs heq

theorem Env.WellFormedAndLive.root_mutBorrowUnique {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive Γ Ω) {i : Nat} {v : Value}
    (hlook : Ω.lookup i = some v) :
    v.MutBorrowUnique := by
  intro Q Q' ℓ β β' τ_p τ'_p w w' h₀ h₁
  have heq := h.mbUnique
    (EnvRead.base (π := ⟨i, Q⟩) hlook h₀)
    (EnvRead.base (π := ⟨i, Q'⟩) hlook h₁)
  exact congrArg BC.Path.projs heq

theorem Env.WellFormedAndLive.root_sharedLoanUnique {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive Γ Ω) {i : Nat} {v : Value}
    (hlook : Ω.lookup i = some v) :
    v.SharedLoanUnique := by
  intro Q Q' ℓ α α' w w' h₀ h₁
  have heq := h.slUnique
    (EnvRead.base (π := ⟨i, Q⟩) hlook h₀)
    (EnvRead.base (π := ⟨i, Q'⟩) hlook h₁)
  exact congrArg BC.Path.projs heq

theorem EnvRead.update_subtype_mutLoan_origin {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out : Value}
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    {ρ : BC.Path} {ℓ : LoanId} {α_s α : Lifetime}
    {τ_s τ_f : BC.Value}
    (hread : EnvRead (Ω.update i out) ρ
      (.mutLoan ℓ α_s α τ_s τ_f)) :
    ∃ ρ₀ β σ_s σ_f,
      EnvRead Ω ρ₀ (.mutLoan ℓ α_s β σ_s σ_f) ∧
      BC.LftLe Γ β α ∧
      BC.Subtype Γ σ_s τ_s ∧
      BC.Subtype Γ σ_f τ_f := by
  obtain ⟨j, Q⟩ := ρ
  by_cases hj : j = i
  · subst j
    cases hread with
    | base hlook' hr =>
        rw [Env.lookup_update_self hlook] at hlook'
        injection hlook' with hout
        subst out
        obtain ⟨Q₀, β, σ_s, σ_f, hr₀, hβ, heq, hfuture⟩ :=
          hsub.mutLoanOrigin hr
        exact ⟨⟨i, Q₀⟩, β, σ_s, σ_f,
          EnvRead.base hlook hr₀, hβ, heq, hfuture⟩
  · cases hread with
    | base hlook' hr =>
        rw [Env.lookup_update_ne (fun heq => hj heq.symm)] at hlook'
        exact ⟨⟨j, Q⟩, α, τ_s, τ_f, EnvRead.base hlook' hr,
          BC.LftLe.refl rfl, BC.Subtype.refl rfl,
          BC.Subtype.refl rfl⟩

theorem EnvRead.update_subtype_mutLoan_target {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out : Value}
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    {ρ : BC.Path} {ℓ : LoanId} {α_s α : Lifetime}
    {τ_s τ_f : BC.Value}
    (hread : EnvRead Ω ρ (.mutLoan ℓ α_s α τ_s τ_f)) :
    ∃ ρ' β τ'_s τ'_f,
      EnvRead (Ω.update i out) ρ'
        (.mutLoan ℓ α_s β τ'_s τ'_f) ∧
      ρ'.pos = ρ.pos ∧
      BC.LftLe Γ α β ∧
      BC.Subtype Γ τ_s τ'_s ∧
      BC.Subtype Γ τ_f τ'_f := by
  obtain ⟨j, Q⟩ := ρ
  by_cases hj : j = i
  · subst j
    cases hread with
    | base hlook' hr =>
        rw [hlook] at hlook'
        injection hlook' with hv
        subst v₀
        obtain ⟨Q', β, τ'_s, τ'_f, hr', hβ, heq, hfuture⟩ :=
          hsub.mutLoanTarget hr
        exact ⟨⟨i, Q'⟩, β, τ'_s, τ'_f,
          EnvRead.base (Env.lookup_update_self hlook) hr',
          rfl, hβ, heq, hfuture⟩
  · cases hread with
    | base hlook' hr =>
        exact ⟨⟨j, Q⟩, α, τ_s, τ_f,
          EnvRead.base (by
            rw [Env.lookup_update_ne (fun heq => hj heq.symm)]
            exact hlook') hr,
          rfl, BC.LftLe.refl rfl, BC.Subtype.refl rfl,
          BC.Subtype.refl rfl⟩

theorem Forgettable.update_subtype {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out v : Value}
    {track : Option Lifetime}
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    (h : Forgettable Γ Ω track v) :
    Forgettable Γ (Ω.update i out) track v := by
  -- MIGRATION: split VML forgettability requires killed-context transport
  -- through the updated environment.
  sorry
/-
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v track with
  | h n ih =>
    cases h with
    | lit hv => exact .lit hv
    | pair hv h₀ h₁ =>
        subst hv
        exact .pair rfl
          (ih _ (by simp at hsize ⊢; omega) h₀ rfl)
          (ih _ (by simp at hsize ⊢; omega) h₁ rfl)
    | mutLoan hv hforget =>
        exact .mutLoan hv hforget
    | mutBorrow hv hloan hty hinner =>
        rename_i v_c ℓ α_s α β τ_s τ_f τ_p π
        subst hv
        obtain ⟨π'_l, α', τ'_s, τ'_f, hloan', _, hα,
            _, hfuture⟩ :=
          EnvRead.update_subtype_mutLoan_target hlook hsub hloan
        have hctx :
            BC.Ctx.Le ((Γ.kill β).kill α) ((Γ.kill β).kill α') :=
          BC.Ctx.Le.kill_le (hα.kill_mono β)
        have hctxΓ : BC.Ctx.Le Γ ((Γ.kill β).kill α') :=
          ⟨Set.Subset.rfl, fun δ hdead =>
            ((BC.LftDead.mem hdead).kill_mono β).kill_mono α'⟩
        have hfutureSub :
            BC.Subtype ((Γ.kill β).kill α')
              v_c.toBC τ'_f :=
          BC.Subtype.trans
            (hty.1.mono hctx)
            (hfuture.mono hctxΓ)
        exact .mutBorrow rfl hloan' hfutureSub
          (ih _ (by simp at hsize ⊢; omega) hinner rfl)
    | virtualMutLoan hv hforget hinner =>
        subst hv
        exact .virtualMutLoan rfl hforget
          (ih _ (by simp at hsize ⊢; omega) hinner rfl)
    | shrLoan hv hto hforget hinner =>
        subst hv
        exact .shrLoan rfl hto hforget
          (ih _ (by simp at hsize ⊢; omega) hinner rfl)
    | shrBorrow hv => exact .shrBorrow hv
    | box hv hinner =>
        subst hv
        exact .box rfl
          (ih _ (by simp at hsize ⊢; omega) hinner rfl)
    | botNone hv => exact .botNone hv
    | botSome hv hinner =>
        subst hv
        exact .botSome rfl
          (ih _ (by simp at hsize ⊢; omega) hinner rfl)
-/

theorem Value.WellFormed.update_subtype {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out v : Value}
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    (h : Value.WellFormed Γ Ω v) :
    Value.WellFormed Γ (Ω.update i out) v := by
  induction h with
  | lit hv => exact .lit hv
  | pair hv _ _ ih₀ ih₁ => exact .pair hv ih₀ ih₁
  | mutLoan hv => exact .mutLoan hv
  | mutBorrow hv hty hcompat _ ih =>
      exact .mutBorrow hv
        (.intro (.refl rfl) (ToBC.total _))
        (BC.Compat.trans hty.toBCCompatible hcompat) ih
  | virtualMutLoan hv _ ih => exact .virtualMutLoan hv ih
  | shrLoan hv _ ih => exact .shrLoan hv ih
  | shrBorrow hv => exact .shrBorrow hv
  | box hv _ ih => exact .box hv ih
  | bot hv hforget hcompat _ ih =>
      exact .bot hv
        (fun w hw => (hforget w hw).update_subtype hlook hsub)
        hcompat
        (fun w hw => ih w hw)

theorem EnvRead.update_subtype_mutBorrow_origin {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out : Value}
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    {ρ : BC.Path} {ℓ : LoanId} {β : Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hread : EnvRead (Ω.update i out) ρ
      (.mutBorrow ℓ β τ_p v_c)) :
    ∃ ρ₀ γ σ_p w_c,
      EnvRead Ω ρ₀ (.mutBorrow ℓ γ σ_p w_c) ∧
      BC.LftGe Γ γ β ∧ BC.Subtype Γ τ_p σ_p ∧
      ∃ Λ, Subtype Γ Ω Λ w_c v_c := by
  obtain ⟨j, Q⟩ := ρ
  by_cases hj : j = i
  · subst j
    cases hread with
    | base hlook' hr =>
        rw [Env.lookup_update_self hlook] at hlook'
        injection hlook' with hout
        subst out
        obtain ⟨Q₀, γ, σ_p, w_c, hr₀, hγ, hp, hcur⟩ :=
          hsub.mutBorrowOrigin hr
        exact ⟨⟨i, Q₀⟩, γ, σ_p, w_c,
          EnvRead.base hlook hr₀, hγ, hp, Ω.loanSet, hcur⟩
  · cases hread with
    | base hlook' hr =>
        rw [Env.lookup_update_ne (fun heq => hj heq.symm)] at hlook'
        exact ⟨⟨j, Q⟩, β, τ_p, v_c, EnvRead.base hlook' hr,
          BC.LftLe.refl rfl, BC.Subtype.refl rfl, Ω.loanSet,
          Subtype.refl rfl⟩

theorem EnvRead.update_subtype_mutBorrow_target {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out : Value}
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    {ρ : BC.Path} {ℓ : LoanId} {β : Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hread : EnvRead Ω ρ (.mutBorrow ℓ β τ_p v_c)) :
    ∃ ρ' γ τ'_p v'_c,
      EnvRead (Ω.update i out) ρ'
        (.mutBorrow ℓ γ τ'_p v'_c) ∧
      ρ'.pos = ρ.pos ∧
      BC.LftGe Γ β γ ∧ BC.Subtype Γ τ'_p τ_p ∧
      ∃ Λ, Subtype Γ Ω Λ v_c v'_c := by
  obtain ⟨j, Q⟩ := ρ
  by_cases hj : j = i
  · subst j
    cases hread with
    | base hlook' hr =>
        rw [hlook] at hlook'
        injection hlook' with hv
        subst v₀
        obtain ⟨Q', γ, τ'_p, v'_c, hr', hγ, hp, Λ, hcur⟩ :=
          hsub.mutBorrowTarget hr
        exact ⟨⟨i, Q'⟩, γ, τ'_p, v'_c,
          EnvRead.base (Env.lookup_update_self hlook) hr',
          rfl, hγ, hp, Λ, hcur⟩
  · cases hread with
    | base hlook' hr =>
        exact ⟨⟨j, Q⟩, β, τ_p, v_c,
          EnvRead.base (by
            rw [Env.lookup_update_ne (fun heq => hj heq.symm)]
            exact hlook') hr,
          rfl, BC.LftLe.refl rfl, BC.Subtype.refl rfl,
          Ω.loanSet, Subtype.refl rfl⟩

theorem Env.WellFormedAndLive.update_subtype_mlUnique {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out : Value}
    (h : Env.WellFormedAndLive Γ Ω) (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out) :
    ∀ {π π' : BC.Path} {ℓ : LoanId}
      {α_s α α'_s α' : Lifetime}
      {τ_s τ_f τ'_s τ'_f : BC.Value},
      EnvRead (Ω.update i out) π (.mutLoan ℓ α_s α τ_s τ_f) →
      EnvRead (Ω.update i out) π' (.mutLoan ℓ α'_s α' τ'_s τ'_f) →
      π' = π := by
  intro π π' ℓ α_s α α'_s α' τ_s τ_f τ'_s τ'_f hr hr'
  obtain ⟨p, Q⟩ := π
  obtain ⟨p', Q'⟩ := π'
  cases hr with
  | base hp hread =>
    cases hr' with
    | base hp' hread' =>
      by_cases hpi : p = i
      · subst p
        have huniq : v₀.MutLoanUnique := h.root_mutLoanUnique hlook
        have huniq' : Value.MutLoanUnique out :=
          hsub.mutLoanUnique huniq
        rw [Env.lookup_update_self hlook] at hp
        injection hp with hout
        subst out
        by_cases hp'i : p' = i
        · subst p'
          rw [Env.lookup_update_self hlook] at hp'
          injection hp' with hout
          subst hout
          have hQ : Q' = Q := huniq' hread hread'
          subst Q'
          rfl
        · rw [Env.lookup_update_ne (fun heq => hp'i heq.symm)] at hp'
          obtain ⟨Q₀, β, σ_s, σ_f, hread₀, _, _, _⟩ :=
            hsub.mutLoanOrigin hread
          have hold := h.mlUnique
            (EnvRead.base (π := ⟨i, Q₀⟩) hlook hread₀)
            (EnvRead.base (π := ⟨p', Q'⟩) hp' hread')
          cases hold
          exact (hp'i rfl).elim
      · rw [Env.lookup_update_ne (fun heq => hpi heq.symm)] at hp
        by_cases hp'i : p' = i
        · subst p'
          rw [Env.lookup_update_self hlook] at hp'
          injection hp' with hout
          subst out
          obtain ⟨Q₀, β, σ_s, σ_f, hread₀, _, _, _⟩ :=
            hsub.mutLoanOrigin hread'
          have hold := h.mlUnique
            (EnvRead.base (π := ⟨p, Q⟩) hp hread)
            (EnvRead.base (π := ⟨i, Q₀⟩) hlook hread₀)
          cases hold
          exact (hpi rfl).elim
        · rw [Env.lookup_update_ne (fun heq => hp'i heq.symm)] at hp'
          exact h.mlUnique (EnvRead.base hp hread)
            (EnvRead.base hp' hread')

theorem Env.WellFormedAndLive.update_subtype_mbUnique {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out : Value}
    (h : Env.WellFormedAndLive Γ Ω) (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out) :
    ∀ {π π' : BC.Path} {ℓ : LoanId}
      {β β' : Lifetime} {τ_p τ'_p : BC.Value} {v v' : Value},
      EnvRead (Ω.update i out) π (.mutBorrow ℓ β τ_p v) →
      EnvRead (Ω.update i out) π' (.mutBorrow ℓ β' τ'_p v') →
      π' = π := by
  intro π π' ℓ β β' τ_p τ'_p v v' hr hr'
  obtain ⟨p, Q⟩ := π
  obtain ⟨p', Q'⟩ := π'
  cases hr with
  | base hp hread =>
    cases hr' with
    | base hp' hread' =>
      by_cases hpi : p = i
      · subst p
        have huniq' : Value.MutBorrowUnique out :=
          hsub.mutBorrowUnique (h.root_mutBorrowUnique hlook)
        rw [Env.lookup_update_self hlook] at hp
        injection hp with hout
        subst out
        by_cases hp'i : p' = i
        · subst p'
          rw [Env.lookup_update_self hlook] at hp'
          injection hp' with hout
          subst hout
          have hQ : Q' = Q := huniq' hread hread'
          subst Q'
          rfl
        · rw [Env.lookup_update_ne (fun heq => hp'i heq.symm)] at hp'
          obtain ⟨Q₀, γ, σ_p, w, hread₀, _, _, _⟩ :=
            hsub.mutBorrowOrigin hread
          have hold := h.mbUnique
            (EnvRead.base (π := ⟨i, Q₀⟩) hlook hread₀)
            (EnvRead.base (π := ⟨p', Q'⟩) hp' hread')
          cases hold
          exact (hp'i rfl).elim
      · rw [Env.lookup_update_ne (fun heq => hpi heq.symm)] at hp
        by_cases hp'i : p' = i
        · subst p'
          rw [Env.lookup_update_self hlook] at hp'
          injection hp' with hout
          subst out
          obtain ⟨Q₀, γ, σ_p, w, hread₀, _, _, _⟩ :=
            hsub.mutBorrowOrigin hread'
          have hold := h.mbUnique
            (EnvRead.base (π := ⟨p, Q⟩) hp hread)
            (EnvRead.base (π := ⟨i, Q₀⟩) hlook hread₀)
          cases hold
          exact (hpi rfl).elim
        · rw [Env.lookup_update_ne (fun heq => hp'i heq.symm)] at hp'
          exact h.mbUnique (EnvRead.base hp hread)
            (EnvRead.base hp' hread')

theorem Env.WellFormedAndLive.update_subtype_slUnique {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out : Value}
    (h : Env.WellFormedAndLive Γ Ω) (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out) :
    ∀ {π π' : BC.Path} {ℓ : LoanId}
      {α α' : Lifetime} {v v' : Value},
      EnvRead (Ω.update i out) π (.shrLoan ℓ α v) →
      EnvRead (Ω.update i out) π' (.shrLoan ℓ α' v') →
      π' = π := by
  intro π π' ℓ α α' v v' hr hr'
  obtain ⟨p, Q⟩ := π
  obtain ⟨p', Q'⟩ := π'
  cases hr with
  | base hp hread =>
    cases hr' with
    | base hp' hread' =>
      by_cases hpi : p = i
      · subst p
        have huniq' : Value.SharedLoanUnique out := hsub.sharedLoanUnique
          (h.root_sharedLoanUnique hlook)
          (EnvRead.base (π := ⟨i, []⟩) hlook
            (Read.base rfl rfl)).loanSet_subset
        rw [Env.lookup_update_self hlook] at hp
        injection hp with hout
        subst out
        by_cases hp'i : p' = i
        · subst p'
          rw [Env.lookup_update_self hlook] at hp'
          injection hp' with hout
          subst hout
          have hQ : Q' = Q := huniq' hread hread'
          subst Q'
          rfl
        · rw [Env.lookup_update_ne (fun heq => hp'i heq.symm)] at hp'
          rcases hsub.sharedLoanOriginOrFresh hread with
            ⟨Q₀, γ, w, hread₀⟩ | hfresh
          · have hold := h.slUnique
              (EnvRead.base (π := ⟨i, Q₀⟩) hlook hread₀)
              (EnvRead.base (π := ⟨p', Q'⟩) hp' hread')
            cases hold
            exact (hp'i rfl).elim
          · exact (hfresh
              ((EnvRead.base hp' hread').loanSet_subset
                (by simp [Value.loanSet, Value.loans]))).elim
      · rw [Env.lookup_update_ne (fun heq => hpi heq.symm)] at hp
        by_cases hp'i : p' = i
        · subst p'
          rw [Env.lookup_update_self hlook] at hp'
          injection hp' with hout
          subst out
          rcases hsub.sharedLoanOriginOrFresh hread' with
            ⟨Q₀, γ, w, hread₀⟩ | hfresh
          · have hold := h.slUnique
              (EnvRead.base (π := ⟨p, Q⟩) hp hread)
              (EnvRead.base (π := ⟨i, Q₀⟩) hlook hread₀)
            cases hold
            exact (hpi rfl).elim
          · exact (hfresh
              ((EnvRead.base hp hread).loanSet_subset
                (by simp [Value.loanSet, Value.loans]))).elim
        · rw [Env.lookup_update_ne (fun heq => hp'i heq.symm)] at hp'
          exact h.slUnique (EnvRead.base hp hread)
            (EnvRead.base hp' hread')

theorem Env.VmlLinked.update_subtype {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out : Value}
    (h : Env.VmlLinked Γ Ω)
    (hlook : Ω.lookup i = some v₀)
    (hout : out.VmlLinked Γ) :
    Env.VmlLinked Γ (Ω.update i out) := by
  intro π α_s α v τ_s τ_f hread
  obtain ⟨p, Q⟩ := π
  cases hread with
  | base hp hr =>
    by_cases hpi : p = i
    · subst p
      rw [Env.lookup_update_self hlook] at hp
      injection hp with heq
      subst out
      exact hout hr
    · rw [Env.lookup_update_ne (fun heq => hpi heq.symm)] at hp
      exact h (EnvRead.base hp hr)

theorem Env.VmlTyped.update_subtype {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v₀ out : Value}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (h : Env.VmlTyped Γ Ω)
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    (hout : out.VmlTyped Γ (Ω.update i out)) :
    Env.VmlTyped Γ (Ω.update i out) := by
  -- INCOMPLETE PROOF: unchanged reads provide `HasType (Γ.kill α) Ω`; transport to
  -- `Ω.update i out` requires killed-context environment preservation.
  sorry
/-
  intro π α_s α v τ_s τ_f hread
  obtain ⟨p, Q⟩ := π
  cases hread with
  | base hp hr =>
    by_cases hpi : p = i
    · subst p
      rw [Env.lookup_update_self hlook] at hp
      injection hp with heq
      subst out
      exact hout hr
    · rw [Env.lookup_update_ne (fun heq => hpi heq.symm)] at hp
      exact h (EnvRead.base hp hr)
-/

theorem Env.WellFormedAndLive.update_subtype_borrowPromiseCompat
    {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {v₀ out : Value}
    (h : Env.WellFormedAndLive Γ Ω)
    (hlook : Ω.lookup i = some v₀)
    (hwt : Value.WellFormed Γ (Ω.update i out) out) :
    ∀ {π : BC.Path} {ℓ : LoanId} {β : Lifetime}
      {τ_p : BC.Value} {v_c : Value},
      EnvRead (Ω.update i out) π (.mutBorrow ℓ β τ_p v_c) →
      ∃ τ_c, ToBC v_c τ_c ∧ BC.Compat τ_p τ_c := by
  intro π ℓ β τ_p v_c hread
  obtain ⟨p, Q⟩ := π
  cases hread with
  | base hp hr =>
    by_cases hpi : p = i
    · subst p
      rw [Env.lookup_update_self hlook] at hp
      injection hp with heq
      subst out
      have hwtb := Value.WellFormed.read hwt hr
      obtain ⟨τ_c, hty, hc, hinner⟩ :=
        Value.WellFormed.mutBorrow_info hwtb
      cases hty with
      | intro hsub hto =>
          have hcompat := hsub.toBCCompatible
          rw [hto.toBC_eq] at hcompat
          exact ⟨v_c.toBC, ToBC.total v_c,
            BC.Compat.symm (BC.Compat.trans hcompat hc)⟩
    · rw [Env.lookup_update_ne (fun heq => hpi heq.symm)] at hp
      exact h.borrowPromiseCompat (EnvRead.base hp hr)

theorem Env.WellFormedAndLive.update_subtype_relatedMutb
    {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {v₀ out : Value}
    (h : Env.WellFormedAndLive Γ Ω)
    (hlook : Ω.lookup i = some v₀)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    (hal_out : Value.AllLive Γ out)
    (hmut_out : out.MutLoanLinked Γ)
    {π_l π_b : BC.Path} {ℓ : LoanId}
    {α_s α β : Lifetime} {τ_s τ_f τ_p τ_c : BC.Value}
    {v_c : Value}
    (hloan : EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f))
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ β τ_p v_c))
    (hto_c : ToBC v_c τ_c)
    (hdisj : BC.Path.Disjoint π_l π_b)
    (hrel : relatedMutb Γ α_s α τ_s τ_f β τ_p τ_c) :
    ∃ π'_l π'_b α' β' τ'_s τ'_f τ'_p τ'_c v'_c,
      EnvRead (Ω.update i out) π'_l
        (.mutLoan ℓ α_s α' τ'_s τ'_f) ∧
      EnvRead (Ω.update i out) π'_b
        (.mutBorrow ℓ β' τ'_p v'_c) ∧
      ToBC v'_c τ'_c ∧
      BC.Path.Disjoint π'_l π'_b ∧
      relatedMutb Γ α_s α' τ'_s τ'_f β' τ'_p τ'_c := by
  -- INCOMPLETE PROOF: matching-loan future contracts now live in `Γ.kill α`; the
  -- origin/target link interfaces currently return outer-context evidence.
  sorry
/-
  obtain ⟨π'_l, α', τ'_s, τ'_f, hloan', hpos_l,
      hα, heq, hfuture⟩ :=
    EnvRead.update_subtype_mutLoan_target hlook hsub hloan
  obtain ⟨π'_b, β', τ'_p, v'_c, hborrow', hpos_b,
      hβ, hp, Λ', hcur⟩ :=
    EnvRead.update_subtype_mutBorrow_target hlook hsub hborrow
  let τ'_c := v'_c.toBC
  have hto'_c : ToBC v'_c τ'_c := ToBC.total v'_c
  have hcur_bc : BC.Compat τ_c τ'_c := by
    simpa [τ'_c, hto_c.toBC_eq] using hcur.toBCCompatible
  have hshape : τ'_c.shape = τ_c.shape :=
    (BC.Compat_iff_shape.mp hcur_bc).symm
  have hlive_b : BC.LftLive Γ β' := by
    obtain ⟨p, Q⟩ := π'_b
    cases hborrow' with
    | base hlook' hr =>
      by_cases hpi : p = i
      · subst p
        rw [Env.lookup_update_self hlook] at hlook'
        injection hlook' with hout
        subst out
        exact (Value.AllLive.read hal_out hr).1
      · rw [Env.lookup_update_ne (fun heq => hpi heq.symm)] at hlook'
        exact (h.allLive_of_envRead (EnvRead.base hlook' hr)).1
  obtain ⟨htarget, hshared⟩ :
      BC.Subtype Γ τ'_s τ'_f ∧
      BC.SharedSubtype Γ τ'_s τ'_f := by
    obtain ⟨p, Q⟩ := π'_l
    cases hloan' with
    | base hlook' hr =>
      by_cases hpi : p = i
      · subst p
        rw [Env.lookup_update_self hlook] at hlook'
        injection hlook' with hout
        subst out
        exact (hmut_out hr).2
      · rw [Env.lookup_update_ne (fun heq => hpi heq.symm)] at hlook'
        exact (h.mutLoanLinked_of_envRead
          (EnvRead.base hlook' hr)) (Read.base rfl rfl) |>.2
  have hdisj' : BC.Path.Disjoint π'_l π'_b := by
    by_cases hsame : π_l.pos = π_b.pos
    · obtain ⟨p_l, Q_l⟩ := π_l
      obtain ⟨p_b, Q_b⟩ := π_b
      simp only at hsame
      subst p_b
      cases hloan with
      | base hlook_l hread_l =>
        cases hborrow with
        | base hlook_b hread_b =>
          have hlocal : BC.PathElems.Disjoint Q_l Q_b :=
            ⟨fun hp => hdisj.1 ⟨rfl, hp⟩,
              fun hp => hdisj.2 ⟨rfl, hp⟩⟩
          by_cases hpi : p_l = i
          · subst p_l
            rw [hlook] at hlook_l hlook_b
            injection hlook_l with hv_l
            injection hlook_b with hv_b
            subst v₀
            subst hv_b
            obtain ⟨Q_l₂, Q_b₂, α_s₂, α₂, β₂,
                σ_s, σ_f, σ_p, σ_c, w_c,
                hloan₂, hborrow₂, hto₂, hdisj₂, hrel₂⟩ :=
              hsub.relatedMutbTarget hal_out hmut_out
                hread_l hread_b hto_c hlocal hrel
            have hloan₂E : EnvRead (Ω.update i out) ⟨i, Q_l₂⟩
                (.mutLoan ℓ α_s₂ α₂ σ_s σ_f) :=
              EnvRead.base (Env.lookup_update_self hlook) hloan₂
            have hborrow₂E : EnvRead (Ω.update i out) ⟨i, Q_b₂⟩
                (.mutBorrow ℓ β₂ σ_p w_c) :=
              EnvRead.base (Env.lookup_update_self hlook) hborrow₂
            have heql := h.update_subtype_mlUnique hlook hsub
              hloan' hloan₂E
            have heqb := h.update_subtype_mbUnique hlook hsub
              hborrow' hborrow₂E
            rw [← heql, ← heqb]
            exact ⟨fun hp => hdisj₂.1 hp.2,
              fun hp => hdisj₂.2 hp.2⟩
          · obtain ⟨q_l, R_l⟩ := π'_l
            obtain ⟨q_b, R_b⟩ := π'_b
            simp only at hpos_l hpos_b
            subst q_l
            subst q_b
            have hloanOld : EnvRead Ω ⟨p_l, R_l⟩
                (.mutLoan ℓ α_s α' τ'_s τ'_f) := by
              cases hloan' with
              | base hlook' hr =>
                  rw [Env.lookup_update_ne
                    (fun heq => hpi heq.symm)] at hlook'
                  exact EnvRead.base hlook' hr
            have hborrowOld : EnvRead Ω ⟨p_l, R_b⟩
                (.mutBorrow ℓ β' τ'_p v'_c) := by
              cases hborrow' with
              | base hlook' hr =>
                  rw [Env.lookup_update_ne
                    (fun heq => hpi heq.symm)] at hlook'
                  exact EnvRead.base hlook' hr
            have heql := h.mlUnique
              (EnvRead.base hlook_l hread_l) hloanOld
            have heqb := h.mbUnique
              (EnvRead.base hlook_b hread_b) hborrowOld
            rw [heql, heqb]
            exact hdisj
    · obtain ⟨q_l, R_l⟩ := π'_l
      obtain ⟨q_b, R_b⟩ := π'_b
      simp only at hpos_l hpos_b
      have hne : q_l ≠ q_b := by
        intro heq
        apply hsame
        rw [← hpos_l, ← hpos_b, heq]
      exact ⟨fun hp => hne hp.1,
        fun hp => hne hp.1.symm⟩
  exact ⟨π'_l, π'_b, α', β', τ'_s, τ'_f, τ'_p,
    τ'_c, v'_c, hloan', hborrow', hto'_c, hdisj',
    hrel.transport hα heq htarget hfuture hshared
      hβ hp hshape hlive_b⟩
-/

theorem Env.SimInvariant.updateSubtypeNamed {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {b : TypedBinder} {v₀ out : Value}
    {x : String}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hget : Ω.bindings[i]? = some (b, v₀))
    (hb : b.binder = .named x)
    (hsub : Subtype Γ Ω Ω.loanSet v₀ out)
    (hal_out : Value.AllLive Γ out)
    (hwt_out : Value.WellFormed Γ Ω out)
    (hlink_out : out.VmlLinked Γ)
    (hvml_out : out.VmlTyped Γ Ω)
    (hmut_out : out.MutLoanLinked Γ) :
    Env.SimInvariant Γ [] (Ω.update i out) := by
  -- MIGRATION: composes the context-sensitive write-preservation obligations
  -- for VML typing, related mutable loans, and acyclicity.
  sorry
/-
  obtain ⟨⟨hwf, hlink, hvml, _, hanon⟩, hacyc⟩ := hinv
  change Env.WellFormedAndLive Γ Ω at hwf
  change Env.VmlLinked Γ Ω at hlink
  change Env.VmlTyped Γ Ω at hvml
  change Env.BorrowAcyclic Ω at hacyc
  have hlook : Ω.lookup i = some v₀ := by
    unfold Env.lookup
    rw [hget]
    rfl
  have hmlUnique : ∀ {π π' : BC.Path} {ℓ : LoanId}
      {α_s α α'_s α' : Lifetime}
      {τ_s τ_f τ'_s τ'_f : BC.Value},
      EnvRead (Ω.update i out) π (.mutLoan ℓ α_s α τ_s τ_f) →
      EnvRead (Ω.update i out) π' (.mutLoan ℓ α'_s α' τ'_s τ'_f) →
      π' = π :=
    hwf.update_subtype_mlUnique hlook hsub
  have hmbUnique : ∀ {π π' : BC.Path} {ℓ : LoanId}
      {β β' : Lifetime} {τ_p τ'_p : BC.Value} {v v' : Value},
      EnvRead (Ω.update i out) π (.mutBorrow ℓ β τ_p v) →
      EnvRead (Ω.update i out) π' (.mutBorrow ℓ β' τ'_p v') →
      π' = π :=
    hwf.update_subtype_mbUnique hlook hsub
  have hslUnique : ∀ {π π' : BC.Path} {ℓ : LoanId}
      {α α' : Lifetime} {v v' : Value},
      EnvRead (Ω.update i out) π (.shrLoan ℓ α v) →
      EnvRead (Ω.update i out) π' (.shrLoan ℓ α' v') →
      π' = π :=
    hwf.update_subtype_slUnique hlook hsub
  have hsep₀ : v₀.SharedSeparated := by
    intro Q_l Q_b k α β u P σ hloan hborrow
    obtain ⟨π_l, π', γ, u_l, u', hread_l, hdisj,
        hγ, hpe, hrel⟩ :=
      hwf.sbToSl (EnvRead.base (π := ⟨i, Q_b⟩) hlook hborrow)
    have hread_l₀ : EnvRead Ω ⟨i, Q_l⟩ (.shrLoan k α u) :=
      EnvRead.base hlook hloan
    have heq := hwf.slUnique hread_l hread_l₀
    rw [← heq] at hdisj
    exact ⟨fun hp => hdisj.1 ⟨rfl, hp⟩,
      fun hp => hdisj.2 ⟨rfl, hp⟩⟩
  have hids₀ : v₀.SharedBorrowIdsIn Ω.loanSet := by
    intro Q k P α σ hborrow
    obtain ⟨π_l, π', γ, u_l, u', hread_l, hdisj,
        hγ, hpe, hrel⟩ :=
      hwf.sbToSl (EnvRead.base (π := ⟨i, Q⟩) hlook hborrow)
    exact hread_l.loanSet_subset
      (by simp [Value.loanSet, Value.loans])
  have hsep_out : out.SharedSeparated :=
    hsub.sharedSeparated hsep₀ hids₀
  have hwf' : Env.WellFormedAndLive Γ (Ω.update i out) := by
    refine {
      lftWf := hwf.lftWf
      bindingsWf := update_forall hget
        (fun p hp =>
          (hwf.bindingsWf p hp).update_subtype hlook hsub)
        (hwt_out.update_subtype hlook hsub)
      mlToMb := ?_
      mbToMl := ?_
      borrowPromiseCompat :=
        hwf.update_subtype_borrowPromiseCompat hlook
          (hwt_out.update_subtype hlook hsub)
      allLive := update_forall hget hwf.allLive hal_out
      mlUnique := hmlUnique
      mbUnique := hmbUnique
      slUnique := hslUnique
      sbToSl := ?_
    }
    · intro π_l ℓ α_s α τ_s τ_f hloan
      obtain ⟨π₀_l, β, σ_s, σ_f, hloan₀, hβ, heq,
          hfuture⟩ :=
        EnvRead.update_subtype_mutLoan_origin hlook hsub hloan
      obtain ⟨π₀_b, γ, τ_p, v_c, τ_c, hborrow₀,
          hto_c, hdisj₀, hrel₀⟩ := hwf.mlToMb hloan₀
      obtain ⟨π'_l, π'_b, α', γ', τ'_s, τ'_f,
          τ'_p, τ'_c, v'_c, hloan', hborrow', hto'_c,
          hdisj', hrel'⟩ :=
        hwf.update_subtype_relatedMutb hlook hsub hal_out hmut_out
          hloan₀ hborrow₀ hto_c hdisj₀ hrel₀
      have heq_l := hmlUnique hloan hloan'
      rw [heq_l] at hloan'
      have hvalue := EnvRead.det hloan hloan'
      injection hvalue with _ _ hα hτs hτf
      subst α'
      subst τ'_s
      subst τ'_f
      rw [heq_l] at hdisj'
      exact ⟨π'_b, γ', τ'_p, v'_c, τ'_c,
        hborrow', hto'_c, hdisj', hrel'⟩
    · intro π_b ℓ β τ_p v_c hborrow
      obtain ⟨π₀_b, γ, σ_p, w_c, hborrow₀, hγ, hp,
          Λ, hcur⟩ :=
        EnvRead.update_subtype_mutBorrow_origin hlook hsub hborrow
      obtain ⟨π₀_l, α_s, α, τ_s, τ_f, τ_c, hloan₀,
          hto_c, hdisj₀, hrel₀⟩ := hwf.mbToMl hborrow₀
      obtain ⟨π'_l, π'_b, α', γ', τ'_s, τ'_f,
          τ'_p, τ'_c, v'_c, hloan', hborrow', hto'_c,
          hdisj', hrel'⟩ :=
        hwf.update_subtype_relatedMutb hlook hsub hal_out hmut_out
          hloan₀ hborrow₀ hto_c hdisj₀ hrel₀
      have heq_b := hmbUnique hborrow hborrow'
      rw [heq_b] at hborrow'
      have hvalue := EnvRead.det hborrow hborrow'
      injection hvalue with _ hβ hτp hvc
      subst γ'
      subst τ'_p
      subst v'_c
      have htoeq := ToBC.det hto'_c (ToBC.total v_c)
      subst τ'_c
      rw [heq_b] at hdisj'
      exact ⟨π'_l, α_s, α', τ'_s, τ'_f, v_c.toBC,
        hloan', ToBC.total v_c, hdisj', hrel'⟩
    · intro π_b ℓ P β τ_b hborrow
      obtain ⟨π₀_b, α, τ₀, hborrow₀, hβα, hss⟩ :=
        sharedWrite_sharedBorrow_origin hlook hsub hborrow
      obtain ⟨π₀_l, π₀', γ, v_l, v_a, hloan₀,
          hdisj₀, hαγ, hpe₀, hrel₀⟩ := hwf.sbToSl hborrow₀
      obtain ⟨π_l, δ, v'_l, Λ_l, hloan, hγδ, hsub_l⟩ :=
        sharedWrite_sharedLoan_target hlook hsub hloan₀
      have hpeβ := hpe₀.deref_mono hβα
      obtain ⟨v'_a, π', Λ_a, hpe, hsub_a⟩ :=
        PlaceEval.sharedWrite_subtype hlook hsub hpeβ
          (Or.inr ⟨β, rfl⟩) hsub_l π_l
      have hrel : SharedSubtypeVT Γ (Ω.update i out) v'_a τ_b :=
        (((hrel₀.1.subtype hsub_a).sharedWrite hlook hsub).trans hss)
      have hdisj : BC.Path.Disjoint π_l π_b := by
        obtain ⟨p_l, Q_l⟩ := π_l
        obtain ⟨p_b, Q_b⟩ := π_b
        by_cases hp : p_l = p_b
        · subst p_b
          cases hloan with
          | base hlook_l hread_l =>
            cases hborrow with
            | base hlook_b hread_b =>
              by_cases hpi : p_l = i
              · subst p_l
                rw [Env.lookup_update_self hlook] at hlook_l hlook_b
                injection hlook_l with hout_l
                injection hlook_b with hout_b
                subst out
                subst hout_b
                have hd := hsep_out hread_l hread_b
                exact ⟨fun hpre => hd.1 hpre.2,
                  fun hpre => hd.2 hpre.2⟩
              · rw [Env.lookup_update_ne
                    (fun heq => hpi heq.symm)] at hlook_l hlook_b
                have hloanOld : EnvRead Ω ⟨p_l, Q_l⟩
                    (.shrLoan ℓ δ v'_l) :=
                  EnvRead.base hlook_l hread_l
                have hborrowOld : EnvRead Ω ⟨p_l, Q_b⟩
                    (.shrBorrow ℓ P β τ_b) :=
                  EnvRead.base hlook_b hread_b
                obtain ⟨π_old, π_a, ε, w_l, w_a,
                    hloanMatch, hdisjOld, hleOld, hpeOld, hrelOld⟩ :=
                  hwf.sbToSl hborrowOld
                have heq_l := hwf.slUnique hloanMatch hloanOld
                rw [← heq_l] at hdisjOld
                exact hdisjOld
        · exact ⟨fun hpre => hp hpre.1,
            fun hpre => hp hpre.1.symm⟩
      exact ⟨π_l, π', δ, v'_l, v'_a, hloan, hdisj,
        BC.LftLe.trans (BC.LftLe.trans hβα hαγ) hγδ,
        hpe, hrel, by
          exact BC.Compat.trans
            (BC.Compat.symm hsub_a.toBCCompatible)
            (BC.Compat.trans hrel₀.2 hss.toCompat)⟩
  exact ⟨⟨hwf',
    hlink.update_subtype hlook hlink_out,
    hvml.update_subtype hwf hlook hsub hvml_out,
    hanon.update_named hget hb⟩,
    hacyc.update_subtype hlook hsub⟩
-/

theorem Subtype.forall₂_refl {Γ : BC.LftCtx} (Ω : Env)
    (Λ : Finset LoanId) :
    ∀ bindings : List (TypedBinder × Value),
      List.Forall₂
        (fun p p' => p.1 = p'.1 ∧ Subtype Γ Ω Λ p.2 p'.2)
        bindings bindings
  | [] => .nil
  | _ :: ps =>
      .cons ⟨rfl, .refl rfl⟩ (Subtype.forall₂_refl Ω Λ ps)

theorem EnvSubtype.update {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {b : TypedBinder} {v out : Value}
    (hget : Ω.bindings[i]? = some (b, v))
    (hsub : Subtype Γ Ω Ω.loanSet v out) :
    EnvSubtype Γ Ω (Ω.update i out) := by
  have key : ∀ {bindings : List (TypedBinder × Value)}
      {i : Nat} {b : TypedBinder} {v out : Value}
      {Λ : Finset LoanId},
      bindings[i]? = some (b, v) →
      Subtype Γ Ω Λ v out →
      List.Forall₂
        (fun p p' => p.1 = p'.1 ∧ Subtype Γ Ω Λ p.2 p'.2)
        bindings (bindings.set i (b, out)) := by
    intro bindings
    induction bindings with
    | nil => intro i; simp
    | cons head tail ih =>
      intro i b v out Λ hget hsub
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst head
          simp only [List.set_cons_zero]
          exact .cons ⟨rfl, hsub⟩
            (Subtype.forall₂_refl Ω Λ tail)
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

private theorem retargetEnvAux {Γ : BC.LftCtx}
    (pre suffix : List (TypedBinder × Value))
    (targets : List (String × BC.Value))
    (hinv : Env.SimInvariant Γ []
      (⟨pre ++ suffix⟩ : Env))
    (hbc : List.Forall₂
      (fun p p' => p.1 = p'.1 ∧ BC.Subtype Γ p.2 p'.2)
      (bindingsToBC suffix) targets)
    (hall : ∀ p ∈ targets, BC.Value.AllLive Γ p.2) :
    ∃ Ω',
      Reorg Γ (⟨pre ++ suffix⟩ : Env) Γ Ω' ∧
      Env.SimInvariant Γ [] Ω' ∧
      Ω'.toBC.bindings = bindingsToBC pre ++ targets := by
  induction suffix generalizing pre targets with
  | nil =>
      simp only [bindingsToBC] at hbc
      cases hbc
      exact ⟨⟨pre⟩, by simpa using
          (Reorg.refl (Γ := Γ) (Ω := (⟨pre⟩ : Env))),
        by simpa using hinv, by simp [Env.toBC]⟩
  | cons head tail ih =>
      obtain ⟨b, v⟩ := head
      cases hb : b.binder with
      | anon =>
          have hinv' : Env.SimInvariant Γ []
              (⟨(pre ++ [(b, v)]) ++ tail⟩ : Env) := by
            simpa [List.append_assoc] using hinv
          have hbc' : List.Forall₂
              (fun p p' => p.1 = p'.1 ∧ BC.Subtype Γ p.2 p'.2)
              (bindingsToBC tail) targets := by
            simpa [bindingsToBC, hb] using hbc
          obtain ⟨Ω', hreorg, hinv'', hto⟩ :=
            ih (pre ++ [(b, v)]) targets hinv' hbc' hall
          exact ⟨Ω', by simpa [List.append_assoc] using hreorg,
            hinv'', by simpa [bindingsToBC, hb, List.append_assoc] using hto⟩
      | named x =>
          simp only [bindingsToBC, List.filterMap_cons, hb] at hbc
          change List.Forall₂ _
            ((x, v.toBC) :: bindingsToBC tail) targets at hbc
          cases hbc with
          | cons hhead htail =>
            rename_i target targets
            obtain ⟨x', τ'⟩ := target
            obtain ⟨hx, hsub_bc⟩ := hhead
            have hx' : x = x' := by simpa using hx
            subst x'
            have htarget_live : BC.Value.AllLive Γ τ' :=
              hall (x, τ') (by simp)
            let Ωcur : Env := ⟨pre ++ (b, v) :: tail⟩
            have hget : Ωcur.bindings[pre.length]? = some (b, v) := by
              simp [Ωcur]
            have hread : EnvRead Ωcur ⟨pre.length, []⟩ v :=
              EnvRead.base (by
                unfold Env.lookup
                rw [hget]
                rfl) (Read.base rfl rfl)
            have hwf : Env.WellFormedAndLive Γ Ωcur := by
              simpa [Ωcur] using hinv.1.1
            have hal_v : Value.AllLive Γ v := hwf.allLive_of_envRead hread
            have hwt_v : Value.WellFormed Γ Ωcur v :=
              hwf.wellTyped_of_envRead hread
            have hlink_v : v.VmlLinked Γ := by
              intro P α_s α w τ_s τ_f hr
              exact hinv.1.2.1 (hread.append hr)
            have hvml_v : v.VmlTyped Γ Ωcur :=
              Env.VmlTyped.value_of_envRead (Γ := Γ)
                hinv.1.2.2.1 hread
            have hmut_v : v.MutLoanLinked Γ :=
              hwf.mutLoanLinked_of_envRead hread
            have hborrow_v : v.MutBorrowLinked Γ Ωcur :=
              hwf.mutBorrowLinked_of_envRead hread
            obtain ⟨out, hsub, hto_out, hal_out, hwt_out,
                hlink_out, hvml_out, hmut_out⟩ :=
              BC.Subtype.retargetValue hwf.lftWf hsub_bc hwf hread
                (ToBC.total v) hal_v hwt_v hlink_v hvml_v hmut_v
                hborrow_v hread.loanSet_subset htarget_live
            have hinv_upd : Env.SimInvariant Γ []
                (Ωcur.update pre.length out) :=
              Env.SimInvariant.updateSubtypeNamed hinv hget hb hsub
                hal_out hwt_out hlink_out hvml_out hmut_out
            have henvSub : EnvSubtype Γ Ωcur
                (Ωcur.update pre.length out) :=
              EnvSubtype.update hget hsub
            have hstep : Reorg Γ Ωcur Γ
                (Ωcur.update pre.length out) :=
              Reorg.single (DirectReorg.subtype rfl henvSub
                hinv_upd.1.1.allLive)
            have hcurEq : Ωcur.update pre.length out =
                (⟨(pre ++ [(b, out)]) ++ tail⟩ : Env) := by
              rw [Env.update_prefix_head]
              simp [List.append_assoc]
            have hall_tail : ∀ p ∈ targets,
                BC.Value.AllLive Γ p.2 := by
              intro p hp
              exact hall p (by simp [hp])
            have hinv_tail : Env.SimInvariant Γ []
                (⟨(pre ++ [(b, out)]) ++ tail⟩ : Env) := by
              rw [← hcurEq]
              exact hinv_upd
            obtain ⟨Ω', hreorg, hinv', hto⟩ :=
              ih (pre ++ [(b, out)]) targets
                hinv_tail htail hall_tail
            have hstep' : Reorg Γ Ωcur Γ
                (⟨(pre ++ [(b, out)]) ++ tail⟩ : Env) := by
              rw [← hcurEq]
              exact hstep
            refine ⟨Ω', Reorg.trans (by simpa [Ωcur] using hstep')
              hreorg, hinv', ?_⟩
            rw [hto]
            simp [bindingsToBC, hb, hto_out.toBC_eq, List.append_assoc,
              List.filterMap_append]

theorem Env.SimInvariant.retarget {Γ : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hsub : BC.EnvSubtype Γ Ω.toBC Ω_r')
    (hall : BC.Env.AllLive Γ Ω_r') :
    ∃ Ω',
      Reorg Γ Ω Γ Ω' ∧
      Env.SimInvariant Γ [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  cases Ω with
  | mk bindings =>
    cases Ω_r' with
    | mk targets =>
      change List.Forall₂
        (fun p p' => p.1 = p'.1 ∧ BC.Subtype Γ p.2 p'.2)
        (bindingsToBC bindings) targets at hsub
      obtain ⟨Ω', hreorg, hinv', hto⟩ :=
        retargetEnvAux [] bindings targets (by simpa using hinv)
          hsub hall
      exact ⟨Ω', by simpa using hreorg, hinv',
        congrArg BC.Env.mk (by
          simpa [Env.toBC, bindingsToBC] using hto)⟩

end BorrowCheck.LLBCA

-/
