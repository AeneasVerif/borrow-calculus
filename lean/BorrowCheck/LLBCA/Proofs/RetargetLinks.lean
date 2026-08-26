import BorrowCheck.LLBCA.Proofs.RetargetComplete
import BorrowCheck.LLBCA.Proofs.Path

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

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

/-- The latest future view stored by a mutable loan reachable inside a
    well-formed value is a well-formed BC type. -/
private theorem wf_latestFuture {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
    {Q : BC.PathElems} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hwf : v.WellFormed D Δ Γ) (hread : Read v Q (.mutLoan vis ℓ α₀ α τ_f τs)) :
    BC.Value.WellFormed D Δ.toBC (latestFuture τ_f τs) :=
  mutLoan_wf_view (hwf.read hread) (latestFuture_mem τ_f τs)

inductive SubtypeSteps (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Value → Value → Prop where
  | refl {v : Value} : SubtypeSteps D Δ Γ v v
  | step {Λ : Finset LoanId} {v v' : Value} :
      Subtype D Δ Γ Λ v v' → SubtypeSteps D Δ Γ v v'
  | trans {v₀ v₁ v₂ : Value} :
      SubtypeSteps D Δ Γ v₀ v₁ →
      SubtypeSteps D Δ Γ v₁ v₂ →
      SubtypeSteps D Δ Γ v₀ v₂

structure Value.MutLoanTargets
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (source target : Value) : Prop where
  read : ∀ {Q : BC.PathElems} {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value},
    Read source Q (.mutLoan vis ℓ α₀ α τ_f τs) →
    ∃ (Q' : BC.PathElems) (vis' : Bool) (β : Lifetime)
      (τs' : List BC.Value),
      Read target Q' (.mutLoan vis' ℓ α₀ β τ_f τs') ∧
      PathElems.branches Q' = PathElems.branches Q ∧
      BC.LftLe Γ (some α) (some β) ∧
      BC.Subtype D Δ.toBC Γ (latestFuture τ_f τs)
        (latestFuture τ_f τs')

theorem Value.MutLoanTargets.refl {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Value} :
    v.MutLoanTargets D Δ Γ v := by
  constructor
  intro Q vis ℓ α₀ α τ_f τs hread
  exact ⟨Q, vis, α, τs, hread, rfl, .refl rfl, .refl rfl⟩

theorem Value.MutLoanTargets.trans {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (h₀₁ : v₀.MutLoanTargets D Δ Γ v₁)
    (h₁₂ : v₁.MutLoanTargets D Δ Γ v₂) :
    v₀.MutLoanTargets D Δ Γ v₂ := by
  constructor
  intro Q vis ℓ α₀ α τ_f τs hread
  obtain ⟨Q₁, vis₁, β, τs₁, hread₁, hbranches₀₁, hαβ, hτ₀₁⟩ :=
    h₀₁.read hread
  obtain ⟨Q₂, vis₂, γ, τs₂, hread₂, hbranches₁₂, hβγ, hτ₁₂⟩ :=
    h₁₂.read hread₁
  exact ⟨Q₂, vis₂, γ, τs₂, hread₂,
    hbranches₁₂.trans hbranches₀₁,
    .trans hαβ hβγ,
    BC.Subtype.trans hτ₀₁ hτ₁₂⟩

theorem Value.MutLoanTargets.chain {Δ : TyVarCtx}
    {Γ : LftCtx} {vl : List Value} {n : Nat}
    {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.MutLoanTargets D Δ Γ
        (vl[i]?.getD default)
        (vl[i + 1]?.getD default)) :
    source.MutLoanTargets D Δ Γ target := by
  constructor
  intro Q vis ℓ α₀ α τ_f τs hread
  have hstart : vl[0]?.getD default = source := by
    simp [hfirst]
  have hend : vl[n]?.getD default = target := by
    simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      ∃ (Q' : BC.PathElems) (vis' : Bool) (β : Lifetime)
        (τs' : List BC.Value),
        Read (vl[i]?.getD default) Q'
          (.mutLoan vis' ℓ α₀ β τ_f τs') ∧
        PathElems.branches Q' = PathElems.branches Q ∧
        BC.LftLe Γ (some α) (some β) ∧
        BC.Subtype D Δ.toBC Γ (latestFuture τ_f τs)
          (latestFuture τ_f τs') := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact ⟨Q, vis, α, τs, hread, rfl, .refl rfl, .refl rfl⟩
    | succ i ih =>
        have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        obtain ⟨Qᵢ, visᵢ, β, τsᵢ, hreadᵢ,
            hbranchesᵢ, hαβ, hsubᵢ⟩ := ih hi'
        obtain ⟨Q', vis', γ, τs', hread',
            hbranches', hβγ, hsub'⟩ :=
          (hsteps i hlt).read hreadᵢ
        exact ⟨Q', vis', γ, τs', hread',
          hbranches'.trans hbranchesᵢ,
          .trans hαβ hβγ,
          BC.Subtype.trans hsubᵢ hsub'⟩
  obtain ⟨Q', vis', β, τs', hread', hbranches, hαβ, hsub'⟩ :=
    hprefix n (Nat.le_refl n)
  rw [hend] at hread'
  exact ⟨Q', vis', β, τs', hread',
    hbranches, hαβ, hsub'⟩

theorem Subtype.mutLoanTargets {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hwf : v.WellFormed D Δ Γ)
    (hsub : Subtype D Δ Γ Λ v v') :
    v.MutLoanTargets D Δ Γ v' := by
  revert hwf
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ source target _ =>
      source.WellFormed D Δ Γ → source.MutLoanTargets D Δ Γ target)
    (motive_2 := fun _ _ _ => True)
  case refl =>
    intro Λ source target heq hwfS
    subst target
    exact Value.MutLoanTargets.refl
  case transRule =>
    intro Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ hwfS
    exact (ih₀₁ hwfS).trans
      (ih₁₂ (Value.WellFormed.subtype hD hwfS h₀₁))
  case mutBorrow =>
    intro Λ source target ℓ α₀ α β τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih hwfS
    subst source
    have ih := ih hwfS.2.2.1
    subst target
    constructor
    intro Q vis k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', vis', δ, τs', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.deref :: Q', vis', δ, τs',
              Read.derefMutBorrow rfl rfl hread',
              hbranches, hγδ, hsub'⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrow =>
    intro Λ source target α β τ_p τ'_p τ_c τ'_c inner
      hsource htarget hle hp hc hwfS
    subst source
    subst target
    constructor
    intro Q vis ℓ α₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            cases inner with
            | none => simp [Value.childAt] at hchild
            | some inner =>
                simp only [Value.childAt,
                  Option.some.injEq] at hchild
                subst child
                exact ⟨.bot :: Q, vis, γ, τs,
                  Read.deadMutBorrow rfl rfl hread,
                  rfl, .refl rfl, .refl rfl⟩
        | field _ => simp [Value.childAt] at hchild
  case shrBorrow =>
    intro Λ source target ℓ P α₀ τ₀ α β τ τ'
      hsource htarget hle hshared hwfS
    subst source
    subst target
    constructor
    intro Q vis k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrow =>
    intro Λ source target α β τ τ' inner
      hsource htarget hle hshared hwfS
    subst source
    subst target
    constructor
    intro Q vis ℓ α₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            cases inner with
            | none => simp [Value.childAt] at hchild
            | some inner =>
                simp only [Value.childAt,
                  Option.some.injEq] at hchild
                subst child
                exact ⟨.bot :: Q, vis, γ, τs,
                  Read.deadShrBorrow rfl rfl hread,
                  rfl, .refl rfl, .refl rfl⟩
        | field _ => simp [Value.childAt] at hchild
  case mutLoan =>
    intro Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead hwfS
    subst source
    subst target
    constructor
    intro Q vis_k k γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hvis hℓ hα₀ hα hτ_f hτs
        subst_vars
        exact ⟨[], vis', β, τs', Read.base rfl rfl, rfl, hle,
          subtypeSequence.prefixLatest hD hprefix hwfS.2.2.2.1 hseq⟩
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoan =>
    intro Λ source target inner inner' α₀ α β τ_f τ_v
      τs τs' hsource htarget hle hprefix hinner
      hseq hto hbase hforget ih _ hwfS
    subst source
    have ih := ih hwfS.1
    subst target
    constructor
    intro Q vis ℓ γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', vis', δ, σs', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.loan :: Q', vis', δ, σs',
              Read.virtualMutLoan rfl rfl hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoan =>
    intro Λ source target inner inner' α β
      hsource htarget hle hinner ih hwfS
    subst source
    have ih := ih hwfS
    subst target
    constructor
    intro Q vis ℓ γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', vis', δ, τs', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.loan :: Q', vis', δ, τs',
              Read.fakeMutLoan rfl rfl hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanDeadLeft =>
    intro Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih hwfS
    subst source
    have hwfChain : ∀ i (hi : i < vl.length),
        vl[i].WellFormed D Δ Γ := by
      intro i
      induction i with
      | zero => intro _; rw [hfirst]; exact hwfS.1
      | succ i ihi =>
          intro hi
          exact Value.WellFormed.subtype hD (ihi (by omega))
            (hsubs i (by omega))
    have ih := fun i hi => ih i hi (hwfChain i (by omega))
    constructor
    intro Q vis ℓ γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨hfirst', hlast', ih'⟩ :=
              listChain_getD hlen hfirst hlast ih
            have hchain : inner.MutLoanTargets D Δ Γ target :=
              Value.MutLoanTargets.chain  hfirst' hlast' ih'
            obtain ⟨Q', vis', δ, σs', hread',
                hbranches, hγδ, hsub'⟩ :=
              hchain.read hread
            exact ⟨Q', vis', δ, σs', hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoanDeadLeft =>
    intro Λ source target inner α hsource hdead hinner ih hwfS
    subst source
    have ih := ih hwfS
    constructor
    intro Q vis ℓ γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', vis', δ, τs', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨Q', vis', δ, τs', hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoan =>
    intro Λ source target inner inner' ℓ α β
      hsource htarget hle hinner ih hwfS
    subst source
    have ih := ih hwfS
    subst target
    constructor
    intro Q vis k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', vis', δ, τs', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.loan :: Q', vis', δ, τs',
              Read.shrLoan rfl rfl hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanDeadLeft =>
    intro Λ source target inner ℓ α
      hsource hdead hinner ih hwfS
    subst source
    have ih := ih hwfS
    constructor
    intro Q vis k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', vis', δ, τs', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨Q', vis', δ, τs', hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case box =>
    intro Λ source target inner inner'
      hsource htarget hinner ih hwfS
    subst source
    have ih := ih hwfS
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', vis', β, τs', hread',
                hbranches, hαβ, hsub'⟩ :=
              ih.read hread
            exact ⟨.deref :: Q', vis', β, τs',
              Read.derefBox rfl rfl hread',
              hbranches, hαβ, hsub'⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case tuple =>
    intro Λ source target vs vs' hsource htarget hlen
      hcomponents ih hwfS
    subst source
    have ih := fun i hi => ih i hi (Values.WellFormed.get hwfS i (by omega))
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', vis', β, τs', hread',
                hbranches, hαβ, hsub'⟩ :=
              (ih i hi).read hread
            exact ⟨.field i :: Q', vis', β, τs',
              Read.fieldTuple rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
  case adt =>
    intro Λ source target T n? cns cns' βs βs' τs_b τs_c vs vs'
      hsource htarget hargs hlen hcomponents hfields hcons ih hwfS
    subst source
    have ih := fun i hi =>
      ih i hi (Values.WellFormed.get hwfS.2.1 i (by omega))
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', vis', β, τs', hread',
                hbranches, hαβ, hsub'⟩ :=
              (ih i hi).read hread
            exact ⟨.field i :: Q', vis', β, τs',
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
  case bot =>
    intro Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih _ hwfS
    subst source
    have ih := ih hwfS
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    obtain ⟨Q', vis', β, τs', hread', hbranches, hαβ, hsub'⟩ :=
      ih.read hread
    exact ⟨.bot :: Q', vis', β, τs',
      Read.bot rfl rfl hread', hbranches, hαβ, hsub'⟩
  case botBotEmpty =>
    intro Λ source target τ τ'
      hsource htarget hcompat hwfS
    subst source
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotValue =>
    intro Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih _ hwfS
    subst source
    have ih := ih hwfS.2.2.1
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', vis', β, τs', hread',
                hbranches, hαβ, hsub'⟩ :=
              ih.read hread
            exact ⟨.bot :: Q', vis', β, τs',
              Read.bot rfl rfl hread',
              hbranches, hαβ, hsub'⟩
        | field _ => simp [Value.childAt] at hchild
  case mutBorrowDeadRight =>
    intro Λ source target α τ_p τ_c
      htarget hdead hforget hcompat htype _ hwfS
    subst target
    constructor
    intro Q vis ℓ α₀ γ τ_f τs hread
    exact ⟨.bot :: Q, vis, γ, τs,
      Read.deadMutBorrow rfl rfl hread,
      rfl, .refl rfl, .refl rfl⟩
  case shrBorrowDeadRight =>
    intro Λ source target α τ
      htarget hdead hforget htype _ hwfS
    subst target
    constructor
    intro Q vis ℓ α₀ γ τ_f τs hread
    exact ⟨.bot :: Q, vis, γ, τs,
      Read.deadShrBorrow rfl rfl hread,
      rfl, .refl rfl, .refl rfl⟩
  case virtualMutLoanRight =>
    intro Λ source target inner inner' α τ_f τ_v τs
      hsource htarget hlive hinner hforget hto hbase hseq ih _ hwfS
    subst source
    have ih := ih hwfS
    subst target
    constructor
    intro Q vis ℓ γ₀ γ σ_f σs hread
    obtain ⟨Q', vis', δ, σs', hread',
        hbranches, hγδ, hsub'⟩ :=
      ih.read hread
    exact ⟨.loan :: Q', vis', δ, σs',
      Read.virtualMutLoan rfl rfl hread',
      hbranches, hγδ, hsub'⟩
  case fakeMutLoanRight =>
    intro Λ source target inner inner' α
      hsource htarget hinner ih hwfS
    subst source
    have ih := ih hwfS
    subst target
    constructor
    intro Q vis ℓ γ₀ γ τ_f τs hread
    obtain ⟨Q', vis', δ, τs', hread',
        hbranches, hγδ, hsub'⟩ :=
      ih.read hread
    exact ⟨.loan :: Q', vis', δ, τs',
      Read.fakeMutLoan rfl rfl hread',
      hbranches, hγδ, hsub'⟩
  case shrLoanRight =>
    intro Λ source target inner inner' ℓ α
      hsource htarget hfresh hfreshSource hinner ih hwfS
    subst source
    have ih := ih hwfS
    subst target
    constructor
    intro Q vis k γ₀ γ τ_f τs hread
    obtain ⟨Q', vis', δ, τs', hread',
        hbranches, hγδ, hsub'⟩ :=
      ih.read hread
    exact ⟨.loan :: Q', vis', δ, τs',
      Read.shrLoan rfl rfl hread',
      hbranches, hγδ, hsub'⟩
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case adt => intros; trivial
  case mutBorrow => intros; trivial
  case mutBorrowEndable => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial

theorem Subtype.mutLoanTarget {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hwf : v.WellFormed D Δ Γ)
    (hsub : Subtype D Δ Γ Λ v v')
    {Q : BC.PathElems} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : Read v Q (.mutLoan vis ℓ α₀ α τ_f τs)) :
    ∃ (Q' : BC.PathElems) (vis' : Bool) (β : Lifetime)
      (τs' : List BC.Value),
      Read v' Q' (.mutLoan vis' ℓ α₀ β τ_f τs') ∧
      PathElems.branches Q' = PathElems.branches Q ∧
      BC.LftLe Γ (some α) (some β) ∧
      BC.Subtype D Δ.toBC Γ (latestFuture τ_f τs)
        (latestFuture τ_f τs') :=
  (hsub.mutLoanTargets hD hwf).read hread

structure Value.MutLoanOrigins
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (source target : Value) : Prop where
  read : ∀ {Q : BC.PathElems} {vis' : Bool} {ℓ : LoanId}
    {α₀ β : Lifetime} {τ_f : BC.Value}
    {τs' : List BC.Value},
    Read target Q (.mutLoan vis' ℓ α₀ β τ_f τs') →
    ∃ (Q₀ : BC.PathElems) (vis : Bool) (α : Lifetime)
      (τs : List BC.Value),
      Read source Q₀ (.mutLoan vis ℓ α₀ α τ_f τs) ∧
      PathElems.branches Q₀ = PathElems.branches Q ∧
      BC.LftLe Γ (some α) (some β) ∧
      BC.Subtype D Δ.toBC Γ (latestFuture τ_f τs)
        (latestFuture τ_f τs')

theorem Value.MutLoanOrigins.refl {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Value} :
    v.MutLoanOrigins D Δ Γ v := by
  constructor
  intro Q vis ℓ α₀ α τ_f τs hread
  exact ⟨Q, vis, α, τs, hread, rfl, .refl rfl, .refl rfl⟩

theorem Value.MutLoanOrigins.trans {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (h₀₁ : v₀.MutLoanOrigins D Δ Γ v₁)
    (h₁₂ : v₁.MutLoanOrigins D Δ Γ v₂) :
    v₀.MutLoanOrigins D Δ Γ v₂ := by
  constructor
  intro Q₂ vis₂ ℓ α₀ γ τ_f τs₂ hread₂
  obtain ⟨Q₁, vis₁, β, τs₁, hread₁, hbranches₁₂, hβγ, hτ₁₂⟩ :=
    h₁₂.read hread₂
  obtain ⟨Q₀, vis₀, α, τs₀, hread₀, hbranches₀₁, hαβ, hτ₀₁⟩ :=
    h₀₁.read hread₁
  exact ⟨Q₀, vis₀, α, τs₀, hread₀, hbranches₀₁.trans hbranches₁₂,
    .trans hαβ hβγ,
    BC.Subtype.trans hτ₀₁ hτ₁₂⟩

theorem Value.MutLoanOrigins.chain {Δ : TyVarCtx}
    {Γ : LftCtx} {vl : List Value} {n : Nat}
    {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.MutLoanOrigins D Δ Γ
        (vl[i]?.getD default)
        (vl[i + 1]?.getD default)) :
    source.MutLoanOrigins D Δ Γ target := by
  have hstart : vl[0]?.getD default = source := by
    simp [hfirst]
  have hend : vl[n]?.getD default = target := by
    simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      source.MutLoanOrigins D Δ Γ (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact Value.MutLoanOrigins.refl
    | succ i ih =>
        have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        exact Value.MutLoanOrigins.trans (ih hi') (hsteps i hlt)
  have hresult := hprefix n (Nat.le_refl n)
  rw [hend] at hresult
  exact hresult

theorem Subtype.mutLoanOrigins (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hwf : v.WellFormed D Δ Γ)
    (hsub : Subtype D Δ Γ Λ v v') :
    v.MutLoanOrigins D Δ Γ v' := by
  revert hwf
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ source target _ =>
      source.WellFormed D Δ Γ → source.MutLoanOrigins D Δ Γ target)
    (motive_2 := fun _ _ _ => True)
  case refl =>
    intro Λ source target heq hwfS
    subst target
    exact Value.MutLoanOrigins.refl
  case transRule =>
    intro Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ hwfS
    exact (ih₀₁ hwfS).trans
      (ih₁₂ (Value.WellFormed.subtype hD hwfS h₀₁))
  case mutBorrow =>
    intro Λ source target ℓ α₀ α β τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih hwfS
    subst source
    subst target
    have ih := ih hwfS.2.2.1
    constructor
    intro Q vis k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, vis₀, δ, τs₀,
              Read.derefMutBorrow rfl rfl hread₀,
              hbranches, hδγ, hsub₀⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrow =>
    intro Λ source target α β τ_p τ'_p τ_c τ'_c inner
      hsource htarget hle hp hc hwfS
    subst source
    subst target
    constructor
    intro Q vis ℓ α₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            cases inner with
            | none => simp [Value.childAt] at hchild
            | some inner =>
                simp only [Value.childAt,
                  Option.some.injEq] at hchild
                subst child
                exact ⟨.bot :: Q, vis, γ, τs,
                  Read.deadMutBorrow rfl rfl hread,
                  rfl, .refl rfl, .refl rfl⟩
        | field _ => simp [Value.childAt] at hchild
  case shrBorrow =>
    intro Λ source target ℓ P α₀ τ₀ α β τ τ'
      hsource htarget hle hshared hwfS
    subst source
    subst target
    constructor
    intro Q vis k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrow =>
    intro Λ source target α β τ τ' inner
      hsource htarget hle hshared hwfS
    subst source
    subst target
    constructor
    intro Q vis ℓ α₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            cases inner with
            | none => simp [Value.childAt] at hchild
            | some inner =>
                simp only [Value.childAt,
                  Option.some.injEq] at hchild
                subst child
                exact ⟨.bot :: Q, vis, γ, τs,
                  Read.deadShrBorrow rfl rfl hread,
                  rfl, .refl rfl, .refl rfl⟩
        | field _ => simp [Value.childAt] at hchild
  case mutLoan =>
    intro Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead hwfS
    subst source
    subst target
    constructor
    intro Q vis_k k γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hvis hℓ hα₀ hβ hτ_f hτs
        subst_vars
        exact ⟨[], vis, α, τs, Read.base rfl rfl, rfl, hle,
          subtypeSequence.prefixLatest hD hprefix hwfS.2.2.2.1 hseq⟩
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoan =>
    intro Λ source target inner inner' α₀ α β τ_f τ_v
      τs τs' hsource htarget hle hprefix hinner
      hseq hto hbase hforget ih _ hwfS
    subst source
    subst target
    have ih := ih hwfS.1
    constructor
    intro Q vis ℓ γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, δ, σs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, vis₀, δ, σs₀,
              Read.virtualMutLoan rfl rfl hread₀,
              hbranches, hδγ, hsub₀⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoan =>
    intro Λ source target inner inner' α β
      hsource htarget hle hinner ih hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q vis ℓ γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, vis₀, δ, τs₀,
              Read.fakeMutLoan rfl rfl hread₀,
              hbranches, hδγ, hsub₀⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanDeadLeft =>
    intro Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih hwfS
    subst source
    have hwfChain : ∀ i (hi : i < vl.length),
        vl[i].WellFormed D Δ Γ := by
      intro i
      induction i with
      | zero => intro _; rw [hfirst]; exact hwfS.1
      | succ i ihi =>
          intro hi
          exact Value.WellFormed.subtype hD (ihi (by omega))
            (hsubs i (by omega))
    have ih := fun i hi => ih i hi (hwfChain i (by omega))
    constructor
    intro Q vis ℓ γ₀ γ σ_f σs hread
    obtain ⟨hfirst', hlast', ih'⟩ :=
      listChain_getD hlen hfirst hlast ih
    have hchain : inner.MutLoanOrigins D Δ Γ target :=
      Value.MutLoanOrigins.chain  hfirst' hlast' ih'
    obtain ⟨Q₀, vis₀, δ, σs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
      hchain.read hread
    exact ⟨.loan :: Q₀, vis₀, δ, σs₀,
      Read.virtualMutLoan rfl rfl hread₀,
      hbranches, hδγ, hsub₀⟩
  case fakeMutLoanDeadLeft =>
    intro Λ source target inner α hsource hdead hinner ih hwfS
    subst source
    have ih := ih hwfS
    constructor
    intro Q vis ℓ γ₀ γ τ_f τs hread
    obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
      ih.read hread
    exact ⟨.loan :: Q₀, vis₀, δ, τs₀,
      Read.fakeMutLoan rfl rfl hread₀,
      hbranches, hδγ, hsub₀⟩
  case shrLoan =>
    intro Λ source target inner inner' ℓ α β
      hsource htarget hle hinner ih hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q vis k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, vis₀, δ, τs₀,
              Read.shrLoan rfl rfl hread₀,
              hbranches, hδγ, hsub₀⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanDeadLeft =>
    intro Λ source target inner ℓ α
      hsource hdead hinner ih hwfS
    subst source
    have ih := ih hwfS
    constructor
    intro Q vis k γ₀ γ τ_f τs hread
    obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
      ih.read hread
    exact ⟨.loan :: Q₀, vis₀, δ, τs₀,
      Read.shrLoan rfl rfl hread₀,
      hbranches, hδγ, hsub₀⟩
  case box =>
    intro Λ source target inner inner'
      hsource htarget hinner ih hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, β, τs₀, hread₀, hbranches, hαβ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, vis₀, β, τs₀,
              Read.derefBox rfl rfl hread₀,
              hbranches, hαβ, hsub₀⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case tuple =>
    intro Λ source target vs vs' hsource htarget hlen
      hcomponents ih hwfS
    subst source
    subst target
    have ih := fun i hi => ih i hi (Values.WellFormed.get hwfS i (by omega))
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, vis₀, β, τs₀, hread₀, hbranches, hαβ, hsub₀⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, vis₀, β, τs₀,
              Read.fieldTuple rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches], hαβ, hsub₀⟩
  case adt =>
    intro Λ source target T n? cns cns' βs βs' τs_b τs_c vs vs'
      hsource htarget hargs hlen hcomponents hfields hcons ih hwfS
    subst source
    subst target
    have ih := fun i hi => ih i hi (Values.WellFormed.get hwfS.2.1 i (by omega))
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, vis₀, β, τs₀, hread₀, hbranches, hαβ, hsub₀⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, vis₀, β, τs₀,
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches], hαβ, hsub₀⟩
  case bot =>
    intro Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih _ hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨Q₀, vis₀, δ, τs₀, hread₀,
              hbranches, hδγ, hsub₀⟩
        | field _ => simp [Value.childAt] at hchild
  case botBotEmpty =>
    intro Λ source target τ τ'
      hsource htarget hcompat hwfS
    subst source
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotValue =>
    intro Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih _ hwfS
    subst source
    subst target
    have ih := ih hwfS.2.2.1
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, β, τs₀, hread₀, hbranches, hαβ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.bot :: Q₀, vis₀, β, τs₀,
              Read.bot rfl rfl hread₀, hbranches, hαβ, hsub₀⟩
        | field _ => simp [Value.childAt] at hchild
  case mutBorrowDeadRight =>
    intro Λ source target α τ_p τ_c
      htarget hdead hforget hcompat htype _ hwfS
    subst target
    constructor
    intro Q vis ℓ α₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            exact ⟨Q, vis, γ, τs, hread, rfl, .refl rfl, .refl rfl⟩
        | field _ => simp [Value.childAt] at hchild
  case shrBorrowDeadRight =>
    intro Λ source target α τ
      htarget hdead hforget htype _ hwfS
    subst target
    constructor
    intro Q vis ℓ α₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            exact ⟨Q, vis, γ, τs, hread, rfl, .refl rfl, .refl rfl⟩
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanRight =>
    intro Λ source target inner inner' α τ_f τ_v τs
      hsource htarget hlive hinner hforget hto hbase hseq ih _ hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q vis ℓ γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨Q₀, vis₀, δ, τs₀, hread₀,
              hbranches, hδγ, hsub₀⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoanRight =>
    intro Λ source target inner inner' α
      hsource htarget hinner ih hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q vis ℓ γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨Q₀, vis₀, δ, τs₀, hread₀,
              hbranches, hδγ, hsub₀⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanRight =>
    intro Λ source target inner inner' ℓ α
      hsource htarget hfresh hfreshSource hinner ih hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q vis k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨Q₀, vis₀, δ, τs₀, hread₀,
              hbranches, hδγ, hsub₀⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case adt => intros; trivial
  case mutBorrow => intros; trivial
  case mutBorrowEndable => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial

theorem Subtype.mutLoanOrigin (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hwf : v.WellFormed D Δ Γ)
    (hsub : Subtype D Δ Γ Λ v v')
    {Q : BC.PathElems} {vis' : Bool} {ℓ : LoanId} {α₀ β : Lifetime}
    {τ_f : BC.Value} {τs' : List BC.Value}
    (hread : Read v' Q (.mutLoan vis' ℓ α₀ β τ_f τs')) :
    ∃ (Q₀ : BC.PathElems) (vis : Bool) (α : Lifetime)
      (τs : List BC.Value),
      Read v Q₀ (.mutLoan vis ℓ α₀ α τ_f τs) ∧
      PathElems.branches Q₀ = PathElems.branches Q ∧
      BC.LftLe Γ (some α) (some β) ∧
      BC.Subtype D Δ.toBC Γ (latestFuture τ_f τs)
        (latestFuture τ_f τs') :=
  (hsub.mutLoanOrigins hD hwf).read hread

structure Value.MutBorrowTargets
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (source target : Value) : Prop where
  read : ∀ {Q : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v_c : Value},
    Read source Q (.mutBorrow ℓ α₀ α τ_p v_c) →
    ∃ (Q' : BC.PathElems) (β : Option Lifetime)
      (τ'_p : BC.Value) (v'_c : Value),
      Read target Q' (.mutBorrow ℓ α₀ β τ'_p v'_c) ∧
      PathElems.borrowTrace Q' = PathElems.borrowTrace Q ∧
      BC.LftGe Γ α β ∧ BC.Subtype D Δ.toBC Γ τ'_p τ_p ∧
      SubtypeSteps D Δ Γ v_c v'_c

theorem Value.MutBorrowTargets.refl {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Value} :
    v.MutBorrowTargets D Δ Γ v := by
  constructor
  intro Q ℓ α₀ α τ_p v_c hread
  exact ⟨Q, α, τ_p, v_c, hread, rfl,
    .refl rfl, .refl rfl, .refl⟩

theorem Value.MutBorrowTargets.trans {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (h₀₁ : v₀.MutBorrowTargets D Δ Γ v₁)
    (h₁₂ : v₁.MutBorrowTargets D Δ Γ v₂) :
    v₀.MutBorrowTargets D Δ Γ v₂ := by
  constructor
  intro Q ℓ α₀ α τ_p v_c hread
  obtain ⟨Q₁, β, τ₁, v₁, hread₁, hbranches₀₁,
      hαβ, hτ₁, hsteps₀₁⟩ :=
    h₀₁.read hread
  obtain ⟨Q₂, γ, τ₂, v₂, hread₂, hbranches₁₂,
      hβγ, hτ₂, hsteps₁₂⟩ :=
    h₁₂.read hread₁
  exact ⟨Q₂, γ, τ₂, v₂, hread₂,
    hbranches₁₂.trans hbranches₀₁,
    .trans hβγ hαβ,
    BC.Subtype.trans
      hτ₂ hτ₁,
    .trans hsteps₀₁ hsteps₁₂⟩

theorem Value.MutBorrowTargets.chain {Δ : TyVarCtx}
    {Γ : LftCtx} {vl : List Value} {n : Nat}
    {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.MutBorrowTargets D Δ Γ
        (vl[i]?.getD default)
        (vl[i + 1]?.getD default)) :
    source.MutBorrowTargets D Δ Γ target := by
  have hstart : vl[0]?.getD default = source := by
    simp [hfirst]
  have hend : vl[n]?.getD default = target := by
    simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      source.MutBorrowTargets D Δ Γ (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact Value.MutBorrowTargets.refl
    | succ i ih =>
        have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        exact Value.MutBorrowTargets.trans (ih hi') (hsteps i hlt)
  have hresult := hprefix n (Nat.le_refl n)
  rw [hend] at hresult
  exact hresult

theorem Subtype.mutBorrowTargets (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hwf : v.WellFormed D Δ Γ)
    (hsub : Subtype D Δ Γ Λ v v') :
    v.MutBorrowTargets D Δ Γ v' := by
  revert hwf
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ source target _ =>
      source.WellFormed D Δ Γ → source.MutBorrowTargets D Δ Γ target)
    (motive_2 := fun _ _ _ => True)
  case refl =>
    intro Λ source target heq hwfS
    subst target
    exact Value.MutBorrowTargets.refl
  case transRule =>
    intro Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ hwfS
    exact (ih₀₁ hwfS).trans
      (ih₁₂ (Value.WellFormed.subtype hD hwfS h₀₁))
  case mutBorrow =>
    intro Λ source target ℓ α₀ α β τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih hwfS
    subst source
    subst target
    have ih := ih hwfS.2.2.1
    constructor
    intro Q k γ₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hℓ hα₀ hα hτ hv
        subst_vars
        exact ⟨[], β, τ'_p, v'_c, Read.base rfl rfl, rfl,
          hle, hp, .step hcur⟩
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, τ', w', hread', hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.deref :: Q', δ, τ', w',
              Read.derefMutBorrow rfl rfl hread',
              by simp [hbranches], hγδ, hsub'⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrow =>
    intro Λ source target α β τ_p τ'_p τ_c τ'_c inner
      hsource htarget hle hp hc hwfS
    subst source
    subst target
    constructor
    intro Q ℓ α₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            cases inner with
            | none => simp [Value.childAt] at hchild
            | some inner =>
                simp only [Value.childAt,
                  Option.some.injEq] at hchild
                subst child
                exact ⟨.bot :: Q, γ, σ_p, w,
                  Read.deadMutBorrow rfl rfl hread,
                  rfl, .refl rfl, .refl rfl, .refl⟩
        | field _ => simp [Value.childAt] at hchild
  case shrBorrow =>
    intro Λ source target ℓ P α₀ τ₀ α β τ τ'
      hsource htarget hle hshared hwfS
    subst source
    subst target
    constructor
    intro Q k γ₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrow =>
    intro Λ source target α β τ τ' inner
      hsource htarget hle hshared hwfS
    subst source
    subst target
    constructor
    intro Q ℓ α₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            cases inner with
            | none => simp [Value.childAt] at hchild
            | some inner =>
                simp only [Value.childAt,
                  Option.some.injEq] at hchild
                subst child
                exact ⟨.bot :: Q, γ, σ_p, w,
                  Read.deadShrBorrow rfl rfl hread,
                  rfl, .refl rfl, .refl rfl, .refl⟩
        | field _ => simp [Value.childAt] at hchild
  case mutLoan =>
    intro Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead hwfS
    subst source
    subst target
    constructor
    intro Q k γ₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoan =>
    intro Λ source target inner inner' α₀ α β τ_f τ_v
      τs τs' hsource htarget hle hprefix hinner
      hseq hto hbase hforget ih _ hwfS
    subst source
    subst target
    have ih := ih hwfS.1
    constructor
    intro Q ℓ γ₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, τ', w', hread', hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.loan :: Q', δ, τ', w',
              Read.virtualMutLoan rfl rfl hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoan =>
    intro Λ source target inner inner' α β
      hsource htarget hle hinner ih hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q ℓ γ₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, τ', w', hread', hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.loan :: Q', δ, τ', w',
              Read.fakeMutLoan rfl rfl hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanDeadLeft =>
    intro Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih hwfS
    subst source
    have hwfChain : ∀ i (hi : i < vl.length),
        vl[i].WellFormed D Δ Γ := by
      intro i
      induction i with
      | zero => intro _; rw [hfirst]; exact hwfS.1
      | succ i ihi =>
          intro hi
          exact Value.WellFormed.subtype hD (ihi (by omega))
            (hsubs i (by omega))
    have ih := fun i hi => ih i hi (hwfChain i (by omega))
    constructor
    intro Q ℓ γ₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨hfirst', hlast', ih'⟩ :=
              listChain_getD hlen hfirst hlast ih
            have hchain : inner.MutBorrowTargets D Δ Γ target :=
              Value.MutBorrowTargets.chain  hfirst' hlast' ih'
            obtain ⟨Q', δ, τ', w', hread',
                hbranches, hγδ, hsub'⟩ :=
              hchain.read hread
            exact ⟨Q', δ, τ', w', hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoanDeadLeft =>
    intro Λ source target inner α hsource hdead hinner ih hwfS
    subst source
    have ih := ih hwfS
    constructor
    intro Q ℓ γ₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, τ', w', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨Q', δ, τ', w', hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoan =>
    intro Λ source target inner inner' ℓ α β
      hsource htarget hle hinner ih hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q k γ₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, τ', w', hread', hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.loan :: Q', δ, τ', w',
              Read.shrLoan rfl rfl hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanDeadLeft =>
    intro Λ source target inner ℓ α
      hsource hdead hinner ih hwfS
    subst source
    have ih := ih hwfS
    constructor
    intro Q k γ₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, τ', w', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨Q', δ, τ', w', hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case box =>
    intro Λ source target inner inner'
      hsource htarget hinner ih hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q ℓ α₀ α τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
              ih.read hread
            exact ⟨.deref :: Q', β, τ', w',
              Read.derefBox rfl rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case tuple =>
    intro Λ source target vs vs' hsource htarget hlen
      hcomponents ih hwfS
    subst source
    subst target
    have ih := fun i hi => ih i hi (Values.WellFormed.get hwfS i (by omega))
    constructor
    intro Q ℓ α₀ α τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
              (ih i hi).read hread
            exact ⟨.field i :: Q', β, τ', w',
              Read.fieldTuple rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
  case adt =>
    intro Λ source target T n? cns cns' βs βs' τs_b τs_c vs vs'
      hsource htarget hargs hlen hcomponents hfields hcons ih hwfS
    subst source
    subst target
    have ih := fun i hi => ih i hi (Values.WellFormed.get hwfS.2.1 i (by omega))
    constructor
    intro Q ℓ α₀ α τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
              (ih i hi).read hread
            exact ⟨.field i :: Q', β, τ', w',
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
  case bot =>
    intro Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih _ hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q ℓ α₀ α τ_p w hread
    obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
      ih.read hread
    exact ⟨.bot :: Q', β, τ', w',
      Read.bot rfl rfl hread', hbranches, hαβ, hsub'⟩
  case botBotEmpty =>
    intro Λ source target τ τ'
      hsource htarget hcompat hwfS
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotValue =>
    intro Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih _ hwfS
    subst source
    subst target
    have ih := ih hwfS.2.2.1
    constructor
    intro Q ℓ α₀ α τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
              ih.read hread
            exact ⟨.bot :: Q', β, τ', w',
              Read.bot rfl rfl hread',
              hbranches, hαβ, hsub'⟩
        | field _ => simp [Value.childAt] at hchild
  case mutBorrowDeadRight =>
    intro Λ source target α τ_p τ_c
      htarget hdead hforget hcompat htype _ hwfS
    subst target
    constructor
    intro Q ℓ α₀ γ σ_p w hread
    exact ⟨.bot :: Q, γ, σ_p, w,
      Read.deadMutBorrow rfl rfl hread,
      rfl, .refl rfl, .refl rfl, .refl⟩
  case shrBorrowDeadRight =>
    intro Λ source target α τ
      htarget hdead hforget htype _ hwfS
    subst target
    constructor
    intro Q ℓ α₀ γ σ_p w hread
    exact ⟨.bot :: Q, γ, σ_p, w,
      Read.deadShrBorrow rfl rfl hread,
      rfl, .refl rfl, .refl rfl, .refl⟩
  case virtualMutLoanRight =>
    intro Λ source target inner inner' α τ_f τ_v τs
      hsource htarget hlive hinner hforget hto hbase hseq ih _ hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q ℓ γ₀ γ σ_p w hread
    obtain ⟨Q', δ, τ', w', hread', hbranches, hγδ, hsub'⟩ :=
      ih.read hread
    exact ⟨.loan :: Q', δ, τ', w',
      Read.virtualMutLoan rfl rfl hread',
      hbranches, hγδ, hsub'⟩
  case fakeMutLoanRight =>
    intro Λ source target inner inner' α
      hsource htarget hinner ih hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q ℓ γ₀ γ σ_p w hread
    obtain ⟨Q', δ, τ', w', hread', hbranches, hγδ, hsub'⟩ :=
      ih.read hread
    exact ⟨.loan :: Q', δ, τ', w',
      Read.fakeMutLoan rfl rfl hread',
      hbranches, hγδ, hsub'⟩
  case shrLoanRight =>
    intro Λ source target inner inner' ℓ α
      hsource htarget hfresh hfreshSource hinner ih hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q k γ₀ γ σ_p w hread
    obtain ⟨Q', δ, τ', w', hread', hbranches, hγδ, hsub'⟩ :=
      ih.read hread
    exact ⟨.loan :: Q', δ, τ', w',
      Read.shrLoan rfl rfl hread',
      hbranches, hγδ, hsub'⟩
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case adt => intros; trivial
  case mutBorrow => intros; trivial
  case mutBorrowEndable => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial

theorem Subtype.mutBorrowTarget (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hwf : v.WellFormed D Δ Γ)
    (hsub : Subtype D Δ Γ Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hread : Read v Q (.mutBorrow ℓ α₀ α τ_p v_c)) :
    ∃ (Q' : BC.PathElems) (β : Option Lifetime)
      (τ'_p : BC.Value) (v'_c : Value),
      Read v' Q' (.mutBorrow ℓ α₀ β τ'_p v'_c) ∧
      PathElems.borrowTrace Q' = PathElems.borrowTrace Q ∧
      BC.LftGe Γ α β ∧ BC.Subtype D Δ.toBC Γ τ'_p τ_p ∧
      SubtypeSteps D Δ Γ v_c v'_c :=
  (hsub.mutBorrowTargets hD hwf).read hread

structure Value.MutBorrowOrigins
    (source target : Value) : Prop where
  read : ∀ {Q : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v_c : Value},
    Read target Q (.mutBorrow ℓ α₀ α τ_p v_c) →
    ∃ (Q₀ : BC.PathElems) (β₀ : Lifetime)
      (β : Option Lifetime) (σ_p : BC.Value) (w_c : Value),
      Read source Q₀ (.mutBorrow ℓ β₀ β σ_p w_c) ∧
      PathElems.borrowTrace Q₀ = PathElems.borrowTrace Q

theorem Value.MutBorrowOrigins.refl {v : Value} :
    v.MutBorrowOrigins v := by
  constructor
  intro Q ℓ α₀ α τ_p v_c hread
  exact ⟨Q, α₀, α, τ_p, v_c, hread, rfl⟩

theorem Value.MutBorrowOrigins.trans
    {v₀ v₁ v₂ : Value}
    (h₀₁ : v₀.MutBorrowOrigins v₁)
    (h₁₂ : v₁.MutBorrowOrigins v₂) :
    v₀.MutBorrowOrigins v₂ := by
  constructor
  intro Q₂ ℓ α₀ α τ_p v_c hread₂
  obtain ⟨Q₁, β₀, β, σ_p, w_c, hread₁, hbranches₁₂⟩ :=
    h₁₂.read hread₂
  obtain ⟨Q₀, γ₀, γ, ρ_p, u_c, hread₀, hbranches₀₁⟩ :=
    h₀₁.read hread₁
  exact ⟨Q₀, γ₀, γ, ρ_p, u_c, hread₀,
    hbranches₀₁.trans hbranches₁₂⟩

theorem Value.MutBorrowOrigins.chain
    {vl : List Value} {n : Nat} {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.MutBorrowOrigins
        (vl[i]?.getD default)
        (vl[i + 1]?.getD default)) :
    source.MutBorrowOrigins target := by
  have hstart : vl[0]?.getD default = source := by
    simp [hfirst]
  have hend : vl[n]?.getD default = target := by
    simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      source.MutBorrowOrigins (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact Value.MutBorrowOrigins.refl
    | succ i ih =>
        have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        exact Value.MutBorrowOrigins.trans
          (ih hi') (hsteps i hlt)
  have hresult := hprefix n (Nat.le_refl n)
  rw [hend] at hresult
  exact hresult

theorem Subtype.mutBorrowOrigins {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Λ v v') :
    v.MutBorrowOrigins v' := by
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ source target _ =>
      source.MutBorrowOrigins target)
    (motive_2 := fun _ _ _ => True)
  case refl =>
    intro Λ source target heq
    subst target
    exact Value.MutBorrowOrigins.refl
  case transRule =>
    intro Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
    exact ih₀₁.trans ih₁₂
  case mutBorrow =>
    intro Λ source target ℓ α₀ α β τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih
    subst source
    subst target
    constructor
    intro Q k γ₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hℓ hα₀ hα hτ hv
        subst_vars
        exact ⟨[], γ₀, α, τ_p, v_c,
          Read.base rfl rfl, rfl⟩
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, δ₀, δ, ρ_p, u,
              Read.derefMutBorrow rfl rfl hread₀,
              by simp [hbranches]⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrow =>
    intro Λ source target α β τ_p τ'_p τ_c τ'_c inner
      hsource htarget hle hp hc
    subst source
    subst target
    constructor
    intro Q ℓ α₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            cases inner with
            | none => simp [Value.childAt] at hchild
            | some inner =>
                simp only [Value.childAt,
                  Option.some.injEq] at hchild
                subst child
                exact ⟨.bot :: Q, α₀, γ, σ_p, w,
                  Read.deadMutBorrow rfl rfl hread, rfl⟩
        | field _ => simp [Value.childAt] at hchild
  case shrBorrow =>
    intro Λ source target ℓ P α₀ τ₀ α β τ τ'
      hsource htarget hle hshared
    subst source
    subst target
    constructor
    intro Q k γ₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrow =>
    intro Λ source target α β τ τ' inner
      hsource htarget hle hshared
    subst source
    subst target
    constructor
    intro Q ℓ α₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            cases inner with
            | none => simp [Value.childAt] at hchild
            | some inner =>
                simp only [Value.childAt,
                  Option.some.injEq] at hchild
                subst child
                exact ⟨.bot :: Q, α₀, γ, σ_p, w,
                  Read.deadShrBorrow rfl rfl hread, rfl⟩
        | field _ => simp [Value.childAt] at hchild
  case mutLoan =>
    intro Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead
    subst source
    subst target
    constructor
    intro Q k γ₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoan =>
    intro Λ source target inner inner' α₀ α β τ_f τ_v
      τs τs' hsource htarget hle hprefix hinner
      hseq hto hbase hforget ih _
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ₀, δ, ρ_p, u,
              Read.virtualMutLoan rfl rfl hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoan =>
    intro Λ source target inner inner' α β
      hsource htarget hle hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ₀, δ, ρ_p, u,
              Read.fakeMutLoan rfl rfl hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanDeadLeft =>
    intro Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih
    subst source
    constructor
    intro Q ℓ γ₀ γ σ_p w hread
    obtain ⟨hfirst', hlast', ih'⟩ :=
      listChain_getD hlen hfirst hlast ih
    have hchain : inner.MutBorrowOrigins target :=
      Value.MutBorrowOrigins.chain hfirst' hlast' ih'
    obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
      hchain.read hread
    exact ⟨.loan :: Q₀, δ₀, δ, ρ_p, u,
      Read.virtualMutLoan rfl rfl hread₀, hbranches⟩
  case fakeMutLoanDeadLeft =>
    intro Λ source target inner α hsource hdead hinner ih
    subst source
    constructor
    intro Q ℓ γ₀ γ σ_p w hread
    obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
      ih.read hread
    exact ⟨.loan :: Q₀, δ₀, δ, ρ_p, u,
      Read.fakeMutLoan rfl rfl hread₀, hbranches⟩
  case shrLoan =>
    intro Λ source target inner inner' ℓ α β
      hsource htarget hle hinner ih
    subst source
    subst target
    constructor
    intro Q k γ₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ₀, δ, ρ_p, u,
              Read.shrLoan rfl rfl hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanDeadLeft =>
    intro Λ source target inner ℓ α
      hsource hdead hinner ih
    subst source
    constructor
    intro Q k γ₀ γ σ_p w hread
    obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
      ih.read hread
    exact ⟨.loan :: Q₀, δ₀, δ, ρ_p, u,
      Read.shrLoan rfl rfl hread₀, hbranches⟩
  case box =>
    intro Λ source target inner inner'
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, β₀, β, σ_p, u,
              Read.derefBox rfl rfl hread₀,
              by simp [hbranches]⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case tuple =>
    intro Λ source target vs vs' hsource htarget hlen
      hcomponents ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, β₀, β, σ_p, u,
              Read.fieldTuple rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches]⟩
  case adt =>
    intro Λ source target T n? cns cns' βs βs' τs_b τs_c vs vs'
      hsource htarget hargs hlen hcomponents hfields hcons ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, β₀, β, σ_p, u,
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches]⟩
  case bot =>
    intro Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih _
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩
        | field _ => simp [Value.childAt] at hchild
  case botBotEmpty =>
    intro Λ source target τ τ'
      hsource htarget hcompat
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotValue =>
    intro Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih _
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.bot :: Q₀, β₀, β, σ_p, u,
              Read.bot rfl rfl hread₀, hbranches⟩
        | field _ => simp [Value.childAt] at hchild
  case mutBorrowDeadRight =>
    intro Λ source target α τ_p τ_c
      htarget hdead hforget hcompat htype _
    subst target
    constructor
    intro Q ℓ α₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            exact ⟨Q, α₀, γ, σ_p, w, hread, rfl⟩
        | field _ => simp [Value.childAt] at hchild
  case shrBorrowDeadRight =>
    intro Λ source target α τ
      htarget hdead hforget htype _
    subst target
    constructor
    intro Q ℓ α₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            exact ⟨Q, α₀, γ, σ_p, w, hread, rfl⟩
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanRight =>
    intro Λ source target inner inner' α τ_f τ_v τs
      hsource htarget hlive hinner hforget hto hbase hseq ih _
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, δ₀, δ, ρ_p, u,
              hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoanRight =>
    intro Λ source target inner inner' α
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, δ₀, δ, ρ_p, u,
              hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanRight =>
    intro Λ source target inner inner' ℓ α
      hsource htarget hfresh hfreshSource hinner ih
    subst source
    subst target
    constructor
    intro Q k γ₀ γ σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, δ₀, δ, ρ_p, u,
              hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case adt => intros; trivial
  case mutBorrow => intros; trivial
  case mutBorrowEndable => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial

theorem Subtype.mutBorrowOrigin {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hread : Read v' Q (.mutBorrow ℓ α₀ α τ_p v_c)) :
    ∃ (Q₀ : BC.PathElems) (β₀ : Lifetime)
      (β : Option Lifetime) (σ_p : BC.Value) (w_c : Value),
      Read v Q₀ (.mutBorrow ℓ β₀ β σ_p w_c) ∧
      PathElems.borrowTrace Q₀ = PathElems.borrowTrace Q :=
  hsub.mutBorrowOrigins.read hread

structure Value.SharedLoanOriginsOrFresh
    (Λ : Finset LoanId) (source target : Value) : Prop where
  read : ∀ {Q : BC.PathElems} {ℓ : LoanId}
    {α : Option Lifetime} {v_inner : Value},
    Read target Q (.shrLoan ℓ α v_inner) →
    (∃ (Q₀ : BC.PathElems) (β : Option Lifetime) (w_inner : Value),
      Read source Q₀ (.shrLoan ℓ β w_inner) ∧
      PathElems.branches Q₀ = PathElems.branches Q) ∨
    ℓ ∉ Λ

theorem Value.SharedLoanOriginsOrFresh.narrow
    {Λ Λ' : Finset LoanId} {source target : Value}
    (hΛ : Λ ⊆ Λ')
    (h : source.SharedLoanOriginsOrFresh Λ' target) :
    source.SharedLoanOriginsOrFresh Λ target := by
  constructor
  intro Q ℓ α v_inner hread
  rcases h.read hread with hfound | hfresh
  · exact Or.inl hfound
  · exact Or.inr (fun hmem => hfresh (hΛ hmem))

def Value.SharedLoanUnique (v : Value) : Prop :=
  ∀ {Q Q' : BC.PathElems} {ℓ : LoanId}
    {α α' : Option Lifetime} {v_inner v'_inner : Value},
    Read v Q (.shrLoan ℓ α v_inner) →
    Read v Q' (.shrLoan ℓ α' v'_inner) →
    Q' = Q

theorem Value.SharedLoanOriginsOrFresh.refl
    {Λ : Finset LoanId} {v : Value} :
    v.SharedLoanOriginsOrFresh Λ v := by
  constructor
  intro Q ℓ α v_inner hread
  exact Or.inl ⟨Q, α, v_inner, hread, rfl⟩

theorem Value.SharedLoanOriginsOrFresh.trans
    {Λ Λ' : Finset LoanId} {v₀ v₁ v₂ : Value}
    (h₀₁ : v₀.SharedLoanOriginsOrFresh Λ v₁)
    (h₁₂ : v₁.SharedLoanOriginsOrFresh Λ' v₂)
    (hΛ : Λ ⊆ Λ') :
    v₀.SharedLoanOriginsOrFresh Λ v₂ := by
  constructor
  intro Q₂ ℓ α v_inner hread₂
  rcases h₁₂.read hread₂ with
    ⟨Q₁, β, w₁, hread₁, hbranches₁₂⟩ | hfresh
  · rcases h₀₁.read hread₁ with
      ⟨Q₀, γ, w₀, hread₀, hbranches₀₁⟩ | hfresh
    · exact Or.inl ⟨Q₀, γ, w₀, hread₀,
        hbranches₀₁.trans hbranches₁₂⟩
    · exact Or.inr hfresh
  · exact Or.inr (fun hmem => hfresh (hΛ hmem))

theorem Value.SharedLoanOriginsOrFresh.chain
    {Λ : Finset LoanId} {vl : List Value} {n : Nat}
    {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.SharedLoanOriginsOrFresh Λ
        (vl[i]?.getD default)
        (vl[i + 1]?.getD default)) :
    source.SharedLoanOriginsOrFresh Λ target := by
  have hstart : vl[0]?.getD default = source := by
    simp [hfirst]
  have hend : vl[n]?.getD default = target := by
    simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      source.SharedLoanOriginsOrFresh Λ
        (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact Value.SharedLoanOriginsOrFresh.refl
    | succ i ih =>
        have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        exact Value.SharedLoanOriginsOrFresh.trans
          (ih hi') (hsteps i hlt) Finset.Subset.rfl
  have hresult := hprefix n (Nat.le_refl n)
  rw [hend] at hresult
  exact hresult

theorem Subtype.sharedLoanOriginsOrFresh {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Λ v v') :
    v.SharedLoanOriginsOrFresh Λ v' := by
  apply Subtype.rec (t := hsub)
    (motive_1 := fun Λ source target _ =>
      source.SharedLoanOriginsOrFresh Λ target)
    (motive_2 := fun _ _ _ => True)
  case refl =>
    intro Λ source target heq
    subst target
    exact Value.SharedLoanOriginsOrFresh.refl
  case transRule =>
    intro Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
    exact ih₀₁.trans ih₁₂ Finset.subset_union_left
  case mutBorrow =>
    intro Λ source target ℓ α₀ α β τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih
    subst source
    subst target
    constructor
    intro Q k γ w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, δ, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.deref :: Q₀, δ, u,
                Read.derefMutBorrow rfl rfl hread₀,
                hbranches⟩
            · exact Or.inr (fun hmem =>
                hfresh (Finset.mem_insert_of_mem hmem))
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrow =>
    intro Λ source target α β τ_p τ'_p τ_c τ'_c inner
      hsource htarget hle hp hc
    subst source
    subst target
    constructor
    intro Q ℓ γ w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            cases inner with
            | none => simp [Value.childAt] at hchild
            | some inner =>
                simp only [Value.childAt,
                  Option.some.injEq] at hchild
                subst child
                exact Or.inl ⟨.bot :: Q, γ, w,
                  Read.deadMutBorrow rfl rfl hread, rfl⟩
        | field _ => simp [Value.childAt] at hchild
  case shrBorrow =>
    intro Λ source target ℓ P α₀ τ₀ α β τ τ'
      hsource htarget hle hshared
    subst source
    subst target
    constructor
    intro Q k γ w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrow =>
    intro Λ source target α β τ τ' inner
      hsource htarget hle hshared
    subst source
    subst target
    constructor
    intro Q ℓ γ w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            cases inner with
            | none => simp [Value.childAt] at hchild
            | some inner =>
                simp only [Value.childAt,
                  Option.some.injEq] at hchild
                subst child
                exact Or.inl ⟨.bot :: Q, γ, w,
                  Read.deadShrBorrow rfl rfl hread, rfl⟩
        | field _ => simp [Value.childAt] at hchild
  case mutLoan =>
    intro Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead
    subst source
    subst target
    constructor
    intro Q k γ w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoan =>
    intro Λ source target inner inner' α₀ α β τ_f τ_v
      τs τs' hsource htarget hle hprefix hinner
      hseq hto hbase hforget ih _
    subst source
    subst target
    constructor
    intro Q ℓ γ w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, δ, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.loan :: Q₀, δ, u,
                Read.virtualMutLoan rfl rfl hread₀,
                hbranches⟩
            · exact Or.inr hfresh
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoan =>
    intro Λ source target inner inner' α β
      hsource htarget hle hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ γ w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, δ, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.loan :: Q₀, δ, u,
                Read.fakeMutLoan rfl rfl hread₀,
                hbranches⟩
            · exact Or.inr hfresh
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanDeadLeft =>
    intro Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih
    subst source
    constructor
    intro Q ℓ γ w hread
    obtain ⟨hfirst', hlast', ih'⟩ :=
      listChain_getD hlen hfirst hlast (fun i hi =>
        (ih i hi).narrow (subset_accumulatedLoanSet Λ vl i))
    have hchain : inner.SharedLoanOriginsOrFresh Λ target :=
      Value.SharedLoanOriginsOrFresh.chain hfirst' hlast' ih'
    rcases hchain.read hread with
      ⟨Q₀, δ, u, hread₀, hbranches⟩ | hfresh
    · exact Or.inl ⟨.loan :: Q₀, δ, u,
        Read.virtualMutLoan rfl rfl hread₀, hbranches⟩
    · exact Or.inr hfresh
  case fakeMutLoanDeadLeft =>
    intro Λ source target inner α hsource hdead hinner ih
    subst source
    constructor
    intro Q ℓ γ w hread
    rcases ih.read hread with
      ⟨Q₀, δ, u, hread₀, hbranches⟩ | hfresh
    · exact Or.inl ⟨.loan :: Q₀, δ, u,
        Read.fakeMutLoan rfl rfl hread₀, hbranches⟩
    · exact Or.inr hfresh
  case shrLoan =>
    intro Λ source target inner inner' k α β
      hsource htarget hle hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ γ w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hℓ hα hw
        subst_vars
        exact Or.inl ⟨[], α, inner,
          Read.base rfl rfl, rfl⟩
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, δ, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.loan :: Q₀, δ, u,
                Read.shrLoan rfl rfl hread₀, hbranches⟩
            · exact Or.inr (fun hmem =>
                hfresh (Finset.mem_insert_of_mem hmem))
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanDeadLeft =>
    intro Λ source target inner k α
      hsource hdead hinner ih
    subst source
    constructor
    intro Q ℓ γ w hread
    rcases ih.read hread with
      ⟨Q₀, δ, u, hread₀, hbranches⟩ | hfresh
    · exact Or.inl ⟨.loan :: Q₀, δ, u,
        Read.shrLoan rfl rfl hread₀, hbranches⟩
    · exact Or.inr (fun hmem =>
        hfresh (Finset.mem_insert_of_mem hmem))
  case box =>
    intro Λ source target inner inner'
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ α w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.deref :: Q₀, β, u,
                Read.derefBox rfl rfl hread₀, hbranches⟩
            · exact Or.inr hfresh
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case tuple =>
    intro Λ source target vs vs' hsource htarget hlen
      hcomponents ih
    subst source
    subst target
    constructor
    intro Q ℓ α w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            rcases (ih i hiSource).read hread with
              ⟨Q₀, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.field i :: Q₀, β, u,
                Read.fieldTuple rfl
                  (List.getElem?_eq_getElem hiSource) rfl hread₀,
                by simp [hbranches]⟩
            · exact Or.inr (fun hmem =>
                hfresh (Finset.mem_union_left _
                  (Finset.mem_union_left _ hmem)))
  case adt =>
    intro Λ source target T n? cns cns' βs βs' τs_b τs_c vs vs'
      hsource htarget hargs hlen hcomponents hfields hcons ih
    subst source
    subst target
    constructor
    intro Q ℓ α w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            rcases (ih i hiSource).read hread with
              ⟨Q₀, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.field i :: Q₀, β, u,
                Read.fieldAdt rfl
                  (List.getElem?_eq_getElem hiSource) rfl hread₀,
                by simp [hbranches]⟩
            · exact Or.inr (fun hmem =>
                hfresh (Finset.mem_union_left _
                  (Finset.mem_union_left _ hmem)))
  case bot =>
    intro Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih _
    subst source
    subst target
    constructor
    intro Q ℓ α w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨Q₀, β, u, hread₀, hbranches⟩
            · exact Or.inr hfresh
        | field _ => simp [Value.childAt] at hchild
  case botBotEmpty =>
    intro Λ source target τ τ'
      hsource htarget hcompat
    subst source
    subst target
    constructor
    intro Q ℓ α w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotValue =>
    intro Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih _
    subst source
    subst target
    constructor
    intro Q ℓ α w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.bot :: Q₀, β, u,
                Read.bot rfl rfl hread₀, hbranches⟩
            · exact Or.inr hfresh
        | field _ => simp [Value.childAt] at hchild
  case mutBorrowDeadRight =>
    intro Λ source target α τ_p τ_c
      htarget hdead hforget hcompat htype _
    subst target
    constructor
    intro Q ℓ β w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            exact Or.inl ⟨Q, β, w, hread, rfl⟩
        | field _ => simp [Value.childAt] at hchild
  case shrBorrowDeadRight =>
    intro Λ source target α τ
      htarget hdead hforget htype _
    subst target
    constructor
    intro Q ℓ β w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            exact Or.inl ⟨Q, β, w, hread, rfl⟩
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanRight =>
    intro Λ source target inner inner' α τ_f τ_v τs
      hsource htarget hlive hinner hforget hto hbase hseq ih _
    subst source
    subst target
    constructor
    intro Q ℓ β w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, γ, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨Q₀, γ, u, hread₀, hbranches⟩
            · exact Or.inr hfresh
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoanRight =>
    intro Λ source target inner inner' α
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ β w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, γ, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨Q₀, γ, u, hread₀, hbranches⟩
            · exact Or.inr hfresh
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanRight =>
    intro Λ source target inner inner' k α
      hsource htarget hfreshRoot hfreshSource hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ β w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hℓ hβ hw
        subst_vars
        exact Or.inr hfreshRoot
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, γ, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨Q₀, γ, u, hread₀, hbranches⟩
            · exact Or.inr (fun hmem =>
                hfresh (Finset.mem_insert_of_mem hmem))
        | bot => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case adt => intros; trivial
  case mutBorrow => intros; trivial
  case mutBorrowEndable => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial

theorem Subtype.sharedLoanOriginOrFresh {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId}
    {α : Option Lifetime} {v_inner : Value}
    (hread : Read v' Q (.shrLoan ℓ α v_inner)) :
    (∃ (Q₀ : BC.PathElems) (β : Option Lifetime) (w_inner : Value),
      Read v Q₀ (.shrLoan ℓ β w_inner) ∧
      PathElems.branches Q₀ = PathElems.branches Q) ∨
    ℓ ∉ Λ :=
  hsub.sharedLoanOriginsOrFresh.read hread

end BorrowCheck.LLBCA
