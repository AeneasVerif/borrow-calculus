import BorrowCheck.LLBCA.Proofs.RetargetLinks
import BorrowCheck.LLBCA.Proofs.Sim.Helpers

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

private theorem getElem_mem_withoutIndex {α : Type}
    (xs : List α) (i j : Nat) (hi : i < xs.length)
    (hj : j < xs.length) (hne : i ≠ j) :
    xs[i] ∈ xs.take j ++ xs.drop (j + 1) := by
  apply List.mem_append.mpr
  by_cases hlt : i < j
  · left
    have hiTake : i < (xs.take j).length := by simp; omega
    have heq : (xs.take j)[i] = xs[i] := by simp
    rw [← heq]
    exact List.getElem_mem hiTake
  · right
    let k := i - (j + 1)
    have hji : j < i := by omega
    have hk : k < (xs.drop (j + 1)).length := by
      simp [k]
      omega
    have heq : (xs.drop (j + 1))[k] = xs[i] := by
      simp [k]
      congr
      omega
    rw [← heq]
    exact List.getElem_mem hk

private theorem loanSet_subset_tuple_of_mem
    {v : Value} {vs : List Value} (hv : v ∈ vs) :
    v.loanSet ⊆ (Value.tuple vs).loanSet := by
  intro ℓ hℓ
  simp only [Value.loanSet, List.mem_toFinset] at hℓ ⊢
  exact Values.loans_of_mem hv hℓ

def UsableSharedLifetime (Γ : LftCtx)
    (α : Option Lifetime) : Prop :=
  ∃ α₀, BC.LftLive Γ α₀ ∧ BC.LftLe Γ (some α₀) α

theorem UsableSharedLifetime.live_some
    {Γ : LftCtx} (hΓ : LftCtxWellFormed Γ)
    {α : Option Lifetime}
    (husable : UsableSharedLifetime Γ α) :
    ∃ β, α = some β ∧ BC.LftLive Γ β := by
  obtain ⟨α₀, hα₀, hle⟩ := husable
  cases α with
  | none => exact (hΓ.not_le_none hα₀ hle).elim
  | some β => exact ⟨β, rfl, hΓ.2 α₀ β hα₀ hle⟩

theorem UsableSharedLifetime.not_dead
    {Γ : LftCtx} (hΓ : LftCtxWellFormed Γ)
    {α : Option Lifetime}
    (husable : UsableSharedLifetime Γ α) :
    ¬ BC.LftDead Γ α := by
  obtain ⟨β, rfl, hβ⟩ :=
    husable.live_some hΓ
  exact fun hdead => hΓ.not_live_of_dead hdead hβ

theorem UsableSharedLifetime.trans
    {Γ : LftCtx} {α β : Option Lifetime}
    (husable : UsableSharedLifetime Γ α)
    (hle : BC.LftLe Γ α β) :
    UsableSharedLifetime Γ β := by
  obtain ⟨α₀, hα₀, hle₀⟩ := husable
  exact ⟨α₀, hα₀, .trans hle₀ hle⟩

theorem SubtypeSteps.wellFormed (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {v v' : Value}
    (h : SubtypeSteps D Δ Γ v v') (hwf : v.WellFormed D Δ Γ) :
    v'.WellFormed D Δ Γ := by
  induction h with
  | refl => exact hwf
  | step hsub => exact hwf.subtype hD hsub
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      exact ih₁₂ (ih₀₁ hwf)

theorem SubtypeSteps.sharedSubtype {Δ : TyVarCtx}
    {Γ : LftCtx} {v v' : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (h : SubtypeSteps D Δ Γ v v')
    (hwf : v.WellFormed D Δ Γ)
    (hshared : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ Γ v' τ := by
  induction h with
  | refl => exact hshared
  | step hsub => exact hshared.subtype hD hwf hsub
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      exact ih₁₂ (h₀₁.wellFormed hD hwf)
        (ih₀₁ hwf hshared)

theorem PlaceEval.rebase
    {Γ : LftCtx} {Ω : Env}
    {π π' : BC.Path} {v v' : Value}
    {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π')
    (ρ : BC.Path) :
    ∃ ρ', PlaceEval Γ Ω ρ v P k v' ρ' := by
  induction h generalizing ρ with
  | base hP hv =>
      exact ⟨ρ, .base hP hv⟩
  | derefBox hv hP _ ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [BC.PathElem.deref])
      exact ⟨ρ', .derefBox hv hP hinner⟩
  | derefMutBorrow hv hP hallow _ ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [BC.PathElem.deref])
      exact ⟨ρ', .derefMutBorrow hv hP hallow hinner⟩
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [BC.PathElem.deref])
      exact ⟨ρ',
        .derefMutBorrowDerefCapa hv hP hk hle hinner⟩
  | derefShrBorrow hv hread hPk hallow hinner ih =>
      exact ⟨_, .derefShrBorrow hv hread hPk hallow hinner⟩
  | enterDeadMutBorrow hv hallow _ ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [BC.PathElem.bot])
      exact ⟨ρ', .enterDeadMutBorrow hv hallow hinner⟩
  | enterDeadShrBorrow hv hallow _ ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [BC.PathElem.bot])
      exact ⟨ρ', .enterDeadShrBorrow hv hallow hinner⟩
  | enterSharedLoan hv hk _ ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [BC.PathElem.loan])
      exact ⟨ρ', .enterSharedLoan hv hk hinner⟩
  | enterVirtualMutLoan hv hallow _ ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [BC.PathElem.loan])
      exact ⟨ρ', .enterVirtualMutLoan hv hallow hinner⟩
  | enterFakeMutLoan hv _ ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [BC.PathElem.loan])
      exact ⟨ρ', .enterFakeMutLoan hv hinner⟩
  | enterVirtualBottom hv _ ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [BC.PathElem.bot])
      exact ⟨ρ', .enterVirtualBottom hv hinner⟩
  | cyclicMutLoan hv hread hinner ih =>
      /- The environment jump discards the incoming path, exactly as
         `PlaceProj-Deref-SharedBorrow` does. -/
      exact ⟨_, .cyclicMutLoan hv hread hinner⟩
  | @fieldTuple π₀ π₁ source component out vs index
      P₀ Q capa hv hlookup hP hinner ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [BC.PathElem.field _])
      exact ⟨ρ', .fieldTuple hv hlookup hP hinner⟩

  | fieldAdt hv hlookup hP hinner ih =>
      obtain ⟨ρ', hinner⟩ :=
        ih (ρ ++ [BC.PathElem.field _])
      exact ⟨ρ', .fieldAdt hv hlookup hP hinner⟩

theorem PlaceEval.outputEnvRead
    {Γ : LftCtx} {Ω : Env}
    {π π' ρ : BC.Path} {v v' : Value}
    {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π')
    (hread : EnvRead Ω ρ v) :
    ∃ ρ', EnvRead Ω ρ' v' := by
  induction h generalizing ρ with
  | base hP hv =>
      subst hP
      subst hv
      exact ⟨ρ, hread⟩
  | derefBox hv hP _ ih =>
      subst hv
      subst hP
      exact ih (hread.append
        (Read.derefBox rfl rfl (Read.base rfl rfl)))
  | derefMutBorrow hv hP hallow _ ih =>
      subst hv
      subst hP
      exact ih (hread.append
        (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      subst hv
      subst hP
      exact ih (hread.append
        (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
  | derefShrBorrow hv hloan hPk hallow hinner ih =>
      exact ih (hloan.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl)))
  | enterDeadMutBorrow hv hallow _ ih =>
      subst hv
      exact ih (hread.append
        (Read.deadMutBorrow rfl rfl (Read.base rfl rfl)))
  | enterDeadShrBorrow hv hallow _ ih =>
      subst hv
      exact ih (hread.append
        (Read.deadShrBorrow rfl rfl (Read.base rfl rfl)))
  | enterSharedLoan hv hk _ ih =>
      subst hv
      exact ih (hread.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl)))
  | enterVirtualMutLoan hv hallow _ ih =>
      subst hv
      exact ih (hread.append
        (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
  | enterFakeMutLoan hv _ ih =>
      subst hv
      exact ih (hread.append
        (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)))
  | enterVirtualBottom hv _ ih =>
      subst hv
      exact ih (hread.append
        (Read.bot rfl rfl (Read.base rfl rfl)))
  | cyclicMutLoan hv hread_b _ ih =>
      /- The jump restarts at the matching cyclic mutable borrow's content,
         which is reachable from that borrow through `cycle`. -/
      exact ih (hread_b.append
        (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl)))
  | @fieldTuple π₀ π₁ source component out vs index
      P₀ Q capa hv hlookup hP hinner ih =>
      subst hv
      subst hP
      exact ih (hread.append
        (Read.fieldTuple rfl hlookup rfl (Read.base rfl rfl)))

  | fieldAdt hv hlookup hP hinner ih =>
      subst hv
      subst hP
      exact ih (hread.append
        (Read.fieldAdt rfl hlookup rfl (Read.base rfl rfl)))

structure Value.SharedLoanTargets
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (source target : Value) : Prop where
  read : ∀ {Q : BC.PathElems} {ℓ : LoanId}
    {α : Option Lifetime} {v_inner : Value},
    Read source Q (.shrLoan ℓ α v_inner) →
    UsableSharedLifetime Γ α →
    ∃ (Q' : BC.PathElems) (β : Option Lifetime)
      (v'_inner : Value),
      Read target Q' (.shrLoan ℓ β v'_inner) ∧
      PathElems.branches Q' = PathElems.branches Q ∧
      BC.LftLe Γ α β ∧
      SubtypeSteps D Δ Γ v_inner v'_inner

structure Value.SharedBorrowOrigins
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (source target : Value) : Prop where
  read : ∀ {Q : BC.PathElems} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {β : Option Lifetime} {τ' : BC.Value},
    Read target Q (.shrBorrow ℓ P α₀ τ₀ β τ') →
    ∃ (Q₀ : BC.PathElems) (α : Option Lifetime) (τ : BC.Value),
      Read source Q₀ (.shrBorrow ℓ P α₀ τ₀ α τ) ∧
      PathElems.branches Q₀ = PathElems.branches Q ∧
      BC.LftLe Γ β α ∧
      BC.SharedSubtype D Δ.toBC Γ τ τ'

theorem Value.SharedBorrowOrigins.refl {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Value} :
    v.SharedBorrowOrigins D Δ Γ v := by
  constructor
  intro Q ℓ P α₀ τ₀ β τ hread
  exact ⟨Q, β, τ, hread, rfl, .refl rfl, .refl rfl⟩

theorem Value.SharedBorrowOrigins.trans (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (hwf : v₀.WellFormed D Δ Γ)
    (h₀₁ : v₀.SharedBorrowOrigins D Δ Γ v₁)
    (h₁₂ : v₁.SharedBorrowOrigins D Δ Γ v₂) :
    v₀.SharedBorrowOrigins D Δ Γ v₂ := by
  constructor
  intro Q₂ ℓ P α₀ τ₀ γ τ₂ hread₂
  obtain ⟨Q₁, β, τ₁, hread₁, hbranches₁₂,
      hγβ, hsub₁₂⟩ :=
    h₁₂.read hread₂
  obtain ⟨Q₀, α, τ, hread₀, hbranches₀₁,
      hβα, hsub₀₁⟩ :=
    h₀₁.read hread₁
  exact ⟨Q₀, α, τ, hread₀,
    hbranches₀₁.trans hbranches₁₂,
    .trans hγβ hβα,
    BC.SharedSubtype.trans hD (hwf.read hread₀).2.2.2 hsub₀₁ hsub₁₂⟩

theorem Value.SharedBorrowOrigins.chain (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {vl : List Value} {n : Nat}
    {source target : Value}
    (hwf : source.WellFormed D Δ Γ)
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.SharedBorrowOrigins D Δ Γ
        (vl[i]?.getD default)
        (vl[i + 1]?.getD default)) :
    source.SharedBorrowOrigins D Δ Γ target := by
  have hstart : vl[0]?.getD default = source := by
    simp [hfirst]
  have hend : vl[n]?.getD default = target := by
    simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      source.SharedBorrowOrigins D Δ Γ
        (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact Value.SharedBorrowOrigins.refl
    | succ i ih =>
        have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        exact Value.SharedBorrowOrigins.trans hD hwf
          (ih hi') (hsteps i hlt)
  have hresult := hprefix n (Nat.le_refl n)
  rw [hend] at hresult
  exact hresult

theorem Value.SharedLoanTargets.refl {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Value} :
    v.SharedLoanTargets D Δ Γ v := by
  constructor
  intro Q ℓ α v_inner hread husable
  exact ⟨Q, α, v_inner, hread, rfl,
    .refl rfl, .refl⟩

theorem Value.SharedLoanTargets.trans {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (h₀₁ : v₀.SharedLoanTargets D Δ Γ v₁)
    (h₁₂ : v₁.SharedLoanTargets D Δ Γ v₂) :
    v₀.SharedLoanTargets D Δ Γ v₂ := by
  constructor
  intro Q ℓ α v_inner hread husable
  obtain ⟨Q₁, β, v₁Inner, hread₁,
      hbranches₀₁, hαβ, hsteps₀₁⟩ :=
    h₀₁.read hread husable
  obtain ⟨Q₂, γ, v₂Inner, hread₂,
      hbranches₁₂, hβγ, hsteps₁₂⟩ :=
    h₁₂.read hread₁ (husable.trans hαβ)
  exact ⟨Q₂, γ, v₂Inner, hread₂,
    hbranches₁₂.trans hbranches₀₁,
    .trans hαβ hβγ, .trans hsteps₀₁ hsteps₁₂⟩

theorem Value.SharedLoanTargets.chain {Δ : TyVarCtx}
    {Γ : LftCtx} {vl : List Value} {n : Nat}
    {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.SharedLoanTargets D Δ Γ
        (vl[i]?.getD default)
        (vl[i + 1]?.getD default)) :
    source.SharedLoanTargets D Δ Γ target := by
  have hstart : vl[0]?.getD default = source := by
    simp [hfirst]
  have hend : vl[n]?.getD default = target := by
    simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      source.SharedLoanTargets D Δ Γ
        (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact Value.SharedLoanTargets.refl
    | succ i ih =>
        have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        exact Value.SharedLoanTargets.trans
          (ih hi') (hsteps i hlt)
  have hresult := hprefix n (Nat.le_refl n)
  rw [hend] at hresult
  exact hresult

theorem Subtype.sharedBorrowOrigins (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hwf : v.WellFormed D Δ Γ)
    (hsub : Subtype D Δ Γ Λ v v') :
    v.SharedBorrowOrigins D Δ Γ v' := by
  revert hwf
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ source target _ =>
      source.WellFormed D Δ Γ → source.SharedBorrowOrigins D Δ Γ target)
    (motive_2 := fun _ _ _ => True)
  case refl =>
    intro Λ source target heq hwfS
    subst target
    exact Value.SharedBorrowOrigins.refl
  case transRule =>
    intro Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ hwfS
    exact (ih₀₁ hwfS).trans hD hwfS
      (ih₁₂ (Value.WellFormed.subtype hD hwfS h₀₁))
  case mutBorrow =>
    intro Λ source target ℓ α₀ α β τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih hwfS
    subst source
    subst target
    have ih := ih hwfS.2.2.1
    constructor
    intro Q k P γ₀ τ₀ δ τ hread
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
            obtain ⟨Q₀, γ, σ, hread₀, hbranches,
                hδγ, hsub⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, γ, σ,
              Read.derefMutBorrow rfl rfl hread₀,
              hbranches, hδγ, hsub⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrow =>
    intro Λ source target α β τ_p τ'_p τ_c τ'_c inner
      hsource htarget hle hp hc hwfS
    subst source
    subst target
    constructor
    intro Q ℓ P α₀ τ₀ γ τ hread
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
                exact ⟨.bot :: Q, γ, τ, 
                  Read.deadMutBorrow rfl rfl hread,
                  rfl, .refl rfl, .refl rfl⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrBorrow =>
    intro Λ source target ℓ P α₀ τ₀ α β τ τ'
      hsource htarget hle hshared hwfS
    subst source
    subst target
    constructor
    intro Q k R γ₀ σ₀ δ σ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hk hR hγ₀ hσ₀ hδ hσ
        subst_vars
        exact ⟨[], α, τ, Read.base rfl rfl,
          rfl, hle, hshared⟩
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrow =>
    intro Λ source target α β τ τ' inner
      hsource htarget hle hshared hwfS
    subst source
    subst target
    constructor
    intro Q ℓ P α₀ τ₀ γ σ hread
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
                exact ⟨.bot :: Q, γ, σ,
                  Read.deadShrBorrow rfl rfl hread,
                  rfl, .refl rfl, .refl rfl⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case mutLoan =>
    intro Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead hwfS
    subst source
    subst target
    constructor
    intro Q k P γ₀ τ₀ γ τ hread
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
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoan =>
    intro Λ source target inner inner' α₀ α β τ_f τ_v
      τs τs' hsource htarget hle hprefix hinner
      hseq hto hbase hforget ih _ hwfS
    subst source
    subst target
    have ih := ih hwfS.1
    constructor
    intro Q ℓ P γ₀ τ₀ γ τ hread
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
            obtain ⟨Q₀, δ, σ, hread₀, hbranches,
                hγδ, hsub⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ, σ,
              Read.virtualMutLoan rfl rfl hread₀,
              hbranches, hγδ, hsub⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoan =>
    intro Λ source target inner inner' α β
      hsource htarget hle hinner ih hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q ℓ P γ₀ τ₀ γ τ hread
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
            obtain ⟨Q₀, δ, σ, hread₀, hbranches,
                hγδ, hsub⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ, σ,
              Read.fakeMutLoan rfl rfl hread₀,
              hbranches, hγδ, hsub⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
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
    intro Q ℓ P γ₀ τ₀ γ τ hread
    obtain ⟨hfirst', hlast', ih'⟩ :=
      listChain_getD
        (R := fun a b =>
          a.SharedBorrowOrigins D Δ Γ b)
        hlen hfirst hlast ih
    have hchain : inner.SharedBorrowOrigins D Δ Γ target :=
      Value.SharedBorrowOrigins.chain hD hwfS.1 hfirst' hlast' ih'
    obtain ⟨Q₀, δ, σ, hread₀, hbranches,
        hγδ, hsub⟩ :=
      hchain.read hread
    exact ⟨.loan :: Q₀, δ, σ,
      Read.virtualMutLoan rfl rfl hread₀,
      hbranches, hγδ, hsub⟩
  case fakeMutLoanDeadLeft =>
    intro Λ source target inner α hsource hdead hinner ih hwfS
    subst source
    have ih := ih hwfS
    constructor
    intro Q ℓ P α₀ τ₀ γ τ hread
    obtain ⟨Q₀, δ, σ, hread₀, hbranches,
        hγδ, hsub⟩ :=
      ih.read hread
    exact ⟨.loan :: Q₀, δ, σ,
      Read.fakeMutLoan rfl rfl hread₀,
      hbranches, hγδ, hsub⟩
  case shrLoan =>
    intro Λ source target inner inner' k α β
      hsource htarget hle hinner ih hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q ℓ P α₀ τ₀ γ τ hread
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
            obtain ⟨Q₀, δ, σ, hread₀, hbranches,
                hγδ, hsub⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ, σ,
              Read.shrLoan rfl rfl hread₀,
              hbranches, hγδ, hsub⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanDeadLeft =>
    intro Λ source target inner k α
      hsource hdead hinner ih hwfS
    subst source
    have ih := ih hwfS
    constructor
    intro Q ℓ P α₀ τ₀ γ τ hread
    obtain ⟨Q₀, δ, σ, hread₀, hbranches,
        hγδ, hsub⟩ :=
      ih.read hread
    exact ⟨.loan :: Q₀, δ, σ,
      Read.shrLoan rfl rfl hread₀,
      hbranches, hγδ, hsub⟩
  case box =>
    intro Λ source target inner inner'
      hsource htarget hinner ih hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q ℓ P α₀ τ₀ γ τ hread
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
            obtain ⟨Q₀, δ, σ, hread₀, hbranches,
                hγδ, hsub⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, δ, σ,
              Read.derefBox rfl rfl hread₀,
              hbranches, hγδ, hsub⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case tuple =>
    intro Λ source target vs vs' hsource htarget hlen
      hcomponents ih hwfS
    subst source
    subst target
    have ih := fun i hi => ih i hi (Values.WellFormed.get hwfS i (by omega))
    constructor
    intro Q ℓ P α₀ τ₀ γ τ hread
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
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, δ, σ, hread₀, hbranches,
                hγδ, hsub⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, δ, σ,
              Read.fieldTuple rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches], hγδ, hsub⟩
  case adt =>
    intro Λ source target T n? cns cns' βs βs' τs_b τs_c vs vs'
      hsource htarget hargs hlen hcomponents hfields hcons ih hwfS
    subst source
    subst target
    have ih := fun i hi => ih i hi (Values.WellFormed.get hwfS.2.1 i (by omega))
    constructor
    intro Q ℓ P α₀ τ₀ γ τ hread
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
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, δ, σ, hread₀, hbranches,
                hγδ, hsub⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, δ, σ,
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches], hγδ, hsub⟩
  case bot =>
    intro Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih _ hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q ℓ P α₀ τ₀ γ σ hread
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
            exact ih.read (Q := Q) hread
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotEmpty =>
    intro Λ source target τ τ'
      hsource htarget hcompat hwfS
    subst source
    subst target
    constructor
    intro Q ℓ P α₀ τ₀ γ σ hread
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
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotValue =>
    intro Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih _ hwfS
    subst source
    subst target
    have ih := ih hwfS.2.2.1
    constructor
    intro Q ℓ P α₀ τ₀ γ σ hread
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
            obtain ⟨Q₀, δ, σ, hread₀, hbranches,
                hγδ, hsub⟩ :=
              ih.read hread
            exact ⟨.bot :: Q₀, δ, σ,
              Read.bot rfl rfl hread₀,
              hbranches, hγδ, hsub⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case mutBorrowDeadRight =>
    intro Λ source target α τ_p τ_c
      htarget hdead hforget hcompat htype _ hwfS
    subst target
    constructor
    intro Q ℓ P α₀ τ₀ γ τ hread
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
            exact ⟨Q, γ, τ, hread,
              rfl, .refl rfl, .refl rfl⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrBorrowDeadRight =>
    intro Λ source target α τ
      htarget hdead hforget htype _ hwfS
    subst target
    constructor
    intro Q ℓ P α₀ τ₀ γ σ hread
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
            exact ⟨Q, γ, σ, hread,
              rfl, .refl rfl, .refl rfl⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanRight =>
    intro Λ source target inner inner' α τ_f τ_v τs
      hsource htarget hlive hinner hforget hto hbase hseq ih _ hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q ℓ P α₀ τ₀ γ σ hread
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
            exact ih.read (Q := Q) hread
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoanRight =>
    intro Λ source target inner inner' α
      hsource htarget hinner ih hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q ℓ P α₀ τ₀ γ σ hread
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
            exact ih.read (Q := Q) hread
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanRight =>
    intro Λ source target inner inner' ℓ α
      hsource htarget hfresh hfreshSource hinner ih hwfS
    subst source
    subst target
    have ih := ih hwfS
    constructor
    intro Q k P α₀ τ₀ γ σ hread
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
            exact ih.read (Q := Q) hread
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case cyclicMutBorrow =>
    intro Λ source target ℓ α β τ_p τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc hwfS
    subst source
    subst target
    /- The retained value is unchanged by `Subtype-CyclicMutableBorrow`, so the
       sub-result is reflexivity rather than an induction hypothesis. -/
    have ih : Value.SharedBorrowOrigins D Δ Γ v_c v_c :=
      Value.SharedBorrowOrigins.refl
    constructor
    intro Q k P γ₀ τ₀ δ τ hread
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
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, γ, σ, hread₀, hbranches,
                hδγ, hsub⟩ :=
              ih.read hread
            exact ⟨.cycle :: Q₀, γ, σ,
              Read.cyclicMutBorrow rfl rfl hread₀,
              by simp [hbranches], hδγ, hsub⟩
        | field _ => simp [Value.childAt] at hchild
  case cyclicMutLoan =>
    intro Λ source target vis vis' ℓ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead hwfS
    subst source
    subst target
    constructor
    intro Q k P γ₀ τ₀ δ τ hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e <;> simp [Value.childAt] at hchild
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
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial

theorem Subtype.sharedBorrowOrigin (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hwf : v.WellFormed D Δ Γ)
    (hsub : Subtype D Δ Γ Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {β : Option Lifetime} {τ' : BC.Value}
    (hread : Read v' Q (.shrBorrow ℓ P α₀ τ₀ β τ')) :
    ∃ (Q₀ : BC.PathElems) (α : Option Lifetime) (τ : BC.Value),
      Read v Q₀ (.shrBorrow ℓ P α₀ τ₀ α τ) ∧
      PathElems.branches Q₀ = PathElems.branches Q ∧
      BC.LftLe Γ β α ∧
      BC.SharedSubtype D Δ.toBC Γ τ τ' :=
  (hsub.sharedBorrowOrigins hD hwf).read hread

private theorem Read.sharedLoan_mem_loanSet
    {v : Value} {Q : BC.PathElems} {ℓ : LoanId}
    {α : Option Lifetime} {v_inner : Value}
    (hread : Read v Q (.shrLoan ℓ α v_inner)) :
    ℓ ∈ v.loanSet := by
  have hmem := hread.loans_subset ℓ (by simp [Value.loans])
  simpa [Value.loanSet] using hmem

theorem Subtype.sharedLoanTargets {Δ : TyVarCtx}
    {Γ : LftCtx} (hΓ : LftCtxWellFormed Γ)
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Λ v v') :
    v.SharedLoanTargets D Δ Γ v' := by
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ source target _ =>
      source.SharedLoanTargets D Δ Γ target)
    (motive_2 := fun _ _ _ => True)
  case refl =>
    intro Λ source target heq
    subst target
    exact Value.SharedLoanTargets.refl
  case transRule =>
    intro Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
    exact ih₀₁.trans ih₁₂
  case mutBorrow =>
    intro Λ source target ℓ α₀ α β τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih
    subst source
    subst target
    constructor
    intro Q k γ v_inner hread husable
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
            obtain ⟨Q', δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              ih.read hread husable
            exact ⟨.deref :: Q', δ, v'_inner,
              Read.derefMutBorrow rfl rfl hread',
              hbranches, hγδ, hsteps⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrow =>
    intro Λ source target α β τ_p τ'_p τ_c τ'_c inner
      hsource htarget hle hp hc
    subst source
    subst target
    constructor
    intro Q ℓ γ v_inner hread husable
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
                exact ⟨.bot :: Q, γ, v_inner,
                  Read.deadMutBorrow rfl rfl hread,
                  rfl, .refl rfl, .refl⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrBorrow =>
    intro Λ source target ℓ P α₀ τ₀ α β τ τ'
      hsource htarget hle hshared
    subst source
    subst target
    constructor
    intro Q k γ v_inner hread husable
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
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrow =>
    intro Λ source target α β τ τ' inner
      hsource htarget hle hshared
    subst source
    subst target
    constructor
    intro Q ℓ γ v_inner hread husable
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
                exact ⟨.bot :: Q, γ, v_inner,
                  Read.deadShrBorrow rfl rfl hread,
                  rfl, .refl rfl, .refl⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case mutLoan =>
    intro Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead
    subst source
    subst target
    constructor
    intro Q k γ v_inner hread husable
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
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoan =>
    intro Λ source target inner inner' α₀ α β τ_f τ_v
      τs τs' hsource htarget hle hprefix hinner
      hseq hto hbase hforget ih _
    subst source
    subst target
    constructor
    intro Q ℓ γ v_inner hread husable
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
            obtain ⟨Q', δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              ih.read hread husable
            exact ⟨.loan :: Q', δ, v'_inner,
              Read.virtualMutLoan rfl rfl hread',
              hbranches, hγδ, hsteps⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoan =>
    intro Λ source target inner inner' α β
      hsource htarget hle hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ γ v_inner hread husable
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
            obtain ⟨Q', δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              ih.read hread husable
            exact ⟨.loan :: Q', δ, v'_inner,
              Read.fakeMutLoan rfl rfl hread',
              hbranches, hγδ, hsteps⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanDeadLeft =>
    intro Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih
    subst source
    constructor
    intro Q ℓ γ v_inner hread husable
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
              listChain_getD
                (R := fun a b =>
                  a.SharedLoanTargets D Δ Γ b)
                hlen hfirst hlast ih
            have hchain : inner.SharedLoanTargets D Δ Γ target :=
              Value.SharedLoanTargets.chain hfirst' hlast' ih'
            exact hchain.read (Q := Q) hread husable
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoanDeadLeft =>
    intro Λ source target inner α hsource hdead hinner ih
    subst source
    constructor
    intro Q ℓ γ v_inner hread husable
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
            exact ih.read (Q := Q) hread husable
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoan =>
    intro Λ source target inner inner' ℓ α β
      hsource htarget hle hinner ih
    subst source
    subst target
    constructor
    intro Q k γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hk hγ hvalue
        subst_vars
        exact ⟨[], β, inner', Read.base rfl rfl,
          rfl, hle, .step hinner⟩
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
            obtain ⟨Q', δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              ih.read hread husable
            exact ⟨.loan :: Q', δ, v'_inner,
              Read.shrLoan rfl rfl hread',
              hbranches, hγδ, hsteps⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanDeadLeft =>
    intro Λ source target inner ℓ α
      hsource hdead hinner ih
    subst source
    constructor
    intro Q k γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hk hγ hvalue
        subst_vars
        exact (husable.not_dead hΓ hdead).elim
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
            exact ih.read (Q := Q) hread husable
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case box =>
    intro Λ source target inner inner'
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ γ v_inner hread husable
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
            obtain ⟨Q', δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              ih.read hread husable
            exact ⟨.deref :: Q', δ, v'_inner,
              Read.derefBox rfl rfl hread',
              hbranches, hγδ, hsteps⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case tuple =>
    intro Λ source target vs vs' hsource htarget hlen
      hcomponents ih
    subst source
    subst target
    constructor
    intro Q ℓ γ v_inner hread husable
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
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              (ih i hi).read hread husable
            exact ⟨.field i :: Q', δ, v'_inner,
              Read.fieldTuple rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hγδ, hsteps⟩
  case adt =>
    intro Λ source target T n? cns cns' βs βs' τs_b τs_c vs vs'
      hsource htarget hargs hlen hcomponents hfields hcons ih
    subst source
    subst target
    constructor
    intro Q ℓ γ v_inner hread husable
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
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              (ih i hi).read hread husable
            exact ⟨.field i :: Q', δ, v'_inner,
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hγδ, hsteps⟩
  case bot =>
    intro Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih _
    subst source
    subst target
    constructor
    intro Q ℓ γ v_inner hread husable
    obtain ⟨Q', δ, v'_inner, hread',
        hbranches, hγδ, hsteps⟩ :=
      ih.read hread husable
    exact ⟨.bot :: Q', δ, v'_inner,
      Read.bot rfl rfl hread',
      hbranches, hγδ, hsteps⟩
  case botBotEmpty =>
    intro Λ source target τ τ'
      hsource htarget hcompat
    subst source
    subst target
    constructor
    intro Q ℓ γ v_inner hread husable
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
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotValue =>
    intro Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih _
    subst source
    subst target
    constructor
    intro Q ℓ γ v_inner hread husable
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
            obtain ⟨Q', δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              ih.read hread husable
            exact ⟨.bot :: Q', δ, v'_inner,
              Read.bot rfl rfl hread',
              hbranches, hγδ, hsteps⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case mutBorrowDeadRight =>
    intro Λ source target α τ_p τ_c
      htarget hdead hforget hcompat htype _
    subst target
    constructor
    intro Q ℓ γ v_inner hread husable
    exact ⟨.bot :: Q, γ, v_inner,
      Read.deadMutBorrow rfl rfl hread,
      rfl, .refl rfl, .refl⟩
  case shrBorrowDeadRight =>
    intro Λ source target α τ
      htarget hdead hforget htype _
    subst target
    constructor
    intro Q ℓ γ v_inner hread husable
    exact ⟨.bot :: Q, γ, v_inner,
      Read.deadShrBorrow rfl rfl hread,
      rfl, .refl rfl, .refl⟩
  case virtualMutLoanRight =>
    intro Λ source target inner inner' α τ_f τ_v τs
      hsource htarget hlive hinner hforget hto hbase hseq ih _
    subst source
    subst target
    constructor
    intro Q ℓ γ v_inner hread husable
    obtain ⟨Q', δ, v'_inner, hread',
        hbranches, hγδ, hsteps⟩ :=
      ih.read hread husable
    exact ⟨.loan :: Q', δ, v'_inner,
      Read.virtualMutLoan rfl rfl hread',
      hbranches, hγδ, hsteps⟩
  case fakeMutLoanRight =>
    intro Λ source target inner inner' α
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ γ v_inner hread husable
    obtain ⟨Q', δ, v'_inner, hread',
        hbranches, hγδ, hsteps⟩ :=
      ih.read hread husable
    exact ⟨.loan :: Q', δ, v'_inner,
      Read.fakeMutLoan rfl rfl hread',
      hbranches, hγδ, hsteps⟩
  case shrLoanRight =>
    intro Λ source target inner inner' ℓ α
      hsource htarget hfresh hfreshSource hinner ih
    subst source
    subst target
    constructor
    intro Q k γ v_inner hread husable
    obtain ⟨Q', δ, v'_inner, hread',
        hbranches, hγδ, hsteps⟩ :=
      ih.read hread husable
    exact ⟨.loan :: Q', δ, v'_inner,
      Read.shrLoan rfl rfl hread',
      hbranches, hγδ, hsteps⟩
  case cyclicMutBorrow =>
    intro Λ source target ℓ α β τ_p τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc
    subst source
    subst target
    /- The retained value is unchanged by `Subtype-CyclicMutableBorrow`, so the
       sub-result is reflexivity rather than an induction hypothesis. -/
    have ih : Value.SharedLoanTargets D Δ Γ v_c v_c :=
      Value.SharedLoanTargets.refl
    constructor
    intro Q k γ v_inner hread husable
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
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, v'_inner, hread',
                hbranches, hγδ, hsteps⟩ :=
              ih.read hread husable
            exact ⟨.cycle :: Q', δ, v'_inner,
              Read.cyclicMutBorrow rfl rfl hread',
              by simp [hbranches], hγδ, hsteps⟩
        | field _ => simp [Value.childAt] at hchild
  case cyclicMutLoan =>
    intro Λ source target vis vis' ℓ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead
    subst source
    subst target
    constructor
    intro Q k γ v_inner hread husable
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e <;> simp [Value.childAt] at hchild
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
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial

structure Value.PlaceEvalTargetsSameEnv
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env)
    (source target : Value) : Prop where
  eval : ∀ {π π_out : BC.Path} {P : Projs}
    {capa : Capa} {out : Value},
    PlaceEval Γ Ω π source P capa out π_out →
    (capa = .immut ∨ ∃ α, capa = .deref α) →
    ∀ pre' : BC.Path,
      ∃ out' π',
        PlaceEval Γ Ω pre' target P capa out' π' ∧
        SubtypeSteps D Δ Γ out out'

theorem Subtype.placeEvalTargets_sameEnv {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Λ v v') :
    v.PlaceEvalTargetsSameEnv D Δ Γ Ω v' := by
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ source target _ =>
      source.PlaceEvalTargetsSameEnv D Δ Γ Ω target)
    (motive_2 := fun _ _ _ => True)
  case refl =>
    intro Λ source target heq
    constructor
    intro π π_out P capa out
      hpe hcap pre'
    subst target
    obtain ⟨π', hpe'⟩ := hpe.rebase pre'
    exact ⟨out, π', hpe', .refl⟩
  case transRule =>
    intro Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
    constructor
    intro π π_out P capa out hpe hcap pre'
    obtain ⟨out₁, π₁, hpe₁, hsteps₀₁⟩ :=
      ih₀₁.eval hpe hcap pre'
    obtain ⟨out₂, π₂, hpe₂, hsteps₁₂⟩ :=
      ih₁₂.eval hpe₁ hcap pre'
    exact ⟨out₂, π₂, hpe₂,
      .trans hsteps₀₁ hsteps₁₂⟩
  case mutBorrow =>
    intro Λ source target ℓ α₀ α β τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.mutBorrow rfl rfl hle hp hcur)⟩
    | derefMutBorrow hv hP hallow hinner =>
        injection hv with hℓ hα₀ hα hτp hvc
        subst_vars
        obtain ⟨out', π', hpe', hsteps⟩ :=
          ih.eval hinner hcap (pre' ++ [BC.PathElem.deref])
        exact ⟨out', π', .derefMutBorrow rfl rfl hallow hpe',
          hsteps⟩
    | derefMutBorrowDerefCapa hv hP hk hα₀le hinner =>
        injection hv with hℓ hα₀ hα hτp hvc
        subst_vars
        obtain ⟨out', π', hpe', hsteps⟩ :=
          ih.eval hinner hcap (pre' ++ [BC.PathElem.deref])
        exact ⟨out', π',
          .derefMutBorrowDerefCapa rfl rfl rfl hα₀le hpe',
          hsteps⟩
    | derefBox hv _ _ => simp at hv
    | derefShrBorrow hv _ _ _ _ => simp at hv
    | enterDeadMutBorrow hv _ _ => simp at hv
    | enterDeadShrBorrow hv _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | cyclicMutLoan hv _ _ => simp at hv
  case deadMutBorrow =>
    intro Λ source target α β τ_p τ'_p τ_c τ'_c inner
      hsource htarget hle hp hc
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.deadMutBorrow (Λ := Λ)
            rfl rfl hle hp hc)⟩
    | enterDeadMutBorrow hv hallow hinner =>
        injection hv with hα hτp hτc hopt
        subst_vars
        obtain ⟨π', hinner'⟩ :=
          hinner.rebase (pre' ++ [BC.PathElem.bot])
        exact ⟨out, π',
          .enterDeadMutBorrow rfl hallow hinner', .refl⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ _ => simp at hv
    | enterDeadShrBorrow hv _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | cyclicMutLoan hv _ _ => simp at hv
  case shrBorrow =>
    intro Λ source target ℓ P_b α₀ τ₀ α β τ τ'
      hsource htarget hle hshared
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.shrBorrow (Λ := Λ)
            rfl rfl hle hshared)⟩
    | derefShrBorrow hv hloan hPk hallow hinner =>
        injection hv with hℓ hPb hα₀ hτ₀ hα hτ
        subst_vars
        exact ⟨out, π_out,
          .derefShrBorrow rfl hloan rfl hallow hinner, .refl⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | enterDeadMutBorrow hv _ _ => simp at hv
    | enterDeadShrBorrow hv _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | cyclicMutLoan hv _ _ => simp at hv
  case deadShrBorrow =>
    intro Λ source target α β τ τ' inner
      hsource htarget hle hshared
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.deadShrBorrow (Λ := Λ)
            rfl rfl hle hshared)⟩
    | enterDeadShrBorrow hv hallow hinner =>
        injection hv with hα hτ hopt
        subst_vars
        obtain ⟨π', hinner'⟩ :=
          hinner.rebase (pre' ++ [BC.PathElem.bot])
        exact ⟨out, π',
          .enterDeadShrBorrow rfl hallow hinner', .refl⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ _ => simp at hv
    | enterDeadMutBorrow hv _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | cyclicMutLoan hv _ _ => simp at hv
  case mutLoan =>
    intro Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.mutLoan (Λ := Λ)
            rfl rfl hle hprefix hseq hdead)⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ _ => simp at hv
    | enterDeadMutBorrow hv _ _ => simp at hv
    | enterDeadShrBorrow hv _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | cyclicMutLoan hv _ _ => simp at hv
  case virtualMutLoan =>
    intro Λ source target inner inner' α₀ α β τ_f τ_v
      τs τs' hsource htarget hle hprefix hinner
      hseq hto hbase hforget ih _
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.virtualMutLoan rfl rfl hle hprefix
            hinner hseq hto hbase hforget)⟩
    | enterVirtualMutLoan hv hallow hinnerPe =>
        injection hv with hα₀ hα hinner hτf hτs
        subst_vars
        obtain ⟨out', π', hpe', hsteps⟩ :=
          ih.eval hinnerPe hcap (pre' ++ [BC.PathElem.loan])
        exact ⟨out', π',
          .enterVirtualMutLoan rfl hallow hpe', hsteps⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ _ => simp at hv
    | enterDeadMutBorrow hv _ _ => simp at hv
    | enterDeadShrBorrow hv _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | cyclicMutLoan hv _ _ => simp at hv
  case fakeMutLoan =>
    intro Λ source target inner inner' α β
      hsource htarget hle hinner ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.fakeMutLoan rfl rfl hle hinner)⟩
    | enterFakeMutLoan hv hinnerPe =>
        injection hv with hα hinner
        subst_vars
        obtain ⟨out', π', hpe', hsteps⟩ :=
          ih.eval hinnerPe hcap (pre' ++ [BC.PathElem.loan])
        exact ⟨out', π',
          .enterFakeMutLoan rfl hpe', hsteps⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ _ => simp at hv
    | enterDeadMutBorrow hv _ _ => simp at hv
    | enterDeadShrBorrow hv _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | cyclicMutLoan hv _ _ => simp at hv
  case virtualMutLoanDeadLeft =>
    intro Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    let n := (τ_f :: τs).length
    have hfirst' := hfirst
    have hlast' := hlast
    subst source
    cases hpe with
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.virtualMutLoanDeadLeft vl rfl hdead
            hlen hfirst hlast hsubs htos)⟩
    | enterVirtualMutLoan hv hallow hinnerPe =>
        injection hv with hα₀ hα hinner hτf hτs
        subst_vars
        have hinnerPe0 :
            PlaceEval Γ Ω (π ++ [BC.PathElem.loan])
              vl[0]
              P capa out π_out := by
          simpa [hfirst'] using hinnerPe
        have htransport : ∀ i, i ≤ n →
            (hiVl : i < vl.length) →
            ∀ {π π_out : BC.Path} {out : Value},
              PlaceEval Γ Ω π vl[0]
                P capa out π_out →
              ∀ pre' : BC.Path,
                ∃ out' π',
                  PlaceEval Γ Ω pre'
                    vl[i] P capa out' π' ∧
                  SubtypeSteps D Δ Γ out out' := by
          intro i hi hiVl
          induction i with
          | zero =>
              intro π π_out out hpe pre'
              obtain ⟨π', hpe'⟩ := hpe.rebase pre'
              exact ⟨out, π', hpe', .refl⟩
          | succ i ihIndex =>
              intro π π_out out hpe pre'
              have hi' : i ≤ n :=
                Nat.le_trans (Nat.le_succ i) hi
              have hlt : i < n :=
                Nat.lt_of_succ_le hi
              obtain ⟨mid, π_mid, hmid, hsteps⟩ :=
                ihIndex hi' (by omega) hpe pre'
              obtain ⟨out', π', hout, hsteps'⟩ :=
                (@ih i (by simpa [n] using hlt)).eval
                  hmid hcap pre'
              exact ⟨out', π', hout,
                .trans hsteps hsteps'⟩
        obtain ⟨out', π', htargetPe, hsteps⟩ :=
          htransport n (Nat.le_refl _) (by omega) hinnerPe0 pre'
        exact ⟨out', π', htargetPe, hsteps⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ _ => simp at hv
    | enterDeadMutBorrow hv _ _ => simp at hv
    | enterDeadShrBorrow hv _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | cyclicMutLoan hv _ _ => simp at hv
  case fakeMutLoanDeadLeft =>
    intro Λ source target inner α hsource hdead hinner ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    cases hpe with
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.fakeMutLoanDeadLeft rfl hdead hinner)⟩
    | enterFakeMutLoan hv hinnerPe =>
        injection hv with hα hinner
        subst_vars
        exact ih.eval hinnerPe hcap pre'
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ _ => simp at hv
    | enterDeadMutBorrow hv _ _ => simp at hv
    | enterDeadShrBorrow hv _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | cyclicMutLoan hv _ _ => simp at hv
  case shrLoan =>
    intro Λ source target inner inner' ℓ α β
      hsource htarget hle hinner ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.shrLoan rfl rfl hle hinner)⟩
    | enterSharedLoan hv hk hinnerPe =>
        injection hv with hℓ hα hinner
        subst_vars
        obtain ⟨out', π', hpe', hsteps⟩ :=
          ih.eval hinnerPe hcap (pre' ++ [BC.PathElem.loan])
        exact ⟨out', π',
          .enterSharedLoan rfl hk hpe', hsteps⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ _ => simp at hv
    | enterDeadMutBorrow hv _ _ => simp at hv
    | enterDeadShrBorrow hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | cyclicMutLoan hv _ _ => simp at hv
  case shrLoanDeadLeft =>
    intro Λ source target inner ℓ α
      hsource hdead hinner ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    cases hpe with
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.shrLoanDeadLeft rfl hdead hinner)⟩
    | enterSharedLoan hv hk hinnerPe =>
        injection hv with hℓ hα hinner
        subst_vars
        exact ih.eval hinnerPe hcap pre'
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ _ => simp at hv
    | enterDeadMutBorrow hv _ _ => simp at hv
    | enterDeadShrBorrow hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | cyclicMutLoan hv _ _ => simp at hv
  case box =>
    intro Λ source target inner inner'
      hsource htarget hinner ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.box rfl rfl hinner)⟩
    | derefBox hv hP hinnerPe =>
        injection hv with hinner
        subst_vars
        obtain ⟨out', π', hpe', hsteps⟩ :=
          ih.eval hinnerPe hcap (pre' ++ [BC.PathElem.deref])
        exact ⟨out', π', .derefBox rfl rfl hpe', hsteps⟩
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ _ => simp at hv
    | enterDeadMutBorrow hv _ _ => simp at hv
    | enterDeadShrBorrow hv _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | cyclicMutLoan hv _ _ => simp at hv
  case tuple =>
    intro Λ source target vs vs' hsource htarget hlen
      hcomponents ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.tuple rfl rfl hlen hcomponents)⟩
    | @fieldTuple _ _ _ component _ vs index
        _ _ _ hv hlookup hP hinnerPe =>
        injection hv
        subst_vars
        obtain ⟨hi, hget⟩ :=
          List.getElem?_eq_some_iff.mp hlookup
        have hi' : index < vs'.length := by omega
        rw [← hget] at hinnerPe
        obtain ⟨out', π', hpe', hsteps⟩ :=
          (ih index hi).eval hinnerPe hcap
            (pre' ++ [BC.PathElem.field _])
        exact ⟨out', π',
          .fieldTuple rfl (List.getElem?_eq_getElem hi') rfl hpe',
          hsteps⟩
    | fieldAdt hv _ _ _ => simp at hv
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ _ => simp at hv
    | enterDeadMutBorrow hv _ _ => simp at hv
    | enterDeadShrBorrow hv _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | cyclicMutLoan hv _ _ => simp at hv
  case adt =>
    intro Λ source target T n? cns cns' βs βs' τs_b τs_c vs vs'
      hsource htarget hargs hlen hcomponents hfields hcons ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.adt rfl rfl hargs hlen hcomponents hfields hcons)⟩
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv hlookupF hP hinnerPe =>
        injection hv with hT hn hc hα hτ hvs
        subst_vars
        rename_i index _
        obtain ⟨hi, hget⟩ :=
          List.getElem?_eq_some_iff.mp hlookupF
        have hi' : index < vs'.length := by omega
        rw [← hget] at hinnerPe
        obtain ⟨out', π', hpe', hsteps⟩ :=
          (ih index hi).eval hinnerPe hcap
            (pre' ++ [BC.PathElem.field _])
        exact ⟨out', π',
          .fieldAdt rfl (List.getElem?_eq_getElem hi') rfl hpe',
          hsteps⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ _ => simp at hv
    | enterDeadMutBorrow hv _ _ => simp at hv
    | enterDeadShrBorrow hv _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | cyclicMutLoan hv _ _ => simp at hv
  case bot =>
    intro Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih _
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    obtain ⟨out', π', hpe', hsteps⟩ :=
      ih.eval hpe hcap (pre' ++ [BC.PathElem.bot])
    exact ⟨out', π',
      .enterVirtualBottom rfl hpe', hsteps⟩
  case botBotEmpty =>
    intro Λ source target τ τ'
      hsource htarget hcompat
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.botBotEmpty (Λ := Λ)
            rfl rfl hcompat)⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ _ => simp at hv
    | enterDeadMutBorrow hv _ _ => simp at hv
    | enterDeadShrBorrow hv _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | cyclicMutLoan hv _ _ => simp at hv
  case botBotValue =>
    intro Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih _
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.botBotValue rfl rfl hcompat
            hinner hforget htype)⟩
    | enterVirtualBottom hv hinnerPe =>
        injection hv with hopt hτ
        injection hopt with hinner
        subst_vars
        obtain ⟨out', π', hpe', hsteps⟩ :=
          ih.eval hinnerPe hcap (pre' ++ [BC.PathElem.bot])
        exact ⟨out', π',
          .enterVirtualBottom rfl hpe', hsteps⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ _ => simp at hv
    | enterDeadMutBorrow hv _ _ => simp at hv
    | enterDeadShrBorrow hv _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
    | cyclicMutLoan hv _ _ => simp at hv
  case mutBorrowDeadRight =>
    intro Λ source target α τ_p τ_c
      htarget hdead hforget hcompat htype _
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst target
    obtain ⟨π', hpe'⟩ :=
      hpe.rebase (pre' ++ [BC.PathElem.bot])
    exact ⟨out, π',
      .enterDeadMutBorrow rfl hcap hpe', .refl⟩
  case shrBorrowDeadRight =>
    intro Λ source target α τ
      htarget hdead hforget htype _
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst target
    obtain ⟨π', hpe'⟩ :=
      hpe.rebase (pre' ++ [BC.PathElem.bot])
    exact ⟨out, π',
      .enterDeadShrBorrow rfl hcap hpe', .refl⟩
  case virtualMutLoanRight =>
    intro Λ source target inner inner' α τ_f τ_v τs
      hsource htarget hlive hinner hforget hto hbase hseq ih _
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    obtain ⟨out', π', hpe', hsteps⟩ :=
      ih.eval hpe hcap (pre' ++ [BC.PathElem.loan])
    exact ⟨out', π',
      .enterVirtualMutLoan rfl hcap hpe', hsteps⟩
  case fakeMutLoanRight =>
    intro Λ source target inner inner' α
      hsource htarget hinner ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    obtain ⟨out', π', hpe', hsteps⟩ :=
      ih.eval hpe hcap (pre' ++ [BC.PathElem.loan])
    exact ⟨out', π',
      .enterFakeMutLoan rfl hpe', hsteps⟩
  case shrLoanRight =>
    intro Λ source target inner inner' ℓ α
      hsource htarget hfresh hfreshSource hinner ih
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    obtain ⟨out', π', hpe', hsteps⟩ :=
      ih.eval hpe hcap (pre' ++ [BC.PathElem.loan])
    have hne : capa ≠ .mut := by
      intro heq
      rcases hcap with heq' | ⟨β, heq'⟩
      · rw [heq] at heq'
        cases heq'
      · rw [heq] at heq'
        cases heq'
    exact ⟨out', π',
      .enterSharedLoan rfl hne hpe', hsteps⟩
  case cyclicMutBorrow =>
    intro Λ source target ℓ α β τ_p τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    /- There is no place-evaluation rule that *enters* a cyclic mutable
       borrow, so the evaluation stops at the root. -/
    cases hpe with
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.cyclicMutBorrow (Λ := Λ) rfl rfl hle hp hc)⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ _ => simp at hv
    | enterDeadMutBorrow hv _ _ => simp at hv
    | enterDeadShrBorrow hv _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | cyclicMutLoan hv _ _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
  case cyclicMutLoan =>
    intro Λ source target vis vis' ℓ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead
    constructor
    intro π π_out P capa out hpe hcap pre'
    subst source
    subst target
    cases hpe with
    | base hP hout =>
        subst hP
        subst hout
        exact ⟨_, pre', .base rfl rfl,
          .step (.cyclicMutLoan (Λ := Λ)
            rfl rfl hle hprefix hseq hdead)⟩
    | cyclicMutLoan hv hread_b hinner =>
        /- The jump depends only on the loan identifier, which retargeting
           preserves, so the target performs the very same jump. -/
        injection hv with hvis hℓ hα hτf hτs
        subst_vars
        exact ⟨out, π_out,
          .cyclicMutLoan rfl hread_b hinner, .refl⟩
    | derefBox hv _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | derefMutBorrowDerefCapa hv _ _ _ _ => simp at hv
    | derefShrBorrow hv _ _ _ _ => simp at hv
    | enterDeadMutBorrow hv _ _ => simp at hv
    | enterDeadShrBorrow hv _ _ => simp at hv
    | enterSharedLoan hv _ _ => simp at hv
    | enterVirtualMutLoan hv _ _ => simp at hv
    | enterFakeMutLoan hv _ => simp at hv
    | enterVirtualBottom hv _ => simp at hv
    | fieldTuple hv _ _ _ => simp at hv
    | fieldAdt hv _ _ _ => simp at hv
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
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial

theorem Subtype.placeEval_sameEnv {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Λ v v')
    {π π_out : BC.Path} {P : Projs}
    {capa : Capa} {out : Value}
    (hpe : PlaceEval Γ Ω π v P capa out π_out)
    (hcap : capa = .immut ∨ ∃ α, capa = .deref α)
    (pre' : BC.Path) :
    ∃ out' π',
      PlaceEval Γ Ω pre' v' P capa out' π' ∧
      SubtypeSteps D Δ Γ out out' :=
  hsub.placeEvalTargets_sameEnv.eval hpe hcap pre'

theorem SubtypeSteps.placeEval_sameEnv {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    {v v' : Value} (hsteps : SubtypeSteps D Δ Γ v v')
    {π π_out : BC.Path} {P : Projs}
    {capa : Capa} {out : Value}
    (hpe : PlaceEval Γ Ω π v P capa out π_out)
    (hcap : capa = .immut ∨ ∃ α, capa = .deref α)
    (pre' : BC.Path) :
    ∃ out' π',
      PlaceEval Γ Ω pre' v' P capa out' π' ∧
      SubtypeSteps D Δ Γ out out' := by
  induction hsteps generalizing π π_out P capa out pre' with
  | refl =>
      obtain ⟨π', hpe'⟩ := hpe.rebase pre'
      exact ⟨out, π', hpe', .refl⟩
  | step hsub =>
      exact hsub.placeEval_sameEnv hpe hcap pre'
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      obtain ⟨out₁, π₁, hpe₁, hsteps₀₁⟩ :=
        ih₀₁ hpe hcap pre'
      obtain ⟨out₂, π₂, hpe₂, hsteps₁₂⟩ :=
        ih₁₂ hpe₁ hcap pre'
      exact ⟨out₂, π₂, hpe₂,
        .trans hsteps₀₁ hsteps₁₂⟩

theorem SubtypeSteps.mutLoanOrigin (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {v v' : Value}
    (hsteps : SubtypeSteps D Δ Γ v v')
    (hwfv : v.WellFormed D Δ Γ)
    {Q : BC.PathElems} {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value}
    (hread : Read v' Q (.mutLoan vis ℓ α₀ α τ_f τs)) :
    ∃ (Q₀ : BC.PathElems) (vis₀ : Bool) (β₀ β : Lifetime)
      (σ_f : BC.Value) (σs : List BC.Value),
      Read v Q₀ (.mutLoan vis₀ ℓ β₀ β σ_f σs) := by
  induction hsteps generalizing Q vis α₀ α τ_f τs with
  | refl =>
      exact ⟨Q, vis, α₀, α, τ_f, τs, hread⟩
  | step hsub =>
      obtain ⟨Q₀, vis₀, β, σs, hsource, hbranches,
          hle, hfuture⟩ :=
        hsub.mutLoanOrigin hD hwfv hread
      exact ⟨Q₀, vis₀, α₀, β, τ_f, σs, hsource⟩
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      obtain ⟨Q₁, vis₁, β₀, β, σ_f, σs, hread₁⟩ :=
        ih₁₂ (h₀₁.wellFormed hD hwfv) hread
      exact ih₀₁ hwfv hread₁

theorem SubtypeSteps.mutBorrowOrigin {Δ : TyVarCtx}
    {Γ : LftCtx} {v v' : Value}
    (hsteps : SubtypeSteps D Δ Γ v v')
    {Q : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hread : Read v' Q
      (.mutBorrow ℓ α₀ α τ_p v_c)) :
    ∃ (Q₀ : BC.PathElems) (β₀ : Lifetime)
      (β : Option Lifetime) (σ_p : BC.Value) (w_c : Value),
      Read v Q₀ (.mutBorrow ℓ β₀ β σ_p w_c) := by
  induction hsteps generalizing Q α₀ α τ_p v_c with
  | refl =>
      exact ⟨Q, α₀, α, τ_p, v_c, hread⟩
  | step hsub =>
      obtain ⟨Q₀, β₀, β, σ_p, w_c,
          hsource, htrace⟩ :=
        hsub.mutBorrowOrigin hread
      exact ⟨Q₀, β₀, β, σ_p, w_c, hsource⟩
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      obtain ⟨Q₁, β₀, β, σ_p, w_c, hread₁⟩ :=
        ih₁₂ hread
      exact ih₀₁ hread₁

theorem Subtype.sharedLoanUnique_of_retarget {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Λ v v')
    (huniq : v.SharedLoanUnique) :
    v'.SharedLoanUnique := by
  revert huniq
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ source target _ =>
      source.SharedLoanUnique → target.SharedLoanUnique)
    (motive_2 := fun _ _ _ => True)
  case refl =>
    intro Λ source target heq
    subst target
    exact fun h => h
  case transRule =>
    intro Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
    exact fun h => ih₁₂ (ih₀₁ h)
  case mutBorrow =>
    intro Λ source target ℓ α₀ α β τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih huniq
    subst source
    subst target
    intro Q Q' k γ γ' u u' hread hread'
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue hQ hinner =>
        injection hvalue with hℓ hα₀ hα hτ hcurTarget
        subst_vars
        cases hread' with
        | var hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue' hQ' hinner' =>
            injection hvalue' with hℓ' hα₀' hα' hτ' hcurTarget'
            subst_vars
            have huniqInner : v_c.SharedLoanUnique := by
              intro R R' j δ δ' w w' h₀ h₁
              exact (List.cons.inj (huniq
                (Read.derefMutBorrow rfl rfl h₀)
                (Read.derefMutBorrow rfl rfl h₁))).2
            have heq := ih huniqInner hinner hinner'
            exact congrArg (fun R => BC.PathElem.deref :: R) heq
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case deadMutBorrow =>
    intro Λ source target α β τ_p τ'_p τ_c τ'_c inner
      hsource htarget hle hp hc huniq
    subst source
    subst target
    intro Q Q' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue hpath hinner =>
        injection hvalue with hα hτp hτc hoption
        subst_vars
        cases hread' with
        | var hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue' hpath' hinner' =>
            injection hvalue' with hα' hτp' hτc' hoption'
            injection hoption' with hinnerEq
            subst_vars
            exact huniq
              (Read.deadMutBorrow rfl rfl hinner)
              (Read.deadMutBorrow rfl rfl hinner')
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case shrBorrow =>
    intro Λ source target ℓ P α₀ τ₀ α β τ τ'
      hsource htarget hle hshared huniq
    subst source
    subst target
    intro Q Q' k γ γ' u u' hread
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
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
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case deadShrBorrow =>
    intro Λ source target α β τ τ' inner
      hsource htarget hle hshared huniq
    subst source
    subst target
    intro Q Q' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue hpath hinner =>
        injection hvalue with hα hτ hoption
        subst_vars
        cases hread' with
        | var hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue' hpath' hinner' =>
            injection hvalue' with hα' hτ' hoption'
            injection hoption' with hinnerEq
            subst_vars
            exact huniq
              (Read.deadShrBorrow rfl rfl hinner)
              (Read.deadShrBorrow rfl rfl hinner')
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case mutLoan =>
    intro Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead huniq
    subst source
    subst target
    intro Q Q' k γ γ' u u' hread
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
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
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case virtualMutLoan =>
    intro Λ source target inner inner' α₀ α β τ_f τ_v
      τs τs' hsource htarget hle hprefix hinner
      hseq hto hbase hforget ih _ huniq
    subst source
    subst target
    intro Q Q' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue hpath hinnerRead =>
        injection hvalue with hα₀ hα htargetInner hτf hτs
        subst_vars
        cases hread' with
        | var hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue' hpath' hinnerRead' =>
            injection hvalue' with hα₀' hα' htargetInner' hτf' hτs'
            subst_vars
            have huniqInner : inner.SharedLoanUnique := by
              intro R R' k δ δ' w w' h₀ h₁
              exact (List.cons.inj (huniq
                (Read.virtualMutLoan rfl rfl h₀)
                (Read.virtualMutLoan rfl rfl h₁))).2
            have heq := ih huniqInner hinnerRead hinnerRead'
            exact congrArg (fun R => BC.PathElem.loan :: R) heq
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case fakeMutLoan =>
    intro Λ source target inner inner' α β
      hsource htarget hle hinner ih huniq
    subst source
    subst target
    intro Q Q' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue hpath hinnerRead =>
        injection hvalue with hα htargetInner
        subst_vars
        cases hread' with
        | var hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue' hpath' hinnerRead' =>
            injection hvalue' with hα' htargetInner'
            subst_vars
            have huniqInner : inner.SharedLoanUnique := by
              intro R R' k δ δ' w w' h₀ h₁
              exact (List.cons.inj (huniq
                (Read.fakeMutLoan rfl rfl h₀)
                (Read.fakeMutLoan rfl rfl h₁))).2
            have heq := ih huniqInner hinnerRead hinnerRead'
            exact congrArg (fun R => BC.PathElem.loan :: R) heq
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case virtualMutLoanDeadLeft =>
    intro Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih huniq
    subst source
    have huniqInner : inner.SharedLoanUnique := by
      intro R R' k δ δ' w w' h₀ h₁
      exact (List.cons.inj (huniq
        (Read.virtualMutLoan rfl rfl h₀)
        (Read.virtualMutLoan rfl rfl h₁))).2
    have hprefixUnique : ∀ i, i ≤ (τ_f :: τs).length →
        (hiVl : i < vl.length) → vl[i].SharedLoanUnique := by
      intro i hi hiVl
      induction i with
      | zero =>
          rw [hfirst]
          exact huniqInner
      | succ i ihIndex =>
          have hi' : i ≤ (τ_f :: τs).length :=
            Nat.le_trans (Nat.le_succ i) hi
          have hlt : i < (τ_f :: τs).length :=
            Nat.lt_of_succ_le hi
          intro Q Q' ℓ β β' u u' hread hread'
          exact ih i hlt (ihIndex hi' (by omega))
            hread hread'
    have htargetUnique :
        vl[(τ_f :: τs).length].SharedLoanUnique :=
      hprefixUnique (τ_f :: τs).length (Nat.le_refl _) (by omega)
    rw [hlast] at htargetUnique
    intro Q Q' ℓ β β' u u' hread hread'
    exact htargetUnique hread hread'
  case fakeMutLoanDeadLeft =>
    intro Λ source target inner α hsource hdead hinner ih huniq
    subst source
    have huniqInner : inner.SharedLoanUnique := by
      intro R R' k δ δ' w w' h₀ h₁
      exact (List.cons.inj (huniq
        (Read.fakeMutLoan rfl rfl h₀)
        (Read.fakeMutLoan rfl rfl h₁))).2
    intro Q Q' ℓ β β' u u' hread hread'
    exact (ih huniqInner) hread hread'
  case shrLoan =>
    intro Λ source target inner inner' k α β
      hsource htarget hle hinner ih huniq
    subst source
    subst target
    intro Q Q' ℓ γ γ' u u' hread hread'
    have huniqInner : inner.SharedLoanUnique := by
      intro R R' j δ δ' w w' h₀ h₁
      exact (List.cons.inj (huniq
        (Read.shrLoan rfl rfl h₀)
        (Read.shrLoan rfl rfl h₁))).2
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | base hpath hvalue =>
        subst hpath
        injection hvalue with hℓ hγ hu
        subst_vars
        cases hread' with
        | var hvalue _ _ => simp at hvalue
        | base hpath' hvalue' =>
            subst hpath'
            rfl
        | shrLoan hwrap hpath' hinnerRead' =>
            injection hwrap with hk hβ htargetInner
            subst_vars
            rcases hinner.sharedLoanOriginOrFresh hinnerRead' with
              ⟨R, δ, w, hsourceRead, hbranches⟩ | hfresh
            · have heq := huniq
                (Read.base rfl rfl)
                (Read.shrLoan rfl rfl hsourceRead)
              simp at heq
            · exact (hfresh (Finset.mem_insert_self _ _)).elim
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | shrLoan hwrap hpath hinnerRead =>
        injection hwrap with hk hβ htargetInner
        subst_vars
        cases hread' with
        | var hvalue _ _ => simp at hvalue
        | base hpath' hvalue' =>
            subst hpath'
            injection hvalue' with hℓ hγ hu
            subst_vars
            rcases hinner.sharedLoanOriginOrFresh hinnerRead with
              ⟨R, δ, w, hsourceRead, hbranches⟩ | hfresh
            · have heq := huniq
                (Read.shrLoan rfl rfl hsourceRead)
                (Read.base rfl rfl)
              simp at heq
            · exact (hfresh (Finset.mem_insert_self _ _)).elim
        | shrLoan hwrap' hpath' hinnerRead' =>
            injection hwrap' with hk' hβ' htargetInner'
            subst_vars
            have heq := ih huniqInner hinnerRead hinnerRead'
            exact congrArg (fun R => BC.PathElem.loan :: R) heq
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case shrLoanDeadLeft =>
    intro Λ source target inner k α
      hsource hdead hinner ih huniq
    subst source
    have huniqInner : inner.SharedLoanUnique := by
      intro R R' j δ δ' w w' h₀ h₁
      exact (List.cons.inj (huniq
        (Read.shrLoan rfl rfl h₀)
        (Read.shrLoan rfl rfl h₁))).2
    intro Q Q' ℓ β β' u u' hread hread'
    exact (ih huniqInner) hread hread'
  case box =>
    intro Λ source target inner inner'
      hsource htarget hinner ih huniq
    subst source
    subst target
    intro Q Q' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | derefBox hvalue hpath hinnerRead =>
        injection hvalue with htargetInner
        subst_vars
        cases hread' with
        | var hvalue _ _ => simp at hvalue
        | derefBox hvalue' hpath' hinnerRead' =>
            injection hvalue' with htargetInner'
            subst_vars
            have huniqInner : inner.SharedLoanUnique := by
              intro R R' k δ δ' w w' h₀ h₁
              exact (List.cons.inj (huniq
                (Read.derefBox rfl rfl h₀)
                (Read.derefBox rfl rfl h₁))).2
            have heq := ih huniqInner hinnerRead hinnerRead'
            exact congrArg (fun R => BC.PathElem.deref :: R) heq
        | base hpath hvalue => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case tuple =>
    intro Λ source target vs vs' hsource htarget hlen
      hcomponents ih huniq
    subst source
    subst target
    intro Q Q' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | @fieldTuple _ _ componentI valuesI indexI
        _ pathI hvalue hlookup hpath hcomponentRead =>
        injection hvalue
        subst_vars
        obtain ⟨hi, hget⟩ :=
          List.getElem?_eq_some_iff.mp hlookup
        cases hread' with
        | var hvalue _ _ => simp at hvalue
        | fieldAdt hvalue' _ _ _ => simp at hvalue'
        | @fieldTuple _ _ componentJ valuesJ indexJ
            _ pathJ hvalue' hlookup' hpath' hcomponentRead' =>
            injection hvalue'
            subst_vars
            obtain ⟨hj, hget'⟩ :=
              List.getElem?_eq_some_iff.mp hlookup'
            rw [← hget'] at hcomponentRead'
            have hiSource : indexI < vs.length := by omega
            have hjSource : indexJ < vs.length := by omega
            have huniqComponent : vs[indexI].SharedLoanUnique := by
              intro R R' k δ δ' w w' h₀ h₁
              exact (List.cons.inj (huniq
                (Read.fieldTuple rfl
                  (List.getElem?_eq_getElem hiSource) rfl h₀)
                (Read.fieldTuple rfl
                  (List.getElem?_eq_getElem hiSource) rfl h₁))).2
            by_cases hij : indexI = indexJ
            · subst indexJ
              have htargetEq :=
                Option.some.inj (hlookup.symm.trans hlookup')
              subst_vars
              have heq :=
                ih indexI hiSource huniqComponent
                  hcomponentRead hcomponentRead'
              exact congrArg
                (fun R => BC.PathElem.field indexI :: R) heq
            · by_cases hijOrder : indexI < indexJ
              · rcases (hcomponents indexJ hjSource).sharedLoanOriginOrFresh
                    hcomponentRead' with
                  ⟨R₂, δ₂, w₂, hsource₂, hbranches₂⟩ |
                    hfresh₂
                · rcases (hcomponents indexI hiSource).sharedLoanOriginOrFresh
                      hcomponentRead with
                    ⟨R₁, δ₁, w₁, hsource₁, hbranches₁⟩ |
                      hfresh₁
                  · have heq := huniq
                      (Read.fieldTuple rfl
                        (List.getElem?_eq_getElem hiSource)
                        rfl hsource₁)
                      (Read.fieldTuple rfl
                        (List.getElem?_eq_getElem hjSource)
                        rfl hsource₂)
                    injection heq with hhead
                    injection hhead with heqIndex
                    exact (hij heqIndex.symm).elim
                  · exact (hfresh₁
                      (Finset.mem_union_left _
                        (Finset.mem_union_right _
                          (loanSet_subset_tuple_of_mem
                            (getElem_mem_withoutIndex vs indexJ indexI
                              hjSource hiSource (fun h => hij h.symm))
                            hsource₂.sharedLoan_mem_loanSet)))).elim
                · have hmemTake :
                      valuesJ[indexI] ∈ valuesJ.take indexJ := by
                    have hiTake :
                        indexI < (valuesJ.take indexJ).length := by
                      simp
                      omega
                    have heq :
                        (valuesJ.take indexJ)[indexI] =
                          valuesJ[indexI] := by
                      simp
                    rw [← heq]
                    exact List.getElem_mem hiTake
                  exact (hfresh₂
                    (Finset.mem_union_right _
                      (loanSet_subset_tuple_of_mem hmemTake
                        hcomponentRead.sharedLoan_mem_loanSet))).elim
              · have hji : indexJ < indexI := by omega
                rcases (hcomponents indexI hiSource).sharedLoanOriginOrFresh
                    hcomponentRead with
                  ⟨R₁, δ₁, w₁, hsource₁, hbranches₁⟩ |
                    hfresh₁
                · rcases (hcomponents indexJ hjSource).sharedLoanOriginOrFresh
                      hcomponentRead' with
                    ⟨R₂, δ₂, w₂, hsource₂, hbranches₂⟩ |
                      hfresh₂
                  · have heq := huniq
                      (Read.fieldTuple rfl
                        (List.getElem?_eq_getElem hiSource)
                        rfl hsource₁)
                      (Read.fieldTuple rfl
                        (List.getElem?_eq_getElem hjSource)
                        rfl hsource₂)
                    injection heq with hhead
                    injection hhead with heqIndex
                    exact (hij heqIndex.symm).elim
                  · exact (hfresh₂
                      (Finset.mem_union_left _
                        (Finset.mem_union_right _
                          (loanSet_subset_tuple_of_mem
                            (getElem_mem_withoutIndex vs indexI indexJ
                              hiSource hjSource hij)
                            hsource₁.sharedLoan_mem_loanSet)))).elim
                · have hmemTake :
                      valuesJ[indexJ] ∈ valuesJ.take indexI := by
                    have hiTake :
                        indexJ < (valuesJ.take indexI).length := by
                      simp
                      omega
                    have heq :
                        (valuesJ.take indexI)[indexJ] =
                          valuesJ[indexJ] := by
                      simp
                    rw [← heq]
                    exact List.getElem_mem hiTake
                  exact (hfresh₁
                    (Finset.mem_union_right _
                      (loanSet_subset_tuple_of_mem hmemTake
                        hcomponentRead'.sharedLoan_mem_loanSet))).elim
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | fieldAdt hv _ _ _ => simp at hv
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case adt =>
    intro Λ source target T n? cons cons' βs βs' τs' τs'' vs vs'
      hsource htarget hbcsub hlen hcomponents hfieldTypes
      hconsSome ih huniq
    subst source
    subst target
    intro Q Q' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | @fieldAdt _ _ componentI TI nI? consI αsI τsI valuesI indexI
        _ pathI hvalue hlookup hpath hcomponentRead =>
        injection hvalue
        subst_vars
        obtain ⟨hi, hget⟩ :=
          List.getElem?_eq_some_iff.mp hlookup
        cases hread' with
        | var hvalue _ _ => simp at hvalue
        | fieldTuple hvalue' _ _ _ => simp at hvalue'
        | @fieldAdt _ _ componentJ TJ nJ? consJ αsJ τsJ valuesJ indexJ
            _ pathJ hvalue' hlookup' hpath' hcomponentRead' =>
            injection hvalue'
            subst_vars
            obtain ⟨hj, hget'⟩ :=
              List.getElem?_eq_some_iff.mp hlookup'
            rw [← hget'] at hcomponentRead'
            have hiSource : indexI < vs.length := by omega
            have hjSource : indexJ < vs.length := by omega
            have huniqComponent : vs[indexI].SharedLoanUnique := by
              intro R R' k δ δ' w w' h₀ h₁
              exact (List.cons.inj (huniq
                (Read.fieldAdt rfl
                  (List.getElem?_eq_getElem hiSource) rfl h₀)
                (Read.fieldAdt rfl
                  (List.getElem?_eq_getElem hiSource) rfl h₁))).2
            by_cases hij : indexI = indexJ
            · subst indexJ
              have htargetEq :=
                Option.some.inj (hlookup.symm.trans hlookup')
              subst_vars
              have heq :=
                ih indexI hiSource huniqComponent
                  hcomponentRead hcomponentRead'
              exact congrArg
                (fun R => BC.PathElem.field indexI :: R) heq
            · by_cases hijOrder : indexI < indexJ
              · rcases (hcomponents indexJ hjSource).sharedLoanOriginOrFresh
                    hcomponentRead' with
                  ⟨R₂, δ₂, w₂, hsource₂, hbranches₂⟩ |
                    hfresh₂
                · rcases (hcomponents indexI hiSource).sharedLoanOriginOrFresh
                      hcomponentRead with
                    ⟨R₁, δ₁, w₁, hsource₁, hbranches₁⟩ |
                      hfresh₁
                  · have heq := huniq
                      (Read.fieldAdt rfl
                        (List.getElem?_eq_getElem hiSource)
                        rfl hsource₁)
                      (Read.fieldAdt rfl
                        (List.getElem?_eq_getElem hjSource)
                        rfl hsource₂)
                    injection heq with hhead
                    injection hhead with heqIndex
                    exact (hij heqIndex.symm).elim
                  · exact (hfresh₁
                      (Finset.mem_union_left _
                        (Finset.mem_union_right _
                          (loanSet_subset_tuple_of_mem
                            (getElem_mem_withoutIndex vs indexJ indexI
                              hjSource hiSource (fun h => hij h.symm))
                            hsource₂.sharedLoan_mem_loanSet)))).elim
                · have hmemTake :
                      valuesJ[indexI] ∈ valuesJ.take indexJ := by
                    have hiTake :
                        indexI < (valuesJ.take indexJ).length := by
                      simp
                      omega
                    have heq :
                        (valuesJ.take indexJ)[indexI] =
                          valuesJ[indexI] := by
                      simp
                    rw [← heq]
                    exact List.getElem_mem hiTake
                  exact (hfresh₂
                    (Finset.mem_union_right _
                      (loanSet_subset_tuple_of_mem hmemTake
                        hcomponentRead.sharedLoan_mem_loanSet))).elim
              · have hji : indexJ < indexI := by omega
                rcases (hcomponents indexI hiSource).sharedLoanOriginOrFresh
                    hcomponentRead with
                  ⟨R₁, δ₁, w₁, hsource₁, hbranches₁⟩ |
                    hfresh₁
                · rcases (hcomponents indexJ hjSource).sharedLoanOriginOrFresh
                      hcomponentRead' with
                    ⟨R₂, δ₂, w₂, hsource₂, hbranches₂⟩ |
                      hfresh₂
                  · have heq := huniq
                      (Read.fieldAdt rfl
                        (List.getElem?_eq_getElem hiSource)
                        rfl hsource₁)
                      (Read.fieldAdt rfl
                        (List.getElem?_eq_getElem hjSource)
                        rfl hsource₂)
                    injection heq with hhead
                    injection hhead with heqIndex
                    exact (hij heqIndex.symm).elim
                  · exact (hfresh₂
                      (Finset.mem_union_left _
                        (Finset.mem_union_right _
                          (loanSet_subset_tuple_of_mem
                            (getElem_mem_withoutIndex vs indexI indexJ
                              hiSource hjSource hij)
                            hsource₁.sharedLoan_mem_loanSet)))).elim
                · have hmemTake :
                      valuesJ[indexJ] ∈ valuesJ.take indexI := by
                    have hiTake :
                        indexJ < (valuesJ.take indexI).length := by
                      simp
                      omega
                    have heq :
                        (valuesJ.take indexI)[indexJ] =
                          valuesJ[indexJ] := by
                      simp
                    rw [← heq]
                    exact List.getElem_mem hiTake
                  exact (hfresh₁
                    (Finset.mem_union_right _
                      (loanSet_subset_tuple_of_mem hmemTake
                        hcomponentRead'.sharedLoan_mem_loanSet))).elim
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | fieldTuple hv _ _ _ => simp at hv
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case bot =>
    intro Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih _ huniq
    subst source
    subst target
    intro Q Q' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | bot hvalue hpath hinnerRead =>
        injection hvalue with hoption hτ
        injection hoption with htargetInner
        subst_vars
        cases hread' with
        | var hvalue _ _ => simp at hvalue
        | bot hvalue' hpath' hinnerRead' =>
            injection hvalue' with hoption' hτ'
            injection hoption' with htargetInner'
            subst_vars
            have heq := (ih huniq) hinnerRead hinnerRead'
            exact congrArg (fun R => BC.PathElem.bot :: R) heq
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case botBotEmpty =>
    intro Λ source target τ τ'
      hsource htarget hcompat huniq
    subst source
    subst target
    intro Q Q' ℓ γ γ' u u' hread
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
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
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case botBotValue =>
    intro Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih _ huniq
    subst source
    subst target
    have huniqInner : inner.SharedLoanUnique := by
      intro R R' k δ δ' w w' h₀ h₁
      exact (List.cons.inj (huniq
        (Read.bot rfl rfl h₀)
        (Read.bot rfl rfl h₁))).2
    intro Q Q' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | bot hvalue hpath hinnerRead =>
        injection hvalue with hoption hτ
        injection hoption with htargetInner
        subst_vars
        cases hread' with
        | var hvalue _ _ => simp at hvalue
        | bot hvalue' hpath' hinnerRead' =>
            injection hvalue' with hoption' hτ'
            injection hoption' with htargetInner'
            subst_vars
            have heq := (ih huniqInner) hinnerRead hinnerRead'
            exact congrArg (fun R => BC.PathElem.bot :: R) heq
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case mutBorrowDeadRight =>
    intro Λ source target α τ_p τ_c
      htarget hdead hforget hcompat htype _ huniq
    subst target
    intro Q Q' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue hpath hinnerRead =>
        injection hvalue with hα hτp hτc hoption
        injection hoption with hsource
        subst_vars
        cases hread' with
        | var hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue' hpath' hinnerRead' =>
            injection hvalue' with hα' hτp' hτc' hoption'
            injection hoption' with hsource'
            subst_vars
            have heq := huniq hinnerRead hinnerRead'
            exact congrArg (fun R => BC.PathElem.bot :: R) heq
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case shrBorrowDeadRight =>
    intro Λ source target α τ
      htarget hdead hforget htype _ huniq
    subst target
    intro Q Q' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue hpath hinnerRead =>
        injection hvalue with hα hτ hoption
        injection hoption with hsource
        subst_vars
        cases hread' with
        | var hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue' hpath' hinnerRead' =>
            injection hvalue' with hα' hτ' hoption'
            injection hoption' with hsource'
            subst_vars
            have heq := huniq hinnerRead hinnerRead'
            exact congrArg (fun R => BC.PathElem.bot :: R) heq
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case virtualMutLoanRight =>
    intro Λ source target inner inner' α τ_f τ_v τs
      hsource htarget hlive hinner hforget hto hbase hseq ih _
      huniq
    subst source
    subst target
    intro Q Q' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue hpath hinnerRead =>
        injection hvalue with hα₀ hα htargetInner hτf hτs
        subst_vars
        cases hread' with
        | var hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue' hpath' hinnerRead' =>
            injection hvalue' with hα₀' hα' htargetInner' hτf' hτs'
            subst_vars
            have heq := (ih huniq) hinnerRead hinnerRead'
            exact congrArg (fun R => BC.PathElem.loan :: R) heq
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case fakeMutLoanRight =>
    intro Λ source target inner inner' α
      hsource htarget hinner ih huniq
    subst source
    subst target
    intro Q Q' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue hpath hinnerRead =>
        injection hvalue with hα htargetInner
        subst_vars
        cases hread' with
        | var hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue' hpath' hinnerRead' =>
            injection hvalue' with hα' htargetInner'
            subst_vars
            have heq := (ih huniq) hinnerRead hinnerRead'
            exact congrArg (fun R => BC.PathElem.loan :: R) heq
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case shrLoanRight =>
    intro Λ source target inner inner' k α
      hsource htarget hfreshRoot hfreshSource hinner ih huniq
    subst source
    subst target
    intro Q Q' ℓ γ γ' u u' hread hread'
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | base hpath hvalue =>
        subst hpath
        injection hvalue with hℓ hγ hu
        subst_vars
        cases hread' with
        | var hvalue _ _ => simp at hvalue
        | base hpath' hvalue' =>
            subst hpath'
            rfl
        | shrLoan hwrap hpath' hinnerRead' =>
            injection hwrap with hk hα htargetInner
            subst_vars
            rcases hinner.sharedLoanOriginOrFresh hinnerRead' with
              ⟨R, δ, w, hsourceRead, hbranches⟩ | hfresh
            · exact (hfreshSource
                hsourceRead.sharedLoan_mem_loanSet).elim
            · exact (hfresh (Finset.mem_insert_self _ _)).elim
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | shrLoan hwrap hpath hinnerRead =>
        injection hwrap with hk hα htargetInner
        subst_vars
        cases hread' with
        | var hvalue _ _ => simp at hvalue
        | base hpath' hvalue' =>
            subst hpath'
            injection hvalue' with hℓ hγ hu
            subst_vars
            rcases hinner.sharedLoanOriginOrFresh hinnerRead with
              ⟨R, δ, w, hsourceRead, hbranches⟩ | hfresh
            · exact (hfreshSource
                hsourceRead.sharedLoan_mem_loanSet).elim
            · exact (hfresh (Finset.mem_insert_self _ _)).elim
        | shrLoan hwrap' hpath' hinnerRead' =>
            injection hwrap' with hk' hα' htargetInner'
            subst_vars
            have heq := (ih huniq) hinnerRead hinnerRead'
            exact congrArg (fun R => BC.PathElem.loan :: R) heq
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | fieldTuple hvalue _ _ _ => simp at hvalue
        | fieldAdt hvalue _ _ _ => simp at hvalue
        | cyclicMutBorrow hvalue _ _ => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | fieldTuple hvalue _ _ _ => simp at hvalue
    | fieldAdt hvalue _ _ _ => simp at hvalue
    | cyclicMutBorrow hvalue _ _ => simp at hvalue
  case cyclicMutBorrow =>
    intro Λ source target ℓ α β τ_p τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc huniq
    subst source
    subst target
    intro Q Q' k γ γ' u u' hread hread'
    /- The retained value is unchanged by `Subtype-CyclicMutableBorrow`, so the
       inner uniqueness comes from the source itself, not from an induction
       hypothesis.  It is established before the inversions below so that the
       substitutions they perform rewrite it along with everything else. -/
    have huniqInner : v_c.SharedLoanUnique := by
      intro R R' j δ δ' w w' h₀ h₁
      exact (List.cons.inj (huniq
        (Read.cyclicMutBorrow rfl rfl h₀)
        (Read.cyclicMutBorrow rfl rfl h₁))).2
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | cyclicMutBorrow hvalue hQ hinner =>
        injection hvalue with hℓ hβ hτp hτc hcurTarget
        subst_vars
        cases hread' with
        | var hvalue _ _ => simp at hvalue
        | cyclicMutBorrow hvalue' hQ' hinner' =>
            injection hvalue' with hℓ' hβ' hτp' hτc' hcurTarget'
            subst_vars
            have heq := huniqInner hinner hinner'
            exact congrArg (fun R => BC.PathElem.cycle :: R) heq
        | base hpath hvalue => simp at hvalue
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
    | base hpath hvalue => simp at hvalue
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
  case cyclicMutLoan =>
    intro Λ source target vis vis' ℓ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead huniq
    subst source
    subst target
    intro Q Q' k γ γ' u u' hread hread'
    cases hread with
    | var hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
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
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial

end BorrowCheck.LLBCA
