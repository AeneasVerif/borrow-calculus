import BorrowCheck.LLBCA.Proofs.RetargetComplete
import BorrowCheck.LLBCA.Proofs.Path

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

inductive SubtypeSteps (Γ : LftCtx) : Value → Value → Prop where
  | refl {v : Value} : SubtypeSteps Γ v v
  | step {Λ : Finset LoanId} {v v' : Value} :
      Subtype Γ Λ v v' → SubtypeSteps Γ v v'
  | trans {v₀ v₁ v₂ : Value} :
      SubtypeSteps Γ v₀ v₁ →
      SubtypeSteps Γ v₁ v₂ →
      SubtypeSteps Γ v₀ v₂

structure Value.MutLoanTargets
    (Γ : LftCtx) (source target : Value) : Prop where
  read : ∀ {Q : BC.PathElems} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value},
    Read source Q (.mutLoan ℓ α₀ α τ_f τs) →
    ∃ (Q' : BC.PathElems) (β : Lifetime)
      (τs' : List BC.Value),
      Read target Q' (.mutLoan ℓ α₀ β τ_f τs') ∧
      PathElems.branches Q' = PathElems.branches Q ∧
      BC.LftLe Γ (some α) (some β) ∧
      BC.Subtype Γ (latestFuture τ_f τs)
        (latestFuture τ_f τs')

private theorem Value.MutLoanTargets.refl
    {Γ : LftCtx} {v : Value} :
    v.MutLoanTargets Γ v := by
  constructor
  intro Q ℓ α₀ α τ_f τs hread
  exact ⟨Q, α, τs, hread, rfl, .refl rfl, .refl rfl⟩

private theorem Value.MutLoanTargets.trans
    {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (h₀₁ : v₀.MutLoanTargets Γ v₁)
    (h₁₂ : v₁.MutLoanTargets Γ v₂) :
    v₀.MutLoanTargets Γ v₂ := by
  constructor
  intro Q ℓ α₀ α τ_f τs hread
  obtain ⟨Q₁, β, τs₁, hread₁, hbranches₀₁, hαβ, hτ₀₁⟩ :=
    h₀₁.read hread
  obtain ⟨Q₂, γ, τs₂, hread₂, hbranches₁₂, hβγ, hτ₁₂⟩ :=
    h₁₂.read hread₁
  exact ⟨Q₂, γ, τs₂, hread₂,
    hbranches₁₂.trans hbranches₀₁,
    .trans hαβ hβγ, BC.Subtype.trans hτ₀₁ hτ₁₂⟩

private theorem Value.MutLoanTargets.chain
    {Γ : LftCtx} {vl : List Value} {n : Nat}
    {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.MutLoanTargets Γ
        (vl[i]?.getD default)
        (vl[i + 1]?.getD default)) :
    source.MutLoanTargets Γ target := by
  constructor
  intro Q ℓ α₀ α τ_f τs hread
  have hstart : vl[0]?.getD default = source := by
    simp [hfirst]
  have hend : vl[n]?.getD default = target := by
    simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      ∃ (Q' : BC.PathElems) (β : Lifetime)
        (τs' : List BC.Value),
        Read (vl[i]?.getD default) Q'
          (.mutLoan ℓ α₀ β τ_f τs') ∧
        PathElems.branches Q' = PathElems.branches Q ∧
        BC.LftLe Γ (some α) (some β) ∧
        BC.Subtype Γ (latestFuture τ_f τs)
          (latestFuture τ_f τs') := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact ⟨Q, α, τs, hread, rfl, .refl rfl, .refl rfl⟩
    | succ i ih =>
        have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        obtain ⟨Qᵢ, β, τsᵢ, hreadᵢ,
            hbranchesᵢ, hαβ, hsubᵢ⟩ := ih hi'
        obtain ⟨Q', γ, τs', hread',
            hbranches', hβγ, hsub'⟩ :=
          (hsteps i hlt).read hreadᵢ
        exact ⟨Q', γ, τs', hread',
          hbranches'.trans hbranchesᵢ,
          .trans hαβ hβγ, BC.Subtype.trans hsubᵢ hsub'⟩
  obtain ⟨Q', β, τs', hread', hbranches, hαβ, hsub'⟩ :=
    hprefix n (Nat.le_refl n)
  rw [hend] at hread'
  exact ⟨Q', β, τs', hread',
    hbranches, hαβ, hsub'⟩

theorem Subtype.mutLoanTargets
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Λ v v') :
    v.MutLoanTargets Γ v' := by
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ source target _ =>
      source.MutLoanTargets Γ target)
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intro Λ source target heq
    subst target
    exact Value.MutLoanTargets.refl
  case transRule =>
    intro Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
    exact ih₀₁.trans ih₁₂
  case mutBorrow =>
    intro Λ source target ℓ α₀ α β τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih
    subst source
    subst target
    constructor
    intro Q k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, τs', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.deref :: Q', δ, τs',
              Read.derefMutBorrow rfl rfl hread',
              hbranches, hγδ, hsub'⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case deadMutBorrow =>
    intro Λ source target α β τ_p τ'_p τ_c τ'_c inner
      hsource htarget hle hp hc
    subst source
    subst target
    constructor
    intro Q ℓ α₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            cases inner with
            | none => simp [Value.childAt] at hchild
            | some inner =>
                simp only [Value.childAt,
                  Option.some.injEq] at hchild
                subst child
                exact ⟨.bot :: Q, γ, τs,
                  Read.deadMutBorrow rfl rfl hread,
                  rfl, .refl rfl, .refl rfl⟩
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case shrBorrow =>
    intro Λ source target ℓ P α₀ τ₀ α β τ τ'
      hsource htarget hle hshared
    subst source
    subst target
    constructor
    intro Q k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case deadShrBorrow =>
    intro Λ source target α β τ τ' inner
      hsource htarget hle hshared
    subst source
    subst target
    constructor
    intro Q ℓ α₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            cases inner with
            | none => simp [Value.childAt] at hchild
            | some inner =>
                simp only [Value.childAt,
                  Option.some.injEq] at hchild
                subst child
                exact ⟨.bot :: Q, γ, τs,
                  Read.deadShrBorrow rfl rfl hread,
                  rfl, .refl rfl, .refl rfl⟩
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case mutLoan =>
    intro Λ source target ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq
    subst source
    subst target
    constructor
    intro Q k γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hℓ hα₀ hα hτ_f hτs
        subst_vars
        exact ⟨[], β, τs', Read.base rfl rfl, rfl, hle,
          subtypeSequence.prefixLatest hprefix hseq⟩
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case virtualMutLoan =>
    intro Λ source target inner inner' α₀ α β τ_f τ_v
      τs τs' hsource htarget hle hprefix hinner
      hseq hto hbase hforget ih _
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, σs', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.loan :: Q', δ, σs',
              Read.virtualMutLoan rfl rfl hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case fakeMutLoan =>
    intro Λ source target inner inner' α β
      hsource htarget hle hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, τs', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.loan :: Q', δ, τs',
              Read.fakeMutLoan rfl rfl hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case virtualMutLoanDeadLeft =>
    intro Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih
    subst source
    constructor
    intro Q ℓ γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            have hchain : inner.MutLoanTargets Γ target :=
              Value.MutLoanTargets.chain hfirst hlast ih
            obtain ⟨Q', δ, σs', hread',
                hbranches, hγδ, hsub'⟩ :=
              hchain.read hread
            exact ⟨Q', δ, σs', hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case fakeMutLoanDeadLeft =>
    intro Λ source target inner α hsource hdead hinner ih
    subst source
    constructor
    intro Q ℓ γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, τs', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨Q', δ, τs', hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case shrLoan =>
    intro Λ source target inner inner' ℓ α β
      hsource htarget hle hinner ih
    subst source
    subst target
    constructor
    intro Q k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, τs', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.loan :: Q', δ, τs',
              Read.shrLoan rfl rfl hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case shrLoanDeadLeft =>
    intro Λ source target inner ℓ α
      hsource hdead hinner ih
    subst source
    constructor
    intro Q k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, τs', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨Q', δ, τs', hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case box =>
    intro Λ source target inner inner'
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', β, τs', hread',
                hbranches, hαβ, hsub'⟩ :=
              ih.read hread
            exact ⟨.deref :: Q', β, τs',
              Read.derefBox rfl rfl hread',
              hbranches, hαβ, hsub'⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case pair =>
    intro Λ source target v₁ v₂ v'₁ v'₂
      hsource htarget hleft hright ihleft ihrigh
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', β, τs', hread',
                hbranches, hαβ, hsub'⟩ :=
              ihleft.read hread
            exact ⟨.fst :: Q', β, τs',
              Read.fieldFst rfl rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
        | snd =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', β, τs', hread',
                hbranches, hαβ, hsub'⟩ :=
              ihrigh.read hread
            exact ⟨.snd :: Q', β, τs',
              Read.fieldSnd rfl rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
  case bot =>
    intro Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih _
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α τ_f τs hread
    obtain ⟨Q', β, τs', hread', hbranches, hαβ, hsub'⟩ :=
      ih.read hread
    exact ⟨.bot :: Q', β, τs',
      Read.bot rfl rfl hread', hbranches, hαβ, hsub'⟩
  case botBotEmpty =>
    intro Λ source target τ τ'
      hsource htarget hcompat
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case botBotValue =>
    intro Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih _
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', β, τs', hread',
                hbranches, hαβ, hsub'⟩ :=
              ih.read hread
            exact ⟨.bot :: Q', β, τs',
              Read.bot rfl rfl hread',
              hbranches, hαβ, hsub'⟩
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case mutBorrowDeadRight =>
    intro Λ source target α τ_p τ_c
      htarget hdead hforget hcompat htype _
    subst target
    constructor
    intro Q ℓ α₀ γ τ_f τs hread
    exact ⟨.bot :: Q, γ, τs,
      Read.deadMutBorrow rfl rfl hread,
      rfl, .refl rfl, .refl rfl⟩
  case shrBorrowDeadRight =>
    intro Λ source target α τ
      htarget hdead hforget htype _
    subst target
    constructor
    intro Q ℓ α₀ γ τ_f τs hread
    exact ⟨.bot :: Q, γ, τs,
      Read.deadShrBorrow rfl rfl hread,
      rfl, .refl rfl, .refl rfl⟩
  case virtualMutLoanRight =>
    intro Λ source target inner inner' α τ_f τ_v τs
      hsource htarget hlive hinner hforget hto hbase hseq ih _
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ γ σ_f σs hread
    obtain ⟨Q', δ, σs', hread',
        hbranches, hγδ, hsub'⟩ :=
      ih.read hread
    exact ⟨.loan :: Q', δ, σs',
      Read.virtualMutLoan rfl rfl hread',
      hbranches, hγδ, hsub'⟩
  case fakeMutLoanRight =>
    intro Λ source target inner inner' α
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ γ τ_f τs hread
    obtain ⟨Q', δ, τs', hread',
        hbranches, hγδ, hsub'⟩ :=
      ih.read hread
    exact ⟨.loan :: Q', δ, τs',
      Read.fakeMutLoan rfl rfl hread',
      hbranches, hγδ, hsub'⟩
  case shrLoanRight =>
    intro Λ source target inner inner' ℓ α
      hsource htarget hfresh hfreshSource hinner ih
    subst source
    subst target
    constructor
    intro Q k γ₀ γ τ_f τs hread
    obtain ⟨Q', δ, τs', hread',
        hbranches, hγδ, hsub'⟩ :=
      ih.read hread
    exact ⟨.loan :: Q', δ, τs',
      Read.shrLoan rfl rfl hread',
      hbranches, hγδ, hsub'⟩
  case lit => intros; trivial
  case pair => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial

theorem Subtype.mutLoanTarget
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : Read v Q (.mutLoan ℓ α₀ α τ_f τs)) :
    ∃ (Q' : BC.PathElems) (β : Lifetime)
      (τs' : List BC.Value),
      Read v' Q' (.mutLoan ℓ α₀ β τ_f τs') ∧
      PathElems.branches Q' = PathElems.branches Q ∧
      BC.LftLe Γ (some α) (some β) ∧
      BC.Subtype Γ (latestFuture τ_f τs)
        (latestFuture τ_f τs') :=
  hsub.mutLoanTargets.read hread

structure Value.MutLoanOrigins
    (Γ : LftCtx) (source target : Value) : Prop where
  read : ∀ {Q : BC.PathElems} {ℓ : LoanId}
    {α₀ β : Lifetime} {τ_f : BC.Value}
    {τs' : List BC.Value},
    Read target Q (.mutLoan ℓ α₀ β τ_f τs') →
    ∃ (Q₀ : BC.PathElems) (α : Lifetime)
      (τs : List BC.Value),
      Read source Q₀ (.mutLoan ℓ α₀ α τ_f τs) ∧
      PathElems.branches Q₀ = PathElems.branches Q ∧
      BC.LftLe Γ (some α) (some β) ∧
      BC.Subtype Γ (latestFuture τ_f τs)
        (latestFuture τ_f τs')

private theorem Value.MutLoanOrigins.refl
    {Γ : LftCtx} {v : Value} :
    v.MutLoanOrigins Γ v := by
  constructor
  intro Q ℓ α₀ α τ_f τs hread
  exact ⟨Q, α, τs, hread, rfl, .refl rfl, .refl rfl⟩

private theorem Value.MutLoanOrigins.trans
    {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (h₀₁ : v₀.MutLoanOrigins Γ v₁)
    (h₁₂ : v₁.MutLoanOrigins Γ v₂) :
    v₀.MutLoanOrigins Γ v₂ := by
  constructor
  intro Q₂ ℓ α₀ γ τ_f τs₂ hread₂
  obtain ⟨Q₁, β, τs₁, hread₁, hbranches₁₂, hβγ, hτ₁₂⟩ :=
    h₁₂.read hread₂
  obtain ⟨Q₀, α, τs₀, hread₀, hbranches₀₁, hαβ, hτ₀₁⟩ :=
    h₀₁.read hread₁
  exact ⟨Q₀, α, τs₀, hread₀, hbranches₀₁.trans hbranches₁₂,
    .trans hαβ hβγ, BC.Subtype.trans hτ₀₁ hτ₁₂⟩

private theorem Value.MutLoanOrigins.chain
    {Γ : LftCtx} {vl : List Value} {n : Nat}
    {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.MutLoanOrigins Γ
        (vl[i]?.getD default)
        (vl[i + 1]?.getD default)) :
    source.MutLoanOrigins Γ target := by
  have hstart : vl[0]?.getD default = source := by
    simp [hfirst]
  have hend : vl[n]?.getD default = target := by
    simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      source.MutLoanOrigins Γ (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact Value.MutLoanOrigins.refl
    | succ i ih =>
        have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        exact Value.MutLoanOrigins.trans
          (ih hi') (hsteps i hlt)
  have hresult := hprefix n (Nat.le_refl n)
  rw [hend] at hresult
  exact hresult

theorem Subtype.mutLoanOrigins
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Λ v v') :
    v.MutLoanOrigins Γ v' := by
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ source target _ =>
      source.MutLoanOrigins Γ target)
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intro Λ source target heq
    subst target
    exact Value.MutLoanOrigins.refl
  case transRule =>
    intro Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
    exact ih₀₁.trans ih₁₂
  case mutBorrow =>
    intro Λ source target ℓ α₀ α β τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih
    subst source
    subst target
    constructor
    intro Q k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, δ, τs₀,
              Read.derefMutBorrow rfl rfl hread₀,
              hbranches, hδγ, hsub₀⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case deadMutBorrow =>
    intro Λ source target α β τ_p τ'_p τ_c τ'_c inner
      hsource htarget hle hp hc
    subst source
    subst target
    constructor
    intro Q ℓ α₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            cases inner with
            | none => simp [Value.childAt] at hchild
            | some inner =>
                simp only [Value.childAt,
                  Option.some.injEq] at hchild
                subst child
                exact ⟨.bot :: Q, γ, τs,
                  Read.deadMutBorrow rfl rfl hread,
                  rfl, .refl rfl, .refl rfl⟩
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case shrBorrow =>
    intro Λ source target ℓ P α₀ τ₀ α β τ τ'
      hsource htarget hle hshared
    subst source
    subst target
    constructor
    intro Q k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case deadShrBorrow =>
    intro Λ source target α β τ τ' inner
      hsource htarget hle hshared
    subst source
    subst target
    constructor
    intro Q ℓ α₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            cases inner with
            | none => simp [Value.childAt] at hchild
            | some inner =>
                simp only [Value.childAt,
                  Option.some.injEq] at hchild
                subst child
                exact ⟨.bot :: Q, γ, τs,
                  Read.deadShrBorrow rfl rfl hread,
                  rfl, .refl rfl, .refl rfl⟩
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case mutLoan =>
    intro Λ source target ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq
    subst source
    subst target
    constructor
    intro Q k γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hℓ hα₀ hβ hτ_f hτs
        subst_vars
        exact ⟨[], α, τs, Read.base rfl rfl, rfl, hle,
          subtypeSequence.prefixLatest hprefix hseq⟩
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case virtualMutLoan =>
    intro Λ source target inner inner' α₀ α β τ_f τ_v
      τs τs' hsource htarget hle hprefix hinner
      hseq hto hbase hforget ih _
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ, σs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ, σs₀,
              Read.virtualMutLoan rfl rfl hread₀,
              hbranches, hδγ, hsub₀⟩
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case fakeMutLoan =>
    intro Λ source target inner inner' α β
      hsource htarget hle hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ, τs₀,
              Read.fakeMutLoan rfl rfl hread₀,
              hbranches, hδγ, hsub₀⟩
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case virtualMutLoanDeadLeft =>
    intro Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih
    subst source
    constructor
    intro Q ℓ γ₀ γ σ_f σs hread
    have hchain : inner.MutLoanOrigins Γ target :=
      Value.MutLoanOrigins.chain hfirst hlast ih
    obtain ⟨Q₀, δ, σs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
      hchain.read hread
    exact ⟨.loan :: Q₀, δ, σs₀,
      Read.virtualMutLoan rfl rfl hread₀,
      hbranches, hδγ, hsub₀⟩
  case fakeMutLoanDeadLeft =>
    intro Λ source target inner α hsource hdead hinner ih
    subst source
    constructor
    intro Q ℓ γ₀ γ τ_f τs hread
    obtain ⟨Q₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
      ih.read hread
    exact ⟨.loan :: Q₀, δ, τs₀,
      Read.fakeMutLoan rfl rfl hread₀,
      hbranches, hδγ, hsub₀⟩
  case shrLoan =>
    intro Λ source target inner inner' ℓ α β
      hsource htarget hle hinner ih
    subst source
    subst target
    constructor
    intro Q k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ, τs₀,
              Read.shrLoan rfl rfl hread₀,
              hbranches, hδγ, hsub₀⟩
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case shrLoanDeadLeft =>
    intro Λ source target inner ℓ α
      hsource hdead hinner ih
    subst source
    constructor
    intro Q k γ₀ γ τ_f τs hread
    obtain ⟨Q₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
      ih.read hread
    exact ⟨.loan :: Q₀, δ, τs₀,
      Read.shrLoan rfl rfl hread₀,
      hbranches, hδγ, hsub₀⟩
  case box =>
    intro Λ source target inner inner'
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β, τs₀, hread₀, hbranches, hαβ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, β, τs₀,
              Read.derefBox rfl rfl hread₀,
              hbranches, hαβ, hsub₀⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case pair =>
    intro Λ source target v₁ v₂ v'₁ v'₂
      hsource htarget hleft hright ihleft ihrigh
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β, τs₀, hread₀, hbranches, hαβ, hsub₀⟩ :=
              ihleft.read hread
            exact ⟨.fst :: Q₀, β, τs₀,
              Read.fieldFst rfl rfl hread₀,
              by simp [hbranches], hαβ, hsub₀⟩
        | snd =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β, τs₀, hread₀, hbranches, hαβ, hsub₀⟩ :=
              ihrigh.read hread
            exact ⟨.snd :: Q₀, β, τs₀,
              Read.fieldSnd rfl rfl hread₀,
              by simp [hbranches], hαβ, hsub₀⟩
  case bot =>
    intro Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih _
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨Q₀, δ, τs₀, hread₀,
              hbranches, hδγ, hsub₀⟩
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case botBotEmpty =>
    intro Λ source target τ τ'
      hsource htarget hcompat
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case botBotValue =>
    intro Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih _
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β, τs₀, hread₀, hbranches, hαβ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.bot :: Q₀, β, τs₀,
              Read.bot rfl rfl hread₀, hbranches, hαβ, hsub₀⟩
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case mutBorrowDeadRight =>
    intro Λ source target α τ_p τ_c
      htarget hdead hforget hcompat htype _
    subst target
    constructor
    intro Q ℓ α₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            exact ⟨Q, γ, τs, hread, rfl, .refl rfl, .refl rfl⟩
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case shrBorrowDeadRight =>
    intro Λ source target α τ
      htarget hdead hforget htype _
    subst target
    constructor
    intro Q ℓ α₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            exact ⟨Q, γ, τs, hread, rfl, .refl rfl, .refl rfl⟩
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case virtualMutLoanRight =>
    intro Λ source target inner inner' α τ_f τ_v τs
      hsource htarget hlive hinner hforget hto hbase hseq ih _
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨Q₀, δ, τs₀, hread₀,
              hbranches, hδγ, hsub₀⟩
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case fakeMutLoanRight =>
    intro Λ source target inner inner' α
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨Q₀, δ, τs₀, hread₀,
              hbranches, hδγ, hsub₀⟩
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case shrLoanRight =>
    intro Λ source target inner inner' ℓ α
      hsource htarget hfresh hfreshSource hinner ih
    subst source
    subst target
    constructor
    intro Q k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨Q₀, δ, τs₀, hread₀,
              hbranches, hδγ, hsub₀⟩
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case lit => intros; trivial
  case pair => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial

theorem Subtype.mutLoanOrigin
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {α₀ β : Lifetime}
    {τ_f : BC.Value} {τs' : List BC.Value}
    (hread : Read v' Q (.mutLoan ℓ α₀ β τ_f τs')) :
    ∃ (Q₀ : BC.PathElems) (α : Lifetime)
      (τs : List BC.Value),
      Read v Q₀ (.mutLoan ℓ α₀ α τ_f τs) ∧
      PathElems.branches Q₀ = PathElems.branches Q ∧
      BC.LftLe Γ (some α) (some β) ∧
      BC.Subtype Γ (latestFuture τ_f τs)
        (latestFuture τ_f τs') :=
  hsub.mutLoanOrigins.read hread

structure Value.MutBorrowTargets
    (Γ : LftCtx) (source target : Value) : Prop where
  read : ∀ {Q : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v_c : Value},
    Read source Q (.mutBorrow ℓ α₀ α τ_p v_c) →
    ∃ (Q' : BC.PathElems) (β : Option Lifetime)
      (τ'_p : BC.Value) (v'_c : Value),
      Read target Q' (.mutBorrow ℓ α₀ β τ'_p v'_c) ∧
      PathElems.borrowTrace Q' = PathElems.borrowTrace Q ∧
      BC.LftGe Γ α β ∧ BC.Subtype Γ τ'_p τ_p ∧
      SubtypeSteps Γ v_c v'_c

private theorem Value.MutBorrowTargets.refl
    {Γ : LftCtx} {v : Value} :
    v.MutBorrowTargets Γ v := by
  constructor
  intro Q ℓ α₀ α τ_p v_c hread
  exact ⟨Q, α, τ_p, v_c, hread, rfl,
    .refl rfl, .refl rfl, .refl⟩

private theorem Value.MutBorrowTargets.trans
    {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (h₀₁ : v₀.MutBorrowTargets Γ v₁)
    (h₁₂ : v₁.MutBorrowTargets Γ v₂) :
    v₀.MutBorrowTargets Γ v₂ := by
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
    .trans hβγ hαβ, BC.Subtype.trans hτ₂ hτ₁,
    .trans hsteps₀₁ hsteps₁₂⟩

private theorem Value.MutBorrowTargets.chain
    {Γ : LftCtx} {vl : List Value} {n : Nat}
    {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.MutBorrowTargets Γ
        (vl[i]?.getD default)
        (vl[i + 1]?.getD default)) :
    source.MutBorrowTargets Γ target := by
  have hstart : vl[0]?.getD default = source := by
    simp [hfirst]
  have hend : vl[n]?.getD default = target := by
    simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      source.MutBorrowTargets Γ (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact Value.MutBorrowTargets.refl
    | succ i ih =>
        have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        exact Value.MutBorrowTargets.trans
          (ih hi') (hsteps i hlt)
  have hresult := hprefix n (Nat.le_refl n)
  rw [hend] at hresult
  exact hresult

theorem Subtype.mutBorrowTargets
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Λ v v') :
    v.MutBorrowTargets Γ v' := by
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ source target _ =>
      source.MutBorrowTargets Γ target)
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intro Λ source target heq
    subst target
    exact Value.MutBorrowTargets.refl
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
        exact ⟨[], β, τ'_p, v'_c, Read.base rfl rfl, rfl,
          hle, hp, .step hcur⟩
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case mutLoan =>
    intro Λ source target ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq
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
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case virtualMutLoanDeadLeft =>
    intro Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih
    subst source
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
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            have hchain : inner.MutBorrowTargets Γ target :=
              Value.MutBorrowTargets.chain hfirst hlast ih
            obtain ⟨Q', δ, τ', w', hread',
                hbranches, hγδ, hsub'⟩ :=
              hchain.read hread
            exact ⟨Q', δ, τ', w', hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case fakeMutLoanDeadLeft =>
    intro Λ source target inner α hsource hdead hinner ih
    subst source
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case shrLoanDeadLeft =>
    intro Λ source target inner ℓ α
      hsource hdead hinner ih
    subst source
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case pair =>
    intro Λ source target v₁ v₂ v'₁ v'₂
      hsource htarget hleft hright ihleft ihrigh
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
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
              ihleft.read hread
            exact ⟨.fst :: Q', β, τ', w',
              Read.fieldFst rfl rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
        | snd =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
              ihrigh.read hread
            exact ⟨.snd :: Q', β, τ', w',
              Read.fieldSnd rfl rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
  case bot =>
    intro Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih _
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α τ_p w hread
    obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
      ih.read hread
    exact ⟨.bot :: Q', β, τ', w',
      Read.bot rfl rfl hread', hbranches, hαβ, hsub'⟩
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
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case mutBorrowDeadRight =>
    intro Λ source target α τ_p τ_c
      htarget hdead hforget hcompat htype _
    subst target
    constructor
    intro Q ℓ α₀ γ σ_p w hread
    exact ⟨.bot :: Q, γ, σ_p, w,
      Read.deadMutBorrow rfl rfl hread,
      rfl, .refl rfl, .refl rfl, .refl⟩
  case shrBorrowDeadRight =>
    intro Λ source target α τ
      htarget hdead hforget htype _
    subst target
    constructor
    intro Q ℓ α₀ γ σ_p w hread
    exact ⟨.bot :: Q, γ, σ_p, w,
      Read.deadShrBorrow rfl rfl hread,
      rfl, .refl rfl, .refl rfl, .refl⟩
  case virtualMutLoanRight =>
    intro Λ source target inner inner' α τ_f τ_v τs
      hsource htarget hlive hinner hforget hto hbase hseq ih _
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ γ σ_p w hread
    obtain ⟨Q', δ, τ', w', hread', hbranches, hγδ, hsub'⟩ :=
      ih.read hread
    exact ⟨.loan :: Q', δ, τ', w',
      Read.virtualMutLoan rfl rfl hread',
      hbranches, hγδ, hsub'⟩
  case fakeMutLoanRight =>
    intro Λ source target inner inner' α
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ γ σ_p w hread
    obtain ⟨Q', δ, τ', w', hread', hbranches, hγδ, hsub'⟩ :=
      ih.read hread
    exact ⟨.loan :: Q', δ, τ', w',
      Read.fakeMutLoan rfl rfl hread',
      hbranches, hγδ, hsub'⟩
  case shrLoanRight =>
    intro Λ source target inner inner' ℓ α
      hsource htarget hfresh hfreshSource hinner ih
    subst source
    subst target
    constructor
    intro Q k γ₀ γ σ_p w hread
    obtain ⟨Q', δ, τ', w', hread', hbranches, hγδ, hsub'⟩ :=
      ih.read hread
    exact ⟨.loan :: Q', δ, τ', w',
      Read.shrLoan rfl rfl hread',
      hbranches, hγδ, hsub'⟩
  case lit => intros; trivial
  case pair => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial

theorem Subtype.mutBorrowTarget
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hread : Read v Q (.mutBorrow ℓ α₀ α τ_p v_c)) :
    ∃ (Q' : BC.PathElems) (β : Option Lifetime)
      (τ'_p : BC.Value) (v'_c : Value),
      Read v' Q' (.mutBorrow ℓ α₀ β τ'_p v'_c) ∧
      PathElems.borrowTrace Q' = PathElems.borrowTrace Q ∧
      BC.LftGe Γ α β ∧ BC.Subtype Γ τ'_p τ_p ∧
      SubtypeSteps Γ v_c v'_c :=
  hsub.mutBorrowTargets.read hread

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

private theorem Value.MutBorrowOrigins.refl {v : Value} :
    v.MutBorrowOrigins v := by
  constructor
  intro Q ℓ α₀ α τ_p v_c hread
  exact ⟨Q, α₀, α, τ_p, v_c, hread, rfl⟩

private theorem Value.MutBorrowOrigins.trans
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

private theorem Value.MutBorrowOrigins.chain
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

theorem Subtype.mutBorrowOrigins
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Λ v v') :
    v.MutBorrowOrigins v' := by
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ source target _ =>
      source.MutBorrowOrigins target)
    (motive_2 := fun _ _ _ _ => True)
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case mutLoan =>
    intro Λ source target ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq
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
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ₀, δ, ρ_p, u,
              Read.virtualMutLoan rfl rfl hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ₀, δ, ρ_p, u,
              Read.fakeMutLoan rfl rfl hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case virtualMutLoanDeadLeft =>
    intro Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih
    subst source
    constructor
    intro Q ℓ γ₀ γ σ_p w hread
    have hchain : inner.MutBorrowOrigins target :=
      Value.MutBorrowOrigins.chain hfirst hlast ih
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
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ₀, δ, ρ_p, u,
              Read.shrLoan rfl rfl hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case pair =>
    intro Λ source target v₁ v₂ v'₁ v'₂
      hsource htarget hleft hright ihleft ihrigh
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
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              ihleft.read hread
            exact ⟨.fst :: Q₀, β₀, β, σ_p, u,
              Read.fieldFst rfl rfl hread₀,
              by simp [hbranches]⟩
        | snd =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              ihrigh.read hread
            exact ⟨.snd :: Q₀, β₀, β, σ_p, u,
              Read.fieldSnd rfl rfl hread₀,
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
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.bot :: Q₀, β₀, β, σ_p, u,
              Read.bot rfl rfl hread₀, hbranches⟩
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            exact ⟨Q, α₀, γ, σ_p, w, hread, rfl⟩
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            exact ⟨Q, α₀, γ, σ_p, w, hread, rfl⟩
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, δ₀, δ, ρ_p, u,
              hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, δ₀, δ, ρ_p, u,
              hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, δ₀, δ, ρ_p, u,
              hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case lit => intros; trivial
  case pair => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial

theorem Subtype.mutBorrowOrigin
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Λ v v')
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

def Value.SharedLoanUnique (v : Value) : Prop :=
  ∀ {Q Q' : BC.PathElems} {ℓ : LoanId}
    {α α' : Option Lifetime} {v_inner v'_inner : Value},
    Read v Q (.shrLoan ℓ α v_inner) →
    Read v Q' (.shrLoan ℓ α' v'_inner) →
    Q' = Q

private theorem Value.SharedLoanOriginsOrFresh.refl
    {Λ : Finset LoanId} {v : Value} :
    v.SharedLoanOriginsOrFresh Λ v := by
  constructor
  intro Q ℓ α v_inner hread
  exact Or.inl ⟨Q, α, v_inner, hread, rfl⟩

private theorem Value.SharedLoanOriginsOrFresh.trans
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

private theorem Value.SharedLoanOriginsOrFresh.chain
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

theorem Subtype.sharedLoanOriginsOrFresh
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Λ v v') :
    v.SharedLoanOriginsOrFresh Λ v' := by
  apply Subtype.rec (t := hsub)
    (motive_1 := fun Λ source target _ =>
      source.SharedLoanOriginsOrFresh Λ target)
    (motive_2 := fun _ _ _ _ => True)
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case mutLoan =>
    intro Λ source target ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq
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
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case virtualMutLoanDeadLeft =>
    intro Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih
    subst source
    constructor
    intro Q ℓ γ w hread
    have hchain : inner.SharedLoanOriginsOrFresh Λ target :=
      Value.SharedLoanOriginsOrFresh.chain hfirst hlast ih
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case pair =>
    intro Λ source target v₁ v₂ v'₁ v'₂
      hsource htarget hleft hright ihleft ihrigh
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
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ihleft.read hread with
              ⟨Q₀, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.fst :: Q₀, β, u,
                Read.fieldFst rfl rfl hread₀,
                by simp [hbranches]⟩
            · exact Or.inr (fun hmem =>
                hfresh (Finset.mem_union_left _ hmem))
        | snd =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ihrigh.read hread with
              ⟨Q₀, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.snd :: Q₀, β, u,
                Read.fieldSnd rfl rfl hread₀,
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
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨Q₀, β, u, hread₀, hbranches⟩
            · exact Or.inr hfresh
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            exact Or.inl ⟨Q, β, w, hread, rfl⟩
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            exact Or.inl ⟨Q, β, w, hread, rfl⟩
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, γ, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨Q₀, γ, u, hread₀, hbranches⟩
            · exact Or.inr hfresh
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, γ, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨Q₀, γ, u, hread₀, hbranches⟩
            · exact Or.inr hfresh
        | bot => simp [Value.childAt] at hchild
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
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
        | fst => simp [Value.childAt] at hchild
        | snd => simp [Value.childAt] at hchild
  case lit => intros; trivial
  case pair => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial

theorem Subtype.sharedLoanOriginOrFresh
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId}
    {α : Option Lifetime} {v_inner : Value}
    (hread : Read v' Q (.shrLoan ℓ α v_inner)) :
    (∃ (Q₀ : BC.PathElems) (β : Option Lifetime) (w_inner : Value),
      Read v Q₀ (.shrLoan ℓ β w_inner) ∧
      PathElems.branches Q₀ = PathElems.branches Q) ∨
    ℓ ∉ Λ :=
  hsub.sharedLoanOriginsOrFresh.read hread

/-
ABANDONED SHARED-LOAN UNIQUENESS ATTEMPT

The proof below is retained temporarily while the replacement is developed
from `SharedLoanOriginsOrFresh`.

theorem Subtype.sharedLoanUniquenessTransport
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Λ v v') :
    v.SharedLoanUniquenessTransport Λ v' := by
  apply Subtype.rec (t := hsub)
    (motive_1 := fun Λ source target _ =>
      source.SharedLoanUniquenessTransport Λ target)
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intro Λ source target heq
    subst target
    exact ⟨fun huniq => huniq⟩
  case transRule =>
    intro Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
    exact ⟨fun huniq => ih₁₂.preserve (ih₀₁.preserve huniq)⟩
  case mutBorrow =>
    intro Λ source target ℓ α₀ α β τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih
    subst source
    subst target
    constructor
    intro huniq Q Q' k γ γ' u u' hread hread'
    cases hread with
    | derefMutBorrow _ hQ hinner =>
        cases hread' with
        | derefMutBorrow _ hQ' hinner' =>
            have huniqInner : v_c.SharedLoanUnique := by
              intro R R' j δ δ' w w' h₀ h₁
              exact (List.cons.inj (huniq
                (Read.derefMutBorrow rfl rfl h₀)
                (Read.derefMutBorrow rfl rfl h₁))).2
            have heq := ih.preserve huniqInner hinner hinner'
            rw [hQ, hQ', heq]
        | base hpath hvalue => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
  case bot =>
        intro Λ source target inner inner' τ
          hsource htarget hinner hforget hcompat ih _
        subst source
        subst target
        constructor
        intro huniq Q Q' ℓ γ γ' u u' hread hread'
        cases hread with
        | bot _ hQ hinnerRead =>
            cases hread' with
            | bot _ hQ' hinnerRead' =>
                have heq := ih.preserve huniq hinnerRead hinnerRead'
                rw [hQ, hQ', heq]
            | base hpath hvalue => simp at hvalue
            | derefBox hvalue _ _ => simp at hvalue
            | derefMutBorrow hvalue _ _ => simp at hvalue
            | deadMutBorrow hvalue _ _ => simp at hvalue
            | deadShrBorrow hvalue _ _ => simp at hvalue
            | virtualMutLoan hvalue _ _ => simp at hvalue
            | fakeMutLoan hvalue _ _ => simp at hvalue
            | shrLoan hvalue _ _ => simp at hvalue
            | fieldFst hvalue _ _ => simp at hvalue
            | fieldSnd hvalue _ _ => simp at hvalue
  case shrBorrowDeadRight =>
            intro Λ source target α τ
              htarget hdead hforget htype _
            subst target
            constructor
            intro huniq Q Q' ℓ γ γ' u u' hread hread'
            cases hread with
            | deadShrBorrow _ hQ hinnerRead =>
                cases hread' with
                | deadShrBorrow _ hQ' hinnerRead' =>
                    have heq := huniq hinnerRead hinnerRead'
                    rw [hQ, hQ', heq]
                | base hpath hvalue => simp at hvalue
                | derefBox hvalue _ _ => simp at hvalue
                | derefMutBorrow hvalue _ _ => simp at hvalue
                | deadMutBorrow hvalue _ _ => simp at hvalue
                | virtualMutLoan hvalue _ _ => simp at hvalue
                | fakeMutLoan hvalue _ _ => simp at hvalue
                | bot hvalue _ _ => simp at hvalue
                | shrLoan hvalue _ _ => simp at hvalue
                | fieldFst hvalue _ _ => simp at hvalue
                | fieldSnd hvalue _ _ => simp at hvalue
            | base hpath hvalue => simp at hvalue
            | derefBox hvalue _ _ => simp at hvalue
            | derefMutBorrow hvalue _ _ => simp at hvalue
            | deadMutBorrow hvalue _ _ => simp at hvalue
            | virtualMutLoan hvalue _ _ => simp at hvalue
            | fakeMutLoan hvalue _ _ => simp at hvalue
            | bot hvalue _ _ => simp at hvalue
            | shrLoan hvalue _ _ => simp at hvalue
            | fieldFst hvalue _ _ => simp at hvalue
            | fieldSnd hvalue _ _ => simp at hvalue
  case virtualMutLoanRight =>
            intro Λ source target inner inner' α τ_f τ_v τs
              hsource htarget hlive hinner hforget hto hbase hseq ih _
            subst source
            subst target
            constructor
            intro huniq Q Q' ℓ γ γ' u u' hread hread'
            cases hread with
            | virtualMutLoan _ hQ hinnerRead =>
                cases hread' with
                | virtualMutLoan _ hQ' hinnerRead' =>
                    have heq := ih.preserve huniq
                      hinnerRead hinnerRead'
                    rw [hQ, hQ', heq]
                | base hpath hvalue => simp at hvalue
                | derefBox hvalue _ _ => simp at hvalue
                | derefMutBorrow hvalue _ _ => simp at hvalue
                | deadMutBorrow hvalue _ _ => simp at hvalue
                | deadShrBorrow hvalue _ _ => simp at hvalue
                | fakeMutLoan hvalue _ _ => simp at hvalue
                | bot hvalue _ _ => simp at hvalue
                | shrLoan hvalue _ _ => simp at hvalue
                | fieldFst hvalue _ _ => simp at hvalue
                | fieldSnd hvalue _ _ => simp at hvalue
            | base hpath hvalue => simp at hvalue
            | derefBox hvalue _ _ => simp at hvalue
            | derefMutBorrow hvalue _ _ => simp at hvalue
            | deadMutBorrow hvalue _ _ => simp at hvalue
            | deadShrBorrow hvalue _ _ => simp at hvalue
            | fakeMutLoan hvalue _ _ => simp at hvalue
            | bot hvalue _ _ => simp at hvalue
            | shrLoan hvalue _ _ => simp at hvalue
            | fieldFst hvalue _ _ => simp at hvalue
            | fieldSnd hvalue _ _ => simp at hvalue
  case fakeMutLoanRight =>
            intro Λ source target inner inner' α
              hsource htarget hinner ih
            subst source
            subst target
            constructor
            intro huniq Q Q' ℓ γ γ' u u' hread hread'
            cases hread with
            | fakeMutLoan _ hQ hinnerRead =>
                cases hread' with
                | fakeMutLoan _ hQ' hinnerRead' =>
                    have heq := ih.preserve huniq
                      hinnerRead hinnerRead'
                    rw [hQ, hQ', heq]
                | base hpath hvalue => simp at hvalue
                | derefBox hvalue _ _ => simp at hvalue
                | derefMutBorrow hvalue _ _ => simp at hvalue
                | deadMutBorrow hvalue _ _ => simp at hvalue
                | deadShrBorrow hvalue _ _ => simp at hvalue
                | virtualMutLoan hvalue _ _ => simp at hvalue
                | bot hvalue _ _ => simp at hvalue
                | shrLoan hvalue _ _ => simp at hvalue
                | fieldFst hvalue _ _ => simp at hvalue
                | fieldSnd hvalue _ _ => simp at hvalue
            | base hpath hvalue => simp at hvalue
            | derefBox hvalue _ _ => simp at hvalue
            | derefMutBorrow hvalue _ _ => simp at hvalue
            | deadMutBorrow hvalue _ _ => simp at hvalue
            | deadShrBorrow hvalue _ _ => simp at hvalue
            | virtualMutLoan hvalue _ _ => simp at hvalue
            | bot hvalue _ _ => simp at hvalue
            | shrLoan hvalue _ _ => simp at hvalue
            | fieldFst hvalue _ _ => simp at hvalue
            | fieldSnd hvalue _ _ => simp at hvalue
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldFst hvalue _ _ => simp at hvalue
        | fieldSnd hvalue _ _ => simp at hvalue
  case botBotEmpty =>
        intro Λ source target τ τ'
          hsource htarget hcompat
        subst source
        subst target
        constructor
        intro huniq Q Q' ℓ γ γ' u u' hread
        cases hread with
        | base hpath hvalue => simp at hvalue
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
  case botBotValue =>
        intro Λ source target inner inner' τ τ'
          hsource htarget hcompat hinner hforget htype ih _
        subst source
        subst target
        constructor
        intro huniq Q Q' ℓ γ γ' u u' hread hread'
        cases hread with
        | bot _ hQ hinnerRead =>
            cases hread' with
            | bot _ hQ' hinnerRead' =>
                have huniqInner : inner.SharedLoanUnique := by
                  intro R R' k δ δ' w w' h₀ h₁
                  exact (List.cons.inj (huniq
                    (Read.bot rfl rfl h₀)
                    (Read.bot rfl rfl h₁))).2
                have heq := ih.preserve huniqInner
                  hinnerRead hinnerRead'
                rw [hQ, hQ', heq]
            | base hpath hvalue => simp at hvalue
            | derefBox hvalue _ _ => simp at hvalue
            | derefMutBorrow hvalue _ _ => simp at hvalue
            | deadMutBorrow hvalue _ _ => simp at hvalue
            | deadShrBorrow hvalue _ _ => simp at hvalue
            | virtualMutLoan hvalue _ _ => simp at hvalue
            | fakeMutLoan hvalue _ _ => simp at hvalue
            | shrLoan hvalue _ _ => simp at hvalue
            | fieldFst hvalue _ _ => simp at hvalue
            | fieldSnd hvalue _ _ => simp at hvalue
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldFst hvalue _ _ => simp at hvalue
        | fieldSnd hvalue _ _ => simp at hvalue
  case mutBorrowDeadRight =>
        intro Λ source target α τ_p τ_c
          htarget hdead hforget hcompat htype _
        subst target
        constructor
        intro huniq Q Q' ℓ γ γ' u u' hread hread'
        cases hread with
        | deadMutBorrow _ hQ hinnerRead =>
            cases hread' with
            | deadMutBorrow _ hQ' hinnerRead' =>
                have heq := huniq hinnerRead hinnerRead'
                rw [hQ, hQ', heq]
            | base hpath hvalue => simp at hvalue
            | derefBox hvalue _ _ => simp at hvalue
            | derefMutBorrow hvalue _ _ => simp at hvalue
            | deadShrBorrow hvalue _ _ => simp at hvalue
            | virtualMutLoan hvalue _ _ => simp at hvalue
            | fakeMutLoan hvalue _ _ => simp at hvalue
            | bot hvalue _ _ => simp at hvalue
            | shrLoan hvalue _ _ => simp at hvalue
            | fieldFst hvalue _ _ => simp at hvalue
            | fieldSnd hvalue _ _ => simp at hvalue
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldFst hvalue _ _ => simp at hvalue
        | fieldSnd hvalue _ _ => simp at hvalue
        | fieldFst hvalue _ _ => simp at hvalue
        | fieldSnd hvalue _ _ => simp at hvalue
  case pair =>
        intro Λ source target v₁ v₂ v'₁ v'₂
          hsource htarget hleft hright ihleft ihrigh
        subst source
        subst target
        constructor
        intro huniq Q Q' ℓ γ γ' u u' hread hread'
        have huniqLeft : v₁.SharedLoanUnique := by
          intro R R' k δ δ' w w' h₀ h₁
          exact (List.cons.inj (huniq
            (Read.fieldFst rfl rfl h₀)
            (Read.fieldFst rfl rfl h₁))).2
        have huniqRight : v₂.SharedLoanUnique := by
          intro R R' k δ δ' w w' h₀ h₁
          exact (List.cons.inj (huniq
            (Read.fieldSnd rfl rfl h₀)
            (Read.fieldSnd rfl rfl h₁))).2
        cases hread with
        | fieldFst _ hQ hleftRead =>
            cases hread' with
            | fieldFst _ hQ' hleftRead' =>
                have heq := ihleft.preserve huniqLeft
                  hleftRead hleftRead'
                rw [hQ, hQ', heq]
            | fieldSnd _ hQ' hrightRead' =>
                rcases hright.sharedLoanOriginOrFresh hrightRead' with
                  ⟨R₂, δ₂, w₂, hsourceRight, hbranches₂⟩ |
                    hfreshRight
                · rcases hleft.sharedLoanOriginOrFresh hleftRead with
                    ⟨R₁, δ₁, w₁, hsourceLeft, hbranches₁⟩ |
                      hfreshLeft
                  · have heq := huniq
                      (Read.fieldFst rfl rfl hsourceLeft)
                      (Read.fieldSnd rfl rfl hsourceRight)
                    simp at heq
                  · exact (hfreshLeft (Finset.mem_union_right _
                      (hsourceRight.loanSet_subset
                        (by simp [Value.loanSet, Value.loans])))).elim
                · exact (hfreshRight
                    (Finset.mem_union_right _
                      (hleftRead.loanSet_subset
                        (by simp [Value.loanSet, Value.loans])))).elim
            | base hpath hvalue => simp at hvalue
            | derefBox hvalue _ _ => simp at hvalue
            | derefMutBorrow hvalue _ _ => simp at hvalue
            | deadMutBorrow hvalue _ _ => simp at hvalue
            | deadShrBorrow hvalue _ _ => simp at hvalue
            | virtualMutLoan hvalue _ _ => simp at hvalue
            | fakeMutLoan hvalue _ _ => simp at hvalue
            | bot hvalue _ _ => simp at hvalue
            | shrLoan hvalue _ _ => simp at hvalue
        | fieldSnd _ hQ hrightRead =>
            cases hread' with
            | fieldFst _ hQ' hleftRead' =>
                rcases hright.sharedLoanOriginOrFresh hrightRead with
                  ⟨R₂, δ₂, w₂, hsourceRight, hbranches₂⟩ |
                    hfreshRight
                · rcases hleft.sharedLoanOriginOrFresh hleftRead' with
                    ⟨R₁, δ₁, w₁, hsourceLeft, hbranches₁⟩ |
                      hfreshLeft
                  · have heq := huniq
                      (Read.fieldSnd rfl rfl hsourceRight)
                      (Read.fieldFst rfl rfl hsourceLeft)
                    simp at heq
                  · exact (hfreshLeft (Finset.mem_union_right _
                      (hsourceRight.loanSet_subset
                        (by simp [Value.loanSet, Value.loans])))).elim
                · exact (hfreshRight
                    (Finset.mem_union_right _
                      (hleftRead'.loanSet_subset
                        (by simp [Value.loanSet, Value.loans])))).elim
            | fieldSnd _ hQ' hrightRead' =>
                have heq := ihrigh.preserve huniqRight
                  hrightRead hrightRead'
                rw [hQ, hQ', heq]
            | base hpath hvalue => simp at hvalue
            | derefBox hvalue _ _ => simp at hvalue
            | derefMutBorrow hvalue _ _ => simp at hvalue
            | deadMutBorrow hvalue _ _ => simp at hvalue
            | deadShrBorrow hvalue _ _ => simp at hvalue
            | virtualMutLoan hvalue _ _ => simp at hvalue
            | fakeMutLoan hvalue _ _ => simp at hvalue
            | bot hvalue _ _ => simp at hvalue
            | shrLoan hvalue _ _ => simp at hvalue
        | base hpath hvalue => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
  case virtualMutLoan =>
        intro Λ source target inner inner' α₀ α β τ_f τ_v
          τs τs' hsource htarget hle hprefix hinner
          hseq hto hbase hforget ih _
        subst source
        subst target
        constructor
        intro huniq Q Q' ℓ γ γ' u u' hread hread'
        cases hread with
        | virtualMutLoan _ hQ hinnerRead =>
            cases hread' with
            | virtualMutLoan _ hQ' hinnerRead' =>
                have huniqInner : inner.SharedLoanUnique := by
                  intro R R' k δ δ' w w' h₀ h₁
                  exact (List.cons.inj (huniq
                    (Read.virtualMutLoan rfl rfl h₀)
                    (Read.virtualMutLoan rfl rfl h₁))).2
                have heq := ih.preserve huniqInner
                  hinnerRead hinnerRead'
                rw [hQ, hQ', heq]
            | base hpath hvalue => simp at hvalue
            | deadMutBorrow hvalue _ _ => simp at hvalue
            | deadShrBorrow hvalue _ _ => simp at hvalue
            | derefBox hvalue _ _ => simp at hvalue
            | derefMutBorrow hvalue _ _ => simp at hvalue
            | fakeMutLoan hvalue _ _ => simp at hvalue
            | bot hvalue _ _ => simp at hvalue
            | shrLoan hvalue _ _ => simp at hvalue
            | fieldFst hvalue _ _ => simp at hvalue
            | fieldSnd hvalue _ _ => simp at hvalue
        | base hpath hvalue => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldFst hvalue _ _ => simp at hvalue
        | fieldSnd hvalue _ _ => simp at hvalue
  case fakeMutLoan =>
        intro Λ source target inner inner' α β
          hsource htarget hle hinner ih
        subst source
        subst target
        constructor
        intro huniq Q Q' ℓ γ γ' u u' hread hread'
        cases hread with
        | fakeMutLoan _ hQ hinnerRead =>
            cases hread' with
            | fakeMutLoan _ hQ' hinnerRead' =>
                have huniqInner : inner.SharedLoanUnique := by
                  intro R R' k δ δ' w w' h₀ h₁
                  exact (List.cons.inj (huniq
                    (Read.fakeMutLoan rfl rfl h₀)
                    (Read.fakeMutLoan rfl rfl h₁))).2
                have heq := ih.preserve huniqInner
                  hinnerRead hinnerRead'
                rw [hQ, hQ', heq]
            | base hpath hvalue => simp at hvalue
            | deadMutBorrow hvalue _ _ => simp at hvalue
            | deadShrBorrow hvalue _ _ => simp at hvalue
            | derefBox hvalue _ _ => simp at hvalue
            | derefMutBorrow hvalue _ _ => simp at hvalue
            | virtualMutLoan hvalue _ _ => simp at hvalue
            | bot hvalue _ _ => simp at hvalue
            | shrLoan hvalue _ _ => simp at hvalue
            | fieldFst hvalue _ _ => simp at hvalue
            | fieldSnd hvalue _ _ => simp at hvalue
        | base hpath hvalue => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldFst hvalue _ _ => simp at hvalue
        | fieldSnd hvalue _ _ => simp at hvalue
  case virtualMutLoanDeadLeft =>
        intro Λ source target inner α₀ α τ_f τs vl
          hsource hdead hlen hfirst hlast hsubs htos ih
        subst source
        constructor
        intro huniq
        have huniqInner : inner.SharedLoanUnique := by
          intro R R' k δ δ' w w' h₀ h₁
          exact (List.cons.inj (huniq
            (Read.virtualMutLoan rfl rfl h₀)
            (Read.virtualMutLoan rfl rfl h₁))).2
        have hstart : vl[0]?.getD default = inner := by
          simp [hfirst]
        have hend : vl[(τ_f :: τs).length]?.getD default =
            target := by
          simp [hlast]
        have hprefix : ∀ i, i ≤ (τ_f :: τs).length →
            (vl[i]?.getD default).SharedLoanUnique := by
          intro i hi
          induction i with
          | zero =>
              rw [hstart]
              exact huniqInner
          | succ i ihIndex =>
              have hi' : i ≤ (τ_f :: τs).length :=
                Nat.le_trans (Nat.le_succ i) hi
              have hlt : i < (τ_f :: τs).length :=
                Nat.lt_of_succ_le hi
              exact (ih i hlt).preserve (ihIndex hi')
        have htargetUnique :=
          hprefix (τ_f :: τs).length (Nat.le_refl _)
        rw [hend] at htargetUnique
        exact htargetUnique
  case fakeMutLoanDeadLeft =>
        intro Λ source target inner α hsource hdead hinner ih
        subst source
        constructor
        intro huniq
        have huniqInner : inner.SharedLoanUnique := by
          intro R R' k δ δ' w w' h₀ h₁
          exact (List.cons.inj (huniq
            (Read.fakeMutLoan rfl rfl h₀)
            (Read.fakeMutLoan rfl rfl h₁))).2
        exact ih.preserve huniqInner
  case shrLoan =>
        intro Λ source target inner inner' k α β
          hsource htarget hle hinner ih
        subst source
        subst target
        constructor
        intro huniq Q Q' ℓ γ γ' u u' hread hread'
        have huniqInner : inner.SharedLoanUnique := by
          intro R R' j δ δ' w w' h₀ h₁
          exact (List.cons.inj (huniq
            (Read.shrLoan rfl rfl h₀)
            (Read.shrLoan rfl rfl h₁))).2
        cases hread with
        | base hQ heq =>
            subst hQ
            cases hread' with
            | base hQ' heq' =>
                subst hQ'
                rfl
            | shrLoan hwrap hQ' hinnerRead' =>
                injection hwrap with hk hβ htargetInner
                injection heq with hℓ hγ hu
                subst_vars
                rcases hinner.sharedLoanOriginOrFresh hinnerRead' with
                  ⟨R, δ, w, hsourceRead, hbranches⟩ | hfresh
                · exact (List.noConfusion (huniq
                    (Read.base rfl rfl)
                    (Read.shrLoan rfl rfl hsourceRead))).elim
                · exact (hfresh (Finset.mem_insert_self _ _)).elim
            | derefBox hvalue _ _ => simp at hvalue
            | derefMutBorrow hvalue _ _ => simp at hvalue
            | deadMutBorrow hvalue _ _ => simp at hvalue
            | deadShrBorrow hvalue _ _ => simp at hvalue
            | virtualMutLoan hvalue _ _ => simp at hvalue
            | fakeMutLoan hvalue _ _ => simp at hvalue
            | bot hvalue _ _ => simp at hvalue
            | fieldFst hvalue _ _ => simp at hvalue
            | fieldSnd hvalue _ _ => simp at hvalue
        | shrLoan hwrap hQ hinnerRead =>
            injection hwrap with hk hβ htargetInner
            subst targetInner
            cases hread' with
            | base hQ' heq' =>
                subst hQ'
                injection heq' with hℓ hγ hu
                subst_vars
                rcases hinner.sharedLoanOriginOrFresh hinnerRead with
                  ⟨R, δ, w, hsourceRead, hbranches⟩ | hfresh
                · exact (List.noConfusion (huniq
                    (Read.shrLoan rfl rfl hsourceRead)
                    (Read.base rfl rfl))).elim
                · exact (hfresh (Finset.mem_insert_self _ _)).elim
            | shrLoan hwrap' hQ' hinnerRead' =>
                injection hwrap' with hk' hβ' htargetInner'
                subst targetInner'
                have heq := ih.preserve huniqInner
                  hinnerRead hinnerRead'
                rw [hQ, hQ', heq]
            | derefBox hvalue _ _ => simp at hvalue
            | derefMutBorrow hvalue _ _ => simp at hvalue
            | deadMutBorrow hvalue _ _ => simp at hvalue
            | deadShrBorrow hvalue _ _ => simp at hvalue
            | virtualMutLoan hvalue _ _ => simp at hvalue
            | fakeMutLoan hvalue _ _ => simp at hvalue
            | bot hvalue _ _ => simp at hvalue
            | fieldFst hvalue _ _ => simp at hvalue
            | fieldSnd hvalue _ _ => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | fieldFst hvalue _ _ => simp at hvalue
        | fieldSnd hvalue _ _ => simp at hvalue
  case shrLoanDeadLeft =>
        intro Λ source target inner k α
          hsource hdead hinner ih
        subst source
        constructor
        intro huniq
        have huniqInner : inner.SharedLoanUnique := by
          intro R R' j δ δ' w w' h₀ h₁
          exact (List.cons.inj (huniq
            (Read.shrLoan rfl rfl h₀)
            (Read.shrLoan rfl rfl h₁))).2
        exact ih.preserve huniqInner
  case box =>
        intro Λ source target inner inner'
          hsource htarget hinner ih
        subst source
        subst target
        constructor
        intro huniq Q Q' ℓ γ γ' u u' hread hread'
        cases hread with
        | derefBox _ hQ hinnerRead =>
            cases hread' with
            | derefBox _ hQ' hinnerRead' =>
                have huniqInner : inner.SharedLoanUnique := by
                  intro R R' k δ δ' w w' h₀ h₁
                  exact (List.cons.inj (huniq
                    (Read.derefBox rfl rfl h₀)
                    (Read.derefBox rfl rfl h₁))).2
                have heq := ih.preserve huniqInner
                  hinnerRead hinnerRead'
                rw [hQ, hQ', heq]
            | base hpath hvalue => simp at hvalue
            | derefMutBorrow hvalue _ _ => simp at hvalue
            | deadMutBorrow hvalue _ _ => simp at hvalue
            | deadShrBorrow hvalue _ _ => simp at hvalue
            | virtualMutLoan hvalue _ _ => simp at hvalue
            | fakeMutLoan hvalue _ _ => simp at hvalue
            | bot hvalue _ _ => simp at hvalue
            | shrLoan hvalue _ _ => simp at hvalue
            | fieldFst hvalue _ _ => simp at hvalue
            | fieldSnd hvalue _ _ => simp at hvalue
        | base hpath hvalue => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldFst hvalue _ _ => simp at hvalue
        | fieldSnd hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldFst hvalue _ _ => simp at hvalue
    | fieldSnd hvalue _ _ => simp at hvalue
  case deadMutBorrow =>
    intro Λ source target α β τ_p τ'_p τ_c τ'_c inner
      hsource htarget hle hp hc
    subst source
    subst target
    constructor
    intro huniq Q Q' ℓ γ γ' u u' hread hread'
    cases hread with
    | deadMutBorrow _ hQ hinner =>
        cases hread' with
        | deadMutBorrow _ hQ' hinner' =>
            have heq := huniq
              (Read.deadMutBorrow rfl rfl hinner)
              (Read.deadMutBorrow rfl rfl hinner')
            exact heq
        | base hpath hvalue => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldFst hvalue _ _ => simp at hvalue
        | fieldSnd hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldFst hvalue _ _ => simp at hvalue
    | fieldSnd hvalue _ _ => simp at hvalue
  case shrBorrow =>
    intro Λ source target ℓ P α₀ τ₀ α β τ τ'
      hsource htarget hle hshared
    subst source
    subst target
    constructor
    intro huniq Q Q' k γ γ' u u' hread
    cases hread with
    | base hpath hvalue => simp at hvalue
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
  case deadShrBorrow =>
    intro Λ source target α β τ τ' inner
      hsource htarget hle hshared
    subst source
    subst target
    constructor
    intro huniq Q Q' ℓ γ γ' u u' hread hread'
    cases hread with
    | deadShrBorrow _ hQ hinner =>
        cases hread' with
        | deadShrBorrow _ hQ' hinner' =>
            exact huniq
              (Read.deadShrBorrow rfl rfl hinner)
              (Read.deadShrBorrow rfl rfl hinner')
        | base hpath hvalue => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | shrLoan hvalue _ _ => simp at hvalue
        | fieldFst hvalue _ _ => simp at hvalue
        | fieldSnd hvalue _ _ => simp at hvalue
    | base hpath hvalue => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | shrLoan hvalue _ _ => simp at hvalue
    | fieldFst hvalue _ _ => simp at hvalue
    | fieldSnd hvalue _ _ => simp at hvalue
  case mutLoan =>
    intro Λ source target ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq
    subst source
    subst target
    constructor
    intro huniq Q Q' k γ γ' u u' hread
    cases hread with
    | base hpath hvalue => simp at hvalue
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
  case shrLoanRight =>
    intro Λ source target inner inner' k α
      hsource htarget hfreshRoot hfreshSource hinner ih
    subst source
    subst target
    constructor
    intro huniq Q Q' ℓ γ γ' u u' hread hread'
    cases hread with
    | base hQ heq =>
        subst hQ
        cases hread' with
        | base hQ' heq' =>
            subst hQ'
            rfl
        | shrLoan hwrap hQ' hinnerRead' =>
            injection hwrap with hk hα htargetInner
            injection heq with hℓ hγ hu
            subst_vars
            rcases hinner.sharedLoanOriginOrFresh hinnerRead' with
              ⟨R, δ, w, hsourceRead, hbranches⟩ | hfresh
            · exact (hfreshSource
                (hsourceRead.loanSet_subset
                  (by simp [Value.loanSet, Value.loans]))).elim
            · exact (hfresh (Finset.mem_insert_self _ _)).elim
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | fieldFst hvalue _ _ => simp at hvalue
        | fieldSnd hvalue _ _ => simp at hvalue
    | shrLoan hwrap hQ hinnerRead =>
        injection hwrap with hk hα htargetInner
        subst targetInner
        cases hread' with
        | base hQ' heq' =>
            subst hQ'
            injection heq' with hℓ hγ hu
            subst_vars
            rcases hinner.sharedLoanOriginOrFresh hinnerRead with
              ⟨R, δ, w, hsourceRead, hbranches⟩ | hfresh
            · exact (hfreshSource
                (hsourceRead.loanSet_subset
                  (by simp [Value.loanSet, Value.loans]))).elim
            · exact (hfresh (Finset.mem_insert_self _ _)).elim
        | shrLoan hwrap' hQ' hinnerRead' =>
            injection hwrap' with hk' hα' htargetInner'
            subst targetInner'
            have heq := ih.preserve huniq
              hinnerRead hinnerRead'
            rw [hQ, hQ', heq]
        | derefBox hvalue _ _ => simp at hvalue
        | derefMutBorrow hvalue _ _ => simp at hvalue
        | deadMutBorrow hvalue _ _ => simp at hvalue
        | deadShrBorrow hvalue _ _ => simp at hvalue
        | virtualMutLoan hvalue _ _ => simp at hvalue
        | fakeMutLoan hvalue _ _ => simp at hvalue
        | bot hvalue _ _ => simp at hvalue
        | fieldFst hvalue _ _ => simp at hvalue
        | fieldSnd hvalue _ _ => simp at hvalue
    | derefBox hvalue _ _ => simp at hvalue
    | derefMutBorrow hvalue _ _ => simp at hvalue
    | deadMutBorrow hvalue _ _ => simp at hvalue
    | deadShrBorrow hvalue _ _ => simp at hvalue
    | virtualMutLoan hvalue _ _ => simp at hvalue
    | fakeMutLoan hvalue _ _ => simp at hvalue
    | bot hvalue _ _ => simp at hvalue
    | fieldFst hvalue _ _ => simp at hvalue
    | fieldSnd hvalue _ _ => simp at hvalue
  case lit => intros; trivial
  case pair => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial

theorem Subtype.sharedLoanUnique
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Λ v v')
    (huniq : v.SharedLoanUnique) :
    v'.SharedLoanUnique :=
  hsub.sharedLoanUniquenessTransport.preserve huniq
-/

end BorrowCheck.LLBCA

/-
ARCHIVED OBSOLETE PROOF MODULE

import BorrowCheck.LLBCA.Proofs.RetargetComplete

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

def Value.MutLoanUnique (v : Value) : Prop :=
  ∀ {Q Q' : BC.PathElems} {ℓ : LoanId}
    {α_s α α'_s α' : Lifetime} {τ_s τ_f τ'_s τ'_f : BC.Value},
    Read v Q (.mutLoan ℓ α_s α τ_s τ_f) →
    Read v Q' (.mutLoan ℓ α'_s α' τ'_s τ'_f) →
    Q' = Q

def Value.MutBorrowUnique (v : Value) : Prop :=
  ∀ {Q Q' : BC.PathElems} {ℓ : LoanId}
    {α α' : Lifetime} {τ_p τ'_p : BC.Value} {v_c v'_c : Value},
    Read v Q (.mutBorrow ℓ α τ_p v_c) →
    Read v Q' (.mutBorrow ℓ α' τ'_p v'_c) →
    Q' = Q

def Value.SharedLoanUnique (v : Value) : Prop :=
  ∀ {Q Q' : BC.PathElems} {ℓ : LoanId}
    {α α' : Lifetime} {v_inner v'_inner : Value},
    Read v Q (.shrLoan ℓ α v_inner) →
    Read v Q' (.shrLoan ℓ α' v'_inner) →
    Q' = Q

theorem Subtype.mutLoanOrigin {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {α_s β : Lifetime}
    {τ'_s τ'_f : BC.Value}
    (hread : Read v' Q (.mutLoan ℓ α_s β τ'_s τ'_f)) :
    ∃ Q₀ α τ_s τ_f,
      Read v Q₀ (.mutLoan ℓ α_s α τ_s τ_f) ∧
      BC.LftLe Γ α β ∧
      BC.Subtype Γ τ_s τ'_s ∧
      BC.Subtype Γ τ_f τ'_f := by
  -- INCOMPLETE PROOF: recursive reads below a VML carry evidence in `Γ.kill β`,
  -- while this legacy interface requires outer-context evidence.
  sorry
/-
  revert Q α_s β τ'_s τ'_f
  apply hsub.brecOnly
  intro Γ Ω Λ v v' hsub below Q α_s β τ'_s τ'_f hread
  cases below with
  | refl hv =>
      subst hv
      exact ⟨Q, β, τ'_s, τ'_f, hread, BC.LftLe.refl rfl,
        BC.Subtype.refl rfl, BC.Subtype.refl rfl⟩
  | mutBorrow hv hv' hloan hle hp hcur _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefMutBorrow _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ_s0, τ_f0, hr₀, hle₀, heq₀, hfuture₀⟩ :=
            ih hr
          exact ⟨.deref :: Q₀, α₀, τ_s0, τ_f0,
            Read.derefMutBorrow rfl rfl hr₀, hle₀, heq₀, hfuture₀⟩
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv; subst hv'
      cases hread with
      | base hQ he =>
          subst hQ
          injection he with hℓ hαs hβ hτs hτf
          subst_vars
          exact ⟨[], _, _, _, Read.base rfl rfl, hle, heq, hfuture⟩
      | _ => simp_all
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ_s0, τ_f0, hr₀, hle₀, heq₀, hfuture₀⟩ :=
            ih hr
          exact ⟨.loan :: Q₀, α₀, τ_s0, τ_f0,
            Read.virtualMutLoan rfl rfl hr₀, hle₀, heq₀, hfuture₀⟩
      | _ => simp_all
  | shrLoan hv hv' hle hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ_s0, τ_f0, hr₀, hle₀, heq₀, hfuture₀⟩ :=
            ih hr
          exact ⟨.loan :: Q₀, α₀, τ_s0, τ_f0,
            Read.shrLoan rfl rfl hr₀, hle₀, heq₀, hfuture₀⟩
      | _ => simp_all
  | box hv hv' hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ_s0, τ_f0, hr₀, hle₀, heq₀, hfuture₀⟩ :=
            ih hr
          exact ⟨.deref :: Q₀, α₀, τ_s0, τ_f0,
            Read.derefBox rfl rfl hr₀, hle₀, heq₀, hfuture₀⟩
      | _ => simp_all
  | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      cases hread with
      | fieldFst _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ_s0, τ_f0, hr₀, hle₀, heq₀, hfuture₀⟩ :=
            ih₁ hr
          exact ⟨.fst :: Q₀, α₀, τ_s0, τ_f0,
            Read.fieldFst rfl rfl hr₀, hle₀, heq₀, hfuture₀⟩
      | fieldSnd _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ_s0, τ_f0, hr₀, hle₀, heq₀, hfuture₀⟩ :=
            ih₂ hr
          exact ⟨.snd :: Q₀, α₀, τ_s0, τ_f0,
            Read.fieldSnd rfl rfl hr₀, hle₀, heq₀, hfuture₀⟩
      | _ => simp_all
  | bot hv hv' hinner hforget hto hp hc _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotValue hv hv' hc hinner hforget hto hp hcompat _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ_s0, τ_f0, hr₀, hle₀, heq₀, hfuture₀⟩ :=
            ih hr
          exact ⟨.bot :: Q₀, α₀, τ_s0, τ_f0,
            Read.bot rfl rfl hr₀, hle₀, heq₀, hfuture₀⟩
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | shrLoanRight hv hv' hfresh hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
-/

theorem Subtype.mutBorrowOrigin {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {β : Lifetime}
    {τ'_p : BC.Value} {v'_c : Value}
    (hread : Read v' Q (.mutBorrow ℓ β τ'_p v'_c)) :
    ∃ Q₀ α τ_p v_c,
      Read v Q₀ (.mutBorrow ℓ α τ_p v_c) ∧
      BC.LftGe Γ α β ∧ BC.Subtype Γ τ'_p τ_p ∧
      Subtype Γ Ω Λ v_c v'_c := by
  -- INCOMPLETE PROOF: nested mutable-borrow origins need the active killed context.
  sorry
/-
  revert Q β τ'_p v'_c
  apply hsub.brecOnly
  intro Γ Ω Λ v v' hsub below Q β τ'_p v'_c hread
  cases below with
  | refl hv =>
      subst hv
      exact ⟨Q, β, τ'_p, v'_c, hread, BC.LftLe.refl rfl,
        BC.Subtype.refl rfl, Subtype.refl rfl⟩
  | mutBorrow hv hv' hloan hle hp hcur _ ih =>
      subst hv; subst hv'
      cases hread with
      | base hQ he =>
          subst hQ
          injection he with hℓ hβ hp' hc'
          subst hℓ; subst hβ; subst hp'; subst hc'
          exact ⟨[], _, _, _, Read.base rfl rfl, hle, hp, hcur⟩
      | derefMutBorrow _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih hr
          exact ⟨.deref :: Q₀, α₀, τ₀, v₀,
            Read.derefMutBorrow rfl rfl hr₀, hle₀, hp₀, hs₀⟩
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih hr
          exact ⟨.loan :: Q₀, α₀, τ₀, v₀,
            Read.virtualMutLoan rfl rfl hr₀, hle₀, hp₀, hs₀⟩
      | _ => simp_all
  | shrLoan hv hv' hle hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih hr
          exact ⟨.loan :: Q₀, α₀, τ₀, v₀,
            Read.shrLoan rfl rfl hr₀, hle₀, hp₀, hs₀⟩
      | _ => simp_all
  | box hv hv' hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih hr
          exact ⟨.deref :: Q₀, α₀, τ₀, v₀,
            Read.derefBox rfl rfl hr₀, hle₀, hp₀, hs₀⟩
      | _ => simp_all
  | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      cases hread with
      | fieldFst _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih₁ hr
          exact ⟨.fst :: Q₀, α₀, τ₀, v₀,
            Read.fieldFst rfl rfl hr₀, hle₀, hp₀, hs₀⟩
      | fieldSnd _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih₂ hr
          exact ⟨.snd :: Q₀, α₀, τ₀, v₀,
            Read.fieldSnd rfl rfl hr₀, hle₀, hp₀,
            hs₀.anti Finset.subset_union_left⟩
      | _ => simp_all
  | bot hv hv' hinner hforget hto hp hc _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotValue hv hv' hc hinner hforget hto hp hcompat _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih hr
          exact ⟨.bot :: Q₀, α₀, τ₀, v₀,
            Read.bot rfl rfl hr₀, hle₀, hp₀, hs₀⟩
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | shrLoanRight hv hv' hfresh hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀, hs₀⟩ := ih hr
          exact ⟨Q₀, α₀, τ₀, v₀, hr₀, hle₀, hp₀,
            hs₀.anti (Finset.subset_insert _ _)⟩
      | _ => simp_all
-/

theorem Subtype.mutLoanTarget {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {α_s α : Lifetime}
    {τ_s τ_f : BC.Value}
    (hread : Read v Q (.mutLoan ℓ α_s α τ_s τ_f)) :
    ∃ Q' β τ'_s τ'_f,
      Read v' Q' (.mutLoan ℓ α_s β τ'_s τ'_f) ∧
      BC.LftLe Γ α β ∧
      BC.Subtype Γ τ_s τ'_s ∧
      BC.Subtype Γ τ_f τ'_f := by
  -- INCOMPLETE PROOF: nested mutable-loan targets need the active killed context.
  sorry
/-
  revert Q α_s α τ_s τ_f
  apply hsub.brecOnly
  intro Γ Ω Λ v v' hsub below Q α_s α τ_s τ_f hread
  cases below with
  | refl hv =>
      subst hv
      exact ⟨Q, α, τ_s, τ_f, hread, BC.LftLe.refl rfl,
        BC.Subtype.refl rfl, BC.Subtype.refl rfl⟩
  | mutBorrow hv hv' hloan hle hp hcur _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefMutBorrow _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hr
          exact ⟨.deref :: Q', β', τ'_s, τ'_f,
            Read.derefMutBorrow rfl rfl hr', hle', heq', hfuture'⟩
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv; subst hv'
      cases hread with
      | base hQ he =>
          subst hQ
          injection he with hℓ hαs hα hτs hτf
          subst_vars
          exact ⟨[], _, _, _, Read.base rfl rfl, hle, heq, hfuture⟩
      | _ => simp_all
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hr
          exact ⟨.loan :: Q', β', τ'_s, τ'_f,
            Read.virtualMutLoan rfl rfl hr', hle', heq', hfuture'⟩
      | _ => simp_all
  | shrLoan hv hv' hle hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hr
          exact ⟨.loan :: Q', β', τ'_s, τ'_f,
            Read.shrLoan rfl rfl hr', hle', heq', hfuture'⟩
      | _ => simp_all
  | box hv hv' hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hr
          exact ⟨.deref :: Q', β', τ'_s, τ'_f,
            Read.derefBox rfl rfl hr', hle', heq', hfuture'⟩
      | _ => simp_all
  | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      cases hread with
      | fieldFst _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih₁ hr
          exact ⟨.fst :: Q', β', τ'_s, τ'_f,
            Read.fieldFst rfl rfl hr', hle', heq', hfuture'⟩
      | fieldSnd _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih₂ hr
          exact ⟨.snd :: Q', β', τ'_s, τ'_f,
            Read.fieldSnd rfl rfl hr', hle', heq', hfuture'⟩
      | _ => simp_all
  | bot hv hv' hinner hforget hto hp hc _ ih _ _ =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hread
      exact ⟨.bot :: Q', β', τ'_s, τ'_f, Read.bot rfl rfl hr',
        hle', heq', hfuture'⟩
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotValue hv hv' hc hinner hforget hto hp hcompat _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hr
          exact ⟨.bot :: Q', β', τ'_s, τ'_f,
            Read.bot rfl rfl hr', hle', heq', hfuture'⟩
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty _ ih _ _ =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hread
      exact ⟨.loan :: Q', β', τ'_s, τ'_f,
        Read.virtualMutLoan rfl rfl hr', hle', heq', hfuture'⟩
  | shrLoanRight hv hv' hfresh hinner _ ih =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ'_s, τ'_f, hr', hle', heq', hfuture'⟩ := ih hread
      exact ⟨.loan :: Q', β', τ'_s, τ'_f,
        Read.shrLoan rfl rfl hr', hle', heq', hfuture'⟩
-/

theorem Subtype.sharedLoanTarget {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {α : Lifetime}
    {v_inner : Value}
    (hread : Read v Q (.shrLoan ℓ α v_inner)) :
    ∃ Q' β v'_inner,
      Read v' Q' (.shrLoan ℓ β v'_inner) ∧
      BC.LftLe Γ α β ∧
      ∃ Λ', Subtype Γ Ω Λ' v_inner v'_inner := by
  -- INCOMPLETE PROOF: nested shared-loan targets need an active-context-indexed
  -- recursive subtype witness.
  sorry
/-
  revert Q α v_inner
  apply hsub.brecOnly
  intro Γ Ω Λ v v' hsub below Q α v_inner hread
  cases below with
  | refl hv =>
      subst hv
      exact ⟨Q, α, v_inner, hread, BC.LftLe.refl rfl,
        Λ, Subtype.refl rfl⟩
  | mutBorrow hv hv' hloan hle hp hcur _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefMutBorrow _ _ hr =>
          simp_all
          obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hr
          exact ⟨.deref :: Q', β', u',
            Read.derefMutBorrow rfl rfl hr', hle', Λ', hs'⟩
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hr
          exact ⟨.loan :: Q', β', u',
            Read.virtualMutLoan rfl rfl hr', hle', Λ', hs'⟩
      | _ => simp_all
  | shrLoan hv hv' hle hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | base hQ he =>
          subst hQ
          injection he with hℓ hα hu
          subst_vars
          exact ⟨[], _, _, Read.base rfl rfl, hle, _, hinner⟩
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hr
          exact ⟨.loan :: Q', β', u',
            Read.shrLoan rfl rfl hr', hle', Λ', hs'⟩
      | _ => simp_all
  | box hv hv' hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hr
          exact ⟨.deref :: Q', β', u',
            Read.derefBox rfl rfl hr', hle', Λ', hs'⟩
      | _ => simp_all
  | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      cases hread with
      | fieldFst _ _ hr =>
          simp_all
          obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih₁ hr
          exact ⟨.fst :: Q', β', u',
            Read.fieldFst rfl rfl hr', hle', Λ', hs'⟩
      | fieldSnd _ _ hr =>
          simp_all
          obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih₂ hr
          exact ⟨.snd :: Q', β', u',
            Read.fieldSnd rfl rfl hr', hle', Λ', hs'⟩
      | _ => simp_all
  | bot hv hv' hinner hforget hto hp hc _ ih _ _ =>
      subst hv; subst hv'
      obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hread
      exact ⟨.bot :: Q', β', u',
        Read.bot rfl rfl hr', hle', Λ', hs'⟩
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotValue hv hv' hc hinner hforget hto hp hcompat _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hr
          exact ⟨.bot :: Q', β', u',
            Read.bot rfl rfl hr', hle', Λ', hs'⟩
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty _ ih _ _ =>
      subst hv; subst hv'
      obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hread
      exact ⟨.loan :: Q', β', u',
        Read.virtualMutLoan rfl rfl hr', hle', Λ', hs'⟩
  | shrLoanRight hv hv' hfresh hinner _ ih =>
      subst hv; subst hv'
      obtain ⟨Q', β', u', hr', hle', Λ', hs'⟩ := ih hread
      exact ⟨.loan :: Q', β', u',
        Read.shrLoan rfl rfl hr', hle', Λ', hs'⟩
-/

theorem Subtype.mutBorrowTarget {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {α : Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hread : Read v Q (.mutBorrow ℓ α τ_p v_c)) :
    ∃ Q' β τ'_p v'_c,
      Read v' Q' (.mutBorrow ℓ β τ'_p v'_c) ∧
      BC.LftGe Γ α β ∧ BC.Subtype Γ τ'_p τ_p ∧
      ∃ Λ' : Finset LoanId, Subtype Γ Ω Λ' v_c v'_c := by
  -- INCOMPLETE PROOF: nested mutable-borrow targets need the active killed context.
  sorry
/-
  revert Q α τ_p v_c
  apply hsub.brecOnly
  intro Γ Ω Λ v v' hsub below Q α τ_p v_c hread
  cases below with
  | refl hv =>
      subst hv
      exact ⟨Q, α, τ_p, v_c, hread, BC.LftLe.refl rfl,
        BC.Subtype.refl rfl, Λ, Subtype.refl rfl⟩
  | mutBorrow hv hv' hloan hle hp hcur _ ih =>
      subst hv; subst hv'
      cases hread with
      | base hQ he =>
          subst hQ
          injection he with hℓ hα hp' hc'
          subst hℓ; subst hα; subst hp'; subst hc'
          exact ⟨[], _, _, _, Read.base rfl rfl, hle, hp, _, hcur⟩
      | derefMutBorrow _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hr
          exact ⟨.deref :: Q', β', τ', v',
            Read.derefMutBorrow rfl rfl hr', hle', hp', Λ', hs'⟩
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hr
          exact ⟨.loan :: Q', β', τ', v',
            Read.virtualMutLoan rfl rfl hr', hle', hp', Λ', hs'⟩
      | _ => simp_all
  | shrLoan hv hv' hle hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hr
          exact ⟨.loan :: Q', β', τ', v',
            Read.shrLoan rfl rfl hr', hle', hp', Λ', hs'⟩
      | _ => simp_all
  | box hv hv' hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hr
          exact ⟨.deref :: Q', β', τ', v',
            Read.derefBox rfl rfl hr', hle', hp', Λ', hs'⟩
      | _ => simp_all
  | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      cases hread with
      | fieldFst _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih₁ hr
          exact ⟨.fst :: Q', β', τ', v',
            Read.fieldFst rfl rfl hr', hle', hp', Λ', hs'⟩
      | fieldSnd _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih₂ hr
          exact ⟨.snd :: Q', β', τ', v',
            Read.fieldSnd rfl rfl hr', hle', hp', Λ', hs'⟩
      | _ => simp_all
  | bot hv hv' hinner hforget hto hp hc _ ih _ _ =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hread
      exact ⟨.bot :: Q', β', τ', v',
        Read.bot rfl rfl hr', hle', hp', Λ', hs'⟩
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotValue hv hv' hc hinner hforget hto hp hcompat _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hr
          exact ⟨.bot :: Q', β', τ', v',
            Read.bot rfl rfl hr', hle', hp', Λ', hs'⟩
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty _ ih _ _ =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hread
      exact ⟨.loan :: Q', β', τ', v',
        Read.virtualMutLoan rfl rfl hr', hle', hp', Λ', hs'⟩
  | shrLoanRight hv hv' hfresh hinner _ ih =>
      subst hv; subst hv'
      obtain ⟨Q', β', τ', v', hr', hle', hp', Λ', hs'⟩ := ih hread
      exact ⟨.loan :: Q', β', τ', v',
        Read.shrLoan rfl rfl hr', hle', hp', Λ', hs'⟩
-/

set_option maxHeartbeats 1000000 in
theorem Subtype.mutLoanUnique {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    (huniq : v.MutLoanUnique) :
    v'.MutLoanUnique := by
  -- MIGRATION: structural uniqueness proof over the redesigned recursor.
  sorry
/-
  revert huniq
  apply hsub.brecOnly
  intro Γ Ω Λ v v' hsub below huniq
  cases below with
  | refl hv =>
      subst hv
      exact huniq
  | mutBorrow hv hv' hloan hle hp hcur _ ih =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr with
      | derefMutBorrow _ _ hr =>
          cases hr' with
          | derefMutBorrow _ _ hr' =>
              simp_all
              exact ih (fun h₀ h₁ =>
                (List.cons.inj (huniq
                  (Read.derefMutBorrow rfl rfl h₀)
                  (Read.derefMutBorrow rfl rfl h₁))).2) hr hr'
          | _ => simp_all
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr
      cases hr <;> simp_all
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr <;> cases hr' <;> simp_all
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      hinner hty _ ih _ _ =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr with
      | virtualMutLoan _ _ hr =>
          cases hr' with
          | virtualMutLoan _ _ hr' =>
              simp_all
              exact ih (fun h₀ h₁ =>
                (List.cons.inj (huniq
                  (Read.virtualMutLoan rfl rfl h₀)
                  (Read.virtualMutLoan rfl rfl h₁))).2) hr hr'
          | _ => simp_all
      | _ => simp_all
  | shrLoan hv hv' hle hinner _ ih =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr with
      | shrLoan _ _ hr =>
          cases hr' with
          | shrLoan _ _ hr' =>
              simp_all
              exact ih (fun h₀ h₁ =>
                (List.cons.inj (huniq
                  (Read.shrLoan rfl rfl h₀)
                  (Read.shrLoan rfl rfl h₁))).2) hr hr'
          | _ => simp_all
      | _ => simp_all
  | box hv hv' hinner _ ih =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr with
      | derefBox _ _ hr =>
          cases hr' with
          | derefBox _ _ hr' =>
              simp_all
              exact ih (fun h₀ h₁ =>
                (List.cons.inj (huniq
                  (Read.derefBox rfl rfl h₀)
                  (Read.derefBox rfl rfl h₁))).2) hr hr'
          | _ => simp_all
      | _ => simp_all
  | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr with
      | fieldFst hpair _ hr =>
          injection hpair with e₁ e₂
          subst e₁; subst e₂
          cases hr' with
          | fieldFst hpair' _ hr' =>
              injection hpair' with e₁ e₂
              subst e₁; subst e₂
              simp_all
              exact ih₁ (fun h₀ h₁ =>
                (List.cons.inj (huniq
                  (Read.fieldFst rfl rfl h₀)
                  (Read.fieldFst rfl rfl h₁))).2) hr hr'
          | fieldSnd hpair' _ hr' =>
              injection hpair' with e₁ e₂
              subst e₁; subst e₂
              obtain ⟨Q₀, δ, ρ_s, ρ_f, hr₀, hle, heq, hs⟩ :=
                h₁.mutLoanOrigin (α_s := α_s) (β := γ)
                  (τ'_s := τ_s) (τ'_f := τ_f) hr
              obtain ⟨Q₁, δ', ρ'_s, ρ'_f, hr₁, hle', heq', hs'⟩ :=
                h₂.mutLoanOrigin (α_s := α'_s) (β := γ')
                  (τ'_s := τ'_s) (τ'_f := τ'_f) hr'
              exact absurd (huniq
                (Read.fieldFst rfl rfl hr₀)
                (Read.fieldSnd rfl rfl hr₁)) (by simp)
          | _ => simp_all
      | fieldSnd hpair _ hr =>
          injection hpair with e₁ e₂
          subst e₁; subst e₂
          cases hr' with
          | fieldFst hpair' _ hr' =>
              injection hpair' with e₁ e₂
              subst e₁; subst e₂
              obtain ⟨Q₀, δ, ρ_s, ρ_f, hr₀, hle, heq, hs⟩ :=
                h₂.mutLoanOrigin (α_s := α_s) (β := γ)
                  (τ'_s := τ_s) (τ'_f := τ_f) hr
              obtain ⟨Q₁, δ', ρ'_s, ρ'_f, hr₁, hle', heq', hs'⟩ :=
                h₁.mutLoanOrigin (α_s := α'_s) (β := γ')
                  (τ'_s := τ'_s) (τ'_f := τ'_f) hr'
              exact absurd (huniq
                (Read.fieldSnd rfl rfl hr₀)
                (Read.fieldFst rfl rfl hr₁)) (by simp)
          | fieldSnd hpair' _ hr' =>
              injection hpair' with e₁ e₂
              subst e₁; subst e₂
              simp_all
              exact ih₂ (fun h₀ h₁ =>
                (List.cons.inj (huniq
                  (Read.fieldSnd rfl rfl h₀)
                  (Read.fieldSnd rfl rfl h₁))).2) hr hr'
          | _ => simp_all
      | _ => simp_all
  | bot hv hv' hinner hforget hto hp hc _ ih _ _ =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr with
      | bot _ _ hr =>
          cases hr' with
          | bot _ _ hr' =>
              simp_all
              exact ih hr hr'
          | _ => simp_all
      | _ => simp_all
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr
      cases hr <;> simp_all
  | botBotValue hv hv' hc hinner hforget hto hp hcompat _ ih _ _ =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr with
      | bot _ _ hr =>
          cases hr' with
          | bot _ _ hr' =>
              simp_all
              exact ih (fun h₀ h₁ =>
                (List.cons.inj (huniq
                  (Read.bot rfl rfl h₀)
                  (Read.bot rfl rfl h₁))).2) hr hr'
          | _ => simp_all
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty _ ih _ _ =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr with
      | virtualMutLoan _ _ hr =>
          cases hr' with
          | virtualMutLoan _ _ hr' =>
              simp_all
              exact ih hr hr'
          | _ => simp_all
      | _ => simp_all
  | shrLoanRight hv hv' hfresh hinner _ ih =>
      subst hv; subst hv'
      intro Q Q' k α_s γ α'_s γ' τ_s τ_f τ'_s τ'_f hr hr'
      cases hr with
      | shrLoan _ _ hr =>
          cases hr' with
          | shrLoan _ _ hr' =>
              simp_all
              exact ih hr hr'
          | _ => simp_all
      | _ => simp_all
-/

theorem Read.shrBorrow_ne_shrLoan {Q : BC.PathElems} {ℓ k : LoanId}
    {P : Projs} {α β : Lifetime} {τ : BC.Value} {v : Value}
    (h : Read (.shrBorrow ℓ P α τ) Q (.shrLoan k β v)) : False := by
  cases h with
  | base hQ he => simp_all
  | derefBox hv hP hr => simp_all
  | derefMutBorrow hv hP hr => simp_all
  | virtualMutLoan hv hP hr => simp_all
  | bot hv hP hr => simp_all
  | shrLoan hv hP hr => simp_all
  | fieldFst hv hP hr => simp_all
  | fieldSnd hv hP hr => simp_all

theorem Read.mutLoan_ne_shrLoan {Q : BC.PathElems} {ℓ k : LoanId}
    {α_s α β : Lifetime} {τ_s τ_f : BC.Value} {v : Value}
    (h : Read (.mutLoan ℓ α_s α τ_s τ_f) Q (.shrLoan k β v)) : False := by
  cases h with
  | base hQ he => simp_all
  | derefBox hv hP hr => simp_all
  | derefMutBorrow hv hP hr => simp_all
  | virtualMutLoan hv hP hr => simp_all
  | bot hv hP hr => simp_all
  | shrLoan hv hP hr => simp_all
  | fieldFst hv hP hr => simp_all
  | fieldSnd hv hP hr => simp_all

theorem Read.emptyBot_ne_shrLoan {Q : BC.PathElems} {k : LoanId}
    {β : Lifetime} {τ : BC.Value} {v : Value}
    (h : Read (.bot none τ) Q (.shrLoan k β v)) : False := by
  cases h with
  | base hQ he => simp_all
  | derefBox hv hP hr => simp_all
  | derefMutBorrow hv hP hr => simp_all
  | virtualMutLoan hv hP hr => simp_all
  | bot hv hP hr => simp_all
  | shrLoan hv hP hr => simp_all
  | fieldFst hv hP hr => simp_all
  | fieldSnd hv hP hr => simp_all

set_option maxHeartbeats 1000000 in
theorem Subtype.sharedLoanOriginOrFresh {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {β : Lifetime} {v_inner : Value}
    (hread : Read v' Q (.shrLoan ℓ β v_inner)) :
    (∃ Q₀ α v₀, Read v Q₀ (.shrLoan ℓ α v₀)) ∨ ℓ ∉ Λ := by
  -- MIGRATION: structural origin/freshness proof over the redesigned recursor.
  sorry
/-
  revert Q β v_inner
  apply hsub.brecOnly
  intro Γ Ω Λ v v' hsub below Q β v_inner hread
  cases below with
  | refl hv =>
      subst hv
      exact Or.inl ⟨Q, β, v_inner, hread⟩
  | mutBorrow hv hv' hloan hle hp hcur _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefMutBorrow _ _ hr =>
          simp_all
          rcases ih hr with ⟨Q₀, α, v₀, hr₀⟩ | hfresh
          · exact Or.inl ⟨.deref :: Q₀, α, v₀,
              Read.derefMutBorrow rfl rfl hr₀⟩
          · exact Or.inr hfresh
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      exact (Read.shrBorrow_ne_shrLoan hread).elim
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv; subst hv'
      exact (Read.mutLoan_ne_shrLoan hread).elim
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          rcases ih hr with ⟨Q₀, α, v₀, hr₀⟩ | hfresh
          · exact Or.inl ⟨.loan :: Q₀, α, v₀,
              Read.virtualMutLoan rfl rfl hr₀⟩
          · exact Or.inr hfresh
      | _ => simp_all
  | shrLoan hv hv' hle hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | base hQ he =>
          subst hQ
          injection he with hℓ hβ hv
          subst hℓ; subst hβ; subst hv
          exact Or.inl ⟨[], _, _, Read.base rfl rfl⟩
      | shrLoan _ _ hr =>
          simp_all
          rcases ih hr with ⟨Q₀, α, v₀, hr₀⟩ | hfresh
          · exact Or.inl ⟨.loan :: Q₀, α, v₀,
              Read.shrLoan rfl rfl hr₀⟩
          · exact Or.inr hfresh
      | _ => simp_all
  | box hv hv' hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          rcases ih hr with ⟨Q₀, α, v₀, hr₀⟩ | hfresh
          · exact Or.inl ⟨.deref :: Q₀, α, v₀,
              Read.derefBox rfl rfl hr₀⟩
          · exact Or.inr hfresh
      | _ => simp_all
  | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      cases hread with
      | fieldFst _ _ hr =>
          simp_all
          rcases ih₁ hr with ⟨Q₀, α, v₀, hr₀⟩ | hfresh
          · exact Or.inl ⟨.fst :: Q₀, α, v₀,
              Read.fieldFst rfl rfl hr₀⟩
          · exact Or.inr hfresh
      | fieldSnd _ _ hr =>
          simp_all
          rcases ih₂ hr with ⟨Q₀, α, v₀, hr₀⟩ | hfresh
          · exact Or.inl ⟨.snd :: Q₀, α, v₀,
              Read.fieldSnd rfl rfl hr₀⟩
          · exact Or.inr hfresh.1
      | _ => simp_all
  | bot hv hv' hinner hforget hto hp hc _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      exact (Read.emptyBot_ne_shrLoan hread).elim
  | botBotValue hv hv' hc hinner hforget hto hp hcompat _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          rcases ih hr with ⟨Q₀, α, v₀, hr₀⟩ | hfresh
          · exact Or.inl ⟨.bot :: Q₀, α, v₀,
              Read.bot rfl rfl hr₀⟩
          · exact Or.inr hfresh
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | shrLoanRight hv hv' hfresh hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | base hQ he =>
          subst hQ
          injection he with hℓ hβ hv
          subst hℓ; subst hβ; subst hv
          exact Or.inr hfresh
      | shrLoan _ _ hr =>
          simp_all
          rcases ih hr with ⟨Q₀, α, v₀, hr₀⟩ | hfresh'
          · exact Or.inl ⟨Q₀, α, v₀, hr₀⟩
          · exact Or.inr hfresh'.2
      | _ => simp_all
-/

theorem Read.sharedLoan_mem_loanSet {v : Value} {Q : BC.PathElems}
    {ℓ : LoanId} {α : Lifetime} {v_inner : Value}
    (hread : Read v Q (.shrLoan ℓ α v_inner)) :
    ℓ ∈ v.loanSet := by
  have hmem := hread.loans_subset ℓ (by simp [Value.loans])
  simpa [Value.loanSet] using hmem

set_option maxHeartbeats 1000000 in
theorem Subtype.sharedLoanUnique {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    (huniq : v.SharedLoanUnique) (hvalid : v.loanSet ⊆ Λ) :
    v'.SharedLoanUnique := by
  -- MIGRATION: structural shared-loan uniqueness proof.
  sorry
/-
  revert huniq hvalid
  apply hsub.brecOnly
  intro Γ Ω Λ v v' hsub below huniq hvalid
  cases below with
  | refl hv =>
      subst hv
      exact huniq
  | mutBorrow hv hv' hloan hle hp hcur _ ih =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      cases hr with
      | derefMutBorrow _ _ hr =>
          cases hr' with
          | derefMutBorrow _ _ hr' =>
              simp_all
              exact ih
                (fun h₀ h₁ =>
                  (List.cons.inj (huniq
                    (Read.derefMutBorrow rfl rfl h₀)
                    (Read.derefMutBorrow rfl rfl h₁))).2)
                (by
                  intro j hj
                  apply hvalid
                  exact Finset.mem_insert_of_mem hj)
                hr hr'
          | _ => simp_all
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr
      exact (Read.shrBorrow_ne_shrLoan hr).elim
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr
      exact (Read.mutLoan_ne_shrLoan hr).elim
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      hinner hty _ ih _ _ =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      cases hr with
      | virtualMutLoan _ _ hr =>
          cases hr' with
          | virtualMutLoan _ _ hr' =>
              simp_all
              exact ih
                (fun h₀ h₁ =>
                  (List.cons.inj (huniq
                    (Read.virtualMutLoan rfl rfl h₀)
                    (Read.virtualMutLoan rfl rfl h₁))).2)
                hr hr'
          | _ => simp_all
      | _ => simp_all
  | @shrLoan Λ v v' v_inner v'_inner k α β
      hv hv' hle hinner _ ih =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      have huniqInner : v_inner.SharedLoanUnique := by
        intro R R' j δ δ' w w' h₀ h₁
        exact (List.cons.inj (huniq
          (Read.shrLoan rfl rfl h₀)
          (Read.shrLoan rfl rfl h₁))).2
      have hvalidInner : v_inner.loanSet ⊆ Λ := by
        intro j hj
        exact hvalid (by
          rw [Value.loanSet_shrLoan]
          exact Finset.mem_insert.mpr (Or.inr hj))
      cases hr with
      | base hQ he =>
          subst hQ
          cases hr' with
          | base hQ' he' =>
              subst hQ'
              rfl
          | shrLoan hwrap _ hr' =>
              injection hwrap with _ _ ec
              subst ec
              injection he with eℓ eγ eu
              subst eℓ
              rcases hinner.sharedLoanOriginOrFresh hr' with
                ⟨Q₀, δ, w, hr₀⟩ | hfresh
              · exact absurd
                  (huniq (Read.base rfl rfl)
                    (Read.shrLoan rfl rfl hr₀))
                  (by simp)
              · exact absurd
                  (hvalid (by
                    rw [Value.loanSet_shrLoan]
                    simp)) hfresh
          | _ => simp_all
      | shrLoan hwrap hP hr =>
          injection hwrap with _ _ ec
          subst ec
          cases hr' with
          | base hQ' he' =>
              subst hQ'
              injection he' with eℓ eγ eu
              subst eℓ
              rcases hinner.sharedLoanOriginOrFresh hr with
                ⟨Q₀, δ, w, hr₀⟩ | hfresh
              · exact absurd
                  (huniq (Read.shrLoan rfl rfl hr₀)
                    (Read.base rfl rfl))
                  (by simp)
              · exact absurd
                  (hvalid (by
                    rw [Value.loanSet_shrLoan]
                    simp)) hfresh
          | shrLoan hwrap' hP' hr' =>
              injection hwrap' with _ _ ec
              subst ec
              have heq := (ih huniqInner hvalidInner) hr hr'
              rw [hP, hP', heq]
          | _ => simp_all
      | _ => simp_all
  | @box Λ v v' v_inner v'_inner hv hv' hinner _ ih =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      have huniqInner : v_inner.SharedLoanUnique := by
        intro R R' j δ δ' w w' h₀ h₁
        exact (List.cons.inj (huniq
          (Read.derefBox rfl rfl h₀)
          (Read.derefBox rfl rfl h₁))).2
      have hvalidInner : v_inner.loanSet ⊆ Λ := by
        simpa [Value.loanSet_box] using hvalid
      cases hr with
      | derefBox hbox hP hr =>
          injection hbox with e
          subst e
          cases hr' with
          | derefBox hbox' hP' hr' =>
              injection hbox' with e
              subst e
              have heq := (ih huniqInner hvalidInner) hr hr'
              rw [hP, hP', heq]
          | _ => simp_all
      | _ => simp_all
  | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      cases hr with
      | fieldFst hpair _ hr =>
          injection hpair with e₁ e₂
          subst e₁; subst e₂
          cases hr' with
          | fieldFst hpair' _ hr' =>
              injection hpair' with e₁ e₂
              subst e₁; subst e₂
              simp_all
              exact ih₁
                (fun h₀ h₁ =>
                  (List.cons.inj (huniq
                    (Read.fieldFst rfl rfl h₀)
                    (Read.fieldFst rfl rfl h₁))).2)
                (fun j hj => hvalid (Finset.mem_union_left _ hj))
                hr hr'
          | fieldSnd hpair' _ hr' =>
              injection hpair' with e₁ e₂
              subst e₁; subst e₂
              rcases h₂.sharedLoanOriginOrFresh hr' with
                ⟨Q₂, δ₂, w₂, hr₂⟩ | hfresh₂
              · rcases h₁.sharedLoanOriginOrFresh hr with
                  ⟨Q₁, δ₁, w₁, hr₁⟩ | hfresh₁
                · exact absurd
                    (huniq (Read.fieldFst rfl rfl hr₁)
                      (Read.fieldSnd rfl rfl hr₂))
                    (by simp)
                · exact absurd
                    (hvalid (by
                      rw [Value.loanSet_pair]
                      exact Finset.mem_union_right _
                        (Read.sharedLoan_mem_loanSet hr₂)))
                    hfresh₁
              · exact absurd
                  (Finset.mem_union_right Λ
                    (Read.sharedLoan_mem_loanSet hr))
                  hfresh₂
          | _ => simp_all
      | fieldSnd hpair _ hr =>
          injection hpair with e₁ e₂
          subst e₁; subst e₂
          cases hr' with
          | fieldFst hpair' _ hr' =>
              injection hpair' with e₁ e₂
              subst e₁; subst e₂
              rcases h₂.sharedLoanOriginOrFresh hr with
                ⟨Q₂, δ₂, w₂, hr₂⟩ | hfresh₂
              · rcases h₁.sharedLoanOriginOrFresh hr' with
                  ⟨Q₁, δ₁, w₁, hr₁⟩ | hfresh₁
                · exact absurd
                    (huniq (Read.fieldSnd rfl rfl hr₂)
                      (Read.fieldFst rfl rfl hr₁))
                    (by simp)
                · exact absurd
                    (hvalid (by
                      rw [Value.loanSet_pair]
                      exact Finset.mem_union_right _
                        (Read.sharedLoan_mem_loanSet hr₂)))
                    hfresh₁
              · exact absurd
                  (Finset.mem_union_right Λ
                    (Read.sharedLoan_mem_loanSet hr'))
                  hfresh₂
          | fieldSnd hpair' _ hr' =>
              injection hpair' with e₁ e₂
              subst e₁; subst e₂
              simp_all
              exact ih₂
                (fun h₀ h₁ =>
                  (List.cons.inj (huniq
                    (Read.fieldSnd rfl rfl h₀)
                    (Read.fieldSnd rfl rfl h₁))).2)
                (fun j hj => Finset.mem_union_left _
                  (hvalid (by
                    exact Finset.mem_union_right _ hj)))
                hr hr'
          | _ => simp_all
      | _ => simp_all
  | bot hv hv' hinner hforget hto hp hc _ ih _ _ =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      cases hr with
      | bot hbot hP hr =>
          injection hbot with e _
          injection e with e
          subst e
          cases hr' with
          | bot hbot' hP' hr' =>
              injection hbot' with e _
              injection e with e
              subst e
              have heq := (ih huniq hvalid) hr hr'
              rw [hP, hP', heq]
          | _ => simp_all
      | _ => simp_all
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr
      exact (Read.emptyBot_ne_shrLoan hr).elim
  | @botBotValue Λ v v' v_inner w_inner τ τ_b τ_w
      hv hv' hc hinner hforget hto hp hcompat _ ih _ _ =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      have huniqInner : v_inner.SharedLoanUnique := by
        intro R R' j δ δ' w w' h₀ h₁
        exact (List.cons.inj (huniq
          (Read.bot rfl rfl h₀)
          (Read.bot rfl rfl h₁))).2
      have hvalidInner : v_inner.loanSet ⊆ Λ := by
        simpa [Value.loanSet_bot_some] using hvalid
      cases hr with
      | bot hbot hP hr =>
          injection hbot with e _
          injection e with e
          subst e
          cases hr' with
          | bot hbot' hP' hr' =>
              injection hbot' with e _
              injection e with e
              subst e
              have heq := (ih huniqInner hvalidInner) hr hr'
              rw [hP, hP', heq]
          | _ => simp_all
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty _ ih _ _ =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      cases hr with
      | virtualMutLoan hwrap hP hr =>
          injection hwrap with _ _ ec _ _
          subst ec
          cases hr' with
          | virtualMutLoan hwrap' hP' hr' =>
              injection hwrap' with _ _ ec _ _
              subst ec
              have heq := (ih huniq hvalid) hr hr'
              rw [hP, hP', heq]
          | _ => simp_all
      | _ => simp_all
  | shrLoanRight hv hv' hfresh hinner _ ih =>
      subst hv; subst hv'
      intro Q Q' ℓ γ γ' u u' hr hr'
      cases hr with
      | base hQ he =>
          subst hQ
          injection he with eℓ eγ eu
          subst eℓ
          cases hr' with
          | base hQ' he' =>
              subst hQ'
              rfl
          | shrLoan hwrap _ hr' =>
              injection hwrap with _ _ ec
              subst ec
              rcases hinner.sharedLoanOriginOrFresh hr' with
                ⟨Q₀, δ, w, hr₀⟩ | hfresh'
              · exact absurd
                  (hvalid (Read.sharedLoan_mem_loanSet hr₀)) hfresh
              · exact absurd (Finset.mem_insert_self _ _) hfresh'
          | _ => simp_all
      | shrLoan hwrap hP hr =>
          injection hwrap with _ _ ec
          subst ec
          cases hr' with
          | base hQ' he' =>
              subst hQ'
              injection he' with eℓ eγ eu
              subst eℓ
              rcases hinner.sharedLoanOriginOrFresh hr with
                ⟨Q₀, δ, w, hr₀⟩ | hfresh'
              · exact absurd
                  (hvalid (Read.sharedLoan_mem_loanSet hr₀)) hfresh
              · exact absurd (Finset.mem_insert_self _ _) hfresh'
          | shrLoan hwrap' hP' hr' =>
              injection hwrap' with _ _ ec
              subst ec
              have heq := (ih huniq
                (fun j hj => Finset.mem_insert_of_mem (hvalid hj)))
                hr hr'
              rw [hP, hP', heq]
          | _ => simp_all
      | _ => simp_all
-/

set_option maxHeartbeats 1000000 in
theorem Subtype.mutBorrowUnique {Γ : LftCtx} {Ω : Env}
   {Λ : Finset LoanId} {v v' : Value}
   (hsub : Subtype Γ Ω Λ v v')
   (huniq : v.MutBorrowUnique) :
   v'.MutBorrowUnique := by
 -- MIGRATION: structural mutable-borrow uniqueness proof.
 sorry
/-
 revert huniq
 apply hsub.brecOnly
 intro Γ Ω Λ v v' hsub below huniq
 cases below with
 | refl hv =>
     subst hv
     exact huniq
 | mutBorrow hv hv' hloan hle hp hcur _ ih =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | base hQ he =>
         subst hQ
         cases hr' with
         | base hQ' he' =>
             subst hQ'
             rfl
         | derefMutBorrow hmb _ hr' =>
             injection hmb with _ _ _ ec
             subst ec
             injection he with eℓ eγ ep ec'
             subst eℓ
             obtain ⟨Q₀, δ, ρ_p, d, hr₀, hδ, hp₀, hs₀⟩ :=
               hcur.mutBorrowOrigin (β := γ') (τ'_p := σ'_p)
                 (v'_c := c') hr'
             have heq := huniq
               (Read.base rfl rfl)
               (Read.derefMutBorrow rfl rfl hr₀)
             exact absurd heq (by simp)
         | _ => simp_all
     | derefMutBorrow hmb _ hr =>
         injection hmb with _ _ _ ec
         subst ec
         cases hr' with
         | base hQ' he' =>
             subst hQ'
             injection he' with eℓ eγ ep ec'
             subst eℓ
             simp_all
             obtain ⟨Q₀, δ, ρ_p, d, hr₀, hδ, hp₀, hs₀⟩ :=
               hcur.mutBorrowOrigin (β := γ) (τ'_p := σ_p)
                 (v'_c := c) hr
             have heq := huniq
               (Read.derefMutBorrow rfl rfl hr₀)
               (Read.base rfl rfl)
             exact absurd heq (by simp)
         | derefMutBorrow _ _ hr' =>
             simp_all
             exact ih (fun h₀ h₁ =>
               (List.cons.inj (huniq
                 (Read.derefMutBorrow rfl rfl h₀)
                 (Read.derefMutBorrow rfl rfl h₁))).2) hr hr'
         | _ => simp_all
     | _ => simp_all
 | shrBorrow hv hv' hle hss =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr
     cases hr <;> simp_all
 | mutLoan hv hv' hle hs =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr
     cases hr <;> simp_all
 | virtualMutLoan hv hv' hle heq htarget hshared hfuture
     hinner hty _ ih _ _ =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | virtualMutLoan _ _ hr =>
         cases hr' with
         | virtualMutLoan _ _ hr' =>
             simp_all
             exact ih (fun h₀ h₁ =>
               (List.cons.inj (huniq
                 (Read.virtualMutLoan rfl rfl h₀)
                 (Read.virtualMutLoan rfl rfl h₁))).2) hr hr'
         | _ => simp_all
     | _ => simp_all
 | shrLoan hv hv' hle hinner _ ih =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | shrLoan _ _ hr =>
         cases hr' with
         | shrLoan _ _ hr' =>
             simp_all
             exact ih (fun h₀ h₁ =>
               (List.cons.inj (huniq
                 (Read.shrLoan rfl rfl h₀)
                 (Read.shrLoan rfl rfl h₁))).2) hr hr'
         | _ => simp_all
     | _ => simp_all
 | box hv hv' hinner _ ih =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | derefBox _ _ hr =>
         cases hr' with
         | derefBox _ _ hr' =>
             simp_all
             exact ih (fun h₀ h₁ =>
               (List.cons.inj (huniq
                 (Read.derefBox rfl rfl h₀)
                 (Read.derefBox rfl rfl h₁))).2) hr hr'
         | _ => simp_all
     | _ => simp_all
 | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | fieldFst hpair _ hr =>
         injection hpair with e₁ e₂
         subst e₁; subst e₂
         cases hr' with
         | fieldFst hpair' _ hr' =>
             injection hpair' with e₁ e₂
             subst e₁; subst e₂
             simp_all
             exact ih₁ (fun h₀ h₁ =>
               (List.cons.inj (huniq
                 (Read.fieldFst rfl rfl h₀)
                 (Read.fieldFst rfl rfl h₁))).2) hr hr'
         | fieldSnd hpair' _ hr' =>
             injection hpair' with e₁ e₂
             subst e₁; subst e₂
             obtain ⟨Q₀, δ, ρ_p, d, hr₀, hδ, hp₀, hs₀⟩ :=
               h₁.mutBorrowOrigin (β := γ) (τ'_p := σ_p)
                 (v'_c := c) hr
             obtain ⟨Q₁, δ', ρ'_p, d', hr₁, hδ', hp₁, hs₁⟩ :=
               h₂.mutBorrowOrigin (β := γ') (τ'_p := σ'_p)
                 (v'_c := c') hr'
             exact absurd (huniq
               (Read.fieldFst rfl rfl hr₀)
               (Read.fieldSnd rfl rfl hr₁)) (by simp)
         | _ => simp_all
     | fieldSnd hpair _ hr =>
         injection hpair with e₁ e₂
         subst e₁; subst e₂
         cases hr' with
         | fieldFst hpair' _ hr' =>
             injection hpair' with e₁ e₂
             subst e₁; subst e₂
             obtain ⟨Q₀, δ, ρ_p, d, hr₀, hδ, hp₀, hs₀⟩ :=
               h₂.mutBorrowOrigin (β := γ) (τ'_p := σ_p)
                 (v'_c := c) hr
             obtain ⟨Q₁, δ', ρ'_p, d', hr₁, hδ', hp₁, hs₁⟩ :=
               h₁.mutBorrowOrigin (β := γ') (τ'_p := σ'_p)
                 (v'_c := c') hr'
             exact absurd (huniq
               (Read.fieldSnd rfl rfl hr₀)
               (Read.fieldFst rfl rfl hr₁)) (by simp)
         | fieldSnd hpair' _ hr' =>
             injection hpair' with e₁ e₂
             subst e₁; subst e₂
             simp_all
             exact ih₂ (fun h₀ h₁ =>
               (List.cons.inj (huniq
                 (Read.fieldSnd rfl rfl h₀)
                 (Read.fieldSnd rfl rfl h₁))).2) hr hr'
         | _ => simp_all
     | _ => simp_all
 | bot hv hv' hinner hforget hto hp hc _ ih _ _ =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | bot _ _ hr =>
         cases hr' with
         | bot _ _ hr' =>
             simp_all
             exact ih hr hr'
         | _ => simp_all
     | _ => simp_all
 | botBotEmpty hv hv' hc =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr
     cases hr <;> simp_all
 | botBotValue hv hv' hc hinner hforget hto hp hcompat _ ih _ _ =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | bot _ _ hr =>
         cases hr' with
         | bot _ _ hr' =>
             simp_all
             exact ih (fun h₀ h₁ =>
               (List.cons.inj (huniq
                 (Read.bot rfl rfl h₀)
                 (Read.bot rfl rfl h₁))).2) hr hr'
         | _ => simp_all
     | _ => simp_all
 | mutLoanRight hv hv' hle hreg hshared hinner hty _ ih _ _ =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | virtualMutLoan _ _ hr =>
         cases hr' with
         | virtualMutLoan _ _ hr' =>
             simp_all
             exact ih hr hr'
         | _ => simp_all
     | _ => simp_all
 | shrLoanRight hv hv' hfresh hinner _ ih =>
     subst hv; subst hv'
     intro Q Q' ℓ γ γ' σ_p σ'_p c c' hr hr'
     cases hr with
     | shrLoan _ _ hr =>
         cases hr' with
         | shrLoan _ _ hr' =>
             simp_all
             exact ih hr hr'
         | _ => simp_all
     | _ => simp_all
-/

theorem Subtype.sharedBorrowOrigin {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    {Q : BC.PathElems} {ℓ : LoanId} {P : Projs} {α : Lifetime} {τ : BC.Value}
    (hread : Read v' Q (.shrBorrow ℓ P α τ)) :
    ∃ Q₀ α₀ τ₀,
      Read v Q₀ (.shrBorrow ℓ P α₀ τ₀) ∧
      BC.LftLe Γ α α₀ ∧
      BC.SharedSubtype Γ τ₀ τ := by
  -- INCOMPLETE PROOF: nested shared-borrow origins need the active killed context.
  sorry
/-
  revert Q α τ
  apply hsub.brecOnly
  intro Γ Ω Λ v v' hsub below Q α τ hread
  cases below with
  | refl hv =>
      subst hv
      exact ⟨Q, α, τ, hread, BC.LftLe.refl rfl, BC.SharedSubtype.refl rfl⟩
  | mutBorrow hv hv' hloan hle hp hcur _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefMutBorrow _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih hr
          exact ⟨.deref :: Q₀, α₀, τ₀,
            Read.derefMutBorrow rfl rfl hr₀, hle₀, hss₀⟩
      | _ => simp_all
  | shrBorrow hv hv' hle hss =>
      subst hv; subst hv'
      cases hread with
      | base hQ he =>
          subst hQ
          injection he with eℓ eP eα eτ
          subst eℓ; subst eP; subst eα; subst eτ
          exact ⟨[], _, _, Read.base rfl rfl, hle, hss⟩
      | _ => simp_all
  | mutLoan hv hv' hle heq htarget hfuture =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | virtualMutLoan hv hv' hle heq htarget hshared hfuture
      hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih hr
          exact ⟨.loan :: Q₀, α₀, τ₀,
            Read.virtualMutLoan rfl rfl hr₀, hle₀, hss₀⟩
      | _ => simp_all
  | shrLoan hv hv' hle hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih hr
          exact ⟨.loan :: Q₀, α₀, τ₀,
            Read.shrLoan rfl rfl hr₀, hle₀, hss₀⟩
      | _ => simp_all
  | box hv hv' hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | derefBox _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih hr
          exact ⟨.deref :: Q₀, α₀, τ₀,
            Read.derefBox rfl rfl hr₀, hle₀, hss₀⟩
      | _ => simp_all
  | pair hv hv' h₁ h₂ _ ih₁ _ ih₂ =>
      subst hv; subst hv'
      cases hread with
      | fieldFst _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih₁ hr
          exact ⟨.fst :: Q₀, α₀, τ₀,
            Read.fieldFst rfl rfl hr₀, hle₀, hss₀⟩
      | fieldSnd _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih₂ hr
          exact ⟨.snd :: Q₀, α₀, τ₀,
            Read.fieldSnd rfl rfl hr₀, hle₀, hss₀⟩
      | _ => simp_all
  | bot hv hv' hinner hforget hto hp hc _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih hr
          exact ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩
      | _ => simp_all
  | botBotEmpty hv hv' hc =>
      subst hv; subst hv'
      cases hread <;> simp_all
  | botBotValue hv hv' hc hinner hforget hto hp hcompat _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | bot _ _ hr =>
          simp_all
          obtain ⟨Q₀, α₀, τ₀, hr₀, hle₀, hss₀⟩ := ih hr
          exact ⟨.bot :: Q₀, α₀, τ₀,
            Read.bot rfl rfl hr₀, hle₀, hss₀⟩
      | _ => simp_all
  | mutLoanRight hv hv' hle hreg hshared hinner hty _ ih _ _ =>
      subst hv; subst hv'
      cases hread with
      | virtualMutLoan _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
  | shrLoanRight hv hv' hfresh hinner _ ih =>
      subst hv; subst hv'
      cases hread with
      | shrLoan _ _ hr =>
          simp_all
          exact ih hr
      | _ => simp_all
-/

theorem Subtype.sharedBorrowLinked {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Ω Λ v v')
    (hlinked : v.SharedBorrowLinked Γ Ω) :
    v'.SharedBorrowLinked Γ Ω := by
  intro Q ℓ P α τ hread
  obtain ⟨Q₀, α₀, τ₀, hread₀, hle, hss⟩ :=
    hsub.sharedBorrowOrigin hread
  obtain ⟨π_l, π', β, v_l, v_a, hEl, hle₀, hpe, hrel⟩ :=
    hlinked hread₀
  exact ⟨π_l, π', β, v_l, v_a, hEl, BC.LftLe.trans hle hle₀,
    hpe.deref_mono hle,
    SharedSubtypeVT.trans hrel hss⟩

theorem Env.WellFormedAndLive.sharedBorrowLinked_of_envRead {Γ : LftCtx} {Ω : Env}
    {π : BC.Path} {v : Value}
    (hwf : Env.WellFormedAndLive Γ Ω) (hread : EnvRead Ω π v) :
    v.SharedBorrowLinked Γ Ω := by
  intro Q ℓ P α τ hr
  obtain ⟨π_l, π', β, v_l, v_a, hEl, hdisj, hle, hpe, hrel⟩ :=
    hwf.sbToSl (hread.append hr)
  exact ⟨π_l, π', β, v_l, v_a, hEl, hle, hpe, hrel.1⟩

end BorrowCheck.LLBCA

-/
