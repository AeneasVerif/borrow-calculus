module

public import BorrowCheck.LLBCA.Proofs.RetargetLinks

/-!
# Exact origins of the pinned mutable borrows of a subtyping target

Proof-only (`reports/bc3-hcs-design-v17.md` R27.9 §4, `Env.PmbAnchorsHidden`; `reports/bc3-refute-r272.md`
F6). `Subtype-PinnedMutableBorrow` keeps the initial lifetime and the content of a pinned mutable borrow,
and no other subtyping rule creates one. Hence every pinned mutable borrow of a subtyping target comes
from a pinned mutable borrow of the source **with the same loan, initial lifetime, initial view and
content** (`Subtype.pmbExactOrigins`). The proof is the one of `Subtype.pinnedMutBorrowOrigins`
(`RetargetLinks.lean`), whose conclusion forgets the initial lifetime and the content.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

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

/-- Every pinned mutable borrow of `target` comes from a pinned mutable borrow of `source` with
    the same loan, initial lifetime, initial view and content. -/
structure Value.PmbExactOrigins
    (source target : Value) : Prop where
  read : ∀ {Q : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value},
    Read target Q (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) →
    ∃ (Q₀ : PathElems) (β₀ : Lifetime) (β'_c : Option Lifetime) (σ_p σ_c : BC.Ty) (w_c : Value),
      Read source Q₀ (.pinnedMutBorrow ℓ β₀ β'_c τ_p_0 σ_p σ_c w_c) ∧
      (β₀ = α₀ ∧ w_c = v_c)

private theorem Value.PmbExactOrigins.refl {v : Value} :
    v.PmbExactOrigins v := by
  constructor
  intro Q ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hread
  exact ⟨Q, α₀, β_c, τ_p, τ_c, v_c, hread, rfl, rfl⟩

private theorem Value.PmbExactOrigins.trans
    {v₀ v₁ v₂ : Value}
    (h₀₁ : v₀.PmbExactOrigins v₁)
    (h₁₂ : v₁.PmbExactOrigins v₂) :
    v₀.PmbExactOrigins v₂ := by
  constructor
  intro Q₂ ℓ α₀ β_c α τ_p_0 τ_p v_c hread₂
  obtain ⟨Q₁, β₀, β'_c, β, σ_p, w_c, hread₁, rfl, rfl⟩ := h₁₂.read hread₂
  obtain ⟨Q₀, γ₀, γ_c, γ, ρ_p, u_c, hread₀, rfl, rfl⟩ := h₀₁.read hread₁
  exact ⟨Q₀, γ₀, γ_c, γ, ρ_p, u_c, hread₀, rfl, rfl⟩

theorem Value.PmbExactOrigins.chain
    {vl : List Value} {n : Nat} {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.PmbExactOrigins
        (vl[i]?.getD default)
        (vl[i + 1]?.getD default)) :
    source.PmbExactOrigins target := by
  have hstart : vl[0]?.getD default = source := by
    simp [hfirst]
  have hend : vl[n]?.getD default = target := by
    simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      source.PmbExactOrigins (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact Value.PmbExactOrigins.refl
    | succ i ih =>
        have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        exact Value.PmbExactOrigins.trans
          (ih hi') (hsteps i hlt)
  have hresult := hprefix n (Nat.le_refl n)
  rw [hend] at hresult
  exact hresult

private theorem Value.PmbExactOrigins.loanWrap {S T c c' : Value}
    (hS : S.childAt .loan = some c)
    (hT : ∀ e, T.childAt e = if e = .loan then some c' else none)
    (hroot : ∀ ℓ α₀ β_c α p₀ p v, T ≠ .pinnedMutBorrow ℓ α₀ β_c α p₀ p v)
    (h : c.PmbExactOrigins c') : S.PmbExactOrigins T := by
  constructor
  intro Q ℓ α₀ β_c α p₀ p v hr
  rcases hr.single_child (Value.single_child_of_equations hT) with ⟨hQ, he⟩ | ⟨Q, rfl, hi⟩
  · exact (hroot _ _ _ _ _ _ _ he).elim
  · obtain ⟨Q', β₀, _, β, p', v', hr', hb⟩ := h.read hi
    exact ⟨.loan :: Q', β₀, _, β, p', v', Read.cons_iff.mpr ⟨c, hS, hr'⟩, hb⟩

private theorem Value.PmbExactOrigins.loanLeft {S c T : Value}
    (hS : S.childAt .loan = some c) (h : c.PmbExactOrigins T) : S.PmbExactOrigins T := by
  constructor
  intro Q ℓ α₀ β_c α p₀ p v hr
  obtain ⟨Q', β₀, _, β, p', v', hr', hb⟩ := h.read hr
  exact ⟨.loan :: Q', β₀, _, β, p', v', Read.cons_iff.mpr ⟨c, hS, hr'⟩, hb⟩

private theorem Value.PmbExactOrigins.loanRight {S T c : Value}
    (hT : ∀ e, T.childAt e = if e = .loan then some c else none)
    (hroot : ∀ ℓ α₀ β_c α p₀ p v, T ≠ .pinnedMutBorrow ℓ α₀ β_c α p₀ p v)
    (h : S.PmbExactOrigins c) : S.PmbExactOrigins T := by
  constructor
  intro Q ℓ α₀ β_c α p₀ p v hr
  rcases hr.single_child (Value.single_child_of_equations hT) with ⟨hQ, he⟩ | ⟨Q, rfl, hi⟩
  · exact (hroot _ _ _ _ _ _ _ he).elim
  · obtain ⟨Q', β₀, _, β, p', v', hr', hb⟩ := h.read hi
    exact ⟨Q', β₀, _, β, p', v', hr', hb⟩

private theorem Value.PmbExactOrigins.sameChildren
    {S T : Value} (hc : ∀ e, S.childAt e = T.childAt e)
    (hroot : ∀ ℓ α₀ β_c p₀ p c v_c, T ≠ .pinnedMutBorrow ℓ α₀ β_c p₀ p c v_c) :
    S.PmbExactOrigins T := by
  constructor
  intro Q ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
  cases Q with
  | nil => exact (hroot _ _ _ _ _ _ _ (Read.det hr (Read.base rfl rfl)).symm).elim
  | cons e Q =>
      obtain ⟨c, hcT, hr'⟩ := Read.cons_iff.mp hr
      exact (Value.PmbExactOrigins.refl (v := S)).read
        (Read.cons_iff.mpr ⟨c, (hc e).trans hcT, hr'⟩)

theorem Subtype.pmbExactOrigins {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v') :
    v.PmbExactOrigins v' := by
  apply Subtype.rec (t := hsub)
    (motive := fun _ _ source target _ =>
      source.PmbExactOrigins target)
  case literalValue | symbolicElim | symbolicSubtype | fnPtr =>
    intros
    subst_vars
    constructor
    intro Q ℓ α₀ β_c α p₀ p c hr
    exact (hr.no_owned_read_of_loanFree rfl (by simp [Value.loans])).elim
  case ifThenElse =>
    intros
    subst_vars
    rename_i ih
    constructor
    intro Q ℓ α₀ β_c α p₀ p c hr
    obtain ⟨Q, rfl, hi⟩ := hr.ifThenElse_payload (by intro he; cases he)
    obtain ⟨Q₀, β₀, _, β, p₀, c₀, hr₀, hb⟩ := ih.read hi
    exact ⟨.ifThenElse :: Q₀, β₀, _, β, p₀, c₀, .ifThenElse rfl rfl hr₀, hb⟩
  case resLoan =>
    intros
    subst_vars
    rename_i ih
    apply Value.PmbExactOrigins.loanWrap
    · rfl
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih
  case activatedResLoan | activatedResBorrow =>
    intros
    subst_vars
    rename_i ih
    apply Value.PmbExactOrigins.loanWrap
    · rfl
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih
  case cyclicResLoan =>
    intros
    subst_vars
    apply Value.PmbExactOrigins.loanWrap
    · rfl
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact .refl
  case resBorrow | cyclicResBorrow =>
    intros
    subst_vars
    constructor
    intro Q ℓ α₀ β_c α p₀ p c hr
    cases Q with
    | nil => have he := hr.det (.base rfl rfl); cases he
    | cons e Q =>
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        cases e with
        | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  case activatedResLoanLeft | activatedResBorrowLeft =>
    intros
    subst_vars
    rename_i ih
    apply Value.PmbExactOrigins.loanLeft
    · rfl
    · exact ih
  case activatedResLoanRight | activatedResBorrowRight =>
    intros
    subst_vars
    apply Value.PmbExactOrigins.loanRight
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact .refl
  case refl =>
    intro Α Λ source target heq
    subst target
    exact Value.PmbExactOrigins.refl
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
    exact ih₀₁.trans ih₁₂
  case mutBorrow =>
    intro Α Λ source target ℓ α₀ α β τ_p_0 τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih
    subst source
    subst target
    constructor
    intro Q k γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, δ₀, _, δ, ρ_p, u,
              Read.derefMutBorrow rfl rfl hread₀,
              hbranches⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrow =>
    intro Α Λ source target α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v?
      hsource htarget hle hp hc
    subst source
    subst target
    exact Value.PmbExactOrigins.sameChildren (fun e => Value.childAt_deadMutBorrow_eq e)
      (fun _ _ _ _ _ _ _ h => by cases h)
  case shrBorrow =>
    intro Α Λ source target ℓ α₀ τ₀ α β τ τ'
      hsource htarget hle hshared
    subst source
    subst target
    constructor
    intro Q k γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrow =>
    intro Α Λ source target α β τ₀ τ τ' v?
      hsource htarget hle hshared
    subst source
    subst target
    exact Value.PmbExactOrigins.sameChildren (fun e => Value.childAt_deadShrBorrow_eq e)
      (fun _ _ _ _ _ _ _ h => by cases h)
  case deadMutBorrowValue =>
    intro Α Λ source target inner inner' aS aT tp0 tp tp' tc0 tc tc'
      hsource htarget hα hp hc hinner hforget htype ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.bot :: Q₀, β₀, _, β, σ_p, u,
              Read.deadMutBorrow rfl rfl hread₀, hbranches⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrowValue =>
    intro Α Λ source target inner inner' aS aT t0 t t'
      hsource htarget hα hs hinner hforget htype ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.bot :: Q₀, β₀, _, β, σ_p, u,
              Read.deadShrBorrow rfl rfl hread₀, hbranches⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case mutBorrowDeadRight =>
    intro Α Λ source target inner' α' τ_p' τ_c'
      htarget hdead hinner hforget hpc hcompat ih
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrBorrowDeadRight =>
    intro Α Λ source target inner' α' τ'
      htarget hdead hinner hforget hcompat ih
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case mutLoan =>
    intro Α Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead
    subst source
    subst target
    constructor
    intro Q k γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoan =>
    intro Α Λ source target inner inner' α₀ α β τ_f
      τs τs' hsource htarget hle hprefix hinner
      hseq hbase hforget ih
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ₀, _, δ, ρ_p, u,
              Read.virtualMutLoan rfl rfl hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoan =>
    intro Α Λ source target inner inner' α β
      hsource htarget hle hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ₀, _, δ, ρ_p, u,
              Read.fakeMutLoan rfl rfl hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih
    subst source
    constructor
    intro Q ℓ γ₀ β_c γ pin σ_p w hread
    obtain ⟨hfirst', hlast', ih'⟩ :=
      listChain_getD hlen hfirst hlast ih
    have hchain : inner.PmbExactOrigins target :=
      Value.PmbExactOrigins.chain hfirst' hlast' ih'
    obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
      hchain.read hread
    exact ⟨.loan :: Q₀, δ₀, _, δ, ρ_p, u,
      Read.virtualMutLoan rfl rfl hread₀, hbranches⟩
  case fakeMutLoanDeadLeft =>
    intro Α Λ source target inner α hsource hdead hinner ih
    subst source
    constructor
    intro Q ℓ γ₀ β_c γ pin σ_p w hread
    obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
      ih.read hread
    exact ⟨.loan :: Q₀, δ₀, _, δ, ρ_p, u,
      Read.fakeMutLoan rfl rfl hread₀, hbranches⟩
  case shrLoan =>
    intro Α Λ source target inner inner' vis vis' ℓ α β
      hsource htarget hle hguard hinner ih
    subst source
    subst target
    constructor
    intro Q k γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ₀, _, δ, ρ_p, u,
              Read.shrLoan rfl rfl hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanDeadLeft =>
    intro Α Λ source target inner vis ℓ α
      hsource hdead hinner ih
    subst source
    constructor
    intro Q k γ₀ β_c γ pin σ_p w hread
    obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
      ih.read hread
    exact ⟨.loan :: Q₀, δ₀, _, δ, ρ_p, u,
      Read.shrLoan rfl rfl hread₀, hbranches⟩
  case box =>
    intro Α Λ source target inner inner'
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, β₀, _, β, σ_p, u,
              Read.derefBox rfl rfl hread₀,
              hbranches⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case tuple =>
    intro Α Λ source target vs vs' hsource htarget hlen
      hcomponents ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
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
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, β₀, _, β, σ_p, u,
              Read.fieldTuple rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              hbranches⟩
  case variants =>
    intro Α Λ source target T T_d n τs τs' vs vs' V V' σ hsource htarget hT₀ hlenτ₀ harity₀ hτs₀
      hVV₀ hV'₀ hnone hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hcomponents ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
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
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, β₀, _, β, σ_p, u,
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              hbranches⟩
  case consVariants =>
    intro Α Λ source target T T_d n τs vs vs' V hsource htarget hT hn hV hnone hlen hcomponents ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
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
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, β₀, _, β, σ_p, u,
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              hbranches⟩
  case variantsCons =>
    intro Α Λ source target T T_d n τs vs vs' V hsource htarget hT hn hV hlen hcomponents ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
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
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, β₀, _, β, σ_p, u,
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              hbranches⟩
  case variantsAdt =>
    intro Α Λ source target T T_d n τs τs' αs' σ vs vs' V hsource htarget hlenτ' hcompat' hlen
      hcomponents hT hα hn hex hσ htyped ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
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
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, β₀, _, β, σ_p, u,
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              hbranches⟩
  case adt =>
    intro Α Λ source target T n cns cns' βs βs' τs_b τs_c vs vs' ηs ζ ζ' φ φ'
      hsource htarget hshape hshape' hlenτ hcompτ hargs hη hφ hζ hex hlen hcomponents hfields ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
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
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, β₀, _, β, σ_p, u,
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              hbranches⟩
  case bot =>
    intro Α Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotEmpty =>
    intro Α Λ source target τ τ'
      hsource htarget hcompat
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotValue =>
    intro Α Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.bot :: Q₀, β₀, _, β, σ_p, u,
              Read.bot rfl rfl hread₀, hbranches⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanRight =>
    intro Α Λ source target inner inner' α τ_f τs
      hsource htarget hlive hinner hforget hbase hseq ih
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, δ₀, _, δ, ρ_p, u,
              hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoanRight =>
    intro Α Λ source target inner inner' α
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, δ₀, _, δ, ρ_p, u,
              hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanRight =>
    intro Α Λ source target inner inner' vis ℓ α
      hsource htarget hfresh hfreshSource hguard hinner ih
    subst source
    subst target
    constructor
    intro Q k γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, δ₀, _, δ, ρ_p, u,
              hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case cyclicMutBorrow =>
    /- A cyclic mutable borrow is entered through `cycle`, exactly as an
       ordinary mutable borrow is entered through `deref`. -/
    intro Α Λ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc
    subst source
    subst target
    /- The retained value is unchanged by `Subtype-CyclicMutableBorrow`, so the
       sub-result is reflexivity rather than an induction hypothesis. -/
    have ih : Value.PmbExactOrigins v_c v_c := Value.PmbExactOrigins.refl
    constructor
    intro Q k γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.cycle :: Q₀, δ₀, _, δ, ρ_p, u,
              Read.cyclicMutBorrow rfl rfl hread₀,
              hbranches⟩
        | field _ => simp [Value.childAt] at hchild
  case pinnedMutBorrow =>
    intro Α Λ source target ℓ α₀ β_c β'_c τ_p_0 τ_p τ'_p τ_c τ'_c v_c
      hsource htarget hβ hp hc
    subst source
    subst target
    /- The retained value is unchanged by `Subtype-PinnedMutableBorrow`, so the
       sub-result is reflexivity rather than an induction hypothesis. -/
    have ih : Value.PmbExactOrigins v_c v_c := Value.PmbExactOrigins.refl
    constructor
    intro Q k γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hℓ hα₀ hp₀ hp hc hw
        subst_vars
        exact ⟨[], γ₀, _, τ_p, τ_c, w, Read.base rfl rfl, rfl, rfl⟩
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, δ₀, _, δ, ρ_p, u,
              Read.pinnedMutBorrow rfl rfl hread₀,
              hbranches⟩
        | field _ => simp [Value.childAt] at hchild
  case cyclicMutLoan =>
    /- A cyclic mutable loan is a leaf, exactly like an ordinary mutable loan,
       and it is not a mutable loan/borrow/shared loan, so every read is
       refuted. -/
    intro Α Λ source target vis vis' ℓ Α_c α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead
    subst source
    subst target
    constructor
    intro Q k γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        simp [Value.childAt] at hchild

end BorrowCheck.LLBCA

end
