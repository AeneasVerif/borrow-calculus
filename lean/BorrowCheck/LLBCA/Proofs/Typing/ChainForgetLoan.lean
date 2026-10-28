module

public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetBox
public import BorrowCheck.BC.Proofs.ExtLiveLoan
public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.BC.Proofs.ExtMonoMu

@[expose] public section

/-!
# The `chain_forget` head decompositions at loans (D-N3)

Unlike a box, a loan head needs no simulation of the chain: wrapping a type in a mutable loan
(ExtSubtype-MutableLoan-Same) or a shared loan (ExtSubtype-SharedLoan-Right) is itself a step,
which binds nothing in `ext(Γ₀)`. Prefixing it to the chain of a `chain_forget` of the loan
gives a `chain_forget` of its content, at the same `μ^?` and `inside`; for a shared loan, the
enclosing shared-loan set is then enlarged by the loan's lifetime (the set `insert β Α` at which
Forgettable-SharedLoan checks the content).

Outside a mutable borrow, the side conditions of the loan rules come from the chain: no chain
removes a loan that blocks forgettability (`FalseBlock`: a mutable or reserved loan of a live
lifetime, or a shared loan of a live lifetime below no lifetime of the enclosing shared-loan set,
on the loan spine), which extends `BC.ExtSubtype.liveLoanSpine` to shared loans.

Proof-only. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### Prefixing a loan wrapper -/

/-- **The `chain_forget` decomposition at a mutable-loan head**: prefix ExtSubtype-MutableLoan-
    Same (`σ ≤ mutLoan β σ`, binding nothing). -/
theorem chainForget.of_mutLoan_ext {Γ₀ : BC.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y : Multiset Lifetime} {inside : Bool} {β : Option Lifetime} {σ : BC.Value}
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside (.mutLoan β σ)) :
    chainForget D Δ (.ext Γ₀) μ Α Y inside σ := by
  obtain ⟨Y₁, X, τ', hY, hc, hch, hf⟩ := h
  refine ⟨Y₁, X, τ', hY, hc, Chain.cons ?_ hch, hf⟩
  refine .mutLoanSame rfl rfl (BC.ExtLftCtx.notForbidden_ext _ _) ?_
  rw [BC.ExtLftCtx.seal_ext]
  exact BC.ExtSubtype.refl_ext σ

/-- **The `chain_forget` decomposition at a shared-loan head**: prefix ExtSubtype-SharedLoan-
    Right (`σ ≤ shrLoan β σ`, binding nothing), then enlarge the enclosing shared-loan set by
    the loan's lifetime. -/
theorem chainForget.of_shrLoan_ext {Γ₀ : BC.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y : Multiset Lifetime} {inside : Bool} {β : Option Lifetime} {σ : BC.Value}
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside (.shrLoan β σ)) :
    chainForget D Δ (.ext Γ₀) μ (insert β Α) Y inside σ := by
  have hpre : chainForget D Δ (.ext Γ₀) μ Α Y inside σ := by
    obtain ⟨Y₁, X, τ', hY, hc, hch, hf⟩ := h
    refine ⟨Y₁, X, τ', hY, hc, Chain.cons ?_ hch, hf⟩
    refine .shrLoanRight rfl rfl (BC.ExtLftCtx.notForbidden_ext _ _) ?_
    rw [BC.ExtLftCtx.restrict_ext]
    exact BC.ExtSubtype.refl_ext σ
  exact chainForget.change_alpha_core (S := Y.toFinset) hpre
    (.of_kept fun γ hγ => Or.inr (Finset.mem_insert_of_mem hγ))
    (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext])
    (fun _ ha => Multiset.mem_toFinset.mpr ha)

/-! ### Loans blocking forgettability outside a mutable borrow -/

/-- A loan on the loan spine of `v` (at the root, or inside the content of a mutable loan, the
    payload of a shared loan, or the future of a reserved loan) that blocks extended
    forgettability outside a mutable borrow, at the enclosing shared-loan set `Α`: a mutable or
    reserved loan of a live lifetime, or a shared loan of a live lifetime below no lifetime of
    `Α`. Below a shared loan the set grows by the loan's lifetime. Proof-only. -/
inductive FalseBlock (Γ : BC.LftCtx) : BC.LftSet → BC.Value → Prop where
  | mutLoanLive {Α : BC.LftSet} {v τ : BC.Value} {β : Option Lifetime} :
      v = .mutLoan β τ → ¬ BC.LftDead Γ β → FalseBlock Γ Α v
  | mutLoanInner {Α : BC.LftSet} {v τ : BC.Value} {β : Option Lifetime} :
      v = .mutLoan β τ → FalseBlock Γ Α τ → FalseBlock Γ Α v
  | resLoanLive {Α : BC.LftSet} {v τ_p τ_c τ_f : BC.Value} {α β : Option Lifetime} :
      v = .resLoan α τ_p τ_c β τ_f → ¬ BC.LftDead Γ β → FalseBlock Γ Α v
  | resLoanInner {Α : BC.LftSet} {v τ_p τ_c τ_f : BC.Value} {α β : Option Lifetime} :
      v = .resLoan α τ_p τ_c β τ_f → FalseBlock Γ Α τ_f → FalseBlock Γ Α v
  | shrLoanBad {Α : BC.LftSet} {v τ : BC.Value} {β : Option Lifetime} :
      v = .shrLoan β τ → ¬ BC.LftDead Γ β → (∀ γ ∈ Α, ¬ BC.LftLe Γ β γ) → FalseBlock Γ Α v
  | shrLoanInner {Α : BC.LftSet} {v τ : BC.Value} {β : Option Lifetime} :
      v = .shrLoan β τ → FalseBlock Γ (insert β Α) τ → FalseBlock Γ Α v

/-- Every lifetime of `Α'` is dead or below a lifetime of `Α`. Proof-only. -/
def LftSetCovered (Γ : BC.LftCtx) (Α' Α : BC.LftSet) : Prop :=
  ∀ γ' ∈ Α', BC.LftDead Γ γ' ∨ ∃ γ ∈ Α, BC.LftLe Γ γ' γ

namespace LftSetCovered

variable {Γ : BC.LftCtx}

theorem of_subset {Α' Α : BC.LftSet} (h : Α' ⊆ Α) : LftSetCovered Γ Α' Α :=
  fun γ hγ => Or.inr ⟨γ, h hγ, .refl rfl⟩

theorem insert {Α' Α : BC.LftSet} (h : LftSetCovered Γ Α' Α) (β : Option Lifetime) :
    LftSetCovered Γ (Insert.insert β Α') (Insert.insert β Α) := by
  intro γ hγ
  rcases Finset.mem_insert.mp hγ with rfl | hγ
  case inl => exact Or.inr ⟨γ, Finset.mem_insert_self _ _, .refl rfl⟩
  case inr =>
    rcases h γ hγ with hd | ⟨δ, hδ, hle⟩
    case inl => exact Or.inl hd
    case inr => exact Or.inr ⟨δ, Finset.mem_insert_of_mem hδ, hle⟩

/-- A lifetime that is dead or below a lifetime of `Α` may join `Α`. -/
theorem insert_good {Α : BC.LftSet} {β : Option Lifetime}
    (hβ : BC.LftDead Γ β ∨ ∃ γ ∈ Α, BC.LftLe Γ β γ) :
    LftSetCovered Γ (Insert.insert β Α) Α := by
  intro γ hγ
  rcases Finset.mem_insert.mp hγ with rfl | hγ
  case inl => exact hβ
  case inr => exact Or.inr ⟨γ, hγ, .refl rfl⟩

end LftSetCovered

namespace FalseBlock

variable {Γ : BC.LftCtx}

theorem isLoanHead {Α : BC.LftSet} {v : BC.Value} (h : FalseBlock Γ Α v) : v.IsLoanHead := by
  cases h with
  | mutLoanLive he _ => subst he; trivial
  | mutLoanInner he _ => subst he; trivial
  | resLoanLive he _ => subst he; trivial
  | resLoanInner he _ => subst he; trivial
  | shrLoanBad he _ _ => subst he; trivial
  | shrLoanInner he _ => subst he; trivial

/-- A blocking loan stays blocking at an enclosing shared-loan set whose lifetimes are covered
    by the original one. -/
theorem covered {Α Α' : BC.LftSet} {v : BC.Value} (h : FalseBlock Γ Α v)
    (hc : LftSetCovered Γ Α' Α) : FalseBlock Γ Α' v := by
  induction h generalizing Α' with
  | mutLoanLive he hl => exact .mutLoanLive he hl
  | mutLoanInner he _ ih => exact .mutLoanInner he (ih hc)
  | resLoanLive he hl => exact .resLoanLive he hl
  | resLoanInner he _ ih => exact .resLoanInner he (ih hc)
  | shrLoanBad he hl hnb =>
    refine .shrLoanBad he hl (fun γ' hγ' hle => ?_)
    rcases hc γ' hγ' with hd | ⟨γ, hγ, hle'⟩
    case inl => exact hl (hd.leDead hle)
    case inr => exact hnb γ hγ (.trans hle hle')
  | shrLoanInner he _ ih => exact .shrLoanInner he (ih (hc.insert _))

theorem mutLoan_inv {Α : BC.LftSet} {β : Option Lifetime} {τ : BC.Value}
    (h : FalseBlock Γ Α (.mutLoan β τ)) : ¬ BC.LftDead Γ β ∨ FalseBlock Γ Α τ := by
  cases h with
  | mutLoanLive he hl =>
    injection he with hβ _
    rw [BC.LftVar.monadLift_inj] at hβ
    subst hβ
    exact Or.inl hl
  | mutLoanInner he hi =>
    injection he with _ hτ
    subst hτ
    exact Or.inr hi
  | resLoanLive he _ => cases he
  | resLoanInner he _ => cases he
  | shrLoanBad he _ _ => cases he
  | shrLoanInner he _ => cases he

theorem resLoan_inv {Α : BC.LftSet} {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value}
    (h : FalseBlock Γ Α (.resLoan α τ_p τ_c β τ_f)) :
    ¬ BC.LftDead Γ β ∨ FalseBlock Γ Α τ_f := by
  cases h with
  | resLoanLive he hl =>
    injection he with _ _ _ hβ _
    rw [BC.LftVar.monadLift_inj] at hβ
    subst hβ
    exact Or.inl hl
  | resLoanInner he hi =>
    injection he with _ _ _ _ hτ
    subst hτ
    exact Or.inr hi
  | mutLoanLive he _ => cases he
  | mutLoanInner he _ => cases he
  | shrLoanBad he _ _ => cases he
  | shrLoanInner he _ => cases he

theorem shrLoan_inv {Α : BC.LftSet} {β : Option Lifetime} {τ : BC.Value}
    (h : FalseBlock Γ Α (.shrLoan β τ)) :
    (¬ BC.LftDead Γ β ∧ ∀ γ ∈ Α, ¬ BC.LftLe Γ β γ) ∨ FalseBlock Γ (insert β Α) τ := by
  cases h with
  | shrLoanBad he hl hnb =>
    injection he with hβ _
    rw [BC.LftVar.monadLift_inj] at hβ
    subst hβ
    exact Or.inl ⟨hl, hnb⟩
  | shrLoanInner he hi =>
    injection he with hβ hτ
    rw [BC.LftVar.monadLift_inj] at hβ
    subst hβ hτ
    exact Or.inr hi
  | mutLoanLive he _ => cases he
  | mutLoanInner he _ => cases he
  | resLoanLive he _ => cases he
  | resLoanInner he _ => cases he

/-- A blocking shared loan blocks with a longer lifetime. -/
theorem shrLoanBad_le {Α : BC.LftSet} {α β : Option Lifetime} (hle : BC.LftLe Γ α β)
    (hl : ¬ BC.LftDead Γ α) (hnb : ∀ γ ∈ Α, ¬ BC.LftLe Γ α γ) :
    ¬ BC.LftDead Γ β ∧ ∀ γ ∈ Α, ¬ BC.LftLe Γ β γ :=
  ⟨fun hd => hl (hd.leDead hle), fun γ hγ hle' => hnb γ hγ (.trans hle hle')⟩

end FalseBlock

/-- A shared-loan lifetime either blocks at `Α` or may join it. -/
theorem shrLoan_bad_or_good (Γ : BC.LftCtx) (Α : BC.LftSet) (β : Option Lifetime) :
    (¬ BC.LftDead Γ β ∧ ∀ γ ∈ Α, ¬ BC.LftLe Γ β γ) ∨
      (BC.LftDead Γ β ∨ ∃ γ ∈ Α, BC.LftLe Γ β γ) := by
  by_cases hd : BC.LftDead Γ β
  case pos => exact Or.inr (Or.inl hd)
  case neg =>
    by_cases hex : ∃ γ ∈ Α, BC.LftLe Γ β γ
    case pos => exact Or.inr (Or.inr hex)
    case neg =>
      refine Or.inl ⟨hd, fun γ hγ hle => hex ⟨γ, hγ, hle⟩⟩

/-- **A blocking loan is not forgettable outside a mutable borrow**
    (ExtForgettable-MutableLoan needs a dead lifetime, ExtForgettable-SharedLoan a dead lifetime
    or one below a lifetime of `Α`, at `inside = false`). -/
theorem _root_.BorrowCheck.BC.ExtForgettable.not_falseBlock {Δ : BC.TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside τ) (hin : inside = false) :
    ¬ FalseBlock Γ.ctx Α τ := by
  revert hin
  apply BC.ExtForgettable.recAll
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun Γ _ Α inside τ _ => inside = false → ¬ FalseBlock Γ.ctx Α τ) (t := h)
  case refl | literalValue | transRule | mutBorrow | shrBorrow | mutLoan | resBorrow
    | resBorrowActivate | resBorrowRight | resLoan | resLoanActivate | resLoanDeadRight
    | shrLoan | shrLoanSubsumed | box | bot | mutLoanDeadLeft | shrLoanDeadLeft | mutLoanRight
    | mutLoanSame | shrLoanRight | tuple | adt | cons | consAdt | adtStruct | fnPtr
    | symbolicElim | symbolicSubtype | ifThenElse | sharedShrLoanLeft | sharedBot
    | sharedMutLoanRight | sharedResLoan | sharedResLoanActivate | mutBorrowExists
    | sharedMutLoanExists | sharedResLoanExists | sharedResBorrowExists | sharedAdtStructView
    | sharedConsAdtView | covariant | contravariant | invariant =>
    intros
    trivial
  case fVar | fBox | fLit | fShrBorrow | fBot | fFnPtr | fTuple | fMutBorrow | fResBorrow
    | fAdt | fCons | fConsExists | fStruct | fSymbolic | fIfThenElse =>
    intros
    subst_vars
    exact fun hB => absurd hB.isLoanHead (by simp [BC.Value.IsLoanHead])
  case fMutLoan =>
    intro Γ _ _ _ _ _ _ hv _ _ hor ih hin hB
    subst hv hin
    rcases hor with h | hdead
    case inl => cases h
    case inr =>
      rcases hB.mutLoan_inv with hl | hi
      case inl => exact hl hdead
      case inr => exact ih rfl hi
  case fShrLoan =>
    intro Γ _ _ _ _ _ _ hv _ _ hor ih hin hB
    subst hv hin
    rcases hB.shrLoan_inv with ⟨hl, hnb⟩ | hi
    case inl =>
      rcases hor with h | hdead | ⟨γ, hγ, _, hle⟩
      case inl => cases h
      case inr.inl => exact hl hdead
      case inr.inr => exact hnb γ hγ hle
    case inr => exact ih rfl hi
  case fResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ hv _ _ _ ihl hin hB
    subst hv
    rcases hB.resLoan_inv with hl | hi
    case inl => exact ihl hin (.mutLoanLive rfl hl)
    case inr => exact ihl hin (.mutLoanInner rfl hi)

private theorem not_isShared_strict {m : BC.ExtSubtypeMode} (hm : ¬ m.IsShared) :
    ¬ m.strict.IsShared := by
  cases m with
  | regular => exact hm
  | fnptr => exact hm
  | sharedStrict => exact absurd (Or.inl rfl) hm
  | sharedExists ρ => exact absurd (Or.inr ⟨ρ, rfl⟩) hm

/-- **Extended subtyping keeps a blocking loan** outside the shared modes: no rule removes a
    live mutable or reserved loan (`BC.ExtSubtype.liveLoanSpine`), and a shared loan is removed
    (ExtSubtype-SharedLoan-Subsumed / -Dead-Left) only when it does not block; a shared loan
    whose lifetime grows (ExtSubtype-SharedLoan) or that is added (ExtSubtype-SharedLoan-Right)
    either blocks itself or covers the enclosing set of its payload. -/
theorem _root_.BorrowCheck.BC.ExtSubtype.falseBlock {Δ : BC.TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value} (h : BC.ExtSubtype D Δ Γ Α m a b)
    (hm : ¬ m.IsShared) (hB : FalseBlock Γ.ctx Α a) : FalseBlock Γ.ctx Α b := by
  revert hm hB
  apply BC.ExtSubtype.recAll
    (motive_1 := fun Γ Α m a b _ => ¬ m.IsShared → FalseBlock Γ.ctx Α a →
      FalseBlock Γ.ctx Α b)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case covariant | contravariant | invariant | fVar | fBox | fLit | fShrBorrow | fBot | fFnPtr
    | fTuple | fMutLoan | fShrLoan | fMutBorrow | fResBorrow | fResLoan | fAdt | fCons
    | fConsExists | fStruct | fSymbolic | fIfThenElse =>
    intros
    trivial
  case literalValue | mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight
    | box | tuple | adt | cons | consAdt | adtStruct | symbolicElim | symbolicSubtype
    | ifThenElse =>
    intros
    subst_vars
    exact absurd ‹FalseBlock _ _ _›.isLoanHead (by simp [BC.Value.IsLoanHead])
  case sharedShrLoanLeft | sharedBot | sharedMutLoanRight | sharedResLoan
    | sharedResLoanActivate =>
    intros
    exact absurd ‹BC.ExtSubtypeMode.IsShared _› ‹¬ BC.ExtSubtypeMode.IsShared _›
  case mutBorrowExists | sharedMutLoanExists | sharedResLoanExists | sharedResBorrowExists
    | sharedAdtStructView | sharedConsAdtView =>
    intros
    subst_vars
    exact absurd (Or.inr ⟨_, rfl⟩) ‹¬ BC.ExtSubtypeMode.IsShared _›
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ hB
    subst he₀ he₁
    exact hB
  case transRule =>
    intro _ _ _ _ _ _ _ _ ih₀ ih₁ hm hB
    exact ih₁ hm (ih₀ hm hB)
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle _ _ ih hm hB
    subst he₀ he₁
    rcases hB.mutLoan_inv with hl | hi
    case inl => exact .mutLoanLive rfl (fun hd => hl (hd.leDead hle))
    case inr => exact .mutLoanInner rfl (ih (not_isShared_strict hm) hi)
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hle _ _ _ _ _ _ ihf hm hB
    subst he₀ he₁
    rcases hB.resLoan_inv with hl | hi
    case inl => exact .resLoanLive rfl (fun hd => hl (hd.leDead hle))
    case inr => exact .resLoanInner rfl (ihf (not_isShared_strict hm) hi)
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ hB
    subst he₀ he₁
    rcases hB.resLoan_inv with hl | hi
    case inl => exact .mutLoanLive rfl hl
    case inr => exact .mutLoanInner rfl hi
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ hB
    subst he₀ he₁
    rcases hB.mutLoan_inv with hl | hi
    case inl => exact .resLoanLive rfl hl
    case inr => exact .resLoanInner rfl hi
  case shrLoan =>
    intro Γ Α _ _ _ α β _ _ he₀ he₁ hle _ _ ih hm hB
    subst he₀ he₁
    rcases hB.shrLoan_inv with ⟨hl, hnb⟩ | hi
    case inl =>
      obtain ⟨hl', hnb'⟩ := FalseBlock.shrLoanBad_le hle hl hnb
      exact .shrLoanBad rfl hl' hnb'
    case inr =>
      rcases shrLoan_bad_or_good Γ.ctx Α β with ⟨hl', hnb'⟩ | hgood
      case inl => exact .shrLoanBad rfl hl' hnb'
      case inr =>
        have hc : LftSetCovered Γ.ctx (insert β Α) (insert α Α) := by
          intro γ hγ
          rcases Finset.mem_insert.mp hγ with rfl | hγ
          case inl =>
            rcases hgood with hd | ⟨δ, hδ, hle'⟩
            case inl => exact Or.inl hd
            case inr => exact Or.inr ⟨δ, Finset.mem_insert_of_mem hδ, hle'⟩
          case inr => exact Or.inr ⟨γ, Finset.mem_insert_of_mem hγ, .refl rfl⟩
        exact .shrLoanInner rfl (ih hm (hi.covered hc))
  case shrLoanSubsumed =>
    intro Γ Α _ _ _ α β _ _ he₀ he₁ _ hβ hle _ _ ih hm hB
    subst he₀ he₁
    rcases hB.shrLoan_inv with ⟨_, hnb⟩ | hi
    case inl => exact absurd hle (hnb β hβ)
    case inr => exact ih hm (hi.covered (.of_subset (Finset.subset_insert _ _)))
  case shrLoanDeadLeft =>
    intro Γ Α _ _ _ α _ _ he₀ he₁ _ hdead _ ih hm hB
    subst he₀ he₁
    rcases hB.shrLoan_inv with ⟨hl, _⟩ | hi
    case inl => exact absurd hdead hl
    case inr => exact ih hm (hi.covered (.of_subset (Finset.subset_insert _ _)))
  case shrLoanRight =>
    intro Γ Α _ _ _ α _ _ he₀ he₁ _ _ ih hm hB
    subst he₀ he₁
    rcases shrLoan_bad_or_good Γ.ctx Α α with ⟨hl, hnb⟩ | hgood
    case inl => exact .shrLoanBad rfl hl hnb
    case inr => exact .shrLoanInner rfl (ih hm (hB.covered (LftSetCovered.insert_good hgood)))
  case bot =>
    intro _ _ _ _ _ _ _ he₀ _ hxf _ _ _ _ hB
    subst he₀
    exact absurd hB (hxf.not_falseBlock rfl)
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ hdead _ ih hm hB
    subst he₀ he₁
    rcases hB.mutLoan_inv with hl | hi
    case inl => exact absurd hdead hl
    case inr => exact ih (not_isShared_strict hm) hi
  case mutLoanRight =>
    intro Γ _ _ _ _ α _ _ he₀ he₁ _ _ _ _ ih _ hm hB
    subst he₀ he₁
    by_cases hd : BC.LftDead Γ.ctx α
    case pos =>
      have hctx : (Γ.seal.kill α).ctx = Γ.ctx := by
        simp only [BC.ExtLftCtx.kill, BC.ExtLftCtx.seal, BC.LftCtx.kill_eq_of_dead hd]
      have hin := ih (not_isShared_strict hm) (by rw [hctx]; exact hB)
      rw [hctx] at hin
      exact .mutLoanInner rfl hin
    case neg => exact .mutLoanLive rfl hd
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hm hB
    subst he₀ he₁
    exact .mutLoanInner rfl (ih (not_isShared_strict hm) hB)
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrep
    intros
    exact absurd hrep (‹FalseBlock _ _ _›.isLoanHead.replaceDead_ne_fnPtr)

/-- A `chain_forget` outside a mutable borrow has no blocking loan: the chain keeps it
    (`BC.ExtSubtype.falseBlock`) and the final forgettability rejects it. -/
theorem chainForget.not_falseBlock {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y : Multiset Lifetime} {τ : BC.Value} (h : chainForget D Δ Γ μ Α Y false τ) :
    ¬ FalseBlock Γ.ctx Α τ := by
  intro hB
  obtain ⟨Y₁, X, τ', -, -, hch, hf⟩ := h
  have hB' : FalseBlock Γ.ctx Α τ' :=
    hch.induction (FalseBlock Γ.ctx Α) hB
      (fun _ _ _ _ hab ha => hab.falseBlock (by simp [BC.ExtSubtypeMode.IsShared]) ha)
  exact hf.not_falseBlock rfl hB'

/-- **The side condition of Forgettable-SharedLoan outside a mutable borrow**, from a
    `chain_forget` of the shared-loan image: its lifetime is dead or below a lifetime of the
    enclosing shared-loan set. -/
theorem chainForget.shrLoan_side {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y : Multiset Lifetime} {β : Option Lifetime} {σ : BC.Value}
    (h : chainForget D Δ Γ μ Α Y false (.shrLoan β σ)) :
    BC.LftDead Γ.ctx β ∨ ∃ γ ∈ Α, BC.LftLe Γ.ctx β γ := by
  rcases shrLoan_bad_or_good Γ.ctx Α β with ⟨hl, hnb⟩ | hgood
  case inl => exact absurd (.shrLoanBad rfl hl hnb) h.not_falseBlock
  case inr => exact hgood

/-- **A chain at the empty enclosing set cannot remove a live shared loan**: its end keeps a
    blocking loan. This is the obstruction to the D-N3 transport at a mutable borrow
    (session 2026-10-28, w1 session 4): Forgettable-MutableBorrow needs a chain from the content
    at `∅` in `kill(Γ, β)`, while the typing of the content (HasType-MutableBorrow, at
    `filter(Γ, α, Α)`) may remove a shared loan `δ ≤ γ ∈ Α` with ExtSubtype-SharedLoan-Subsumed;
    when `δ` is not below `β`, no chain at `∅` replays that step. -/
theorem Chain.falseBlock_of_shrLoan {Γ : BC.ExtLftCtx} {Y : LftMultiset} {δ : Option Lifetime}
    {τ τ' : BC.Value} (h : Chain D Δ Γ Y ∅ .regular (.shrLoan δ τ) τ')
    (hlive : ¬ BC.LftDead Γ.ctx δ) : FalseBlock Γ.ctx ∅ τ' :=
  h.induction (FalseBlock Γ.ctx ∅)
    (.shrLoanBad rfl hlive (fun _ hγ => absurd hγ (Finset.notMem_empty _)))
    (fun _ _ _ _ hab ha => hab.falseBlock (by simp [BC.ExtSubtypeMode.IsShared]) ha)

/-- A chain at the empty enclosing set from a shared loan to a type whose head is not a loan has
    a dead loan lifetime. -/
theorem Chain.shrLoan_dead_of_empty {Γ : BC.ExtLftCtx} {Y : LftMultiset} {δ : Option Lifetime}
    {τ τ' : BC.Value} (h : Chain D Δ Γ Y ∅ .regular (.shrLoan δ τ) τ')
    (hτ' : ¬ τ'.IsLoanHead) : BC.LftDead Γ.ctx δ := by
  by_contra hlive
  exact hτ' (h.falseBlock_of_shrLoan hlive).isLoanHead

/-! ### Changing `μ^? = ∅` into `μ^?` (the stop branches of the head decompositions) -/

/-- **`chain_forget` at `μ^? = ∅` is `chain_forget` at `μ^?`** when no lifetime of the budget is
    below `μ^?` (`BC.ExtForgettable.none_mu`: only ExtForgettable-Cons-Exists reads `μ^?`, and
    its constraints `μ^? ≤ γ_l` then give the remaining bindable lifetimes no new upper bound). -/
theorem chainForget.none_mu (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {τ : BC.Value}
    (hw : τ.WellFormed D Δ.toBC) (hnb : ∀ x ∈ Y, ¬ BC.LftLe Γ₀ (some x) μ)
    (h : chainForget D Δ (.ext Γ₀) none Α Y inside τ) :
    chainForget D Δ (.ext Γ₀) μ Α Y inside τ := by
  obtain ⟨Y₁, X, τ', hY, hc, hch, hf⟩ := h
  refine ⟨Y₁, X, τ', hY, hc, hch,
    BC.ExtForgettable.none_mu hD (hch.wf_fwd hD hw) (fun _ _ => Finset.notMem_empty _) ?_ hf⟩
  intro x hx
  simp only [BC.ExtLftCtx.withExists, BC.ExtLftCtx.ext, Finset.empty_union] at hx ⊢
  exact hnb x (Multiset.mem_of_le hY (Multiset.mem_add.mpr (Or.inr (Finset.mem_val.mpr hx))))

/-- **The `chain_forget` decomposition at a box head without residual**: `chainForget.box_inv`
    with its stop branch (`μ^? = ∅`) moved to `μ^?` by `chainForget.none_mu`. -/
theorem chainForget.box_inv_mu (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {σ : BC.Value}
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside (.box σ))
    (hlive : ∀ γ ∈ Y, ¬ BC.LftDead Γ₀ (some γ)) (hw : σ.WellFormed D Δ.toBC)
    (hnb : ∀ x ∈ Y, ¬ BC.LftLe Γ₀ (some x) μ) :
    chainForget D Δ (.ext Γ₀) μ Α Y true σ := by
  rcases h.box_inv hlive with h | h
  case inl => exact h
  case inr => exact h.none_mu hD hw hnb

end BorrowCheck.LLBCA

end
