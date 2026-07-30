/-
  BorrowCheck.LLBCA.Proofs.Sim.TypeInversion — Type and conversion inversion lemmas used by the
  exact simulation.

  Subtyping, conversion, and `HasType` shape inversions used by place-access proofs. Liveness
  assumptions rule out dead-lifetime loan cases that would otherwise violate canonical forms.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Contracts
import BorrowCheck.LLBCA.Proofs.Sim.Helpers
import BorrowCheck.BC.EvalRvalue

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems Proj Projs LftLive LftLe LftDead)

/-! ### Subtyping inversions into concrete shapes -/

/-- Inversion of `Subtype σ (.box τ)`. -/
theorem subtype_box_right_inv {Γ : LftCtx} {σ τ : BC.Value}
    (h : BC.Subtype Γ σ (.box τ)) :
    (∃ σ', σ = .box σ' ∧ BC.Subtype Γ σ' τ) ∨
    (∃ α τ0, σ = .mutLoan α τ0 ∧ LftDead Γ α) ∨
    (∃ α τ0, σ = .shrLoan α τ0 ∧ LftDead Γ α) := by
  cases h with
  | refl he => exact Or.inl ⟨τ, he, BC.Subtype.refl rfl⟩
  | box hv0 hv1 hs => injection hv1 with hτ; subst hτ; exact Or.inl ⟨_, hv0, hs⟩
  | mutLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inl ⟨_, _, hv0, hdead⟩)
  | shrLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inr ⟨_, _, hv0, hdead⟩)
  | mutBorrow _ hb _ _ _ => simp at hb
  | shrBorrow _ hb _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | shrLoan _ hb _ _ => simp at hb
  | pair _ hb _ _ => simp at hb
  | bot _ hb _ _ => simp at hb
  | mutBorrowDeadRight he _ _ _ => cases he
  | shrBorrowDeadRight he _ _ _ => cases he
  | mutLoanRight _ hb _ => simp at hb
  | shrLoanRight _ hb _ => simp at hb

/-- Inversion of `Subtype σ (.pair τ₁ τ₂)`. -/
theorem subtype_pair_right_inv {Γ : LftCtx} {σ τ₁ τ₂ : BC.Value}
    (h : BC.Subtype Γ σ (.pair τ₁ τ₂)) :
    (∃ σ₁ σ₂, σ = .pair σ₁ σ₂ ∧ BC.Subtype Γ σ₁ τ₁ ∧ BC.Subtype Γ σ₂ τ₂) ∨
    (∃ α τ0, σ = .mutLoan α τ0 ∧ LftDead Γ α) ∨
    (∃ α τ0, σ = .shrLoan α τ0 ∧ LftDead Γ α) := by
  cases h with
  | refl he => exact Or.inl ⟨τ₁, τ₂, he, BC.Subtype.refl rfl, BC.Subtype.refl rfl⟩
  | pair hv0 hv1 hs1 hs2 => injection hv1 with h1 h2; subst h1; subst h2; exact Or.inl ⟨_, _, hv0, hs1, hs2⟩
  | mutLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inl ⟨_, _, hv0, hdead⟩)
  | shrLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inr ⟨_, _, hv0, hdead⟩)
  | mutBorrow _ hb _ _ _ => simp at hb
  | shrBorrow _ hb _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | shrLoan _ hb _ _ => simp at hb
  | box _ hb _ => simp at hb
  | bot _ hb _ _ => simp at hb
  | mutBorrowDeadRight he _ _ _ => cases he
  | shrBorrowDeadRight he _ _ _ => cases he
  | mutLoanRight _ hb _ => simp at hb
  | shrLoanRight _ hb _ => simp at hb

/-- Inversion of `Subtype σ (.mutBorrow α τ_p τ_c)`: the only non-dead-loan possibility is a
    mutable borrow whose current type subtypes `τ_c`. -/
theorem subtype_mutBorrow_right_inv {Γ : LftCtx} {σ : BC.Value} {α : Lifetime} {τ_p τ_c : BC.Value}
    (h : BC.Subtype Γ σ (.mutBorrow α τ_p τ_c)) :
    (∃ β σ_p σ_c, σ = .mutBorrow β σ_p σ_c ∧ BC.Subtype Γ σ_c τ_c) ∨
    (∃ γ τ0, σ = .mutLoan γ τ0 ∧ LftDead Γ γ) ∨
    (∃ γ τ0, σ = .shrLoan γ τ0 ∧ LftDead Γ γ) ∨
    (BC.Forgettable Γ none σ ∧ LftDead Γ α ∧
      BC.Compat σ (.mutBorrow α τ_p τ_c)) := by
  cases h with
  | refl he => exact Or.inl ⟨α, τ_p, τ_c, he, BC.Subtype.refl rfl⟩
  | mutBorrow hv0 hv1 _ _ hsc => injection hv1 with _ _ h3; subst h3; exact Or.inl ⟨_, _, _, hv0, hsc⟩
  | mutLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inl ⟨_, _, hv0, hdead⟩)
  | shrLoanDeadLeft hv0 _ hdead _ =>
      exact Or.inr (Or.inr (Or.inl ⟨_, _, hv0, hdead⟩))
  | shrBorrow _ hb _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | shrLoan _ hb _ _ => simp at hb
  | box _ hb _ => simp at hb
  | pair _ hb _ _ => simp at hb
  | bot _ hb _ _ => simp at hb
  | mutBorrowDeadRight he hdead hforget hc =>
      injection he with hα hτ_p hτ_c
      subst hα
      subst hτ_p
      subst hτ_c
      exact Or.inr (Or.inr (Or.inr ⟨hforget, hdead, hc⟩))
  | shrBorrowDeadRight he _ _ _ => cases he
  | mutLoanRight _ hb _ => simp at hb
  | shrLoanRight _ hb _ => simp at hb

/-! ### ToBC inversions (by target shape) -/

theorem toBC_box_inv {v : Value} {τ : BC.Value} (h : ToBC v (.box τ)) :
    ∃ v', v = .box v' ∧ ToBC v' τ := by
  cases h with
  | box hv hc hτ => injection hτ with hτ'; subst hτ'; exact ⟨_, hv, hc⟩
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | pair _ hτ _ _ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ

theorem toBC_pair_inv {v : Value} {τ₁ τ₂ : BC.Value} (h : ToBC v (.pair τ₁ τ₂)) :
    ∃ v₁ v₂, v = .pair v₁ v₂ ∧ ToBC v₁ τ₁ ∧ ToBC v₂ τ₂ := by
  cases h with
  | pair hv hτ hc1 hc2 => injection hτ with h1 h2; subst h1; subst h2; exact ⟨_, _, hv, hc1, hc2⟩
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | box _ _ hτ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ

theorem toBC_mutBorrow_inv {v : Value} {α : Lifetime} {τ_p τ_c : BC.Value}
    (h : ToBC v (.mutBorrow α τ_p τ_c)) :
    ∃ ℓ v_cur, v = .mutBorrow ℓ α τ_p v_cur ∧ ToBC v_cur τ_c := by
  cases h with
  | mutBorrow hv hc hτ => injection hτ with h1 h2 h3; subst h1; subst h2; subst h3; exact ⟨_, _, hv, hc⟩
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | pair _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ

theorem toBC_mutLoan_inv {v : Value} {α : Lifetime} {τ : BC.Value} (h : ToBC v (.mutLoan α τ)) :
    (∃ ℓ α_s τ_s, v = .mutLoan ℓ α_s α τ_s τ) ∨
    (∃ α_s v_inner τ_s, v = .virtualMutLoan α_s α v_inner τ_s τ) := by
  cases h with
  | mutLoan hv hτ =>
      injection hτ with h1 h2
      subst h1
      subst h2
      exact Or.inl ⟨_, _, _, hv⟩
  | virtualMutLoan hv hτ =>
      injection hτ with h1 h2
      subst h1; subst h2
      exact Or.inr ⟨_, _, _, hv⟩
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | pair _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ

theorem toBC_shrLoan_inv {v : Value} {α : Lifetime} {τ : BC.Value} (h : ToBC v (.shrLoan α τ)) :
    ∃ ℓ v_inner, v = .shrLoan ℓ α v_inner ∧ ToBC v_inner τ := by
  cases h with
  | shrLoan hv hc hτ => injection hτ with h1 h2; subst h1; subst h2; exact ⟨_, _, hv, hc⟩
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | pair _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ

/-! ### HasType value-shape inversions (under the liveness invariant) -/

/-- A live-lifetime value of box type is a box. -/
theorem hasType_box_inv {Γ : LftCtx} {Ω : Env}
    {v : Value} {τ : BC.Value}
    (hwf : LftCtxWellFormed Γ) (hal : Value.AllLive Γ v)
    (h : HasType Γ Ω v (.box τ)) :
    ∃ v', v = .box v' ∧ HasType Γ Ω v' τ ∧
      Value.AllLive Γ v' := by
  cases h with
  | intro hsub hto =>
      obtain ⟨v', htarget, htoInner⟩ := toBC_box_inv hto
      cases hsub
      case refl he =>
          subst he
          subst htarget
          exact ⟨_, rfl, .intro (.refl rfl) htoInner, hal⟩
      case box hsubInner hsource htarget' =>
          injection htarget'.symm.trans htarget with he
          subst he
          subst hsource
          exact ⟨_, rfl, .intro hsubInner htoInner, hal⟩
      case mutBorrow => simp_all
      case shrBorrow => simp_all
      case mutLoan => simp_all
      case virtualMutLoan => simp_all
      case shrLoan => simp_all
      case pair => simp_all
      case bot => simp_all
      case botBotEmpty => simp_all
      case botBotSameValue => simp_all
      case botBotValue => simp_all
      case mutLoanRight => simp_all
      case shrLoanRight => simp_all

/-- A live-lifetime value of tuple type is a tuple. -/
theorem hasType_pair_inv {Γ : LftCtx} {Ω : Env}
    {v : Value} {τ₁ τ₂ : BC.Value}
    (hwf : LftCtxWellFormed Γ) (hal : Value.AllLive Γ v)
    (h : HasType Γ Ω v (.pair τ₁ τ₂)) :
    ∃ v₁ v₂, v = .pair v₁ v₂ ∧ HasType Γ Ω v₁ τ₁ ∧
      HasType Γ Ω v₂ τ₂ ∧
      Value.AllLive Γ v₁ ∧ Value.AllLive Γ v₂ := by
  cases h with
  | intro hsub hto =>
      obtain ⟨v₁, v₂, htarget, hto₁, hto₂⟩ :=
        toBC_pair_inv hto
      cases hsub
      case refl he =>
          subst he
          subst htarget
          exact ⟨_, _, rfl,
            .intro (.refl rfl) hto₁,
            .intro (.refl rfl) hto₂, hal.1, hal.2⟩
      case pair h₁ h₂ hsource htarget' =>
          injection htarget'.symm.trans htarget with he₁ he₂
          subst he₁
          subst he₂
          subst hsource
          exact ⟨_, _, rfl,
            .intro h₁ hto₁,
            .intro (h₂.anti Finset.subset_union_left) hto₂,
            hal.1, hal.2⟩
      case mutBorrow => simp_all
      case shrBorrow => simp_all
      case mutLoan => simp_all
      case virtualMutLoan => simp_all
      case shrLoan => simp_all
      case box => simp_all
      case bot => simp_all
      case botBotEmpty => simp_all
      case botBotSameValue => simp_all
      case botBotValue => simp_all
      case mutLoanRight => simp_all
      case shrLoanRight => simp_all

/-- A live-lifetime value of mutable-borrow type is a mutable borrow whose current value has the
    borrow's current type. -/
theorem hasType_mutBorrow_inv {Γ : LftCtx} {Ω : Env}
    {v : Value} {α : Lifetime} {τ_p τ_c : BC.Value}
    (hwf : LftCtxWellFormed Γ) (hal : Value.AllLive Γ v) (hα : LftLive Γ α)
    (h : HasType Γ Ω v (.mutBorrow α τ_p τ_c)) :
    ∃ ℓ β σ_p v_cur, v = .mutBorrow ℓ β σ_p v_cur ∧
      HasType Γ Ω v_cur τ_c ∧ Value.AllLive Γ v_cur := by
  cases h with
  | intro hsub hto =>
      obtain ⟨ℓ, v_cur, htarget, htoCur⟩ :=
        toBC_mutBorrow_inv hto
      cases hsub
      case refl he =>
          subst he
          subst htarget
          exact ⟨_, _, _, _, rfl,
            .intro (.refl rfl) htoCur, hal.2.2⟩
      case mutBorrow hloan hle hcompat hcur hsource htarget' =>
          injection htarget'.symm.trans htarget
          subst_vars
          exact ⟨_, _, _, _, rfl,
            .intro hcur htoCur, hal.2.2⟩
      case shrBorrow => simp_all
      case mutLoan => simp_all
      case virtualMutLoan => simp_all
      case shrLoan => simp_all
      case box => simp_all
      case pair => simp_all
      case bot => simp_all
      case botBotEmpty => simp_all
      case botBotSameValue => simp_all
      case botBotValue => simp_all
      case mutLoanRight => simp_all
      case shrLoanRight => simp_all


end BorrowCheck.LLBCA
