module

public import BorrowCheck.LLBCA.Proofs.Sim.CyclicObservation

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem _root_.BorrowCheck.BC.SharedSubtype.cons_source_index
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T U : String} {c n : Nat} {αs βs : List (Option Lifetime)}
    {τs σs fields fields' : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.cons T c αs τs fields)
      (.cons U n βs σs fields')) : c = n := by
  cases h with
  | refl heq => cases heq; rfl
  | cons hv ht hh hlen hs => cases hv; cases ht; rfl
  | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft | shrLoanLeft
  | mutLoanRight | shrLoanRight | adt | consAdt | adtStruct =>
      simp_all only [reduceCtorEq]

private theorem _root_.BorrowCheck.BC.SharedSubtype.adt_cons_zero
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T U : String} {n : Nat} {αs βs : List (Option Lifetime)}
    {τs σs fields : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.adt T αs τs)
      (.cons U n βs σs fields)) : n = 0 := by
  cases h with
  | adtStruct hv ht hd hn hh hf hlen hs => cases ht; rfl
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft | shrLoanLeft
  | mutLoanRight | shrLoanRight | adt | cons | consAdt =>
      simp_all only [reduceCtorEq]

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_cons_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Value} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs fields : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.cons T n αs τs fields)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.cons T n αs τs fields) := by
  cases h with
  | mutLoanDeadLeft hv ht hd hs => cases hv; subst ht; exact ⟨hd, hs⟩
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | shrLoanLeft | mutLoanRight
  | shrLoanRight | adt | cons | consAdt | adtStruct =>
      simp_all only [reduceCtorEq]

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_cons_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Value} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs fields : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.cons T n αs τs fields)) :
    BC.SharedSubtype D Δ Γ σ (.cons T n αs τs fields) := by
  cases h with
  | shrLoanLeft hv ht hs => cases hv; subst ht; exact hs
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft | mutLoanRight
  | shrLoanRight | adt | cons | consAdt | adtStruct =>
      simp_all only [reduceCtorEq]

theorem _root_.BorrowCheck.BC.SharedSubtype.common_source_cons_index
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {σ : BC.Value} {T U : String} {c n : Nat}
    {αs βs : List (Option Lifetime)} {τs σs fields fields' : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ σ (.cons T c αs τs fields))
    (h' : BC.SharedSubtype D Δ Γ σ (.cons U n βs σs fields')) : c = n := by
  cases h with
  | refl heq => subst σ; exact h'.cons_source_index
  | cons hv ht hh hlen hs => subst σ; cases ht; exact h'.cons_source_index
  | adtStruct hv ht hd hn hh hf hlen hs =>
      subst σ
      cases ht
      exact h'.adt_cons_zero.symm
  | mutLoanDeadLeft hv ht hd hs =>
      subst σ
      subst ht
      exact hs.common_source_cons_index h'.mutLoan_cons_inv.2
  | shrLoanLeft hv ht hs =>
      subst σ
      subst ht
      exact hs.common_source_cons_index h'.shrLoan_cons_inv
  | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanRight | shrLoanRight
  | adt | consAdt => simp_all only [reduceCtorEq]
termination_by sizeOf σ
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

private def Value.consTransparentChild : Value → Option Value
  | .shrLoan _ _ _ v | .fakeMutLoan _ v | .virtualMutLoan _ _ v _ _ => some v
  | .deadMutBorrow _ _ _ v | .deadShrBorrow _ _ v | .bot v _ => v
  | _ => none

private theorem SharedSubtypeVT.cons_transparent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v child : Value} {T : String} {c : Nat}
    {αs : List (Option Lifetime)} {τs fields : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ v (.cons T c αs τs fields))
    (hΓ : LftCtxWellFormed Γ) (hal : v.AllValidLifetimes Γ)
    (hc : v.consTransparentChild = some child) :
    SharedSubtypeVT D Δ Γ child (.cons T c αs τs fields) := by
  cases h with
  | deadMutBorrowSkip hv hs | deadShrBorrowSkip hv hs | virtualMutLoanSkip hv hs
  | fakeMutLoanSkip hv hs | botEnter hv hs | shrLoanLeft hv hs =>
      subst hv
      simp only [Value.consTransparentChild, Option.some.injEq] at hc
      subst child
      exact hs
  | virtualMutLoan hv hle hmem hs =>
      subst hv
      have hn : ¬ BC.LftDead Γ _ := UsableSharedLifetime.not_dead hΓ ⟨_, hal.1, hle⟩
      exact (hn hs.mutLoan_cons_inv.1).elim
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | cyclicMutLoan | fakeMutLoan
  | shrLoan | box | botBot | adt | cons | bot | mutLoanRight | shrLoanRight
  | mutBorrowDeadRight | shrBorrowDeadRight =>
      simp_all only [Value.consTransparentChild, reduceCtorEq]

private theorem SharedSubtypeVT.cml_cons_future
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {T : String} {c : Nat}
    {αs : List (Option Lifetime)} {τs' fields : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ (.cyclicMutLoan vis ℓ α τ_f τs)
      (.cons T c αs τs' fields)) :
    ∃ τ_view, τ_view ∈ τ_f :: τs ∧
      BC.SharedSubtype D Δ.toBC Γ τ_view (.cons T c αs τs' fields) := by
  cases h with
  | cyclicMutLoan hv hm hs => cases hv; exact ⟨_, hm, hs.mutLoan_cons_inv.2⟩
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
  | mutLoan | virtualMutLoan | fakeMutLoan | virtualMutLoanSkip
  | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | cons | bot
  | shrLoanLeft | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
      simp_all only [reduceCtorEq]

/-- Two supported constructor views of the same actual value have the same
    index. At a cyclic loan, both observations have the actual retained image
    as a shared lower bound; no equality of their selected futures is used. -/
theorem SharedSubtypeVT.cons_index_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π : Path} {v : Value} {T U : String} {c n : Nat}
    {αs βs : List (Option Lifetime)} {τs σs fields fields' : List BC.Value}
    (hΩ : Env.WellFormedAndLive D Δ Γ Ω) (hr : EnvRead Ω π v)
    (h : SharedSubtypeVT D Δ Γ v (.cons T c αs τs fields))
    (h' : SharedSubtypeVT D Δ Γ v (.cons U n βs σs fields')) : c = n := by
  cases h with
  | cons hv ht hh hlen hs =>
      subst v
      cases ht
      cases h' with
      | cons hv ht hh hlen hs => cases hv; cases ht; rfl
      | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
      | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
      | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip
      | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | bot
      | shrLoanLeft | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
          simp_all only [reduceCtorEq]
  | deadMutBorrowSkip hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
        (hr.append (Read.deadMutBorrow rfl rfl (.base rfl rfl)))
        (h'.cons_transparent hΩ.lftWf (hΩ.allLive_of_envRead hr) rfl)
  | deadShrBorrowSkip hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
        (hr.append (Read.deadShrBorrow rfl rfl (.base rfl rfl)))
        (h'.cons_transparent hΩ.lftWf (hΩ.allLive_of_envRead hr) rfl)
  | virtualMutLoanSkip hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
        (hr.append (Read.virtualMutLoan rfl rfl (.base rfl rfl)))
        (h'.cons_transparent hΩ.lftWf (hΩ.allLive_of_envRead hr) rfl)
  | fakeMutLoanSkip hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
        (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
        (h'.cons_transparent hΩ.lftWf (hΩ.allLive_of_envRead hr) rfl)
  | botEnter hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
        (hr.append (Read.bot rfl rfl (.base rfl rfl)))
        (h'.cons_transparent hΩ.lftWf (hΩ.allLive_of_envRead hr) rfl)
  | shrLoanLeft hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
        (hr.append (Read.shrLoan rfl rfl (.base rfl rfl)))
        (h'.cons_transparent hΩ.lftWf (hΩ.allLive_of_envRead hr) rfl)
  | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
      subst v
      have hn : ¬ BC.LftDead Γ _ :=
        UsableSharedLifetime.not_dead hΩ.lftWf ⟨_, (hΩ.allLive_of_envRead hr).1, hle⟩
      exact (hn hs.mutLoan_cons_inv.1).elim
  | cyclicMutLoan hv hm hs =>
      subst v
      obtain ⟨τ_view, hm', hs'⟩ := h'.cml_cons_future
      obtain ⟨π_b, β, τ_p, τ_c, child, hb, htype⟩ := hΩ.cmlToCmb hr
      have hc := hb.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hw := Env.wellFormed_read_at hΩ.bindingsWf hc
      have hbase := hΩ.toWellFormed.cml_payload_view hΩ.declsWf hr hb hm
      have hbase' := hΩ.toWellFormed.cml_payload_view hΩ.declsWf hr hb hm'
      have hleft := BC.SharedSubtype.trans hΩ.declsWf hw.toBC hbase hs.mutLoan_cons_inv.2
      have hright := BC.SharedSubtype.trans hΩ.declsWf hw.toBC hbase' hs'
      exact hleft.common_source_cons_index hright
  | lit hv ht => simp only [BC.Literal.Val.toType, reduceCtorEq] at ht
  | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | bot
  | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
      simp_all only [reduceCtorEq]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

end BorrowCheck.LLBCA

end
