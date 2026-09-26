module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Observation.CyclicObservation

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_cons_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Value} {T : String} {n : Nat}
    {τs fields : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.cons T n τs fields)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.cons T n τs fields) :=
  ⟨h.mutLoan_cons_dead, .transRule (.mutLoanRight rfl rfl (.refl rfl)) h⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_cons_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Value} {T : String} {n : Nat}
    {τs fields : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.cons T n τs fields)) :
    BC.SharedSubtype D Δ Γ σ (.cons T n τs fields) :=
  .transRule (.shrLoanRight rfl rfl (.refl rfl)) h

theorem _root_.BorrowCheck.BC.SharedSubtype.common_source_cons_index
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {σ : BC.Value} {T U : String} {c n : Nat}
    {τs σs fields fields' : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ σ (.cons T c τs fields))
    (h' : BC.SharedSubtype D Δ Γ σ (.cons U n σs fields'))
    (hD : D.WellFormed) (hw : σ.WellFormed D Δ) : c = n := by
  cases σ with
  | cons V m ts vs =>
      have hc := (h.cons_components hD hw).2.1
      have hn := (h'.cons_components hD hw).2.1
      exact hc.symm.trans hn
  | adt V as ts =>
      obtain ⟨_, Td, hd, hone, hc, _⟩ := h.folded_cons_components hD hw
      obtain ⟨_, Td', hd', hone', hn, _⟩ := h'.folded_cons_components hD hw
      exact hc.trans hn.symm
  | mutLoan α v =>
      exact h.mutLoan_cons_inv.2.common_source_cons_index h'.mutLoan_cons_inv.2 hD
        (BC.Value.WellFormed.mutLoan_iff.mp hw)
  | shrLoan α v =>
      exact h.shrLoan_cons_inv.common_source_cons_index h'.shrLoan_cons_inv hD
        (BC.Value.WellFormed.shrLoan_iff.mp hw)
  | resLoan α p current β future =>
      simp only [BC.Value.WellFormed] at hw
      obtain ⟨hpc, hcf, hp, hc, hf⟩ := hw
      have hk := BC.Ctx.Le.kill_self Γ α
      have hlower : BC.SharedSubtype D Δ (Γ.kill α) future (.resLoan α p current β future) :=
        .transRule (.mutLoanRight rfl rfl (.refl rfl))
          (.resLoanDeadRight rfl rfl (BC.LftDead.killed Γ α) hpc (hpc.symm.trans hcf))
      exact (BC.SharedSubtype.trans hD hf hlower (h.mono hk)).common_source_cons_index
        (BC.SharedSubtype.trans hD hf hlower (h'.mono hk)) hD hf
  | lit | var | tuple | mutBorrow | shrBorrow | box | bot | resBorrow =>
      have he := h.cons_source_head (by intros; simp) (by intros; simp)
      rcases he with ⟨_, _, _, he⟩ | ⟨_, _, _, _, he⟩ | ⟨_, _, _, _, _, he⟩
      · cases he
      · cases he
      · cases he
termination_by sizeOf σ
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

private def Value.consTransparentChild : Value → Option Value
  | .shrLoan _ _ _ v | .fakeMutLoan _ v | .virtualMutLoan _ _ v _ _ => some v
  | .activatedResLoan _ _ _ _ _ v | .activatedResBorrow _ _ _ _ v => some v
  | .deadMutBorrow _ _ _ v | .deadShrBorrow _ _ v | .bot v _ => v
  | _ => none

private theorem SharedSubtypeVT.cons_transparent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v child : Value} {T : String} {c : Nat}
    {τs fields : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ v (.cons T c τs fields))
    (hal : v.AllValidLifetimes Γ)
    (hc : v.consTransparentChild = some child) :
    SharedSubtypeVT D Δ Γ child (.cons T c τs fields) := by
  cases h with
  | deadMutBorrowSkip hv hs | deadShrBorrowSkip hv hs | virtualMutLoanSkip hv hs
  | fakeMutLoanSkip hv hs | botEnter hv hs | shrLoanLeft hv hs
  | activatedResLoanSkip hv hs | activatedResBorrowSkip hv hs =>
      subst hv
      simp only [Value.consTransparentChild, Option.some.injEq] at hc
      subst child
      exact hs
  | virtualMutLoan hv hle hmem hs =>
      subst hv
      have hn : ¬ BC.LftDead Γ _ := UsableSharedLifetime.not_dead ⟨_, hal.1, hle⟩
      exact (hn hs.mutLoan_cons_inv.1).elim
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | cyclicMutLoan | fakeMutLoan
  | shrLoan | box | botBot | adt | cons | bot | mutLoanRight | shrLoanRight
  | mutBorrowDeadRight | shrBorrowDeadRight =>
      simp_all only [Value.consTransparentChild, reduceCtorEq]
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan
  | activatedResBorrow | resLoanDeadRight | resBorrowDeadRight =>
      simp_all only [Value.consTransparentChild, reduceCtorEq]

private theorem SharedSubtypeVT.cml_cons_future
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {T : String} {c : Nat}
    {τs' fields : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ (.cyclicMutLoan vis ℓ α τ_f τs)
      (.cons T c τs' fields)) :
    ∃ τ_view, τ_view ∈ τ_f :: τs ∧
      BC.SharedSubtype D Δ.toBC Γ τ_view (.cons T c τs' fields) := by
  cases h with
  | cyclicMutLoan hv hm hs => cases hv; exact ⟨_, hm, hs.mutLoan_cons_inv.2⟩
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
  | mutLoan | virtualMutLoan | fakeMutLoan | virtualMutLoanSkip
  | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | cons | bot
  | shrLoanLeft | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
      simp_all only [reduceCtorEq]
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan
  | activatedResBorrow | activatedResLoanSkip | activatedResBorrowSkip
  | resLoanDeadRight | resBorrowDeadRight => simp_all only [reduceCtorEq]

/-- Two supported constructor views of the same actual value have the same
    index. At a cyclic loan, both observations have the actual retained image
    as a shared lower bound; no equality of their selected futures is used. -/
theorem SharedSubtypeVT.cons_index_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π : Path} {v : Value} {T U : String} {c n : Nat}
    {τs σs fields fields' : List BC.Value}
    (hΩ : Env.WellFormedAndLive D Δ Γ Ω) (hr : EnvRead Ω π v)
    (h : SharedSubtypeVT D Δ Γ v (.cons T c τs fields))
    (h' : SharedSubtypeVT D Δ Γ v (.cons U n σs fields')) : c = n := by
  cases h with
  | cons hv ht hlenτ hh hlen hs =>
      subst v
      cases ht
      cases h' with
      | cons hv ht hlenτ hh hlen hs => cases hv; cases ht; rfl
      | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
      | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
      | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip
      | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | bot
      | shrLoanLeft | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan
      | activatedResBorrow | activatedResLoanSkip | activatedResBorrowSkip
      | resLoanDeadRight | resBorrowDeadRight => simp_all only [reduceCtorEq]
  | activatedResLoanSkip hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
        (hr.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_of_envRead hr) rfl)
  | activatedResBorrowSkip hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
        (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_of_envRead hr) rfl)
  | resLoan hv ha hb hp hc hm hs =>
      subst v
      have hl := (hΩ.allLive_of_envRead hr).2.2.1
      have hfalse : False :=
        SharedReservedRoot.resLoan (fun hd => (BC.LftDead.leDead hd hb).not_live hl) hs
      exact hfalse.elim
  | cyclicResLoan hv hb hm hs =>
      subst v
      have hl := (hΩ.allLive_of_envRead hr).1
      exact ((BC.LftDead.leDead hs.mutLoan_cons_inv.1 hb).not_live hl).elim
  | resBorrow hv ha hb hm hf hs =>
      have hh := hs.toShape
      simp only [BC.Value.shape, reduceCtorEq] at hh
  | deadMutBorrowSkip hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
        (hr.append (Read.deadMutBorrow rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_of_envRead hr) rfl)
  | deadShrBorrowSkip hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
        (hr.append (Read.deadShrBorrow rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_of_envRead hr) rfl)
  | virtualMutLoanSkip hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
        (hr.append (Read.virtualMutLoan rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_of_envRead hr) rfl)
  | fakeMutLoanSkip hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
        (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_of_envRead hr) rfl)
  | botEnter hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
        (hr.append (Read.bot rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_of_envRead hr) rfl)
  | shrLoanLeft hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
        (hr.append (Read.shrLoan rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_of_envRead hr) rfl)
  | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
      subst v
      have hn : ¬ BC.LftDead Γ _ :=
        UsableSharedLifetime.not_dead ⟨_, (hΩ.allLive_of_envRead hr).1, hle⟩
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
      exact hleft.common_source_cons_index hright hΩ.declsWf hw.toBC
  | lit hv ht => simp only [BC.Literal.Val.toType, reduceCtorEq] at ht
  | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | bot
  | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
      simp_all only [reduceCtorEq]
  | cyclicResBorrow | activatedResLoan | activatedResBorrow
  | resLoanDeadRight | resBorrowDeadRight => simp_all only [reduceCtorEq]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

end BorrowCheck.LLBCA

end
