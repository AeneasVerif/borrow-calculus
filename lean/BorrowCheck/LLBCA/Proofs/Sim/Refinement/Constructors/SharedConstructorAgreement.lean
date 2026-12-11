module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Observation.CyclicObservation
public import BorrowCheck.LLBCA.Proofs.WfCtxP2
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorObservation

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_cons_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Ty} {T : String} {n : Nat}
    {τs fields : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.cons T n τs fields)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.cons T n τs fields) :=
  ⟨h.mutLoan_cons_dead, BC.SubtypeM.trans (.sharedMutLoanRightOld rfl rfl rfl (.refl)) h⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_cons_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Ty} {T : String} {n : Nat}
    {τs fields : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.cons T n τs fields)) :
    BC.SharedSubtype D Δ Γ σ (.cons T n τs fields) :=
  BC.SubtypeM.trans (.shrLoanRightOld rfl rfl (.refl)) h

theorem _root_.BorrowCheck.BC.SharedSubtype.common_source_cons_index
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {σ : BC.Ty} {T U : String} {c n : Nat}
    {τs σs fields fields' : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ σ (.cons T c τs fields))
    (h' : BC.SharedSubtype D Δ Γ σ (.cons U n σs fields'))
    (hD : D.WellFormed) (hw : σ.WellFormedV D Δ) (hinh : BC.NoEmptyView D Δ Γ σ) : c = n := by
  have hc := BC.SharedSubtype.consChoice_back h hD hw c (by simp only [BC.Ty.ConsChoice])
  have hn := BC.SharedSubtype.consChoice_back h' hD hw n (by simp only [BC.Ty.ConsChoice])
  have hh := sharedAdtHead_back h rfl
  have hne : ¬ σ.EmptyChoiceHead := fun he =>
    hinh.not_emptyVariantsHead hw.toWF hh (he.emptyVariantsHead hh)
  exact BC.Ty.ConsChoice.unique hc hn hne

private def Value.consTransparentChild : Value → Option Value
  | .shrLoan _ _ _ v | .fakeMutLoan _ v | .virtualMutLoan _ _ v _ _ => some v
  | .activatedResLoan _ _ _ _ _ v | .activatedResBorrow _ _ _ _ v => some v
  | .deadMutBorrow _ _ _ _ _ v | .deadShrBorrow _ _ _ v | .bot v _ => v
  | _ => none

private theorem SharedSubtypeVT.cons_transparent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v child : Value} {T : String} {c : Nat}
    {τs fields : List BC.Ty}
    (h : SharedSubtypeVT D Δ Γ v (.cons T c τs fields))
    (hal : v.AllValidLifetimes Γ)
    (hc : v.consTransparentChild = some child) :
    SharedSubtypeVT D Δ Γ child (.cons T c τs fields) := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [Value.consTransparentChild, reduceCtorEq]
  | virtualMutLoanSkip hv hs
  | fakeMutLoanSkip hv hs | botEnter hv hs | shrLoanLeft hv hs
  | deadShrBorrowEnter hv hs | deadMutBorrowEnter hv hs
  | activatedResLoanSkip hv hs | activatedResBorrowSkip hv hs =>
      subst hv
      simp only [Value.consTransparentChild, Option.some.injEq] at hc
      subst child
      exact hs
  | virtualMutLoan hv hle hmem hs =>
      subst hv
      have hn : ¬ BC.LftDead Γ _ := not_dead_of_live_le hal.1 hle
      exact (hn hs.mutLoan_cons_inv.1).elim
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | folded | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | cyclicMutLoan | fakeMutLoan
  | shrLoan | box | botBot | adt | variants | consVariants | variantsAdt | variantsCons | cons
  | bot | mutLoanRight | shrLoanRight | fnPtr
  | shrBorrowDeadRight | mutBorrowDeadRight =>
      simp_all only [Value.consTransparentChild, reduceCtorEq]
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan
  | activatedResBorrow | resLoanDeadRight | resBorrowRight =>
      simp_all only [Value.consTransparentChild, reduceCtorEq]

private theorem SharedSubtypeVT.cml_cons_future
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} {T : String} {c : Nat}
    {τs' fields : List BC.Ty}
    (h : SharedSubtypeVT D Δ Γ (.cyclicMutLoan vis ℓ Α_c α τ_f τs)
      (.cons T c τs' fields)) :
    ∃ τ_view, τ_view ∈ τ_f :: τs ∧
      BC.SharedSubtype D Δ.toBC Γ τ_view (.cons T c τs' fields) := by
  cases h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv => cases hv
  | cyclicMutLoan hv hm hs => cases hv; exact ⟨_, hm, hs.mutLoan_cons_inv.2⟩
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | folded | deadMutBorrow
  | shrBorrow | deadShrBorrow
  | mutLoan | virtualMutLoan | fakeMutLoan | virtualMutLoanSkip
  | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | variants | consVariants
  | variantsAdt | variantsCons | cons | bot
  | shrLoanLeft | mutLoanRight | shrLoanRight | fnPtr
  | deadShrBorrowEnter | deadMutBorrowEnter | shrBorrowDeadRight | mutBorrowDeadRight =>
      simp_all only [reduceCtorEq]
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan
  | activatedResBorrow | activatedResLoanSkip | activatedResBorrowSkip
  | resLoanDeadRight | resBorrowRight => simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.conditional_cons
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {s : SymbolicId} {b : Bool} {child : Value} {other₀ other : BC.Ty}
    {T : String} {c : Nat} {ts fields : List BC.Ty}
    (h : SharedSubtypeVT D Δ Γ (.ifThenElse s b child other₀ other) (.cons T c ts fields)) :
    SharedSubtypeVT D Δ Γ child (.cons T c ts fields) := by
  cases h with
  | ifThenElseTrue hv ht | ifThenElseFalse hv ht
  | bot ht | mutLoanRight ht | shrLoanRight ht | shrBorrowDeadRight ht | mutBorrowDeadRight ht
  | resLoanDeadRight ht | resBorrowRight ht => cases ht
  | lit hv | symbolicElim hv | symbolicSubtype hv | var hv | tuple hv
  | mutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv | folded hv | deadMutBorrow hv
  | shrBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv
  | virtualMutLoan hv | fakeMutLoan hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv
  | shrLoan hv | shrLoanLeft hv | box hv | botBot hv | botEnter hv | adt hv | cons hv
  | deadShrBorrowEnter hv | deadMutBorrowEnter hv
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv | variants hv | consVariants hv | variantsAdt hv
  | variantsCons hv => cases hv

/-- Two supported constructor views of the same actual value have the same
    index. At a cyclic loan, both observations have the actual retained image
    as a shared lower bound; no equality of their selected futures is used. -/
theorem SharedSubtypeVT.cons_index_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π : Path} {v : Value} {T U : String} {c n : Nat}
    {τs σs fields fields' : List BC.Ty}
    (hΩ : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hr : EnvRead Ω π v)
    (h : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v (.cons T c τs fields))
    (h' : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v (.cons U n σs fields')) : c = n := by
  cases h with
  | symbolicElim hv ht | symbolicSubtype hv ht | ifThenElseTrue hv ht | ifThenElseFalse hv ht =>
      cases ht
  | cons hv ht hlenτ hh hlen hs =>
      subst v
      cases ht
      cases h' with
      | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv => cases hv
      | cons hv ht hlenτ hh hlen hs => cases hv; cases ht; rfl
      | folded hv hne' =>
          cases hv
          simp at hne'
      | lit | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | deadMutBorrow
      | shrBorrow | deadShrBorrow
      | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip
      | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | variants | consVariants
      | variantsAdt | variantsCons | bot
      | shrLoanLeft | mutLoanRight | shrLoanRight | fnPtr
      | deadShrBorrowEnter | deadMutBorrowEnter | shrBorrowDeadRight | mutBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan
      | activatedResBorrow | activatedResLoanSkip | activatedResBorrowSkip
      | resLoanDeadRight | resBorrowRight => simp_all only [reduceCtorEq]
  | variantsCons hv ht hlenτ hh hlen hs =>
      subst v
      cases ht
      cases h' with
      | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv => cases hv
      | variantsCons hv ht hlenτ hh hlen hs => cases hv; cases ht; rfl
      | folded hv => cases hv
      | lit | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | deadMutBorrow
      | shrBorrow | deadShrBorrow
      | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip
      | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | variants | consVariants
      | variantsAdt | cons | bot
      | shrLoanLeft | mutLoanRight | shrLoanRight | fnPtr
      | deadShrBorrowEnter | deadMutBorrowEnter | shrBorrowDeadRight | mutBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan
      | activatedResBorrow | activatedResLoanSkip | activatedResBorrowSkip
      | resLoanDeadRight | resBorrowRight => simp_all only [reduceCtorEq]
  | activatedResLoanSkip hv hs =>
      subst v
      exact hs.cons_index_eq hΩ hacyc
        (hr.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_read_hctx hr) rfl)
  | activatedResBorrowSkip hv hs =>
      subst v
      exact hs.cons_index_eq hΩ hacyc
        (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_read_hctx hr) rfl)
  | resLoan hv ha hb hp hc hm hs =>
      subst v
      have hl := (hΩ.allLive_read_hctx hr).2.2.1
      have hfalse : False :=
        SharedReservedRoot.resLoan (fun hd => (BC.LftDead.leDead hd hb).not_live hl) hs
      exact hfalse.elim
  | cyclicResLoan hv hb hm hs =>
      subst v
      have hl := (hΩ.allLive_read_hctx hr).1
      exact ((BC.LftDead.leDead hs.mutLoan_cons_inv.1 hb).not_live hl).elim
  | resBorrow hv ha hb hm hf hs =>
      have hh := hs.toShape
      simp only [BC.Ty.shape, reduceCtorEq] at hh
  | virtualMutLoanSkip hv hs =>
      subst v
      exact hs.cons_index_eq hΩ hacyc
        (hr.append (Read.virtualMutLoan rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_read_hctx hr) rfl)
  | fakeMutLoanSkip hv hs =>
      subst v
      exact hs.cons_index_eq hΩ hacyc
        (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_read_hctx hr) rfl)
  | botEnter hv hs =>
      subst v
      exact hs.cons_index_eq hΩ hacyc
        (hr.append (Read.bot rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_read_hctx hr) rfl)
  | deadShrBorrowEnter hv hs =>
      subst v
      exact hs.cons_index_eq hΩ hacyc
        (hr.append (Read.deadShrBorrow rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_read_hctx hr) rfl)
  | deadMutBorrowEnter hv hs =>
      subst v
      exact hs.cons_index_eq hΩ hacyc
        (hr.append (Read.deadMutBorrow rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_read_hctx hr) rfl)
  | shrLoanLeft hv hs =>
      subst v
      exact hs.cons_index_eq hΩ hacyc
        (hr.append (Read.shrLoan rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_read_hctx hr) rfl)
  | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs =>
      subst v
      have hn : ¬ BC.LftDead (Env.hctx Γ Ω) _ :=
        not_dead_of_live_le (hΩ.allLive_read_hctx hr).1 hle
      exact (hn hs.mutLoan_cons_inv.1).elim
  | cyclicMutLoan hv hm hs =>
      subst v
      obtain ⟨τ_view, hm', hs'⟩ := h'.cml_cons_future
      obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, child, hb, -⟩ := hΩ.cmlToCmbH hr
      have hc := hb.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hw := Env.wellFormed_read_at hΩ.bindingsWf hc hΩ.declsWf
      have hbase := hΩ.toWellFormed.cml_payload_viewH hr hb hm
      have hbase' := hΩ.toWellFormed.cml_payload_viewH hr hb hm'
      have hleft := BC.SubtypeM.trans hbase hs.mutLoan_cons_inv.2
      have hright := BC.SubtypeM.trans hbase' hs'
      exact BC.SharedSubtype.common_source_cons_index hleft hright hΩ.declsWf hw.toBC_V
        (hΩ.noEmptyView hacyc hc (hw.shared_toBC hΩ.declsWf))
  | folded hv hne hs =>
      subst v
      cases h' with
      | folded hv' hne' hs' =>
          cases hv'
          obtain ⟨Α, T_d, -, -, hα, -⟩ := hΩ.wellFormed_of_envRead_hctx hr
          exact BC.SharedSubtype.common_source_cons_index hs hs' hΩ.declsWf
            (hα _ _ rfl).2.2.1.toV (hΩ.noEmptyView hacyc hr (.folded rfl hne .refl))
      | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv => cases hv
      | cons hv =>
          cases hv
          simp at hne
      | lit | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | deadMutBorrow
      | shrBorrow | deadShrBorrow
      | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip
      | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | bot
      | variants | consVariants | variantsAdt | variantsCons
      | shrLoanLeft | mutLoanRight | shrLoanRight | fnPtr
      | deadMutBorrowEnter | deadShrBorrowEnter | mutBorrowDeadRight | shrBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan
      | activatedResBorrow | activatedResLoanSkip | activatedResBorrowSkip
      | resLoanDeadRight | resBorrowRight => simp_all only [reduceCtorEq]
  | lit hv ht => simp only [reduceCtorEq] at ht
  | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | variants
  | consVariants | variantsAdt | bot
  | mutLoanRight | shrLoanRight | shrBorrowDeadRight | mutBorrowDeadRight =>
      simp_all only [reduceCtorEq]
  | fnPtr hv ht => simp only [reduceCtorEq] at ht
  | cyclicResBorrow | activatedResLoan | activatedResBorrow
  | resLoanDeadRight | resBorrowRight => simp_all only [reduceCtorEq]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

end BorrowCheck.LLBCA

end
