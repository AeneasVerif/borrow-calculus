module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Observation.CyclicObservation
public import BorrowCheck.LLBCA.Proofs.WfCtxP2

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

/-- A partial constructor observation, not a physical path: conditional left
    alternatives and loan futures determine the tag; folded structs have tag zero. -/
private noncomputable def constructorTag (D : BC.DeclCtx) (v : BC.Ty) : Option Nat := by
  classical
  exact match v with
  | .cons _ n _ _ => some n
  | .adt T _ _ =>
      if ∃ td, D.HasTypeDecl T td ∧ td.constructors.length = 1 then some 0 else none
  | .mutLoan _ child | .shrLoan _ child | .ifThenElse _ child _ =>
      constructorTag D child
  | .resLoan _ _ _ _ future => constructorTag D future
  | _ => none
termination_by sizeOf v

private theorem constructorTag_shared {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {v w : BC.Ty} (h : BC.SharedSubtype D Δ Γ v w) :
    D.WellFormed → v.WellFormedV D Δ → ∀ n,
      constructorTag D w = some n → constructorTag D v = some n := by
  apply BC.SharedSubtype.recShared (t := h)
    (motive_1 := fun _ _ v w _ => D.WellFormed → v.WellFormedV D Δ → ∀ n,
      constructorTag D w = some n → constructorTag D v = some n)
    (motive_2 := fun _ _ _ _ _ => True)
  case fnPtr =>
    intro Γ Γ_fb Γ' Γ''' _ v₀ v₁ γ δ n n' C C' τs τs' τ τ' βs ιs _ hΓ_fb hv₀ hv₁
      _ _ _ _ _ _ _ _ _ _ _ _ hD _ k hk
    subst hΓ_fb
    unfold BC.Ty.replaceDead at hv₀ hv₁
    obtain ⟨_, _, _, rfl⟩ := BorrowCheck.BC.Ty.eq_fnPtr_of_mapOptLifetimes hv₁
    simp [constructorTag] at hk
  case refl =>
    intros
    subst_vars
    assumption
  case transRule =>
    intro Γ _ v mid w hs ht ihs iht hD hw n hn
    exact ihs hD hw n (iht hD (hs.wf_fwd hD hw.toWF).toV n hn)
  case literalValue =>
    intro Γ _ v w lit hv hw hD hsrc n hn
    subst_vars
    cases lit with
    | bool | int => simp [BC.Literal.Val.toType, constructorTag] at hn
  case mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight | box | tuple | sharedBot | symbolicElim | symbolicSubtype | bot
      | mutBorrowDeadRight | shrBorrowDeadRight | sharedMutBorrowDeadRight | sharedShrBorrowDeadRight =>
    intros
    subst_vars
    rename_i hn
    simp only [constructorTag, reduceCtorEq] at hn
  case mutLoan =>
    intro Γ _ v w a b child child' hv hw hab hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact ih hD (BC.Ty.WellFormedV.mutLoan_iff.mp hsrc).1 n hn
  case shrLoan =>
    intro Γ _ v w a b child child' hv hw _ hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact ih hD (BC.Ty.WellFormedV.shrLoan_iff.mp hsrc).1 n hn
  case sharedResLoan =>
    intro Γ _ v w a a' b b' p p' c c' f f' hv hw ha hb hp hc hf ihc ihf hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact ihf hD (BC.Ty.WellFormedV.resLoan_iff.mp hsrc).2.2.2.2.1 n hn
  case sharedResLoanActivate =>
    intro Γ _ v w a b p c f hv hw hd hpc hcf hD hsrc n hn
    subst_vars
    rw [constructorTag.eq_def] at hn ⊢
    exact hn
  case resLoanDeadRight =>
    intro Γ _ v w a b p c f hv hw hd hpc hcf hD hsrc n hn
    subst_vars
    rw [constructorTag.eq_def] at hn ⊢
    exact hn
  case mutLoanDeadLeft =>
    intro Γ _ v w a child child' hv hw hd hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag]
    exact ih hD (BC.Ty.WellFormedV.mutLoan_iff.mp hsrc).1 n hn
  case sharedShrLoanLeft =>
    intro Γ _ v w a child child' hv hw hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag]
    exact ih hD (BC.Ty.WellFormedV.shrLoan_iff.mp hsrc).1 n hn
  case sharedMutLoanRight | shrLoanRight | mutLoanRight =>
    intro Γ _ v w a child child' hv hw hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn
    exact ih hD hsrc n hn
  case mutLoanRightForget =>
    intro Γ _ v w a child child' hv hw hs _ ih hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn
    exact ih hD hsrc n hn
  case adt =>
    intro Γ _ v w T td as as' ts ts' hv hw hd hla hl hlt ht _ hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact hn
  case cons =>
    intro Γ _ v w T index ts ts' fields fields' hv hw hlt ht hlf hf ih hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact hn
  case consAdt =>
    intro Γ _ v w T td index as ts ts' fields typed hv hw hd hla hlt hargs hi hexc hf hlf hs ih harity hD
      hsrc n hn
    subst_vars
    simp only [constructorTag] at hn ⊢
    split at hn
    · rename_i hone
      obtain ⟨td', hd', hlen⟩ := hone
      have he := hd.unique hd'
      subst td'
      have hz : index = 0 := by omega
      simpa only [hz] using hn
    · cases hn
  case adtStruct =>
    intro Γ _ v w T td as ts ts' fields typed hv hw hd hla hone hexc hlt hargs hf hlf hs ih harity hD
      hsrc n hn
    subst_vars
    have hex : ∃ td', D.HasTypeDecl T td' ∧ td'.constructors.length = 1 :=
      ⟨td, hd, hone⟩
    simpa only [constructorTag, if_pos hex] using hn
  case ifThenElse =>
    intro Γ _ v w left right left' right' s hv hw hl hr ihl ihr hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact ihl hD (BC.Ty.WellFormedV.ifThenElse_iff.mp hsrc).2.1 n hn
  case covariant | contravariant | invariant =>
    intros
    trivial
  case shrLoanSubsumed =>
    intro Γ _ v w a _ child child' hv hw hs _ _ ih hD hsrc n hn
    subst_vars
    rw [constructorTag]
    exact ih hD (BC.Ty.WellFormedV.shrLoan_iff.mp hsrc).1 n hn
  case shrLoanDeadLeft =>
    intro Γ _ v w a child child' hv hw _ hs ih hD hsrc n hn
    subst_vars
    rw [constructorTag]
    exact ih hD (BC.Ty.WellFormedV.shrLoan_iff.mp hsrc).1 n hn
  case resLoanActivate =>
    intro Γ _ v w a b p c f hv hw hd hpc hcf hD hsrc n hn
    subst_vars
    rw [constructorTag.eq_def] at hn ⊢
    exact hn
  case resLoan =>
    intro Γ _ v w a a' b b' p p' c c' f f' hv hw ha hb hp hc hf ihc _ ihf hD hsrc n hn
    subst_vars
    rw [constructorTag] at hn ⊢
    exact ihf hD (BC.Ty.WellFormedV.resLoan_iff.mp hsrc).2.2.2.2.1 n hn
theorem _root_.BorrowCheck.BC.SharedSubtype.common_source_cons_index
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {σ : BC.Ty} {T U : String} {c n : Nat}
    {τs σs fields fields' : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ σ (.cons T c τs fields))
    (h' : BC.SharedSubtype D Δ Γ σ (.cons U n σs fields'))
    (hD : D.WellFormed) (hw : σ.WellFormedV D Δ) : c = n := by
  have hc := constructorTag_shared h hD hw c (by simp only [constructorTag])
  have hn := constructorTag_shared h' hD hw n (by simp only [constructorTag])
  exact Option.some.inj (hc.symm.trans hn)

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
  | shrLoan | box | botBot | adt | cons | bot | mutLoanRight | shrLoanRight | fnPtr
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
  | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | cons | bot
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
  | activatedResBorrowSkip hv | fnPtr hv => cases hv

/-- Two supported constructor views of the same actual value have the same
    index. At a cyclic loan, both observations have the actual retained image
    as a shared lower bound; no equality of their selected futures is used. -/
theorem SharedSubtypeVT.cons_index_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π : Path} {v : Value} {T U : String} {c n : Nat}
    {τs σs fields fields' : List BC.Ty}
    (hΩ : Env.WellFormedAndLive D Δ Γ Ω) (hr : EnvRead Ω π v)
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
      | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | bot
      | shrLoanLeft | mutLoanRight | shrLoanRight | fnPtr
      | deadShrBorrowEnter | deadMutBorrowEnter | shrBorrowDeadRight | mutBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan
      | activatedResBorrow | activatedResLoanSkip | activatedResBorrowSkip
      | resLoanDeadRight | resBorrowRight => simp_all only [reduceCtorEq]
  | activatedResLoanSkip hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
        (hr.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_read_hctx hr) rfl)
  | activatedResBorrowSkip hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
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
      exact hs.cons_index_eq hΩ
        (hr.append (Read.virtualMutLoan rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_read_hctx hr) rfl)
  | fakeMutLoanSkip hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
        (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_read_hctx hr) rfl)
  | botEnter hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
        (hr.append (Read.bot rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_read_hctx hr) rfl)
  | deadShrBorrowEnter hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
        (hr.append (Read.deadShrBorrow rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_read_hctx hr) rfl)
  | deadMutBorrowEnter hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
        (hr.append (Read.deadMutBorrow rfl rfl (.base rfl rfl)))
        (h'.cons_transparent (hΩ.allLive_read_hctx hr) rfl)
  | shrLoanLeft hv hs =>
      subst v
      exact hs.cons_index_eq hΩ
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
  | folded hv hne hs =>
      subst v
      cases h' with
      | folded hv' hne' hs' =>
          cases hv'
          obtain ⟨Α, T_d, -, -, hα, -⟩ := hΩ.wellFormed_of_envRead_hctx hr
          exact BC.SharedSubtype.common_source_cons_index hs hs' hΩ.declsWf
            (hα _ _ rfl).2.2.1.toV
      | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv => cases hv
      | cons hv =>
          cases hv
          simp at hne
      | lit | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | deadMutBorrow
      | shrBorrow | deadShrBorrow
      | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip
      | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | bot
      | shrLoanLeft | mutLoanRight | shrLoanRight | fnPtr
      | deadMutBorrowEnter | deadShrBorrowEnter | mutBorrowDeadRight | shrBorrowDeadRight =>
          simp_all only [reduceCtorEq]
      | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan
      | activatedResBorrow | activatedResLoanSkip | activatedResBorrowSkip
      | resLoanDeadRight | resBorrowRight => simp_all only [reduceCtorEq]
  | lit hv ht => simp only [reduceCtorEq] at ht
  | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | bot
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
