module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorViewFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Keep an already selected constructor when unfolding its folded target. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.constructor_target
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' fields : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.cons T c αs τs fields) (.adt T αs' τs'))
    (hT : D.HasTypeDecl T T_d) :
    BC.SharedSubtype D Δ Γ (.cons T c αs τs fields)
      (.cons T c αs' τs' (T_d.fieldTypes c αs' τs')) := by
  cases h with
  | consAdt hv ht hd hh hc hf hlen hs =>
      cases hv
      cases ht
      have heq := hd.unique hT
      cases heq
      subst hf
      exact .cons rfl rfl hh hlen hs
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft | shrLoanLeft
  | mutLoanRight | shrLoanRight | adt | cons | adtStruct =>
      simp_all only [reduceCtorEq]

theorem SharedSubtypeVT.adt_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs αs' : List (Option Lifetime)} {τs τs' : List BC.Value} {vs : List Value}
    (h : SharedSubtypeVT D Δ Γ (.adt T (some c) cons αs τs vs) (.adt T αs' τs'))
    (hT : D.HasTypeDecl T T_d) :
    SharedSubtypeVT D Δ Γ (.adt T (some c) cons αs τs vs)
      (.cons T c αs' τs' (T_d.fieldTypes c αs' τs')) := by
  cases h with
  | adt hv ht hd hh hidx hc hf hlen hs =>
      cases hv
      cases ht
      cases hidx
      have heq := hd.unique hT
      cases heq
      subst hf
      exact .cons rfl rfl hh hlen (fun i hi => hs i hi (by omega))
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
  | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan
  | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | mutBorrowDeadRight | shrBorrowDeadRight => simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.adt_cons_index
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {T U : String} {c n : Nat} {cons : Bool}
    {αs αs' : List (Option Lifetime)} {τs τs' μs : List BC.Value} {vs : List Value}
    (h : SharedSubtypeVT D Δ Γ (.adt T (some c) cons αs τs vs)
      (.cons U n αs' τs' μs)) : n = c := by
  cases h with
  | cons hv ht hh hlen hs =>
      cases hv
      cases ht
      rfl
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
  | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan
  | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | mutBorrowDeadRight | shrBorrowDeadRight => simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.adt_mutLoan
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {c : Nat} {cons : Bool} {α : Option Lifetime} {σ : BC.Value}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {vs : List Value}
    (h : SharedSubtypeVT D Δ Γ (.adt T (some c) cons αs τs vs) (.mutLoan α σ)) :
    SharedSubtypeVT D Δ (Γ.kill α) (.adt T (some c) cons αs τs vs) σ := by
  cases h with
  | mutLoanRight ht hs => cases ht; exact hs
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
  | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan
  | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | shrLoanRight
  | mutBorrowDeadRight | shrBorrowDeadRight => simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.adt_shrLoan
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {c : Nat} {cons : Bool} {α : Option Lifetime} {σ : BC.Value}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {vs : List Value}
    (h : SharedSubtypeVT D Δ Γ (.adt T (some c) cons αs τs vs) (.shrLoan α σ)) :
    SharedSubtypeVT D Δ Γ (.adt T (some c) cons αs τs vs) σ := by
  cases h with
  | shrLoanRight ht hs => cases ht; exact hs
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
  | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan
  | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight
  | mutBorrowDeadRight | shrBorrowDeadRight => simp_all only [reduceCtorEq]

/-- Pull a selected constructor back into any supported initial view of an
    actual ADT. The witness retains its own header arguments and loan wrappers.
    Its actual value support and both checked-initial side conditions are
    conclusions; neither a common view nor constructor-index agreement is
    assumed. -/
theorem SharedSubtypeVT.constructor_initial
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs αs' : List (Option Lifetime)} {τs τs' : List BC.Value}
    {vs : List Value} {σ : BC.Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length) (hw : σ.WellFormed D Δ.toBC)
    (hv : SharedSubtypeVT D Δ Γ (.adt T (some c) cons αs τs vs) σ)
    (hs : BC.SharedSubtype D Δ.toBC Γ σ (.adt T αs' τs')) :
    ∃ η : BC.Value,
      SharedSubtypeVT D Δ Γ (.adt T (some c) cons αs τs vs) η ∧
      BC.SharedSubtype D Δ.toBC Γ η σ ∧
      BC.SharedSubtype D Δ.toBC Γ η
        (.cons T c αs' τs' (T_d.fieldTypes c αs' τs')) ∧
      (∀ Γ', σ.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' σ → BCValueAllFrozenDeep Γ' η) := by
  cases hs with
  | refl heq =>
      subst σ
      obtain ⟨hb, hr, hl⟩ :=
        (BC.SharedSubtype.refl rfl).constructor_common_refinement hD hT hc hw
      exact ⟨_, hv.adt_constructor hT, hb, hr, hl,
        fun Γ' hf => hf.constructor hD hT hc hw⟩
  | adt hσ ht hd hla ha hlt hτ =>
      subst σ
      cases ht
      have hh : BC.SharedSubtype D Δ.toBC Γ _ (.adt T αs' τs') :=
        .adt rfl rfl hd hla ha hlt hτ
      obtain ⟨hb, hr, hl⟩ := hh.constructor_common_refinement hD hT hc hw
      exact ⟨_, hv.adt_constructor hT, hb, hr, hl,
        fun Γ' hf => hf.constructor hD hT hc hw⟩
  | consAdt hσ ht hd hh hn hf hlen hfields =>
      subst σ
      cases ht
      have hi := hv.adt_cons_index
      subst hi
      have heq := hd.unique hT
      cases heq
      subst hf
      exact ⟨_, hv, .refl rfl, .cons rfl rfl hh hlen hfields,
        fun Γ' hl => hl, fun Γ' hf => hf⟩
  | @mutLoanDeadLeft _ _ _ α inner target hσ ht hd hs =>
      subst σ
      subst target
      obtain ⟨η, hv', hb, hr, hl, hf⟩ :=
        hv.adt_mutLoan.constructor_initial hD hT hc
          (BC.Value.WellFormed.mutLoan_iff.mp hw) (hs.mono (BC.Ctx.Le.kill_self Γ α))
      exact ⟨.mutLoan α η, .mutLoanRight rfl hv',
        .mutLoan rfl rfl (.refl rfl) (hb.mono (BC.Ctx.Le.kill_dead hd)),
        .mutLoanDeadLeft rfl rfl hd (hr.mono (BC.Ctx.Le.kill_dead hd)),
        fun Γ' h => ⟨h.1, hl Γ' h.2⟩,
        fun Γ' h => by
          simp only [BCValueAllFrozenDeep] at h ⊢
          exact ⟨h.1, hf Γ' h.2⟩⟩
  | @shrLoanLeft _ _ _ α inner target hσ ht hs =>
      subst σ
      subst target
      obtain ⟨η, hv', hb, hr, hl, hf⟩ :=
        hv.adt_shrLoan.constructor_initial hD hT hc
          (BC.Value.WellFormed.shrLoan_iff.mp hw) hs
      exact ⟨.shrLoan α η, .shrLoanRight rfl hv',
        .shrLoan rfl rfl hb, .shrLoanLeft rfl rfl hr,
        fun Γ' h => ⟨h.1, hl Γ' h.2⟩,
        fun Γ' h => by
          simp only [BCValueAllFrozenDeep] at h ⊢
          exact ⟨h.1, hf Γ' h.2⟩⟩
  | mutBorrow hσ ht hge hh hs | shrBorrow hσ ht hge hs
  | mutLoan hσ ht hle hs | shrLoan hσ ht hs | box hσ ht hs
  | tuple hσ ht hlen hs | bot hσ ht hh | cons hσ ht hh hlen hs
  | mutLoanRight hσ ht hs | shrLoanRight hσ ht hs
  | adtStruct hσ ht hd hn hh hf hlen hs => cases ht
  | mutBorrowDeadRight ht hd hh | shrBorrowDeadRight ht hd hh => cases ht
termination_by sizeOf σ
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

end BorrowCheck.LLBCA

end
