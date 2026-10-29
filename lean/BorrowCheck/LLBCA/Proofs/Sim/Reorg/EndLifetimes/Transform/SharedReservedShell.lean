module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBackShared

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only enumeration of the four retained reserved wrappers. -/
inductive ReservedShell where
  | loan (res : Bool) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (p : BC.Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime)
      (f : BC.Value) (ts : List BC.Value)
  | cyclicLoan (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet) (β₀ β : Lifetime)
      (f : BC.Value) (ts : List BC.Value)
  | activatedLoan (α : Option Lifetime) (p c : BC.Value) (β : Option Lifetime) (f : BC.Value)
      (ηs : List Lifetime)
  | activatedBorrow (α : Option Lifetime) (p : BC.Value) (β : Option Lifetime) (f : BC.Value)

def ReservedShell.wrap : ReservedShell → Value → Value
  | .loan res ℓ α₀ α p vis β₀ β f ts, c => .resLoan res ℓ α₀ α p c vis β₀ β f ts
  | .cyclicLoan vis ℓ Α_c β₀ β f ts, c => .cyclicResLoan vis ℓ Α_c β₀ β f ts c
  | .activatedLoan α p c β f ηs, v => .activatedResLoan α p c β f v ηs
  | .activatedBorrow α p β f, v => .activatedResBorrow α p β f v

theorem ReservedShell.childAt_loan (s : ReservedShell) (v : Value) :
    (s.wrap v).childAt .loan = some v := by
  cases s with
  | loan | cyclicLoan | activatedLoan | activatedBorrow => rfl

theorem Write.reservedShell_ancestor {s : ReservedShell} {source current new : Value}
    {P : PathElems} (hn : P ≠ []) (hw : Write source P new (s.wrap current)) :
    ∃ c, source = s.wrap c := by
  cases hw with
  | base hp ht => exact (hn hp).elim
  | resLoan hs hp ht hi =>
      cases s with
      | loan => cases ht; exact ⟨_, hs⟩
      | cyclicLoan | activatedLoan | activatedBorrow => cases ht
  | cyclicResLoan hs hp ht hi =>
      cases s with
      | cyclicLoan => cases ht; exact ⟨_, hs⟩
      | loan | activatedLoan | activatedBorrow => cases ht
  | activatedResLoan hs hp ht hi =>
      cases s with
      | activatedLoan => cases ht; exact ⟨_, hs⟩
      | loan | cyclicLoan | activatedBorrow => cases ht
  | activatedResBorrow hs hp ht hi =>
      cases s with
      | activatedBorrow => cases ht; exact ⟨_, hs⟩
      | loan | cyclicLoan | activatedLoan => cases ht
  | var hs hp ht | derefBox hs hp ht | derefMutBorrow hs hp ht
  | cyclicMutBorrow hs hp ht
  | virtualMutLoan hs hp ht | fakeMutLoan hs hp ht | shrLoan hs hp ht | bot hs hp ht
  | fieldTuple hs hg hp ht | fieldAdt hs hg hp ht | ifThenElse hs hp ht | ghost hs hp ht =>
      cases s with
      | loan | cyclicLoan | activatedLoan | activatedBorrow => cases ht

theorem Write.reservedShell_target {s : ReservedShell} {current target new : Value}
    {P : PathElems} (hn : P ≠ []) (hw : Write (s.wrap current) P new target) :
    ∃ Q c, P = .loan :: Q ∧ target = s.wrap c ∧ Write current Q new c := by
  cases hw with
  | base hp ht => exact (hn hp).elim
  | resLoan hs hp ht hi =>
      cases s with
      | loan => cases hs; exact ⟨_, _, hp, ht, hi⟩
      | cyclicLoan | activatedLoan | activatedBorrow => cases hs
  | cyclicResLoan hs hp ht hi =>
      cases s with
      | cyclicLoan => cases hs; exact ⟨_, _, hp, ht, hi⟩
      | loan | activatedLoan | activatedBorrow => cases hs
  | activatedResLoan hs hp ht hi =>
      cases s with
      | activatedLoan => cases hs; exact ⟨_, _, hp, ht, hi⟩
      | loan | cyclicLoan | activatedBorrow => cases hs
  | activatedResBorrow hs hp ht hi =>
      cases s with
      | activatedBorrow => cases hs; exact ⟨_, _, hp, ht, hi⟩
      | loan | cyclicLoan | activatedLoan => cases hs
  | var hs | derefBox hs | derefMutBorrow hs
  | cyclicMutBorrow hs | virtualMutLoan hs | fakeMutLoan hs | shrLoan hs | bot hs
  | fieldTuple hs | fieldAdt hs | ifThenElse hs | ghost hs =>
      cases s with
      | loan | cyclicLoan | activatedLoan | activatedBorrow => cases hs

theorem ReservedShell.shape {D Δ Γ source target}
    (s : ReservedShell) (h : Value.SharedTransform D Δ Γ source target) :
    (s.wrap target).toBC.shape = (s.wrap source).toBC.shape := by
  cases s with
  | loan res ℓ α₀ α p vis β₀ β f ts =>
      cases res with
      | false =>
          cases vis with
          | false => simp only [ReservedShell.wrap, Value.toBC]
          | true => simp only [ReservedShell.wrap, Value.toBC]
      | true => simpa only [ReservedShell.wrap, Value.toBC, BC.Value.shape] using h.shape
  | cyclicLoan vis =>
      cases vis with
      | false | true => simp only [ReservedShell.wrap, Value.toBC]
  | activatedLoan | activatedBorrow => simp only [ReservedShell.wrap, Value.toBC]

/-- The view transport through a reserved shell, given the transport of its content under the
    hidden constraints recorded below the mode for the content `X` of the shell (the source or the
    target of the transform). -/
theorem ReservedShell.sharedView_of {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    {Α : BC.LftSet}
    (s : ReservedShell) (hD : D.WellFormed)
    (hshape : (s.wrap target).toBC.shape = (s.wrap source).toBC.shape) (X : Value)
    (hin : ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ}, m.IsShared → BC.Ctx.Le Γ Γ' →
      Value.SatBelowMode Γ' ∅ m X →
      SharedSubtypeVT D Δ Γ' m source τ → SharedSubtypeVT D Δ Γ' m target τ)
    (hs : (s.wrap source).WellFormed D Δ Γ Α true)
    (ht : (s.wrap target).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ}, m.IsShared → BC.Ctx.Le Γ Γ' →
      Value.SatBelowMode Γ' ∅ m (s.wrap X) →
      SharedSubtypeVT D Δ Γ' m (s.wrap source) τ →
      SharedSubtypeVT D Δ Γ' m (s.wrap target) τ := by
  intro Γ' m τ hm hΓ hsat hv
  have hc : ∀ {σ}, CompatType D (s.wrap source) σ → CompatType D (s.wrap target) σ := by
    intro σ hc
    exact BC.Compat.ofShapeRec ht.toBC (hc.wellFormedL_target hD hs)
      (ht.weak hD).toBC_closed ((BC.Compat.closed_iff hD hc).mp (hs.weak hD).toBC_closed)
      (hshape.trans hc.toShape)
  generalize hsrc : s.wrap source = w at hv
  induction hv with
  | resLoan he ha hb hp hi hmem hsub =>
      subst he
      cases s with
      | loan =>
          cases hsrc
          exact .resLoan rfl ha hb hp
            (hin hm.strict_isShared hΓ Value.SatBelowMode.modeStrict hi) hmem hsub
      | cyclicLoan | activatedLoan | activatedBorrow => cases hsrc
  | resLoanExists he hmρ hμ ha hb hp hi hmem hsub =>
      subst he
      cases s with
      | loan =>
          cases hsrc
          refine .resLoanExists rfl hmρ hμ ha hb hp ?_ hmem hsub
          -- TODO(exadt-w1): SharedSubtype-ReservedLoan-Exists checks the content at
          -- `cross(Γ', shared-exists(μ), α')` with `ρ ≤ μ`: the content hypothesis `hin` needs the hidden constraints
          -- of the content below `cross(μ, α')` (`SatBelowMode Γ' ∅ (cross(μ, α')) X`), while
          -- `hsat.crossResLoan` only provides them below `cross(ρ, α')`. The bounded judgement
          -- `SharedSubtypeVTB` with `SatBelowModes` at the bound covers it.
          sorry
      | cyclicLoan | activatedLoan | activatedBorrow => cases hsrc
  | cyclicResLoan he hb hmem hsub =>
      subst he
      cases s with
      | cyclicLoan =>
          cases hsrc
          exact .cyclicResLoan rfl hb hmem hsub
      | loan | activatedLoan | activatedBorrow => cases hsrc
  | cyclicResLoanExists he hmρ hb hmem hsub =>
      subst he
      cases s with
      | cyclicLoan =>
          cases hsrc
          exact .cyclicResLoanExists rfl hmρ hb hmem hsub
      | loan | activatedLoan | activatedBorrow => cases hsrc
  | activatedResLoan he hτ hd hp hcur hi =>
      subst he
      cases s with
      | activatedLoan =>
          cases hsrc
          exact .activatedResLoan rfl hτ hd hp hcur (hin hm hΓ
            (hsat.child (fun _ => Value.sharedHiddenConstraints_activatedResLoan _ _ _ _ _ _)) hi)
      | loan | cyclicLoan | activatedBorrow => cases hsrc
  | activatedResBorrow he hτ hi =>
      subst he
      cases s with
      | activatedBorrow =>
          cases hsrc
          exact .activatedResBorrow rfl hτ (hin hm hΓ
            (hsat.child (fun _ => Value.sharedHiddenConstraints_activatedResBorrow _ _ _ _)) hi)
      | loan | cyclicLoan | activatedLoan => cases hsrc
  | activatedResLoanSkip he hi =>
      subst he
      cases s with
      | activatedLoan =>
          cases hsrc
          exact .activatedResLoanSkip rfl (hin hm hΓ
            (hsat.child (fun _ => Value.sharedHiddenConstraints_activatedResLoan _ _ _ _ _ _)) hi)
      | loan | cyclicLoan | activatedBorrow => cases hsrc
  | activatedResBorrowSkip he hi =>
      subst he
      cases s with
      | activatedBorrow =>
          cases hsrc
          exact .activatedResBorrowSkip rfl (hin hm hΓ
            (hsat.child (fun _ => Value.sharedHiddenConstraints_activatedResBorrow _ _ _ _)) hi)
      | loan | cyclicLoan | activatedLoan => cases hsrc
  | bot hτ hcomp =>
      subst hsrc
      exact .bot hτ (hc hcomp)
  | mutLoanRight hτ hi ih =>
      exact .mutLoanRight hτ (ih BC.ExtSubtypeMode.isShared_sharedStrict
        (by rw [LftCtx.kill_toLftCtx]; exact hΓ.trans (BC.Ctx.Le.kill_self _ _))
        Value.SatBelowMode.sharedStrict hsrc)
  | shrLoanRight hτ hi ih =>
      exact .shrLoanRight hτ (ih hm hΓ hsat hsrc)
  | mutLoanRightExists hτ hmρ hi hsub ih =>
      exact .mutLoanRightExists hτ hmρ (ih hm hΓ hsat hsrc) hsub
  | resBorrowRightExists hτ hmρ hi hsub ih =>
      exact .resBorrowRightExists hτ hmρ (ih hm hΓ hsat hsrc) hsub
  | lower hmρ hle hi ih =>
      -- TODO(exadt-w3): SharedSubtype-Lower case: the IH needs `SatBelowMode Γ' ∅ (shared-exists(ρ)) (s.wrap X)` (below the longer `ρ`), while `hsat` only gives it below `ρ'`.
      sorry
  | resLoanDeadRight hτ hd hp hf hi ih =>
      subst hτ
      exact .resLoanDeadRight rfl hd hp hf (ih hm hΓ hsat hsrc)
  | resBorrowRight hτ hi ih =>
      subst hτ
      exact .resBorrowRight rfl (ih hm hΓ hsat hsrc)
  | lit he | var he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he
  | cyclicMutBorrowExists he | deadMutBorrow he | deadMutBorrowExists he | shrBorrow he
  | deadShrBorrow he | mutLoan he | mutLoanExists he | virtualMutLoan he
  | virtualMutLoanExists he | cyclicMutLoan he | fakeMutLoan he | fakeMutLoanExists he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | resBorrow he
  | resBorrowExists he | cyclicResBorrow he | cyclicResBorrowExists he | box he
  | tuple he | fnPtr he | botBot he | botEnter he | shrLoanLeft he | adt he | adtView he
  | cons he | symbolicElim he | symbolicSubtype he | ifThenElseTrue he
  | ifThenElseFalse he | ghost he =>
      subst he
      cases s with
      | loan | cyclicLoan | activatedLoan | activatedBorrow => cases hsrc

theorem Value.SharedTransform.reservedShell {D Δ Γ source target Α}
    (h : Value.SharedTransform D Δ Γ source target)
    (s : ReservedShell) (hD : D.WellFormed)
    (hs : (s.wrap source).WellFormed D Δ Γ Α true)
    (ht : (s.wrap target).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ (s.wrap source) (s.wrap target) where
  sourceWf := ⟨Α, hs⟩
  targetWf := ⟨Α, ht⟩
  shape := s.shape h
  sharedView := s.sharedView_of hD (s.shape h) target h.sharedView hs ht
  shcRev := by
    cases s with
    | loan res ℓ α₀ α p vis β₀ β f ts =>
        exact h.shcRev.resLoan res ℓ α₀ α p vis β₀ β f ts res ℓ α p vis β₀ β f ts
    | cyclicLoan vis ℓ Α_c β₀ β f ts =>
        exact Value.ShcRev.of_empty
          (fun _ _ => Value.sharedHiddenConstraints_cyclicResLoan _ _ _ _ _ _ _)
    | activatedLoan α p c β f ηs =>
        exact h.shcRev.transparent
          (fun _ _ => Value.sharedHiddenConstraints_activatedResLoan _ _ _ _ _ _)
          (fun _ _ => Value.sharedHiddenConstraints_activatedResLoan _ _ _ _ _ _)
    | activatedBorrow α p β f =>
        exact h.shcRev.transparent
          (fun _ _ => Value.sharedHiddenConstraints_activatedResBorrow _ _ _ _)
          (fun _ _ => Value.sharedHiddenConstraints_activatedResBorrow _ _ _ _)

end BorrowCheck.LLBCA

end
