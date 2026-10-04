module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBackShared

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only enumeration of the four retained reserved wrappers. -/
inductive ReservedShell where
  | loan (res : Bool) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (p : BC.Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime)
      (f : BC.Value) (ts : List BC.Value)
  | cyclicLoan (vis : Bool) (ℓ : LoanId) (β₀ β : Lifetime)
      (f : BC.Value) (ts : List BC.Value)
  | activatedLoan (α : Option Lifetime) (p c : BC.Value) (β : Option Lifetime) (f : BC.Value)
  | activatedBorrow (α : Option Lifetime) (p : BC.Value) (β : Option Lifetime) (f : BC.Value)

def ReservedShell.wrap : ReservedShell → Value → Value
  | .loan res ℓ α₀ α p vis β₀ β f ts, c => .resLoan res ℓ α₀ α p c vis β₀ β f ts
  | .cyclicLoan vis ℓ β₀ β f ts, c => .cyclicResLoan vis ℓ β₀ β f ts c
  | .activatedLoan α p c β f, v => .activatedResLoan α p c β f v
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
  | deadMutBorrow hs hp ht | deadShrBorrow hs hp ht | cyclicMutBorrow hs hp ht
  | virtualMutLoan hs hp ht | fakeMutLoan hs hp ht | shrLoan hs hp ht | bot hs hp ht
  | fieldTuple hs hg hp ht | fieldAdt hs hg hp ht | ifThenElse hs hp ht =>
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
  | var hs | derefBox hs | derefMutBorrow hs | deadMutBorrow hs | deadShrBorrow hs
  | cyclicMutBorrow hs | virtualMutLoan hs | fakeMutLoan hs | shrLoan hs | bot hs
  | fieldTuple hs | fieldAdt hs | ifThenElse hs =>
      cases s with
      | loan | cyclicLoan | activatedLoan | activatedBorrow => cases hs

private theorem ReservedShell.shape {D Δ Γ source target}
    (s : ReservedShell) (h : Value.SharedTransform D Δ Γ S source target) :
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

private theorem ReservedShell.sharedView {D Δ Γ source target Α}
    (s : ReservedShell) (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ S source target)
    (hs : (s.wrap source).WellFormed D Δ Γ S Α true)
    (ht : (s.wrap target).WellFormed D Δ Γ S Α true) :
    ∀ {Γ' τ}, BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S (s.wrap source) τ →
      SharedSubtypeVT D Δ Γ' S (s.wrap target) τ := by
  intro Γ' τ hΓ hv
  have hc : ∀ {σ}, CompatType D (s.wrap source) σ → CompatType D (s.wrap target) σ := by
    intro σ hc
    exact BC.Compat.ofShape ht.toBC (hc.wellFormed_target hD hs)
      ((s.shape h).trans hc.toShape)
  cases hv with
  | resLoan he ha hb hp hi hm hsub hwt =>
      cases s with
      | loan =>
          cases he
          exact .resLoan rfl ha hb hp (h.sharedView hΓ hi) hm hsub hwt
      | cyclicLoan | activatedLoan | activatedBorrow => cases he
  | cyclicResLoan he hb hm hsub hwt =>
      cases s with
      | cyclicLoan =>
          cases he
          exact .cyclicResLoan rfl hb hm hsub hwt
      | loan | activatedLoan | activatedBorrow => cases he
  | activatedResLoan he hτ hd hp hcur hwt hi =>
      cases s with
      | activatedLoan =>
          cases he
          exact .activatedResLoan rfl hτ hd hp hcur hwt (h.sharedView hΓ hi)
      | loan | cyclicLoan | activatedBorrow => cases he
  | activatedResBorrow he hτ hi =>
      cases s with
      | activatedBorrow =>
          cases he
          exact .activatedResBorrow rfl hτ (h.sharedView hΓ hi)
      | loan | cyclicLoan | activatedLoan => cases he
  | activatedResLoanSkip he hi =>
      cases s with
      | activatedLoan =>
          cases he
          exact .activatedResLoanSkip rfl (h.sharedView hΓ hi)
      | loan | cyclicLoan | activatedBorrow => cases he
  | activatedResBorrowSkip he hi =>
      cases s with
      | activatedBorrow =>
          cases he
          exact .activatedResBorrowSkip rfl (h.sharedView hΓ hi)
      | loan | cyclicLoan | activatedLoan => cases he
  | bot hτ hcomp => exact .bot hτ (hc hcomp)
  | mutBorrowDeadRight hτ hd hcomp => exact .mutBorrowDeadRight hτ hd (hc hcomp)
  | shrBorrowDeadRight hτ hd hcomp => exact .shrBorrowDeadRight hτ hd (hc hcomp)
  | mutLoanRight hτ hi =>
      exact .mutLoanRight hτ (s.sharedView hD h hs ht
        (hΓ.trans (BC.Ctx.Le.kill_self Γ' _)) hi)
  | shrLoanRight hτ hi =>
      exact .shrLoanRight hτ (s.sharedView hD h hs ht hΓ hi)
  | resLoanDeadRight hτ hd hp hf hi =>
      have hsmall := resLoanRight_rank hτ
      simp only [hτ, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst hτ
      exact .resLoanDeadRight rfl hd hp hf (s.sharedView hD h hs ht hΓ hi)
  | resBorrowDeadRight hτ hi =>
      have hsmall := resBorrowRight_rank hτ
      simp only [hτ, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst hτ
      exact .resBorrowDeadRight rfl (s.sharedView hD h hs ht hΓ hi)
  | ifThenElseKnownIntroTrue hτ hg hi hcompat hw =>
      subst hτ
      exact .ifThenElseKnownIntroTrue rfl hg (s.sharedView hD h hs ht hΓ hi) hcompat hw
  | ifThenElseKnownIntroFalse hτ hg hi hcompat hw =>
      subst hτ
      exact .ifThenElseKnownIntroFalse rfl hg (s.sharedView hD h hs ht hΓ hi) hcompat hw
  | var he | lit he | tuple he | box he | mutBorrow he | deadMutBorrow he
  | deadMutBorrowSkip he | shrBorrow he | deadShrBorrow he | deadShrBorrowSkip he
  | mutLoan he | cyclicMutBorrow he | cyclicMutLoan he | virtualMutLoan he
  | fakeMutLoan he | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he
  | botBot he | botEnter he | shrLoanLeft he | adt he | cons he
  | resBorrow he | cyclicResBorrow he
  | symbolicElim he | symbolicSubtype he | ifThenElseTrue he
  | ifThenElseFalse he | ifThenElseElim he | ifThenElseKnownElim he =>
      cases s with
      | loan | cyclicLoan | activatedLoan | activatedBorrow => cases he
termination_by Γ' τ _ _ => sizeOf τ

theorem Value.SharedTransform.reservedShell {D Δ Γ source target Α}
    (h : Value.SharedTransform D Δ Γ S source target)
    (s : ReservedShell) (hD : D.WellFormed)
    (hs : (s.wrap source).WellFormed D Δ Γ S Α true)
    (ht : (s.wrap target).WellFormed D Δ Γ S Α true) :
    Value.SharedTransform D Δ Γ S (s.wrap source) (s.wrap target) where
  sourceWf := ⟨Α, hs⟩
  targetWf := ⟨Α, ht⟩
  shape := s.shape h
  sharedView := s.sharedView hD h hs ht
  placeDeref := by
    intro Ω π π_out P δ out hlive he
    cases he with
    | base hp hv =>
        subst out
        exact ⟨s.wrap target, π, .base hp rfl,
          fun _ => ⟨⟨Α, ht⟩, s.sharedView hD h hs ht (BC.Ctx.Le.refl Γ)⟩⟩
    | enterReservedLoan hv hk hi =>
        cases s with
        | loan =>
            cases hv
            obtain ⟨out', π', he', hp⟩ := h.placeDeref hlive hi
            exact ⟨out', π', .enterReservedLoan rfl hk he', hp⟩
        | cyclicLoan | activatedLoan | activatedBorrow => cases hv
    | enterActivatedResLoan hv hi =>
        cases s with
        | activatedLoan =>
            cases hv
            obtain ⟨out', π', he', hp⟩ := h.placeDeref hlive hi
            exact ⟨out', π', .enterActivatedResLoan rfl he', hp⟩
        | loan | cyclicLoan | activatedBorrow => cases hv
    | enterActivatedResBorrow hv hi =>
        cases s with
        | activatedBorrow =>
            cases hv
            obtain ⟨out', π', he', hp⟩ := h.placeDeref hlive hi
            exact ⟨out', π', .enterActivatedResBorrow rfl he', hp⟩
        | loan | cyclicLoan | activatedLoan => cases hv
    | cyclicResBorrow hv | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv
    | derefShrBorrow hv | enterDeadMutBorrow hv | enterDeadShrBorrow hv | enterSharedLoan hv
    | enterVirtualMutLoan hv | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv
    | fieldTuple hv | fieldAdt hv | ifThenElse hv =>
        cases s with
        | loan | cyclicLoan | activatedLoan | activatedBorrow => cases hv

end BorrowCheck.LLBCA

end
