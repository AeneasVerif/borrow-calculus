module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrows
public import BorrowCheck.LLBCA.Proofs.Typing.PositionalWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.WriteWeakWellFormed

/-! # Positional typing through the ending of hard shared borrows

`Value.endHardShrBorrows Ξ` replaces every shared borrow `SB ℓ α₀ τ₀ α τ` whose fixed lifetime
`α₀` is not live in `Ξ` by the dead shared borrow `DSB none τ₀ τ`, at every position at once.
Its positional typing is obtained by ending these shared borrows one at a time: each one is a
single write whose leaf replaces a shared borrow by a dead one (`HasTypeY.shrBorrow_kill`), and
`HasType.write_back_grow_of_step_nf` (with no hidden lifetime added) carries the typing of the
root through it. The number of shared borrows still to end decreases. -/

@[expose] public section

namespace BorrowCheck.LLBCA

open Classical

mutual
/-- Lean-only: the number of shared borrows that `Value.endHardShrBorrows Ξ` ends. Proof-only
    measure. -/
noncomputable def Value.hardShrCount (Ξ : BC.LftCtx) : Value → Nat
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => v.hardShrCount Ξ
  | .activatedResLoan _ _ _ _ _ v _ => v.hardShrCount Ξ
  | .ghost v _ => v.hardShrCount Ξ
  | .activatedResBorrow _ _ _ _ v => v.hardShrCount Ξ
  | .cyclicResLoan _ _ _ _ _ _ _ v => v.hardShrCount Ξ
  | .var _ v => v.hardShrCount Ξ
  | .tuple vs => Values.hardShrCount Ξ vs
  | .mutBorrow _ _ _ _ _ v => v.hardShrCount Ξ
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => v.hardShrCount Ξ
  | .virtualMutLoan _ _ v _ _ => v.hardShrCount Ξ
  | .fakeMutLoan _ v => v.hardShrCount Ξ
  | .shrLoan _ _ _ v => v.hardShrCount Ξ
  | .shrBorrow _ α₀ _ _ _ => if ¬ BC.LftLive Ξ α₀ then 1 else 0
  | .box v => v.hardShrCount Ξ
  | .adt _ _ _ _ _ vs _ => Values.hardShrCount Ξ vs
  | .bot (some v) _ => v.hardShrCount Ξ
  | .ifThenElse _ _ v _ _ => v.hardShrCount Ξ
  | _ => 0

/-- Lean-only: `Value.hardShrCount` summed over a list. Proof-only measure. -/
noncomputable def Values.hardShrCount (Ξ : BC.LftCtx) : List Value → Nat
  | [] => 0
  | v :: vs => v.hardShrCount Ξ + Values.hardShrCount Ξ vs
end

private theorem Values.set_endHardShrBorrows {Ξ : BC.LftCtx} :
    ∀ {vs : List Value} {i : Nat} {a b : Value}, vs[i]? = some a →
      b.hardShrCount Ξ < a.hardShrCount Ξ →
      b.endHardShrBorrows Ξ = a.endHardShrBorrows Ξ →
      Values.hardShrCount Ξ (vs.set i b) < Values.hardShrCount Ξ vs ∧
        Values.endHardShrBorrows Ξ (vs.set i b) = Values.endHardShrBorrows Ξ vs
  | [], _, _, _, h, _, _ => by simp at h
  | x :: xs, 0, a, b, h, hc, he => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      refine ⟨?_, ?_⟩
      · simp only [List.set_cons_zero, Values.hardShrCount]
        omega
      · simp only [List.set_cons_zero, Values.endHardShrBorrows, he]
  | x :: xs, i + 1, a, b, h, hc, he => by
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨h₁, h₂⟩ := Values.set_endHardShrBorrows h hc he
      refine ⟨?_, ?_⟩
      · simp only [List.set_cons_succ, Values.hardShrCount]
        omega
      · simp only [List.set_cons_succ, Values.endHardShrBorrows, h₂]

/-- A write at a readable path whose new leaf has fewer shared borrows to end and the same
    result of ending them decreases the number of shared borrows to end of the whole value and
    keeps the result of ending them. -/
theorem Read.write_endHardShrBorrows {Ξ : BC.LftCtx} {v old : Value} {P : PathElems}
    (hr : Read v P old) : ∀ {new : Value}, new.hardShrCount Ξ < old.hardShrCount Ξ →
      new.endHardShrBorrows Ξ = old.endHardShrBorrows Ξ →
      ∃ out, Write v P new out ∧ out.hardShrCount Ξ < v.hardShrCount Ξ ∧
        out.endHardShrBorrows Ξ = v.endHardShrBorrows Ξ := by
  induction hr with
  | base hp he =>
      intro new hc he'
      subst hp he
      exact ⟨new, .base rfl rfl, hc, he'⟩
  | var hv hp _ ih =>
      intro new hc he'
      subst hv hp
      obtain ⟨out, hw, hc', he''⟩ := ih hc he'
      exact ⟨.var _ out, .var rfl rfl rfl hw, by simpa only [Value.hardShrCount] using hc',
        by simp only [Value.endHardShrBorrows, he'']⟩
  | derefBox hv hp _ ih =>
      intro new hc he'
      subst hv hp
      obtain ⟨out, hw, hc', he''⟩ := ih hc he'
      exact ⟨.box out, .derefBox rfl rfl rfl hw, by simpa only [Value.hardShrCount] using hc',
        by simp only [Value.endHardShrBorrows, he'']⟩
  | derefMutBorrow hv hp _ ih =>
      intro new hc he'
      subst hv hp
      obtain ⟨out, hw, hc', he''⟩ := ih hc he'
      exact ⟨.mutBorrow _ _ _ _ _ out, .derefMutBorrow rfl rfl rfl hw,
        by simpa only [Value.hardShrCount] using hc', by simp only [Value.endHardShrBorrows, he'']⟩
  | cyclicMutBorrow hv hp _ ih =>
      intro new hc he'
      subst hv hp
      obtain ⟨out, hw, hc', he''⟩ := ih hc he'
      exact ⟨.cyclicMutBorrow _ _ _ _ _ _ _ out, .cyclicMutBorrow rfl rfl rfl hw,
        by simpa only [Value.hardShrCount] using hc', by simp only [Value.endHardShrBorrows, he'']⟩
  | virtualMutLoan hv hp _ ih =>
      intro new hc he'
      subst hv hp
      obtain ⟨out, hw, hc', he''⟩ := ih hc he'
      exact ⟨.virtualMutLoan _ _ out _ _, .virtualMutLoan rfl rfl rfl hw,
        by simpa only [Value.hardShrCount] using hc', by simp only [Value.endHardShrBorrows, he'']⟩
  | fakeMutLoan hv hp _ ih =>
      intro new hc he'
      subst hv hp
      obtain ⟨out, hw, hc', he''⟩ := ih hc he'
      exact ⟨.fakeMutLoan _ out, .fakeMutLoan rfl rfl rfl hw,
        by simpa only [Value.hardShrCount] using hc', by simp only [Value.endHardShrBorrows, he'']⟩
  | bot hv hp _ ih =>
      intro new hc he'
      subst hv hp
      obtain ⟨out, hw, hc', he''⟩ := ih hc he'
      exact ⟨.bot (some out) _, .bot rfl rfl rfl hw,
        by simpa only [Value.hardShrCount] using hc', by simp only [Value.endHardShrBorrows, he'']⟩
  | shrLoan hv hp _ ih =>
      intro new hc he'
      subst hv hp
      obtain ⟨out, hw, hc', he''⟩ := ih hc he'
      exact ⟨.shrLoan _ _ _ out, .shrLoan rfl rfl rfl hw,
        by simpa only [Value.hardShrCount] using hc', by simp only [Value.endHardShrBorrows, he'']⟩
  | activatedResBorrow hv hp _ ih =>
      intro new hc he'
      subst hv hp
      obtain ⟨out, hw, hc', he''⟩ := ih hc he'
      exact ⟨.activatedResBorrow _ _ _ _ out, .activatedResBorrow rfl rfl rfl hw,
        by simpa only [Value.hardShrCount] using hc', by simp only [Value.endHardShrBorrows, he'']⟩
  | resLoan hv hp _ ih =>
      intro new hc he'
      subst hv hp
      obtain ⟨out, hw, hc', he''⟩ := ih hc he'
      exact ⟨.resLoan _ _ _ _ _ out _ _ _ _ _, .resLoan rfl rfl rfl hw,
        by simpa only [Value.hardShrCount] using hc', by simp only [Value.endHardShrBorrows, he'']⟩
  | activatedResLoan hv hp _ ih =>
      intro new hc he'
      subst hv hp
      obtain ⟨out, hw, hc', he''⟩ := ih hc he'
      exact ⟨.activatedResLoan _ _ _ _ _ out _, .activatedResLoan rfl rfl rfl hw,
        by simpa only [Value.hardShrCount] using hc', by simp only [Value.endHardShrBorrows, he'']⟩
  | ghost hv hp _ ih =>
      intro new hc he'
      subst hv hp
      obtain ⟨out, hw, hc', he''⟩ := ih hc he'
      exact ⟨.ghost out _, .ghost rfl rfl rfl hw,
        by simpa only [Value.hardShrCount] using hc', by simp only [Value.endHardShrBorrows, he'']⟩
  | cyclicResLoan hv hp _ ih =>
      intro new hc he'
      subst hv hp
      obtain ⟨out, hw, hc', he''⟩ := ih hc he'
      exact ⟨.cyclicResLoan _ _ _ _ _ _ _ out, .cyclicResLoan rfl rfl rfl hw,
        by simpa only [Value.hardShrCount] using hc', by simp only [Value.endHardShrBorrows, he'']⟩
  | fieldTuple hv hg hp _ ih =>
      intro new hc he'
      subst hv hp
      obtain ⟨out, hw, hc', he''⟩ := ih hc he'
      obtain ⟨hcs, hes⟩ := Values.set_endHardShrBorrows hg hc' he''
      exact ⟨.tuple (List.set _ _ out), .fieldTuple rfl hg rfl rfl hw,
        by simpa only [Value.hardShrCount] using hcs, by simp only [Value.endHardShrBorrows, hes]⟩
  | fieldAdt hv hg hp _ ih =>
      intro new hc he'
      subst hv hp
      obtain ⟨out, hw, hc', he''⟩ := ih hc he'
      obtain ⟨hcs, hes⟩ := Values.set_endHardShrBorrows hg hc' he''
      exact ⟨.adt _ _ _ _ _ (List.set _ _ out) _, .fieldAdt rfl hg rfl rfl hw,
        by simpa only [Value.hardShrCount] using hcs, by simp only [Value.endHardShrBorrows, hes]⟩
  | ifThenElse hv hp _ ih =>
      intro new hc he'
      subst hv hp
      obtain ⟨out, hw, hc', he''⟩ := ih hc he'
      exact ⟨.ifThenElse _ _ out _ _, .ifThenElse rfl rfl rfl hw,
        by simpa only [Value.hardShrCount] using hc', by simp only [Value.endHardShrBorrows, he'']⟩

private theorem Values.endHardShrBorrows_eq_self {Ξ : BC.LftCtx} :
    ∀ {vs : List Value}, (∀ x ∈ vs, x.endHardShrBorrows Ξ = x) →
      Values.endHardShrBorrows Ξ vs = vs
  | [], _ => rfl
  | x :: xs, h => by
      simp only [Values.endHardShrBorrows,
        h x List.mem_cons_self, Values.endHardShrBorrows_eq_self
          (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Ending the hard shared borrows keeps a value none of whose shared borrows has a fixed
    lifetime dead in `Ξ`. -/
theorem Value.endHardShrBorrows_eq_self {Ξ : BC.LftCtx} :
    ∀ {v : Value}, (∀ {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {τ : BC.Value}, Read v P (.shrBorrow ℓ α₀ τ₀ α τ) →
        BC.LftLive Ξ α₀) →
      v.endHardShrBorrows Ξ = v := by
  intro v
  induction hs : sizeOf v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
  intro h
  cases v with
  | lit => rfl
  | fnPtr => rfl
  | resBorrow => rfl
  | cyclicResBorrow => rfl
  | mutLoan => rfl
  | deadMutBorrow => rfl
  | cyclicMutLoan => rfl
  | deadShrBorrow => rfl
  | shrBorrow ℓ α₀ τ₀ α τ =>
      have hl := h (.base rfl rfl)
      simp only [Value.endHardShrBorrows, hl, not_true_eq_false, ↓reduceIte]
  | resLoan res ℓ α₀ α p inner vis β₀ β f ts =>
      simp only [Value.endHardShrBorrows]
      rw [ih (sizeOf inner) (by subst hs; simp; omega) rfl (fun hr => h (.resLoan rfl rfl hr))]
  | activatedResLoan α p c β f inner ηs =>
      simp only [Value.endHardShrBorrows]
      rw [ih (sizeOf inner) (by subst hs; simp; omega) rfl
        (fun hr => h (.activatedResLoan rfl rfl hr))]
  | ghost inner ηs =>
      simp only [Value.endHardShrBorrows]
      rw [ih (sizeOf inner) (by subst hs; simp; omega) rfl (fun hr => h (.ghost rfl rfl hr))]
  | activatedResBorrow α p β f inner =>
      simp only [Value.endHardShrBorrows]
      rw [ih (sizeOf inner) (by subst hs; simp; omega) rfl
        (fun hr => h (.activatedResBorrow rfl rfl hr))]
  | cyclicResLoan vis ℓ Α_c β₀ β f ts inner =>
      simp only [Value.endHardShrBorrows]
      rw [ih (sizeOf inner) (by subst hs; simp; omega) rfl
        (fun hr => h (.cyclicResLoan rfl rfl hr))]
  | var a inner =>
      simp only [Value.endHardShrBorrows]
      rw [ih (sizeOf inner) (by subst hs; simp; omega) rfl (fun hr => h (.var rfl rfl hr))]
  | tuple vs =>
      simp only [Value.endHardShrBorrows]
      rw [Values.endHardShrBorrows_eq_self (fun x hx => by
        obtain ⟨i, hi, hx'⟩ := List.getElem_of_mem hx
        have hlt := List.sizeOf_lt_of_mem hx
        exact ih (sizeOf x) (by subst hs; simp; omega) rfl
          (fun hr => h (.fieldTuple rfl (by rw [List.getElem?_eq_getElem hi, hx']) rfl hr)))]
  | mutBorrow ℓ α₀ α τ_p₀ τ_p inner =>
      simp only [Value.endHardShrBorrows]
      rw [ih (sizeOf inner) (by subst hs; simp; omega) rfl
        (fun hr => h (.derefMutBorrow rfl rfl hr))]
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner =>
      simp only [Value.endHardShrBorrows]
      rw [ih (sizeOf inner) (by subst hs; simp; omega) rfl
        (fun hr => h (.cyclicMutBorrow rfl rfl hr))]
  | virtualMutLoan α₀ α inner τ_f τs =>
      simp only [Value.endHardShrBorrows]
      rw [ih (sizeOf inner) (by subst hs; simp; omega) rfl
        (fun hr => h (.virtualMutLoan rfl rfl hr))]
  | fakeMutLoan α inner =>
      simp only [Value.endHardShrBorrows]
      rw [ih (sizeOf inner) (by subst hs; simp; omega) rfl
        (fun hr => h (.fakeMutLoan rfl rfl hr))]
  | shrLoan vis ℓ α inner =>
      simp only [Value.endHardShrBorrows]
      rw [ih (sizeOf inner) (by subst hs; simp; omega) rfl (fun hr => h (.shrLoan rfl rfl hr))]
  | box inner =>
      simp only [Value.endHardShrBorrows]
      rw [ih (sizeOf inner) (by subst hs; simp only [Value.box.sizeOf_spec]; omega) rfl
        (fun hr => h (.derefBox rfl rfl hr))]
  | adt T n? cons αs τs vs ηs =>
      simp only [Value.endHardShrBorrows]
      rw [Values.endHardShrBorrows_eq_self (fun x hx => by
        obtain ⟨i, hi, hx'⟩ := List.getElem_of_mem hx
        have hlt := List.sizeOf_lt_of_mem hx
        exact ih (sizeOf x) (by subst hs; simp; omega) rfl
          (fun hr => h (.fieldAdt rfl (by rw [List.getElem?_eq_getElem hi, hx']) rfl hr)))]
  | bot o τ =>
      cases o with
      | none => rfl
      | some inner =>
          simp only [Value.endHardShrBorrows]
          rw [ih (sizeOf inner) (by subst hs; simp; omega) rfl (fun hr => h (.bot rfl rfl hr))]
  | ifThenElse s b inner τ_i_0 τ =>
      simp only [Value.endHardShrBorrows]
      rw [ih (sizeOf inner) (by subst hs; simp; omega) rfl
        (fun hr => h (.ifThenElse rfl rfl hr))]

/-- A dead shared borrow has no shared borrow below it. -/
private theorem Read.deadShrBorrow_not_shrBorrow {β : Option Lifetime} {τ₀ τ : BC.Value}
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ₀' : BC.Value} {α : Option Lifetime}
    {τ' : BC.Value} (h : Read (.deadShrBorrow β τ₀ τ) S (.shrBorrow ℓ α₀ τ₀' α τ')) : False := by
  cases h with
  | base _ he => cases he
  | var hv _ _ => cases hv
  | derefBox hv _ _ => cases hv
  | derefMutBorrow hv _ _ => cases hv
  | cyclicMutBorrow hv _ _ => cases hv
  | virtualMutLoan hv _ _ => cases hv
  | fakeMutLoan hv _ _ => cases hv
  | bot hv _ _ => cases hv
  | shrLoan hv _ _ => cases hv
  | activatedResBorrow hv _ _ => cases hv
  | resLoan hv _ _ => cases hv
  | activatedResLoan hv _ _ => cases hv
  | ghost hv _ _ => cases hv
  | cyclicResLoan hv _ _ => cases hv
  | fieldTuple hv _ _ _ => cases hv
  | fieldAdt hv _ _ _ => cases hv
  | ifThenElse hv _ _ => cases hv

/-- A write below the root never produces a shared borrow. -/
private theorem Write.shrBorrow_target {old new : Value} {S : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
    (h : Write old S new (.shrBorrow ℓ α₀ τ₀ α τ)) : S = [] := by
  cases h with
  | base hP _ => exact hP
  | var _ _ hout _ => cases hout
  | derefBox _ _ hout _ => cases hout
  | derefMutBorrow _ _ hout _ => cases hout
  | cyclicMutBorrow _ _ hout _ => cases hout
  | virtualMutLoan _ _ hout _ => cases hout
  | fakeMutLoan _ _ hout _ => cases hout
  | bot _ _ hout _ => cases hout
  | shrLoan _ _ hout _ => cases hout
  | activatedResBorrow _ _ hout _ => cases hout
  | resLoan _ _ hout _ => cases hout
  | activatedResLoan _ _ hout _ => cases hout
  | ghost _ _ hout _ => cases hout
  | cyclicResLoan _ _ hout _ => cases hout
  | fieldTuple _ _ _ hout _ => cases hout
  | fieldAdt _ _ _ hout _ => cases hout
  | ifThenElse _ _ hout _ => cases hout

/-- The step from a shared borrow to the dead shared borrow ending it (ExtSubtype-SharedBorrow
    with its current lifetime dead). -/
private theorem shrBorrow_kill_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime}
    {τ : BC.Value} (hd : BC.LftDead Γ.ctx α)
    (hnf : Γ.NoForbidden (Value.shrBorrow ℓ α₀ τ₀ α τ).toBC) :
    BC.ExtSubtype D Δ.toBC Γ Α .regular (Value.deadShrBorrow none τ₀ τ).toBC
        (Value.shrBorrow ℓ α₀ τ₀ α τ).toBC ∧
      Γ.NoForbidden (Value.deadShrBorrow none τ₀ τ).toBC := by
  simp only [Value.toBC] at hnf ⊢
  rw [BC.ExtLftCtx.noForbidden_iff] at hnf
  have hτ : Γ.NoForbidden τ := by
    rw [BC.ExtLftCtx.noForbidden_iff]
    intro γ hγ
    exact hnf γ (by simp only [BC.Value.lifetimes, Finset.mem_union]; exact Or.inr hγ)
  have hα : Γ.NotForbidden α := by
    intro a ha
    subst ha
    exact hnf a (by simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
  refine ⟨.shrBorrow rfl rfl (.deadLe hd) ⟨(fun _ h => by cases h), hα⟩
    (.refl rfl rfl (BC.ExtLftCtx.noForbidden_seal hτ)), ?_⟩
  rw [BC.ExtLftCtx.noForbidden_iff]
  intro γ hγ
  simp only [BC.Value.lifetimes, Finset.mem_union] at hγ
  rcases hγ with hγ | hγ
  · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hγ
  · exact (BC.ExtLftCtx.noForbidden_iff.mp hτ) γ hγ

private theorem deadShrBorrow_hiddenOf {τ₀ τ : BC.Value} :
    (Value.deadShrBorrow none τ₀ τ).hiddenOf = 0 := by
  simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]

/-- **The leaf of ending a hard shared borrow**: a shared borrow whose current lifetime is dead
    keeps its positional typing when replaced by the dead shared borrow ending it. -/
theorem HasTypeY.shrBorrow_kill {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime} {τ_b : BC.Value}
    (hwf : (Value.shrBorrow ℓ α₀ τ₀ α τ_b).WeakWellFormed D Δ)
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value}
    (hΓ : Γ.exists = ∅) (hd : BC.LftDead Γ.ctx α)
    (h : HasTypeY D Δ Γ Α Y U (.shrBorrow ℓ α₀ τ₀ α τ_b) τ) :
    HasTypeY D Δ Γ Α Y U (.deadShrBorrow none τ₀ τ_b) τ := by
  generalize hv : Value.shrBorrow ℓ α₀ τ₀ α τ_b = v at h
  induction h with
  | @exact _ _ Yn _ _ _ htgt hY hnf =>
    subst hv htgt
    obtain ⟨hst, hnf'⟩ := shrBorrow_kill_step (D := D) (Δ := Δ) hd hnf
    have hY' : (Value.deadShrBorrow none τ₀ τ_b).hiddenOf -
        ((Value.deadShrBorrow none τ₀ τ_b).own : Multiset Lifetime) ≤ Yn := by
      rw [deadShrBorrow_hiddenOf, Multiset.zero_sub]
      exact Multiset.zero_le _
    exact .tail (Y₂ := 0) (U₁ := 0) (.exact rfl hY' hnf') (Chain.of_ext hst) (by simp)
      (by rw [add_zero]; exact Multiset.zero_le _) (Multiset.zero_le _) (by simp) hnf
  | tail _ hch hY hU hU₁ hcons hnf ih => exact .tail (ih hΓ hd hv) hch hY hU hU₁ hcons hnf
  | tuple hsrc =>
    subst hsrc
    cases hv
  | cons hsrc =>
    subst hsrc
    cases hv
  | mutBorrow hsrc =>
    subst hsrc
    cases hv
  | resLoan hsrc =>
    subst hsrc
    cases hv
  | shrLoanHidden hsrc =>
    subst hsrc
    cases hv
  | ghost hsrc =>
    subst hsrc
    cases hv
  | box hsrc =>
    subst hsrc
    cases hv
  | @bot Γn _ Yn Un _ _ _ _ _ _ htgt hY hc hch hxf hcompat hf hct hnf =>
    subst hv htgt
    have hb := HasTypeY.bot_write_back_grow_nf (S := 0) (Γ₀ := Γn.ctx)
      (K := Γn.consumed ∪ (Yn + Un + (Value.shrBorrow ℓ α₀ τ₀ α τ_b).hiddenOf).toFinset) hD
      (new := .deadShrBorrow none τ₀ τ_b)
      (fun h hnf => shrBorrow_kill_step (BC.Ctx.Le.lftDead h.2.1 hd) hnf)
      (fun _ _ => by rw [add_zero]; exact .deadShrBorrow rfl) hwf (.base rfl rfl)
      (.base rfl rfl) ?_
      (fun γ hγ => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_toFinset.mp hγ)))))
      hΓ (BC.Ctx.Le.refl _) Finset.subset_union_left
      (fun γ hγ => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
          (Or.inl (Multiset.mem_toFinset.mp hγ)))))))
      (fun γ hγ => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
          (Or.inr (Multiset.mem_toFinset.mp hγ)))))))
      hY hc hch hxf hcompat hf hct hnf
    · rw [add_zero] at hb
      exact hb
    · intro Q c R c' hrc hQR hwc
      obtain ⟨hQ, hR⟩ := List.append_eq_nil_iff.mp hQR
      subst hQ hR
      have hc₀ := hrc.det (.base rfl rfl)
      subst hc₀
      have hc₁ := hwc.det (.base rfl rfl)
      subst hc₁
      rw [deadShrBorrow_hiddenOf, add_zero]
      simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
  | ifThenElseTrue hsrc =>
    subst hsrc
    cases hv
  | ifThenElseFalse hsrc =>
    subst hsrc
    cases hv

/-- **Positional typing through the ending of hard shared borrows**: a weakly well-formed value
    whose shared borrows ended by `Value.endHardShrBorrows Ξ` have current lifetimes dead in `Γ`
    keeps its typing in `Γ` once they are ended. The shared borrows are ended one at a time
    (`HasType.write_back_grow_of_step_nf` at each, with leaf `HasTypeY.shrBorrow_kill`). -/
theorem HasType.endHardShrBorrows {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ Γ : BC.LftCtx} {Α : BC.LftSet} :
    ∀ {v : Value} {τ : BC.Value}, v.WeakWellFormed D Δ →
      (∀ {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime}
        {τ' : BC.Value}, Read v P (.shrBorrow ℓ α₀ τ₀ α τ') → ¬ BC.LftLive Ξ α₀ →
          BC.LftDead Γ α) →
      HasType D Δ Γ Α v τ → HasType D Δ Γ Α (v.endHardShrBorrows Ξ) τ := by
  intro v τ hwf hsb ht
  induction hn : v.hardShrCount Ξ using Nat.strong_induction_on generalizing v with
  | _ n ih =>
  by_cases hex : ∃ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ₀ : BC.Value)
      (α : Option Lifetime) (τ' : BC.Value),
      Read v P (.shrBorrow ℓ α₀ τ₀ α τ') ∧ ¬ BC.LftLive Ξ α₀
  · obtain ⟨P, ℓ, α₀, τ₀, α, τ', hr, hlive⟩ := hex
    obtain ⟨out, hw, hcount, heq⟩ := hr.write_endHardShrBorrows (Ξ := Ξ)
      (new := .deadShrBorrow none τ₀ τ')
      (by simp [Value.hardShrCount, hlive]) (by simp [Value.endHardShrBorrows, hlive])
    have hdα := hsb hr hlive
    have holdW := hwf.read hr
    have hnewW : (Value.deadShrBorrow none τ₀ τ').WeakWellFormed D Δ :=
      ⟨holdW.2.2, holdW.1, holdW.2.1⟩
    have houtW : out.WeakWellFormed D Δ :=
      Write.weakWellFormed hD hw hwf hnewW hr (by
        simp only [Value.toBC]
        exact .shrBorrow rfl rfl (BC.Compat.refl rfl))
    have hsb' : ∀ {Q : PathElems} {k : LoanId} {β₀ : Lifetime} {σ₀ : BC.Value}
        {β : Option Lifetime} {σ : BC.Value}, Read out Q (.shrBorrow k β₀ σ₀ β σ) →
          ¬ BC.LftLive Ξ β₀ → BC.LftDead Γ β := by
      intro Q k β₀ σ₀ β σ hq hl
      rcases hw.read_cases hq with ⟨-, hq'⟩ | ⟨S, -, hS⟩ | ⟨S, -, hS, old, -, hwo⟩
      · exact hsb hq' hl
      · exact (Read.deadShrBorrow_not_shrBorrow hS).elim
      · exact (hS (Write.shrBorrow_target hwo)).elim
    have htout : HasType D Δ Γ Α out τ :=
      HasType.write_back_grow_of_step_nf (S := 0) hD
        (fun hΓ' _ _ h => by
          rw [add_zero]
          exact HasTypeY.shrBorrow_kill hD holdW hΓ'.1 (BC.Ctx.Le.lftDead hΓ'.2.1 hdα) h)
        (fun hΓ' hnf => shrBorrow_kill_step (BC.Ctx.Le.lftDead hΓ'.2.1 hdα) hnf)
        (fun _ _ => by rw [add_zero]; exact .deadShrBorrow rfl)
        hwf ht hr hw
        (fun {Q c R c'} hrc hQR hwc => by
          rw [add_zero]
          rw [← hQR] at hr
          obtain ⟨mid, hm, hi⟩ := hr.split
          have he := hm.det hrc
          subst he
          exact hwc.hiddenOf_congr hi (by simp [Value.hiddenAdt]) (by simp [Value.retained]))
    rw [← heq]
    exact ih _ (hn ▸ hcount) houtW hsb' htout rfl
  · push Not at hex
    rw [Value.endHardShrBorrows_eq_self (fun hr => hex _ _ _ _ _ _ hr)]
    exact ht

end BorrowCheck.LLBCA

end
