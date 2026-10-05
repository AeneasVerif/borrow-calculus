module

public import BorrowCheck.LLBCA.Proofs.Sim.Core.Helpers
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.BorrowDep

@[expose] public section

namespace BorrowCheck.LLBCA.Call

def rootPath (ρ : Nat → Nat) (π : Path) : Path := ⟨ρ π.pos, π.projs⟩

private theorem loan_nonempty {v : Value} {ℓ : LoanId}
    (h : v.loanId = some ℓ) : v.loans ≠ [] := by
  rcases Value.loanId_eq_some_iff.mp h with
    ⟨vis, α₀, α, τ, τs, rfl⟩ | ⟨vis, Α_c, α, τ, τs, rfl⟩ | ⟨vis, α, w, rfl⟩ |
    ⟨res, α₀, α, p, c, vis, β₀, β, f, ts, rfl⟩ | ⟨vis, Α_c, β₀, β, f, ts, c, rfl⟩
  · simp [Value.loans]
  · simp [Value.loans]
  · simp [Value.loans]
  · simp [Value.loans]
  · simp [Value.loans]

private theorem borrow_nonempty {v : Value} {ℓ : LoanId}
    (h : v.mutBorrowId = some ℓ) : v.loans ≠ [] := by
  rcases Value.mutBorrowId_eq_some_iff.mp h with
    ⟨α₀, α, τ, w, rfl⟩ | ⟨Α_c, α, τ_p, τ_c, w, rfl⟩ |
    ⟨res_b, α₀, α, p, ts, β₀, β, f, rfl⟩ | ⟨Α_c, β₀, β, f, p, ts, rfl⟩
  · simp [Value.loans]
  · simp [Value.loans]
  · simp [Value.loans]
  · simp [Value.loans]

private theorem retained_borrow_nonempty {v w : Value} {ℓ : LoanId}
    (h : v.toBorrowCurrent = some (ℓ, w)) : v.loans ≠ [] := by
  cases v with
  | mutBorrow => simp [Value.loans]
  | cyclicMutBorrow => simp [Value.loans]
  | resLoan | cyclicResLoan => simp [Value.loans]
  | _ => simp [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow] at h

/-- Root relocation preserves well-formedness when loan-bearing reads retain
    their paths and symbolic reads and conditional headers have source origins.
    Loan-free extra roots alone do not guarantee symbol agreement. -/
theorem wellFormed_relocate {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (ρ : Nat → Nat)
    (h : Env.WellFormedAndLive D Δ Γ Ω)
    (hw : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ Γ ∅)
    (hl : Env.AllValidLifetimes Γ Ω')
    (hfwd : ∀ {π v}, EnvRead Ω π v → EnvRead Ω' (rootPath ρ π) v)
    (hback : ∀ {π v}, v.loans ≠ [] → EnvRead Ω' π v →
      ∃ π₀, EnvRead Ω π₀ v ∧ rootPath ρ π₀ = π)
    (hsymbol : ∀ {π s vis lit}, EnvRead Ω' π (.lit (some (s, vis)) lit) →
      ∃ π₀, EnvRead Ω π₀ (.lit (some (s, vis)) lit))
    (hconditional : ∀ {π s b v τ}, EnvRead Ω' π (.ifThenElse s b v τ) →
      ∃ π₀ v₀ τ₀, EnvRead Ω π₀ (.ifThenElse s b v₀ τ₀)) :
    Env.WellFormedAndLive D Δ Γ Ω' := by
  have hpairs : Ω'.ReservedPairs D Δ Γ := by
    apply h.toWellFormed.reservedPairs.relocate
    · intro π v ho hr
      have hn : v.loans ≠ [] := by
        rcases ho with hl | hb
        · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.mp hl
          exact loan_nonempty hℓ
        · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.mp hb
          exact borrow_nonempty hℓ
      obtain ⟨π₀, hr₀, he⟩ := hback hn hr
      exact ⟨π₀, hr₀⟩
    · intro π v ho hr
      exact ⟨rootPath ρ π, hfwd hr⟩
  refine
    { declsWf := h.declsWf
      tyVarsWf := h.tyVarsWf
      bindingsWf := hw
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := hpairs.rlToRb
      rbToRl := hpairs.rbToRl
      crlToCrb := hpairs.crlToCrb
      crbToCrl := hpairs.crbToCrl
      loanUnique := ?_
      borrowUnique := ?_
      sbToSl := ?_
      symbolicAgreement := ?_
      symbolicConditionalAgreement := ?_
      conditionalAgreement := ?_
      allLive := hl
      cyclicSetJustified := h.toWellFormed.cyclicSetJustified'.mapEnv (rootPath ρ)
        (fun _ _ => rfl) hfwd hfwd hfwd
        (fun hr => by
          obtain ⟨π₀, hr₀, he⟩ := hback (by simp [Value.loans]) hr
          exact ⟨π₀, he, hr₀⟩)
        (fun hr => by
          obtain ⟨π₀, hr₀, he⟩ := hback (by simp [Value.loans]) hr
          exact ⟨π₀, he, hr₀⟩)
      cyclicSetComplete := h.toWellFormed.cyclicSetComplete'.mapEnvRelUnique
        (fun π₀ π => rootPath ρ π₀ = π) h.loanUnique h.borrowUnique
        (fun e he => by subst he; rfl)
        (fun hr => by
          obtain ⟨π₀, hr₀, he⟩ := hback (by simp [Value.loans]) hr
          exact ⟨π₀, he, hr₀⟩)
        (fun hr => by
          obtain ⟨π₀, hr₀, he⟩ := hback (by simp [Value.loans]) hr
          exact ⟨π₀, he, hr₀⟩)
        (fun hr => by
          obtain ⟨π₀, hr₀, he⟩ := hback (by simp [Value.loans]) hr
          exact ⟨π₀, he, hr₀⟩)
        (fun hr => by
          obtain ⟨π₀, hr₀, he⟩ := hback (by simp [Value.loans]) hr
          exact ⟨π₀, he, hr₀⟩)
        (fun hr => by
          obtain ⟨π₀, hr₀, he⟩ := hback (by simp [Value.loans]) hr
          exact ⟨π₀, he, hr₀⟩) }
  · intro π vis ℓ α₀ α τ τs hr
    obtain ⟨π₀, hr₀, rfl⟩ := hback (by simp [Value.loans]) hr
    obtain ⟨π_b, β₀, β, τ_p, v, hb, hrel⟩ := h.mlToMb hr₀
    exact ⟨rootPath ρ π_b, β₀, β, τ_p, v, hfwd hb, hrel⟩
  · intro π ℓ α₀ α τ v hr
    obtain ⟨π₀, hr₀, rfl⟩ := hback (by simp [Value.loans]) hr
    obtain ⟨π_l, vis, β₀, β, τ_f, τs, hl, hrel⟩ := h.mbToMl hr₀
    exact ⟨rootPath ρ π_l, vis, β₀, β, τ_f, τs, hfwd hl, hrel⟩
  · intro π vis ℓ Α_c α τ τs hr
    obtain ⟨π₀, hr₀, rfl⟩ := hback (by simp [Value.loans]) hr
    obtain ⟨π_b, β, τ_p, τ_c, v, hb, ht⟩ := h.cmlToCmb hr₀
    exact ⟨rootPath ρ π_b, β, τ_p, τ_c, v, hfwd hb, ht⟩
  · intro π ℓ Α_c α τ_p τ_c v hr
    obtain ⟨π₀, hr₀, rfl⟩ := hback (by simp [Value.loans]) hr
    obtain ⟨π_l, vis, β, τ_f, τs, hl, ht⟩ := h.cmbToCml hr₀
    exact ⟨rootPath ρ π_l, vis, β, τ_f, τs, hfwd hl, ht⟩
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨π₀, hr₀, rfl⟩ := hback (loan_nonempty hid) hr
    obtain ⟨π₁, hr₁, rfl⟩ := hback (loan_nonempty hid') hr'
    exact congrArg (rootPath ρ) (h.loanUnique hr₀ hr₁ hid hid')
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨π₀, hr₀, rfl⟩ := hback (borrow_nonempty hid) hr
    obtain ⟨π₁, hr₁, rfl⟩ := hback (borrow_nonempty hid') hr'
    exact congrArg (rootPath ρ) (h.borrowUnique hr₀ hr₁ hid hid')
  · intro π ℓ α₀ τ₀ α τ hr
    obtain ⟨π₀, hr₀, rfl⟩ := hback (by simp [Value.loans]) hr
    obtain ⟨π_l, vis, β, v_l, hloan, hle, hsub⟩ := h.sbToSl hr₀
    exact ⟨rootPath ρ π_l, vis, β, v_l, hfwd hloan, hle, hsub⟩
  · intro π π' s vis vis' lit lit' hr hr'
    obtain ⟨π₀, hr₀⟩ := hsymbol hr
    obtain ⟨π₁, hr₁⟩ := hsymbol hr'
    exact h.symbolicAgreement hr₀ hr₁
  · intro π π' s lit vis b v τ hr hr'
    obtain ⟨π₀, hr₀⟩ := hsymbol hr
    obtain ⟨π₁, v₁, τ₁, hr₁⟩ := hconditional hr'
    exact h.symbolicConditionalAgreement hr₀ hr₁
  · intro π π' s b b' v v' τ τ' hr hr'
    obtain ⟨π₀, v₀, τ₀, hr₀⟩ := hconditional hr
    obtain ⟨π₁, v₁, τ₁, hr₁⟩ := hconditional hr'
    exact h.conditionalAgreement hr₀ hr₁

theorem closedCycles_relocate {Ω Ω' : Env} (ρ : Nat → Nat)
    (h : Ω.ClosedCycles)
    (hfwd : ∀ {π v}, EnvRead Ω π v → EnvRead Ω' (rootPath ρ π) v)
    (hback : ∀ {π v}, v.loans ≠ [] → EnvRead Ω' π v →
      ∃ π₀, EnvRead Ω π₀ v ∧ rootPath ρ π₀ = π) :
    Ω'.ClosedCycles := by
  constructor
  · intro π vis ℓ Α_c α τ τs hr
    obtain ⟨π₀, hr₀, rfl⟩ := hback (by simp [Value.loans]) hr
    obtain ⟨π_b, β, τ_p, τ_c, v, hb, hp⟩ := h.1 hr₀
    refine ⟨rootPath ρ π_b, β, τ_p, τ_c, v, hfwd hb, ?_⟩
    exact ⟨congrArg ρ hp.1, hp.2⟩
  · intro π ℓ Α_c β₀ β f p ts hr
    obtain ⟨π₀, hr₀, rfl⟩ := hback (by simp [Value.loans]) hr
    obtain ⟨π_l, vis, β_l, f_l, ts_l, v, hl, hp⟩ := h.2 hr₀
    refine ⟨rootPath ρ π_l, vis, β_l, f_l, ts_l, v, hfwd hl, ?_⟩
    exact ⟨congrArg ρ hp.1, hp.2⟩

theorem acyclic_relocate {Ω Ω' : Env} (ρ : Nat → Nat)
    (h : Ω.BorrowDepAcyclic)
    (hback : ∀ {π v}, v.loans ≠ [] → EnvRead Ω' π v →
      ∃ π₀, EnvRead Ω π₀ v ∧ rootPath ρ π₀ = π) :
    Ω'.BorrowDepAcyclic := by
  apply h.of_direct_origin
  intro ℓ ℓ' n hd
  cases hd with
  | borrow hr hb hi ht hn =>
      obtain ⟨π₀, hr₀, heq⟩ := hback (retained_borrow_nonempty hb) hr
      exact .single (.borrow hr₀ hb hi ht hn)
  | loan hr hb hi ht hn =>
      obtain ⟨π₀, hr₀, heq⟩ := hback (retained_borrow_nonempty hb) hr
      exact .single (.loan hr₀ hb hi ht hn)

end BorrowCheck.LLBCA.Call

end
