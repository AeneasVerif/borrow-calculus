module

public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.LLBCA.Path

@[expose] public section

/-! # The give-back steps of the End phase (proof layer)

`DirectReorgEnd.GiveBack`, moved from `TrackedUncrossableEnd.lean` (round 44) so that the open
obligations of the P3D transports (`P3DResidue.lean`) can name it. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftDead)

/-- Proof-only (round 22): **the give-back steps of the End phase**, the `DirectReorgEnd` rules
    that move a borrowed value (into its loan, or into a new mutable borrow):
    ReorgEnd-MutableBorrow-Kill,
    ReorgEnd-VirtualMutableLoan, ReorgEnd-PinnedMutableBorrow-Kill, ReorgEnd-CyclicMutableBorrow,
    the reserved activations and the cyclic reserved returns. Each constructor has exactly the
    premises of the rule of the same name. P3 across them is the open part of the End-phase
    transport (`reports/bc3-w1-r22.md` part 2). -/
inductive DirectReorgEnd.GiveBack (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω Ω' : Env) : Prop where
  | mutBorrowKill : ∀ {π_b π_l π_src : Path} {vis_l : Bool} {ℓ : LoanId}
      {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
      {τ_p_0 τ_p τ_f : BC.Value} {τs : List BC.Value}
      {v_c v_f v_src : Value} {Ω₁ : Env}
      {Α_l : BC.LftSet} {P_src : Projs},
      EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
      EnvRead Ω π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
      Path.Disjoint π_b π_l →
      LftDead Γ (some α₀) →
      ((LftLive Γ α_l ∧ α'_l = some α_l) ∨
        (LftDead Γ (some α_l) ∧ α'_l = none)) →
      EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC) Ω₁ →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ Γ Α_l Ω.loanSet v_c (τ_f :: τs) v_f →
      EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) Ω' →
      DirectReorgEnd.GiveBack D Δ Γ Ω Ω'
  | virtualMutLoan : ∀ {π_l π_src : Path} {α₀ α : Lifetime}
      {α' : Option Lifetime} {v v_f v_src : Value}
      {τ_f : BC.Value} {τs : List BC.Value}
      {Α_l : BC.LftSet} {P_src : Projs},
      EnvRead Ω π_l (.virtualMutLoan α₀ α v τ_f τs) →
      LftDead Γ (some α₀) →
      ((LftLive Γ α ∧ α' = some α) ∨
        (LftDead Γ (some α) ∧ α' = none)) →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ Γ Α_l Ω.loanSet v (τ_f :: τs) v_f →
      EnvWrite Ω π_l (.fakeMutLoan α' v_f) Ω' →
      DirectReorgEnd.GiveBack D Δ Γ Ω Ω'
  | pinnedMutBorrowKill : ∀ {π_b π_l π_src : Path} {vis_l : Bool} {ℓ : LoanId}
      {α₀ α_l : Lifetime} {β : Option Lifetime} {α'_l : Option Lifetime}
      {τ_p_0 τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
      {v_c v_f v_src : Value} {Ω₁ : Env}
      {Α_l : BC.LftSet} {P_src : Projs},
      EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) →
      EnvRead Ω π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
      Path.Disjoint π_b π_l →
      LftDead Γ (some α₀) →
      ((LftLive Γ α_l ∧ α'_l = some α_l) ∨
        (LftDead Γ (some α_l) ∧ α'_l = none)) →
      EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) τ_c) Ω₁ →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ Γ Α_l Ω.loanSet v_c (τ_f :: τs) v_f →
      EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) Ω' →
      DirectReorgEnd.GiveBack D Δ Γ Ω Ω'
  | cyclicMutBorrow : ∀ {π_b π_l π_src : Path} {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α_l β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value}
      {v_c v_f v_src : Value} {Ω₁ : Env}
      {Α_l : BC.LftSet} {P_src : Projs},
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      EnvRead Ω π_l (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs) →
      Path.Disjoint π_b π_l →
      EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω₁ →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ Γ Α_l Ω.loanSet v_c (τ_f :: τs) v_f →
      EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α_l v_f else v_f) Ω' →
      DirectReorgEnd.GiveBack D Δ Γ Ω Ω'
  | resBorrowActivate : ∀ {π_l π_b π_src : Path} {res_l res_b vis vis' : Bool} {ℓ : LoanId}
      {α₀ α_b β₀ β'_l : Lifetime} {α_l β_b β_l : Option Lifetime}
      {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Value} {τ_s_l τ_s_b : List BC.Value}
      {v_c v_p v_b v'_b v_l v'_l v''_l v_src : Value} {Ω₁ : Env}
      {P_src : Projs} {Α_b : BC.LftSet},
      EnvRead Ω π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) →
      EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) →
      LftDead Γ (some α₀) → Path.Disjoint π_l π_b →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_b π_b →
      subtypedValSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α_b) Ω.loanSet
        v_c (τ_p_b :: τ_s_b) v_p →
      v_b = .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p →
      v'_b = (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b v_b
        else v_b) →
      β'_l = β_l.getD β₀ →
      vis' = (vis && β_l.isSome) →
      v_l = .mutLoan vis' ℓ β₀ β'_l τ_f_l τ_s_l →
      v'_l = (if vis && β_l.isNone then .fakeMutLoan none v_l else v_l) →
      v''_l = (if res_l then
        .activatedResLoan α_l τ_p_l v_c.toBC β_l
          (latestFuture τ_f_l τ_s_l) v'_l else v'_l) →
      EnvWrite Ω π_l v''_l Ω₁ →
      EnvWrite Ω₁ π_b v'_b Ω' →
      DirectReorgEnd.GiveBack D Δ Γ Ω Ω'
  | resBorrowCyclic : ∀ {π_l : Path} {Pi_b : PathElems} {res_l res_b vis vis' : Bool} {ℓ : LoanId}
      {Α_c : BC.LftSet}
      {α₀ α_b β₀ β'_l : Lifetime} {α_l β_b β_l : Option Lifetime}
      {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Value} {τ_s_l τ_s_b : List BC.Value}
      {v_c v'_c v_b v'_b v_l v'_l v''_l : Value},
      EnvRead Ω π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) →
      Read v_c Pi_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) →
      LftDead Γ (some α₀) →
      v_b = .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b →
      v'_b = (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b v_b
        else v_b) →
      Write v_c Pi_b v'_b v'_c →
      β'_l = β_l.getD β₀ →
      vis' = (vis && β_l.isSome) →
      v_l = .cyclicResLoan vis' ℓ Α_c β₀ β'_l τ_f_l τ_s_l v'_c →
      v'_l = (if vis && β_l.isNone then .fakeMutLoan none v_l else v_l) →
      v''_l = (if res_l then
        .activatedResLoan α_l τ_p_l v'_c.toBC β_l
          (latestFuture τ_f_l τ_s_l) v'_l else v'_l) →
      EnvWrite Ω π_l v''_l Ω' →
      DirectReorgEnd.GiveBack D Δ Γ Ω Ω'
  | cyclicResBorrow : ∀ {π_l π_b π_src : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β : Lifetime} {β_b : Option Lifetime} {τ_f τ_b_0 τ_b τ_p : BC.Value}
      {τs τs' : List BC.Value} {v_c v_p v_src : Value} {Ω₁ : Env}
      {P_src : Projs} {Α_b : BC.LftSet},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) →
      EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') →
      Path.Disjoint π_l π_b →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_b π_b →
      subtypedValSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α_b) Ω.loanSet
        v_c (τ_p :: τs') v_p →
      EnvWrite Ω π_l (.mutLoan vis ℓ β₀ β τ_f τs) Ω₁ →
      EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) Ω' →
      DirectReorgEnd.GiveBack D Δ Γ Ω Ω'
  | cyclicResBorrowMutReturn : ∀ {π_l π_src : Path} {Pi_b : PathElems}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β_l : Lifetime} {β_b β'_l : Option Lifetime}
      {τ_f τ_b_0 τ_b τ_p : BC.Value} {τs τs' : List BC.Value}
      {v_c v'_c v_p v_f v'_f v_src : Value} {P_src : Projs} {Α_l : BC.LftSet},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c) →
      Read v_c Pi_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') →
      LftDead Γ (some β₀) →
      Write v_c Pi_b (.deadMutBorrow none τ_b_0 τ_b τ_p (latestFuture τ_p τs')) v'_c →
      subtypedValSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α_c) Ω.loanSet
        v'_c (τ_p :: τs') v_p →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ Γ Α_l Ω.loanSet v_p (τ_f :: τs) v_f →
      β'_l = Γ.endLft (some β_l) →
      v'_f = (if vis then .fakeMutLoan β'_l v_f else v_f) →
      EnvWrite Ω π_l v'_f Ω' →
      DirectReorgEnd.GiveBack D Δ Γ Ω Ω'


end BorrowCheck.LLBCA

end
