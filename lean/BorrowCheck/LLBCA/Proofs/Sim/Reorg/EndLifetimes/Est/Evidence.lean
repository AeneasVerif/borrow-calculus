module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.VarFrozenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.KillStepBound
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.Ncd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.EstBelow
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.SubtypeDescent
public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Typing.EndableGate
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorClosed

public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Pending
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.Cleanup
public import BorrowCheck.BC.Proofs.EndableInv
public import BorrowCheck.LLBCA.Proofs.WfCtxP3
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenCtx
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetReach
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins
import all BorrowCheck.LLBCA.Proofs.ProtWP2

@[expose] public section

namespace BorrowCheck.LLBCA

open private ReturnObservation ReturnObservation.At Value.returnObservations
  ReturnObservation.mem_head Value.returnObservations_read Read.returnObservations
  Write.returnObservation_head SubtypeSteps.returnObservations EnvWrite.returnObservation_origin
  ReturnObservation.symbolic_at ReturnObservation.conditional_at
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins

open scoped Classical

/-- `pinned_links` back from `Env.hctx Γ Ω`, when `Ω'` has the same hidden context as `Ω`. -/
theorem Env.PinnedLinksAt.toPinnedLinks_of_hidden {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.PinnedLinksAt D Δ (Env.hctx Γ Ω) Ω')
    (hh : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.PinnedLinks D Δ Γ Ω' := by
  apply Env.PinnedLinksAt.toPinnedLinks_hctx
  rw [id hh]
  exact h

/-- Below a dead lifetime, every member of the filter is dead. -/
theorem filterLe_dead_of_dead {Γ : BC.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    (hd : BC.LftDead Γ μ) : ∀ β ∈ BC.LftSet.filterLe Γ μ Α, BC.LftDead Γ β :=
  fun _ hβ => hd.leDead (BC.LftSet.le_of_mem_filterLe hβ)

theorem Values.hardCount_pos
    {Ξ : BC.LftCtx} {vs : List Value}
    (hpos : 0 < Values.hardCountIn Ξ vs) :
    ∃ i, ∃ hi : i < vs.length, 0 < vs[i].hardCountIn Ξ := by
  induction vs with
  | nil => simp [Values.hardCountIn] at hpos
  | cons head tail ih =>
      simp only [Values.hardCountIn] at hpos
      by_cases hhead : 0 < head.hardCountIn Ξ
      · exact ⟨0, by simp, by simpa using hhead⟩
      · have htail : 0 < Values.hardCountIn Ξ tail := by omega
        obtain ⟨i, hi, hcomponent⟩ := ih htail
        exact ⟨i + 1, by simpa using hi, by
          simpa only [List.getElem_cons_succ] using hcomponent⟩

@[simp] theorem Env.hardCount_eq_zero
    {Ξ : BC.LftCtx} {Ω : Env} :
    Ω.hardCountIn Ξ = 0 ↔ Ω.AllNoHard Ξ := by
  unfold Env.hardCountIn Env.AllNoHard
  generalize Ω.bindings = bl
  induction bl with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons,
        Nat.add_eq_zero_iff, List.mem_cons]
      rw [Value.hardCountIn_eq_zero_iff_noHard]
      constructor
      · rintro ⟨hp, hps⟩ q (rfl | hq)
        · exact hp
        · exact (ih.mp hps) q hq
      · intro hall
        exact ⟨hall p (Or.inl rfl),
          ih.mpr (fun q hq => hall q (Or.inr hq))⟩

inductive Value.HardHead
    (Ξ : BC.LftCtx) (target : Value) : Prop where
  | resLoan :
      target = .resLoan res ℓ α₀ α p current vis β₀ β f ts →
      ¬ (BC.LftLive Ξ α₀ ∧ BC.LftLive Ξ β₀ ∧ BC.LftValid Ξ β) → HardHead Ξ target
  | resBorrow :
      target = .resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f →
      ¬ (BC.LftLive Ξ α₀ ∧ BC.LftLive Ξ α ∧ BC.LftLive Ξ β₀) → HardHead Ξ target
  | cyclicResLoan :
      target = .cyclicResLoan vis ℓ Α_c β₀ β f ts current →
      ¬ (BC.LftLive Ξ β₀ ∧ BC.LftLive Ξ β) → HardHead Ξ target
  | cyclicResBorrow :
      target = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts →
      ¬ BC.LftLive Ξ β₀ → HardHead Ξ target
  | mutLoanFixed :
      target = .mutLoan vis ℓ α₀ α τ_f τs →
      (¬ BC.LftLive Ξ α₀) → HardHead Ξ target
  | mutLoanCurrent :
      target = .mutLoan vis ℓ α₀ α τ_f τs →
      (¬ BC.LftLive Ξ α) → HardHead Ξ target
  | mutBorrow :
      target = .mutBorrow ℓ α₀ α τ_p_0 τ_p v →
      (¬ BC.LftLive Ξ α₀) → HardHead Ξ target
  | pinnedMutBorrow :
      target = .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v →
      (¬ BC.LftLive Ξ α₀) → HardHead Ξ target
  | virtualMutLoanFixed :
      target = .virtualMutLoan α₀ α v τ_f τs →
      (¬ BC.LftLive Ξ α₀) → HardHead Ξ target
  | virtualMutLoanCurrent :
      target = .virtualMutLoan α₀ α v τ_f τs →
      (¬ BC.LftLive Ξ α) → HardHead Ξ target
  | shrBorrow :
      target = .shrBorrow ℓ α₀ τ₀ α τ →
      (¬ BC.LftLive Ξ α₀) → HardHead Ξ target
  /-- A cyclic mutable loan carries no initial lifetime, so the only pending
      obligation it can hold is its own current lifetime. -/
  | cyclicMutLoan :
      target = .cyclicMutLoan vis ℓ Α_c α τ_f τs →
      (¬ BC.LftValid Ξ α) → HardHead Ξ target

def Value.HardHead.InnerNoHard
    (Ξ : BC.LftCtx) : Value → Prop
  | .mutBorrow _ _ _ _ _ v => v.NoHardPendingIn Ξ
  | .pinnedMutBorrow _ _ _ _ _ _ v => v.NoHardPendingIn Ξ
  | .virtualMutLoan _ _ v _ _ => v.NoHardPendingIn Ξ
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .cyclicResLoan _ _ _ _ _ _ _ v => v.NoHardPendingIn Ξ
  | _ => True

theorem Value.hardCount_pos_ready_read
    {Ξ : BC.LftCtx} :
    ∀ {v : Value}, 0 < v.hardCountIn Ξ →
      ∃ Q r, Read v Q r ∧ r.HardHead Ξ ∧
        Value.HardHead.InnerNoHard Ξ r := by
  intro v hpos
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | ifThenElse s b current τ_i_0 τ =>
        have hc : 0 < current.hardCountIn Ξ := by
          simpa only [Value.hardCountIn, Value.endingLifetimes] using hpos
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf current) (by
            simp only [Value.ifThenElse.sizeOf_spec] at hsize
            omega) hc rfl
        exact ⟨.ifThenElse :: Q, r, .ifThenElse rfl rfl hr, hh, hf⟩
    | resLoan res ℓ α₀ α p current vis β₀ β f ts =>
        by_cases hc : 0 < current.hardCountIn Ξ
        · obtain ⟨Q, r, hr, hh, hf⟩ := ih (sizeOf current) (by simp at hsize ⊢; omega) hc rfl
          exact ⟨.loan :: Q, r, .resLoan rfl rfl hr, hh, hf⟩
        · have hz := Nat.eq_zero_of_not_pos hc
          refine ⟨[], _, .base rfl rfl, .resLoan rfl ?_,
            Value.hardCountIn_eq_zero_iff_noHard.mp hz⟩
          rintro ⟨ha, hb, hb'⟩
          rw [Value.hardCountIn_eq] at hpos
          exact hc (by simpa [ha, hb, hb'] using hpos)
    | cyclicResLoan vis ℓ Α_c β₀ β f ts current =>
        by_cases hc : 0 < current.hardCountIn Ξ
        · obtain ⟨Q, r, hr, hh, hf⟩ := ih (sizeOf current) (by simp at hsize ⊢; omega) hc rfl
          exact ⟨.loan :: Q, r, .cyclicResLoan rfl rfl hr, hh, hf⟩
        · have hz := Nat.eq_zero_of_not_pos hc
          refine ⟨[], _, .base rfl rfl, .cyclicResLoan rfl ?_,
            Value.hardCountIn_eq_zero_iff_noHard.mp hz⟩
          rintro ⟨hb, hb'⟩
          simp [Value.hardCountIn, Value.endingLifetimes, hb, hb'] at hpos
          exact hc (by simpa [Value.hardCountIn] using hpos)
    | resBorrow =>
        refine ⟨[], _, .base rfl rfl, .resBorrow rfl ?_, trivial⟩
        rintro ⟨ha, ha', hb⟩
        simp [Value.hardCountIn, Value.endingLifetimes, ha, ha', hb] at hpos
    | cyclicResBorrow =>
        refine ⟨[], _, .base rfl rfl, .cyclicResBorrow rfl ?_, trivial⟩
        intro hb
        simp [Value.hardCountIn, Value.endingLifetimes, hb] at hpos
    | activatedResLoan α p c β f current =>
        have hc : 0 < current.hardCountIn Ξ := hpos
        obtain ⟨Q, r, hr, hh, hf⟩ := ih (sizeOf current) (by simp at hsize ⊢; omega) hc rfl
        exact ⟨.loan :: Q, r, .activatedResLoan rfl rfl hr, hh, hf⟩
    | activatedResBorrow α p β f current =>
        have hc : 0 < current.hardCountIn Ξ := hpos
        obtain ⟨Q, r, hr, hh, hf⟩ := ih (sizeOf current) (by simp at hsize ⊢; omega) hc rfl
        exact ⟨.loan :: Q, r, .activatedResBorrow rfl rfl hr, hh, hf⟩
    | lit =>
        simp at hpos
    | fnPtr =>
        simp [Value.hardCountIn, Value.endingLifetimes] at hpos
    | var name inner =>
        simp only [Value.hardCountIn_var] at hpos
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf inner) (by
            simp only [Value.var.sizeOf_spec] at hsize
            omega) hpos rfl
        exact ⟨.var :: Q, r, .var rfl rfl hr, hh, hf⟩
    | tuple vs =>
        simp only [Value.hardCountIn_tuple] at hpos
        obtain ⟨i, hi, hcomponent⟩ :=
          Values.hardCount_pos hpos
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) hcomponent rfl
        exact ⟨.field i :: Q, r,
          .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr,
          hh, hf⟩
    | mutLoan vis ℓ α₀ α τ_f τs =>
        simp only [Value.hardCountIn_mutLoan] at hpos
        by_cases! hα₀ : ¬ BC.LftLive Ξ α₀
        · exact ⟨[], _, .base rfl rfl,
            .mutLoanFixed rfl hα₀, trivial⟩
        · have hα : ¬ BC.LftLive Ξ α := by
            by_contra hα
            simp [hα₀, hα] at hpos
          exact ⟨[], _, .base rfl rfl,
            .mutLoanCurrent rfl hα, trivial⟩
    | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
        simp only [Value.hardCountIn_mutBorrow] at hpos
        by_cases hw : 0 < w.hardCountIn Ξ
        · obtain ⟨Q, r, hr, hh, hf⟩ :=
            ih (sizeOf w) (by
              simp at hsize ⊢
              omega) hw rfl
          exact ⟨.deref :: Q, r,
            .derefMutBorrow rfl rfl hr, hh, hf⟩
        · have hw0 : w.hardCountIn Ξ = 0 :=
            Nat.eq_zero_of_not_pos hw
          have hα₀ : ¬ BC.LftLive Ξ α₀ := by
            by_contra hα₀
            simp [hα₀, hw0] at hpos
          exact ⟨[], _, .base rfl rfl,
            .mutBorrow rfl hα₀,
            Value.hardCountIn_eq_zero_iff_noHard.mp hw0⟩
    | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c w =>
        simp only [Value.hardCountIn_pinnedMutBorrow] at hpos
        by_cases hw : 0 < w.hardCountIn Ξ
        · obtain ⟨Q, r, hr, hh, hf⟩ :=
            ih (sizeOf w) (by
              simp at hsize ⊢
              omega) hw rfl
          exact ⟨.deref :: Q, r,
            .pinnedMutBorrow rfl rfl hr, hh, hf⟩
        · have hw0 : w.hardCountIn Ξ = 0 :=
            Nat.eq_zero_of_not_pos hw
          have hα₀ : ¬ BC.LftLive Ξ α₀ := by
            by_contra hα₀
            simp [hα₀, hw0] at hpos
          exact ⟨[], _, .base rfl rfl,
            .pinnedMutBorrow rfl hα₀,
            Value.hardCountIn_eq_zero_iff_noHard.mp hw0⟩
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner =>
        cases inner with
        | none =>
            simp at hpos
        | some w =>
            obtain ⟨Q, r, hr, hh, hf⟩ :=
              ih (sizeOf w) (by
                simp at hsize ⊢
                omega) (by simpa only [Value.hardCountIn_deadMutBorrow_some] using hpos) rfl
            exact ⟨.bot :: Q, r,
              .deadMutBorrow rfl rfl hr, hh, hf⟩
    | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
        have hα : ¬ BC.LftValid Ξ α := by
          by_contra hα
          simp only [Value.hardCountIn_cyclicMutLoan, hα, not_true_eq_false, ↓reduceIte,
            Nat.lt_irrefl] at hpos
        exact ⟨[], _, .base rfl rfl,
          .cyclicMutLoan rfl hα, trivial⟩
    | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf w) (by
            simp at hsize ⊢
            omega) (by simpa only [Value.hardCountIn_cyclicMutBorrow] using hpos) rfl
        exact ⟨.cycle :: Q, r,
          .cyclicMutBorrow rfl rfl hr, hh, hf⟩
    | virtualMutLoan α₀ α w τ_f τs =>
        simp only [Value.hardCountIn_virtualMutLoan] at hpos
        by_cases hw : 0 < w.hardCountIn Ξ
        · obtain ⟨Q, r, hr, hh, hf⟩ :=
            ih (sizeOf w) (by
              simp at hsize ⊢
              omega) hw rfl
          exact ⟨.loan :: Q, r,
            .virtualMutLoan rfl rfl hr, hh, hf⟩
        · have hw0 : w.hardCountIn Ξ = 0 :=
            Nat.eq_zero_of_not_pos hw
          by_cases! hα₀ : ¬ BC.LftLive Ξ α₀
          · exact ⟨[], _, .base rfl rfl,
              .virtualMutLoanFixed rfl hα₀,
              Value.hardCountIn_eq_zero_iff_noHard.mp hw0⟩
          · have hα : ¬ BC.LftLive Ξ α := by
              by_contra hα
              simp [hα₀, hα, hw0] at hpos
            exact ⟨[], _, .base rfl rfl,
              .virtualMutLoanCurrent rfl hα,
              Value.hardCountIn_eq_zero_iff_noHard.mp hw0⟩
    | fakeMutLoan α w =>
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf w) (by
            simp at hsize ⊢
            omega) (by simpa only [Value.hardCountIn_fakeMutLoan] using hpos) rfl
        exact ⟨.loan :: Q, r,
          .fakeMutLoan rfl rfl hr, hh, hf⟩
    | shrLoan vis ℓ α w =>
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf w) (by
            simp at hsize ⊢
            omega) (by simpa only [Value.hardCountIn_shrLoan] using hpos) rfl
        exact ⟨.loan :: Q, r,
          .shrLoan rfl rfl hr, hh, hf⟩
    | shrBorrow ℓ α₀ τ₀ α τ =>
        have hα₀ : ¬ BC.LftLive Ξ α₀ := by
          by_contra hα₀
          simp [hα₀] at hpos
        exact ⟨[], _, .base rfl rfl,
          .shrBorrow rfl hα₀, trivial⟩
    | deadShrBorrow α τ₀ τ inner =>
        cases inner with
        | none =>
            simp at hpos
        | some w =>
            obtain ⟨Q, r, hr, hh, hf⟩ :=
              ih (sizeOf w) (by
                simp at hsize ⊢
                omega) (by simpa only [Value.hardCountIn_deadShrBorrow_some] using hpos) rfl
            exact ⟨.bot :: Q, r,
              .deadShrBorrow rfl rfl hr, hh, hf⟩
    | box w =>
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf w) (by
            simp at hsize ⊢
            omega) (by simpa only [Value.hardCountIn_box] using hpos) rfl
        exact ⟨.deref :: Q, r,
          .derefBox rfl rfl hr, hh, hf⟩
    | bot inner τ =>
        cases inner with
        | none =>
            simp at hpos
        | some w =>
            obtain ⟨Q, r, hr, hh, hf⟩ :=
              ih (sizeOf w) (by
                simp at hsize ⊢
                omega) (by simpa only [Value.hardCountIn_bot_some] using hpos) rfl
            exact ⟨.bot :: Q, r,
              .bot rfl rfl hr, hh, hf⟩
    | adt T n? cons αs τs vs =>
        simp only [Value.hardCountIn_adt] at hpos
        obtain ⟨i, hi, hcomponent⟩ :=
          Values.hardCount_pos hpos
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf vs[i]) (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp at hsize
            omega) hcomponent rfl
        exact ⟨.field i :: Q, r,
          .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr,
          hh, hf⟩

theorem Env.hardCount_pos_ready_read
    {Ξ : BC.LftCtx} {Ω : Env}
    (hpos : 0 < Ω.hardCountIn Ξ) :
    ∃ π r, EnvRead Ω π r ∧ r.HardHead Ξ ∧
      Value.HardHead.InnerNoHard Ξ r := by
  cases Ω with
  | mk elems =>
      unfold Env.hardCountIn at hpos
      induction elems with
      | nil =>
          simp at hpos
      | cons e rest ih =>
          cases e with
          | frame =>
              obtain ⟨π, r, hr, hh, hf⟩ := ih (by simpa using hpos)
              refine ⟨π, r, ?_, hh, hf⟩
              cases hr with
              | base hlook hread =>
                  exact EnvRead.base (by simpa using hlook) hread
          | binding b v =>
              simp only [Env.bindings_cons_binding, List.map_cons,
                List.sum_cons] at hpos
              by_cases hp : 0 < v.hardCountIn Ξ
              · obtain ⟨Q, r, hr, hh, hf⟩ :=
                  Value.hardCount_pos_ready_read hp
                exact ⟨⟨0, Q⟩, r,
                  EnvRead.base (by simp [Env.lookup]) hr, hh, hf⟩
              · have hp0 : v.hardCountIn Ξ = 0 :=
                  Nat.eq_zero_of_not_pos hp
                simp [hp0] at hpos
                obtain ⟨π, r, hr, hh, hf⟩ := ih hpos
                exact ⟨⟨π.pos + 1, π.projs⟩, r, by
                  cases hr with
                  | base hlook hread =>
                      exact EnvRead.base (by
                        simpa [Env.lookup] using hlook) hread,
                  hh, hf⟩

theorem Env.ReorgInvariant.pending_mutLoan_borrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α τ_f τs))
    (hpending :
      (¬ BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀) ∨
      (¬ BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α)) :
    ∃ (π_b : Path) (β : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      (EnvRead Ω π_b (.mutBorrow ℓ α₀ β τ_p_0 τ_p v) ∨
        ∃ τ_c, EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v)) ∧
      ¬ BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀ := by
  obtain ⟨π_b, β₀, β, τ_p_0, τ_p, v, hborrow, hrelated⟩ :=
    hinv.wellFormed.mlToMbH hloan
  have hfixed : β₀ = α₀ := hrelated.1.symm
  subst β₀
  have hα₀ : ¬ BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀ := by
    rcases hpending with hα₀ | hα
    · exact hα₀
    · intro hα₀Live
      have hle :=
        (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf).1
      have hαLive : BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α :=
        hle.live hα₀Live
      exact hα hαLive
  exact ⟨π_b, β, τ_p_0, τ_p, v, hborrow, hα₀⟩

noncomputable def Env.hardMutBorrowSetFor
    (Ξ : BC.LftCtx) (Ω : Env) : Finset LoanId := by
  classical
  exact Ω.loanSet.filter fun ℓ =>
    ∃ π α₀ α τ_p_0 τ_p v,
      (EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∨
        ∃ τ_c, EnvRead Ω π (.pinnedMutBorrow ℓ α₀ α τ_p_0 τ_p τ_c v)) ∧
      ¬ BC.LftLive Ξ α₀

@[simp] theorem Env.mem_hardMutBorrowSetFor
    {Ξ : BC.LftCtx} {Ω : Env} {ℓ : LoanId} :
    ℓ ∈ Ω.hardMutBorrowSetFor Ξ ↔
      ∃ π α₀ α τ_p_0 τ_p v,
        (EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∨
          ∃ τ_c, EnvRead Ω π (.pinnedMutBorrow ℓ α₀ α τ_p_0 τ_p τ_c v)) ∧
        ¬ BC.LftLive Ξ α₀ := by
  classical
  constructor
  · intro h
    rw [Env.hardMutBorrowSetFor] at h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨π, α₀, α, τ_p_0, τ_p, v, hread, hα₀⟩
    rw [Env.hardMutBorrowSetFor]
    apply Finset.mem_filter.mpr
    refine ⟨?_, ⟨π, α₀, α, τ_p_0, τ_p, v, hread, hα₀⟩⟩
    rcases hread with hread | ⟨τ_c, hread⟩
    · exact hread.loanSet_subset (by simp [Value.loanSet, Value.loans])
    · exact hread.loanSet_subset (by simp [Value.loanSet, Value.loans])

/-- The arguments of an instantiation of `T_d`: its lifetime arguments are not dead
    in the killed context, its forget-selected type arguments are endable there,
    and all of them are valid and well formed. -/
def InstArgs
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime)
    (T_d : BC.TypeDecl) (αs : List (Option Lifetime)) (τs : List BC.Ty) : Prop :=
  T_d.lifetimes.length = αs.length ∧ T_d.typeVars.length = τs.length ∧
    (∀ i (hi : i < αs.length), ¬ BC.LftDead (Γ.kill Alpha) αs[i]) ∧
    (∀ j (hj : j < τs.length), T_d.varIsForget j = true →
      τs[j].Endable D Δ.toBC (Γ.kill Alpha)) ∧
    (∀ α ∈ αs, BC.LftValid Γv α) ∧ BC.Tys.ValidLifetimes Γv τs ∧
    (∀ v ∈ τs, v.WellFormed D Δ.toBC)

/-- `σ(f)` for a type `f` forgettable in the declaration context of `T_d`, under an
    instantiation `σ` satisfying `InstArgs`: the proof-level form of LLBCα's
    `InstForgettable`, with the validity of `f` and of the arguments. -/
def BCValueInstForgettable
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime)
    (τ : BC.Ty) : Prop :=
  ∃ (T : String) (T_d : BC.TypeDecl) (hc : T_d.Consistent)
    (αs : List (Option Lifetime)) (τs : List BC.Ty)
    (Α_d : BC.LftSet) (inside : Bool) (f : BC.Ty),
    D.HasTypeDecl T T_d ∧ InstArgs D Δ Γ Γv Alpha T_d αs τs ∧
    BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α_d inside f ∧
    f.WellFormed D T_d.tyVarCtx ∧ f.ValidLifetimes (T_d.lftCtx hc) ∧
    f.noEmptyLifetime ∧
    τ = f.substDecl T_d (αs.map BC.LftVar.ofOpt) τs

def BCValueEndableSource
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime)
    (τ : BC.Ty) : Prop :=
  (∃ (Α : BC.LftSet) (τ' : BC.Ty),
    BC.Subtype D Δ.toBC (Γ.kill Alpha) Α τ τ' ∧
    τ'.Endable D Δ.toBC (Γ.kill Alpha) ∧
    τ'.ValidLifetimes Γv) ∨
  (∃ (Α : BC.LftSet) (inside : Bool),
    BC.Forgettable D Δ.toBC (Γ.kill Alpha) Α inside τ) ∨
  ∃ (Α : BC.LftSet) (τ' : BC.Ty),
    BC.Subtype D Δ.toBC (Γ.kill Alpha) Α τ τ' ∧
    BCValueInstForgettable D Δ Γ Γv Alpha τ'


theorem BC.Tys.ValidLifetimes.of_forall {Γ : BC.LftCtx}
    {τs : List BC.Ty} (h : ∀ τ ∈ τs, τ.ValidLifetimes Γ) :
    BC.Tys.ValidLifetimes Γ τs :=
  BC.Tys.allValid_iff.mpr h

theorem Values.Endable.get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value}
    (h : Values.Endable D Δ (Γ.kill Alpha) vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].Endable D Δ (Γ.kill Alpha) := by
  simp only [Values.Endable] at h
  exact h vs[i] (List.getElem_mem hi)

theorem Forgettable.tuple_get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {values : List Value}
    (h : Forgettable D Δ Γ Α inside (.tuple values))
    (i : Nat) (hi : i < values.length) :
    Forgettable D Δ Γ Α inside values[i] := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | var htarget hconstraint => cases htarget
  | tuple htarget hcomponents =>
      injection htarget
      subst_vars
      exact hcomponents i hi
  | lit htarget => cases htarget
  | mutBorrow htarget hsub hinner => cases htarget
  | deadMutBorrow htarget hinner => cases htarget
  | mutLoan htarget hinner => cases htarget
  | cyclicMutLoan htarget hinner => cases htarget
  | cyclicMutBorrow htarget hsub => cases htarget
  | pinnedMutBorrow htarget hsub hforg => cases htarget
  | virtualMutLoan htarget houter hinner => cases htarget
  | fakeMutLoan htarget hallow hinner => cases htarget
  | shrLoan htarget hallow hinner => cases htarget
  | shrBorrow htarget => cases htarget
  | deadShrBorrow htarget => cases htarget
  | box htarget hinner => cases htarget
  | bot htarget => cases htarget
  | adt =>
      simp only [reduceCtorEq] at *

theorem Forgettable.adt_get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty}
    {values : List Value}
    (h : Forgettable D Δ Γ Α inside
      (.adt T n? cons αs τs values ηs ζ φ))
    (hsimple : ηs = [] ∧ ζ = none)
    (i : Nat) (hi : i < values.length) :
    Forgettable D Δ Γ Α inside values[i] := by
  obtain ⟨rfl, rfl⟩ := hsimple
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | adt htarget _ _ _ _ _ _ hΓh hfields =>
      injection htarget
      subst_vars
      simp only [Option.toList_none, List.flatMap_nil, BC.LftCtx.extend_nil_nil] at hfields
      exact hfields i hi
  | var htarget hconstraint => cases htarget
  | tuple htarget hcomponents => cases htarget
  | lit htarget => cases htarget
  | mutBorrow htarget hsub hinner => cases htarget
  | deadMutBorrow htarget hinner => cases htarget
  | mutLoan htarget hinner => cases htarget
  | cyclicMutLoan htarget hinner => cases htarget
  | cyclicMutBorrow htarget hsub => cases htarget
  | pinnedMutBorrow htarget hsub hforg => cases htarget
  | virtualMutLoan htarget houter hinner => cases htarget
  | fakeMutLoan htarget hallow hinner => cases htarget
  | shrLoan htarget hallow hinner => cases htarget
  | shrBorrow htarget => cases htarget
  | deadShrBorrow htarget => cases htarget
  | box htarget hinner => cases htarget
  | bot htarget => cases htarget

/-- The lifetime arguments of an LLBCα ADT, read in BC, are closed. -/
theorem coeList_LC (αs : List (Option Lifetime)) :
    ∀ α ∈ (αs : List (Option BC.LftVar)), BC.LftVar.ClosedIn [] α := by
  intro α hα
  simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
    List.mem_singleton] at hα
  obtain ⟨a, -, rfl⟩ := hα
  exact BC.LftVar.LC_ofOpt [] a

/-- An ADT whose type arguments are compatible with closed ones is closed. -/
theorem adt_closed_of_compat (hD : D.WellFormed) {T : String}
    {αs : List (Option Lifetime)} {τs τs' : List BC.Ty}
    (hlen : τs.length = τs'.length)
    (hc : ∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlen ▸ hj)))
    (hτs : BC.Tys.ClosedIn [] τs) :
    (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs').Closed := by
  refine ⟨?_, BC.Tys.LC_iff.mpr ?_⟩
  · intro α hα
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα
    exact BC.LftVar.LC_ofOpt [] a
  · intro τ hτ
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
    exact ((hc j (hlen ▸ hj)).closed_iff hD).mp
      (BC.Tys.LC_iff.mp hτs _ (List.getElem_mem _))

/-- Reading back the coerced lifetime arguments of an LLBCα ADT. -/
theorem map_toFree?_coe (αs : List (Option Lifetime)) :
    (αs : List (Option BC.LftVar)).map BC.LftVar.toFree? = αs := by
  rw [coeLft_eq_map, List.map_map]
  simp only [Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id']

/-- An endable, live type is its own endable source. -/
theorem BCValueEndableSource_of_endable {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Ty}
    (hend : τ.Endable D Δ.toBC (Γ.kill Alpha)) (hlive : τ.ValidLifetimes Γv) :
    BCValueEndableSource D Δ Γ Γv Alpha τ :=
  Or.inl ⟨∅, τ, .reflOld rfl, hend, hlive⟩

theorem BCValueEndableSource_of_forgettable {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Ty}
    (h : BC.Forgettable D Δ.toBC (Γ.kill Alpha) Α inside τ) :
    BCValueEndableSource D Δ Γ Γv Alpha τ :=
  Or.inr (Or.inl ⟨Α, inside, h⟩)

/-- An instantiated declaration-forgettable type is its own endable source. -/
theorem BCValueEndableSource_of_inst {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Ty}
    (h : BCValueInstForgettable D Δ Γ Γv Alpha τ) :
    BCValueEndableSource D Δ Γ Γv Alpha τ :=
  Or.inr (Or.inr ⟨∅, τ, .reflOld rfl, h⟩)

theorem BCValueEndableSource_mono {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α₁ : BC.LftSet} {τ₀ τ₁ : BC.Ty}
    (hsub : BC.Subtype D Δ.toBC (Γ.kill Alpha) Α₁ τ₀ τ₁)
    (hsource : BCValueEndableSource D Δ Γ Γv Alpha τ₁) :
    BCValueEndableSource D Δ Γ Γv Alpha τ₀ := by
  rcases hsource with
    ⟨Α₂, τ₂, h₁₂, hend, hlive⟩ |
    ⟨Α, inside, hforget⟩ |
    ⟨Α₂, τ₂, h₁₂, hinst⟩
  · exact Or.inl
      ⟨Α₁ ∪ Α₂, τ₂,
        BC.Subtype.trans (hsub.mono_alpha Finset.subset_union_left)
          (h₁₂.mono_alpha Finset.subset_union_right), hend, hlive⟩
  · exact Or.inr (Or.inl
      ⟨Α₁ ∪ Α, inside,
        BC.Subtype.forgettable_leftRecCS (hsub.mono_alpha Finset.subset_union_left)
          (hforget.mono_alpha Finset.subset_union_right)⟩)
  · exact Or.inr (Or.inr
      ⟨Α₁ ∪ Α₂, τ₂,
        BC.Subtype.trans (hsub.mono_alpha Finset.subset_union_left)
          (h₁₂.mono_alpha Finset.subset_union_right), hinst⟩)

def BCValueChildSources
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime) :
    BC.Ty → Prop
  | .lit _ => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ =>
      BCValueEndableSource D Δ Γ Γv Alpha τ₀ ∧
        BCValueEndableSource D Δ Γ Γv Alpha τ₁
  | .var _ => True
  | .tuple τs =>
      ∀ i (hi : i < τs.length),
        BCValueEndableSource D Δ Γ Γv Alpha τs[i]
  /- `BC.Ty.Endable`'s mutable-borrow clause recurses into the current
     type *unconditionally*, so the child of a borrow always has a genuine
     endable source and no `∨ Γ' ⊢ τ_c ≤ τ_p` escape hatch is needed by any
     producer. -/
  | .mutBorrow _ _ τ_c =>
      BCValueEndableSource D Δ Γ Γv Alpha τ_c
  | .shrBorrow _ _ => True
  | .mutLoan _ τ =>
      BCValueEndableSource D Δ Γ Γv Alpha τ
  | .shrLoan _ τ =>
      BCValueEndableSource D Δ Γ Γv Alpha τ
  | .resLoan α _ current _ future =>
      BCValueEndableSource D Δ Γ Γv Alpha current ∧
        (BC.LftDead (Γ.kill Alpha) (BC.LftVar.toFree? α) →
          BCValueEndableSource D Δ Γ Γv Alpha future)
  | .resBorrow _ promise _ _ =>
      BCValueEndableSource D Δ Γ Γv Alpha promise
  | .box τ =>
      BCValueEndableSource D Δ Γ Γv Alpha τ
  /- A folded ADT exposes no BC child directly: `BC.Access` never descends into
     one. What a `Read` does reach are the *declared* field types at the ADT's
     type arguments, which is what an LLBCα field value is typed against.
     The clause is only claimed for a closed ADT (lifetime and type arguments). -/
  | .adt T βs τs' =>
      (BC.Ty.adt T βs τs').Closed →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (n : Nat), T_d.ctorExists n = [] →
        ∀ (k : Nat) (hk : k < (T_d.fieldTypes n (βs.map BC.LftVar.toFree?) τs').length),
          BCValueEndableSource D Δ Γ Γv Alpha (T_d.fieldTypes n (βs.map BC.LftVar.toFree?) τs')[k]
  | .cons _ _ _ υs =>
      ∀ k (hk : k < υs.length),
        BCValueEndableSource D Δ Γ Γv Alpha υs[k]
  | .bot _ => True
  | .fnPtr _ _ _ _ => True

theorem BCValueChildSources.symbolic_iff {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} {s : SymbolicId} {τ : BC.Literal.Ty} :
    BCValueChildSources D Δ Γ Γv Alpha (.symbolic s τ) ↔ True := Iff.rfl

theorem BCValueChildSources.ifThenElse_iff {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} {s : SymbolicId} {τ₀ τ₁ : BC.Ty} :
    BCValueChildSources D Δ Γ Γv Alpha (.ifThenElse s τ₀ τ₁) ↔
      BCValueEndableSource D Δ Γ Γv Alpha τ₀ ∧
        BCValueEndableSource D Δ Γ Γv Alpha τ₁ := Iff.rfl

theorem fieldTypes_eq_nil {T_d : BC.TypeDecl} {n : Nat}
    (hn : T_d.constructors.length ≤ n)
    {αs : List (Option Lifetime)} {τs : List BC.Ty} :
    T_d.fieldTypes n αs τs = [] := by
  simp [BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
    List.getElem?_eq_none hn]

theorem BCValueChildSources_of_forgettable {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Ty}
    (hD : D.WellFormed)
    (hwfτ : BC.Ty.WellFormedL D Δ.toBC τ) (hlc : τ.Closed)
    (hforget :
      BC.Forgettable D Δ.toBC (Γ.kill Alpha) Α inside τ) :
    BCValueChildSources D Δ Γ Γv Alpha τ := by
  have hH := hforget.forgetHead hD (hwfτ.toWF hlc)
  cases τ with
  | lit _ => trivial
  | symbolic _ _ => trivial
  | ifThenElse _ τ₀ τ₁ =>
      simp only [BC.ForgetHead] at hH
      exact ⟨BCValueEndableSource_of_forgettable hH.1,
        BCValueEndableSource_of_forgettable hH.2⟩
  | var _ => trivial
  | tuple τs =>
      simp only [BC.ForgetHead] at hH
      intro i hi
      exact BCValueEndableSource_of_forgettable (hH _ (List.getElem_mem hi))
  | mutBorrow _ _ _ =>
      simp only [BC.ForgetHead] at hH
      exact BCValueEndableSource_of_forgettable hH.2
  | shrBorrow _ _ => trivial
  | mutLoan _ _ =>
      simp only [BC.ForgetHead] at hH
      exact BCValueEndableSource_of_forgettable hH.2.1
  | shrLoan _ _ =>
      simp only [BC.ForgetHead] at hH
      exact BCValueEndableSource_of_forgettable hH.2.1
  | resLoan _ _ _ _ _ =>
      simp only [BC.ForgetHead] at hH
      exact ⟨BCValueEndableSource_of_forgettable hH.1.2,
        fun _ => BCValueEndableSource_of_forgettable hH.2.2.1⟩
  | resBorrow _ _ _ _ =>
      simp only [BC.ForgetHead] at hH
      exact BCValueEndableSource_of_forgettable hH.2
  | box _ =>
      simp only [BC.ForgetHead] at hH
      exact BCValueEndableSource_of_forgettable hH
  | adt _ _ _ =>
      simp only [BC.ForgetHead] at hH
      intro _ T_d hd n _ k hk
      exact BCValueEndableSource_of_forgettable (hH T_d hd n (List.replicate 0 none) _ (by
        rw [BC.TypeDecl.fieldTypesExists_replicate_none]
        exact List.getElem_mem hk))
  | cons _ _ _ _ =>
      simp only [BC.ForgetHead] at hH
      intro k hk
      exact BCValueEndableSource_of_forgettable (hH _ (List.getElem_mem hk))
  | bot _ => trivial
  | fnPtr _ _ _ _ => trivial

/-- A field type of an instantiation satisfying `InstArgs` is an instantiated
    declaration-forgettable type: the declaration's fields are forgettable
    (`WfForgettable`). -/
theorem BCValueInstForgettable.fieldType {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {T : String} {T_d : BC.TypeDecl} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hd : D.HasTypeDecl T T_d) (hargs : InstArgs D Δ Γ Γv Alpha T_d αs τs)
    (n k : Nat) (hex : T_d.ctorExists n = [])
    (hk : k < (T_d.fieldTypes n αs τs).length) :
    BCValueInstForgettable D Δ Γ Γv Alpha (T_d.fieldTypes n αs τs)[k] := by
  have hk' : k < (T_d.ctor n).types.length := by
    simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
  obtain ⟨f, hfk⟩ : ∃ f, (T_d.ctor n).types[k] = f := ⟨_, rfl⟩
  have hf : f ∈ (T_d.ctor n).types := hfk ▸ List.getElem_mem hk'
  have hnlt : n < T_d.constructors.length := by
    by_contra hn
    simp [BC.TypeDecl.ctor, List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
      BC.Constructor.types] at hf
  have hctor : T_d.ctor n ∈ T_d.constructors := BC.TypeDecl.ctor_mem hnlt
  have hwfd := hD.typeDecl hd
  have hcon := hwfd.1
  have hforget := hwfd.2.2.2.2.2.1.types hnlt hf
  rw [BC.TypeDecl.ctorLftCtx_of_ctorExists_nil hcon hex] at hforget
  have hbound : f.lifetimes ⊆ T_d.boundLifetimes := by
    have h := (hcon.1 _ hctor f hf).1
    rwa [show (T_d.ctor n).exists = [] from hex, List.toFinset_nil, Finset.union_empty] at h
  refine ⟨T, T_d, hcon, αs, τs, ∅, false, f, hd, hargs,
    hforget, hD.ctor_wellFormed hd n hf, ?_, hcon.2.2.1 _ hctor f hf, ?_⟩
  · exact BC.Ty.allLive_of_lifetimes f (fun a ha => hbound ha)
  · simp only [BC.TypeDecl.fieldTypes_eq_substDecl, List.getElem_map, hfk]

/-- **A type that is itself endable and live has endable-source children.**

    This is the base of the development: the case of
    `BCValueEndableSource_childSources` where the type is its own endable
    source. -/
theorem endable_live_childSources {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {τ : BC.Ty} (hwfS : BC.Ty.WellFormedL D Δ.toBC τ)
    (hend : τ.Endable D Δ.toBC (Γ.kill Alpha)) (hlive : τ.ValidLifetimes Γv) :
    BCValueChildSources D Δ Γ Γv Alpha τ := by
  cases hend with
  | lit hv => subst hv; trivial
  | var hv => subst hv; trivial
  | symbolic hv => subst hv; trivial
  | fnPtr hv => subst hv; trivial
  | bot hv => subst hv; trivial
  | shrBorrow hv => subst hv; trivial
  | ifThenElse hv h₀ h₁ =>
      subst hv
      rw [BC.Ty.ValidLifetimes_ifThenElse] at hlive
      exact ⟨BCValueEndableSource_of_endable h₀ hlive.1,
        BCValueEndableSource_of_endable h₁ hlive.2⟩
  | resLoan hv hc hf _ =>
      subst hv
      rw [BC.Ty.ValidLifetimes_resLoan] at hlive
      exact ⟨BCValueEndableSource_of_endable hc hlive.2.2.2.1,
        fun _ => BCValueEndableSource_of_endable hf hlive.2.2.2.2⟩
  | resBorrow hv hp _ =>
      subst hv
      rw [BC.Ty.ValidLifetimes_resBorrow] at hlive
      exact BCValueEndableSource_of_endable hp hlive.2.2.1
  | tuple hv h =>
      subst hv
      rw [BC.Ty.ValidLifetimes_tuple] at hlive
      intro i hi
      exact Or.inl ⟨∅, _, .reflOld rfl, h i hi, hlive _ (List.getElem_mem hi)⟩
  | mutBorrow hv _ hc =>
      subst hv
      rw [BC.Ty.ValidLifetimes_mutBorrow] at hlive
      /- The recursion into the current type is unconditional, so the
         `endable-source` disjunct is available whether or not the borrow is
         pending. -/
      exact Or.inl ⟨∅, _, .reflOld rfl, hc, hlive.2.2⟩
  | mutLoan hv h =>
      subst hv
      rw [BC.Ty.ValidLifetimes_mutLoan] at hlive
      exact Or.inl ⟨∅, _, .reflOld rfl, h, hlive.2⟩
  | shrLoan hv h =>
      subst hv
      rw [BC.Ty.ValidLifetimes_shrLoan] at hlive
      exact Or.inl ⟨∅, _, .reflOld rfl, h, hlive.2⟩
  | box hv h =>
      subst hv
      rw [BC.Ty.ValidLifetimes_box] at hlive
      exact Or.inl ⟨∅, _, .reflOld rfl, h, hlive⟩
  | cons hv h =>
      subst hv
      rw [BC.Ty.ValidLifetimes_cons] at hlive
      intro k hk
      exact Or.inl ⟨∅, _, .reflOld rfl, h k hk, hlive _ (List.getElem_mem hk)⟩
  | adtPending hv _ _ hf =>
      subst hv
      intro hlc
      exact BCValueChildSources_of_forgettable hD hwfS hlc hf hlc
  | @adt v T T_d αs τs hv hd hnp hsel =>
      subst hv
      intro hlc T_d' hd' n hex k hk
      obtain rfl := hd.unique hd'
      obtain ⟨⟨T_d'', hd'', hlenα, hlenτ⟩, hargsL⟩ := BC.Ty.WellFormedL.adt_iff.mp hwfS
      obtain rfl := hd.unique hd''
      rw [BC.Ty.ValidLifetimes_adt] at hlive
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      have hτc : ∀ v ∈ τs, v.Closed := fun v hv => BC.Tys.LC_iff.mp hlc.2 v hv
      have hargs : InstArgs D Δ Γ Γv Alpha T_d αs τs :=
        ⟨by simpa only [List.length_map] using hlenα, hlenτ,
          fun i hi hdead => hnp ⟨i, hi, hdead⟩, hsel,
          fun α hα => BC.LftValidV_ofOpt.mp (hlive.1 _ (List.mem_map_of_mem hα)),
          BC.Tys.ValidLifetimes.of_forall hlive.2,
          fun v hv => (hargsL v hv).toWF (hτc v hv)⟩
      exact BCValueEndableSource_of_inst (BCValueInstForgettable.fieldType hD hd hargs n k hex hk)

/-! ### Instantiated declaration-forgettable types

`ForgetHead` gives the forgettability of every structural child of a
declaration-forgettable type in the same declaration context, and instantiation
commutes with the children (with the field types of a nested ADT,
`TypeDecl.fieldTypes_substDecl_getElem`). The only head that is not structural is
a type variable, which is `Forget`, so its argument is endable. -/

/-- A `Forget` type variable of a declaration is instantiated with one of the
    type arguments. -/
theorem tyArg_forget_eq {T_d : BC.TypeDecl} {τs : List BC.Ty}
    (hnd : (T_d.typeVars.map BC.TyVarBinder.name).Nodup)
    (hlenτ : T_d.typeVars.length = τs.length) {a : String}
    (ha : BC.TyVarForget T_d.tyVarCtx a) :
    ∃ j, ∃ hj : j < τs.length, (T_d.tyArg τs a).getD (.var a) = τs[j] := by
  simp only [BC.TyVarForget, BC.TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at ha
  obtain ⟨i, hi, -, heq⟩ := ha
  simp only [BC.TyVarConstraint.mk.injEq, and_true] at heq
  subst a
  rw [BC.TypeDecl.tyArg_getElem hnd hi, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact ⟨i, by omega, rfl⟩

/-- The instantiation of a `Forget` type variable is endable, valid and well formed. -/
theorem InstArgs.tyVar {Δ : TyVarCtx} {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {T_d : BC.TypeDecl} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hc : T_d.Consistent) (hargs : InstArgs D Δ Γ Γv Alpha T_d αs τs) {a : String}
    (ha : BC.TyVarForget T_d.tyVarCtx a) :
    ((T_d.tyArg τs a).getD (.var a)).Endable D Δ.toBC (Γ.kill Alpha) ∧
      ((T_d.tyArg τs a).getD (.var a)).ValidLifetimes Γv ∧
      ((T_d.tyArg τs a).getD (.var a)).WellFormed D Δ.toBC := by
  have hend := BC.Ty.Endable.tyArg hc.2.2.2.2.2.1 hargs.2.1 hargs.2.2.2.1 ha
  obtain ⟨j, hj, heq⟩ := tyArg_forget_eq hc.2.2.2.2.2.1 hargs.2.1 ha
  rw [heq] at hend ⊢
  exact ⟨hend, BC.Tys.allValid_iff.mp hargs.2.2.2.2.2.1 _ (List.getElem_mem hj),
    hargs.2.2.2.2.2.2 _ (List.getElem_mem hj)⟩

/-- **The children of an instantiated declaration-forgettable type have endable
    sources.** -/
theorem instForgettable_childSources {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {T : String} {T_d : BC.TypeDecl} {hc : T_d.Consistent}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hd : D.HasTypeDecl T T_d) (hargs : InstArgs D Δ Γ Γv Alpha T_d αs τs)
    {Α_d : BC.LftSet} {inside : Bool} {f : BC.Ty}
    (hforget : BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α_d inside f)
    (hwf : f.WellFormed D T_d.tyVarCtx) (hval : f.ValidLifetimes (T_d.lftCtx hc))
    (hne : f.noEmptyLifetime) :
    BCValueChildSources D Δ Γ Γv Alpha (f.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) := by
  have src : ∀ {Α' : BC.LftSet} {inside' : Bool} {g : BC.Ty},
      BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α' inside' g →
      g.WellFormed D T_d.tyVarCtx → g.ValidLifetimes (T_d.lftCtx hc) → g.noEmptyLifetime →
      BCValueEndableSource D Δ Γ Γv Alpha (g.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) :=
    fun hf hw hv hn =>
      BCValueEndableSource_of_inst ⟨T, T_d, hc, αs, τs, _, _, _, hd, hargs, hf, hw, hv, hn, rfl⟩
  /- A declared type with `∅` only in its layout annotations is a source once they are
     filled by a lifetime not bound by `T_d`: filling changes neither its instantiation
     (`Ty.substDecl_fillEmpty`) nor its layout (`Ty.LayoutEquivalent.of_erase`). -/
  have src' : ∀ {Α' : BC.LftSet} {inside' : Bool} {g : BC.Ty},
      BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α' inside' g →
      g.WellFormed D T_d.tyVarCtx → g.ValidLifetimes (T_d.lftCtx hc) →
      g.eraseLayout.noEmptyLifetime →
      BCValueEndableSource D Δ Γ Γv Alpha (g.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) := by
    intro Α' inside' g hf hw hv hn
    obtain ⟨η, hη⟩ := Infinite.exists_notMem_finset T_d.boundLifetimes
    have hw' := hw.fillEmpty hD η
    have he := BC.Ty.eraseLayout_fillEmpty (η := η) hn
    have hLE : BC.Ty.LayoutEquivalent D (g.fillEmpty η) g :=
      BC.Ty.LayoutEquivalent.of_erase hD hw'.toLayout hw.toLayout he
        (BC.Ty.eraseAllLfts_mapOptLifetimes _ g)
    have hsub := (hLE.subtypeRecCS hD .regular T_d.tyVarCtx (T_d.lftCtx hc) Α' hw'.closed
      hw.closed hw'.toL hw.toL).1
    have hv' : (g.fillEmpty η).ValidLifetimes (T_d.lftCtx hc) := by
      rw [← BC.Ty.allValid_eraseLayout_iff, he]
      exact (BC.Ty.allValid_eraseLayout_iff g).mpr hv
    rw [← BC.Ty.substDecl_fillEmpty hη g]
    exact src (.subtype hsub hf) hw' hv' (BC.Ty.noEmptyLifetime_fillEmpty η g)
  have hH := hforget.forgetHead hD hwf
  cases f with
  | lit _ => simp only [BC.Ty.substDecl, BCValueChildSources]
  | symbolic _ _ => simp only [BC.Ty.substDecl, BCValueChildSources]
  | bot _ => simp only [BC.Ty.substDecl, BCValueChildSources]
  | fnPtr _ _ _ _ => simp only [BC.Ty.substDecl, BCValueChildSources]
  | shrBorrow _ _ => simp only [BC.Ty.substDecl, BCValueChildSources]
  | var a =>
      simp only [BC.ForgetHead] at hH
      obtain ⟨hend, hlive, hw⟩ := hargs.tyVar hc hH
      simp only [BC.Ty.substDecl]
      exact endable_live_childSources hD hw.toL hend hlive
  | ifThenElse _ τ₀ τ₁ =>
      simp only [BC.ForgetHead] at hH
      rw [BC.Ty.WellFormed.ifThenElse_iff] at hwf
      rw [BC.Ty.ValidLifetimes_ifThenElse] at hval
      simp only [BC.Ty.noEmptyLifetime] at hne
      simp only [BC.Ty.substDecl, BCValueChildSources]
      exact ⟨src hH.1 hwf.2.1 hval.1 hne.1, src hH.2 hwf.2.2 hval.2 hne.2⟩
  | tuple fs =>
      simp only [BC.ForgetHead] at hH
      rw [BC.Ty.WellFormed.tuple_iff] at hwf
      rw [BC.Ty.ValidLifetimes_tuple] at hval
      simp only [BC.Ty.noEmptyLifetime] at hne
      simp only [BC.Ty.substDecl, BCValueChildSources]
      intro i hi
      have hi' : i < fs.length := by simpa only [List.length_map] using hi
      rw [List.getElem_map]
      have hmem := List.getElem_mem hi'
      exact src (hH _ hmem) (hwf _ hmem) (hval _ hmem) (hne _ hmem)
  | mutBorrow _ _ c =>
      simp only [BC.ForgetHead] at hH
      rw [BC.Ty.WellFormed.mutBorrow_iff] at hwf
      rw [BC.Ty.ValidLifetimes_mutBorrow] at hval
      simp only [BC.Ty.noEmptyLifetime] at hne
      simp only [BC.Ty.substDecl, BCValueChildSources]
      exact src hH.2 hwf.2.2.1 hval.2.2 hne.2.2
  | mutLoan _ τ =>
      simp only [BC.ForgetHead] at hH
      rw [BC.Ty.WellFormed.mutLoan_iff] at hwf
      rw [BC.Ty.ValidLifetimes_mutLoan] at hval
      simp only [BC.Ty.noEmptyLifetime] at hne
      simp only [BC.Ty.substDecl, BCValueChildSources]
      exact src hH.2.1 hwf.1 hval.2 hne.2
  | shrLoan _ τ =>
      simp only [BC.ForgetHead] at hH
      rw [BC.Ty.WellFormed.shrLoan_iff] at hwf
      rw [BC.Ty.ValidLifetimes_shrLoan] at hval
      simp only [BC.Ty.noEmptyLifetime] at hne
      simp only [BC.Ty.substDecl, BCValueChildSources]
      exact src hH.2.1 hwf.1 hval.2 hne.2
  | resLoan _ _ c _ fut =>
      simp only [BC.ForgetHead] at hH
      rw [BC.Ty.WellFormed.resLoan_iff] at hwf
      rw [BC.Ty.ValidLifetimes_resLoan] at hval
      simp only [BC.Ty.noEmptyLifetime] at hne
      simp only [BC.Ty.substDecl, BCValueChildSources]
      exact ⟨src hH.1.2 hwf.2.2.2.1 hval.2.2.2.1 hne.2.2.2.1,
        fun _ => src hH.2.2.1 hwf.2.2.2.2.1 hval.2.2.2.2 hne.2.2.2.2⟩
  | resBorrow _ p _ _ =>
      simp only [BC.ForgetHead] at hH
      rw [BC.Ty.WellFormed.resBorrow_iff] at hwf
      rw [BC.Ty.ValidLifetimes_resBorrow] at hval
      simp only [BC.Ty.noEmptyLifetime] at hne
      simp only [BC.Ty.substDecl, BCValueChildSources]
      exact src hH.2 hwf.2.1 hval.2.2.1 hne.2.2.1
  | box τ =>
      simp only [BC.ForgetHead] at hH
      rw [BC.Ty.WellFormed.box_iff] at hwf
      rw [BC.Ty.ValidLifetimes_box] at hval
      simp only [BC.Ty.noEmptyLifetime] at hne
      simp only [BC.Ty.substDecl, BCValueChildSources]
      exact src hH hwf hval hne
  | cons _ _ _ υs =>
      simp only [BC.ForgetHead] at hH
      obtain ⟨-, -, hwfs⟩ := BC.Ty.WellFormed.cons_iff.mp hwf
      rw [BC.Ty.ValidLifetimes_cons] at hval
      simp only [BC.Ty.noEmptyLifetime] at hne
      simp only [BC.Ty.substDecl, BCValueChildSources]
      intro k hk
      have hk' : k < υs.length := by simpa only [List.length_map] using hk
      rw [List.getElem_map]
      have hmem := List.getElem_mem hk'
      exact src (hH _ hmem) (hwfs _ hmem) (hval _ hmem) (hne.2 _ hmem)
  | adt U βs As =>
      simp only [BC.ForgetHead] at hH
      obtain ⟨⟨U_d, hdU, hlenβ, hlenA⟩, -, hβcl⟩ := BC.Ty.WellFormed.adt_iff.mp hwf
      rw [BC.Ty.ValidLifetimes_adt] at hval
      simp only [BC.Ty.noEmptyLifetime] at hne
      obtain ⟨βs', rfl⟩ : ∃ βs' : List (Option Lifetime), βs = βs'.map BC.LftVar.ofOpt := by
        refine ⟨βs.map BC.LftVar.toFree?, ?_⟩
        rw [List.map_map]
        conv_lhs => rw [← List.map_id βs]
        refine List.map_congr_left fun β hβ => ?_
        exact (BC.LftVar.ofOpt_toFree?_of_closed (hβcl β hβ)).symm
      have hβl : ∀ β ∈ βs', BC.LftValid (T_d.lftCtx hc) β := fun β hβ =>
        BC.LftValidV_ofOpt.mp (hval.1 _ (List.mem_map_of_mem hβ))
      have hβn : ∀ β ∈ βs', β ≠ none := fun β hβ hβn =>
        hne.1 _ (List.mem_map_of_mem hβ) (by rw [hβn]; rfl)
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hH
      simp only [BC.Ty.substDecl, BC.TypeDecl.map_substLftVar_ofOpt, BCValueChildSources]
      intro _ U_d' hdU' n hex k hk
      obtain rfl := hdU.unique hdU'
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt] at hk ⊢
      have hk' : k < (U_d.fieldTypes n βs' As).length := by
        simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
      rw [← BC.TypeDecl.fieldTypes_substDecl_getElem hD hdU (Nat.le_of_eq hlenA) hk']
      have hmem := List.getElem_mem hk'
      exact src' (hH U_d hdU n (List.replicate 0 none) _ (by
          rw [BC.TypeDecl.fieldTypesExists_replicate_none]
          exact hmem))
        (BC.TypeDecl.fieldTypes_wellFormed hD hdU hwf k hk')
        (BC.TypeDecl.fieldTypes_allLive hβl (BC.Tys.ValidLifetimes.of_forall hval.2) n hmem)
        (BC.TypeDecl.fieldTypes_noEmptyLifetime_eraseLayout hD hdU (by simpa using hlenβ) hβn hne.2
          hex hmem)

/-! ### Closing `BCValueChildSources` under loan unwrapping

`BCValueEndableSource` composes along subtyping (`BCValueEndableSource_mono`)
but does not decompose; `BCValueChildSources` decomposes but does not compose.
Their conjunction is still not preserved by `Subtype-MutableLoan-Right` and
`-SharedLoan-Right`, which unwrap the *target* from `loan α τ'` to `τ'`: the
target's own child clause is `BCValueEndableSource τ'`, and the induction
hypothesis wants `BCValueChildSources τ'`.

`BCValueDeepSources` closes the predicate under exactly that unwrapping, and is
what makes the transport compositional — `Subtype-Trans` composes because the
*conclusion* is deep too. -/

def BCValueDeepSources
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime) :
    BC.Ty → Prop
  | .mutLoan α τ =>
      BCValueChildSources D Δ Γ Γv Alpha (.mutLoan α τ) ∧
        BCValueDeepSources D Δ Γ Γv Alpha τ
  | .shrLoan α τ =>
      BCValueChildSources D Δ Γ Γv Alpha (.shrLoan α τ) ∧
        BCValueDeepSources D Δ Γ Γv Alpha τ
  | τ@(.resLoan α _ _ _ future) =>
      BCValueChildSources D Δ Γ Γv Alpha τ ∧
        (BC.LftDead (Γ.kill Alpha) (BC.LftVar.toFree? α) →
          BCValueDeepSources D Δ Γ Γv Alpha future)
  | τ => BCValueChildSources D Δ Γ Γv Alpha τ

/-- The reflexive unwrapping. -/
theorem BCValueDeepSources.childSources {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} :
    ∀ {τ : BC.Ty}, BCValueDeepSources D Δ Γ Γv Alpha τ →
      BCValueChildSources D Δ Γ Γv Alpha τ := by
  intro τ h
  match τ with
  | .mutLoan _ _ => exact h.1
  | .shrLoan _ _ => exact h.1
  | .resLoan .. => exact h.1
  | .lit _ | .symbolic .. | .ifThenElse .. | .var _ | .tuple _ | .mutBorrow .. | .shrBorrow ..
  | .box _ | .adt .. | .cons .. | .bot _ | .resBorrow .. | .fnPtr .. => exact h

/-- A loan payload is below the loan, so anything the loan is below, the payload
    is below too. -/
theorem BC.Subtype.le_mutLoan {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} (α : Option Lifetime) (τ : BC.Ty) :
    BC.Subtype D Δ.toBC Γ Α τ (.mutLoan α τ) :=
  .mutLoanRightOld rfl rfl (.reflOld rfl)

theorem BC.Subtype.le_shrLoan {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} (α : Option Lifetime) (τ : BC.Ty) :
    BC.Subtype D Δ.toBC Γ Α τ (.shrLoan α τ) :=
  .shrLoanRightOld rfl rfl (.reflOld rfl)

private theorem endable_mutLoan_ofOpt {Δ' : BC.TyVarCtx} {Γ' : BC.LftCtx}
    {α : Option BC.LftVar} {τ : BC.Ty}
    (h : BC.Ty.Endable D Δ' Γ' (.mutLoan α τ)) : ∃ a, α = BC.LftVar.ofOpt a := by
  cases h with
  | mutLoan heq _ =>
      injection heq with hα _
      exact ⟨_, hα.trans (BC.LftVar.monadLift_eq_ofOpt _)⟩
  | _ => cases ‹_ = _›

private theorem endable_shrLoan_ofOpt {Δ' : BC.TyVarCtx} {Γ' : BC.LftCtx}
    {α : Option BC.LftVar} {τ : BC.Ty}
    (h : BC.Ty.Endable D Δ' Γ' (.shrLoan α τ)) : ∃ a, α = BC.LftVar.ofOpt a := by
  cases h with
  | shrLoan heq _ =>
      injection heq with hα _
      exact ⟨_, hα.trans (BC.LftVar.monadLift_eq_ofOpt _)⟩
  | _ => cases ‹_ = _›

private theorem endable_resLoan_ofOpt {Δ' : BC.TyVarCtx} {Γ' : BC.LftCtx}
    {α β : Option BC.LftVar} {p c f : BC.Ty}
    (h : BC.Ty.Endable D Δ' Γ' (.resLoan α p c β f)) :
    ∃ a b, α = BC.LftVar.ofOpt a ∧ β = BC.LftVar.ofOpt b := by
  cases h with
  | resLoan heq _ _ _ =>
      injection heq with hα _ _ hβ _
      exact ⟨_, _, hα.trans (BC.LftVar.monadLift_eq_ofOpt _),
        hβ.trans (BC.LftVar.monadLift_eq_ofOpt _)⟩
  | _ => cases ‹_ = _›

/-- **Entry**: an endable, live type is deeply sourced. Both `Endable` and
    `AllValidLifetimes` are transparent through loan wrappers. -/
theorem endable_live_deepSources {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Ty}, BC.Ty.WellFormedL D Δ.toBC τ →
      τ.Endable D Δ.toBC (Γ.kill Alpha) → τ.ValidLifetimes Γv →
      BCValueDeepSources D Δ Γ Γv Alpha τ := by
  intro τ
  induction τ using BC.Ty.induct with
  | resLoan α p c β f ihp ihc ihf =>
      intro hwf hend hlive
      have hlive_u := BC.Ty.ValidLifetimes_resLoan.mp hlive
      have hwf_f := (BC.Ty.WellFormedL.resLoan_iff.mp hwf).2.2.2.2
      have hend' := hend
      obtain ⟨a, b, rfl, rfl⟩ := endable_resLoan_ofOpt hend
      exact ⟨endable_live_childSources hD hwf hend' hlive,
        fun _ => ihf hwf_f (BC.Ty.Endable_resLoan.mp hend).2.1 hlive_u.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro hwf hend hlive
      exact endable_live_childSources hD hwf hend hlive
  | mutLoan α τ ih =>
      intro hwf hend hlive
      have hlive_u := BC.Ty.ValidLifetimes_mutLoan.mp hlive
      have hend' := hend
      obtain ⟨a, rfl⟩ := endable_mutLoan_ofOpt hend
      exact ⟨endable_live_childSources hD hwf hend' hlive,
        ih (BC.Ty.WellFormedL.mutLoan_iff.mp hwf) (BC.Ty.Endable_mutLoan.mp hend)
          hlive_u.2⟩
  | shrLoan α τ ih =>
      intro hwf hend hlive
      have hlive_u := BC.Ty.ValidLifetimes_shrLoan.mp hlive
      have hend' := hend
      obtain ⟨a, rfl⟩ := endable_shrLoan_ofOpt hend
      exact ⟨endable_live_childSources hD hwf hend' hlive,
        ih (BC.Ty.WellFormedL.shrLoan_iff.mp hwf) (BC.Ty.Endable_shrLoan.mp hend)
          hlive_u.2⟩
  | lit _ | symbolic _ _ | ifThenElse _ _ _ _ _
  | var _ | tuple _ _ | mutBorrow _ _ _ _ _ | shrBorrow _ _ _
  | box _ _ | adt _ _ _ _ | cons _ _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro hwf hend hlive
      exact endable_live_childSources hD hwf hend hlive

/-- An instantiated declaration-forgettable type is deeply sourced: `ForgetHead`
    is hereditary through loans. -/
theorem instForgettable_deepSources {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {T : String} {T_d : BC.TypeDecl} {hc : T_d.Consistent}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hd : D.HasTypeDecl T T_d) (hargs : InstArgs D Δ Γ Γv Alpha T_d αs τs) :
    ∀ {f : BC.Ty} {Α_d : BC.LftSet} {inside : Bool},
      BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α_d inside f →
      f.WellFormed D T_d.tyVarCtx → f.ValidLifetimes (T_d.lftCtx hc) → f.noEmptyLifetime →
      BCValueDeepSources D Δ Γ Γv Alpha (f.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) := by
  intro f
  induction f using BC.Ty.induct with
  | var a =>
      intro Α_d inside hforget hwf _ _
      have hH := hforget.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      obtain ⟨hend, hlive, hw⟩ := hargs.tyVar hc hH
      simp only [BC.Ty.substDecl]
      exact endable_live_deepSources hD hw.toL hend hlive
  | resLoan α p c β fut ihp ihc ihf =>
      intro Α_d inside hforget hwf hval hne
      have hH := hforget.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      have hchild := instForgettable_childSources hD hd hargs hforget hwf hval hne
      rw [BC.Ty.WellFormed.resLoan_iff] at hwf
      rw [BC.Ty.ValidLifetimes_resLoan] at hval
      simp only [BC.Ty.noEmptyLifetime] at hne
      simp only [BC.Ty.substDecl] at hchild ⊢
      exact ⟨hchild, fun _ => ihf hH.2.2.1 hwf.2.2.2.2.1 hval.2.2.2.2 hne.2.2.2.2⟩
  | mutLoan α τ ih =>
      intro Α_d inside hforget hwf hval hne
      have hH := hforget.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      have hchild := instForgettable_childSources hD hd hargs hforget hwf hval hne
      rw [BC.Ty.WellFormed.mutLoan_iff] at hwf
      rw [BC.Ty.ValidLifetimes_mutLoan] at hval
      simp only [BC.Ty.noEmptyLifetime] at hne
      simp only [BC.Ty.substDecl] at hchild ⊢
      exact ⟨hchild, ih hH.2.1 hwf.1 hval.2 hne.2⟩
  | shrLoan α τ ih =>
      intro Α_d inside hforget hwf hval hne
      have hH := hforget.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      have hchild := instForgettable_childSources hD hd hargs hforget hwf hval hne
      rw [BC.Ty.WellFormed.shrLoan_iff] at hwf
      rw [BC.Ty.ValidLifetimes_shrLoan] at hval
      simp only [BC.Ty.noEmptyLifetime] at hne
      simp only [BC.Ty.substDecl] at hchild ⊢
      exact ⟨hchild, ih hH.2.1 hwf.1 hval.2 hne.2⟩
  | resBorrow _ _ _ _ _ _ | lit _ | symbolic _ _ | ifThenElse _ _ _ _ _
  | tuple _ _ | mutBorrow _ _ _ _ _ | shrBorrow _ _ _
  | box _ _ | adt _ _ _ _ | cons _ _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro Α_d inside hforget hwf hval hne
      have hchild := instForgettable_childSources hD hd hargs hforget hwf hval hne
      simp only [BC.Ty.substDecl] at hchild ⊢
      exact hchild

/-- Inversion of BC's `Forgettable-MutableLoan`. -/
theorem BC.Forgettable.mutLoan_inv' {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option BC.LftVar} {τ : BC.Ty} (hD : D.WellFormed)
    (hw : BC.Ty.WellFormedL D Δ (.mutLoan β τ)) (hc : (BC.Ty.mutLoan β τ).Closed)
    (h : BC.Forgettable D Δ Γ Α inside (.mutLoan β τ)) :
    BC.Forgettable D Δ Γ Α inside τ ∧ (inside = true ∨ BC.LftDead Γ (BC.LftVar.toFree? β)) := by
  have hh := h.forgetHead hD (hw.toWF hc)
  simp only [BC.ForgetHead] at hh
  exact ⟨hh.2.1, hh.1⟩

/-- Inversion of BC's `Forgettable-SharedLoan`. -/
theorem BC.Forgettable.shrLoan_inv' {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option BC.LftVar} {τ : BC.Ty} (hD : D.WellFormed)
    (hw : BC.Ty.WellFormedL D Δ (.shrLoan β τ)) (hc : (BC.Ty.shrLoan β τ).Closed)
    (h : BC.Forgettable D Δ Γ Α inside (.shrLoan β τ)) :
    BC.Forgettable D Δ Γ Α inside τ ∧
      (inside = true ∨ BC.LftDead Γ (BC.LftVar.toFree? β) ∨
        ∃ γ ∈ Α, BC.LftLe Γ (BC.LftVar.toFree? β) γ) := by
  have hh := h.forgetHead hD (hw.toWF hc)
  simp only [BC.ForgetHead] at hh
  obtain ⟨hside, hf, -⟩ := hh
  refine ⟨hf.retargetOr ?_, hside⟩
  rcases hside with hin | hside
  · exact Or.inl hin
  · exact Or.inr (BC.LftSet.retarget_insert_side hside (Finset.Subset.refl _))

/-- Inversion of BC's `Forgettable-MutableBorrow`. -/
theorem BC.Forgettable.mutBorrow_inv' {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option BC.LftVar} {τ_p τ_c : BC.Ty} (hD : D.WellFormed)
    (hw : BC.Ty.WellFormedL D Δ (.mutBorrow β τ_p τ_c))
    (hc : (BC.Ty.mutBorrow β τ_p τ_c).Closed)
    (h : BC.Forgettable D Δ Γ Α inside (.mutBorrow β τ_p τ_c)) :
    BC.Subtype D Δ (Γ.killOpt (BC.LftVar.toFree? β)) ∅ τ_c τ_p ∧
      BC.Forgettable D Δ Γ ∅ true τ_c := by
  have hh := h.forgetHead hD (hw.toWF hc)
  simp only [BC.ForgetHead] at hh
  exact ⟨hh.1, hh.2.change_alpha_inside⟩

/-- A forgettable type is deeply sourced: `Forgettable-MutableLoan` and
    `-SharedLoan` carry forgettability of the payload. -/
theorem BCValueDeepSources_of_forgettable {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Ty} {Α : BC.LftSet} {inside : Bool},
      BC.Ty.WellFormedL D Δ.toBC τ → τ.Closed →
      BC.Forgettable D Δ.toBC (Γ.kill Alpha) Α inside τ →
      BCValueDeepSources D Δ Γ Γv Alpha τ := by
  intro τ
  induction τ using BC.Ty.induct with
  | resLoan α p c β f ihp ihc ihf =>
      intro Α inside hwf hlc hf
      have hwf_f : BC.Ty.WellFormedL D Δ.toBC f := by
        simp only [BC.Ty.WellFormedL] at hwf
        exact hwf.2.2.2.2
      refine ⟨BCValueChildSources_of_forgettable hD hwf hlc hf, ?_⟩
      intro hd
      have hh := hf.forgetHead hD (hwf.toWF hlc)
      simp only [BC.ForgetHead] at hh
      exact ihf hwf_f (by lcv_close) hh.2.2.1
  | resBorrow α p β f ihp ihf =>
      intro Α inside hwf hlc hf
      exact BCValueChildSources_of_forgettable hD hwf hlc hf
  | mutLoan α τ ih =>
      intro Α inside hwf hlc hforget
      obtain ⟨hinner, -⟩ := BC.Forgettable.mutLoan_inv' hD hwf hlc hforget
      exact ⟨BCValueChildSources_of_forgettable hD hwf hlc hforget,
        ih (BC.Ty.WellFormedL.mutLoan_iff.mp hwf) (by lcv_close) hinner⟩
  | shrLoan α τ ih =>
      intro Α inside hwf hlc hforget
      obtain ⟨hinner, -⟩ := BC.Forgettable.shrLoan_inv' hD hwf hlc hforget
      exact ⟨BCValueChildSources_of_forgettable hD hwf hlc hforget,
        ih (BC.Ty.WellFormedL.shrLoan_iff.mp hwf) (by lcv_close) hinner⟩
  | lit _ | symbolic _ _ | ifThenElse _ _ _ _ _
  | var _ | tuple _ _ | mutBorrow _ _ _ _ _ | shrBorrow _ _ _
  | box _ _ | adt _ _ _ _ | cons _ _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro Α inside hwf hlc hforget
      exact BCValueChildSources_of_forgettable hD hwf hlc hforget


set_option maxHeartbeats 1000000 in
/-- **Deep sourcing is preserved by going down a trans-free subtyping.**

    The conclusion is deep as well as the hypothesis; that is what lets
    `Subtype-MutableLoan-Right` and `-SharedLoan-Right` hand the unwrapped
    target to the induction hypothesis. The induction is over the trans-free
    normal form so that every intermediate target is a component of the
    original one and inherits its lifetime validity: a folded ADT target's
    lifetime arguments are then closed, as its `BCValueChildSources` clause
    requires. -/
theorem BCValueDeepSources_of_subtypeTF {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {source target : BC.Ty}
    {Α₁ : BC.LftSet}
    (hsub : BC.SubtypeTF D Δ.toBC (Γ.kill Alpha) Α₁ source target) :
    target.ValidLifetimes Γv →
    BCValueEndableSource D Δ Γ Γv Alpha target →
    BCValueDeepSources D Δ Γ Γv Alpha target →
    BC.Ty.WellFormedL D Δ.toBC source → source.ClosedIn [] →
    BCValueDeepSources D Δ Γ Γv Alpha source := by
  refine BC.SubtypeTF.rec
    (motive_1 := fun ctx _Α₀ source target _ =>
      ctx = Γ.kill Alpha →
      target.ValidLifetimes Γv →
      BCValueEndableSource D Δ Γ Γv Alpha target →
      BCValueDeepSources D Δ Γ Γv Alpha target →
      BC.Ty.WellFormedL D Δ.toBC source → source.ClosedIn [] →
      BCValueDeepSources D Δ Γ Γv Alpha source)
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?covariant ?contravariant ?invariant hsub rfl
  case refl =>
      intro Γ₀ Α₀ v₀ τ he hctx hval hes hds hwf hlS
      subst he
      exact hds
  case literalValue | symbolicElim | symbolicSubtype | symbolicLeft | shrBorrow | fnPtr =>
      intros
      subst_vars
      trivial
  case ifThenElse =>
      intro Γ₀ Α v w τ₀ τ₁ τ'₀ τ'₁ s hv hw h₀ h₁ ih₀ ih₁ hctx hval hes hds hwf hlS
      subst Γ₀; subst v; subst w
      have hwf := BC.Ty.WellFormedL.ifThenElse_iff.mp hwf
      exact ⟨BCValueEndableSource_mono h₀.toSubtype hds.1,
        BCValueEndableSource_mono h₁.toSubtype hds.2⟩
  case resLoan =>
      intro Γ₀ Α v w α α' β β' p p' c c' f f' hs ht ha hb hp hc hf _ ihp ihc ihf
        hctx hval hes hds hw hlS
      subst Γ₀; subst v; subst w
      simp only [BC.Ty.WellFormedL] at hw
      refine ⟨⟨BCValueEndableSource_mono hc.toSubtype hds.1.1, ?_⟩, ?_⟩
      · intro hd
        rw [BC.LftVar.toFree?_monadLift] at hd
        have hd' : BC.LftDead (Γ.kill Alpha) (BC.LftVar.toFree? (BC.LftVar.ofOpt α')) := by
          rw [BC.LftVar.toFree?_ofOpt]
          exact .leDead hd ha
        rw [← BC.LftVar.monadLift_eq_ofOpt] at hd'
        exact BCValueEndableSource_mono hf.toSubtype (hds.1.2 hd')
      · intro hd
        rw [BC.LftVar.toFree?_monadLift] at hd
        have hd' : BC.LftDead (Γ.kill Alpha) (BC.LftVar.toFree? (BC.LftVar.ofOpt α')) := by
          rw [BC.LftVar.toFree?_ofOpt]
          exact .leDead hd ha
        rw [← BC.LftVar.monadLift_eq_ofOpt] at hd'
        exact ihf rfl (BC.Ty.ValidLifetimes_resLoan.mp hval).2.2.2.2 (hds.1.2 hd')
          (hds.2 hd') hw.2.2.2.2 (by lcv_close)
  case resBorrow =>
      intro Γ₀ Α v w α α' β β' p p' f f' hs ht ha hb hp hf _ ihp ihf hctx hval hes hds hw hlS
      subst Γ₀; subst v; subst w
      simp only [BC.Ty.WellFormedL] at hw
      exact BCValueEndableSource_mono
        hp.toSubtype hds
  case resLoanLeft =>
      intro Γ₀ Α v w α β p c f e hs hpc hcf hce hcompat hguard hrest hwp ih
        hctx hval hes hds hw hlS
      subst Γ₀; subst v
      simp only [BC.Ty.WellFormedL] at hw
      have hdl := ih rfl hval hes hds
        (BC.Ty.WellFormedL.mutLoan_iff.mpr hw.2.2.2.2) (by lcv_close)
      have hwe : e.WellFormed D Δ.toBC := hce.wf_fwd hD (hw.2.2.2.1.toWF (by lcv_close))
      have hcur := (hguard.mutBorrow_inv (β := none) hD
        (BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc.trans hcompat, hwp, hwe, trivial⟩)).2
      exact ⟨⟨BCValueEndableSource_mono hce
        (BCValueEndableSource_of_forgettable hcur), fun _ => hdl.1⟩, fun _ => hdl.2⟩
  case resBorrowLeft =>
      intro Γ₀ Α v w α β p f hs hd hrest ih hctx hval hes hds hw hlS
      subst Γ₀; subst v
      exact ih rfl hval hes hds
        (((BC.SubtypeM.resBorrowActivate (Α := ∅) (m := .regular) rfl rfl (by decide)
            hd).wellFormedL_iff hD).mp hw)
        (by lcv_close)
  case resLoanRight =>
      intro Γ₀ Α v w α β p c f ht hd hpc hcf hrest hwpR hwcR ih hctx hval hes hds hw hlS
      subst Γ₀; subst w
      have hwfM := (hrest.toSubtype.wellFormedL_iff hD).mp hw
      have hval_u := BC.Ty.ValidLifetimes_resLoan.mp hval
      exact ih rfl (BC.Ty.ValidLifetimes_mutLoan.mpr ⟨hval_u.2.1, hval_u.2.2.2.2⟩)
        (BCValueEndableSource_mono
          (BC.SubtypeTF.resLoanRight (Α := ∅) rfl hd hpc hcf (.refl rfl) hwpR hwcR).toSubtype hes)
        ⟨hds.1.2 (by rwa [BC.LftVar.toFree?_monadLift]),
          hds.2 (by rwa [BC.LftVar.toFree?_monadLift])⟩ hw hlS
  case resBorrowRight =>
      intro Γ₀ Α v w α β p f ht hrest _ ih hctx hval hes hds hw hlS
      subst Γ₀; subst w
      have hwfM := (hrest.toSubtype.wellFormedL_iff hD).mp hw
      have hval_u := BC.Ty.ValidLifetimes_resBorrow.mp hval
      exact ih rfl (BC.Ty.ValidLifetimes_mutBorrow.mpr ⟨hval_u.2.1, hval_u.2.2.2, hval_u.2.2.1⟩)
        (BCValueEndableSource_mono
          (BC.SubtypeM.resBorrowRight (Α := ∅) rfl rfl) hes)
        hds hw hlS
  case mutBorrow =>
      intro Γ₀ Α₀ source target α β τ_p τ'_p τ_c τ'_c
        hsource htarget hle hpromise hcurrent _
        ihPromise ihCurrent hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Ty.WellFormedL.mutBorrow_iff] at hwfS
      exact BCValueEndableSource_mono
        hcurrent.toSubtype hcs
  case mutLoan =>
      intro Γ₀ Α₀ source target α β τ τ' hsource htarget hle hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      have hval_u := BC.Ty.ValidLifetimes_mutLoan.mp hval
      simp only [BCValueChildSources] at hcs
      rw [BC.Ty.WellFormedL.mutLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono
          hinner.toSubtype hcs,
        ih rfl hval_u.2 hcs hdeep hwfS (by lcv_close)
⟩
  case shrLoan =>
      intro Γ₀ Α₀ source target α β τ τ' hsource htarget hle hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      have hval_u := BC.Ty.ValidLifetimes_shrLoan.mp hval
      simp only [BCValueChildSources] at hcs
      rw [BC.Ty.WellFormedL.shrLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono
          hinner.toSubtype hcs,
        ih rfl hval_u.2 hcs hdeep hwfS (by lcv_close)
⟩
  case shrLoanSubsumed =>
      intro Γ₀ Α₀ v₀ v₁ α β τ τ' hsource htarget hmem hle hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst v₀; subst v₁
      rw [BC.Ty.WellFormedL.shrLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono
          hinner.toSubtype hes,
        ih rfl hval hes hds hwfS (by lcv_close)
⟩
  case box =>
      intro Γ₀ Α₀ source target τ τ' hsource htarget hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Ty.WellFormedL.box_iff] at hwfS
      exact BCValueEndableSource_mono
        hinner.toSubtype hcs
  case tuple =>
      intro Γ₀ Α₀ source target τs τs' hsource htarget hlen hcomponents ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Ty.WellFormedL.tuple_iff] at hwfS
      intro i hi
      exact BCValueEndableSource_mono
        (hcomponents i hi).toSubtype (hcs i (by omega))
  case bot =>
      intro Γ₀ Α₀ source target τ τ_b hsource htarget hforget hcompat _
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source
      exact BCValueDeepSources_of_forgettable hD hwfS hlS hforget
  case mutBorrowDeadRight =>
      intro Γ₀ Α₀ source target α τ_p τ_c htarget hdead hforget hcompatPromise hcompat
        hctx hval hes hds hwfS hlS
      subst Γ₀
      exact BCValueDeepSources_of_forgettable hD hwfS hlS hforget
  case shrBorrowDeadRight =>
      intro Γ₀ Α₀ source target α τ htarget hdead hforget hcompat
        hctx hval hes hds hwfS hlS
      subst Γ₀
      exact BCValueDeepSources_of_forgettable hD hwfS hlS hforget
  case mutLoanRightForget =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner hforget
        ihInner hctx hval hes hds hwfS hlS
      subst Γ₀; subst source
      exact BCValueDeepSources_of_forgettable hD hwfS hlS hforget
  case mutLoanDeadLeft =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hdead hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      rw [BC.Ty.WellFormedL.mutLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono
          hinner.toSubtype hes,
        ih rfl hval hes hds hwfS (by lcv_close)
⟩
  case shrLoanDeadLeft =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hdead hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      rw [BC.Ty.WellFormedL.shrLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono
          hinner.toSubtype hes,
        ih rfl hval hes hds hwfS (by lcv_close)
⟩
  case mutLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      have hval_u := BC.Ty.ValidLifetimes_mutLoan.mp hval
      simp only [BCValueChildSources] at hcs
      exact ih rfl hval_u.2 hcs hdeep hwfS (by lcv_close)

  case shrLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      have hval_u := BC.Ty.ValidLifetimes_shrLoan.mp hval
      simp only [BCValueChildSources] at hcs
      exact ih rfl hval_u.2 hcs hdeep hwfS (by lcv_close)

  case adt =>
      intro Γ₀ Α₀ source target T T_d αs αs' τs τs' hsource htarget hdB hlenα
        hlft hlenτ hargsTF hcall hwTa hwSa ihArgs hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources, List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
        List.map_id'] at hcs
      have hargs : ∀ j (hj : j < τs.length),
          BC.SubtypeV D Δ.toBC (Γ.kill Alpha) (T_d.tyVarVariance j) τs[j]
            (τs'[j]'(hlenτ ▸ hj)) :=
        fun j hj => (hargsTF j hj).toSubtypeV
      have hview : BC.Subtype D Δ.toBC (Γ.kill Alpha) Α₀
          (.adt T (αs.map BC.LftVar.ofOpt) τs) (.adt T (αs'.map BC.LftVar.ofOpt) τs') :=
        (BC.SubtypeTF.adt rfl rfl hdB hlenα hlft hlenτ hargsTF hcall hwTa hwSa).toSubtype
      have hwfTarget : BC.Ty.WellFormedL D Δ.toBC (.adt T (αs'.map BC.LftVar.ofOpt) τs') :=
        (hview.wellFormedL_iff hD).mp hwfS
      obtain ⟨⟨T_dw, hdw, _, hlenτd⟩, hargsWf⟩ :=
        BC.Ty.WellFormedL.adt_iff.mp hwfS
      obtain rfl := hdB.unique hdw
      obtain ⟨⟨T_dw', hdw', hlenαd', hlenτd'⟩, hargsWf'⟩ :=
        BC.Ty.WellFormedL.adt_iff.mp hwfTarget
      obtain rfl := hdB.unique hdw'
      have hcS : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).Closed := hlS
      have hcT : (BC.Ty.adt T (αs'.map BC.LftVar.ofOpt) τs').Closed :=
        ((hview.toCompatRec hD hwfS).closed_iff hD).mp hcS
      have hcl : (∀ v ∈ τs, v.Closed) ∧ ∀ v ∈ τs', v.Closed := by
        exact ⟨fun v hv => (BC.Tys.LC_iff.mp hcS.2) v hv,
          fun v hv => (BC.Tys.LC_iff.mp hcT.2) v hv⟩
      have hok : BC.SubstWfOk D T_d Δ.toBC τs τs' :=
        ⟨hD, hlenτd, hlenτd', hargsWf, hargsWf',
          List.ext_getElem (by simpa using hlenτ) (fun j h₀ h₁ => by
            simp only [List.length_map] at h₀ h₁
            simp only [List.getElem_map]
            exact (hargs j h₀).toShape), hcl.1, hcl.2⟩
      have hsrcW := hwfS.toWF hlS
      have hargsF : (∀ v ∈ τs, v.WellFormed D Δ.toBC) ∧ ∀ v ∈ τs', v.WellFormed D Δ.toBC :=
        ⟨(BC.Ty.WellFormed.adt_iff.mp hsrcW).2.1,
          (BC.Ty.WellFormed.adt_iff.mp (hview.wf_fwd hD hsrcW)).2.1⟩
      rintro - T_dg hdg n hexn k hk
      obtain rfl := hdg.unique hdB
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      have hk' : k < (T_dg.fieldTypes n αs' τs').length := by
        simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
      have hargsM : ∀ j (hj : j < τs.length), BC.SubtypeMV D Δ.toBC (Γ.kill Alpha)
          (T_dg.adtMode j .regular) (T_dg.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj)) := by
        intro j hj
        unfold BC.TypeDecl.adtMode
        split
        · exact hcall j hj ‹_›
        · exact hargs j hj
      exact BCValueEndableSource_mono
        (BC.TypeDecl.fieldTypes_subtype (Α := ∅)
          (hD.consistent hdg) (hD.wfVarianceCond hdg)
          (hD.wellFormedCtors hdg) (hD.wfCall hdg) hok hlenα hlft hlenτ hargsM
          hargsF.1 hargsF.2 k hk)
        (hcs hcT T_dg hdg n hexn k hk')
  case cons =>
      intro Γ₀ Α₀ source target T n τs τs' υs υs' hsource htarget
        hlenτ hcompat hlen hcomponents _ ihComponents hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Ty.WellFormedL.cons_iff] at hwfS
      intro k hk
      exact BCValueEndableSource_mono
        (hcomponents k hk).toSubtype (hcs k (by omega))
  case consAdt =>
      intro Γ₀ Α₀ source target T T_d n αs' τs τs' υs τf _ hsource htarget
        hdB hlenα hlenτ hcompat hwT hn hex hτf hlenυ hcomponents ihComponents
        hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources, List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
        List.map_id'] at hcs
      rw [BC.Ty.WellFormedL.cons_iff] at hwfS
      intro k hk
      exact BCValueEndableSource_mono
        (hcomponents k hk).toSubtype
        (hcs (adt_closed_of_compat hD hlenτ hcompat hlS.1) T_d hdB n hex k (by omega))
  case adtStruct =>
      intro Γ₀ Α₀ source target T T_d αs τs τs' υs τf _ hsource htarget hdB
        hlenα hone hex hlenτ hcompat hτf hlenυ hcomponents _ _ ihComponents
        hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rintro - T_dg hdg n - k hk
      obtain rfl := hdB.unique hdg
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      by_cases hn0 : n = 0
      · subst hn0
        have hkυ : k < υs.length := by omega
        exact BCValueEndableSource_mono
          (hcomponents k hk).toSubtype (hcs k hkυ)
      · rw [fieldTypes_eq_nil (by omega)] at hk
        exact absurd hk (by simp)
  case adtStructAdt =>
      intro Γ₀ Α₀ source target T T_d αs αs' τs τs' _ hsource htarget hdB hone hex
        hlenα hlenα' hlenτ hcompat hwT hfields _ ihFields hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources, List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
        List.map_id'] at hcs
      rintro - T_dg hdg n - k hk
      obtain rfl := hdB.unique hdg
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      by_cases hn0 : n = 0
      · subst hn0
        have hk' : k < (T_d.fieldTypes 0 αs' τs').length := by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
        exact BCValueEndableSource_mono
          (hfields k hk).toSubtype
          (hcs (adt_closed_of_compat hD hlenτ hcompat hlS.2) T_d hdB 0 hex k hk')
      · rw [fieldTypes_eq_nil (by omega)] at hk
        exact absurd hk (by simp)
  case covariant | contravariant | invariant => intros; trivial

theorem BCValueEndableSource_childSources {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Ty}
    (hD : D.WellFormed)
    (hwfτ : BC.Ty.WellFormedL D Δ.toBC τ) (hτl : τ.ClosedIn [])
    (hsource : BCValueEndableSource D Δ Γ Γv Alpha τ) :
    BCValueChildSources D Δ Γ Γv Alpha τ := by
  rcases hsource with ⟨Α₂, target, hsub, hend, hlive⟩ | ⟨Α, inside, hforget⟩ |
    ⟨Α₂, target, hsub, hinst⟩
  · have hwfTarget : BC.Ty.WellFormedL D Δ.toBC target :=
      (BC.Subtype.wellFormedL_iff hD hsub).mp hwfτ
    exact (BCValueDeepSources_of_subtypeTF hD
      (BC.Subtype.toTransFreeRec hD (hwfτ.toWF hτl) hτl ((hsub.closed_iff hD).mp hτl) hsub) hlive
      (BCValueEndableSource_of_endable hend hlive)
      (endable_live_deepSources hD hwfTarget hend hlive) hwfτ hτl).childSources
  · exact BCValueChildSources_of_forgettable hD hwfτ hτl hforget
  · obtain ⟨T, T_d, hc, αs, τs, Α_d, inside, f, hd, hargs, hforget, hwff, hvalf, hnef, rfl⟩ :=
      hinst
    have hlive := BC.Ty.substDecl_allValid (T_d := T_d) f hargs.2.2.2.2.1 hargs.2.2.2.2.2.1
    exact (BCValueDeepSources_of_subtypeTF hD
      (BC.Subtype.toTransFreeRec hD (hwfτ.toWF hτl) hτl ((hsub.closed_iff hD).mp hτl) hsub) hlive
      (BCValueEndableSource_of_inst
        ⟨T, T_d, hc, αs, τs, Α_d, inside, f, hd, hargs, hforget, hwff, hvalf, hnef, rfl⟩)
      (instForgettable_deepSources hD hd hargs hforget hwff hvalf hnef) hwfτ hτl).childSources

theorem BCValueEndableSource_mutBorrow_current {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ_p τ_c : BC.Ty}
    (hD : D.WellFormed)
    (hwf : BC.Ty.WellFormedL D Δ.toBC (.mutBorrow α τ_p τ_c))
    (hl : (BC.Ty.mutBorrow α τ_p τ_c).ClosedIn [])
    (hsource :
      BCValueEndableSource D Δ Γ Γv Alpha
        (.mutBorrow α τ_p τ_c)) :
    BCValueEndableSource D Δ Γ Γv Alpha τ_c := by
  exact BCValueEndableSource_childSources hD hwf hl hsource

/-! ### The pending-mutable-borrow variant

`BCValueEndableSource_pending_mutBorrow` picks (by lcv_close) one side of
`BCValueChildSources`'s mutable-borrow disjunction, so it is not a corollary of
`BCValueEndableSource_childSources`. It gets its own — much smaller — deep
predicate: `Value.Endable`'s own mutable-borrow clause is *pending-aware*, and
what survives subtyping is its `Γ'`-dead form, because
`Γ' ⊢ β ≤ α` and `Γ' ⊢ dead(α)` give `Γ' ⊢ dead(β)` outright (`Lft-Le-Dead`).
Every other head carries no information, which is what keeps the induction
short. -/

/-- Killing an already-dead lifetime is a no-op. -/
theorem killDead_eq_self {Γ₀ : BC.LftCtx}
    {α : Option Lifetime} (hdead : BC.LftDead Γ₀ α) : Γ₀.killOpt α = Γ₀ := by
  exact BC.LftCtx.kill_eq_of_dead hdead

def BCValueDeadBorrow
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) :
    BC.Ty → Prop
  | .mutBorrow α τ_p τ_c =>
      BC.LftDead Ξ (BC.LftVar.toFree? α) →
        BC.Subtype D Δ.toBC Ξ ∅ τ_c τ_p
  | .mutLoan _ τ => BCValueDeadBorrow D Δ Ξ τ
  | .shrLoan _ τ => BCValueDeadBorrow D Δ Ξ τ
  | .resLoan α p c _ f =>
      (BC.LftDead Ξ (BC.LftVar.toFree? α) →
        BC.Subtype D Δ.toBC Ξ ∅ c p ∧
          BC.Forgettable D Δ.toBC Ξ ∅ true c) ∧
        (BC.LftDead Ξ (BC.LftVar.toFree? α) → BCValueDeadBorrow D Δ Ξ f)
  | .resBorrow _ p β f =>
      BC.LftDead Ξ (BC.LftVar.toFree? β) →
        BC.Subtype D Δ.toBC Ξ ∅ p f
  | _ => True

/-- Endability's pending condition is exactly death in the target context. -/
theorem endable_live_deadBorrow {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Ty}, τ.WellFormedL D Δ.toBC → τ.Closed →
      τ.Endable D Δ.toBC (Γ.kill Alpha) → τ.ValidLifetimes Γv →
      BCValueDeadBorrow D Δ (Γ.kill Alpha) τ := by
  intro τ
  induction τ using BC.Ty.induct with
  | resLoan α p c β f ihp ihc ihf =>
      intro hw hcl hend hlive
      have hlive_u := BC.Ty.ValidLifetimes_resLoan.mp hlive
      obtain ⟨a, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hcl.1
      obtain ⟨b, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hcl.2.2.2.1
      have hendf := (BC.Ty.Endable_resLoan.mp hend).2.1
      simp only [← BC.LftVar.monadLift_eq_ofOpt] at hw hlive hend hcl
      refine ⟨fun hd => BC.Ty.Endable.resLoan_deadRec hD hw hcl hend ?_,
        fun _ => ihf (BC.Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2 (by lcv_close)
          hendf hlive_u.2.2.2.2⟩
      rwa [BC.LftVar.toFree?_ofOpt] at hd
  | resBorrow α p β f ihp ihf =>
      intro hw hcl hend hlive hd
      obtain ⟨a, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hcl.1
      obtain ⟨b, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hcl.2.2.1
      rw [BC.LftVar.toFree?_ofOpt] at hd
      exact (BC.Ty.Endable_resBorrow.mp hend).2 hd
  | mutBorrow α τ_p τ_c _ _ =>
      intro hw hcl hend hlive hdead
      obtain ⟨a, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hcl.1
      rw [BC.LftVar.toFree?_ofOpt] at hdead
      exact (BC.Ty.Endable_mutBorrow.mp hend).1 hdead
  | mutLoan α τ ih =>
      intro hw hcl hend hlive
      have hlive_u := BC.Ty.ValidLifetimes_mutLoan.mp hlive
      obtain ⟨a, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hcl.1
      exact ih (BC.Ty.WellFormedL.mutLoan_iff.mp hw) (by lcv_close)
        (BC.Ty.Endable_mutLoan.mp hend)
        hlive_u.2
  | shrLoan α τ ih =>
      intro hw hcl hend hlive
      have hlive_u := BC.Ty.ValidLifetimes_shrLoan.mp hlive
      obtain ⟨a, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hcl.1
      exact ih (BC.Ty.WellFormedL.shrLoan_iff.mp hw) (by lcv_close)
        (BC.Ty.Endable_shrLoan.mp hend)
        hlive_u.2
  | lit _ | symbolic _ _ | ifThenElse _ _ _ _ _ | var _ | tuple _ _ | shrBorrow _ _ _ | box _ _
  | adt _ _ _ _ | cons _ _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro _ _ _ _
      trivial

/-- A forgettable type is dead-borrow sound: `Forgettable-MutableBorrow` states
    its subtyping premise at `Γ'.kill α`, which a dead `α` collapses to `Γ'`. -/
theorem BCValueDeadBorrow_of_forgettable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Ty} {Α : BC.LftSet} {inside : Bool},
      τ.WellFormedL D Δ.toBC → τ.Closed →
      BC.Forgettable D Δ.toBC (Γ.kill Alpha) Α inside τ →
      BCValueDeadBorrow D Δ (Γ.kill Alpha) τ := by
  intro τ
  induction τ using BC.Ty.induct with
  | resLoan α p c β f ihp ihc ihf =>
      intro Α inside hw hlc hf
      have hh := hf.forgetHead hD (hw.toWF hlc)
      simp only [BC.ForgetHead] at hh
      simp only [BCValueDeadBorrow]
      refine ⟨fun hd => ⟨by simpa only [BC.LftCtx.kill_eq_of_dead hd] using hh.1.1,
        hh.1.2.change_alpha_inside⟩, fun _ => ?_⟩
      exact ihf (BC.Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2 (by lcv_close) hh.2.2.1
  | resBorrow α p β f ihp ihf =>
      intro Α inside hw hlc hf hd
      have hh := hf.forgetHead hD (hw.toWF hlc)
      simp only [BC.ForgetHead] at hh
      simpa only [BC.LftCtx.kill_eq_of_dead hd] using hh.1
  | mutBorrow α τ_p τ_c _ _ =>
      intro Α inside hw hlc hforget hdead
      obtain ⟨hsub, -⟩ := BC.Forgettable.mutBorrow_inv' hD hw hlc hforget
      rwa [killDead_eq_self hdead] at hsub
  | mutLoan α τ ih =>
      intro Α inside hw hlc hforget
      exact ih (BC.Ty.WellFormedL.mutLoan_iff.mp hw) (by lcv_close)
        (BC.Forgettable.mutLoan_inv' hD hw hlc hforget).1
  | shrLoan α τ ih =>
      intro Α inside hw hlc hforget
      exact ih (BC.Ty.WellFormedL.shrLoan_iff.mp hw) (by lcv_close)
        (BC.Forgettable.shrLoan_inv' hD hw hlc hforget).1
  | lit _ | symbolic _ _ | ifThenElse _ _ _ _ _ | var _ | tuple _ _ | shrBorrow _ _ _ | box _ _
  | adt _ _ _ _ | cons _ _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro _ _ _ _ _
      trivial

set_option maxHeartbeats 1000000 in
/-- **Dead-borrow soundness is preserved by going down a subtyping.** The
    induction runs on the trans-free normal form, whose every source is a
    component of the original source and is therefore closed outside its
    layout annotations, as the forgettability transport of a dead reserved
    loan's current needs. -/
theorem BCValueDeadBorrow_of_subtypeTF {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {source target : BC.Ty}
    {Α₁ : BC.LftSet}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormedL D Δ.toBC) (hsourceL : source.Closed)
    (hsub : BC.SubtypeTF D Δ.toBC (Γ.kill Alpha) Α₁ source target) :
    BCValueDeadBorrow D Δ (Γ.kill Alpha) target →
    BCValueDeadBorrow D Δ (Γ.kill Alpha) source := by
  refine BC.SubtypeTF.rec
    (motive_1 := fun ctx _Α₀ source target _ =>
      ctx = Γ.kill Alpha →
      source.WellFormedL D Δ.toBC → source.Closed →
      BCValueDeadBorrow D Δ (Γ.kill Alpha) target →
      BCValueDeadBorrow D Δ (Γ.kill Alpha) source)
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?covariant ?contravariant ?invariant hsub rfl hsourceWf hsourceL
  case refl =>
      intro Γ₀ Α₀ v₀ τ he _ _ _ hd
      subst he
      exact hd
  case literalValue | symbolicElim | symbolicSubtype | symbolicLeft | shrBorrow | fnPtr
    | ifThenElse | box | tuple | adt | cons | consAdt | adtStruct | adtStructAdt =>
      intros
      subst_vars
      trivial
  case resLoan =>
      intro Γ₀ Α v w α α' β β' p p' c c' f f' hs ht ha hb hp hc hf _ ihp ihc ihf
        hctx hw hl hd
      subst Γ₀; subst v; subst w
      simp only [BCValueDeadBorrow, BC.LftVar.toFree?_monadLift] at hd ⊢
      rw [BC.Ty.WellFormedL.resLoan_iff] at hw
      refine ⟨?_, ?_⟩
      · intro hdead
        have htarget := hd.1 (.leDead hdead ha)
        have hc0 := hc.toSubtype.to_empty_alpha
          (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h)
        exact ⟨.trans hc0 (.trans htarget.1 hp.toSubtype),
          BC.Subtype.forgettable_leftRecCS hc0 htarget.2⟩
      · intro hdead
        exact ihf rfl hw.2.2.2.2 (by lcv_close) (hd.2 (.leDead hdead ha))
  case resBorrow =>
      intro Γ₀ Α v w α α' β β' p p' f f' hs ht ha hb hp hf _ ihp ihf hctx hw hl hd
      subst Γ₀; subst v; subst w
      simp only [BCValueDeadBorrow, BC.LftVar.toFree?_monadLift] at hd ⊢
      intro hdead
      exact .trans
        (hp.toSubtype.to_empty_alpha (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h))
        (.trans (hd (hdead.leDead hb)) hf.toSubtype)
  case resLoanLeft =>
      intro Γ₀ Α v w α β p c f e hs hpc hcf hce hcompat hguard hrest hwp ih
        hctx hw hl hd
      subst Γ₀; subst v
      simp only [BCValueDeadBorrow, BC.LftVar.toFree?_monadLift] at hd ⊢
      rw [BC.Ty.WellFormedL.resLoan_iff] at hw
      have hdl := ih rfl (BC.Ty.WellFormedL.mutLoan_iff.mpr hw.2.2.2.2) (by lcv_close) hd
      have hwe : e.WellFormed D Δ.toBC := hce.wf_fwd hD (hw.2.2.2.1.toWF (by lcv_close))
      obtain ⟨hep, hfe⟩ := hguard.mutBorrow_inv (β := none) hD
        (BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc.trans hcompat, hwp, hwe, trivial⟩)
      refine ⟨fun hdead => ?_, fun _ => hdl⟩
      have hce0 := hce.to_empty_alpha (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h)
      exact ⟨.trans hce0 (by simpa only [BC.LftVar.toFree?,
          BC.LftCtx.kill_eq_of_dead (BC.LftDead.emptyDead rfl)] using hep),
        BC.Subtype.forgettable_leftRecCS hce0 hfe⟩
  case resBorrowLeft =>
      intro Γ₀ Α v w α β p f hs hd' hrest ih hctx hw hl hd
      subst Γ₀; subst v
      exact ih rfl
        (((BC.SubtypeM.resBorrowActivate (Α := ∅) (m := .regular) rfl rfl (by decide)
            hd').wellFormedL_iff
            hD).mp hw)
        (by lcv_close) hd
  case resLoanRight =>
      intro Γ₀ Α v w α β p c f ht hd' hpc hcf hrest _ _ ih hctx hw hl hd
      subst Γ₀; subst w
      simp only [BCValueDeadBorrow, BC.LftVar.toFree?_monadLift] at hd ⊢
      exact ih rfl hw hl (hd.2 hd')
  case resBorrowRight =>
      intro Γ₀ Α v w α β p f ht hrest _ ih hctx hw hl hd
      subst Γ₀; subst w
      exact ih rfl hw hl hd
  case mutBorrow =>
      intro Γ₀ Α₀ source target α β τ_p τ'_p τ_c τ'_c
        hsource htarget hle hpromise hcurrent _
        ihPromise ihCurrent hctx hw hl hd
      subst Γ₀; subst source; subst target
      simp only [BCValueDeadBorrow, BC.LftVar.toFree?_monadLift] at hd ⊢
      intro hdead
      exact BC.Subtype.trans (hcurrent.toSubtype.to_empty_alpha (filterLe_dead_of_dead hdead))
        (BC.Subtype.trans (hd (BC.LftDead.leDead hdead hle)) hpromise.toSubtype)
  case mutLoan | shrLoan =>
      intro Γ₀ Α₀ source target α β τ τ' hsource htarget hle hinner ih hctx hw hl hd
      subst Γ₀; subst source; subst target
      exact ih rfl (by simpa only [BC.Ty.WellFormedL] using hw) (by lcv_close) hd
  case shrLoanSubsumed =>
      intro Γ₀ Α₀ v₀ v₁ α β τ τ' hsource htarget hmem hle hinner ih hctx hw hl hd
      subst Γ₀; subst v₀; subst v₁
      exact ih rfl (by simpa only [BC.Ty.WellFormedL] using hw) (by lcv_close) hd
  case mutLoanDeadLeft | shrLoanDeadLeft =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hdead hinner ih hctx hw hl hd
      subst Γ₀; subst source; subst target
      exact ih rfl (by simpa only [BC.Ty.WellFormedL] using hw) (by lcv_close) hd
  case mutLoanRight | shrLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner ih hctx hw hl hd
      subst Γ₀; subst source; subst target
      exact ih rfl hw hl hd
  case bot =>
      intro Γ₀ Α₀ source target τ τ_b hsource htarget hforget hcompat _ hctx hw hl hd
      subst Γ₀; subst source
      exact BCValueDeadBorrow_of_forgettable hD hw hl hforget
  case mutBorrowDeadRight =>
      intro Γ₀ Α₀ source target α τ_p τ_c htarget hdead hforget hcompatPromise hcompat
        hctx hw hl hd
      subst Γ₀
      exact BCValueDeadBorrow_of_forgettable hD hw hl hforget
  case shrBorrowDeadRight =>
      intro Γ₀ Α₀ source target α τ htarget hdead hforget hcompat hctx hw hl hd
      subst Γ₀
      exact BCValueDeadBorrow_of_forgettable hD hw hl hforget
  case mutLoanRightForget =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner hforget ihInner hctx hw hl hd
      subst Γ₀; subst source
      exact BCValueDeadBorrow_of_forgettable hD hw hl hforget
  case covariant | contravariant | invariant => intros; trivial

/-- A valid, nonempty declared lifetime is instantiated with a lifetime that is
    not dead. -/
theorem InstArgs.not_dead {Δ : TyVarCtx} {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {T_d : BC.TypeDecl} {hc : T_d.Consistent} {αs : List (Option Lifetime)}
    {τs : List BC.Ty} (hargs : InstArgs D Δ Γ Γv Alpha T_d αs τs) {β : Option BC.LftVar}
    (hl : BC.LftValidV (T_d.lftCtx hc) β) (hcl : BC.LftVar.ClosedIn [] β) (hne : β ≠ none) :
    ¬ BC.LftDead (Γ.kill Alpha)
      (BC.LftVar.toFree? (T_d.substLftVar (αs.map BC.LftVar.ofOpt) β)) := by
  obtain ⟨b, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hcl
  have hb := BC.LftValidV_ofOpt.mp hl
  rw [BC.TypeDecl.substLftVar_ofOpt, BC.LftVar.toFree?_ofOpt]
  rcases b with _ | a
  · exact (hne rfl).elim
  · obtain ⟨i, hi, heq⟩ :=
      List.mem_iff_getElem.mp (BC.TypeDecl.lftArg_mem (BC.LftValid_some.mp hb) hargs.1)
    rw [Option.bind_some, ← heq]
    exact hargs.2.2.1 i hi

/-- An instantiated declaration-forgettable type is dead-borrow sound: the
    lifetimes of its borrow heads instantiate declared lifetimes, which are not
    dead, and a type-variable head is instantiated with an endable argument. -/
theorem instForgettable_deadBorrow {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {T_d : BC.TypeDecl} {hc : T_d.Consistent}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hargs : InstArgs D Δ Γ Γv Alpha T_d αs τs) :
    ∀ {f : BC.Ty} {Α_d : BC.LftSet} {inside : Bool},
      BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α_d inside f →
      f.WellFormed D T_d.tyVarCtx → f.ValidLifetimes (T_d.lftCtx hc) → f.noEmptyLifetime →
      BCValueDeadBorrow D Δ (Γ.kill Alpha) (f.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) := by
  intro f
  induction f using BC.Ty.induct with
  | var a =>
      intro Α_d inside hforget hwf _ _
      have hH := hforget.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      obtain ⟨hend, hlive, hw⟩ := hargs.tyVar hc hH
      simp only [BC.Ty.substDecl]
      exact endable_live_deadBorrow hD hw.toL (BC.Ty.WellFormed.closed _ hw) hend hlive
  | mutBorrow β p c _ _ =>
      intro Α_d inside _ hwf hval hne
      rw [BC.Ty.ValidLifetimes_mutBorrow] at hval
      simp only [BC.Ty.noEmptyLifetime] at hne
      simp only [BC.Ty.substDecl, BCValueDeadBorrow]
      intro hdead
      exact absurd hdead (hargs.not_dead hval.1 (BC.Ty.WellFormed.closed _ hwf).1 hne.1)
  | resLoan α p c β fut _ _ _ =>
      intro Α_d inside _ hwf hval hne
      rw [BC.Ty.ValidLifetimes_resLoan] at hval
      simp only [BC.Ty.noEmptyLifetime] at hne
      simp only [BC.Ty.substDecl, BCValueDeadBorrow]
      have hcl := (BC.Ty.WellFormed.closed _ hwf).1
      exact ⟨fun hdead => absurd hdead (hargs.not_dead hval.1 hcl hne.1),
        fun hdead => absurd hdead (hargs.not_dead hval.1 hcl hne.1)⟩
  | resBorrow α p β fut _ _ =>
      intro Α_d inside _ hwf hval hne
      rw [BC.Ty.ValidLifetimes_resBorrow] at hval
      simp only [BC.Ty.noEmptyLifetime] at hne
      simp only [BC.Ty.substDecl, BCValueDeadBorrow]
      intro hdead
      exact absurd hdead
        (hargs.not_dead hval.2.1 (BC.Ty.WellFormed.closed _ hwf).2.2.1 hne.2.1)
  | mutLoan α τ ih =>
      intro Α_d inside hforget hwf hval hne
      have hH := hforget.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      rw [BC.Ty.WellFormed.mutLoan_iff] at hwf
      rw [BC.Ty.ValidLifetimes_mutLoan] at hval
      simp only [BC.Ty.noEmptyLifetime] at hne
      simp only [BC.Ty.substDecl, BCValueDeadBorrow]
      exact ih hH.2.1 hwf.1 hval.2 hne.2
  | shrLoan α τ ih =>
      intro Α_d inside hforget hwf hval hne
      have hH := hforget.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      rw [BC.Ty.WellFormed.shrLoan_iff] at hwf
      rw [BC.Ty.ValidLifetimes_shrLoan] at hval
      simp only [BC.Ty.noEmptyLifetime] at hne
      simp only [BC.Ty.substDecl, BCValueDeadBorrow]
      exact ih hH.2.1 hwf.1 hval.2 hne.2
  | lit _ | symbolic _ _ | ifThenElse _ _ _ _ _ | tuple _ _ | shrBorrow _ _ _ | box _ _
  | adt _ _ _ _ | cons _ _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro Α_d inside _ _ _ _
      simp only [BC.Ty.substDecl, BCValueDeadBorrow]

theorem BCValueEndableSource.deadBorrow {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Ty}
    (hsource : BCValueEndableSource D Δ Γ Γv Alpha τ)
    (hD : D.WellFormed) (hw : τ.WellFormed D Δ.toBC) (hτl : τ.Closed) :
    BCValueDeadBorrow D Δ (Γ.kill Alpha) τ := by
  rcases hsource with ⟨Α, target, hs, he, hl⟩ | ⟨Α, inside, hf⟩ | ⟨Α, target, hs, hinst⟩
  · have htc := (hs.closed_iff hD).mp hτl
    exact BCValueDeadBorrow_of_subtypeTF hD hw.toL hτl (hs.toTransFreeRec hD hw hτl htc)
      (endable_live_deadBorrow hD ((BC.Subtype.wellFormedL_iff hD hs).mp hw.toL) htc he hl)
  · exact BCValueDeadBorrow_of_forgettable hD hw.toL hτl hf
  · obtain ⟨T, T_d, hc, αs, τs, Α_d, inside, f, hd, hargs, hforget, hwff, hvalf, hnef, rfl⟩ :=
      hinst
    have htc := (hs.closed_iff hD).mp hτl
    exact BCValueDeadBorrow_of_subtypeTF hD hw.toL hτl (hs.toTransFreeRec hD hw hτl htc)
      (instForgettable_deadBorrow hD hargs hforget hwff hvalf hnef)

theorem BCValueEndableSource_pending_mutBorrow {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ_p τ_c : BC.Ty}
    (hD : D.WellFormed)
    (hw : (BC.Ty.mutBorrow α τ_p τ_c).WellFormed D Δ.toBC)
    (hl : (BC.Ty.mutBorrow α τ_p τ_c).Closed)
    (hpending : BC.LftDead (Γ.kill Alpha) α)
    (hsource :
      BCValueEndableSource D Δ Γ Γv Alpha
        (.mutBorrow α τ_p τ_c)) :
    BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ τ_c τ_p := by
  exact hsource.deadBorrow hD hw hl (by rwa [BC.LftVar.toFree?_monadLift])

theorem Env.ReorgInvariant.mutBorrow_current_pending {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v : Value}
    (hread : EnvRead Ω π
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hα₀ : ¬ BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀) :
    BC.LftDead (Γ.kill Alpha) α :=
  BC.LftDead.of_hctx (.leDead (.dead rfl hα₀)
    (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf).1)

inductive Value.EndableEvidence
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime)
    (v : Value) : Prop where
  | endable : ∀ {source : Value},
      v = source →
      source.Endable D Δ (Γ.kill Alpha) →
      EndableEvidence D Δ Γ Γv Alpha v
  /- The forgettability may be stated in any context below `kill(Γ, Α)`, such as
     `kill(Γ, Α) ∪ {hidden(Ω), ∅}`; only its BC image is lowered. -/
  | forgettable : ∀ {source : Value} {Α : BC.LftSet}
      {inside : Bool} {Γf : BC.LftCtx},
      v = source →
      BC.Ctx.Le Γf (Γ.kill Alpha) →
      Forgettable D Δ Γf Α inside source →
      EndableEvidence D Δ Γ Γv Alpha v
  | source : ∀ {source : Value},
      v = source →
      BCValueEndableSource D Δ Γ Γv Alpha source.toBC →
      EndableEvidence D Δ Γ Γv Alpha v

theorem Value.EndableEvidence.of_hasType {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {v : Value} {τ_p τ_f : BC.Ty}
    (htype : HasType D Δ (Γ.kill Alpha) Α v τ_p)
    (hfuture : BC.Subtype D Δ.toBC (Γ.kill Alpha) Α τ_p τ_f)
    (hsource : BCValueEndableSource D Δ Γ Γv Alpha τ_f) :
    v.EndableEvidence D Δ Γ Γv Alpha := by
  have hsub' :
      BC.Subtype D Δ.toBC (Γ.kill Alpha) Α v.toBC τ_f :=
    BC.Subtype.trans htype hfuture
  exact .source rfl
    (BCValueEndableSource_mono hsub' hsource)

/-- The evidence as LLBCα forgettability, kept as such, or an endable source of the BC view: the
    descents below carry the forgettability by inverting the LLBCα rules, with no round trip
    through `Forgettable.toBC` (S4, `reports/bc3-assess-s4-beta.md` §2.1). -/
theorem Value.EndableEvidence.forgettable_or_source {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γv Γw : BC.LftCtx} {Alpha : Finset Lifetime} {Α : BC.LftSet} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γw Α true)
    (hl : v.AllValidLifetimes Γv) (he : v.EndableEvidence D Δ Γ Γv Alpha) :
    (∃ (Αf : BC.LftSet) (inside : Bool) (Γf : BC.LftCtx),
      BC.Ctx.Le Γf (Γ.kill Alpha) ∧ Forgettable D Δ Γf Αf inside v) ∨
      BCValueEndableSource D Δ Γ Γv Alpha v.toBC := by
  cases he with
  | endable hv hend =>
      subst hv
      exact .inr (BCValueEndableSource_of_endable (hend.toBC hw) (toBC_allLive (hw.weak hD) hl rfl))
  | forgettable hv hle hf =>
      subst hv
      exact .inl ⟨_, _, _, hle, hf⟩
  | source hv hs =>
      subst hv
      exact .inr hs

def EndableTargetShape
    (ℓ : LoanId) (target : Value) : Prop :=
  (∃ α₀ α τ_p_0 τ_p current,
    target = .mutBorrow ℓ α₀ α τ_p_0 τ_p current) ∨
  ∃ vis α₀ α τ_f τs,
    target = .mutLoan vis ℓ α₀ α τ_f τs

def EndableTargetFact
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime)
    (ℓ : LoanId) (target : Value) : Prop :=
  (∃ α₀ α τ_p_0 τ_p current,
    target = .mutBorrow ℓ α₀ α τ_p_0 τ_p current ∧
    (BC.LftDead (Γ.kill Alpha) α →
      HasType D Δ (Γ.kill Alpha) ∅ current τ_p)) ∨
  ∃ vis α₀ α τ_f τs,
    target = .mutLoan vis ℓ α₀ α τ_f τs ∧
    BCValueEndableSource D Δ Γ Γv Alpha τ_f

theorem Value.EndableEvidence.targetFact {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γv Γw : BC.LftCtx} {Alpha : Finset Lifetime} {Α : BC.LftSet} {target : Value} {ℓ : LoanId}
    (hD : D.WellFormed) (hle : BC.Ctx.Le Γw (Γ.kill Alpha))
    (hwf : target.WellFormed D Δ Γw Α true)
    (hvalid : target.AllValidLifetimes Γv) (hevidence : target.EndableEvidence D Δ Γ Γv Alpha)
    (hshape : EndableTargetShape ℓ target) : EndableTargetFact D Δ Γ Γv Alpha ℓ target := by
  rcases hshape with ⟨α₀, α, p₀, p, current, rfl⟩ | ⟨vis, α₀, α, f, ts, rfl⟩
  · refine .inl ⟨α₀, α, p₀, p, current, rfl, ?_⟩
    intro hd
    rcases hevidence.forgettable_or_source hD hwf hvalid with ⟨Αf, inside, Γf, hle', hf⟩ | hs
    · cases hf with
      | mutBorrow htarget hsub _ =>
          injection htarget
          subst_vars
          have h := hsub.mono (hle'.kill _)
          rwa [BC.LftCtx.kill_eq_of_dead hd] at h
      | _ => simp only [reduceCtorEq] at *
    · exact BCValueEndableSource_pending_mutBorrow hD
        (by simpa only [Value.toBC] using (hwf.weak hD).toBCWF)
        (by simpa only [Value.toBC] using (hwf.weak hD).toBC_closed) hd
        (by simpa only [Value.toBC] using hs)
  · have hlatest : BCValueEndableSource D Δ Γ Γv Alpha (latestFuture f ts) := by
      rcases hevidence.forgettable_or_source hD hwf hvalid with
        ⟨Αf, inside, Γf, hle', hf⟩ | hs
      · cases hf with
        | mutLoan htarget hbc =>
            injection htarget
            subst_vars
            exact BCValueEndableSource_of_forgettable
              ((BC.Forgettable.subtype (.mutLoanRightOld (α := some _) rfl rfl (.reflOld rfl)) hbc).mono
                hle')
        | _ => simp only [reduceCtorEq] at *
      cases vis with
      | false => simpa only [Value.toBC] using hs
      | true =>
          simpa only [Value.toBC, BCValueChildSources] using
            BCValueEndableSource_childSources hD hwf.toBC (by simpa only [Value.toBC,
                BC.Ty.Closed] using (hwf.weak hD).toBC_closed) hs
    refine .inr ⟨vis, α₀, α, f, ts, rfl, ?_⟩
    exact BCValueEndableSource_mono
      (hwf.2.2.1.baseToLatest.mono hle) hlatest

/-- A folded ADT's field inherits its declared field type's endable-source
    evidence, using the actual local typing of that physical field. -/
theorem BCValueEndableSource_foldedAdt_field {Δ : TyVarCtx}
    {Γ Γv Γw : BC.LftCtx} {Alpha : Finset Lifetime}
    {T : String} {n : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {i : Nat} {Α : BC.LftSet} {allowDead : Bool}
    (hD : D.WellFormed) (hle : BC.Ctx.Le Γw (Γ.kill Alpha))
    (hwf : Value.WellFormed D Δ Γw Α
      (.adt T n cons (some (αs, θ₀)) τs vs ηs ζ φ) allowDead)
    (hcons : cons = false) (hsimple : ηs = [] ∧ ζ = none) (hi : i < vs.length)
    (hsource : BCValueEndableSource D Δ Γ Γv Alpha (.adt T αs τs))
    (hτlc : BC.Tys.ClosedIn [] τs) :
    BCValueEndableSource D Δ Γ Γv Alpha vs[i].toBC := by
  obtain ⟨rfl, rfl⟩ := hsimple
  subst hcons
  obtain ⟨T_d, hd, -, hα, hτ, -, -, hnc, hlenf, -, hhas, -, hwfArgs⟩ := hwf
  have hex : T_d.ctorExists n = [] := by
    have h := (hnc rfl).1
    simp only [List.length_nil] at h
    exact List.eq_nil_of_length_eq_zero h.symm
  have hwfAdt : BC.Ty.WellFormedL D Δ.toBC (.adt T αs τs) :=
    BC.Ty.WellFormedL.adt_iff.mpr
      ⟨⟨T_d, hd, (hα αs θ₀ rfl).1.symm.trans (length_coe αs).symm, hτ.symm⟩,
        fun τ hτ => (hwfArgs τ hτ).toL⟩
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some,
    List.map_nil] at hlenf hhas
  have hE := BC.TypeDecl.fieldTypes_of_ctorExists_nil hex αs τs []
  have hiE : i < (T_d.fieldTypesExists n αs τs []).length := by
    rw [← hlenf]; exact hi
  have hiField : i < (T_d.fieldTypes n αs τs).length := by
    rw [← hE]; exact hiE
  have htype := hhas trivial i hi hiE
  rw [List.getElem_of_eq hE] at htype
  simp only [BC.LftCtx.killOpt] at htype
  refine BCValueEndableSource_mono (htype.mono hle) ?_
  have hcs := BCValueEndableSource_childSources hD hwfAdt
    ⟨coeList_LC αs, BC.Tys.LC_iff.mpr fun τ hτ => (hwfArgs τ hτ).closed⟩ hsource
    ⟨coeList_LC αs, hτlc⟩ T_d hd n hex
  simp only [map_toFree?_coe] at hcs
  exact hcs i hiField

/-- A field of an ADT value without hidden lifetimes inherits its endable evidence: through
    the fields' endability or forgettability for a constructor application, through the
    declared field types for a folded value. -/
theorem Value.EndableEvidence.adt_field {Δ : TyVarCtx}
    {Γ Γv Γw : BC.LftCtx} {Alpha : Finset Lifetime}
    {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {i : Nat} {Α : BC.LftSet}
    (hD : D.WellFormed) (hle : BC.Ctx.Le Γw (Γ.kill Alpha))
    (hwf : (Value.adt T n cons αs τs vs ηs ζ φ).WellFormed D Δ Γw Α true)
    (hvalid : (Value.adt T n cons αs τs vs ηs ζ φ).AllValidLifetimes Γv)
    (he : (Value.adt T n cons αs τs vs ηs ζ φ).EndableEvidence D Δ Γ Γv Alpha)
    (hsimple : ηs = [] ∧ ζ = none) (hi : i < vs.length) :
    vs[i].EndableEvidence D Δ Γ Γv Alpha := by
  cases cons with
  | true =>
      cases he with
      | endable heq hend =>
          subst heq
          simp only [Value.Endable] at hend
          exact .endable rfl (hend vs[i] (List.getElem_mem hi))
      | forgettable heq hle' hf =>
          subst heq
          exact .forgettable rfl hle' (Forgettable.adt_get hf hsimple i hi)
      | source heq hs =>
          subst heq
          simp only [Value.toBC] at hs
          have hc := BCValueEndableSource_childSources hD
            (by simpa only [Value.toBC] using hwf.toBC)
            (by simpa only [Value.toBC, BC.Ty.Closed] using (hwf.weak hD).toBC_closed) hs
          simp only [BCValueChildSources] at hc
          have hci := hc i (by simpa using hi)
          simp only [List.getElem_map] at hci
          exact .source rfl hci
  | false =>
      cases αs with
      | none =>
          exfalso
          obtain ⟨T_d, hd, hshape, -⟩ := id hwf
          simp at hshape
      | some lfts =>
          obtain ⟨lfts, θ₀⟩ := lfts
          rcases he.forgettable_or_source hD hwf hvalid with ⟨Αf, inside, Γf, hle', hf⟩ | hsrc
          · exact .forgettable rfl hle' (Forgettable.adt_get hf hsimple i hi)
          simp only [Value.toBC] at hsrc
          have hτlc : BC.Tys.ClosedIn [] τs := by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwfa⟩ := id hwf
            exact BC.Tys.LC_iff.mpr fun τ hτ => (hwfa τ hτ).closed
          exact .source rfl
            (BCValueEndableSource_foldedAdt_field hD hle hwf rfl hsimple hi hsrc hτlc)

/-- The field context `Γ_f ∪ {η⃗, ζ ≤ η⃗}` of a folded value is below `K` when `Γ_f` is and `K`
    derives the anchor pairs: the extension adds no constraint `K` does not derive and kills
    nothing. -/
theorem BC.Ctx.Le.extend_anchor_le {Γf K : BC.LftCtx} {ηs : List Lifetime} {ζ : Option Lifetime}
    (hle : BC.Ctx.Le Γf K)
    (hpairs : ∀ z η, ζ = some z → η ∈ ηs → BC.LftLe K (some z) (some η)) :
    BC.Ctx.Le (Γf.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
      (⟨some ζ, some η⟩ : BC.LftOptConstraint))) K := by
  rw [BC.LftCtx.extend_eq_extendPre_of_longer (BC.anchorConstraints_longer ζ ηs)]
  refine ⟨fun ⟨u, w⟩ hc => ?_, fun x hx => hle.2 x fun hl => hx ?_⟩
  · rcases BC.LftCtx.mem_extendPre_constraints hc with hc | ⟨⟨c, hc, hu, hw⟩, -, -⟩
    · exact hle.1 _ hc
    · simp only [List.mem_flatMap, List.mem_map, Option.mem_toList] at hc
      obtain ⟨z, rfl, η, hη, rfl⟩ := hc
      cases hu
      cases hw
      exact hpairs u w rfl hη
  · exact BC.LftCtx.mem_extendPre_live.mpr (.inl hl)

/-- A field of a folded value with forgettability evidence, when the context derives its anchor
    pairs (G-7, `reports/bc3-migrate-P2.md` Round 68 §4): Forgettable-Adt's field context lies
    below `kill(Γ, Α)` (`BC.Ctx.Le.extend_anchor_le`). In particular below a bottom, whose content is
    forgettable in the anchor-closed `Γ^Ω`. -/
theorem Value.EndableEvidence.adt_field_forgettable {Δ : TyVarCtx}
    {Γ Γv Γf : BC.LftCtx} {Alpha : Finset Lifetime} {Αf : BC.LftSet} {inside : Bool}
    {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {i : Nat}
    (hle : BC.Ctx.Le Γf (Γ.kill Alpha))
    (hf : Forgettable D Δ Γf Αf inside (.adt T n cons αs τs vs ηs ζ φ))
    (hpairs : ∀ z η, ζ = some z → η ∈ ηs → BC.LftLe (Γ.kill Alpha) (some z) (some η))
    (hi : i < vs.length) :
    vs[i].EndableEvidence D Δ Γ Γv Alpha := by
  cases hf with
  | adt hv _ _ _ _ _ _ hΓh hfields =>
      cases hv
      subst hΓh
      exact .forgettable rfl (BC.Ctx.Le.extend_anchor_le hle hpairs) (hfields i hi)
  | _ => simp_all

/-- TODO(selfref): P9. A field of a folded ADT value with existential lifetimes or an anchor
    inherits its endable evidence, when the anchor `ζ^?` is dead in `K = kill(Γ, Α)`, or the fold
    is forgettable in no context below `K` (a live anchor with LLBCα forgettability is
    `Value.EndableEvidence.adt_field_forgettable`'s case, G-7; see
    `Value.EndableEvidence.readOf`). Status by disjunct (`reports/bc3-audit-pinpass.md` §3):
    * `ζ^?` dead in `K`: TRUE-candidate. The fields are typed in `kill(Γ_w, ζ^?) ≤ K`, which
      excludes the audit's counterexample (a live anchor `z`, with `&a T ≤ &z T` holding only in
      `kill(K, z)`). The existentials remain open, with no counterexample known: for the
      `endable`/`source` forms the field type is `T_d.field_types n α⃗ τ⃗ η⃗` with `η⃗` dead in `K`,
      and `BCValueChildSources` only covers `ctorExists n = []` (`BCValueInstForgettable` needs
      its lifetime arguments not dead, `InstArgs.not_dead`; substituting the
      `Forgettable-MutableBorrow` premise at a dead existential needs the declared constraints at
      `α⃗` in `K`, `LftSubstOk`); for the `forgettable` form, a live `ζ` of `Γ_f` adds `ζ ≤ η⃗`,
      which `K` does not derive.
    * `ζ^?` live in `K`, no forgettability: FALSE as stated (the audit's counterexample, with
      `η⃗` live and `ζ ≤ η⃗` in `K`: a field `MB(ℓ, d, d, &z T, &z T, SB(a))`, `d` and `a` dead,
      typed only in `kill(K, z)`). Off bottoms `anchors_dead` excludes it, and below a bottom
      the bottom's forgettability in `Γ^Ω` reaches the fold along forgettability steps (G-7); the
      residue is a live-anchored fold below the content of a pinned mutable borrow (initial
      lifetime live) or a var payload, below a bottom (`reports/bc3-migrate-P2.md` Round 68 §2,
      `Value.PinnedAnchoredAt`).
    Missing: the endable source of a declared field type at dead existentials, and per-read
    anchor facts (`anchors_dead`, the bottom's forgettability) at the callers of
    `Value.EndableEvidence.readOf`, which only assume `Env.WellFormed`. -/
theorem Value.EndableEvidence.adt_field_selfref {Δ : TyVarCtx}
    {Γ Γv Γw : BC.LftCtx} {Alpha : Finset Lifetime}
    {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {i : Nat} {Α : BC.LftSet}
    (hD : D.WellFormed) (hle : BC.Ctx.Le Γw (Γ.kill Alpha))
    (hwf : (Value.adt T n cons αs τs vs ηs ζ φ).WellFormed D Δ Γw Α true)
    (hvalid : (Value.adt T n cons αs τs vs ηs ζ φ).AllValidLifetimes Γv)
    (he : (Value.adt T n cons αs τs vs ηs ζ φ).EndableEvidence D Δ Γ Γv Alpha)
    (hfold : ¬ (ηs = [] ∧ ζ = none))
    (hζ : BC.LftDead (Γ.kill Alpha) ζ ∨ ¬ ∃ (Αf : BC.LftSet) (inside : Bool) (Γf : BC.LftCtx),
      BC.Ctx.Le Γf (Γ.kill Alpha) ∧ Forgettable D Δ Γf Αf inside (.adt T n cons αs τs vs ηs ζ φ))
    (hi : i < vs.length) :
    vs[i].EndableEvidence D Δ Γ Γv Alpha := by
  sorry

/-- The anchor pairs of a fold read from `Ω` whose anchor is live in `K` are derived by `K` when
    `Γ^Ω ≤ K` (`Env.anchorClosed_of_mem`). -/
theorem EnvRead.anchor_lftLe {Ω : Env} {K : BC.LftCtx} (hcl : BC.Ctx.Le (Env.hctx K Ω) K)
    {π : Path} {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (henv : EnvRead Ω π (.adt T n cons αs τs vs ηs ζ φ)) (hζ : ¬ BC.LftDead K ζ) :
    ∀ z η, ζ = some z → η ∈ ηs → BC.LftLe K (some z) (some η) := by
  rintro z η rfl hη
  have hz : z ∈ K.live := by
    by_contra hn
    exact hζ (.dead rfl hn)
  cases henv with
  | base hlook hread =>
      obtain ⟨b, hm⟩ := Env.mem_bindings_of_lookup hlook
      have hac := (Env.anchorClosed_of_mem (Γ := K) hm).read hread
      exact hcl.1 _ (hac ηs z (by simp [Value.folds])
        ((Env.hctx_live_mem_iff _ _ _).2 (.inl hz)) η hη)

/-! ### Carrying the endable evidence down a read

Ordinary mutable-borrow descent carries `Value.EndableEvidence`
unconditionally. A cyclic mutable borrow supplies the erased current's
evidence through its stored current type:

* at a pending mutable borrow, `Value.Endable` yields `v_c.Endable` directly;
* at a cyclic mutable borrow, whose retained value is invisible to BC, the
  stored current type `τ_c` carries the evidence and `Value.WellFormed` types
  the retained value at it.

Correspondingly `BCValueChildSources`' mutable-borrow clause is the plain
`BCValueEndableSource τ_c`, with no `∨ Γ' ⊢ τ_c ≤ τ_p` escape hatch. -/

theorem Value.EndableEvidence.readOf {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env}
    (hwfK : Env.WellFormed D Δ (Γ.kill Alpha) Ω true) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    {Γw : BC.LftCtx} (hle : BC.Ctx.Le Γw (Γ.kill Alpha))
    (hfr : Γw.frozen ⊆ (Γ.kill Alpha).frozen)
    (hcl : BC.Ctx.Le (Env.hctx (Γ.kill Alpha) Ω) (Γ.kill Alpha))
    {source target : Value} {π : Path} {Α : BC.LftSet}
    (henv : EnvRead Ω π source)
    (hwf : source.WellFormed D Δ Γw Α true)
    (hvalid : source.AllValidLifetimes Γv)
    (hevidence : source.EndableEvidence D Δ Γ Γv Alpha)
    {P : PathElems} (hread : Read source P target) :
    target.EndableEvidence D Δ Γ Γv Alpha := by
  have hDw := hwfK.declsWf
  induction hread generalizing π Α with
  | @ifThenElse source current target s b τ_i_0 τ P Q hv hP hi ih =>
      subst hv; subst hP
      rcases hevidence.forgettable_or_source hwfK.declsWf hwf hvalid with
        ⟨Αf, inside, Γf, hle', hf⟩ | hsource
      · cases hf with
        | ifThenElse htarget hc _ =>
            injection htarget
            subst_vars
            exact ih (henv.append (.ifThenElse rfl rfl (.base rfl rfl))) hwf.1 hvalid.1
              (.forgettable rfl hle' hc)
        | _ => simp only [reduceCtorEq] at *
      have hchildren := BCValueEndableSource_childSources
        hwfK.declsWf hwf.toBC (by simpa only [Value.toBC, BC.Ty.Closed] using
            (hwf.weak hwfK.declsWf).toBC_closed) hsource
      refine ih (henv.append (.ifThenElse rfl rfl (.base rfl rfl)))
        hwf.1 hvalid.1 (.source rfl ?_)
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BCValueChildSources] at hchildren
          exact hchildren.2
      | true =>
          simp only [Value.toBC, ↓reduceIte, BCValueChildSources] at hchildren
          exact hchildren.1
  | @resLoan source result current res vis ℓ a₀ b₀ α β p f ts P Q hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.resLoan rfl rfl (.base rfl rfl))
      refine ih henv' hwf.2.2.2.1 hvalid.2.2.2.2.1 ?_
      cases res with
      | false => exact .forgettable rfl hle ((hwf.2.2.2.2.2.2.2.1 rfl).2.2)
      | true =>
          rcases hevidence.forgettable_or_source hwfK.declsWf hwf hvalid with
            ⟨Αf, inside, Γf, hle', hf⟩ | hs
          · cases hf with
            | resLoan htarget _ hfc _ =>
                injection htarget
                subst_vars
                exact .forgettable rfl hle' hfc
            | _ => simp only [reduceCtorEq] at *
          have hc := BCValueEndableSource_childSources hwfK.declsWf hwf.toBC (by simpa
              only [Value.toBC, BC.Ty.Closed] using (hwf.weak
              hwfK.declsWf).toBC_closed) hs
          simp only [Value.toBC, BCValueChildSources] at hc
          exact .source rfl hc.1
  | cyclicResLoan hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.cyclicResLoan rfl rfl (.base rfl rfl))
      exact ih henv' hwf.2.2.2.1 hvalid.2.2.2.1
        (.forgettable rfl hcl
          (hwfK.crlCurrentForgettable_hctx henv))
  | @activatedResLoan source result current α β p c f P Q hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.activatedResLoan rfl rfl (.base rfl rfl))
      rcases hevidence.forgettable_or_source hwfK.declsWf hwf hvalid with
        ⟨Αf, inside, Γf, hle', hf⟩ | hs
      · cases hf with
        | activatedResLoan htarget _ hfl =>
            injection htarget
            subst_vars
            exact ih henv' hwf.2.2.1 hvalid.2.2.1 (.forgettable rfl hle' hfl)
        | _ => simp only [reduceCtorEq] at *
      have hm := BC.Ty.WellFormed.resLoan_iff.mp hwf.2.1
      have hbc : BC.Subtype D Δ.toBC (Γ.kill Alpha) Α
          (.mutLoan β f) (.resLoan α p c β f) :=
        .resLoanDeadRight rfl rfl (by decide) (hle.lftDead hwf.1) hm.1 (hm.1.symm.trans hm.2.1)
      exact ih henv' hwf.2.2.1 hvalid.2.2.1
        (.of_hasType (hwf.2.2.2.mono hle) hbc
          (by simpa only [Value.toBC] using hs))
  | @activatedResBorrow source result current α β p f P Q hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.activatedResBorrow rfl rfl (.base rfl rfl))
      rcases hevidence.forgettable_or_source hwfK.declsWf hwf hvalid with
        ⟨Αf, inside, Γf, hle', hf⟩ | hs
      · cases hf with
        | activatedResBorrow htarget _ hfb =>
            injection htarget
            subst_vars
            exact ih henv' hwf.2.1 hvalid.2.2.1 (.forgettable rfl hle' hfb)
        | _ => simp only [reduceCtorEq] at *
      have hbc : BC.Subtype D Δ.toBC (Γ.kill Alpha) Α
          (.mutBorrow β f p) (.resBorrow α p β f) :=
        .trans (.resBorrowRight (α := none) rfl rfl)
          (.resBorrow rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl))
      exact ih henv' hwf.2.1 hvalid.2.2.1
        (.of_hasType (hwf.2.2.mono hle) hbc
          (by simpa only [Value.toBC] using hs))
  | base hP htarget =>
      subst_vars
      exact hevidence
  | var hvalue hP hinner ih =>
      subst_vars
      obtain ⟨_, _, hwfInner, _, hfrozen, _⟩ := hwf
      have henv' := henv.append
        (Read.var rfl rfl (Read.base rfl rfl))
      refine ih henv' hwfInner hvalid ?_
      exact .endable rfl
        (Value.Endable.of_wellFormed_frozen
          (fun γ hmem => by
            have hmem' : γ ∈ (Γ.kill Alpha).frozen := hfr hmem
            exact (Finset.mem_filter.mp hmem').1)
          hwfInner hfrozen hgroup)
  | derefBox hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.derefBox rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf hvalid ?_
      · cases hevidence with
        | endable heq hend =>
            subst_vars
            exact .endable rfl (by
              simpa only [Value.Endable] using hend)
        | forgettable heq hle' hforget =>
            subst_vars
            cases hforget with
            | box htarget hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hle' hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            exact .source rfl (by
              simpa [Value.toBC, BCValueChildSources] using
                BCValueEndableSource_childSources hwfK.declsWf
                   (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                       BC.Ty.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
                       hsource)
  | @derefMutBorrow v target k α₀ α τ_p_0 τ_p current
      projs Pi hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf.2.2.2.1 hvalid.2.2.2.2 ?_
      · cases hevidence with
        | endable heq hend =>
            subst_vars
            /- `Value.Endable` always carries the endability of the current
               value, so the pending case does not have to go through the
               promised type. -/
            simp only [Value.Endable] at hend
            exact .endable rfl hend.2
        | forgettable heq hle' hforget =>
            subst_vars
            cases hforget with
            | mutBorrow htarget hsub hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hle' hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            have hwhole :
                BCValueEndableSource D Δ Γ Γv Alpha
                  (.mutBorrow α τ_p current.toBC) := by
              simpa [Value.toBC] using hsource
            exact .source rfl
              (BCValueEndableSource_mutBorrow_current
                hwfK.declsWf
                (by simpa only [Value.toBC] using hwf.toBC)
                (by simpa only [Value.toBC, BC.Ty.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
 hwhole)
  | @cyclicMutBorrow v target v_c k Α_c β σ_p_0 σ_p σ_c_0 σ_c projs Pi
      hvalue hP hinner ih =>
      /- `Read-CyclicMutableBorrow`: BC does not see the retained value, but the
         borrow *stores* its current type `σ_c`, `Value.WellFormed` types the
         retained value at it, and each of the three forms of evidence at the
         borrow yields an endable source for `σ_c` — endability because
         `Value.Endable`'s clause is BC's own on the projection, whose recursion
         into the current type is unconditional; forgettability because
         `Forgettable-CyclicMutableBorrow` states its obligation directly on
         `σ_c`; and an endable source because BC's projection is
         `mut_borrow β σ_p σ_c`. -/
      subst_vars
      have henv' := henv.append
        (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))
      have hcurrentSource : BCValueEndableSource D Δ Γ Γv Alpha σ_c := by
        cases hevidence with
        | endable heq hend =>
            subst_vars
            simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at hend
            exact Or.inl ⟨∅, σ_c, .reflOld rfl, (BC.Ty.Endable_mutBorrow.mp hend).2,
              hvalid.2.2.2.2.2.1⟩
        | forgettable heq hle' hforget =>
            subst_vars
            cases hforget with
            | cyclicMutBorrow htarget hsub hforgetInner =>
                injection htarget
                subst_vars
                exact BCValueEndableSource_of_forgettable (hforgetInner.mono hle')
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            exact BCValueEndableSource_mutBorrow_current
              hwfK.declsWf
              (by simpa only [Value.toBC] using hwf.toBC)
              (by simpa only [Value.toBC, BC.Ty.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
              (by simpa [Value.toBC] using hsource)
      exact ih henv' hwf.2.2.2.1 hvalid.2.2.2.2.2.2
        (Value.EndableEvidence.of_hasType (hwf.2.2.1.mono hle) (BC.SubtypeM.reflOld rfl)
          hcurrentSource)
  | pinnedMutBorrow hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.pinnedMutBorrow rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf.2.2.2.1 hvalid.2.2.2.2.2
        (Value.EndableEvidence.of_hasType (hwf.2.2.1.mono hle) (BC.SubtypeM.reflOld rfl) ?_)
      cases hevidence with
      | endable heq hend =>
          subst_vars
          simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at hend
          exact Or.inl ⟨∅, _, .reflOld rfl, BC.Ty.Endable_mutBorrow.mp hend |>.2,
            hvalid.2.2.2.2.1⟩
      | forgettable heq hle' hforget =>
          subst_vars
          cases hforget with
          | pinnedMutBorrow htarget hsub hforgetInner =>
              injection htarget
              subst_vars
              exact BCValueEndableSource_of_forgettable (hforgetInner.mono hle')
          | _ => simp only [reduceCtorEq] at *
      | source heq hsource =>
          subst_vars
          exact BCValueEndableSource_mutBorrow_current
            hwfK.declsWf
            (by simpa [Value.toBC] using hwf.toBC)
            (by simpa [Value.toBC, BC.Ty.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
            (by simpa [Value.toBC] using hsource)
  | virtualMutLoan hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.1 hvalid.2.2.1
        (.forgettable rfl hle hwf.2.2.2.2.1)
  | fakeMutLoan hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.fakeMutLoan rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf hvalid.2 ?_
      · cases hevidence with
        | endable heq hend =>
            subst_vars
            exact .endable rfl (by
              simpa only [Value.Endable] using hend)
        | forgettable heq hle' hforget =>
            subst_vars
            cases hforget with
            | fakeMutLoan htarget hallow hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hle' hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            exact .source rfl (by
              simpa [Value.toBC, BCValueChildSources] using
                BCValueEndableSource_childSources hwfK.declsWf
                   (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                       BC.Ty.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
                       hsource)
  | bot hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.bot rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.2.2.1 hvalid
        (.forgettable rfl hle hwf.1)
  | deadMutBorrow hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.deadMutBorrow rfl rfl (Read.base rfl rfl))
      have hw := hwf.2.2.2.2.2.2.2
      exact ih henv' hw.2.2 hvalid.2.2.2.2.2
        (.forgettable rfl hle hw.1)
  | deadShrBorrow hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.deadShrBorrow rfl rfl (Read.base rfl rfl))
      have hw := hwf.2.2.2.2
      exact ih henv' hw.2.2 hvalid.2.2.2
        (.forgettable rfl hle hw.1)
  | @shrLoan _ _ _ vis _ _ _ _ hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf.2 hvalid.2 ?_
      · cases hevidence with
        | endable heq hend =>
            subst_vars
            exact .endable rfl (by
              simpa only [Value.Endable] using hend)
        | forgettable heq hle' hforget =>
            subst_vars
            cases hforget with
            | shrLoan htarget hallow hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hle' hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            refine .source rfl ?_
            cases vis with
            | true =>
                simpa [Value.toBC, BCValueChildSources] using
                  BCValueEndableSource_childSources
                    hwfK.declsWf
                    (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                        BC.Ty.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
                        hsource
            | false =>
                simpa only [Value.toBC] using hsource
  | @fieldTuple _ _ component values index _ Q
      hvalue hlookup hP hinner ih =>
      subst hvalue
      have henv' := henv.append
        (Read.fieldTuple rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hwfComponent := Values.WellFormed.get hwf index hi
      have hvalidComponent :=
        Values.AllValidLifetimes.get hvalid index hi
      rw [hget] at hwfComponent hvalidComponent
      refine ih henv' hwfComponent hvalidComponent ?_
      · cases hevidence with
        | endable heq hend =>
            have hendTuple :
                (Value.tuple values).Endable
                  D Δ (Γ.kill Alpha) :=
              heq.symm ▸ hend
            simp only [Value.Endable] at hendTuple
            exact .endable rfl
              (by
                have hcomponent :=
                  Values.Endable.get hendTuple index hi
                rwa [hget] at hcomponent)
        | forgettable heq hle' hforget =>
            subst heq
            have hforgetComponent :=
              hforget.tuple_get index hi
            rw [hget] at hforgetComponent
            exact .forgettable rfl hle' hforgetComponent
        | source heq hsource =>
            have hsourceTuple :
                BCValueEndableSource D Δ Γ Γv Alpha
                  (Value.tuple values).toBC :=
              heq.symm ▸ hsource
            exact .source rfl
              (by
                have hs :=
                  BCValueEndableSource_childSources hwfK.declsWf
                     (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                         BC.Ty.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
                         hsourceTuple
                simp only [Value.toBC, BCValueChildSources] at hs
                have hcomponentSource :=
                  hs index (by simpa using hi)
                simpa only [List.getElem_map, hget] using
                  hcomponentSource)
  | @fieldAdt _ _ component T n consFlag αs τs values ηs ζ φ index _ Q
      hvalue hlookup hP hinner ih =>
      subst hvalue
      have henv' := henv.append
        (Read.fieldAdt rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hwfComponent := Values.WellFormed.get hwf.adt_values index hi
      have hvalidFields : Values.AllValidLifetimes Γv values := by
        cases αs with
        | none => simpa only [Value.AllValidLifetimes] using hvalid.2
        | some lfts =>
            simp only [Value.AllValidLifetimes] at hvalid
            exact hvalid.2.2.2.2
      have hvalidComponent :=
        Values.AllValidLifetimes.get hvalidFields index hi
      rw [hget] at hwfComponent hvalidComponent
      refine ih henv' hwfComponent hvalidComponent ?_
      rw [← hget]
      by_cases hsimple : ηs = [] ∧ ζ = none
      · exact Value.EndableEvidence.adt_field hDw hle hwf hvalid hevidence hsimple hi
      by_cases hforg : ¬ BC.LftDead (Γ.kill Alpha) ζ ∧
          ∃ (Αf : BC.LftSet) (inside : Bool) (Γf : BC.LftCtx), BC.Ctx.Le Γf (Γ.kill Alpha) ∧
            Forgettable D Δ Γf Αf inside (.adt T n consFlag αs τs values ηs ζ φ)
      · obtain ⟨hlive, Αf, inside, Γf, hle', hf⟩ := hforg
        exact Value.EndableEvidence.adt_field_forgettable hle' hf
          (henv.anchor_lftLe hcl hlive) hi
      · refine Value.EndableEvidence.adt_field_selfref hDw hle hwf hvalid hevidence hsimple ?_ hi
        by_cases hd : BC.LftDead (Γ.kill Alpha) ζ
        · exact .inl hd
        · exact .inr fun h => hforg ⟨hd, h⟩

/-- `Value.EndableEvidence.readOf` from the phase invariant. -/
theorem Env.ReorgInvariant.read_endableEvidence {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {Γw : BC.LftCtx} (hle : BC.Ctx.Le Γw (Γ.kill Alpha))
    (hfr : Γw.frozen ⊆ (Γ.kill Alpha).frozen)
    (hcl : BC.Ctx.Le (Env.hctx (Γ.kill Alpha) Ω) (Γ.kill Alpha))
    {source target : Value} {π : Path} {Α : BC.LftSet}
    (henv : EnvRead Ω π source)
    (hwf : source.WellFormed D Δ Γw Α true)
    (hvalid : source.AllValidLifetimes Γv)
    (hevidence : source.EndableEvidence D Δ Γ Γv Alpha)
    {P : PathElems} (hread : Read source P target) :
    target.EndableEvidence D Δ Γ Γv Alpha :=
  Value.EndableEvidence.readOf hinv.wellFormed hinv.group hle hfr hcl henv hwf hvalid hevidence hread

theorem extend_nil_frozen_subset (Γ : BC.LftCtx) (X : List Lifetime) :
    (Γ.extend X []).frozen ⊆ Γ.frozen :=
  fun _ h => by rwa [BC.LftCtx.extend_nil_frozen] at h

/-- `Env.AllValidLifetimes.read`, in `Env.hctx Γ Ω` (body-independent). -/
theorem Env.AllValidLifetimes.read_hctx {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.AllValidLifetimes Γ Ω) {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    v.AllValidLifetimes (Env.hctx Γ Ω) :=
  id (Value.AllValidLifetimes.hctx_iff.mpr (h.read hread))

/-- The anchor chain of a lifetime that is not hidden is empty: the last pair `ζ ≤ α₀` of a chain
    has `α₀` hidden (body-independent, through the glue `Env.chain_map_of_chain`). -/
theorem Env.notMem_chain_of_not_hidden {Ω : Env} {α₀ : Lifetime} (h : α₀ ∉ Ω.hidden)
    (η : Lifetime) : η ∉ Env.chain Ω α₀ := by
  intro hη
  have hc : ∀ y ∈ Env.chain Ω α₀, (fun _ => α₀) y ∈ Env.chain Ω ((fun _ => α₀) α₀) := by
    intro y hy
    exfalso
    cases Env.mem_chain.mp hy with
    | single hs => exact h (Env.mem_hidden_of_mem_anchors hs.1)
    | tail _ hs => exact h (Env.mem_hidden_of_mem_anchors hs.1)
  exact h (List.mem_toFinset.mp
    (Env.chain_subset_hidden Ω α₀ (Env.chain_map_of_chain (σ := fun _ => α₀) hc η hη)))

/-- Killing `Α ∖ hidden(Ω)` in `Env.hctx Γ Ω` gives `Ξh = Env.hctx (kill(Γ, Α)) Ω` (I7,
    `Env.hctx_killSet_filter`). -/
theorem Env.ReorgInvariant.killSet_hidden {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) :
    (Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)) =
      Env.hctx (Γ.kill Alpha) Ω :=
  Env.hctx_killSet_filter (Env.HiddenWfEnd.not_live hinv.hiddenWf) hinv.group

/-- An environment well formed in `Γ` is so in its own `Env.hctx Γ Ω` (body-independent). -/
theorem Env.WellFormed.hctx_self' {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {ad : Bool} (h : Env.WellFormed D Δ Γ Ω ad) (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) :
    Env.WellFormed D Δ (Env.hctx Γ Ω) Ω ad :=
  h.congr_hctx (Env.hctx_idem Γ Ω).symm
    (TyVarCtx.WellFormed.hctx_of_declsWf h.declsWf hX h.tyVarsWf)

/-! ### The endable evidence in `Ξh`

The schedule decides and types its steps in `Ξh = kill(Γ, Α) ∪ {hidden(Ω), ∅}`, where
`endable_dying` is also checked. `Ξh` is the kill of `Γ ∪ {hidden(Ω), ∅}` at `Α ∖ hidden(Ω)`
(`Env.ReorgInvariant.killSet_hidden`), so the endable evidence is stated at that instantiation.
Its sources: the forgettability of the anonymous bindings and of the contents of forgettability
sources, both in `Ξh`; the endability of the named bindings of the current frame, whose BC views
mention no hidden lifetime (`hidden_wf_end`), so that it holds in `Ξh` as in `kill(Γ, Α)`; and
the covers of `Value.HardCovered`, stated in `Ξh`. -/

/-- `NoOutliveFrozen` at the instantiation of `Ξh`. -/
theorem Env.ReorgInvariant.groupH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) :
    BC.NoOutliveFrozen (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden)) := by
  intro α hα
  rw [hinv.killSet_hidden]
  rcases Env.mem_hctx_frozen hα with h | h
  · exact (Env.hctx_live_mem_iff _ _ _).2 (.inl (hinv.group α h))
  · exact (Env.hctx_live_mem_iff _ _ _).2 (.inr h)

/-- Environment well-formedness at the instantiation of `Ξh`. -/
theorem Env.ReorgInvariant.wellFormedHK {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) :
    Env.WellFormed D Δ ((Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden))) Ω true := by
  rw [hinv.killSet_hidden]
  exact hinv.wellFormed.hctx_self' (Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha)

/-- The endable evidence in `Ξh` carried down a read. -/
theorem Env.ReorgInvariant.read_evidenceH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {π : Path} {source target : Value}
    (henv : EnvRead Ω π source)
    (hev : source.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
      (Alpha.filter (· ∉ Ω.hidden)))
    {P : PathElems} (hread : Read source P target) :
    target.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
      (Alpha.filter (· ∉ Ω.hidden)) :=
  Value.EndableEvidence.readOf hinv.wellFormedHK hinv.groupH
    (by rw [hinv.killSet_hidden]; exact BorrowCheck.BC.Ctx.Le.refl _)
    (by rw [hinv.killSet_hidden])
    (by rw [hinv.killSet_hidden]; exact Env.hctx_le_of_eq (Env.hctx_idem _ _)) henv
    (Env.wellFormed_read_at hinv.wellFormed.bindingsWf henv hinv.wellFormed.declsWf)
    (hinv.allValid.read_hctx henv) hev hread

/-- The content of a forgettability source (a `⊥`, a virtual mutable loan, a cyclic reserved loan,
    a reserved loan no longer reserved) has endable evidence in `Ξh`: its forgettability. -/
theorem Env.ReorgInvariant.forgetSource_evidenceH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {π : Path} {v c : Value} {e : PathElem}
    (hr : EnvRead Ω π v) (hc : v.forgetSourceAt e = some c) :
    c.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
      (Alpha.filter (· ∉ Ω.hidden)) := by
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf
  obtain ⟨Α', inside, hf⟩ := hw.forgetSource hc
  exact .forgettable rfl (by rw [hinv.killSet_hidden]; exact BorrowCheck.BC.Ctx.Le.refl _) hf

/-- A cover of `Value.HardCovered` (an endable source or the forgettability of a BC view, both
    in `Ξh`) is an endable source in `Ξh`. -/
theorem Env.ReorgInvariant.coverSourceH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {τ : BC.Ty}
    (hcov : (∃ T, BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅ τ T ∧
        T.Endable D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∧
        T.ValidLifetimes (Env.hctx (Γ.kill Alpha) Ω)) ∨
      ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) Α inside τ) :
    BCValueEndableSource D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
      (Alpha.filter (· ∉ Ω.hidden)) τ := by
  unfold BCValueEndableSource
  rw [hinv.killSet_hidden]
  rcases hcov with ⟨T, hs, he, hv⟩ | ⟨Α, inside, hf⟩
  · refine Or.inl ⟨∅, T, hs, he, hv.mono fun a ha => ?_⟩
    rcases (Env.hctx_live_mem_iff _ _ a).1 ha with h | h
    · exact (Env.hctx_live_mem_iff _ _ _).2 (.inl (Finset.mem_filter.mp h).1)
    · exact (Env.hctx_live_mem_iff _ _ a).2 (Or.inr h)
  · exact Or.inr (Or.inl ⟨Α, inside, hf⟩)

/-- A named binding of the current frame endable in `Ξ` (the phase invariant) is endable in
    `Ξh`. -/
theorem Env.ReorgInvariant.endable_namedH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {r : Value}
    (hend : r.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω)) :
    r.Endable D Δ ((Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden))) := by
  rw [hinv.killSet_hidden]
  exact hend

/-- The evidence below a node covered in `Ξh` by an endable source or by the forgettability of
    its BC view, carried down. -/
theorem Env.ReorgInvariant.cover_evidenceH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {π : Path} {w target : Value}
    {P : PathElems} (hr : EnvRead Ω π w) (hread : Read w P target)
    (hcov : (∃ T, BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅ w.toBC T ∧
        T.Endable D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∧
        T.ValidLifetimes (Env.hctx (Γ.kill Alpha) Ω)) ∨
      ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) Α inside
        w.toBC) :
    target.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
        (Alpha.filter (· ∉ Ω.hidden)) :=
  hinv.read_evidenceH hr (.source rfl (hinv.coverSourceH hcov)) hread

/-- The evidence in `Ξh` below a root covered by endable sources (`Value.HardCovered`):
    following the read, the first cover met gives the evidence, lifted to `Ξh`, and the content
    of a forgettability source has its own; the target cannot be met before, since its head has a
    dying hard lifetime. -/
theorem Env.ReorgInvariant.hardCovered_evidenceH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {P : PathElems} :
    ∀ {pos : Nat} {π : PathElems} {root target : Value},
      EnvRead Ω ⟨pos, π⟩ root →
      root.HardCovered D Δ (Env.hctx (Γ.kill Alpha) Ω) →
      Read root P target →
      ¬ target.HardHeadLive (Env.hctx (Γ.kill Alpha) Ω) →
      target.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
          (Alpha.filter (· ∉ Ω.hidden)) ∨
        target.KillStepCovered D Δ (Env.hctx (Γ.kill Alpha) Ω) := by
  induction P with
  | nil =>
      intro pos π root target henv hcov hread hhard
      have heq : target = root := by
        cases hread with
        | base _ h => exact h
        | var _ hP | derefBox _ hP | derefMutBorrow _ hP | cyclicMutBorrow _ hP
        | pinnedMutBorrow _ hP
        | virtualMutLoan _ hP | fakeMutLoan _ hP | bot _ hP | deadMutBorrow _ hP
        | deadShrBorrow _ hP | shrLoan _ hP
        | activatedResBorrow _ hP | resLoan _ hP | activatedResLoan _ hP
        | cyclicResLoan _ hP | fieldTuple _ _ hP | fieldAdt _ _ hP
        | ifThenElse _ hP => cases hP
      subst heq
      cases hcov with
      | source hsub hend hvalid =>
          exact .inl (hinv.cover_evidenceH henv hread (.inl ⟨_, hsub, hend, hvalid⟩))
      | forgettable hf => exact .inl (hinv.cover_evidenceH henv hread (.inr ⟨_, _, hf⟩))
      | node hh _ => exact absurd hh hhard
      | killStep hv hk hw => exact .inr (.inl ⟨_, _, _, _, _, _, hv, hk, hw⟩)
      | resKillStep hv hk hf =>
          exact .inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, hv, hk, hf⟩))
      | cyclicResKillStep hv hk hf =>
          exact .inr (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, hv, hk, hf⟩))
  | cons e Q ih =>
      intro pos π root target henv hcov hread hhard
      obtain ⟨c, hc, hrest⟩ := Read.cons_iff.mp hread
      have henvc : EnvRead Ω ⟨pos, π ++ [e]⟩ c :=
        henv.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
      cases hcov with
      | source hsub hend hvalid =>
          exact .inl (hinv.cover_evidenceH henv hread (.inl ⟨_, hsub, hend, hvalid⟩))
      | forgettable hf => exact .inl (hinv.cover_evidenceH henv hread (.inr ⟨_, _, hf⟩))
      | node _ hch =>
          cases hs : root.forgetSourceAt e with
          | some c' =>
              have hcc : root.childAt e = some c' := Value.childAt_of_forgetSourceAt hs
              rw [hc] at hcc
              cases hcc
              exact .inl (hinv.read_evidenceH henvc (hinv.forgetSource_evidenceH henv hs) hrest)
          | none => exact ih henvc (hch e c hc) hrest hhard
      | killStep hv _ hw =>
          subst hv
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih henvc hw hrest hhard
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | resKillStep hv _ _ =>
          subst hv
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | cyclicResKillStep hv _ _ =>
          subst hv
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-! ### Outer frames

The reference's `endable(D, Δ, Γ, Α, Ω)` reads the current frame only, and BC checks nothing of
the caller memory; `endable_dying` reads every frame. A hard head of an outer frame dies only when
its initial lifetime was hidden at the call and revealed by the callee
(`reports/bc3-callerloan-reveal.md`). Every BC step taking a live loan out of BC's view checks
the forgettability of a type containing it, which LLBCα keeps in the local well-formedness of the
forgettability sources (`⊥`, virtual mutable loan, cyclic reserved loan, reserved loan no longer
reserved): below them, a named binding of an outer frame is covered by that forgettability. -/

theorem Value.ForgetFreeAlong.snoc :
    ∀ {v u : Value} {Q : PathElems} {e : PathElem}, Read v Q u → v.ForgetFreeAlong Q →
      u.forgetSourceAt e = none → v.ForgetFreeAlong (Q ++ [e])
  | v, u, [], e, hr, _, hs => by
      obtain rfl : u = v := Read.det hr (.base rfl rfl)
      exact ⟨hs, fun _ _ => trivial⟩
  | v, u, e' :: Q, e, hr, hf, hs => by
      obtain ⟨c, hc, hrest⟩ := Read.cons_iff.mp hr
      refine ⟨hf.1, fun c' hc' => ?_⟩
      rw [hc] at hc'
      cases hc'
      exact Value.ForgetFreeAlong.snoc hrest (hf.2 c hc) hs

/-- A kill-step cover is a cover. -/
theorem Value.KillStepCovered.hardCovered {Δ : TyVarCtx} {Γh : BC.LftCtx} {v : Value}
    (h : v.KillStepCovered D Δ Γh) : v.HardCovered D Δ Γh := by
  rcases h with ⟨_, _, _, _, _, _, hv, hk, hw⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, hv, hk, hf⟩ | ⟨_, _, _, _, _, _, _, _, _, hv, hk, hf⟩
  · exact .killStep hv hk hw
  · exact .resKillStep hv hk hf
  · exact .cyclicResKillStep hv hk hf

/-- **EST, dead-view part** (design v16 §6.6 Step 2a, Round 25): a mutable borrow below the root
    of an anonymous binding, or of a named current-frame binding endable in the phase context, has
    its content typed in `Ξh` at its promised type once its view is dead in `Ξh` (`∅` included).
    The endable evidence of the root (its forgettability, or its endability) is carried down the
    read (`Value.EndableEvidence.readOf`, through every typed container) to the borrow, whose dead
    clause it is (`Value.EndableEvidence.targetFact`). -/
theorem Env.ReorgInvariant.deadView_hasType {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {pos : Nat} {b : BC.Binder} {root : Value}
    (hget : Ω.bindings[pos]? = some (b, root))
    (hroot : b = .anon ∨ (pos < Ω.curFrame.bindings.length ∧
      root.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω)))
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hd : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α) :
    HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ w τ_p := by
  have hDw := hinv.wellFormed.declsWf
  have hmem : (b, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hlook : Ω.lookup pos = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨pos, []⟩ root := .base hlook (.base rfl rfl)
  have hev : root.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
      (Alpha.filter (· ∉ Ω.hidden)) := by
    rcases hroot with rfl | ⟨-, hend⟩
    · exact .forgettable rfl
        (by rw [hinv.killSet_hidden]; exact BorrowCheck.BC.Ctx.Le.refl _)
        (hinv.anonDroppable (b := .anon) (v := root) hmem rfl)
    · exact .endable rfl (hinv.endable_namedH hend)
  have henvT : EnvRead Ω ⟨pos, P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hlook hr
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf henvT hDw
  rcases (hinv.read_evidenceH hrootRead hev hr).targetFact hDw
      (by rw [hinv.killSet_hidden]; exact BorrowCheck.BC.Ctx.Le.refl _) hw
      (hinv.allValid.read_hctx henvT) (.inl ⟨α₀, α, τ_p_0, τ_p, w, rfl⟩) with
    ⟨α₀', α', p₀', p', c', heq, hfact⟩ | ⟨_, _, _, _, _, heq, -⟩
  · injection heq with h1 h2 h3 h4 h5 h6
    subst h2 h3 h4 h5 h6
    rw [hinv.killSet_hidden] at hfact
    exact hfact hd
  · cases heq

end BorrowCheck.LLBCA

end
