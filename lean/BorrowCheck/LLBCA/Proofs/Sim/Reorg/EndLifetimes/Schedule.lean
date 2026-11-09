module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.VarFrozenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Typing.EndableGate

public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HardStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.ReservedReturn
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedReturn
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedReturnShared
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.DissolveStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ReservedActivation
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.PairedNormalization
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedActivateShared
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedCyclicActivateShared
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
private theorem Env.PinnedLinksAt.toPinnedLinks_of_hidden {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.PinnedLinksAt D Δ (Env.hctx Γ Ω) Ω')
    (hh : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.PinnedLinks D Δ Γ Ω' := by
  apply Env.PinnedLinksAt.toPinnedLinks_hctx
  rw [id hh]
  exact h

/-- Below a dead lifetime, every member of the filter is dead. -/
private theorem filterLe_dead_of_dead {Γ : BC.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    (hd : BC.LftDead Γ μ) : ∀ β ∈ BC.LftSet.filterLe Γ μ Α, BC.LftDead Γ β :=
  fun _ hβ => hd.leDead (BC.LftSet.le_of_mem_filterLe hβ)

private theorem Values.hardCount_pos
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
      ¬ (BC.LftLive Ξ α₀ ∧ BC.LftLive Ξ β₀ ∧ BC.LftLiveOpt Ξ β) → HardHead Ξ target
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
      (¬ BC.LftLiveOpt Ξ α) → HardHead Ξ target

def Value.HardHead.InnerNoHard
    (Ξ : BC.LftCtx) : Value → Prop
  | .mutBorrow _ _ _ _ _ v => v.NoHardPendingIn Ξ
  | .pinnedMutBorrow _ _ _ _ _ _ v => v.NoHardPendingIn Ξ
  | .virtualMutLoan _ _ v _ _ => v.NoHardPendingIn Ξ
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .cyclicResLoan _ _ _ _ _ _ _ v => v.NoHardPendingIn Ξ
  | _ => True

private theorem Value.hardCount_pos_ready_read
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
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
        simp at hpos
    | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
        have hα : ¬ BC.LftLiveOpt Ξ α := by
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
    | deadShrBorrow α τ₀ τ =>
        simp at hpos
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

private theorem Env.hardCount_pos_ready_read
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

private theorem Env.ReorgInvariant.pending_mutLoan_borrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α τ_f τs))
    (hpending :
      (¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α₀) ∨
      (¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α)) :
    ∃ (π_b : Path) (β : Option Lifetime)
      (τ_p_0 τ_p : BC.Value) (v : Value),
      (EnvRead Ω π_b (.mutBorrow ℓ α₀ β τ_p_0 τ_p v) ∨
        ∃ τ_c, EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v)) ∧
      ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α₀ := by
  obtain ⟨π_b, β₀, β, τ_p_0, τ_p, v, hborrow, hrelated⟩ :=
    hinv.wellFormed.mlToMbH hloan
  have hfixed : β₀ = α₀ := hrelated.1.symm
  subst β₀
  have hα₀ : ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α₀ := by
    rcases hpending with hα₀ | hα
    · exact hα₀
    · intro hα₀Live
      have hle :=
        (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf).1
      have hαLive : BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α :=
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
private def InstArgs
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime)
    (T_d : BC.TypeDecl) (αs : List (Option Lifetime)) (τs : List BC.Value) : Prop :=
  T_d.lifetimes.length = αs.length ∧ T_d.typeVars.length = τs.length ∧
    (∀ i (hi : i < αs.length), ¬ BC.LftDead (Γ.killSet Alpha) αs[i]) ∧
    (∀ j (hj : j < τs.length), T_d.forgetClause j = true →
      τs[j].Endable D Δ.toBC (Γ.killSet Alpha)) ∧
    (∀ α ∈ αs, BC.LftLiveOpt Γv α) ∧ BC.Values.AllValidLifetimes Γv τs ∧
    (∀ v ∈ τs, v.WellFormed D Δ.toBC)

/-- `σ(f)` for a type `f` forgettable in the declaration context of `T_d`, under an
    instantiation `σ` satisfying `InstArgs`: the proof-level form of LLBCα's
    `InstForgettable`, with the validity of `f` and of the arguments. -/
private def BCValueInstForgettable
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime)
    (τ : BC.Value) : Prop :=
  ∃ (T : String) (T_d : BC.TypeDecl) (hc : T_d.Consistent)
    (αs : List (Option Lifetime)) (τs : List BC.Value)
    (Α_d : BC.LftSet) (inside : Bool) (f : BC.Value),
    D.HasTypeDecl T T_d ∧ InstArgs D Δ Γ Γv Alpha T_d αs τs ∧
    BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α_d inside f ∧
    f.WellFormed D T_d.tyVarCtx ∧ f.AllValidLifetimes (T_d.lftCtx hc) ∧
    f.noEmptyLifetime ∧
    τ = f.substDecl T_d (αs.map BC.LftVar.ofOpt) τs

private def BCValueEndableSource
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime)
    (τ : BC.Value) : Prop :=
  (∃ (Α : BC.LftSet) (τ' : BC.Value),
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α τ τ' ∧
    τ'.Endable D Δ.toBC (Γ.killSet Alpha) ∧
    τ'.AllValidLifetimes Γv) ∨
  (∃ (Α : BC.LftSet) (inside : Bool),
    BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ) ∨
  ∃ (Α : BC.LftSet) (τ' : BC.Value),
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α τ τ' ∧
    BCValueInstForgettable D Δ Γ Γv Alpha τ'


private theorem BC.Values.AllValidLifetimes.of_forall {Γ : BC.LftCtx}
    {τs : List BC.Value} (h : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) :
    BC.Values.AllValidLifetimes Γ τs :=
  BC.Values.allValid_iff.mpr h

private theorem Values.Endable.get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value}
    (h : Values.Endable D Δ (Γ.killSet Alpha) vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].Endable D Δ (Γ.killSet Alpha) := by
  simp only [Values.Endable] at h
  exact h vs[i] (List.getElem_mem hi)

private theorem Forgettable.tuple_get {Δ : TyVarCtx}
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

private theorem Forgettable.adt_get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Value}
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
private theorem coeList_LC (αs : List (Option Lifetime)) :
    ∀ α ∈ (αs : List (Option BC.LftVar)), BC.LftVar.ClosedIn [] α := by
  intro α hα
  simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
    List.mem_singleton] at hα
  obtain ⟨a, -, rfl⟩ := hα
  exact BC.LftVar.LC_ofOpt [] a

/-- An ADT whose type arguments are compatible with closed ones is closed. -/
private theorem adt_closed_of_compat (hD : D.WellFormed) {T : String}
    {αs : List (Option Lifetime)} {τs τs' : List BC.Value}
    (hlen : τs.length = τs'.length)
    (hc : ∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlen ▸ hj)))
    (hτs : BC.Values.ClosedIn [] τs) :
    (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs').Closed := by
  refine ⟨?_, BC.Values.LC_iff.mpr ?_⟩
  · intro α hα
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα
    exact BC.LftVar.LC_ofOpt [] a
  · intro τ hτ
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
    exact ((hc j (hlen ▸ hj)).closed_iff hD).mp
      (BC.Values.LC_iff.mp hτs _ (List.getElem_mem _))

/-- Reading back the coerced lifetime arguments of an LLBCα ADT. -/
private theorem map_toFree?_coe (αs : List (Option Lifetime)) :
    (αs : List (Option BC.LftVar)).map BC.LftVar.toFree? = αs := by
  rw [coeLft_eq_map, List.map_map]
  simp only [Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id']

/-- An endable, live type is its own endable source. -/
private theorem BCValueEndableSource_of_endable {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hend : τ.Endable D Δ.toBC (Γ.killSet Alpha)) (hlive : τ.AllValidLifetimes Γv) :
    BCValueEndableSource D Δ Γ Γv Alpha τ :=
  Or.inl ⟨∅, τ, .refl rfl, hend, hlive⟩

private theorem BCValueEndableSource_of_forgettable {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ) :
    BCValueEndableSource D Δ Γ Γv Alpha τ :=
  Or.inr (Or.inl ⟨Α, inside, h⟩)

/-- An instantiated declaration-forgettable type is its own endable source. -/
private theorem BCValueEndableSource_of_inst {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (h : BCValueInstForgettable D Δ Γ Γv Alpha τ) :
    BCValueEndableSource D Δ Γ Γv Alpha τ :=
  Or.inr (Or.inr ⟨∅, τ, .refl rfl, h⟩)

private theorem BCValueEndableSource_mono {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α₁ : BC.LftSet} {τ₀ τ₁ : BC.Value}
    (hsub : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α₁ τ₀ τ₁)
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

private def BCValueChildSources
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime) :
    BC.Value → Prop
  | .lit _ => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ =>
      BCValueEndableSource D Δ Γ Γv Alpha τ₀ ∧
        BCValueEndableSource D Δ Γ Γv Alpha τ₁
  | .var _ => True
  | .tuple τs =>
      ∀ i (hi : i < τs.length),
        BCValueEndableSource D Δ Γ Γv Alpha τs[i]
  /- `BC.Value.Endable`'s mutable-borrow clause recurses into the current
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
        (BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? α) →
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
      (BC.Value.adt T βs τs').Closed →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (n : Nat), T_d.ctorExists n = [] →
        ∀ (k : Nat) (hk : k < (T_d.fieldTypes n (βs.map BC.LftVar.toFree?) τs' []).length),
          BCValueEndableSource D Δ Γ Γv Alpha (T_d.fieldTypes n (βs.map BC.LftVar.toFree?) τs' [])[k]
  | .cons _ _ _ υs =>
      ∀ k (hk : k < υs.length),
        BCValueEndableSource D Δ Γ Γv Alpha υs[k]
  | .bot _ => True
  | .fnPtr _ _ _ _ => True

private theorem BCValueChildSources.symbolic_iff {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} {s : SymbolId} {τ : BC.Literal.Ty} :
    BCValueChildSources D Δ Γ Γv Alpha (.symbolic s τ) ↔ True := Iff.rfl

private theorem BCValueChildSources.ifThenElse_iff {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} {s : SymbolId} {τ₀ τ₁ : BC.Value} :
    BCValueChildSources D Δ Γ Γv Alpha (.ifThenElse s τ₀ τ₁) ↔
      BCValueEndableSource D Δ Γ Γv Alpha τ₀ ∧
        BCValueEndableSource D Δ Γ Γv Alpha τ₁ := Iff.rfl

private theorem fieldTypes_eq_nil {T_d : BC.TypeDecl} {n : Nat}
    (hn : T_d.constructors.length ≤ n)
    {αs : List (Option Lifetime)} {τs : List BC.Value} :
    T_d.fieldTypes n αs τs [] = [] := by
  simp [BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
    List.getElem?_eq_none hn]

private theorem BCValueChildSources_of_forgettable {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwfτ : BC.Value.WellFormedL D Δ.toBC τ) (hlc : τ.Closed)
    (hforget :
      BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ) :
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
      exact BCValueEndableSource_of_forgettable (hH T_d hd n [] _ (List.getElem_mem hk))
  | cons _ _ _ _ =>
      simp only [BC.ForgetHead] at hH
      intro k hk
      exact BCValueEndableSource_of_forgettable (hH _ (List.getElem_mem hk))
  | bot _ => trivial
  | fnPtr _ _ _ _ => trivial

/-- A field type of an instantiation satisfying `InstArgs` is an instantiated
    declaration-forgettable type: the declaration's fields are forgettable
    (`WfForgettable`). -/
private theorem BCValueInstForgettable.fieldType {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {T : String} {T_d : BC.TypeDecl} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hd : D.HasTypeDecl T T_d) (hargs : InstArgs D Δ Γ Γv Alpha T_d αs τs)
    (n k : Nat) (hex : T_d.ctorExists n = [])
    (hk : k < (T_d.fieldTypes n αs τs []).length) :
    BCValueInstForgettable D Δ Γ Γv Alpha (T_d.fieldTypes n αs τs [])[k] := by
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
  have hforget := hwfd.forgettable hnlt hf
  rw [BC.TypeDecl.ctorLftCtx_of_ctorExists_nil hcon hex] at hforget
  have hbound : f.allLifetimes ⊆ T_d.boundLifetimes := by
    have h := (hcon.1 _ hctor f hf).1
    rwa [show (T_d.ctor n).exists = [] from hex, List.toFinset_nil, Finset.union_empty] at h
  refine ⟨T, T_d, hcon, αs, τs, ∅, false, f, hd, hargs,
    hforget, hD.ctor_wellFormed hd n hf, ?_, hcon.2.2.1 _ hctor f hf, ?_⟩
  · exact BC.Value.allLive_of_lifetimes f (BC.TypeDecl.ctor_fields_LC hD hd n hf)
      (fun a ha => hbound (f.lifetimes_subset_allLifetimes ha))
  · simp only [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex, List.getElem_map, hfk]

/-- **A type that is itself endable and live has endable-source children.**

    This is the base of the development: the case of
    `BCValueEndableSource_childSources` where the type is its own endable
    source. -/
private theorem endable_live_childSources {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {τ : BC.Value} (hwfS : BC.Value.WellFormedL D Δ.toBC τ)
    (hend : τ.Endable D Δ.toBC (Γ.killSet Alpha)) (hlive : τ.AllValidLifetimes Γv) :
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
      rw [BC.Value.AllValidLifetimes_ifThenElse] at hlive
      exact ⟨BCValueEndableSource_of_endable h₀ hlive.1,
        BCValueEndableSource_of_endable h₁ hlive.2⟩
  | resLoan hv hc hf _ =>
      subst hv
      rw [BC.Value.AllValidLifetimes_resLoan] at hlive
      exact ⟨BCValueEndableSource_of_endable hc hlive.2.2.2.1,
        fun _ => BCValueEndableSource_of_endable hf hlive.2.2.2.2⟩
  | resBorrow hv hp _ =>
      subst hv
      rw [BC.Value.AllValidLifetimes_resBorrow] at hlive
      exact BCValueEndableSource_of_endable hp hlive.2.2.1
  | tuple hv h =>
      subst hv
      rw [BC.Value.AllValidLifetimes_tuple] at hlive
      intro i hi
      exact Or.inl ⟨∅, _, .refl rfl, h i hi, hlive _ (List.getElem_mem hi)⟩
  | mutBorrow hv _ hc =>
      subst hv
      rw [BC.Value.AllValidLifetimes_mutBorrow] at hlive
      /- The recursion into the current type is unconditional, so the
         `endable-source` disjunct is available whether or not the borrow is
         pending. -/
      exact Or.inl ⟨∅, _, .refl rfl, hc, hlive.2.2⟩
  | mutLoan hv h =>
      subst hv
      rw [BC.Value.AllValidLifetimes_mutLoan] at hlive
      exact Or.inl ⟨∅, _, .refl rfl, h, hlive.2⟩
  | shrLoan hv h =>
      subst hv
      rw [BC.Value.AllValidLifetimes_shrLoan] at hlive
      exact Or.inl ⟨∅, _, .refl rfl, h, hlive.2⟩
  | box hv h =>
      subst hv
      rw [BC.Value.AllValidLifetimes_box] at hlive
      exact Or.inl ⟨∅, _, .refl rfl, h, hlive⟩
  | cons hv h =>
      subst hv
      rw [BC.Value.AllValidLifetimes_cons] at hlive
      intro k hk
      exact Or.inl ⟨∅, _, .refl rfl, h k hk, hlive _ (List.getElem_mem hk)⟩
  | adtPending hv _ _ hf =>
      subst hv
      intro hlc
      exact BCValueChildSources_of_forgettable hD hwfS hlc hf hlc
  | @adt v T T_d αs τs hv hd hnp hsel =>
      subst hv
      intro hlc T_d' hd' n hex k hk
      obtain rfl := hd.unique hd'
      obtain ⟨⟨T_d'', hd'', hlenα, hlenτ⟩, hargsL⟩ := BC.Value.WellFormedL.adt_iff.mp hwfS
      obtain rfl := hd.unique hd''
      rw [BC.Value.AllValidLifetimes_adt] at hlive
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      have hτc : ∀ v ∈ τs, v.Closed := fun v hv => BC.Values.LC_iff.mp hlc.2 v hv
      have hargs : InstArgs D Δ Γ Γv Alpha T_d αs τs :=
        ⟨by simpa only [List.length_map] using hlenα, hlenτ,
          fun i hi hdead => hnp ⟨i, hi, hdead⟩, hsel,
          fun α hα => BC.LftLiveOptV_ofOpt.mp (hlive.1 _ (List.mem_map_of_mem hα)),
          BC.Values.AllValidLifetimes.of_forall hlive.2,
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
private theorem tyArg_forget_eq {T_d : BC.TypeDecl} {τs : List BC.Value}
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
private theorem InstArgs.tyVar {Δ : TyVarCtx} {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {T_d : BC.TypeDecl} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hc : T_d.Consistent) (hargs : InstArgs D Δ Γ Γv Alpha T_d αs τs) {a : String}
    (ha : BC.TyVarForget T_d.tyVarCtx a) :
    ((T_d.tyArg τs a).getD (.var a)).Endable D Δ.toBC (Γ.killSet Alpha) ∧
      ((T_d.tyArg τs a).getD (.var a)).AllValidLifetimes Γv ∧
      ((T_d.tyArg τs a).getD (.var a)).WellFormed D Δ.toBC := by
  have hend := BC.Value.Endable.tyArg hc.2.2.2.2.2.1 hargs.2.1 hargs.2.2.2.1 ha
  obtain ⟨j, hj, heq⟩ := tyArg_forget_eq hc.2.2.2.2.2.1 hargs.2.1 ha
  rw [heq] at hend ⊢
  exact ⟨hend, BC.Values.allValid_iff.mp hargs.2.2.2.2.2.1 _ (List.getElem_mem hj),
    hargs.2.2.2.2.2.2 _ (List.getElem_mem hj)⟩

/-- **The children of an instantiated declaration-forgettable type have endable
    sources.** -/
private theorem instForgettable_childSources {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {T : String} {T_d : BC.TypeDecl} {hc : T_d.Consistent}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hd : D.HasTypeDecl T T_d) (hargs : InstArgs D Δ Γ Γv Alpha T_d αs τs)
    {Α_d : BC.LftSet} {inside : Bool} {f : BC.Value}
    (hforget : BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α_d inside f)
    (hwf : f.WellFormed D T_d.tyVarCtx) (hval : f.AllValidLifetimes (T_d.lftCtx hc))
    (hne : f.noEmptyLifetime) :
    BCValueChildSources D Δ Γ Γv Alpha (f.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) := by
  have src : ∀ {Α' : BC.LftSet} {inside' : Bool} {g : BC.Value},
      BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α' inside' g →
      g.WellFormed D T_d.tyVarCtx → g.AllValidLifetimes (T_d.lftCtx hc) → g.noEmptyLifetime →
      BCValueEndableSource D Δ Γ Γv Alpha (g.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) :=
    fun hf hw hv hn =>
      BCValueEndableSource_of_inst ⟨T, T_d, hc, αs, τs, _, _, _, hd, hargs, hf, hw, hv, hn, rfl⟩
  have hH := hforget.forgetHead hD hwf
  cases f with
  | lit _ => simp only [BC.Value.substDecl, BCValueChildSources]
  | symbolic _ _ => simp only [BC.Value.substDecl, BCValueChildSources]
  | bot _ => simp only [BC.Value.substDecl, BCValueChildSources]
  | fnPtr _ _ _ _ => simp only [BC.Value.substDecl, BCValueChildSources]
  | shrBorrow _ _ => simp only [BC.Value.substDecl, BCValueChildSources]
  | var a =>
      simp only [BC.ForgetHead] at hH
      obtain ⟨hend, hlive, hw⟩ := hargs.tyVar hc hH
      simp only [BC.Value.substDecl]
      exact endable_live_childSources hD hw.toL hend hlive
  | ifThenElse _ τ₀ τ₁ =>
      simp only [BC.ForgetHead] at hH
      rw [BC.Value.WellFormed.ifThenElse_iff] at hwf
      rw [BC.Value.AllValidLifetimes_ifThenElse] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      simp only [BC.Value.substDecl, BCValueChildSources]
      exact ⟨src hH.1 hwf.2.1 hval.1 hne.1, src hH.2 hwf.2.2 hval.2 hne.2⟩
  | tuple fs =>
      simp only [BC.ForgetHead] at hH
      rw [BC.Value.WellFormed.tuple_iff] at hwf
      rw [BC.Value.AllValidLifetimes_tuple] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      simp only [BC.Value.substDecl, BCValueChildSources]
      intro i hi
      have hi' : i < fs.length := by simpa only [List.length_map] using hi
      rw [List.getElem_map]
      have hmem := List.getElem_mem hi'
      exact src (hH _ hmem) (hwf _ hmem) (hval _ hmem) (hne _ hmem)
  | mutBorrow _ _ c =>
      simp only [BC.ForgetHead] at hH
      rw [BC.Value.WellFormed.mutBorrow_iff] at hwf
      rw [BC.Value.AllValidLifetimes_mutBorrow] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      simp only [BC.Value.substDecl, BCValueChildSources]
      exact src hH.2 hwf.2.2.1 hval.2.2 hne.2.2
  | mutLoan _ τ =>
      simp only [BC.ForgetHead] at hH
      rw [BC.Value.WellFormed.mutLoan_iff] at hwf
      rw [BC.Value.AllValidLifetimes_mutLoan] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      simp only [BC.Value.substDecl, BCValueChildSources]
      exact src hH.2.1 hwf.1 hval.2 hne.2
  | shrLoan _ τ =>
      simp only [BC.ForgetHead] at hH
      rw [BC.Value.WellFormed.shrLoan_iff] at hwf
      rw [BC.Value.AllValidLifetimes_shrLoan] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      simp only [BC.Value.substDecl, BCValueChildSources]
      exact src hH.2.1 hwf.1 hval.2 hne.2
  | resLoan _ _ c _ fut =>
      simp only [BC.ForgetHead] at hH
      rw [BC.Value.WellFormed.resLoan_iff] at hwf
      rw [BC.Value.AllValidLifetimes_resLoan] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      simp only [BC.Value.substDecl, BCValueChildSources]
      exact ⟨src hH.1.2 hwf.2.2.2.1 hval.2.2.2.1 hne.2.2.2.1,
        fun _ => src hH.2.2.1 hwf.2.2.2.2.1 hval.2.2.2.2 hne.2.2.2.2⟩
  | resBorrow _ p _ _ =>
      simp only [BC.ForgetHead] at hH
      rw [BC.Value.WellFormed.resBorrow_iff] at hwf
      rw [BC.Value.AllValidLifetimes_resBorrow] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      simp only [BC.Value.substDecl, BCValueChildSources]
      exact src hH.2 hwf.2.1 hval.2.2.1 hne.2.2.1
  | box τ =>
      simp only [BC.ForgetHead] at hH
      rw [BC.Value.WellFormed.box_iff] at hwf
      rw [BC.Value.AllValidLifetimes_box] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      simp only [BC.Value.substDecl, BCValueChildSources]
      exact src hH hwf hval hne
  | cons _ _ _ υs =>
      simp only [BC.ForgetHead] at hH
      obtain ⟨-, -, hwfs⟩ := BC.Value.WellFormed.cons_iff.mp hwf
      rw [BC.Value.AllValidLifetimes_cons] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      simp only [BC.Value.substDecl, BCValueChildSources]
      intro k hk
      have hk' : k < υs.length := by simpa only [List.length_map] using hk
      rw [List.getElem_map]
      have hmem := List.getElem_mem hk'
      exact src (hH _ hmem) (hwfs _ hmem) (hval _ hmem) (hne.2 _ hmem)
  | adt U βs As =>
      simp only [BC.ForgetHead] at hH
      obtain ⟨⟨U_d, hdU, hlenβ, hlenA⟩, -, -⟩ := BC.Value.WellFormed.adt_iff.mp hwf
      rw [BC.Value.AllValidLifetimes_adt] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      obtain ⟨βs', rfl⟩ : ∃ βs' : List (Option Lifetime), βs = βs'.map BC.LftVar.ofOpt := by
        refine ⟨βs.map BC.LftVar.toFree?, ?_⟩
        rw [List.map_map]
        conv_lhs => rw [← List.map_id βs]
        refine List.map_congr_left fun β hβ => ?_
        obtain ⟨b, rfl, -⟩ := hval.1 β hβ
        simp only [Function.comp_apply, BC.LftVar.toFree?_ofOpt, id]
      have hβl : ∀ β ∈ βs', BC.LftLiveOpt (T_d.lftCtx hc) β := fun β hβ =>
        BC.LftLiveOptV_ofOpt.mp (hval.1 _ (List.mem_map_of_mem hβ))
      have hβn : ∀ β ∈ βs', β ≠ none := fun β hβ hβn =>
        hne.1 _ (List.mem_map_of_mem hβ) (by rw [hβn]; rfl)
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hH
      simp only [BC.Value.substDecl, BC.TypeDecl.map_substLftVar_ofOpt, BCValueChildSources]
      intro _ U_d' hdU' n hex k hk
      obtain rfl := hdU.unique hdU'
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt] at hk ⊢
      have hk' : k < (U_d.fieldTypes n βs' As []).length := by
        simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
      rw [← BC.TypeDecl.fieldTypes_substDecl_getElem hD hdU (Nat.le_of_eq hlenA) hk']
      have hmem := List.getElem_mem hk'
      exact src (hH U_d hdU n [] _ hmem)
        (BC.TypeDecl.fieldTypes_wellFormed hD hdU hwf k hk')
        (BC.TypeDecl.fieldTypes_allLive hD hdU hβl (BC.Values.AllValidLifetimes.of_forall hval.2)
          n (γs := []) (fun _ hγ => by simp at hγ) hmem)
        (BC.TypeDecl.fieldTypes_noEmptyLifetime hD hdU (by simpa using hlenβ) hβn hne.2
          (by rw [hex]; rfl) (fun _ hγ => by simp at hγ) hmem)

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

private def BCValueDeepSources
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime) :
    BC.Value → Prop
  | .mutLoan α τ =>
      BCValueChildSources D Δ Γ Γv Alpha (.mutLoan α τ) ∧
        BCValueDeepSources D Δ Γ Γv Alpha τ
  | .shrLoan α τ =>
      BCValueChildSources D Δ Γ Γv Alpha (.shrLoan α τ) ∧
        BCValueDeepSources D Δ Γ Γv Alpha τ
  | τ@(.resLoan α _ _ _ future) =>
      BCValueChildSources D Δ Γ Γv Alpha τ ∧
        (BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? α) →
          BCValueDeepSources D Δ Γ Γv Alpha future)
  | τ => BCValueChildSources D Δ Γ Γv Alpha τ

/-- The reflexive unwrapping. -/
private theorem BCValueDeepSources.childSources {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} :
    ∀ {τ : BC.Value}, BCValueDeepSources D Δ Γ Γv Alpha τ →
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
private theorem BC.Subtype.le_mutLoan {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} (α : Option Lifetime) (τ : BC.Value) :
    BC.Subtype D Δ.toBC Γ Α τ (.mutLoan α τ) :=
  .mutLoanRight rfl rfl (.refl rfl)

private theorem BC.Subtype.le_shrLoan {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} (α : Option Lifetime) (τ : BC.Value) :
    BC.Subtype D Δ.toBC Γ Α τ (.shrLoan α τ) :=
  .shrLoanRight rfl rfl (.refl rfl)

/-- **Entry**: an endable, live type is deeply sourced. Both `Endable` and
    `AllValidLifetimes` are transparent through loan wrappers. -/
private theorem endable_live_deepSources {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Value}, BC.Value.WellFormedL D Δ.toBC τ →
      τ.Endable D Δ.toBC (Γ.killSet Alpha) → τ.AllValidLifetimes Γv →
      BCValueDeepSources D Δ Γ Γv Alpha τ := by
  intro τ
  induction τ using BC.Value.induct with
  | resLoan α p c β f ihp ihc ihf =>
      intro hwf hend hlive
      have hlive_u := BC.Value.AllValidLifetimes_resLoan.mp hlive
      have hwf_f := (BC.Value.WellFormedL.resLoan_iff.mp hwf).2.2.2.2
      have hend' := hend
      obtain ⟨a, rfl, -⟩ := hlive_u.1
      obtain ⟨b, rfl, -⟩ := hlive_u.2.1
      exact ⟨endable_live_childSources hD hwf hend' hlive,
        fun _ => ihf hwf_f (BC.Value.Endable_resLoan.mp hend).2.1 hlive_u.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro hwf hend hlive
      exact endable_live_childSources hD hwf hend hlive
  | mutLoan α τ ih =>
      intro hwf hend hlive
      have hlive_u := BC.Value.AllValidLifetimes_mutLoan.mp hlive
      have hend' := hend
      obtain ⟨a, rfl, -⟩ := hlive_u.1
      exact ⟨endable_live_childSources hD hwf hend' hlive,
        ih (BC.Value.WellFormedL.mutLoan_iff.mp hwf) (BC.Value.Endable_mutLoan.mp hend)
          hlive_u.2⟩
  | shrLoan α τ ih =>
      intro hwf hend hlive
      have hlive_u := BC.Value.AllValidLifetimes_shrLoan.mp hlive
      have hend' := hend
      obtain ⟨a, rfl, -⟩ := hlive_u.1
      exact ⟨endable_live_childSources hD hwf hend' hlive,
        ih (BC.Value.WellFormedL.shrLoan_iff.mp hwf) (BC.Value.Endable_shrLoan.mp hend)
          hlive_u.2⟩
  | lit _ | symbolic _ _ | ifThenElse _ _ _ _ _
  | var _ | tuple _ _ | mutBorrow _ _ _ _ _ | shrBorrow _ _ _
  | box _ _ | adt _ _ _ _ | cons _ _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro hwf hend hlive
      exact endable_live_childSources hD hwf hend hlive

/-- An instantiated declaration-forgettable type is deeply sourced: `ForgetHead`
    is hereditary through loans. -/
private theorem instForgettable_deepSources {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {T : String} {T_d : BC.TypeDecl} {hc : T_d.Consistent}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hd : D.HasTypeDecl T T_d) (hargs : InstArgs D Δ Γ Γv Alpha T_d αs τs) :
    ∀ {f : BC.Value} {Α_d : BC.LftSet} {inside : Bool},
      BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α_d inside f →
      f.WellFormed D T_d.tyVarCtx → f.AllValidLifetimes (T_d.lftCtx hc) → f.noEmptyLifetime →
      BCValueDeepSources D Δ Γ Γv Alpha (f.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) := by
  intro f
  induction f using BC.Value.induct with
  | var a =>
      intro Α_d inside hforget hwf _ _
      have hH := hforget.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      obtain ⟨hend, hlive, hw⟩ := hargs.tyVar hc hH
      simp only [BC.Value.substDecl]
      exact endable_live_deepSources hD hw.toL hend hlive
  | resLoan α p c β fut ihp ihc ihf =>
      intro Α_d inside hforget hwf hval hne
      have hH := hforget.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      have hchild := instForgettable_childSources hD hd hargs hforget hwf hval hne
      rw [BC.Value.WellFormed.resLoan_iff] at hwf
      rw [BC.Value.AllValidLifetimes_resLoan] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      simp only [BC.Value.substDecl] at hchild ⊢
      exact ⟨hchild, fun _ => ihf hH.2.2.1 hwf.2.2.2.2.1 hval.2.2.2.2 hne.2.2.2.2⟩
  | mutLoan α τ ih =>
      intro Α_d inside hforget hwf hval hne
      have hH := hforget.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      have hchild := instForgettable_childSources hD hd hargs hforget hwf hval hne
      rw [BC.Value.WellFormed.mutLoan_iff] at hwf
      rw [BC.Value.AllValidLifetimes_mutLoan] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      simp only [BC.Value.substDecl] at hchild ⊢
      exact ⟨hchild, ih hH.2.1 hwf.1 hval.2 hne.2⟩
  | shrLoan α τ ih =>
      intro Α_d inside hforget hwf hval hne
      have hH := hforget.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      have hchild := instForgettable_childSources hD hd hargs hforget hwf hval hne
      rw [BC.Value.WellFormed.shrLoan_iff] at hwf
      rw [BC.Value.AllValidLifetimes_shrLoan] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      simp only [BC.Value.substDecl] at hchild ⊢
      exact ⟨hchild, ih hH.2.1 hwf.1 hval.2 hne.2⟩
  | resBorrow _ _ _ _ _ _ | lit _ | symbolic _ _ | ifThenElse _ _ _ _ _
  | tuple _ _ | mutBorrow _ _ _ _ _ | shrBorrow _ _ _
  | box _ _ | adt _ _ _ _ | cons _ _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro Α_d inside hforget hwf hval hne
      have hchild := instForgettable_childSources hD hd hargs hforget hwf hval hne
      simp only [BC.Value.substDecl] at hchild ⊢
      exact hchild

/-- Inversion of BC's `Forgettable-MutableLoan`. -/
private theorem BC.Forgettable.mutLoan_inv' {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option BC.LftVar} {τ : BC.Value} (hD : D.WellFormed)
    (hw : BC.Value.WellFormedL D Δ (.mutLoan β τ)) (hc : (BC.Value.mutLoan β τ).Closed)
    (h : BC.Forgettable D Δ Γ Α inside (.mutLoan β τ)) :
    BC.Forgettable D Δ Γ Α inside τ ∧ (inside = true ∨ BC.LftDead Γ (BC.LftVar.toFree? β)) := by
  have hh := h.forgetHead hD (hw.toWF hc)
  simp only [BC.ForgetHead] at hh
  exact ⟨hh.2.1, hh.1⟩

/-- Inversion of BC's `Forgettable-SharedLoan`. -/
private theorem BC.Forgettable.shrLoan_inv' {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option BC.LftVar} {τ : BC.Value} (hD : D.WellFormed)
    (hw : BC.Value.WellFormedL D Δ (.shrLoan β τ)) (hc : (BC.Value.shrLoan β τ).Closed)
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
private theorem BC.Forgettable.mutBorrow_inv' {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option BC.LftVar} {τ_p τ_c : BC.Value} (hD : D.WellFormed)
    (hw : BC.Value.WellFormedL D Δ (.mutBorrow β τ_p τ_c))
    (hc : (BC.Value.mutBorrow β τ_p τ_c).Closed)
    (h : BC.Forgettable D Δ Γ Α inside (.mutBorrow β τ_p τ_c)) :
    BC.Subtype D Δ (Γ.kill (BC.LftVar.toFree? β)) ∅ τ_c τ_p ∧
      BC.Forgettable D Δ Γ ∅ true τ_c := by
  have hh := h.forgetHead hD (hw.toWF hc)
  simp only [BC.ForgetHead] at hh
  exact ⟨hh.1, hh.2.change_alpha_inside⟩

/-- A forgettable type is deeply sourced: `Forgettable-MutableLoan` and
    `-SharedLoan` carry forgettability of the payload. -/
private theorem BCValueDeepSources_of_forgettable {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Value} {Α : BC.LftSet} {inside : Bool},
      BC.Value.WellFormedL D Δ.toBC τ → τ.Closed →
      BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ →
      BCValueDeepSources D Δ Γ Γv Alpha τ := by
  intro τ
  induction τ using BC.Value.induct with
  | resLoan α p c β f ihp ihc ihf =>
      intro Α inside hwf hlc hf
      have hwf_f : BC.Value.WellFormedL D Δ.toBC f := by
        simp only [BC.Value.WellFormedL] at hwf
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
        ih (BC.Value.WellFormedL.mutLoan_iff.mp hwf) (by lcv_close) hinner⟩
  | shrLoan α τ ih =>
      intro Α inside hwf hlc hforget
      obtain ⟨hinner, -⟩ := BC.Forgettable.shrLoan_inv' hD hwf hlc hforget
      exact ⟨BCValueChildSources_of_forgettable hD hwf hlc hforget,
        ih (BC.Value.WellFormedL.shrLoan_iff.mp hwf) (by lcv_close) hinner⟩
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
private theorem BCValueDeepSources_of_subtypeTF {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {source target : BC.Value}
    {Α₁ : BC.LftSet}
    (hsub : BC.SubtypeTF D Δ.toBC (Γ.killSet Alpha) Α₁ source target) :
    target.AllValidLifetimes Γv →
    BCValueEndableSource D Δ Γ Γv Alpha target →
    BCValueDeepSources D Δ Γ Γv Alpha target →
    BC.Value.WellFormedL D Δ.toBC source → source.ClosedIn [] →
    BCValueDeepSources D Δ Γ Γv Alpha source := by
  refine BC.SubtypeTF.rec
    (motive_1 := fun ctx _Α₀ source target _ =>
      ctx = Γ.killSet Alpha →
      target.AllValidLifetimes Γv →
      BCValueEndableSource D Δ Γ Γv Alpha target →
      BCValueDeepSources D Δ Γ Γv Alpha target →
      BC.Value.WellFormedL D Δ.toBC source → source.ClosedIn [] →
      BCValueDeepSources D Δ Γ Γv Alpha source)
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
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
      have hwf := BC.Value.WellFormedL.ifThenElse_iff.mp hwf
      exact ⟨BCValueEndableSource_mono h₀.toSubtype hds.1,
        BCValueEndableSource_mono h₁.toSubtype hds.2⟩
  case resLoan =>
      intro Γ₀ Α v w α α' β β' p p' c c' f f' hs ht ha hb hp hc hf _ ihp ihc ihf
        hctx hval hes hds hw hlS
      subst Γ₀; subst v; subst w
      simp only [BC.Value.WellFormedL] at hw
      refine ⟨⟨BCValueEndableSource_mono hc.toSubtype hds.1.1, ?_⟩, ?_⟩
      · intro hd
        rw [BC.LftVar.toFree?_monadLift] at hd
        have hd' : BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? (BC.LftVar.ofOpt α')) := by
          rw [BC.LftVar.toFree?_ofOpt]
          exact .leDead hd ha
        rw [← BC.LftVar.monadLift_eq_ofOpt] at hd'
        exact BCValueEndableSource_mono hf.toSubtype (hds.1.2 hd')
      · intro hd
        rw [BC.LftVar.toFree?_monadLift] at hd
        have hd' : BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? (BC.LftVar.ofOpt α')) := by
          rw [BC.LftVar.toFree?_ofOpt]
          exact .leDead hd ha
        rw [← BC.LftVar.monadLift_eq_ofOpt] at hd'
        exact ihf rfl (BC.Value.AllValidLifetimes_resLoan.mp hval).2.2.2.2 (hds.1.2 hd')
          (hds.2 hd') hw.2.2.2.2 (by lcv_close)
  case resBorrow =>
      intro Γ₀ Α v w α α' β β' p p' f f' hs ht ha hb hp hf _ ihp ihf hctx hval hes hds hw hlS
      subst Γ₀; subst v; subst w
      simp only [BC.Value.WellFormedL] at hw
      exact BCValueEndableSource_mono
        hp.toSubtype hds
  case resLoanLeft =>
      intro Γ₀ Α v w α β p c f e hs hpc hcf hce hcompat hguard hrest hwp ih
        hctx hval hes hds hw hlS
      subst Γ₀; subst v
      simp only [BC.Value.WellFormedL] at hw
      have hdl := ih rfl hval hes hds
        (BC.Value.WellFormedL.mutLoan_iff.mpr hw.2.2.2.2) (by lcv_close)
      have hwe : e.WellFormed D Δ.toBC := hce.wf_fwd hD (hw.2.2.2.1.toWF (by lcv_close))
      have hcur := (hguard.mutBorrow_inv (β := none) hD
        (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hpc.trans hcompat, hwp, hwe, trivial⟩)).2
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
      have hval_u := BC.Value.AllValidLifetimes_resLoan.mp hval
      exact ih rfl (BC.Value.AllValidLifetimes_mutLoan.mpr ⟨hval_u.2.1, hval_u.2.2.2.2⟩)
        (BCValueEndableSource_mono
          (BC.SubtypeTF.resLoanRight (Α := ∅) rfl hd hpc hcf (.refl rfl) hwpR hwcR).toSubtype hes)
        ⟨hds.1.2 (by rwa [BC.LftVar.toFree?_monadLift]),
          hds.2 (by rwa [BC.LftVar.toFree?_monadLift])⟩ hw hlS
  case resBorrowRight =>
      intro Γ₀ Α v w α β p f ht hrest _ ih hctx hval hes hds hw hlS
      subst Γ₀; subst w
      have hwfM := (hrest.toSubtype.wellFormedL_iff hD).mp hw
      have hval_u := BC.Value.AllValidLifetimes_resBorrow.mp hval
      exact ih rfl (BC.Value.AllValidLifetimes_mutBorrow.mpr ⟨hval_u.2.1, hval_u.2.2.2, hval_u.2.2.1⟩)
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
      rw [BC.Value.WellFormedL.mutBorrow_iff] at hwfS
      exact BCValueEndableSource_mono
        hcurrent.toSubtype hcs
  case mutLoan =>
      intro Γ₀ Α₀ source target α β τ τ' hsource htarget hle hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      have hval_u := BC.Value.AllValidLifetimes_mutLoan.mp hval
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormedL.mutLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono
          hinner.toSubtype hcs,
        ih rfl hval_u.2 hcs hdeep hwfS (by lcv_close)
⟩
  case shrLoan =>
      intro Γ₀ Α₀ source target α β τ τ' hsource htarget hle hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      have hval_u := BC.Value.AllValidLifetimes_shrLoan.mp hval
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormedL.shrLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono
          hinner.toSubtype hcs,
        ih rfl hval_u.2 hcs hdeep hwfS (by lcv_close)
⟩
  case shrLoanSubsumed =>
      intro Γ₀ Α₀ v₀ v₁ α β τ τ' hsource htarget hmem hle hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst v₀; subst v₁
      rw [BC.Value.WellFormedL.shrLoan_iff] at hwfS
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
      rw [BC.Value.WellFormedL.box_iff] at hwfS
      exact BCValueEndableSource_mono
        hinner.toSubtype hcs
  case tuple =>
      intro Γ₀ Α₀ source target τs τs' hsource htarget hlen hcomponents ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormedL.tuple_iff] at hwfS
      intro i hi
      exact BCValueEndableSource_mono
        (hcomponents i hi).toSubtype (hcs i (by omega))
  case bot =>
      intro Γ₀ Α₀ source target τ τ_b hsource htarget hforget hcompat _
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source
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
      rw [BC.Value.WellFormedL.mutLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono
          hinner.toSubtype hes,
        ih rfl hval hes hds hwfS (by lcv_close)
⟩
  case shrLoanDeadLeft =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hdead hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      rw [BC.Value.WellFormedL.shrLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono
          hinner.toSubtype hes,
        ih rfl hval hes hds hwfS (by lcv_close)
⟩
  case mutLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      have hval_u := BC.Value.AllValidLifetimes_mutLoan.mp hval
      simp only [BCValueChildSources] at hcs
      exact ih rfl hval_u.2 hcs hdeep hwfS (by lcv_close)

  case shrLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      have hval_u := BC.Value.AllValidLifetimes_shrLoan.mp hval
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
          BC.SubtypeV D Δ.toBC (Γ.killSet Alpha) (T_d.tyVarVariance j) τs[j]
            (τs'[j]'(hlenτ ▸ hj)) :=
        fun j hj => (hargsTF j hj).toSubtypeV
      have hview : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α₀
          (.adt T (αs.map BC.LftVar.ofOpt) τs) (.adt T (αs'.map BC.LftVar.ofOpt) τs') :=
        (BC.SubtypeTF.adt rfl rfl hdB hlenα hlft hlenτ hargsTF hcall hwTa hwSa).toSubtype
      have hwfTarget : BC.Value.WellFormedL D Δ.toBC (.adt T (αs'.map BC.LftVar.ofOpt) τs') :=
        (hview.wellFormedL_iff hD).mp hwfS
      obtain ⟨⟨T_dw, hdw, _, hlenτd⟩, hargsWf⟩ :=
        BC.Value.WellFormedL.adt_iff.mp hwfS
      obtain rfl := hdB.unique hdw
      obtain ⟨⟨T_dw', hdw', hlenαd', hlenτd'⟩, hargsWf'⟩ :=
        BC.Value.WellFormedL.adt_iff.mp hwfTarget
      obtain rfl := hdB.unique hdw'
      have hcS : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).Closed := hlS
      have hcT : (BC.Value.adt T (αs'.map BC.LftVar.ofOpt) τs').Closed :=
        ((hview.toCompatRec hD hwfS).closed_iff hD).mp hcS
      have hcl : (∀ v ∈ τs, v.Closed) ∧ ∀ v ∈ τs', v.Closed := by
        exact ⟨fun v hv => (BC.Values.LC_iff.mp hcS.2) v hv,
          fun v hv => (BC.Values.LC_iff.mp hcT.2) v hv⟩
      have hok : BC.SubstWfOk D T_d Δ.toBC τs τs' :=
        ⟨hD, hlenτd, hlenτd', hargsWf, hargsWf',
          List.ext_getElem (by simpa using hlenτ) (fun j h₀ h₁ => by
            simp only [List.length_map] at h₀ h₁
            simp only [List.getElem_map]
            exact (hargs j h₀).toShape), hcl.1, hcl.2⟩
      have hsrcW := hwfS.toWF hlS
      have hargsF : (∀ v ∈ τs, v.WellFormed D Δ.toBC) ∧ ∀ v ∈ τs', v.WellFormed D Δ.toBC :=
        ⟨(BC.Value.WellFormed.adt_iff.mp hsrcW).2.1,
          (BC.Value.WellFormed.adt_iff.mp (hview.wf_fwd hD hsrcW)).2.1⟩
      rintro - T_dg hdg n hexn k hk
      obtain rfl := hdg.unique hdB
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      have hk' : k < (T_dg.fieldTypes n αs' τs' []).length := by
        simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
      have hargsM : ∀ j (hj : j < τs.length), BC.SubtypeMV D Δ.toBC (Γ.killSet Alpha)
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
      rw [BC.Value.WellFormedL.cons_iff] at hwfS
      intro k hk
      exact BCValueEndableSource_mono
        (hcomponents k hk).toSubtype (hcs k (by omega))
  case consAdt =>
      intro Γ₀ Α₀ source target T T_d n αs' τs τs' υs τf hsource htarget
        hdB hlenα hlenτ hcompat hwT hn hex hτf hlenυ hcomponents ihComponents
        hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources, List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
        List.map_id'] at hcs
      rw [BC.Value.WellFormedL.cons_iff] at hwfS
      intro k hk
      exact BCValueEndableSource_mono
        (hcomponents k hk).toSubtype
        (hcs (adt_closed_of_compat hD hlenτ hcompat hlS.1) T_d hdB n hex k (by omega))
  case adtStruct =>
      intro Γ₀ Α₀ source target T T_d αs τs τs' υs τf hsource htarget hdB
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
      intro Γ₀ Α₀ source target T T_d αs αs' τs τs' hsource htarget hdB hone hex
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
        have hk' : k < (T_d.fieldTypes 0 αs' τs' []).length := by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
        exact BCValueEndableSource_mono
          (hfields k hk).toSubtype
          (hcs (adt_closed_of_compat hD hlenτ hcompat hlS.2) T_d hdB 0 hex k hk')
      · rw [fieldTypes_eq_nil (by omega)] at hk
        exact absurd hk (by simp)
  case covariant | contravariant | invariant => intros; trivial

private theorem BCValueEndableSource_childSources {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwfτ : BC.Value.WellFormedL D Δ.toBC τ) (hτl : τ.ClosedIn [])
    (hsource : BCValueEndableSource D Δ Γ Γv Alpha τ) :
    BCValueChildSources D Δ Γ Γv Alpha τ := by
  rcases hsource with ⟨Α₂, target, hsub, hend, hlive⟩ | ⟨Α, inside, hforget⟩ |
    ⟨Α₂, target, hsub, hinst⟩
  · have hwfTarget : BC.Value.WellFormedL D Δ.toBC target :=
      (BC.Subtype.wellFormedL_iff hD hsub).mp hwfτ
    exact (BCValueDeepSources_of_subtypeTF hD
      (BC.Subtype.toTransFreeRec hD (hwfτ.toWF hτl) hτl ((hsub.closed_iff hD).mp hτl) hsub) hlive
      (BCValueEndableSource_of_endable hend hlive)
      (endable_live_deepSources hD hwfTarget hend hlive) hwfτ hτl).childSources
  · exact BCValueChildSources_of_forgettable hD hwfτ hτl hforget
  · obtain ⟨T, T_d, hc, αs, τs, Α_d, inside, f, hd, hargs, hforget, hwff, hvalf, hnef, rfl⟩ :=
      hinst
    have hlive := BC.Value.substDecl_allValid (T_d := T_d) f hvalf hargs.2.2.2.2.1 hargs.2.2.2.2.2.1
    exact (BCValueDeepSources_of_subtypeTF hD
      (BC.Subtype.toTransFreeRec hD (hwfτ.toWF hτl) hτl ((hsub.closed_iff hD).mp hτl) hsub) hlive
      (BCValueEndableSource_of_inst
        ⟨T, T_d, hc, αs, τs, Α_d, inside, f, hd, hargs, hforget, hwff, hvalf, hnef, rfl⟩)
      (instForgettable_deepSources hD hd hargs hforget hwff hvalf hnef) hwfτ hτl).childSources

private theorem BCValueEndableSource_mutBorrow_current {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    (hD : D.WellFormed)
    (hwf : BC.Value.WellFormedL D Δ.toBC (.mutBorrow α τ_p τ_c))
    (hl : (BC.Value.mutBorrow α τ_p τ_c).ClosedIn [])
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
private theorem killDead_eq_self {Γ₀ : BC.LftCtx}
    {α : Option Lifetime} (hdead : BC.LftDead Γ₀ α) : Γ₀.kill α = Γ₀ := by
  exact BC.LftCtx.kill_eq_of_dead hdead

private def BCValueDeadBorrow
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) :
    BC.Value → Prop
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
private theorem endable_live_deadBorrow {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Value}, τ.WellFormedL D Δ.toBC → τ.Closed →
      τ.Endable D Δ.toBC (Γ.killSet Alpha) → τ.AllValidLifetimes Γv →
      BCValueDeadBorrow D Δ (Γ.killSet Alpha) τ := by
  intro τ
  induction τ using BC.Value.induct with
  | resLoan α p c β f ihp ihc ihf =>
      intro hw hcl hend hlive
      have hlive_u := BC.Value.AllValidLifetimes_resLoan.mp hlive
      obtain ⟨a, rfl, -⟩ := hlive_u.1
      obtain ⟨b, rfl, -⟩ := hlive_u.2.1
      have hendf := (BC.Value.Endable_resLoan.mp hend).2.1
      simp only [← BC.LftVar.monadLift_eq_ofOpt] at hw hlive hend hcl
      refine ⟨fun hd => BC.Value.Endable.resLoan_deadRec hD hw hcl hend ?_,
        fun _ => ihf (BC.Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2 (by lcv_close)
          hendf hlive_u.2.2.2.2⟩
      rwa [BC.LftVar.toFree?_ofOpt] at hd
  | resBorrow α p β f ihp ihf =>
      intro hw _ hend hlive hd
      have hlive_u := BC.Value.AllValidLifetimes_resBorrow.mp hlive
      obtain ⟨a, rfl, -⟩ := hlive_u.1
      obtain ⟨b, rfl, -⟩ := hlive_u.2.1
      rw [BC.LftVar.toFree?_ofOpt] at hd
      exact (BC.Value.Endable_resBorrow.mp hend).2 hd
  | mutBorrow α τ_p τ_c _ _ =>
      intro hw _ hend hlive hdead
      obtain ⟨a, rfl, -⟩ := (BC.Value.AllValidLifetimes_mutBorrow.mp hlive).1
      rw [BC.LftVar.toFree?_ofOpt] at hdead
      exact (BC.Value.Endable_mutBorrow.mp hend).1 hdead
  | mutLoan α τ ih =>
      intro hw hcl hend hlive
      have hlive_u := BC.Value.AllValidLifetimes_mutLoan.mp hlive
      obtain ⟨a, rfl, -⟩ := hlive_u.1
      exact ih (BC.Value.WellFormedL.mutLoan_iff.mp hw) (by lcv_close)
        (BC.Value.Endable_mutLoan.mp hend)
        hlive_u.2
  | shrLoan α τ ih =>
      intro hw hcl hend hlive
      have hlive_u := BC.Value.AllValidLifetimes_shrLoan.mp hlive
      obtain ⟨a, rfl, -⟩ := hlive_u.1
      exact ih (BC.Value.WellFormedL.shrLoan_iff.mp hw) (by lcv_close)
        (BC.Value.Endable_shrLoan.mp hend)
        hlive_u.2
  | lit _ | symbolic _ _ | ifThenElse _ _ _ _ _ | var _ | tuple _ _ | shrBorrow _ _ _ | box _ _
  | adt _ _ _ _ | cons _ _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro _ _ _ _
      trivial

/-- A forgettable type is dead-borrow sound: `Forgettable-MutableBorrow` states
    its subtyping premise at `Γ'.kill α`, which a dead `α` collapses to `Γ'`. -/
private theorem BCValueDeadBorrow_of_forgettable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Value} {Α : BC.LftSet} {inside : Bool},
      τ.WellFormedL D Δ.toBC → τ.Closed →
      BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ →
      BCValueDeadBorrow D Δ (Γ.killSet Alpha) τ := by
  intro τ
  induction τ using BC.Value.induct with
  | resLoan α p c β f ihp ihc ihf =>
      intro Α inside hw hlc hf
      have hh := hf.forgetHead hD (hw.toWF hlc)
      simp only [BC.ForgetHead] at hh
      simp only [BCValueDeadBorrow]
      refine ⟨fun hd => ⟨by simpa only [BC.LftCtx.kill_eq_of_dead hd] using hh.1.1,
        hh.1.2.change_alpha_inside⟩, fun _ => ?_⟩
      exact ihf (BC.Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2 (by lcv_close) hh.2.2.1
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
      exact ih (BC.Value.WellFormedL.mutLoan_iff.mp hw) (by lcv_close)
        (BC.Forgettable.mutLoan_inv' hD hw hlc hforget).1
  | shrLoan α τ ih =>
      intro Α inside hw hlc hforget
      exact ih (BC.Value.WellFormedL.shrLoan_iff.mp hw) (by lcv_close)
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
private theorem BCValueDeadBorrow_of_subtypeTF {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {source target : BC.Value}
    {Α₁ : BC.LftSet}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormedL D Δ.toBC) (hsourceL : source.Closed)
    (hsub : BC.SubtypeTF D Δ.toBC (Γ.killSet Alpha) Α₁ source target) :
    BCValueDeadBorrow D Δ (Γ.killSet Alpha) target →
    BCValueDeadBorrow D Δ (Γ.killSet Alpha) source := by
  refine BC.SubtypeTF.rec
    (motive_1 := fun ctx _Α₀ source target _ =>
      ctx = Γ.killSet Alpha →
      source.WellFormedL D Δ.toBC → source.Closed →
      BCValueDeadBorrow D Δ (Γ.killSet Alpha) target →
      BCValueDeadBorrow D Δ (Γ.killSet Alpha) source)
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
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
      rw [BC.Value.WellFormedL.resLoan_iff] at hw
      refine ⟨?_, ?_⟩
      · intro hdead
        have htarget := hd.1 (.leDead hdead ha)
        have hc0 := hc.toSubtype.to_empty_alpha
          (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h)
        exact ⟨.transRule hc0 (.transRule htarget.1 hp.toSubtype),
          BC.Subtype.forgettable_leftRecCS hc0 htarget.2⟩
      · intro hdead
        exact ihf rfl hw.2.2.2.2 (by lcv_close) (hd.2 (.leDead hdead ha))
  case resBorrow =>
      intro Γ₀ Α v w α α' β β' p p' f f' hs ht ha hb hp hf _ ihp ihf hctx hw hl hd
      subst Γ₀; subst v; subst w
      simp only [BCValueDeadBorrow, BC.LftVar.toFree?_monadLift] at hd ⊢
      intro hdead
      exact .transRule
        (hp.toSubtype.to_empty_alpha (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h))
        (.transRule (hd (hdead.leDead hb)) hf.toSubtype)
  case resLoanLeft =>
      intro Γ₀ Α v w α β p c f e hs hpc hcf hce hcompat hguard hrest hwp ih
        hctx hw hl hd
      subst Γ₀; subst v
      simp only [BCValueDeadBorrow, BC.LftVar.toFree?_monadLift] at hd ⊢
      rw [BC.Value.WellFormedL.resLoan_iff] at hw
      have hdl := ih rfl (BC.Value.WellFormedL.mutLoan_iff.mpr hw.2.2.2.2) (by lcv_close) hd
      have hwe : e.WellFormed D Δ.toBC := hce.wf_fwd hD (hw.2.2.2.1.toWF (by lcv_close))
      obtain ⟨hep, hfe⟩ := hguard.mutBorrow_inv (β := none) hD
        (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hpc.trans hcompat, hwp, hwe, trivial⟩)
      refine ⟨fun hdead => ?_, fun _ => hdl⟩
      have hce0 := hce.to_empty_alpha (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h)
      exact ⟨.transRule hce0 (by simpa only [BC.LftVar.toFree?,
          BC.LftCtx.kill_eq_of_dead BC.LftDead.empty] using hep),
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
      exact ih rfl (by simpa only [BC.Value.WellFormedL] using hw) (by lcv_close) hd
  case shrLoanSubsumed =>
      intro Γ₀ Α₀ v₀ v₁ α β τ τ' hsource htarget hmem hle hinner ih hctx hw hl hd
      subst Γ₀; subst v₀; subst v₁
      exact ih rfl (by simpa only [BC.Value.WellFormedL] using hw) (by lcv_close) hd
  case mutLoanDeadLeft | shrLoanDeadLeft =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hdead hinner ih hctx hw hl hd
      subst Γ₀; subst source; subst target
      exact ih rfl (by simpa only [BC.Value.WellFormedL] using hw) (by lcv_close) hd
  case mutLoanRight | shrLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner ih hctx hw hl hd
      subst Γ₀; subst source; subst target
      exact ih rfl hw hl hd
  case bot =>
      intro Γ₀ Α₀ source target τ τ_b hsource htarget hforget hcompat _ hctx hw hl hd
      subst Γ₀; subst source
      exact BCValueDeadBorrow_of_forgettable hD hw hl hforget
  case mutLoanRightForget =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner hforget ihInner hctx hw hl hd
      subst Γ₀; subst source
      exact BCValueDeadBorrow_of_forgettable hD hw hl hforget
  case covariant | contravariant | invariant => intros; trivial

/-- A valid, nonempty declared lifetime is instantiated with a lifetime that is
    not dead. -/
private theorem InstArgs.not_dead {Δ : TyVarCtx} {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {T_d : BC.TypeDecl} {hc : T_d.Consistent} {αs : List (Option Lifetime)}
    {τs : List BC.Value} (hargs : InstArgs D Δ Γ Γv Alpha T_d αs τs) {β : Option BC.LftVar}
    (hl : BC.LftLiveOptV (T_d.lftCtx hc) β) (hne : β ≠ none) :
    ¬ BC.LftDead (Γ.killSet Alpha)
      (BC.LftVar.toFree? (T_d.substLftVar (αs.map BC.LftVar.ofOpt) β)) := by
  obtain ⟨b, rfl, hb⟩ := hl
  rw [BC.TypeDecl.substLftVar_ofOpt, BC.LftVar.toFree?_ofOpt]
  rcases b with _ | a
  · exact (hne rfl).elim
  · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (BC.TypeDecl.lftArg_mem hb hargs.1)
    rw [Option.bind_some, ← heq]
    exact hargs.2.2.1 i hi

/-- An instantiated declaration-forgettable type is dead-borrow sound: the
    lifetimes of its borrow heads instantiate declared lifetimes, which are not
    dead, and a type-variable head is instantiated with an endable argument. -/
private theorem instForgettable_deadBorrow {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {T_d : BC.TypeDecl} {hc : T_d.Consistent}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hargs : InstArgs D Δ Γ Γv Alpha T_d αs τs) :
    ∀ {f : BC.Value} {Α_d : BC.LftSet} {inside : Bool},
      BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α_d inside f →
      f.WellFormed D T_d.tyVarCtx → f.AllValidLifetimes (T_d.lftCtx hc) → f.noEmptyLifetime →
      BCValueDeadBorrow D Δ (Γ.killSet Alpha) (f.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) := by
  intro f
  induction f using BC.Value.induct with
  | var a =>
      intro Α_d inside hforget hwf _ _
      have hH := hforget.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      obtain ⟨hend, hlive, hw⟩ := hargs.tyVar hc hH
      simp only [BC.Value.substDecl]
      exact endable_live_deadBorrow hD hw.toL (BC.Value.WellFormed.closed _ hw) hend hlive
  | mutBorrow β p c _ _ =>
      intro Α_d inside _ _ hval hne
      rw [BC.Value.AllValidLifetimes_mutBorrow] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      simp only [BC.Value.substDecl, BCValueDeadBorrow]
      intro hdead
      exact absurd hdead (hargs.not_dead hval.1 hne.1)
  | resLoan α p c β fut _ _ _ =>
      intro Α_d inside _ _ hval hne
      rw [BC.Value.AllValidLifetimes_resLoan] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      simp only [BC.Value.substDecl, BCValueDeadBorrow]
      exact ⟨fun hdead => absurd hdead (hargs.not_dead hval.1 hne.1),
        fun hdead => absurd hdead (hargs.not_dead hval.1 hne.1)⟩
  | resBorrow α p β fut _ _ =>
      intro Α_d inside _ _ hval hne
      rw [BC.Value.AllValidLifetimes_resBorrow] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      simp only [BC.Value.substDecl, BCValueDeadBorrow]
      intro hdead
      exact absurd hdead (hargs.not_dead hval.2.1 hne.2.1)
  | mutLoan α τ ih =>
      intro Α_d inside hforget hwf hval hne
      have hH := hforget.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      rw [BC.Value.WellFormed.mutLoan_iff] at hwf
      rw [BC.Value.AllValidLifetimes_mutLoan] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      simp only [BC.Value.substDecl, BCValueDeadBorrow]
      exact ih hH.2.1 hwf.1 hval.2 hne.2
  | shrLoan α τ ih =>
      intro Α_d inside hforget hwf hval hne
      have hH := hforget.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      rw [BC.Value.WellFormed.shrLoan_iff] at hwf
      rw [BC.Value.AllValidLifetimes_shrLoan] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      simp only [BC.Value.substDecl, BCValueDeadBorrow]
      exact ih hH.2.1 hwf.1 hval.2 hne.2
  | lit _ | symbolic _ _ | ifThenElse _ _ _ _ _ | tuple _ _ | shrBorrow _ _ _ | box _ _
  | adt _ _ _ _ | cons _ _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro Α_d inside _ _ _ _
      simp only [BC.Value.substDecl, BCValueDeadBorrow]

private theorem BCValueEndableSource.deadBorrow {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hsource : BCValueEndableSource D Δ Γ Γv Alpha τ)
    (hD : D.WellFormed) (hw : τ.WellFormed D Δ.toBC) (hτl : τ.Closed) :
    BCValueDeadBorrow D Δ (Γ.killSet Alpha) τ := by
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

private theorem BCValueEndableSource_pending_mutBorrow {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    (hD : D.WellFormed)
    (hw : (BC.Value.mutBorrow α τ_p τ_c).WellFormed D Δ.toBC)
    (hl : (BC.Value.mutBorrow α τ_p τ_c).Closed)
    (hpending : BC.LftDead (Γ.killSet Alpha) α)
    (hsource :
      BCValueEndableSource D Δ Γ Γv Alpha
        (.mutBorrow α τ_p τ_c)) :
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ τ_c τ_p := by
  exact hsource.deadBorrow hD hw hl (by rwa [BC.LftVar.toFree?_monadLift])

private theorem Env.ReorgInvariant.mutBorrow_current_pending {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v : Value}
    (hread : EnvRead Ω π
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hα₀ : ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α₀) :
    BC.LftDead (Γ.killSet Alpha) α :=
  BC.LftDead.of_hctx (.leDead (.mem hα₀)
    (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf).1)

private inductive Value.EndableEvidence
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime)
    (v : Value) : Prop where
  | endable : ∀ {source : Value},
      v = source →
      source.Endable D Δ (Γ.killSet Alpha) →
      EndableEvidence D Δ Γ Γv Alpha v
  /- The forgettability may be stated in any context below `kill(Γ, Α)`, such as
     `kill(Γ, Α) ∪ {hidden(Ω), ∅}`; only its BC image is lowered. -/
  | forgettable : ∀ {source : Value} {Α : BC.LftSet}
      {inside : Bool} {Γf : BC.LftCtx},
      v = source →
      BC.Ctx.Le Γf (Γ.killSet Alpha) →
      Forgettable D Δ Γf Α inside source →
      EndableEvidence D Δ Γ Γv Alpha v
  | source : ∀ {source : Value},
      v = source →
      BCValueEndableSource D Δ Γ Γv Alpha source.toBC →
      EndableEvidence D Δ Γ Γv Alpha v

private theorem Value.EndableEvidence.of_hasType {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {v : Value} {τ_p τ_f : BC.Value}
    (htype : HasType D Δ (Γ.killSet Alpha) Α v τ_p)
    (hfuture : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α τ_p τ_f)
    (hsource : BCValueEndableSource D Δ Γ Γv Alpha τ_f) :
    v.EndableEvidence D Δ Γ Γv Alpha := by
  have hsub' :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α v.toBC τ_f :=
    BC.Subtype.trans htype hfuture
  exact .source rfl
    (BCValueEndableSource_mono hsub' hsource)

/-- The evidence as LLBCα forgettability, kept as such, or an endable source of the BC view: the
    descents below carry the forgettability by inverting the LLBCα rules, with no round trip
    through `Forgettable.toBC` (S4, `reports/bc3-assess-s4-beta.md` §2.1). -/
private theorem Value.EndableEvidence.forgettable_or_source {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γv Γw : BC.LftCtx} {Alpha : Finset Lifetime} {Α : BC.LftSet} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γw Α true)
    (hl : v.AllValidLifetimes Γv) (he : v.EndableEvidence D Δ Γ Γv Alpha) :
    (∃ (Αf : BC.LftSet) (inside : Bool) (Γf : BC.LftCtx),
      BC.Ctx.Le Γf (Γ.killSet Alpha) ∧ Forgettable D Δ Γf Αf inside v) ∨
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

private def EndableTargetShape
    (ℓ : LoanId) (target : Value) : Prop :=
  (∃ α₀ α τ_p_0 τ_p current,
    target = .mutBorrow ℓ α₀ α τ_p_0 τ_p current) ∨
  ∃ vis α₀ α τ_f τs,
    target = .mutLoan vis ℓ α₀ α τ_f τs

private def EndableTargetFact
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime)
    (ℓ : LoanId) (target : Value) : Prop :=
  (∃ α₀ α τ_p_0 τ_p current,
    target = .mutBorrow ℓ α₀ α τ_p_0 τ_p current ∧
    (BC.LftDead (Γ.killSet Alpha) α →
      HasType D Δ (Γ.killSet Alpha) ∅ current τ_p)) ∨
  ∃ vis α₀ α τ_f τs,
    target = .mutLoan vis ℓ α₀ α τ_f τs ∧
    BCValueEndableSource D Δ Γ Γv Alpha τ_f

private theorem Value.EndableEvidence.targetFact {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γv Γw : BC.LftCtx} {Alpha : Finset Lifetime} {Α : BC.LftSet} {target : Value} {ℓ : LoanId}
    (hD : D.WellFormed) (hle : BC.Ctx.Le Γw (Γ.killSet Alpha))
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
              ((BC.Forgettable.subtype (.mutLoanRight (α := some _) rfl rfl (.refl rfl)) hbc).mono
                hle')
        | _ => simp only [reduceCtorEq] at *
      cases vis with
      | false => simpa only [Value.toBC] using hs
      | true =>
          simpa only [Value.toBC, BCValueChildSources] using
            BCValueEndableSource_childSources hD hwf.toBC (by simpa only [Value.toBC,
                BC.Value.Closed] using (hwf.weak hD).toBC_closed) hs
    refine .inr ⟨vis, α₀, α, f, ts, rfl, ?_⟩
    exact BCValueEndableSource_mono
      (hwf.2.2.1.baseToLatest.mono hle) hlatest

/-- A folded ADT's field inherits its declared field type's endable-source
    evidence, using the actual local typing of that physical field. -/
private theorem BCValueEndableSource_foldedAdt_field {Δ : TyVarCtx}
    {Γ Γv Γw : BC.LftCtx} {Alpha : Finset Lifetime}
    {T : String} {n : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {θ₀ : BC.Value} {τs : List BC.Value}
    {vs : List Value} {i : Nat} {Α : BC.LftSet} {allowDead : Bool}
    (hD : D.WellFormed) (hle : BC.Ctx.Le Γw (Γ.killSet Alpha))
    (hwf : Value.WellFormed D Δ Γw Α
      (.adt T n cons (some (αs, θ₀)) τs vs ηs ζ φ) allowDead)
    (hcons : cons = false) (hsimple : ηs = [] ∧ ζ = none) (hi : i < vs.length)
    (hsource : BCValueEndableSource D Δ Γ Γv Alpha (.adt T αs τs))
    (hτlc : BC.Values.ClosedIn [] τs) :
    BCValueEndableSource D Δ Γ Γv Alpha vs[i].toBC := by
  obtain ⟨rfl, rfl⟩ := hsimple
  subst hcons
  obtain ⟨T_d, hd, -, hα, hτ, -, -, hnc, hlenf, -, hhas, -, hwfArgs⟩ := hwf
  have hex : T_d.ctorExists n = [] := by
    have h := (hnc rfl).1
    simp only [List.length_nil] at h
    exact List.eq_nil_of_length_eq_zero h.symm
  have hwfAdt : BC.Value.WellFormedL D Δ.toBC (.adt T αs τs) :=
    BC.Value.WellFormedL.adt_iff.mpr
      ⟨⟨T_d, hd, (hα αs θ₀ rfl).1.symm.trans (length_coe αs).symm, hτ.symm⟩,
        fun τ hτ => (hwfArgs τ hτ).toL⟩
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some,
    List.map_nil] at hlenf hhas
  have hiField : i < (T_d.fieldTypes n αs τs []).length := by
    rw [← hlenf]; exact hi
  have htype := hhas trivial i hi hiField
  simp only [BC.LftCtx.kill] at htype
  refine BCValueEndableSource_mono (htype.mono hle) ?_
  have hcs := BCValueEndableSource_childSources hD hwfAdt
    ⟨coeList_LC αs, BC.Values.LC_iff.mpr fun τ hτ => (hwfArgs τ hτ).closed⟩ hsource
    ⟨coeList_LC αs, hτlc⟩ T_d hd n hex
  simp only [map_toFree?_coe] at hcs
  exact hcs i hiField

/-- A field of an ADT value without hidden lifetimes inherits its endable evidence: through
    the fields' endability or forgettability for a constructor application, through the
    declared field types for a folded value. -/
private theorem Value.EndableEvidence.adt_field {Δ : TyVarCtx}
    {Γ Γv Γw : BC.LftCtx} {Alpha : Finset Lifetime}
    {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {i : Nat} {Α : BC.LftSet}
    (hD : D.WellFormed) (hle : BC.Ctx.Le Γw (Γ.killSet Alpha))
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
            (by simpa only [Value.toBC, BC.Value.Closed] using (hwf.weak hD).toBC_closed) hs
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
          have hτlc : BC.Values.ClosedIn [] τs := by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwfa⟩ := id hwf
            exact BC.Values.LC_iff.mpr fun τ hτ => (hwfa τ hτ).closed
          exact .source rfl
            (BCValueEndableSource_foldedAdt_field hD hle hwf rfl hsimple hi hsrc hτlc)

/-- TODO(selfref): P9. A field of a folded ADT value with existential lifetimes or an anchor
    inherits its endable evidence. Two independent gaps:
    * Anchor. The fields are typed in `kill(Γ_w, ζ^?)` and forgettable in
      `Γ_f ∪ {η⃗, ζ^? ≤ η⃗}`; lowering either to `K = kill(Γ, Α)`, where `η⃗` is dead, needs `ζ^?`
      dead in `K` (`kill` of `η` kills every `ζ ≤ η`). Outside bottoms `anchors_dead` gives it,
      but the read may cross a bottom (evidence `forgettable`), and below
      `⊥(MB(ℓ, β₀, β, …, v))` the anchor of `v` is `β`, live while `β₀` is.
    * Existentials. For the `endable`/`source` forms the field type is
      `T_d.field_types n α⃗ τ⃗ η⃗` with `η⃗` dead in `K`. `BCValueChildSources` only covers
      `ctorExists n = []`: `BCValueInstForgettable` needs its lifetime arguments not dead
      (`InstArgs.not_dead`, used for the pending borrow heads), and substituting the
      `Forgettable-MutableBorrow` premise at a dead existential needs the declared lifetime
      constraints at `α⃗` in `K` (`LftSubstOk`), which `endable` (`¬ adt_lft_pending`) does not give.
    Missing: an invariant giving the anchor ordering (or deadness) in the context of the
    evidence, e.g. evidence indexed by `K ∪ {η⃗, ζ ≤ η⃗}` up to the consumer in `Ξh` (Q5). -/
private theorem Value.EndableEvidence.adt_field_selfref {Δ : TyVarCtx}
    {Γ Γv Γw : BC.LftCtx} {Alpha : Finset Lifetime}
    {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {i : Nat} {Α : BC.LftSet}
    (_hD : D.WellFormed) (_hle : BC.Ctx.Le Γw (Γ.killSet Alpha))
    (_hwf : (Value.adt T n cons αs τs vs ηs ζ φ).WellFormed D Δ Γw Α true)
    (_hvalid : (Value.adt T n cons αs τs vs ηs ζ φ).AllValidLifetimes Γv)
    (_he : (Value.adt T n cons αs τs vs ηs ζ φ).EndableEvidence D Δ Γ Γv Alpha)
    (_hfold : ¬ (ηs = [] ∧ ζ = none)) (_hi : i < vs.length) :
    vs[i].EndableEvidence D Δ Γ Γv Alpha := by
  sorry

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

private theorem Value.EndableEvidence.readOf {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env}
    (hwfK : Env.WellFormed D Δ (Γ.killSet Alpha) Ω true) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    {Γw : BC.LftCtx} (hle : BC.Ctx.Le Γw (Γ.killSet Alpha))
    (hfr : Γw.frozen ⊆ (Γ.killSet Alpha).frozen)
    (hcl : BC.Ctx.Le (Env.hctx (Γ.killSet Alpha) Ω) (Γ.killSet Alpha))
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
        hwfK.declsWf hwf.toBC (by simpa only [Value.toBC, BC.Value.Closed] using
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
              only [Value.toBC, BC.Value.Closed] using (hwf.weak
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
      have hm := BC.Value.WellFormed.resLoan_iff.mp hwf.2.1
      have hbc : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α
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
      have hbc : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α
          (.mutBorrow β f p) (.resBorrow α p β f) :=
        .transRule (.resBorrowRight (α := none) rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl))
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
            have hmem' : γ ∈ (Γ.killSet Alpha).frozen := hfr hmem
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
                       BC.Value.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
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
                (by simpa only [Value.toBC, BC.Value.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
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
            exact Or.inl ⟨∅, σ_c, .refl rfl, (BC.Value.Endable_mutBorrow.mp hend).2,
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
              (by simpa only [Value.toBC, BC.Value.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
              (by simpa [Value.toBC] using hsource)
      exact ih henv' hwf.2.2.2.1 hvalid.2.2.2.2.2.2
        (Value.EndableEvidence.of_hasType (hwf.2.2.1.mono hle) (BC.SubtypeM.refl rfl)
          hcurrentSource)
  | pinnedMutBorrow hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.pinnedMutBorrow rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf.2.2.2.1 hvalid.2.2.2.2.2
        (Value.EndableEvidence.of_hasType (hwf.2.2.1.mono hle) (BC.SubtypeM.refl rfl) ?_)
      cases hevidence with
      | endable heq hend =>
          subst_vars
          simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at hend
          exact Or.inl ⟨∅, _, .refl rfl, BC.Value.Endable_mutBorrow.mp hend |>.2,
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
            (by simpa [Value.toBC, BC.Value.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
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
                       BC.Value.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
                       hsource)
  | bot hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.bot rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.2.2.1 hvalid
        (.forgettable rfl hle hwf.1)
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
                        BC.Value.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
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
                  D Δ (Γ.killSet Alpha) :=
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
                         BC.Value.Closed] using (hwf.weak hwfK.declsWf).toBC_closed)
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
      · exact Value.EndableEvidence.adt_field_selfref hDw hle hwf hvalid hevidence hsimple hi

/-- `Value.EndableEvidence.readOf` from the phase invariant. -/
private theorem Env.ReorgInvariant.read_endableEvidence {Δ : TyVarCtx}
    {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {Γw : BC.LftCtx} (hle : BC.Ctx.Le Γw (Γ.killSet Alpha))
    (hfr : Γw.frozen ⊆ (Γ.killSet Alpha).frozen)
    (hcl : BC.Ctx.Le (Env.hctx (Γ.killSet Alpha) Ω) (Γ.killSet Alpha))
    {source target : Value} {π : Path} {Α : BC.LftSet}
    (henv : EnvRead Ω π source)
    (hwf : source.WellFormed D Δ Γw Α true)
    (hvalid : source.AllValidLifetimes Γv)
    (hevidence : source.EndableEvidence D Δ Γ Γv Alpha)
    {P : PathElems} (hread : Read source P target) :
    target.EndableEvidence D Δ Γ Γv Alpha :=
  Value.EndableEvidence.readOf hinv.wellFormed hinv.group hle hfr hcl henv hwf hvalid hevidence hread

private theorem extend_nil_frozen_subset (Γ : BC.LftCtx) (X : List Lifetime) :
    (Γ.extend X []).frozen ⊆ Γ.frozen :=
  fun _ h => by rwa [BC.LftCtx.extend_nil_frozen] at h

/-- `Env.AllValidLifetimes.read`, in `Env.hctx Γ Ω` (body-independent). -/
private theorem Env.AllValidLifetimes.read_hctx {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.AllValidLifetimes Γ Ω) {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    v.AllValidLifetimes (Env.hctx Γ Ω) :=
  id (Value.AllValidLifetimes.hctx_iff.mpr (h.read hread))

/-- The anchor chain of a lifetime that is not hidden is empty: the last pair `ζ ≤ α₀` of a chain
    has `α₀` hidden (body-independent, through the glue `Env.chain_map_of_chain`). -/
private theorem Env.notMem_chain_of_not_hidden {Ω : Env} {α₀ : Lifetime} (h : α₀ ∉ Ω.hidden)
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
private theorem Env.ReorgInvariant.killSet_hidden {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) :
    (Env.hctx Γ Ω).killSet (Alpha.filter (· ∉ Ω.hidden)) =
      Env.hctx (Γ.killSet Alpha) Ω :=
  Env.hctx_killSet_filter (Env.HiddenWfEnd.not_live hinv.hiddenWf) hinv.group

/-- An environment well formed in `Γ` is so in its own `Env.hctx Γ Ω` (body-independent). -/
private theorem Env.WellFormed.hctx_self' {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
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
private theorem Env.ReorgInvariant.groupH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) :
    BC.NoOutliveFrozen (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden)) := by
  intro α hα
  rw [hinv.killSet_hidden]
  rcases Env.mem_hctx_frozen hα with h | h
  · exact (Env.hctx_live_mem_iff _ _ _).2 (.inl (hinv.group α h))
  · exact (Env.hctx_live_mem_iff _ _ _).2 (.inr h)

/-- Environment well-formedness at the instantiation of `Ξh`. -/
private theorem Env.ReorgInvariant.wellFormedHK {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) :
    Env.WellFormed D Δ ((Env.hctx Γ Ω).killSet (Alpha.filter (· ∉ Ω.hidden))) Ω true := by
  rw [hinv.killSet_hidden]
  exact hinv.wellFormed.hctx_self' (Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha)

/-- The endable evidence in `Ξh` carried down a read. -/
private theorem Env.ReorgInvariant.read_evidenceH {Δ : TyVarCtx}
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
private theorem Env.ReorgInvariant.forgetSource_evidenceH {Δ : TyVarCtx}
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
private theorem Env.ReorgInvariant.coverSourceH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {τ : BC.Value}
    (hcov : (∃ T, BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ τ T ∧
        T.Endable D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∧
        T.AllValidLifetimes (Env.hctx (Γ.killSet Alpha) Ω)) ∨
      ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) Α inside τ) :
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
private theorem Env.ReorgInvariant.endable_namedH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {r : Value}
    (hend : r.Endable D Δ (Env.hctx (Γ.killSet Alpha) Ω)) :
    r.Endable D Δ ((Env.hctx Γ Ω).killSet (Alpha.filter (· ∉ Ω.hidden))) := by
  rw [hinv.killSet_hidden]
  exact hend

/-- The evidence below a node covered in `Ξh` by an endable source or by the forgettability of
    its BC view, carried down. -/
private theorem Env.ReorgInvariant.cover_evidenceH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {π : Path} {w target : Value}
    {P : PathElems} (hr : EnvRead Ω π w) (hread : Read w P target)
    (hcov : (∃ T, BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ w.toBC T ∧
        T.Endable D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∧
        T.AllValidLifetimes (Env.hctx (Γ.killSet Alpha) Ω)) ∨
      ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) Α inside
        w.toBC) :
    target.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
        (Alpha.filter (· ∉ Ω.hidden)) :=
  hinv.read_evidenceH hr (.source rfl (hinv.coverSourceH hcov)) hread

/-- The evidence in `Ξh` below a root covered by endable sources (`Value.HardCovered`):
    following the read, the first cover met gives the evidence, lifted to `Ξh`, and the content
    of a forgettability source has its own; the target cannot be met before, since its head has a
    dying hard lifetime. -/
private theorem Env.ReorgInvariant.hardCovered_evidenceH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {P : PathElems} :
    ∀ {pos : Nat} {π : PathElems} {root target : Value},
      EnvRead Ω ⟨pos, π⟩ root →
      root.HardCovered D Δ (Env.hctx (Γ.killSet Alpha) Ω) →
      Read root P target →
      ¬ target.HardHeadLive (Env.hctx (Γ.killSet Alpha) Ω) →
      target.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
          (Alpha.filter (· ∉ Ω.hidden)) ∨
        target.KillStepCovered D Δ (Env.hctx (Γ.killSet Alpha) Ω) := by
  induction P with
  | nil =>
      intro pos π root target henv hcov hread hhard
      have heq : target = root := by
        cases hread with
        | base _ h => exact h
        | var _ hP | derefBox _ hP | derefMutBorrow _ hP | cyclicMutBorrow _ hP
        | pinnedMutBorrow _ hP
        | virtualMutLoan _ hP | fakeMutLoan _ hP | bot _ hP | shrLoan _ hP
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

private theorem Value.ForgetFreeAlong.snoc :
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
private theorem Value.KillStepCovered.hardCovered {Δ : TyVarCtx} {Γh : BC.LftCtx} {v : Value}
    (h : v.KillStepCovered D Δ Γh) : v.HardCovered D Δ Γh := by
  rcases h with ⟨_, _, _, _, _, _, hv, hk, hw⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, hv, hk, hf⟩ | ⟨_, _, _, _, _, _, _, _, _, hv, hk, hf⟩
  · exact .killStep hv hk hw
  · exact .resKillStep hv hk hf
  · exact .cyclicResKillStep hv hk hf

/-- **The outer mutable borrows, from the outer part of `frozen_kill_steps`.** A mutable borrow outside the current
    frame, at a position BC does not see, whose initial lifetime dies in `Ξh`, keeps its kill-step
    in `Ξh`: its initial lifetime is neither hidden (hidden lifetimes are live in `Ξh`), so the
    borrow lies in no folded value hiding it, nor frozen (frozen lifetimes are live in
    `kill(Γ, Α)`). -/
private theorem Env.ReorgInvariant.outer_mutBorrow_killStep {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hfks : Env.OuterKillSteps D Δ (Γ.killSet Alpha) Ω) {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hout : Ω.OutsideCurFrame π)
    (hvis : ¬ Ω.VisiblePath π)
    (hdead : ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α₀) :
    BC.Subtype D Δ.toBC ((Env.hctx (Γ.killSet Alpha) Ω).kill (some α₀)) ∅ w.toBC τ_p := by
  have hnhid : α₀ ∉ Ω.hidden := fun h =>
    hdead ((Env.hctx_live_mem_iff _ _ α₀).2 (Or.inr h))
  have hnfr : α₀ ∉ (Γ.killSet Alpha).frozen := fun h =>
    hdead ((Env.hctx_live_mem_iff _ _ _).2 (.inl ((Γ.killSet Alpha).frozenLive h)))
  have hnin : ¬ Ω.InsideFoldedHidingChain π α₀ := by
    rintro ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, -, -, hrf, hη | ⟨η, -, hη⟩⟩
    · exact hnhid (hrf.hidden_subset α₀ (by simp [Value.hidden, hη]))
    · exact Env.notMem_chain_of_not_hidden hnhid η hη
  obtain ⟨hlive, hkill⟩ := hfks π ℓ α₀ α τ_p_0 τ_p w hr hvis hout
    (fun h => (Finset.mem_union.mp h).elim hnfr fun h' => hnhid (List.mem_toFinset.mp h'))
    (.inr hnin)
  cases α with
  | none => exact (hlive (.inl rfl)).mono (BC.Ctx.Le.kill_self _ _)
  | some a => exact hkill (by simp)

/-- Proof-only (case N, `reports/bc3-callerloan-reveal.md` §5, `reports/bc3-r22w1-caseN.md`):
    below a typed container `y` (pinned or cyclic mutable borrow, folded ADT value) at a visible
    path of a named binding of a frame outside the current one, every node `u` other than a
    mutable borrow, read along a path crossing no forgettability source, whose hard head is not
    live in `Γh`, has an ancestor-or-self `w` below `y` whose BC view is forgettable in `Γh`.
    It is `outer_revealed_covered` (`Env.OuterRevealedCovered`) at a state of the phase
    (`Env.SimInvariant.outerContentCovered`). -/
def Env.OuterContentCovered (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Ω : Env) :
    Prop :=
  ∀ (pos : Nat) (x : String) (root : Value) (Q₀ : PathElems) (e : PathElem) (R : PathElems)
    (y c u : Value),
    Ω.curFrame.bindings.length ≤ pos →
    Ω.bindings[pos]? = some (BC.Binder.named x, root) →
    root.VisibleAlong Q₀ → Read root Q₀ y → y.IsContentContainer → y.childAt e = some c →
    Read c R u → root.ForgetFreeAlong (Q₀ ++ e :: R) →
    (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ u.HardHeadLive Γh →
    ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC Γh Α inside w.toBC

/-- The outer-frame facts of the runtime phase of `Reorg-EndLifetimes` at a state `Ω`:
    `frozen_kill_steps(kill(Γ, Α), Ω)`, `outer_frozen(Γ, Ω)`, no cycle entry at a visible
    outer path (`Env.OuterCycleFree`), and the forgettable covers of the revealed heads in the
    contents of the outer typed containers (`Env.OuterContentCovered`).
    `Env.ReorgInvariant` carries none of them; they follow from the phase entry and the trace
    reaching `Ω` (`Env.SimInvariant.phaseOuterFacts_entry`,
    `Env.SimInvariant.phaseOuterFacts_batch`). -/
def Env.PhaseOuterFacts (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  Env.OuterKillSteps D Δ (Γ.killSet Alpha) Ω ∧ Env.OuterFrozen Γ Ω ∧ Ω.OuterCycleFree ∧
    Env.OuterContentCovered D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω

/-- At a visible path of a named binding of an outer frame, the initial lifetimes are frozen in
    `Γ^Ω` (`outer_frozen`), hence live in `Ξh`: those of `Γ` by `no_outlive_frozen`, those of
    `frz(Γ, Ω)` because they are hidden. -/
private theorem Env.ReorgInvariant.outer_visible_initLfts_live {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hof : Env.OuterFrozen Γ Ω)
    {pos : Nat} {x : String} {root u : Value} {Q : PathElems}
    (hpos : Ω.curFrame.bindings.length ≤ pos)
    (hget : Ω.bindings[pos]? = some (BC.Binder.named x, root)) (hread : Read root Q u)
    (hvis : Ω.VisiblePath ⟨pos, Q⟩) :
    ∀ a ∈ u.initLfts, BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) a := by
  obtain ⟨x', v, hv, hvisv⟩ := hvis
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (hget.symm.trans hv))
  have hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings := by
    have hp := hget
    rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right hpos] at hp
    rw [Env.outFrames_bindings]
    exact List.mem_of_getElem? hp
  intro a ha
  rcases Finset.mem_union.mp (show a ∈ Γ.frozen ∪ Env.frz Γ Ω from
      hof x root hmem (Finset.mem_union_right _ (hread.initLfts_subset hvisv ha))) with h | h
  · exact (Env.hctx_live_mem_iff _ _ _).2 (.inl (hinv.group.frozen_live h))
  · exact (Env.hctx_live_mem_iff _ _ _).2 (.inr (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω h)))

/-- A path crossing no forgettability source enters no forgettability source on the way. -/
private theorem Value.ForgetFreeAlong.at :
    ∀ {v y : Value} {Q R : PathElems} {e : PathElem},
      v.ForgetFreeAlong (Q ++ e :: R) → Read v Q y → y.forgetSourceAt e = none
  | v, y, [], R, e, hf, hr => by
      obtain rfl : y = v := Read.det hr (.base rfl rfl)
      exact hf.1
  | v, y, e' :: Q, R, e, hf, hr => by
      obtain ⟨c, hc, hrest⟩ := Read.cons_iff.mp hr
      exact Value.ForgetFreeAlong.at (hf.2 c hc) hrest

/-- The hard heads of a frozen value are live. -/
private theorem Value.Frozen.hardHeadLive {Γh : BC.LftCtx} {u : Value} (h : u.Frozen Γh) :
    u.HardHeadLive Γh := by
  cases u with
  | mutLoan => exact Γh.frozenLive h.1
  | mutBorrow => exact Γh.frozenLive h.1
  | resLoan => exact ⟨fun _ => Γh.frozenLive h.1, Γh.frozenLive h.2.2.1⟩
  | resBorrow => exact ⟨Γh.frozenLive h.1, Γh.frozenLive h.2.2.1⟩
  | cyclicResLoan => exact Γh.frozenLive h.1
  | cyclicResBorrow => exact Γh.frozenLive h.1
  | lit | var | tuple | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResLoan | activatedResBorrow | box | adt | bot | fnPtr | ifThenElse => trivial

/-- A typed container whose child `toBC` does not convert is a content container: an unfolded
    ADT value converts its fields. -/
private theorem Value.IsTypedContainer.isContentContainer {y c : Value} {e : PathElem}
    (h : y.IsTypedContainer) (hc : y.childAt e = some c) (hv : y.visibleChildAt e = none) :
    y.IsContentContainer := by
  cases y with
  | adt T n cons =>
      cases cons with
      | false => trivial
      | true =>
          cases e <;> simp_all [Value.childAt, Value.visibleChildAt]
  | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow => trivial
  | _ => simp [Value.IsTypedContainer] at h

/-- **The residual heads of the outer frames** (Q6). A node `u` with a dying hard head, read in a
    named binding of a frame outside the current one along a path crossing no forgettability
    source, below no node whose BC view is forgettable in `Ξh = kill(Γ, Α) ∪ {hidden(Ω), ∅}`, is
    covered in `Ξh` by the forgettability of its BC view or by its own kill-step (for a mutable
    borrow, the kill-step of its content only: the content is covered on its own,
    `Env.ReorgInvariant.outer_hardCovered`). Such a head was revealed by the callee
    (`reports/bc3-callerloan-reveal.md` §1–3). The mutable borrows by `frozen_kill_steps`
    (`outer_mutBorrow_killStep`); every head at a visible path by `outer_frozen` (its initial
    lifetimes are live, so is the `β₀ ≥ α₀` of a reserved borrow; no cyclic reserved borrow is
    visible there); at an invisible path, every head below a type-variable value (frozen), and
    every other head below a typed container at a visible outer path (a pinned or cyclic mutable
    borrow, an activated reserved loan or borrow, a folded ADT value): a forgettable ancestor by
    `Env.OuterContentCovered`, excluded by `hnf`. -/
private theorem Env.ReorgInvariant.outerHead_selfref {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {pos : Nat} {x : String} {root u : Value}
    {Q : PathElems} (hpos : Ω.curFrame.bindings.length ≤ pos)
    (hget : Ω.bindings[pos]? = some (BC.Binder.named x, root)) (hread : Read root Q u)
    (hfree : root.ForgetFreeAlong Q)
    (hnf : ∀ Q₁ Q₂ w, Q = Q₁ ++ Q₂ → Read root Q₁ w →
      ¬ ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) Α inside
        w.toBC)
    (hhard : ¬ u.HardHeadLive (Env.hctx (Γ.killSet Alpha) Ω)) :
    (∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) Α inside
        u.toBC) ∨
      (∃ (w : Value) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Value),
        u = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∧
        BC.Subtype D Δ.toBC ((Env.hctx (Γ.killSet Alpha) Ω).kill (some α₀)) ∅ w.toBC
          τ_p) ∨
      u.KillStepCovered D Δ (Env.hctx (Γ.killSet Alpha) Ω) := by
  obtain ⟨hfks, hof, hcf, hcov⟩ := hfacts
  have hr : EnvRead Ω ⟨pos, Q⟩ u := .base (by simp only [Env.lookup, hget, Option.map_some]) hread
  by_cases hvis : Ω.VisiblePath ⟨pos, Q⟩
  · have hl := hinv.outer_visible_initLfts_live hof hpos hget hread hvis
    cases u with
    | mutBorrow =>
        exact absurd (hl _ (by simp [Value.initLfts])) hhard
    | mutLoan =>
        exact absurd (hl _ (by simp [Value.initLfts])) hhard
    | resLoan =>
        exact absurd ⟨fun _ => hl _ (by simp [Value.initLfts]), hl _ (by simp [Value.initLfts])⟩
          hhard
    | cyclicResLoan =>
        exact absurd (hl _ (by simp [Value.initLfts])) hhard
    | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
        have hα₀ := hl α₀ (by simp [Value.initLfts])
        have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf
        exact absurd ⟨hα₀, hw.2.2.1.live hα₀⟩ hhard
    | cyclicResBorrow =>
        exact absurd (hcf hr hvis hpos) (by simp [Value.isCycleEntry])
    | lit | var | tuple | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | activatedResLoan | activatedResBorrow | box | adt | bot | fnPtr | ifThenElse =>
        exact absurd trivial hhard
  · cases u with
    | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
        exact .inr (.inl ⟨w, ℓ, α₀, α, τ_p_0, τ_p, rfl,
          outer_mutBorrow_killStep hfks hr hpos hvis hhard⟩)
    | mutLoan | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow =>
        have hD := hinv.wellFormed.declsWf
        rcases Read.visibleAlong_cover' hread with
          hQv | ⟨Q₀, e, R, y, c, rfl, hQ₀, hy, hyc, hyv, hcR⟩
        · exact absurd ⟨x, root, hget, hQv⟩ hvis
        have hfe := Value.ForgetFreeAlong.at hfree hy
        obtain ⟨Α, hwfy⟩ := (hinv.wellFormed.bindingsWf _ (List.mem_of_getElem? hget)).read hy hD
        rcases Value.visibleBlocked_cases hyc hyv with
          ⟨name, rfl⟩ | htc | ⟨α₀', α', τ_f, τs, rfl⟩ |
            ⟨ℓ', α₀', α', τ_p', vis, β₀, β, τ_f, τs, rfl⟩ | ⟨vis, ℓ', Α_c, β₀, β, τ_f, τs, rfl⟩ |
            ⟨τ, rfl⟩
        · obtain ⟨τ, -, -, -, hfz, -⟩ := hwfy
          exact absurd (Value.Frozen.hardHeadLive (Value.Frozen.read hfz hcR)) hhard
        · by_cases hmc : y.IsContentContainer
          · obtain ⟨R₁, R₂, w, rfl, hR₁, hfw⟩ := hcov pos x root Q₀ e R y c _ hpos hget hQ₀ hy hmc
              hyc hcR hfree (fun _ _ _ _ _ _ h => by cases h) hhard
            exact absurd hfw (hnf (Q₀ ++ e :: R₁) R₂ w (by simp)
              (hy.append (Read.cons_iff.mpr ⟨c, hyc, hR₁⟩)))
          · exact absurd (Value.IsTypedContainer.isContentContainer htc hyc hyv) hmc
        · cases e with
          | loan => simp [Value.forgetSourceAt] at hfe
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyc
        · cases e with
          | loan => simp [Value.forgetSourceAt] at hfe
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyc
        · cases e with
          | loan => simp [Value.forgetSourceAt] at hfe
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyc
        · cases e with
          | bot => simp [Value.forgetSourceAt] at hfe
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hyc
    | lit | var | tuple | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | activatedResLoan | activatedResBorrow | box | adt | bot | fnPtr | ifThenElse =>
        exact absurd trivial hhard

/-- A strict prefix of `Q ++ [e]` is a prefix of `Q`. -/
private theorem List.prefix_of_append_singleton {α : Type} {Q Q₁ Q₂ : List α} {e : α}
    (h : Q ++ [e] = Q₁ ++ Q₂) (hne : Q₂ ≠ []) : ∃ Q₂', Q = Q₁ ++ Q₂' := by
  obtain ⟨Q₂', e', rfl⟩ := List.eq_nil_or_concat Q₂ |>.resolve_left hne
  rw [List.concat_eq_append, ← List.append_assoc] at h
  exact ⟨Q₂', (List.append_inj' h rfl).1⟩

/-- **A named binding of an outer frame is covered** in `Ξh`: a node whose BC view is forgettable
    in `Ξh` by that forgettability; below a forgettability source by its forgettability (local
    well-formedness, in `Ξh`); elsewhere through its live heads and the residual heads of
    `Env.ReorgInvariant.outerHead_selfref`, below no forgettable node. -/
private theorem Env.ReorgInvariant.outer_hardCovered {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω) {pos : Nat} {x : String} {root : Value}
    (hpos : Ω.curFrame.bindings.length ≤ pos)
    (hget : Ω.bindings[pos]? = some (BC.Binder.named x, root)) :
    ∀ {Q : PathElems} {u : Value}, Read root Q u → root.ForgetFreeAlong Q →
      (∀ Q₁ Q₂ w, Q = Q₁ ++ Q₂ → Q₂ ≠ [] → Read root Q₁ w →
        ¬ ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) Α inside
          w.toBC) →
      ∀ {Α : BC.LftSet} {a : Bool}, u.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) Α a →
      u.HardCovered D Δ (Env.hctx (Γ.killSet Alpha) Ω) := by
  have hD := hinv.wellFormed.declsWf
  intro Q u
  induction hsize : sizeOf u using Nat.strong_induction_on generalizing Q u with
  | h n ih =>
      subst hsize
      intro hread hfree hnf Α a hwf
      by_cases hfu : ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω)
          Α inside u.toBC
      · obtain ⟨Α', inside, hf⟩ := hfu
        exact .forgettable hf
      have hnf' : ∀ Q₁ Q₂ w, Q = Q₁ ++ Q₂ → Read root Q₁ w →
          ¬ ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) Α inside
            w.toBC := by
        intro Q₁ Q₂ w hQ hw
        by_cases hQ₂ : Q₂ = []
        · subst hQ₂
          rw [List.append_nil] at hQ
          subst hQ
          rw [Read.det hw hread]
          exact hfu
        · exact hnf Q₁ Q₂ w hQ hQ₂ hw
      have hchild : ∀ {e : PathElem} {c : Value}, u.childAt e = some c →
          u.forgetSourceAt e = none → c.HardCovered D Δ (Env.hctx (Γ.killSet Alpha) Ω) :=
        fun {e c} hc hs => by
          obtain ⟨Αc, hwc⟩ := hwf.read (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩) hD
          refine ih (sizeOf c) (Value.sizeOf_childAt hc) rfl
            (hread.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩))
            (Value.ForgetFreeAlong.snoc hread hfree hs) ?_ hwc
          intro Q₁ Q₂ w hQ hQ₂ hw
          obtain ⟨Q₂', hQ'⟩ := List.prefix_of_append_singleton hQ hQ₂
          exact hnf' Q₁ Q₂' w hQ' hw
      by_cases hh : u.HardHeadLive (Env.hctx (Γ.killSet Alpha) Ω)
      · exact Value.HardCovered.node_forgetSource hD hwf hh fun e c hc hs => hchild hc hs
      · rcases hinv.outerHead_selfref hfacts hpos hget hread hfree hnf' hh with
          ⟨Α', inside, hf⟩ | ⟨w, ℓ, α₀, α, τ_p_0, τ_p, rfl, hk⟩ | hks
        · exact .forgettable hf
        · exact .killStep rfl hk (hchild (e := .deref) rfl rfl)
        · exact hks.hardCovered

/-- **The endable evidence in `Ξh` of a read with a dying hard head**, or its own kill-step.
    A read starts at a binding: an anonymous one is forgettable in `Ξh` (`anon_droppable`, every
    frame); a named one of the current frame is endable (lifted to `Ξh`), has no hard head, or is
    covered (`Value.HardCovered`); a named one of an outer frame is covered
    (`Env.ReorgInvariant.outer_hardCovered`). -/
private theorem Env.ReorgInvariant.envRead_evidenceH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {π : Path} {target : Value}
    (htarget : EnvRead Ω π target)
    (hhard : ¬ target.HardHeadLive (Env.hctx (Γ.killSet Alpha) Ω)) :
    target.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
        (Alpha.filter (· ∉ Ω.hidden)) ∨
      target.KillStepCovered D Δ (Env.hctx (Γ.killSet Alpha) Ω) := by
  cases htarget with
  | @base root hlook hinner =>
      obtain ⟨binding, hget, hroot⟩ := Option.map_eq_some_iff.mp hlook
      have hmem : binding ∈ Ω.bindings := List.mem_of_getElem? hget
      have hrootRead : EnvRead Ω ⟨π.pos, []⟩ root := EnvRead.base hlook (Read.base rfl rfl)
      obtain ⟨binder, root'⟩ := binding
      change root' = root at hroot
      subst root'
      cases binder with
      | anon =>
          exact .inl (hinv.read_evidenceH hrootRead (.forgettable rfl
            (by rw [hinv.killSet_hidden]; exact BorrowCheck.BC.Ctx.Le.refl _)
            (hinv.anonDroppable (b := .anon) (v := root) hmem rfl)) hinner)
      | named x =>
          by_cases hcur : π.pos < Ω.curFrame.bindings.length
          · have hmemCur : (BC.Binder.named x, root) ∈ Ω.curFrame.bindings :=
              List.mem_of_getElem? (by rw [Env.curFrame_bindings_getElem? hcur]; exact hget)
            rcases hinv.endable hmemCur with hend | hnh | hcov
            · exact .inl (hinv.read_evidenceH hrootRead
                (.endable rfl (hinv.endable_namedH hend)) hinner)
            · exact absurd (hnh.read hinner).hardHeadLive hhard
            · exact hinv.hardCovered_evidenceH hrootRead hcov hinner hhard
          · exact hinv.hardCovered_evidenceH hrootRead
              (hinv.outer_hardCovered hfacts (Nat.le_of_not_lt hcur) hget (.base rfl rfl) trivial
                (fun Q₁ Q₂ _ hQ hQ₂ _ => absurd (List.append_eq_nil_iff.mp hQ.symm).2 hQ₂)
                (hinv.wellFormed.bindingsWf _ hmem))
              hinner hhard

/-- The hard heads whose BC view carries no LLBCα content: their Forgettable rules state a BC
    forgettability of that view (or of a mutable loan of it). -/
private def Value.ContentFreeHead : Value → Prop
  | .mutLoan .. | .cyclicMutLoan .. | .cyclicResLoan .. | .cyclicResBorrow .. => True
  | .resBorrow false .. | .resLoan false .. => True
  | _ => False

/-- **LLBCα forgettability of a content-free head gives an endable source of its BC view**, from
    the BC premise of its Forgettable rule, with no `Forgettable.toBC` (S4). -/
private theorem Forgettable.headSource_ofBC {Δ : TyVarCtx} {Γ Γv Γf : BC.LftCtx}
    {Alpha : Finset Lifetime} {Αf : BC.LftSet} {inside : Bool} {v : Value}
    (hle : BC.Ctx.Le Γf (Γ.killSet Alpha)) (hf : Forgettable D Δ Γf Αf inside v)
    (hcf : v.ContentFreeHead) :
    BCValueEndableSource D Δ Γ Γv Alpha v.toBC := by
  have hloan : ∀ {β : Option Lifetime} {τ : BC.Value},
      BC.Forgettable D Δ.toBC Γf Αf inside
        (.mutLoan (β >>= fun a => pure (BC.LftVar.free a)) τ) →
      BCValueEndableSource D Δ Γ Γv Alpha τ := fun hbc =>
    BCValueEndableSource_of_forgettable
      ((BC.Forgettable.subtype (.mutLoanRight rfl rfl (.refl rfl)) hbc).mono hle)
  cases v with
  | mutLoan vis =>
      cases hf with
      | mutLoan htarget hbc =>
          cases htarget
          cases vis
          · simp only [Value.toBC]; exact hloan (β := some _) hbc
          · simp only [Value.toBC]; exact BCValueEndableSource_of_forgettable (hbc.mono hle)
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutLoan vis =>
      cases hf with
      | cyclicMutLoan htarget hbc =>
          cases htarget
          cases vis
          · simp only [Value.toBC]; exact hloan hbc
          · simp only [Value.toBC]; exact BCValueEndableSource_of_forgettable (hbc.mono hle)
      | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan vis =>
      cases hf with
      | cyclicResLoan htarget hbc =>
          cases htarget
          cases vis
          · simp only [Value.toBC]; exact hloan (β := some _) hbc
          · simp only [Value.toBC]; exact BCValueEndableSource_of_forgettable (hbc.mono hle)
      | _ => simp only [reduceCtorEq] at *
  | cyclicResBorrow =>
      cases hf with
      | cyclicResBorrow htarget hbc =>
          cases htarget
          simp only [Value.toBC]; exact BCValueEndableSource_of_forgettable (hbc.mono hle)
      | _ => simp only [reduceCtorEq] at *
  | resBorrow res =>
      cases res
      · cases hf with
        | resBorrow htarget hbc =>
            cases htarget
            simp only [Value.toBC]; exact BCValueEndableSource_of_forgettable (hbc.mono hle)
        | _ => simp only [reduceCtorEq] at *
      · simp [Value.ContentFreeHead] at hcf
  | resLoan res _ _ _ _ _ vis =>
      cases res
      · cases hf with
        | resLoan htarget _ _ hbc =>
            cases htarget
            cases vis
            · simp only [Value.toBC]; exact hloan hbc
            · simp only [Value.toBC]; exact BCValueEndableSource_of_forgettable (hbc.mono hle)
        | _ => simp only [reduceCtorEq] at *
      · simp [Value.ContentFreeHead] at hcf
  | _ => simp [Value.ContentFreeHead] at hcf

/-- The evidence for a value read in `Ω` whose hard head `a` dies: its own kill-step
    (`Value.KillStepCovered`), an endable source of its BC view in `Ξh`, or its LLBCα
    forgettability, kept as such for the heads whose BC view carries LLBCα content (S4). -/
private theorem Env.ReorgInvariant.killCovered_or_source {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {π : Path} {v : Value} {a : Lifetime} (hr : EnvRead Ω π v)
    (hd : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some a))
    (hnh : v.HardHeadLive (Env.hctx (Γ.killSet Alpha) Ω) →
      BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) a) :
    v.KillStepCovered D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∨
      BCValueEndableSource D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
        (Alpha.filter (· ∉ Ω.hidden)) v.toBC ∨
      ∃ (Αf : BC.LftSet) (inside : Bool) (Γf : BC.LftCtx),
        BC.Ctx.Le Γf (Env.hctx (Γ.killSet Alpha) Ω) ∧ Forgettable D Δ Γf Αf inside v := by
  have hDw := hinv.wellFormed.declsWf
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hDw
  rcases hinv.envRead_evidenceH hfacts hr (fun h => hd.not_live (hnh h)) with he | hk
  · rcases he.forgettable_or_source hDw hw (hinv.allValid.read_hctx hr) with
      ⟨Αf, inside, Γf, hle, hf⟩ | hs
    · exact .inr (.inr ⟨Αf, inside, Γf, by rwa [hinv.killSet_hidden] at hle, hf⟩)
    · exact .inr (.inl hs)
  · exact .inl hk

/-- The dead-borrow facts of a value read in `Ω` whose lifetime `a` is dead in `Ξh`, in `Ξh`. -/
private theorem Env.ReorgInvariant.deadBorrowH {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {π : Path} {v : Value} {a : Lifetime} (hr : EnvRead Ω π v)
    (hd : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some a))
    (hnh : v.HardHeadLive (Env.hctx (Γ.killSet Alpha) Ω) →
      BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) a)
    (hks : v.KillStepCovered D Δ (Env.hctx (Γ.killSet Alpha) Ω) →
      BCValueDeadBorrow D Δ (Env.hctx (Γ.killSet Alpha) Ω) v.toBC)
    (hfg : ∀ {Αf : BC.LftSet} {inside : Bool} {Γf : BC.LftCtx},
      BC.Ctx.Le Γf (Env.hctx (Γ.killSet Alpha) Ω) → Forgettable D Δ Γf Αf inside v →
      BCValueDeadBorrow D Δ (Env.hctx (Γ.killSet Alpha) Ω) v.toBC) :
    BCValueDeadBorrow D Δ (Env.hctx (Γ.killSet Alpha) Ω) v.toBC := by
  have hDw := hinv.wellFormed.declsWf
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hDw
  rcases hinv.killCovered_or_source hfacts hr hd hnh with hk | hs | ⟨Αf, inside, Γf, hle, hf⟩
  · exact hks hk
  · have h := hs.deadBorrow hDw (hw.weak hDw).toBCWF (hw.weak hDw).toBC_closed
    rwa [hinv.killSet_hidden] at h
  · exact hfg hle hf

/-- The dead-borrow fact of a mutable borrow from its LLBCα forgettability: the premise of
    Forgettable-MutableBorrow, with no `Forgettable.toBC` of its content (S4). -/
private theorem Forgettable.mutBorrow_deadBorrow {Δ : TyVarCtx} {Ξ Γf : BC.LftCtx}
    {Αf : BC.LftSet} {inside : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {v : Value}
    (hle : BC.Ctx.Le Γf Ξ) (hf : Forgettable D Δ Γf Αf inside (.mutBorrow ℓ α₀ α τ_p_0 τ_p v)) :
    BCValueDeadBorrow D Δ Ξ (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).toBC := by
  cases hf with
  | mutBorrow htarget hsub _ =>
      injection htarget
      subst_vars
      simp only [Value.toBC, BCValueDeadBorrow]
      intro hd
      rw [BC.LftVar.toFree?_monadLift] at hd
      have h := hsub.mono (hle.kill _)
      rwa [BC.LftCtx.kill_eq_of_dead hd] at h
  | _ => simp only [reduceCtorEq] at *

private theorem Env.ReorgInvariant.pending_resLoan_current {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {π : Path} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β : Option Lifetime}
    {α : Option Lifetime} {p f : BC.Value} {ts : List BC.Value} {current : Value}
    (hr : EnvRead Ω π (.resLoan res ℓ α₀ α p current vis β₀ β f ts))
    (hd : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α₀)) :
    HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ current p ∧
      Forgettable D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ true current := by
  have hDw := hinv.wellFormed.declsWf
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf
  cases res with
  | false => exact (hw.2.2.2.2.2.2.2.1 rfl).2
  | true =>
      rcases hinv.killCovered_or_source hfacts hr hd (fun h => h.1 rfl) with hk | hs |
        ⟨Αf, inside, Γf, hle, hfg⟩
      · exact (hk.elim rfl).elim
      rotate_left
      · -- the premises of Forgettable-ReservedLoan, with no BC round trip (S4)
        cases hfg with
        | resLoan htarget hsub hfc _ =>
            cases htarget
            have hα := BC.LftDead.leDead hd hw.1
            have ht := hsub.mono (hle.kill _)
            rw [BC.LftCtx.kill_eq_of_dead hα] at ht
            refine ⟨ht, (hfc.change_alpha_inside (Α' := ∅)).mono hle fun η hη _ => ?_⟩
            exact (Env.hctx_live_mem_iff _ _ η).2 (Or.inr ((hr.append
              (.resLoan rfl rfl (.base rfl rfl))).hidden_subset η hη))
        | _ => simp only [reduceCtorEq] at *
      have hdb : BCValueDeadBorrow D Δ (Env.hctx (Γ.killSet Alpha) Ω)
          (Value.resLoan true ℓ α₀ α p current vis β₀ β f ts).toBC := by
        have h := hs.deadBorrow hDw (hw.weak hDw).toBCWF (hw.weak hDw).toBC_closed
        rwa [hinv.killSet_hidden] at h
      simp only [Value.toBC, BCValueDeadBorrow] at hdb
      obtain ⟨ht, hf⟩ := hdb.1
        (by rw [BC.LftVar.toFree?_monadLift]; exact .leDead hd hw.1)
      exact ⟨ht, Forgettable.of_toBC hinv.wellFormed.declsWf
        (hw.2.2.2.1.to_empty_alpha (hHL := (hr.append (.resLoan rfl rfl (.base rfl rfl))).hiddenLive_hctx _)
          (fun _ h => BC.LftSet.dead_of_mem_filterLe hd h))
        (hinv.allValid.read_hctx hr).2.2.2.2.1 rfl hf
        ((hr.append (.resLoan rfl rfl (.base rfl rfl))).hiddenLive_hctx _)
        (Value.AnchorsDead.hctx_iff_hctx.mp (hr.resLoan_anchorsDead
          (fun b v hp => hinv.hiddenWf.2.2.2.2 b v hp) (Iff.rfl.mp hd)))⟩

private theorem Env.ReorgInvariant.pending_resBorrow_return {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {π : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω π (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f))
    (hd : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some β₀)) :
    BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ (latestFuture p ts) f := by
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf
  have hdb := hinv.deadBorrowH hfacts hr hd (fun h => h.2) (fun hk => by
    rcases hk with ⟨_, _, _, _, _, _, ⟨⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, heq, hk, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, ⟨⟩, -⟩
    cases heq
    rw [BC.LftCtx.kill_eq_of_dead hd] at hk
    cases res_b with
    | false =>
        simp only [Value.toBC, BCValueDeadBorrow]
        exact fun _ => hk
    | true =>
        simp only [Value.toBC, BCValueDeadBorrow]
        exact fun _ => hk) (fun hle hfg => by
    have hD := hinv.wellFormed.declsWf
    have hwbc := (hw.weak hD).toBCWF
    cases hfg with
    | resBorrow htarget hbc =>
        cases htarget
        have hf' := hbc.mono hle
        rw [← hinv.killSet_hidden] at hf' ⊢
        cases res_b with
        | false =>
            simp only [Value.toBC] at hwbc ⊢
            exact BCValueDeadBorrow_of_forgettable hD hwbc.toL hwbc.closed hf'
        | true =>
            simp only [Value.toBC, BC.Value.WellFormed.resBorrow_iff] at hwbc
            have hmb := BC.Value.WellFormed.mutBorrow_iff.mpr
              ⟨hwbc.1.symm, hwbc.2.2.1, hwbc.2.1, hwbc.2.2.2.2⟩
            simpa only [Value.toBC, BCValueDeadBorrow] using
              BCValueDeadBorrow_of_forgettable hD hmb.toL hmb.closed hf'
    | _ => simp only [reduceCtorEq] at *)
  cases res_b with
  | false =>
      simp only [Value.toBC, BCValueDeadBorrow] at hdb
      exact hdb (by rw [BC.LftVar.toFree?_monadLift]; exact .leDead hd hw.2.1)
  | true =>
      simp only [Value.toBC, BCValueDeadBorrow] at hdb
      exact hdb (by rw [BC.LftVar.toFree?_monadLift]; exact .leDead hd hw.2.1)

private theorem Env.ReorgInvariant.pending_cyclicResBorrow_return {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {π : Path} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts))
    (hd : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some β₀)) :
    BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅ (latestFuture p ts) f := by
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf
  have hdb := hinv.deadBorrowH hfacts hr hd (fun h => h) (fun hk => by
    rcases hk with ⟨_, _, _, _, _, _, ⟨⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, heq, hk, -⟩
    cases heq
    rw [BC.LftCtx.kill_eq_of_dead hd] at hk
    simp only [Value.toBC, BCValueDeadBorrow]
    exact fun _ => hk) (fun hle hfg => by
    have hD := hinv.wellFormed.declsWf
    have hwbc := (hw.weak hD).toBCWF
    cases hfg with
    | cyclicResBorrow htarget hbc =>
        cases htarget
        have hf' := hbc.mono hle
        rw [← hinv.killSet_hidden] at hf' ⊢
        simp only [Value.toBC] at hwbc ⊢
        exact BCValueDeadBorrow_of_forgettable hD hwbc.toL hwbc.closed hf'
    | _ => simp only [reduceCtorEq] at *)
  simp only [Value.toBC, BCValueDeadBorrow] at hdb
  exact hdb (by rw [BC.LftVar.toFree?_monadLift]; exact .leDead hd hw.1)

/-- **A pending mutable borrow's retained value has its loan's future type**, in `Ξh`: the
    dead-borrow facts of the borrow's BC view give `Ξh ⊢ v : τ_p`, and `Env.WellFormed.mlToMbH`
    relates the loan to that borrow with `Ξh ⊢ τ_p ≤ τ_f`. No induction over the borrow graph is
    involved — that graph is cyclic. -/
private theorem Env.ReorgInvariant.pending_mutBorrow_hasFutureType {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v : Value}
    (hread : EnvRead Ω π
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hα₀ : ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α₀)
    {π_l : Path} {vis : Bool} {α_l : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hloan : EnvRead Ω π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs)) :
    HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ v τ_f := by
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
  have hdb := hinv.deadBorrowH hfacts hread (.mem hα₀) (fun h => h) (fun hk => by
    rcases hk with ⟨_, _, _, _, _, _, heq, hk, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, ⟨⟩, -⟩
    cases heq
    rw [BC.LftCtx.kill_eq_of_dead (.mem hα₀)] at hk
    simp only [Value.toBC, BCValueDeadBorrow]
    exact fun _ => hk) (fun hle hfg => hfg.mutBorrow_deadBorrow hle)
  simp only [Value.toBC, BCValueDeadBorrow] at hdb
  have hpromise : HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ v τ_p :=
    hdb (by rw [BC.LftVar.toFree?_monadLift]; exact .leDead (.mem hα₀) hw.1)
  obtain ⟨π'_b, α'₀, α', τ'_p_0, τ'_p, current',
      hborrow', hfixed, hrelated⟩ :=
    hinv.wellFormed.mlToMbH hloan
  rcases hborrow' with hborrow' | ⟨τ_c, hborrow'⟩
  · have hpath :=
      hinv.wellFormed.mbUnique hread hborrow'
    subst π'_b
    have hvalue := EnvRead.det hread hborrow'
    injection hvalue
    subst_vars
    exact BC.Subtype.trans hpromise hrelated
  · have hpath := hinv.wellFormed.borrowUnique hread hborrow' rfl rfl
    subst π'_b
    cases EnvRead.det hread hborrow'

/-- A hard obligation ready to be performed, decided and typed in `Ξ`; the schedule uses
    `Ξh = kill(Γ, Α) ∪ {hidden(Ω), ∅}`. -/
inductive Env.HardReady
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (Ω : Env) : Prop where
  | resBorrow : ∀ {π : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
      {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value},
      EnvRead Ω π (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f) →
      BC.LftDead Ξ (some α₀) →
      (∀ {π_l : Path} {res vis : Bool} {α_l β_l : Option Lifetime}
        {p_l f_l : BC.Value} {ts_l : List BC.Value} {current : Value},
        EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l) →
        HasType D Δ Ξ ∅ current p ∧
          Forgettable D Δ Ξ ∅ true current) →
      (BC.LftDead Ξ (some β₀) →
        BC.Subtype D Δ.toBC Ξ ∅ (latestFuture p ts) f) →
      HardReady D Δ Ξ Ω
  | cyclicResBorrow : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value},
      EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) →
      BC.LftDead Ξ (some β₀) →
      BC.Subtype D Δ.toBC Ξ ∅ (latestFuture p ts) f →
      HardReady D Δ Ξ Ω
  | shrBorrow : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {τ : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ) →
      (¬ BC.LftLive Ξ α₀) →
      HardReady D Δ Ξ Ω
  | virtualMutLoan : ∀ {π : Path} {α₀ α : Lifetime}
      {v : Value} {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs) →
      (¬ BC.LftLive Ξ α₀) →
      v.NoHardPendingIn Ξ →
      HardReady D Δ Ξ Ω
  | mutBorrow : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Value} {v : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) →
      (¬ BC.LftLive Ξ α₀) →
      (∀ {π_l : Path} {vis : Bool} {α_l : Lifetime}
        {τ_f : BC.Value} {τs : List BC.Value},
        EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
        HasType D Δ Ξ ∅ v τ_f) →
      HardReady D Δ Ξ Ω
  /-- A hard pinned mutable borrow, whose content is typed at its loan's base future type by
      `pinned_links`; it is ended by `ReorgEnd-PinnedMutableBorrow-Kill` or `-Cyclic`. -/
  | pinnedMutBorrow : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Value} {v : Value},
      EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v) →
      (¬ BC.LftLive Ξ α₀) →
      (∀ {π_l : Path} {vis : Bool} {α_l : Lifetime}
        {τ_f : BC.Value} {τs : List BC.Value},
        EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
        HasType D Δ Ξ ∅ v τ_f) →
      HardReady D Δ Ξ Ω
  /-- A hard cyclic mutable loan has a nonempty target-dead current lifetime. It
      stores no value and has no initial lifetime, so `ReorgEnd-CyclicMutableLoan`
      ends it in a single simple step. -/
  | cyclicMutLoan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      (¬ BC.LftLiveOpt Ξ α) →
      HardReady D Δ Ξ Ω

private theorem Env.ReorgInvariant.ready_resBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {π : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω π (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f))
    (hd : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α₀)) : Env.HardReady D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω := by
  refine .resBorrow hr hd ?_ (hinv.pending_resBorrow_return hfacts hr)
  intro π_l res vis α_l β_l p_l f_l ts_l current hloan
  obtain ⟨π_l', res', vis', α_l', β_l', p_l', f_l', ts_l', current', hloan', hp, hf⟩ :=
    hinv.wellFormed.rbToRlH hr
  have hpath := hinv.wellFormed.loanUnique hloan hloan' rfl rfl
  subst π_l'
  cases hloan.det hloan'
  obtain ⟨ht, hf⟩ := hinv.pending_resLoan_current hfacts hloan hd
  exact ⟨BC.Subtype.trans ht hp, hf⟩

private theorem Env.ReorgInvariant.ready_cyclicResBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {π : Path} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts))
    (hd : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some β₀)) : Env.HardReady D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω :=
  .cyclicResBorrow hr hd (hinv.pending_cyclicResBorrow_return hfacts hr hd)

private theorem Env.ReorgInvariant.ready_of_hardMutBorrowSet {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    (hne : (Ω.hardMutBorrowSetFor (Env.hctx (Γ.killSet Alpha) Ω)).Nonempty) :
    Env.HardReady D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω := by
  /- **No scheduling.**  Recursive ADTs make the borrow graph cyclic, so there
     is no acyclicity to search a leaf in. Any element of the nonempty set is
     taken instead: `Env.ReorgInvariant.end_mutBorrow` does not demand that the
     retained value be free of hard obligations, so *every* hard mutable borrow
     is ready, and progress comes from the finite runtime `Env.hardCountIn`
     alone. -/
  obtain ⟨ℓ, hℓ⟩ := hne
  obtain ⟨π, α₀, α, τ_p_0, τ_p, v, hborrow, hα₀⟩ :=
    Env.mem_hardMutBorrowSetFor.mp hℓ
  rcases hborrow with hborrow | ⟨τ_c, hborrow⟩
  · exact .mutBorrow hborrow hα₀ (fun hloan =>
      hinv.pending_mutBorrow_hasFutureType hfacts hborrow hα₀ hloan)
  · refine .pinnedMutBorrow hborrow hα₀ (fun hloan => ?_)
    obtain ⟨π_l', vis', α_l', τ_f', τs', hloan', -, htype⟩ := hinv.pinnedLinks.at_hctx hborrow
    have hpath := hinv.wellFormed.loanUnique hloan hloan' rfl rfl
    subst hpath
    have hval := hloan.det hloan'
    injection hval with _ _ _ _ hτ
    subst hτ
    exact htype

private theorem Env.ReorgInvariant.exists_hardReady {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    (hpos : 0 < Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω)) :
    Env.HardReady D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω := by
  by_cases hne : (Ω.hardMutBorrowSetFor (Env.hctx (Γ.killSet Alpha) Ω)).Nonempty
  · exact hinv.ready_of_hardMutBorrowSet hfacts hne
  · obtain ⟨π, r, hread, hhead, hinner⟩ :=
      Env.hardCount_pos_ready_read hpos
    cases hhead with
    | resBorrow hr hpending =>
        subst hr
        have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
        refine hinv.ready_resBorrow hfacts hread (.mem ?_)
        intro hl
        exact hpending ⟨hl, hw.1.live hl, hw.2.2.1.live hl⟩
    | resLoan hr hpending =>
        subst hr
        have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
        obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hborrow, hp, hf⟩ :=
          hinv.wellFormed.rlToRbH hread
        refine hinv.ready_resBorrow hfacts hborrow (.mem ?_)
        intro hl
        have hβ₀ := hw.2.2.1.live hl
        obtain ⟨β, he, hβ⟩ := hw.2.1.live_right _ rfl hβ₀
        refine hpending ⟨hl, hβ₀, ?_⟩
        rw [he]
        exact hβ
    | cyclicResBorrow hr hpending =>
        subst hr
        exact hinv.ready_cyclicResBorrow hfacts hread (.mem hpending)
    | cyclicResLoan hr hpending =>
        subst hr
        have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
        obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hborrow, ht, hf⟩ :=
          hinv.wellFormed.crlToCrbH hread
        refine hinv.ready_cyclicResBorrow hfacts hborrow (.mem ?_)
        intro hl
        exact hpending ⟨hl, hw.1.live hl⟩
    | @mutLoanFixed vis' ℓ' α'₀ α' τ'_f τs' hr hfixed =>
        subst hr
        obtain ⟨π_b, β, τ_p_0, τ_p, v, hborrow, hα₀⟩ :=
          hinv.pending_mutLoan_borrow hread (Or.inl hfixed)
        exact (hne ⟨ℓ', Env.mem_hardMutBorrowSetFor.mpr
          ⟨π_b, α'₀, β, τ_p_0, τ_p, v, hborrow, hα₀⟩⟩).elim
    | @mutLoanCurrent vis' ℓ' α'₀ α' τ'_f τs' hr hcurrent =>
        subst hr
        obtain ⟨π_b, β, τ_p_0, τ_p, v, hborrow, hα₀⟩ :=
          hinv.pending_mutLoan_borrow hread (Or.inr hcurrent)
        exact (hne ⟨ℓ', Env.mem_hardMutBorrowSetFor.mpr
          ⟨π_b, α'₀, β, τ_p_0, τ_p, v, hborrow, hα₀⟩⟩).elim
    | @mutBorrow ℓ' α'₀ α' τ'_p_0 τ'_p v' hr hfixed =>
        subst hr
        exact (hne ⟨ℓ', Env.mem_hardMutBorrowSetFor.mpr
          ⟨π, α'₀, α', τ'_p_0, τ'_p, v', Or.inl hread, hfixed⟩⟩).elim
    | @pinnedMutBorrow ℓ' α'₀ β' τ'_p_0 τ'_p τ'_c v' hr hfixed =>
        subst hr
        exact (hne ⟨ℓ', Env.mem_hardMutBorrowSetFor.mpr
          ⟨π, α'₀, β', τ'_p_0, τ'_p, v', Or.inr ⟨τ'_c, hread⟩, hfixed⟩⟩).elim
    | @virtualMutLoanFixed α'₀ α' v' τ'_f τs' hr hfixed =>
        subst hr
        exact .virtualMutLoan hread hfixed hinner
    | @virtualMutLoanCurrent α'₀ α' v' τ'_f τs' hr hcurrent =>
        subst hr
        have hfixed : ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α'₀ := by
          intro hlive
          have hle :=
            (Env.wellFormed_read_at
              hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf).2.1
          have hlive' :=
            hle.live hlive
          exact hcurrent hlive'
        exact .virtualMutLoan hread hfixed hinner
    | @shrBorrow ℓ' α'₀ τ'₀ α' τ' hr hfixed =>
        subst hr
        exact .shrBorrow hread hfixed
    | cyclicMutLoan hr hmem =>
        subst hr
        exact .cyclicMutLoan hread hmem

/-- The pinned analogue of `Env.ReorgInvariant.end_mutBorrow_dead_checked` (HardStep): a hard
    pinned mutable borrow whose content is typed at its loan's base future type (`hfuture`, from
    `Env.ReorgInvariant.pinnedLinks`) is ended by `ReorgEnd-PinnedMutableBorrow-Kill` when its loan
    is disjoint from it, and by `-Cyclic` when the loan lies inside its content. -/
private theorem Env.ReorgInvariant.end_pinnedMutBorrow_dead_checked {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Value} {v : Value}
    (hborrow : EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v))
    (hα₀ : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α₀))
    (hfuture : ∀ {π_l : Path} {vis : Bool} {α_l : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ v τ_f)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω)) :
    ∃ Ω',
      ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω') ∧
      Ω'.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) <
        Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ∧
      BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r := by
  have hwfH : Env.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω true :=
    hinv.wellFormed.hctx_self' (Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha)
  obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, hdichotomy,
      v_r, hsequence, hto_r, hwf_r, hvalid_r, hclean_r, hlinks_r⟩ :=
    hinv.restore_pinnedMutBorrow_at hborrow hα₀ (fun hl => hfuture hl)
  by_cases hdisj : Path.Disjoint π_l π_b
  case neg =>
    obtain ⟨Ω', -, -, -, -, -, -, hchk, -, -, hlt, hend', hinv', hnosb'⟩ :=
      hinv.end_pinnedMutBorrow_cyclic_checked hborrow hα₀ hloan
        (hdichotomy.resolve_left hdisj) (hfuture hloan) hnosb
    exact ⟨Ω', hchk, hinv', hnosb', hlt, hend'⟩
  obtain ⟨π_src, v_src, P_src, hsrc, houter⟩ :
      ∃ (π_src : Path) (v_src : Value) (P_src : Projs),
        EnvRead Ω π_src v_src ∧
        OuterSharedLoans (Env.hctx (Γ.killSet Alpha) Ω) Ω ∅ π_src v_src P_src
          (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π_l) π_l := by
    rcases Env.outerSharedLoans_alphaAt (Γ := (Env.hctx (Γ.killSet Alpha) Ω))
        hinv.wellFormed.bindingsWf hinv.wellFormed.cmbHasCml hloan hinv.wellFormed.declsWf with
      hwalk | hfroz
    · exact hwalk
    · simp only [Value.Frozen] at hfroz
      exact (hα₀.not_live ((Env.hctx (Γ.killSet Alpha) Ω).frozenLive hfroz.1)).elim
  obtain ⟨α'_l, hsplit⟩ :
      ∃ α'_l : Option Lifetime,
        (BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α_l ∧ α'_l = some α_l) ∨
          (BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α_l) ∧ α'_l = none) := by
    by_cases hα_l : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α_l)
    · exact ⟨none, Or.inr ⟨hα_l, rfl⟩⟩
    · exact ⟨some α_l, Or.inl ⟨BC.LftLiveNonempty.of_not_dead (α := some α_l) hα_l, rfl⟩⟩
  obtain ⟨Ω₁, hwrite_b⟩ :=
    hborrow.write_exists (new := .deadMutBorrow none τ_p_0 τ_p (v.sharedCore D) τ_c)
  have hloan₁ : EnvRead Ω₁ π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
    (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
  obtain ⟨Ω₂, hwrite_l⟩ :=
    hloan₁.write_exists (new := if vis then Value.fakeMutLoan α'_l v_r else v_r)
  have hstep : DirectReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω₂ :=
    .pinnedMutBorrowKill hborrow hloan hdisj.symm hα₀ hsplit hwrite_b hsrc houter hsequence
      hwrite_l
  have hbalanceBorrow :=
    Env.hardCount_write_balance (Γ := (Env.hctx (Γ.killSet Alpha) Ω)) hborrow hwrite_b
  have hbalanceLoan :=
    Env.hardCount_write_balance (Γ := (Env.hctx (Γ.killSet Alpha) Ω)) hloan₁ hwrite_l
  have hdeadZero :
      (Value.deadMutBorrow none τ_p_0 τ_p (v.sharedCore D) τ_c).hardCountIn
        (Env.hctx (Γ.killSet Alpha) Ω) = 0 := rfl
  have hborrowCount :
      (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v).hardCountIn
          (Env.hctx (Γ.killSet Alpha) Ω) =
        1 + v.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) := by
    simp only [Value.hardCountIn_pinnedMutBorrow, hα₀.not_live, not_false_eq_true, ↓reduceIte]
  have hloanPos :
      0 < (Value.mutLoan vis ℓ α₀ α_l τ_f τs).hardCountIn
        (Env.hctx (Γ.killSet Alpha) Ω) := by
    simp only [Value.hardCountIn_mutLoan, hα₀.not_live, not_false_eq_true, ↓reduceIte]
    omega
  have hgivenCount :
      (if vis then Value.fakeMutLoan α'_l v_r else v_r).hardCountIn
          (Env.hctx (Γ.killSet Alpha) Ω) =
        v_r.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) := by
    cases vis with
    | true => rfl
    | false => rfl
  have hclean_v := Value.hardCountIn_le_of_forall (Γ := Env.hctx (Γ.killSet Alpha) Ω) hclean_r
  rw [hdeadZero] at hbalanceBorrow
  obtain ⟨Ω_r, hto, hend⟩ := hinv.bcEnd
  rw [← hto] at hend
  have hβdead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) β_c :=
    (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf).2.2.2.2.2.2
  have htarget₁ : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₁.toBC Ω'_r :=
    BC.Env.EndLifetimes.write_left_llbca hend hborrow hwrite_b (by
      intro target hold
      have hold' :
          BC.Value.EndLifetimes D (Γ.killSet Alpha) (.mutBorrow β_c τ_p τ_c) target := by
        simpa only [Value.toBC] using hold
      simpa [Value.toBC] using
        BC.Value.EndLifetimes.mutBorrow_none_left (BC.LftDead.of_hctx hβdead) hold')
  have htarget₂ : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₂.toBC Ω'_r :=
    BC.Env.EndLifetimes.write_left_llbca htarget₁ hloan₁ hwrite_l (by
      intro target hold
      cases vis with
      | true =>
          show BC.Value.EndLifetimes D (Γ.killSet Alpha)
            (Value.fakeMutLoan α'_l v_r).toBC target
          simp only [Value.toBC]
          rw [hto_r]
          rcases hsplit with ⟨-, rfl⟩ | ⟨hα_l, rfl⟩
          · simpa [Value.toBC] using hold
          · have hold' :
                BC.Value.EndLifetimes D (Γ.killSet Alpha)
                  (.mutLoan (some α_l) (latestFuture τ_f τs)) target := by
              simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some,
                BC.LftVar.ofOpt_none] using hold
            simpa [Value.toBC] using
              BC.Value.EndLifetimes.mutLoan_none_left (BC.LftDead.of_hctx hα_l) hold'
      | false =>
          show BC.Value.EndLifetimes D (Γ.killSet Alpha) v_r.toBC target
          rw [hto_r]
          simpa only [Value.toBC] using hold)
  have hfacts := Env.giveBack_pinnedMutBorrow_facts (Ξ := Env.hctx (Γ.killSet Alpha) Ω)
    hinv.wellFormed.declsWf hinv.wellFormed.bindingsWf hinv.allValid hborrow
  have hvalid₁ : ∀ p ∈ Ω₁.bindings, p.2.AllValidLifetimes (Env.hctx Γ Ω) :=
    hwrite_b.allValid_in (fun r hr => id (hinv.allValid r hr))
      (Value.AllValidLifetimes.hctx_iff.mpr hfacts.2.2.2)
  have hvalid₂ : Env.AllValidLifetimes Γ Ω₂ := by
    have hnew :
        (if vis then Value.fakeMutLoan α'_l v_r else v_r).AllValidLifetimes
          (Env.hctx Γ Ω) := by
      cases vis with
      | true =>
          refine ⟨?_, Value.AllValidLifetimes.hctx_iff.mpr hvalid_r⟩
          rcases hsplit with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact (hinv.allValid.read_hctx hloan).2.1
          · trivial
      | false => exact Value.AllValidLifetimes.hctx_iff.mpr hvalid_r
    intro r hr
    rw [ReorgEnd.hctx_eq (.single hstep)]
    exact (hwrite_l.allValid_in hvalid₁ hnew r hr)
  have hendable_r :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable
        D Δ (Env.hctx (Γ.killSet Alpha) Ω) →
      v_r.Endable D Δ (Env.hctx (Γ.killSet Alpha) Ω) := by
    intro hold
    simp only [Value.Endable] at hold
    have h := Value.Endable.of_toBC (Γ := Env.hctx (Γ.killSet Alpha) Ω) (Alpha := ∅)
      hto_r (subset_refl _) hwf_r
      (fun α hα => by
        rw [BC.LftCtx.killSet_empty]
        exact (Env.hctx (Γ.killSet Alpha) Ω).frozenLive hα)
      (by rw [BC.LftCtx.killSet_empty]; exact hold)
    rwa [BC.LftCtx.killSet_empty] at h
  have hα'_l : BC.LftLe (Env.hctx (Γ.killSet Alpha) Ω) α'_l (some α_l) := by
    rcases hsplit with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .refl rfl
    · exact .deadLe .empty
  have hpres : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω₂ ∧
      Ω₂.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω₂) :=
    hinv.preserve_giveBack_dead_of hnosb hborrow (.pinned τ_c) hloan hdisj hα₀ hfacts rfl
      hwrite_b hsequence hto_r hwf_r hendable_r hlinks_r hα'_l hwrite_l hstep hvalid₂ htarget₂
  exact ⟨Ω₂, ReorgEnd.Checked.single hwfH hinv.cyclicResPairsUnderVar hstep hinv,
    hpres.1, hpres.2, by omega, htarget₂⟩

private theorem Env.HardReady.perform_checked {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hready : Env.HardReady D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω)) :
    ∃ Ω',
      ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω') ∧
      Ω'.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) <
        Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ∧
      BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r := by
  have hwfH : Env.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω true :=
    hinv.wellFormed.hctx_self' (Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha)
  cases hready with
  | @resBorrow π_b res_b ℓ α₀ α_b β₀ β_b p_b f_b_0 f_b ts_b hborrow hdead htyped hreturn =>
      obtain ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, current, hloan, hpromise, hfuture⟩ :=
        hinv.wellFormed.rbToRlH hborrow
      obtain ⟨hcurrent, hforgetCurrent⟩ := htyped hloan
      rcases hloan.resBorrow_disjoint_or_inside hborrow with hdisj | ⟨P, hπ, hinner⟩
      · by_cases hpaired : ∃ (k : LoanId) (a₀ : Lifetime) (a_l : Option Lifetime)
            (p_i : BC.Value) (child : Value) (b₀ b_l : Lifetime)
            (f_i : BC.Value) (ts_i : List BC.Value)
            (π_i : Path) (res_b_i : Bool) (a_b : Lifetime) (b_b : Option Lifetime)
            (p_ib f_ib_0 f_ib : BC.Value) (ts_ib : List BC.Value),
            current = .resLoan false k a₀ a_l p_i child true b₀ b_l f_i ts_i ∧
            EnvRead Ω π_i (.resBorrow res_b_i k a₀ a_b p_ib ts_ib b₀ b_b f_ib_0 f_ib) ∧
            BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some a₀) ∧
            child.NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω) ∧
            BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) b₀ ∧ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) b_l ∧
            π_l.pos ≠ π_b.pos ∧ π_i.pos ≠ π_l.pos ∧ π_i.pos ≠ π_b.pos
        case pos =>
          obtain ⟨k, a₀, a_l, p_i, child, b₀, b_l, f_i, ts_i,
            π_i, res_b_i, a_b, b_b, p_ib, f_ib_0, f_ib, ts_ib, he, hinnerBorrow,
            hinnerDead, hnh, hb₀, hb_l, houterPos, hinnerLoanPos, hinnerBorrowPos⟩ := hpaired
          subst current
          have hinnerLoan := hloan.append (.resLoan rfl rfl (.base rfl rfl))
          obtain ⟨π_i', res_b_i', a_b', b_b', p_ib', f_ib_0', f_ib', ts_ib', hpartner, hp_i, hf_i⟩ :=
            hinv.wellFormed.rlToRbH hinnerLoan
          have hpath := hinv.wellFormed.borrowUnique hinnerBorrow hpartner rfl rfl
          subst π_i'
          cases hinnerBorrow.det hpartner
          exact hinv.resBorrow_activate_paired_checked hnosb hloan hborrow hinnerBorrow
            hdead hinnerDead hcurrent hfuture hp_i hf_i hnh hb₀ hb_l
            houterPos hinnerLoanPos hinnerBorrowPos
        case neg =>
          obtain ⟨Ω₁, Ω₂, returned, hseq, hto, hw, hl, -, hwLoan, hwBorrow, -, hstrict, htarget⟩ :=
            hinv.resBorrow_activation_step hloan hborrow hdead hdisj hcurrent
          obtain ⟨hchk, hinv₂, hnosb₂⟩ := hinv.resBorrow_activate_invariant hnosb hloan hborrow
            hdead hdisj hcurrent hfuture hseq hw hl hto hwLoan hwBorrow
          exact ⟨Ω₂, hchk, hinv₂, hnosb₂, hstrict, htarget⟩
      · obtain ⟨Ω', cut, hwrite, hlocal, hto, houterWrite, hstep, hstrict, htarget⟩ :=
          hinv.resBorrow_cyclic_step hloan hinner hdead
        have hk0 := BC.LftCtx.killSet_empty (Env.hctx (Γ.killSet Alpha) Ω)
        have hnosb' : Ω'.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω) :=
          Env.resBorrow_cyclic_noHardShr hloan hwrite houterWrite hnosb
        have hforgetCut : Forgettable D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ true cut := by
          have h := hlocal.forgettable (EndFieldCtx.self _) ForgetSide.inside
            (by rw [hk0]; exact hforgetCurrent)
          rwa [hk0] at h
        have hwCut : cut.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ true := by
          have h := hlocal.wellFormed
          rwa [hk0] at h
        have hlLoan := hinv.allValid.read_hctx hloan
        have hlBorrow := hinv.allValid.read_hctx hborrow
        have hlCut : cut.AllValidLifetimes (Env.hctx Γ Ω) :=
          hlLoan.2.2.2.2.1.write hwrite (Value.resBorrow_cyclic_lifetimes hlBorrow)
        have hcHL : cut.HiddenLive (Env.hctx (Γ.killSet Alpha) Ω) := by
          intro η hη
          rcases hwrite.hidden_subset η hη with h | h
          · exact (hloan.append (.resLoan rfl rfl (.base rfl rfl))).hiddenLive_hctx _ η h
          · cases res_b <;> simp [Value.hidden] at h
        have hcAD : cut.AnchorsDead (Env.hctx (Γ.killSet Alpha) Ω) :=
          hwrite.anchorsDead (by cases res_b <;> simp [Value.AnchorsDead])
            (Value.AnchorsDead.hctx_iff_hctx.mp (hloan.resLoan_anchorsDead hinv.hiddenWf.2.2.2.2
              (Iff.rfl.mp hdead)))
        have hlocal' := hinv.resBorrow_cyclic_local hloan hdead hwCut hto hforgetCut
          (Value.AllValidLifetimes.hctx_iff.mp hlCut)
          hcHL hcAD houterWrite
        obtain ⟨hhidMem, hhw'⟩ := Env.HiddenWfEnd.reorgEnd_selfref_hctx (.single hstep) hinv.hiddenWf
        have hctx' : Env.hctx (Γ.killSet Alpha) Ω' = Env.hctx (Γ.killSet Alpha) Ω :=
          id (ReorgEnd.hctx_eq (.single hstep))
        have hkillLive : ∀ {a : Lifetime}, BC.LftLive (Γ.killSet Alpha) a →
            BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) a :=
          fun h => (Env.hctx_live_mem_iff _ _ _).2 (Or.inl h)
        refine ⟨Ω', ReorgEnd.Checked.single hwfH hinv.cyclicResPairsUnderVar hstep hinv,
          ?_, by rw [hctx']; exact hnosb', hstrict, htarget⟩
        have hlCutBC : cut.toBC.AllValidLifetimes (Env.hctx Γ Ω) :=
          toBC_allLive (hwCut.weak hinv.wellFormed.declsWf) hlCut rfl
        have hlOut : Env.AllValidLifetimes Γ Ω' := by
          intro r hr
          rw [ReorgEnd.hctx_eq (.single hstep)]
          exact (houterWrite.allValid_in (fun r hr => id (hinv.allValid r hr))
            (Value.resLoan_cyclic_lifetimes hlLoan hlCut hlCutBC) r hr)
        have hwf'H := Env.activateCyclic_wellFormed hwfH (Env.hctx_idem (Γ.killSet Alpha) Ω) hloan hinner hwrite hto houterWrite
          hwCut hlocal' hdead hcurrent hfuture hforgetCurrent hnosb hlCut
          (Env.hctx_hctx_of_hctx_eq (Γ.killSet Alpha) (ReorgEnd.hctx_eq (.single hstep))) hcAD
        have hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω' true :=
          hwf'H.congr_hctx ((id (ReorgEnd.hctx_eq (.single hstep))).trans
            ((Env.hctx_idem _ _).trans hctx'.symm)) hinv.wellFormed.tyVarsWf
        obtain ⟨hallΞ', hdropΞ'⟩ := hinv.resBorrow_cyclic_killSide hloan hdead hwCut hto
          hforgetCut (Value.AllValidLifetimes.hctx_iff.mp hlCut) hcHL hcAD houterWrite
        have hendable' : Env.EndableOrNoHard D Δ (Env.hctx (Γ.killSet Alpha) Ω')
            (Env.hctx (Γ.killSet Alpha) Ω') Ω' :=
          Env.EndableOrNoHard.of_hctx_eq hctx' hallΞ'
        have hdrop' : Env.AnonDroppable D Δ (Env.hctx (Γ.killSet Alpha) Ω') Ω' := by
          rw [hctx']
          exact hdropΞ'
        exact
          { group := hinv.group
            endable := hendable'
            allValid := hlOut
            bcEnd := ⟨Ω'.toBC, rfl, htarget⟩
            wellFormed := hwf
            anonDroppable := hdrop'
            cyclicResPairsUnderVar := Env.CyclicResPairsUnderVar.envWrite_no_var
              hinv.cyclicResPairsUnderVar hinv.wellFormed hwf hloan houterWrite
              ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).envRead_no_var hloan
                (fun hf => hdead.not_live (hkillLive ((Γ.killSet Alpha).frozenLive hf.1))))
              (by
                have he := hwrite.varPayloads_eq_of_no_var hinner
                  ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).read_no_var
                    (hloan.append (.resLoan rfl rfl (.base rfl rfl))) hinner
                    (fun hf => hdead.not_live (hkillLive ((Γ.killSet Alpha).frozenLive hf.1))))
                  (by simp only [apply_ite Call.varPayloads, Call.varPayloads, ite_self])
                simpa only [Value.activationCyclicResLoan, Value.reservedFutureView,
                  apply_ite Call.varPayloads, Call.varPayloads, ite_self] using he)
            borrowDepAcyclic := hstep.borrowDepAcyclic hinv.borrowDepAcyclic
            hiddenWf := hhw'
            pinnedLinks :=
              (Env.activateCyclic_pinnedLinksAt hloan hinner hwrite hto houterWrite
                hinv.pinnedLinks.at_hctx).toPinnedLinks_of_hidden (ReorgEnd.hctx_eq (.single hstep))
            varFrozen := hinv.varFrozen.write_samePayloads hloan houterWrite
                ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).envRead_no_var hloan
                  (fun hf => hdead.not_live (hkillLive ((Γ.killSet Alpha).frozenLive hf.1))))
                (by
                  have he := hwrite.varPayloads_eq_of_no_var hinner
                    ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).read_no_var
                      (hloan.append (.resLoan rfl rfl (.base rfl rfl))) hinner
                      (fun hf => hdead.not_live (hkillLive ((Γ.killSet Alpha).frozenLive hf.1))))
                    (by simp only [apply_ite Call.varPayloads, Call.varPayloads, ite_self])
                  simpa only [Value.activationCyclicResLoan, Value.reservedFutureView,
                    apply_ite Call.varPayloads, Call.varPayloads, ite_self] using he) }
  | @cyclicResBorrow π_b ℓ Α_c β₀ β_b f_b_0 f_b p ts_b hborrow hdead hreturn =>
      obtain ⟨π_l, vis, β_l, f_l, ts_l, current, hloan, hcurrent, hfuture⟩ :=
        hinv.wellFormed.crbToCrlH hborrow
      rcases hloan.cyclicResBorrow_disjoint_or_inside hborrow with hdisj | hinside
      · exact hinv.end_cyclicResBorrow_disjoint_checked hnosb hloan hborrow
          hcurrent hfuture hdisj hdead hreturn
      · obtain ⟨P, hP⟩ := hinside.2
        have hpath : π_b = ⟨π_l.pos, (π_l.projs ++ [PathElem.loan]) ++ P⟩ := by
          cases π_b with
          | mk pos projs =>
              have he : pos = π_l.pos := hinside.1.symm
              subst pos
              exact congrArg (fun Q => (⟨π_l.pos, Q⟩ : Path)) hP.symm
        have hb' : EnvRead Ω ⟨π_l.pos, (π_l.projs ++ [PathElem.loan]) ++ P⟩
            (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b) := hpath ▸ hborrow
        obtain ⟨w, hw, hinner⟩ := hb'.split
        have he : w = current := hw.det (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
        subst w
        obtain ⟨cut, v_p, v_f, hwrite, hcut, hseqP, hseqF, htoP, htoF,
            hwF, hlF, hlinksP, hlinksF, hmass, hcutMass⟩ :=
          hinv.prepare_cyclicResBorrow_return hloan hinner hcurrent hfuture hdead hreturn
        obtain ⟨Ω', β'_l, hβ, houterWrite, hstep, hstrict, htarget⟩ :=
          hinv.cyclicResBorrow_return_step hloan hinner hdead hwrite hseqP hseqF htoF
            (lt_of_le_of_lt hmass hcutMass)
        have hnosb' : Ω'.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω) :=
          Env.cyclicResBorrow_return_noHardShrBorrow hloan hwrite hlinksP hlinksF houterWrite hnosb
        obtain ⟨hhidMem, hhw'⟩ := Env.HiddenWfEnd.reorgEnd_selfref_hctx (.single hstep) hinv.hiddenWf
        have hctx' : Env.hctx (Γ.killSet Alpha) Ω' = Env.hctx (Γ.killSet Alpha) Ω :=
          id (ReorgEnd.hctx_eq (.single hstep))
        refine ⟨Ω', ReorgEnd.Checked.single hwfH hinv.cyclicResPairsUnderVar hstep hinv,
          ?_, by rw [hctx']; exact hnosb', hstrict, htarget⟩
        have hk0 := BC.LftCtx.killSet_empty (Env.hctx (Γ.killSet Alpha) Ω)
        have hliveΞ : ∀ x ∈ Ω.hidden, x ∈ (Env.hctx (Γ.killSet Alpha) Ω).live :=
          fun x hx => (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx)
        have hliveΞ' : ∀ x ∈ Ω'.hidden, x ∈ (Env.hctx (Γ.killSet Alpha) Ω).live :=
          fun x hx => hliveΞ x ((hhidMem x).1 hx)
        have hkillLive : ∀ {a : Lifetime}, BC.LftLive (Γ.killSet Alpha) a →
            BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) a :=
          fun h => (Env.hctx_live_mem_iff _ _ _).2 (Or.inl h)
        have hfHL : v_f.HiddenLive (Env.hctx (Γ.killSet Alpha) Ω) := by
          intro η hη
          rw [hseqF.hidden_eq, hseqP.hidden_eq] at hη
          rcases hwrite.hidden_subset η hη with h | h
          · exact (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl))).hiddenLive_hctx _ η h
          · simp [Value.hidden] at h
        have hfAD : v_f.AnchorsDead (Env.hctx (Γ.killSet Alpha) Ω) :=
          hseqF.anchorsDead (hseqP.anchorsDead (hwrite.anchorsDead (by simp [Value.AnchorsDead])
            (Value.AnchorsDead.hctx_iff_hctx.mp (hloan.anchorsContained hinv.hiddenWf.2.2.2.2).1)))
        obtain ⟨hlocal, hallΞ', hdropΞ'⟩ := hinv.preserve_cyclicResBorrow_return_local hloan
          hdead hβ htoF hwF hlF hfHL hfAD houterWrite
        have hlLoan := hinv.allValid.read_hctx hloan
        have hβValid : BC.LftLiveOpt (Env.hctx Γ Ω) β'_l := by
          rw [hβ]
          split
          · trivial
          · exact hlLoan.2.1
        have hlNew : (if vis then Value.fakeMutLoan β'_l v_f else v_f).AllValidLifetimes
            (Env.hctx Γ Ω) := by
          cases vis with
          | false => exact Value.AllValidLifetimes.hctx_iff.mpr hlF
          | true => exact ⟨hβValid, Value.AllValidLifetimes.hctx_iff.mpr hlF⟩
        have hlOut : Env.AllValidLifetimes Γ Ω' := by
          intro r hr
          rw [ReorgEnd.hctx_eq (.single hstep)]
          exact (houterWrite.allValid_in (fun r hr => id (hinv.allValid r hr))
            hlNew r hr)
        have hendable' : Env.EndableOrNoHard D Δ (Env.hctx (Γ.killSet Alpha) Ω')
            (Env.hctx (Γ.killSet Alpha) Ω') Ω' :=
          Env.EndableOrNoHard.of_hctx_eq hctx' hallΞ'
        have hdrop' : Env.AnonDroppable D Δ (Env.hctx (Γ.killSet Alpha) Ω') Ω' := by
          rw [hctx']
          exact hdropΞ'
        suffices hboth : Env.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω' true ∧
            Env.PinnedLinks D Δ (Γ.killSet Alpha) Ω' by
          obtain ⟨hwf'H, hpinLinks'⟩ := hboth
          have hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω' true :=
            hwf'H.congr_hctx ((id (ReorgEnd.hctx_eq (.single hstep))).trans
            ((Env.hctx_idem _ _).trans hctx'.symm)) hinv.wellFormed.tyVarsWf
          exact
            { group := hinv.group
              endable := hendable'
              allValid := hlOut
              bcEnd := ⟨Ω'.toBC, rfl, htarget⟩
              wellFormed := hwf
              anonDroppable := hdrop'
              cyclicResPairsUnderVar := Env.CyclicResPairsUnderVar.envWrite_no_var
                hinv.cyclicResPairsUnderVar hinv.wellFormed hwf hloan houterWrite
                ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).envRead_no_var hloan
                  (fun hf => hdead.not_live (hkillLive ((Γ.killSet Alpha).frozenLive hf.1))))
                (by
                  have he := hwrite.varPayloads_eq_of_no_var hinner
                    ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).read_no_var
                      (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl))) hinner
                      (fun hf => hdead.not_live (hkillLive ((Γ.killSet Alpha).frozenLive hf.1))))
                    (by simp only [Call.varPayloads])
                  have hs := (Call.sequence_varPayloads hseqF).trans
                    ((Call.sequence_varPayloads hseqP).trans he)
                  cases vis with
                  | false | true =>
                      simpa only [Bool.false_eq_true, ↓reduceIte, Call.varPayloads] using hs)
              borrowDepAcyclic := hstep.borrowDepAcyclic hinv.borrowDepAcyclic
              hiddenWf := hhw'
              pinnedLinks := hpinLinks'
              varFrozen := hinv.varFrozen.write_samePayloads hloan houterWrite
                  ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).envRead_no_var hloan
                    (fun hf => hdead.not_live (hkillLive ((Γ.killSet Alpha).frozenLive hf.1))))
                  (by
                    have he := hwrite.varPayloads_eq_of_no_var hinner
                      ((hinv.varFrozen.mono hinv.group.killSet_frozen.symm.subset).read_no_var
                        (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl))) hinner
                        (fun hf => hdead.not_live (hkillLive ((Γ.killSet Alpha).frozenLive hf.1))))
                      (by simp only [Call.varPayloads])
                    have hs := (Call.sequence_varPayloads hseqF).trans
                      ((Call.sequence_varPayloads hseqP).trans he)
                    cases vis with
                    | false | true =>
                        simpa only [Bool.false_eq_true, ↓reduceIte, Call.varPayloads] using hs) }
        have hΓ' : Env.hctx (Env.hctx (Γ.killSet Alpha) Ω) Ω' = Env.hctx (Γ.killSet Alpha) Ω :=
          Env.hctx_hctx_of_hctx_eq _ (ReorgEnd.hctx_eq (.single hstep))
        have hlinks := hlinksP.compose hlinksF
        have hwBorrow := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
        have hβDead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) β_b := .leDead hdead hwBorrow.1
        have hbackCut : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅
            (Value.deadMutBorrow none f_b_0 f_b p (latestFuture p ts_b)).toBC
            (Value.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b).toBC := by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hβDead) (.refl rfl) (.refl rfl)
        have hbackRoot : BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet Alpha) Ω) ∅
            (if vis then Value.fakeMutLoan β'_l v_f else v_f).toBC
            (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).toBC := by
          have hle : BC.LftLe (Env.hctx (Γ.killSet Alpha) Ω) β'_l (some β_l) := by
            rw [hβ]
            split
            · exact .deadLe .empty
            · exact .refl rfl
          cases vis with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, htoF]
              exact .refl rfl
          | true =>
              simp only [↓reduceIte, Value.toBC, htoF]
              exact .mutLoan rfl rfl hle (.refl rfl)
        have hreserved := Env.returnReserved_reservedPairs hloan hinner hwrite hlinks houterWrite
          hbackCut hbackRoot hwfH (Env.hctx_idem (Γ.killSet Alpha) Ω)
        have hcutShared : cut.SharedLoanUnique :=
          Env.returnReserved_cut_sharedLoanUnique hloan hwrite hwfH
        have hreturnedShared : v_f.SharedLoanUnique :=
          hseqF.sharedLoanUnique (hseqP.sharedLoanUnique hcutShared)
        have htypeF : HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ v_p f_l := by
          unfold HasType
          rw [htoP]
          exact BC.Subtype.trans hreturn hfuture
        have hwCut : cut.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ true := by
          have h := hcut.wellFormed
          rwa [hk0] at h
        have hcutOrigin : ∀ {Q w} {a : ReturnObservation}, Read cut Q w → a.At w →
            ∃ R u, Read current R u ∧ a.At u := by
          intro Q w a hr ha
          rcases hwrite.read_cases hr with ⟨hp, hs⟩ | ⟨R, he, hi⟩ | ⟨R, he, hn, old, hs, hi⟩
          · exact ⟨_, _, hs, ha⟩
          · have hmem := hi.returnObservations (ReturnObservation.mem_head ha)
            simp only [Value.returnObservations, List.not_mem_nil] at hmem
          · exact ⟨_, _, hs, hi.returnObservation_head hn ha⟩
        have horigin : ∀ {ρ v} {a : ReturnObservation}, EnvRead Ω' ρ v → a.At v →
            ∃ σ w, EnvRead Ω σ w ∧ a.At w := by
          apply EnvWrite.returnObservation_origin houterWrite (fun hr ha => ⟨_, _, hr, ha⟩)
          intro a ha
          have ha' : a ∈ v_f.returnObservations := by
            cases vis with
            | false => simpa only [Bool.false_eq_true, if_false] using ha
            | true => simpa only [if_true, Value.returnObservations] using ha
          have hcutMem := SubtypeSteps.returnObservations hseqP.subtypeSteps
            (SubtypeSteps.returnObservations hseqF.subtypeSteps ha')
          obtain ⟨Q, w, hr, hat⟩ := Value.returnObservations_read hcutMem
          obtain ⟨R, u, hu, hau⟩ := hcutOrigin hr hat
          exact ⟨π_l ++ (.loan :: R), u, hloan.append (.cyclicResLoan rfl rfl hu), hau⟩
        have hsymOrigin {ρ s visible lv} (hr : EnvRead Ω' ρ (.lit (some (s, visible)) lv)) :
            ∃ ρ₀ visible₀ lv₀, EnvRead Ω ρ₀ (.lit (some (s, visible₀)) lv₀) ∧ lv.lit = lv₀.lit := by
          obtain ⟨ρ₀, w, hs, ha⟩ := horigin (a := .symbolic s lv.lit) hr ⟨rfl, rfl⟩
          obtain ⟨visible₀, lv₀, rfl, he⟩ := ReturnObservation.symbolic_at ha
          exact ⟨ρ₀, visible₀, lv₀, hs, he⟩
        have hcondOrigin {ρ s b child pin other} (hr : EnvRead Ω' ρ (.ifThenElse s b child pin other)) :
            ∃ ρ₀ child₀ pin₀ other₀, EnvRead Ω ρ₀ (.ifThenElse s b child₀ pin₀ other₀) := by
          obtain ⟨ρ₀, w, hs, ha⟩ := horigin (a := .conditional s b) hr ⟨rfl, rfl⟩
          obtain ⟨child₀, pin₀, other₀, rfl⟩ := ReturnObservation.conditional_at ha
          exact ⟨ρ₀, child₀, pin₀, other₀, hs⟩
        have hwf'H : Env.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω' true :=
          { declsWf := hinv.wellFormed.declsWf
            tyVarsWf := hwfH.tyVarsWf
            bindingsWf := by simp only [hΓ']; exact hlocal
            symbolicAgreement := fun hr hr' => by
              obtain ⟨ρ, visible, lv, hs, he⟩ := hsymOrigin hr
              obtain ⟨ρ', visible', lv', hs', he'⟩ := hsymOrigin hr'
              exact he.trans ((hinv.wellFormed.symbolicAgreement hs hs').trans he'.symm)
            symbolicConditionalAgreement := fun hr hr' => by
              obtain ⟨ρ, visible, lv, hs, he⟩ := hsymOrigin hr
              obtain ⟨ρ', child, pin, other, hs'⟩ := hcondOrigin hr'
              exact he.trans (hinv.wellFormed.symbolicConditionalAgreement hs hs')
            conditionalAgreement := fun hr hr' => by
              obtain ⟨ρ, child, pin, other, hs⟩ := hcondOrigin hr
              obtain ⟨ρ', child', pin', other', hs'⟩ := hcondOrigin hr'
              exact hinv.wellFormed.conditionalAgreement hs hs'
            mlToMbH := by
              simp only [hΓ']
              exact Env.returnReserved_mlToMb hloan hinner hwrite hlinks houterWrite hwfH
                (Env.hctx_le_of_eq (Env.hctx_idem (Γ.killSet Alpha) Ω))
            mbToMlH := by
              simp only [hΓ']
              exact Env.returnReserved_mbToMl hloan hinner hwrite hlinks houterWrite hwfH
                (Env.hctx_le_of_eq (Env.hctx_idem (Γ.killSet Alpha) Ω))
            cmlToCmbH := by
              simp only [hΓ']
              exact Env.returnReserved_cmlToCmb hloan hinner hwrite hlinks houterWrite
                hbackCut hbackRoot hwfH (Env.hctx_le_of_eq (Env.hctx_idem (Γ.killSet Alpha) Ω))
            cmbToCmlH := by
              simp only [hΓ']
              exact Env.returnReserved_cmbToCml hloan hinner hwrite hlinks houterWrite
                hbackCut hbackRoot hwfH (Env.hctx_le_of_eq (Env.hctx_idem (Γ.killSet Alpha) Ω))
            rlToRbH := by
              simp only [hΓ']
              exact hreserved.rlToRb
            rbToRlH := by
              simp only [hΓ']
              exact hreserved.rbToRl
            crlToCrbH := by
              simp only [hΓ']
              exact hreserved.crlToCrb
            crbToCrlH := by
              simp only [hΓ']
              exact hreserved.crbToCrl
            loanUnique := Env.returnReserved_loanUnique hloan hwrite hlinks houterWrite
              hwfH hreturnedShared
            borrowUnique := Env.returnReserved_borrowUnique hloan hwrite hlinks houterWrite hwfH
            sbToSlH := by
              simp only [hΓ']
              exact Env.returnReserved_sbToSl hwfH (Env.hctx_idem (Γ.killSet Alpha) Ω) hloan hinner hwrite hwCut
                hseqP hseqF htypeF htoF hwF hdead houterWrite hlocal hnosb }
        exact ⟨hwf'H,
          (Env.returnReserved_pinnedLinksAt hloan hinner hwrite hlinks houterWrite hbackCut
            hbackRoot hwfH hwf'H.borrowUnique hinv.pinnedLinks.at_hctx).toPinnedLinks_of_hidden (ReorgEnd.hctx_eq (.single hstep))⟩
  | shrBorrow hread hα₀ =>
      exact (hα₀ (hnosb hread)).elim
  | virtualMutLoan hread hα₀ hhard =>
      obtain ⟨Ω', v, α, hsteps, hread',
          hvalid, hnone, hlt, htarget, hinv', hnosb'⟩ :=
        hinv.end_virtualMutLoan_dead_checked hread (.mem hα₀) hhard hnosb
      exact ⟨Ω', hsteps, hinv', hnosb', hlt, htarget⟩
  | mutBorrow hread hα₀ hfuture =>
      rcases hinv.end_mutBorrow_dead_checked hread (.mem hα₀) hfuture hnosb with
        ⟨π_l, Ω', v, α, τ_p_0, τ_p, τ_c_0, τ_c,
          hsteps, hborrow, hloan, hvalid, hlt,
          htarget, hinv', hnosb'⟩ |
        ⟨Ω', ℓ, τ_p_0, τ_p, τ_c_0, τ_c, v_c,
          hsteps, hborrow, hvalid, hlt, htarget, hinv', hnosb'⟩
      · exact ⟨Ω', hsteps, hinv', hnosb', hlt, htarget⟩
      · exact ⟨Ω', hsteps, hinv', hnosb', hlt, htarget⟩
  | pinnedMutBorrow hread hα₀ hfuture =>
      exact hinv.end_pinnedMutBorrow_dead_checked hread (.mem hα₀) hfuture hnosb
  | @cyclicMutLoan π vis ℓ Α_c α τ_f τs hread hmem =>
      /- ReorgEnd-CyclicMutableLoan: a single `DirectSimpleEnd` step drops the
         loan's current lifetime to `∅`. -/
      have hdead : BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) α := by
        cases α with
        | none => exact (hmem trivial).elim
        | some a => exact .mem hmem
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists (new := .cyclicMutLoan vis ℓ Α_c none τ_f τs)
      have hstep : DirectSimpleEnd (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω' :=
        .cyclicMutLoan hread hmem hdead hwrite
      obtain ⟨hinv', hnosb'⟩ := hinv.preserve_simple hnosb hstep
      obtain ⟨Ω_r, hto, hend⟩ := hinv.bcEnd
      rw [← hto] at hend
      refine ⟨Ω', ReorgEnd.Checked.single hwfH hinv.cyclicResPairsUnderVar hstep.toDirect hinv,
        hinv', hnosb', ?_,
        hstep.endTargetOf (fun _ h => BC.LftDead.of_hctx h) hend⟩
      refine Env.hardCount_write_lt hread hwrite ?_
      cases α with
      | none => exact (hmem trivial).elim
      | some a =>
          rw [Value.hardCountIn_cyclicMutLoan, Value.hardCountIn_cyclicMutLoan]
          rw [if_pos hmem]
          split
          · next hnone => exact absurd trivial hnone
          · exact Nat.zero_lt_one

private theorem Env.HardReady.perform {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hready : Env.HardReady D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω)) :
    ∃ Ω',
      ReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω') ∧
      Ω'.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) <
        Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) ∧
      BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r := by
  obtain ⟨Ω', hs, hi, hn, hm, ht⟩ := hready.perform_checked hinv hnosb
  exact ⟨Ω', hs.toReorgEnd, hi, hn, hm, ht⟩

theorem Env.ReorgInvariant.runHard_checked {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω))
    (hfacts : ∀ s, ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω s →
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r s → Env.PhaseOuterFacts D Δ Γ Alpha s) :
    ∃ Ω',
      ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω') ∧
      Ω'.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω) := by
  induction hmeasure : Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) using
      Nat.strong_induction_on generalizing Ω with
  | h n ih =>
    by_cases hzero : Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) = 0
    · exact ⟨Ω, .refl, hinv, hnosb,
        Env.hardCount_eq_zero.mp hzero⟩
    · have hpos : 0 < Ω.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω) :=
        Nat.pos_of_ne_zero hzero
      have hready := hinv.exists_hardReady (hfacts Ω .refl hinv) hpos
      obtain ⟨Ω₁, hsteps, hinv₁, hnosb₁,
          hlt, htarget⟩ :=
        hready.perform_checked hinv hnosb
      have hctx₁ : Env.hctx (Γ.killSet Alpha) Ω₁ = Env.hctx (Γ.killSet Alpha) Ω :=
        id (ReorgEnd.hctx_eq hsteps.toReorgEnd)
      obtain ⟨Ω', hrest, hinv', hnosb', hhard'⟩ :=
        ih (Ω₁.hardCountIn (Env.hctx (Γ.killSet Alpha) Ω₁))
          (by rw [hctx₁, ← hmeasure]; exact hlt) hinv₁ hnosb₁
          (fun s hs hi => hfacts s (hsteps.trans (by rw [hctx₁] at hs; exact hs)) hi) rfl
      rw [hctx₁] at hrest hhard'
      exact ⟨Ω', hsteps.trans hrest,
        hinv', hnosb', hhard'⟩

theorem Env.ReorgInvariant.runHard {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω))
    (hfacts : ∀ s, ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω s →
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r s → Env.PhaseOuterFacts D Δ Γ Alpha s) :
    ∃ Ω',
      ReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω') ∧
      Ω'.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω) := by
  obtain ⟨Ω', hs, hi, hn, hh⟩ := hinv.runHard_checked hnosb hfacts
  exact ⟨Ω', hs.toReorgEnd, hi, hn, hh⟩

end BorrowCheck.LLBCA

end
