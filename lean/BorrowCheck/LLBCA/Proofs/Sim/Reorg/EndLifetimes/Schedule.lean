module

public import BorrowCheck.LLBCA.Proofs.Typing.ForgetMuEntailed
public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Typing.EndableGate

public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.BC.Proofs.EndableExists
public import BorrowCheck.BC.Proofs.ExistsFields
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HardStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.ReservedReturn
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedReturn
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedReturnShared
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.DissolveStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ReservedActivation
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.PairedNormalization
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedActivateShared
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedCyclicActivateShared
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenInvMove
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins

@[expose] public section

namespace BorrowCheck.LLBCA

open private ReturnObservation ReturnObservation.At Value.returnObservations
  ReturnObservation.mem_head Value.returnObservations_read Read.returnObservations
  Write.returnObservation_head SubtypeSteps.returnObservations EnvWrite.returnObservation_origin
  ReturnObservation.symbolic_at ReturnObservation.conditional_at
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins

open scoped Classical

/-- Below a dead lifetime, every member of the filter is dead. -/
private theorem filterLe_dead_of_dead {Γ : BC.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    (hd : BC.LftDead Γ μ) : ∀ β ∈ BC.LftSet.filterLe Γ μ Α, BC.LftDead Γ β :=
  fun _ hβ => hd.leDead (BC.LftSet.le_of_mem_filterLe hβ)

private theorem Values.hardCount_pos
    {Ξ : LftCtx} {vs : List Value}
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
    {Ξ : LftCtx} {Ω : Env} :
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
    (Ξ : LftCtx) (target : Value) : Prop where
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
    (Ξ : LftCtx) : Value → Prop
  | .mutBorrow _ _ _ _ _ v => v.NoHardPendingIn Ξ
  | .virtualMutLoan _ _ v _ _ => v.NoHardPendingIn Ξ
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .cyclicResLoan _ _ _ _ _ _ _ v => v.NoHardPendingIn Ξ
  | _ => True

private theorem Value.hardCount_pos_ready_read
    {Ξ : LftCtx} :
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
    | ghost current ηs =>
        have hc : 0 < current.hardCountIn Ξ := hpos
        obtain ⟨Q, r, hr, hh, hf⟩ := ih (sizeOf current) (by simp at hsize ⊢; omega) hc rfl
        exact ⟨.loan :: Q, r, .ghost rfl rfl hr, hh, hf⟩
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
    {Ξ : LftCtx} {Ω : Env}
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
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α τ_f τs))
    (hpending :
      (¬ BC.LftLive (Γ.killSet Alpha) α₀) ∨
      (¬ BC.LftLive (Γ.killSet Alpha) α)) :
    ∃ (π_b : Path) (β : Option Lifetime)
      (τ_p_0 τ_p : BC.Value) (v : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ β τ_p_0 τ_p v) ∧
      (Path.Disjoint π_l π_b ∨
        Path.IsPrefix (π_b ++ [PathElem.deref]) π_l) ∧
      ¬ BC.LftLive (Γ.killSet Alpha) α₀ := by
  obtain ⟨π_b, β₀, β, τ_p_0, τ_p, v, hborrow, hrelated⟩ :=
    hinv.wellFormed.mlToMb hloan
  have hfixed : β₀ = α₀ := hrelated.1.symm
  subst β₀
  have hα₀ : ¬ BC.LftLive (Γ.killSet Alpha) α₀ := by
    rcases hpending with hα₀ | hα
    · exact hα₀
    · intro hα₀Live
      have hle :=
        (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf).1
      have hαLive : BC.LftLive (Γ.killSet Alpha) α :=
        hle.live hα₀Live
      exact hα hαLive
  exact ⟨π_b, β, τ_p_0, τ_p, v, hborrow,
    EnvRead.mutLoan_disjoint_or_inside hloan hborrow, hα₀⟩

noncomputable def Env.hardMutBorrowSetFor
    (Ξ : LftCtx) (Ω : Env) : Finset LoanId := by
  classical
  exact Ω.loanSet.filter fun ℓ =>
    ∃ π α₀ α τ_p_0 τ_p v,
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧
      ¬ BC.LftLive Ξ α₀

@[simp] theorem Env.mem_hardMutBorrowSetFor
    {Ξ : LftCtx} {Ω : Env} {ℓ : LoanId} :
    ℓ ∈ Ω.hardMutBorrowSetFor Ξ ↔
      ∃ π α₀ α τ_p_0 τ_p v,
        EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧
        ¬ BC.LftLive Ξ α₀ := by
  classical
  constructor
  · intro h
    rw [Env.hardMutBorrowSetFor] at h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨π, α₀, α, τ_p_0, τ_p, v, hread, hα₀⟩
    rw [Env.hardMutBorrowSetFor]
    apply Finset.mem_filter.mpr
    exact ⟨hread.loanSet_subset (by
        simp [Value.loanSet, Value.loans]),
      ⟨π, α₀, α, τ_p_0, τ_p, v, hread, hα₀⟩⟩

/-- A lifetime frozen or hidden in `Γ` is live. -/
private theorem LftCtx.hiddenAsFrozen_live {Γ : LftCtx} {α : Lifetime}
    (h : α ∈ Γ.hiddenAsFrozen.frozen) : BC.LftLive Γ α :=
  (Finset.mem_union.mp h).elim (fun h => Γ.frozenLive h) (fun h => Γ.hiddenLive h)

/-- A lifetime hidden in the killed context is live in both contexts. -/
private theorem LftCtx.killSet_hidden_live {Γ : LftCtx} {Alpha : Finset Lifetime} {a : Lifetime}
    (h : a ∈ (Γ.killSet Alpha).hidden) :
    BC.LftLiveOpt (Γ : BC.LftCtx) (some a) ∧ ¬ BC.LftDead (Γ.killSet Alpha) (some a) := by
  have hlive : a ∈ (Γ.killSet Alpha).live := (Γ.killSet Alpha).hiddenLive h
  refine ⟨?_, fun hd => hd.not_live hlive⟩
  simp only [LftCtx.killSet, BC.LftCtx.killSet, Finset.mem_filter] at hlive
  exact hlive.1

private def BCValueEndableSource
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (τ : BC.Value) : Prop :=
  (∃ (Α : BC.LftSet) (τ' : BC.Value),
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α τ τ' ∧
    τ'.Endable D Δ.toBC (Γ.killSet Alpha) ∧
    τ'.AllValidLifetimes Γ) ∨
  ∃ (Α : BC.LftSet) (inside : Bool),
    BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ


private theorem BC.Values.AllValidLifetimes.of_forall {Γ : BC.LftCtx}
    {τs : List BC.Value} (h : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) :
    BC.Values.AllValidLifetimes Γ τs :=
  BC.Values.allValid_iff.mpr h

private theorem Values.Endable.get {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value}
    (h : Values.Endable D Δ (Γ.killSet Alpha) vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].Endable D Δ (Γ.killSet Alpha) := by
  simp only [Values.Endable] at h
  exact h vs[i] (List.getElem_mem hi)

private theorem Forgettable.tuple_get {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {values : List Value}
    (h : Forgettable D Δ Γ μ Α Y inside (.tuple values))
    (i : Nat) (hi : i < values.length) :
    ∃ Y' : Multiset Lifetime, Forgettable D Δ Γ μ Α Y' inside values[i] := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | var htarget hconstraint => cases htarget
  | tuple htarget hlenY _ _ hlenU _ hUs hcomponents =>
      injection htarget
      subst_vars
      exact ⟨_, ForgettableU.mono_budget (hcomponents i hi (hlenY ▸ hi) (hlenU ▸ hi)) le_rfl
        (hUs i (hlenU ▸ hi) (hlenY ▸ hi))⟩
  | lit htarget => cases htarget
  | mutBorrow htarget hsub hinner => cases htarget
  | deadMutBorrow htarget hinner => cases htarget
  | mutLoan htarget hinner => cases htarget
  | cyclicMutLoan htarget hinner => cases htarget
  | cyclicMutBorrow htarget hsub => cases htarget
  | virtualMutLoan htarget houter hinner => cases htarget
  | fakeMutLoan htarget hallow hinner => cases htarget
  | shrLoan htarget hallow hinner => cases htarget
  | shrBorrow htarget => cases htarget
  | deadShrBorrow htarget => cases htarget
  | box htarget hinner => cases htarget
  | bot htarget => cases htarget
  | adt =>
      simp only [reduceCtorEq] at *

/-- The extended context of an ADT field, without consumed lifetimes, binds nothing when the
    ADT's context binds nothing. -/
private theorem ExtLftCtx.extendC_withConsumed_exists {Γ : BC.ExtLftCtx} (hX : Γ.exists = ∅)
    (C : List BC.LftOptConstraint) : ((Γ.extendC C).withConsumed ∅).exists = ∅ := by
  simp only [BC.ExtLftCtx.withConsumed, BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, hX,
    Finset.empty_inter]

/-- A field of a forgettable ADT value is forgettable in the field context of
    Forgettable-Adt, `Γ ∪ {μ^? ≤ η⃗}`, with no consumed lifetime. -/
private theorem Forgettable.adt_get {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool} {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {values : List Value} {ηs : List Lifetime}
    (h : Forgettable D Δ Γ μ Α Y inside
      (.adt T n? cons αs τs values ηs))
    (i : Nat) (hi : i < values.length) :
    ∃ (C : List BC.LftOptConstraint) (Y' : Multiset Lifetime),
      Forgettable D Δ ((Γ.extendC C).withConsumed ∅) μ Α Y' inside values[i] := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | adt htarget _ _ _ _ _ _ _ _ _ hΓ' hlenY hlenU _ _ hUs hfields =>
      injection htarget
      subst_vars
      exact ⟨_, _, (ForgettableU.mono_budget (hfields i hi (hlenY ▸ hi) (hlenU ▸ hi)) le_rfl
        (hUs i (hlenU ▸ hi) (hlenY ▸ hi))).equiv
        ⟨BC.Ctx.Le.refl _, BC.Ctx.Le.refl _, rfl, Finset.empty_subset _⟩⟩
  | var htarget hconstraint => cases htarget
  | tuple htarget hcomponents => cases htarget
  | lit htarget => cases htarget
  | mutBorrow htarget hsub hinner => cases htarget
  | deadMutBorrow htarget hinner => cases htarget
  | mutLoan htarget hinner => cases htarget
  | cyclicMutLoan htarget hinner => cases htarget
  | cyclicMutBorrow htarget hsub => cases htarget
  | virtualMutLoan htarget houter hinner => cases htarget
  | fakeMutLoan htarget hallow hinner => cases htarget
  | shrLoan htarget hallow hinner => cases htarget
  | shrBorrow htarget => cases htarget
  | deadShrBorrow htarget => cases htarget
  | box htarget hinner => cases htarget
  | bot htarget => cases htarget

/-- A field of a forgettable ADT value is forgettable *in the same context* when the context
    binds and consumes nothing and entails (or kills) the assumptions `μ^? ≤ η⃗, γ⃗` of
    Forgettable-Adt: `Γ ∪ {μ^? ≤ η⃗, γ⃗}` is then equivalent to `Γ`. The field's budget lies in
    the ADT's budget or in the field's hidden lifetimes. -/
private theorem Forgettable.adt_get_clean {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool} {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {values : List Value} {ηs : List Lifetime}
    (h : Forgettable D Δ Γ μ Α Y inside (.adt T n? cons αs τs values ηs))
    (hX : Γ.exists = ∅) (hC : Γ.consumed = ∅)
    (hμ : BC.LftDead Γ.ctx μ ∨ ∀ x, x ∈ Y ∨ x ∈ (Value.adt T n? cons αs τs values ηs).hiddenOf →
      BC.LftLe Γ.ctx μ (some x))
    (i : Nat) (hi : i < values.length) :
    ∃ Y' : Multiset Lifetime, (∀ x ∈ Y', x ∈ Y ∨ x ∈ values[i].hiddenOf) ∧
      Forgettable D Δ Γ μ Α Y' inside values[i] := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | @adt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ γs _ Ys Us htarget _ _ _ _ _ _ hnil _ _ hΓ' hlenY hlenU
      hconsY hnconsY hUs hfields =>
      simp only [Value.adt.injEq] at htarget
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := htarget
      subst hΓ'
      have hiY : i < Ys.length := hlenY ▸ hi
      have hiU : i < Us.length := hlenU ▸ hi
      have hηγ : ∀ y ∈ ηs ++ γs, BC.LftLe Γ.ctx μ (some y) := by
        intro y hy
        rcases hμ with hdead | hent
        · exact .deadLe hdead
        refine hent y ?_
        rcases List.mem_append.mp hy with hy | hy
        · right
          simp only [Value.hiddenOf, Value.hiddenAdt, Multiset.mem_add, Finset.mem_val,
            Finset.mem_union, List.mem_toFinset]
          exact Or.inl (Or.inr hy)
        · left
          cases hcons : cons
          case false =>
            rw [hnil hcons] at hy
            exact absurd hy List.not_mem_nil
          case true =>
            exact Multiset.mem_of_le ((Multiset.le_add_right _ _).trans (hconsY hcons).2.1)
              (by simpa using hy)
      have hEq := BC.ExtLftCtx.extendC_leEach_equiv (Γ := Γ) hηγ
      rw [← BC.ExtLftCtx.extendC_leEach_union, ← BC.ExtLftCtx.extendC_leEach_union] at hEq
      have hnone : (Γ.extendC (BC.LftOptConstraint.leEach none ηs ∪
          BC.LftOptConstraint.leEach none γs)).ctx = Γ.ctx := by
        rw [BC.ExtLftCtx.extendC_leEach_union]
        simp only [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.LftCtx.extend_nil_leEach_none]
      refine ⟨Ys[i], fun x hxY => ?_, ?_⟩
      · cases hcons : cons
        case false =>
          rw [hnconsY hcons i hi hiY] at hxY
          exact .inr hxY
        case true =>
          exact .inl (Multiset.mem_of_le (le_trans (lftBudgetSum_ge hiY) (hconsY hcons).1) hxY)
      · refine (ForgettableU.mono_budget (hfields i hi hiY hiU) le_rfl (hUs i hiU hiY)).equiv
          ⟨?_, ?_, ?_, ?_⟩
        · simpa only [BC.ExtLftCtx.withConsumed, hnone] using hEq.1
        · simpa only [BC.ExtLftCtx.withConsumed, hnone] using hEq.2.1
        · simp only [BC.ExtLftCtx.withConsumed, BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, hX,
            Finset.empty_inter]
        · rw [hC]
          exact Finset.empty_subset _
  | var htarget hconstraint => cases htarget
  | tuple htarget hcomponents => cases htarget
  | lit htarget => cases htarget
  | mutBorrow htarget hsub hinner => cases htarget
  | deadMutBorrow htarget hinner => cases htarget
  | mutLoan htarget hinner => cases htarget
  | cyclicMutLoan htarget hinner => cases htarget
  | cyclicMutBorrow htarget hsub => cases htarget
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
    {Γ : LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hend : τ.Endable D Δ.toBC (Γ.killSet Alpha)) (hlive : τ.AllValidLifetimes Γ) :
    BCValueEndableSource D Δ Γ Alpha τ :=
  Or.inl ⟨∅, τ, .refl rfl, hend, hlive⟩

private theorem BCValueEndableSource_of_forgettable {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ) :
    BCValueEndableSource D Δ Γ Alpha τ :=
  Or.inr ⟨Α, inside, h⟩

private theorem BCValueEndableSource_mono (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Α₁ : BC.LftSet} {τ₀ τ₁ : BC.Value}
    (hwf₀ : BC.Value.WellFormedL D Δ.toBC τ₀)
    (hsub : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α₁ τ₀ τ₁)
    (hsource : BCValueEndableSource D Δ Γ Alpha τ₁)
    (hl₀ : τ₀.Closed := by lcv_close) :
    BCValueEndableSource D Δ Γ Alpha τ₀ := by
  rcases hsource with
    ⟨Α₂, τ₂, h₁₂, hend, hlive⟩ |
    ⟨Α, inside, hforget⟩
  · exact Or.inl
      ⟨Α₁ ∪ Α₂, τ₂,
        BC.Subtype.trans (hsub.mono_alpha Finset.subset_union_left)
          (h₁₂.mono_alpha Finset.subset_union_right), hend, hlive⟩
  · exact Or.inr
      ⟨Α₁ ∪ Α, inside,
        BC.Subtype.forgettable_leftRecCS hD hwf₀ hl₀ (hsub.mono_alpha Finset.subset_union_left)
          (hforget.mono_alpha Finset.subset_union_right)⟩

private def BCValueChildSources
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime) :
    BC.Value → Prop
  | .lit _ => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ =>
      BCValueEndableSource D Δ Γ Alpha τ₀ ∧
        BCValueEndableSource D Δ Γ Alpha τ₁
  | .var _ => True
  | .tuple τs =>
      ∀ i (hi : i < τs.length),
        BCValueEndableSource D Δ Γ Alpha τs[i]
  /- `BC.Value.Endable`'s mutable-borrow clause recurses into the current
     type *unconditionally*, so the child of a borrow always has a genuine
     endable source and no `∨ Γ' ⊢ τ_c ≤ τ_p` escape hatch is needed by any
     producer. -/
  | .mutBorrow _ _ τ_c =>
      BCValueEndableSource D Δ Γ Alpha τ_c
  | .shrBorrow _ _ => True
  | .mutLoan _ τ =>
      BCValueEndableSource D Δ Γ Alpha τ
  | .shrLoan _ τ =>
      BCValueEndableSource D Δ Γ Alpha τ
  | .resLoan α _ current _ future =>
      BCValueEndableSource D Δ Γ Alpha current ∧
        (BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? α) →
          BCValueEndableSource D Δ Γ Alpha future)
  | .resBorrow _ promise _ _ =>
      BCValueEndableSource D Δ Γ Alpha promise
  | .box τ =>
      BCValueEndableSource D Δ Γ Alpha τ
  /- A folded ADT exposes no BC child directly: `BC.Access` never descends into
     one. What a `Read` does reach are the *declared* field types at the ADT's
     type arguments, which is what an LLBCα field value is typed against.
     The clause is only claimed for a closed ADT (lifetime and type arguments):
     forgettability and endability of the instantiated field types need it
     (`TypeDecl.fieldTypes_forgettable_exists`, `TypeDecl.fieldTypes_endable_equivWF_exists`).
     The existential lifetimes of the constructor, if any, are instantiated by lifetimes
     hidden in the killed context (as the hidden list of a folded ADT value is), which
     endability of the instantiated field types needs live. -/
  | .adt T βs τs' =>
      (BC.Value.adt T βs τs').Closed →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (n : Nat) (γs : List (Option Lifetime)),
          (T_d.ctorExists n = [] ∨ γs.length = (T_d.ctorExists n).length ∧
            ∀ γ ∈ γs, ∃ a, γ = some a ∧ a ∈ (Γ.killSet Alpha).hidden) →
          ∀ (k : Nat)
          (hk : k < (T_d.fieldTypes n (βs.map BC.LftVar.toFree?) τs' γs).length),
          BCValueEndableSource D Δ Γ Alpha
            (T_d.fieldTypes n (βs.map BC.LftVar.toFree?) τs' γs)[k]
  | .cons _ _ _ υs =>
      ∀ k (hk : k < υs.length),
        BCValueEndableSource D Δ Γ Alpha υs[k]
  | .bot _ => True
  | .fnPtr _ _ _ _ => True

private theorem BCValueChildSources.symbolic_iff {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {s : SymbolId} {τ : BC.Literal.Ty} :
    BCValueChildSources D Δ Γ Alpha (.symbolic s τ) ↔ True := Iff.rfl

private theorem BCValueChildSources.ifThenElse_iff {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {s : SymbolId} {τ₀ τ₁ : BC.Value} :
    BCValueChildSources D Δ Γ Alpha (.ifThenElse s τ₀ τ₁) ↔
      BCValueEndableSource D Δ Γ Alpha τ₀ ∧
        BCValueEndableSource D Δ Γ Alpha τ₁ := Iff.rfl

private theorem fieldTypes_eq_nil {T_d : BC.TypeDecl} {n : Nat}
    (hn : T_d.constructors.length ≤ n)
    {αs γs : List (Option Lifetime)} {τs : List BC.Value} :
    T_d.fieldTypes n αs τs γs = [] := by
  simp [BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
    List.getElem?_eq_none hn]

private theorem BCValueChildSources_of_forgettable {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwfτ : BC.Value.WellFormedL D Δ.toBC τ)
    (hforget :
      BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ) :
    BCValueChildSources D Δ Γ Alpha τ := by
  cases hforget with
  | symbolic hv => subst hv; trivial
  | fnPtr hv => subst hv; trivial
  | ifThenElse hv h₀ h₁ =>
      subst hv
      exact ⟨BCValueEndableSource_of_forgettable h₀,
        BCValueEndableSource_of_forgettable h₁⟩
  | resLoan hv hc hf =>
      subst_vars
      cases hc with
      | mutBorrow hv hs hfc =>
          injection hv with hα hp hc'
          rw [BC.LftVar.monadLift_inj] at hα
          subst hα hp hc'
          refine ⟨BCValueEndableSource_of_forgettable hfc, ?_⟩
          intro hd
          cases hf with
          | mutLoan hv hff hi =>
              injection hv with hβ hf'
              subst hf'
              exact BCValueEndableSource_of_forgettable hff
          | var hv | box hv | tuple hv | lit hv | mutBorrow hv | shrBorrow hv | shrLoan hv
          | resLoan hv | resBorrow hv | adt hv | cons hv | struct hv | bot hv
          | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
      | var hv | box hv | tuple hv | lit hv | mutLoan hv | shrBorrow hv | shrLoan hv
      | resLoan hv | resBorrow hv | adt hv | cons hv | struct hv | bot hv
      | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
  | resBorrow hv hf =>
      subst_vars
      cases hf with
      | mutBorrow hv hs hfc =>
          injection hv with hβ hp hc'
          subst hc'
          exact BCValueEndableSource_of_forgettable hfc
      | var hv | box hv | tuple hv | lit hv | mutLoan hv | shrBorrow hv | shrLoan hv
      | resLoan hv | resBorrow hv | adt hv | cons hv | struct hv | bot hv
      | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
  | var htarget hconstraint =>
      subst_vars
      trivial
  | box htarget hinner =>
      subst_vars
      exact BCValueEndableSource_of_forgettable hinner
  | tuple htarget hcomponents =>
      subst_vars
      intro i hi
      exact BCValueEndableSource_of_forgettable
        (hcomponents i hi)
  | lit htarget =>
      subst_vars
      trivial
  | mutBorrow htarget hsub hinner =>
      subst_vars
      exact BCValueEndableSource_of_forgettable hinner
  | shrBorrow htarget =>
      subst_vars
      trivial
  | mutLoan htarget hinner hallow =>
      subst_vars
      exact BCValueEndableSource_of_forgettable hinner
  | shrLoan htarget hinner hallow =>
      subst_vars
      exact BCValueEndableSource_of_forgettable hinner
  | bot htarget =>
      subst_vars
      trivial
  | adt htarget hdB hlenα hlenτ hlft hvars =>
      subst_vars
      obtain ⟨⟨_, _, _⟩, hargs⟩ := BC.Value.WellFormedL.adt_iff.mp hwfτ
      intro hlc T_d hd n γs _ k hk
      obtain rfl := hdB.unique hd
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      exact BCValueEndableSource_of_forgettable
        (BC.TypeDecl.fieldTypes_forgettable_exists hD hd hlenτ.symm hargs
          (BC.Values.LC_iff.mp hlc.2) hlft hvars n (List.getElem_mem hk))
  | struct htarget hdB _ _ hone hex0 hτf hfields =>
      subst_vars
      rename_i T₀ Td₀ αs₀ τs₀ _ _
      rintro - T_d hd n γs - k hk
      obtain rfl := hdB.unique hd
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      match n with
      | 0 =>
          have hγ : Td₀.fieldTypes 0 αs₀ τs₀ γs = Td₀.fieldTypes 0 αs₀ τs₀ [] := by
            rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex0,
              BC.TypeDecl.fieldTypes_of_ctorExists_nil hex0]
          have hk' : k < (Td₀.fieldTypes 0 αs₀ τs₀ []).length := hγ ▸ hk
          rw [List.getElem_of_eq hγ hk]
          exact BCValueEndableSource_of_forgettable (hfields k hk')
      | m + 1 =>
          rw [fieldTypes_eq_nil (by omega)] at hk
          simp at hk
  | cons htarget _ _ _ _ hfields =>
      subst_vars
      intro k hk
      exact BCValueEndableSource_of_forgettable (hfields k hk)

/-- **A type that is itself endable and live has endable-source children.**

    This is the base of the development: the case of
    `BCValueEndableSource_childSources` where the type is its own endable
    source. -/
private theorem endable_live_childSources {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {τ : BC.Value} (hwfS : BC.Value.WellFormedL D Δ.toBC τ)
    (hend : τ.Endable D Δ.toBC (Γ.killSet Alpha)) (hlive : τ.AllValidLifetimes Γ) :
    BCValueChildSources D Δ Γ Alpha τ := by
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
      exact BCValueChildSources_of_forgettable hD hwfS hf
  | @adt _ T T_de αs τs hv hde hp hsel =>
      subst hv
      rw [BC.Value.AllValidLifetimes_adt] at hlive
      obtain ⟨⟨T_dw, hdw, hlenα, hlenτ⟩, _⟩ := BC.Value.WellFormedL.adt_iff.mp hwfS
      obtain rfl := hde.unique hdw
      intro hlc T_d hd n γs hγ k hk
      obtain rfl := hde.unique hd
      obtain ⟨⟨T_dw', hdw', -, -⟩, hwτ, -⟩ :=
        BC.Value.WellFormed.adt_iff.mp (hwfS.toWF hlc)
      obtain rfl := hde.unique hdw'
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      have hαs : ∀ α ∈ αs, BC.LftLiveOpt Γ α := fun α hα =>
        BC.LftLiveOptV_ofOpt.mp (hlive.1 _ (List.mem_map_of_mem hα))
      rcases hγ with hex | ⟨hlenγ, hγ⟩
      case inl =>
        obtain ⟨τ', heq, he, hl⟩ :=
          BC.TypeDecl.fieldTypes_endable_equivWF hD hd (by simpa using hlenα) hlenτ hp hsel hαs
            (BC.Values.allValid_iff.mpr hlive.2) n hex (List.getElem_mem hk)
        exact Or.inl ⟨∅, τ', heq.1, he, hl⟩
      case inr =>
        obtain ⟨τ', heq, he, hl⟩ :=
          BC.TypeDecl.fieldTypes_endable_equivWF_exists hD hd (by simpa using hlenα) hlenτ hp
            hsel hαs (BC.Values.allValid_iff.mpr hlive.2) n hlenγ
            (fun γ hγm => by
              obtain ⟨a, rfl, ha⟩ := hγ γ hγm
              exact (LftCtx.killSet_hidden_live ha).1)
            (fun γ hγm => by
              obtain ⟨a, rfl, ha⟩ := hγ γ hγm
              exact (LftCtx.killSet_hidden_live ha).2) (List.getElem_mem hk)
        exact Or.inl ⟨∅, τ', heq.1, he, hl⟩

/-! ### Closing `BCValueChildSources` under loan unwrapping

`BCValueEndableSource` composes along subtyping (`BCValueEndableSource_mono`)
but does not decompose; `BCValueChildSources` decomposes but does not compose.
Their conjunction is still not preserved by `Subtype-MutableLoan-Same` and
`-SharedLoan-Right`, which unwrap the *target* from `loan α τ'` to `τ'`: the
target's own child clause is `BCValueEndableSource τ'`, and the induction
hypothesis wants `BCValueChildSources τ'`.

`BCValueDeepSources` closes the predicate under exactly that unwrapping, and is
what makes the transport compositional — `Subtype-Trans` composes because the
*conclusion* is deep too. -/

private def BCValueDeepSources
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime) :
    BC.Value → Prop
  | .mutLoan α τ =>
      BCValueChildSources D Δ Γ Alpha (.mutLoan α τ) ∧
        BCValueDeepSources D Δ Γ Alpha τ
  | .shrLoan α τ =>
      BCValueChildSources D Δ Γ Alpha (.shrLoan α τ) ∧
        BCValueDeepSources D Δ Γ Alpha τ
  | τ@(.resLoan α _ _ _ future) =>
      BCValueChildSources D Δ Γ Alpha τ ∧
        (BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? α) →
          BCValueDeepSources D Δ Γ Alpha future)
  | τ => BCValueChildSources D Δ Γ Alpha τ

/-- The reflexive unwrapping. -/
private theorem BCValueDeepSources.childSources {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} :
    ∀ {τ : BC.Value}, BCValueDeepSources D Δ Γ Alpha τ →
      BCValueChildSources D Δ Γ Alpha τ := by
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
  .mutLoanSame rfl rfl (.refl rfl)

private theorem BC.Subtype.le_shrLoan {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} (α : Option Lifetime) (τ : BC.Value) :
    BC.Subtype D Δ.toBC Γ Α τ (.shrLoan α τ) :=
  .shrLoanRight rfl rfl (.refl rfl)

/-- **Entry**: an endable, live type is deeply sourced. Both `Endable` and
    `AllValidLifetimes` are transparent through loan wrappers. -/
private theorem endable_live_deepSources {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Value}, BC.Value.WellFormedL D Δ.toBC τ →
      τ.Endable D Δ.toBC (Γ.killSet Alpha) → τ.AllValidLifetimes Γ →
      BCValueDeepSources D Δ Γ Alpha τ := by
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

/-- Inversion of BC's `Forgettable-MutableLoan`. -/
private theorem BC.Forgettable.mutLoan_inv' {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option BC.LftVar} {τ : BC.Value}
    (h : BC.Forgettable D Δ Γ Α inside (.mutLoan β τ)) :
    BC.Forgettable D Δ Γ Α inside τ ∧ (inside = true ∨ BC.LftDead Γ (BC.LftVar.toFree? β)) := by
  cases h with
  | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
  | resLoan hv | resBorrow hv => cases hv
  | mutLoan htarget hinner hallow =>
      injection htarget with hβ hτ
      subst hβ hτ
      rw [BC.LftVar.toFree?_monadLift]
      exact ⟨hinner, hallow⟩
  | var htarget _ => simp at htarget
  | box htarget _ => simp at htarget
  | tuple htarget _ => simp at htarget
  | lit htarget => simp at htarget
  | mutBorrow htarget _ _ => simp at htarget
  | shrBorrow htarget => simp at htarget
  | shrLoan htarget _ _ => simp at htarget
  | adt htarget _ _ _ _ _ => simp at htarget
  | cons htarget _ _ _ _ _ => simp at htarget
  | struct htarget _ _ _ _ _ => simp at htarget
  | bot htarget => simp at htarget

/-- Inversion of BC's `Forgettable-SharedLoan`. -/
private theorem BC.Forgettable.shrLoan_inv' {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option BC.LftVar} {τ : BC.Value}
    (h : BC.Forgettable D Δ Γ Α inside (.shrLoan β τ)) :
    BC.Forgettable D Δ Γ Α inside τ ∧
      (inside = true ∨ BC.LftDead Γ (BC.LftVar.toFree? β) ∨
        ∃ γ ∈ Α, BC.LftLe Γ (BC.LftVar.toFree? β) γ) := by
  cases h with
  | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
  | resLoan hv | resBorrow hv => cases hv
  | shrLoan htarget hinner hallow =>
      injection htarget with hβ hτ
      subst hβ hτ
      rw [BC.LftVar.toFree?_monadLift]
      exact ⟨hinner.change_alpha_insert hallow (Finset.Subset.refl _), hallow⟩
  | var htarget _ => simp at htarget
  | box htarget _ => simp at htarget
  | tuple htarget _ => simp at htarget
  | lit htarget => simp at htarget
  | mutBorrow htarget _ _ => simp at htarget
  | shrBorrow htarget => simp at htarget
  | mutLoan htarget _ _ => simp at htarget
  | adt htarget _ _ _ _ _ => simp at htarget
  | cons htarget _ _ _ _ _ => simp at htarget
  | struct htarget _ _ _ _ _ => simp at htarget
  | bot htarget => simp at htarget

/-- Inversion of BC's `Forgettable-MutableBorrow`. -/
private theorem BC.Forgettable.mutBorrow_inv' {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option BC.LftVar} {τ_p τ_c : BC.Value}
    (h : BC.Forgettable D Δ Γ Α inside (.mutBorrow β τ_p τ_c)) :
    BC.Subtype D Δ (Γ.kill (BC.LftVar.toFree? β)) ∅ τ_c τ_p ∧
      BC.Forgettable D Δ Γ ∅ true τ_c := by
  cases h with
  | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
  | resLoan hv | resBorrow hv => cases hv
  | mutBorrow htarget hsub hinner =>
      injection htarget with hβ hp hc
      subst hβ hp hc
      rw [BC.LftVar.toFree?_monadLift]
      exact ⟨hsub, hinner.change_alpha_inside⟩
  | var htarget _ => simp at htarget
  | box htarget _ => simp at htarget
  | tuple htarget _ => simp at htarget
  | lit htarget => simp at htarget
  | shrBorrow htarget => simp at htarget
  | mutLoan htarget _ _ => simp at htarget
  | shrLoan htarget _ _ => simp at htarget
  | adt htarget _ _ _ _ _ => simp at htarget
  | cons htarget _ _ _ _ _ => simp at htarget
  | struct htarget _ _ _ _ _ => simp at htarget
  | bot htarget => simp at htarget

/-- A forgettable type is deeply sourced: `Forgettable-MutableLoan` and
    `-SharedLoan` carry forgettability of the payload. -/
private theorem BCValueDeepSources_of_forgettable {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Value} {Α : BC.LftSet} {inside : Bool},
      BC.Value.WellFormedL D Δ.toBC τ →
      BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ →
      BCValueDeepSources D Δ Γ Alpha τ := by
  intro τ
  induction τ using BC.Value.induct with
  | resLoan α p c β f ihp ihc ihf =>
      intro Α inside hwf hf
      have hwf_f : BC.Value.WellFormedL D Δ.toBC f := by
        simp only [BC.Value.WellFormedL] at hwf
        exact hwf.2.2.2.2
      refine ⟨BCValueChildSources_of_forgettable hD hwf hf, ?_⟩
      intro hd
      cases hf with
      | resLoan hv hb hl =>
          cases hv
          exact ihf hwf_f (BC.Forgettable.mutLoan_inv' hl).1
      | var hv | box hv | tuple hv | lit hv | mutLoan hv | shrBorrow hv | shrLoan hv | mutBorrow hv
      | resBorrow hv | adt hv | cons hv | struct hv | bot hv
      | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
  | resBorrow α p β f ihp ihf =>
      intro Α inside hwf hf
      exact BCValueChildSources_of_forgettable hD hwf hf
  | mutLoan α τ ih =>
      intro Α inside hwf hforget
      rw [BC.Value.WellFormedL.mutLoan_iff] at hwf
      obtain ⟨hinner, -⟩ := BC.Forgettable.mutLoan_inv' hforget
      exact ⟨BCValueChildSources_of_forgettable hD
        (by simpa only [BC.Value.WellFormedL.mutLoan_iff] using hwf) hforget,
        ih hwf hinner⟩
  | shrLoan α τ ih =>
      intro Α inside hwf hforget
      rw [BC.Value.WellFormedL.shrLoan_iff] at hwf
      obtain ⟨hinner, -⟩ := BC.Forgettable.shrLoan_inv' hforget
      exact ⟨BCValueChildSources_of_forgettable hD
        (by simpa only [BC.Value.WellFormedL.shrLoan_iff] using hwf) hforget,
        ih hwf hinner⟩
  | lit _ | symbolic _ _ | ifThenElse _ _ _ _ _
  | var _ | tuple _ _ | mutBorrow _ _ _ _ _ | shrBorrow _ _ _
  | box _ _ | adt _ _ _ _ | cons _ _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro Α inside hwf hforget
      exact BCValueChildSources_of_forgettable hD hwf hforget


set_option maxHeartbeats 1000000 in
/-- **Deep sourcing is preserved by going down a trans-free subtyping.**

    The conclusion is deep as well as the hypothesis; that is what lets
    `Subtype-MutableLoan-Same` and `-SharedLoan-Right` hand the unwrapped
    target to the induction hypothesis. The induction is over the trans-free
    normal form so that every intermediate target is a component of the
    original one and inherits its lifetime validity: a folded ADT target's
    lifetime arguments are then closed, as its `BCValueChildSources` clause
    requires. -/
private theorem BCValueDeepSources_of_subtypeTF {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {source target : BC.Value}
    {Α₁ : BC.LftSet}
    (hsub : BC.SubtypeTF D Δ.toBC (Γ.killSet Alpha) Α₁ source target) :
    target.AllValidLifetimes Γ →
    BCValueEndableSource D Δ Γ Alpha target →
    BCValueDeepSources D Δ Γ Alpha target →
    BC.Value.WellFormedL D Δ.toBC source → source.ClosedIn [] →
    BCValueDeepSources D Δ Γ Alpha source := by
  refine BC.SubtypeTF.rec
    (motive_1 := fun ctx _Α₀ source target _ =>
      ctx = Γ.killSet Alpha →
      target.AllValidLifetimes Γ →
      BCValueEndableSource D Δ Γ Alpha target →
      BCValueDeepSources D Δ Γ Alpha target →
      BC.Value.WellFormedL D Δ.toBC source → source.ClosedIn [] →
      BCValueDeepSources D Δ Γ Alpha source)
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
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
      exact ⟨BCValueEndableSource_mono hD hwf.2.1 h₀.toSubtype hds.1,
        BCValueEndableSource_mono hD hwf.2.2 h₁.toSubtype hds.2⟩
  case resLoan =>
      intro Γ₀ Α v w α α' β β' p p' c c' f f' hs ht ha hb hp hc hf _ ihp ihc ihf
        hctx hval hes hds hw hlS
      subst Γ₀; subst v; subst w
      simp only [BC.Value.WellFormedL] at hw
      refine ⟨⟨BCValueEndableSource_mono hD hw.2.2.2.1 hc.toSubtype hds.1.1, ?_⟩, ?_⟩
      · intro hd
        rw [BC.LftVar.toFree?_monadLift] at hd
        have hd' : BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? (BC.LftVar.ofOpt α')) := by
          rw [BC.LftVar.toFree?_ofOpt]
          exact .leDead hd ha
        rw [← BC.LftVar.monadLift_eq_ofOpt] at hd'
        exact BCValueEndableSource_mono hD hw.2.2.2.2 hf.toSubtype (hds.1.2 hd')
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
      exact BCValueEndableSource_mono hD hw.2.1
        hp.toSubtype hds
  case resLoanLeft =>
      intro Γ₀ Α v w α β p c f e hs hpc hcf hce hcompat hguard hrest _ ih
        hctx hval hes hds hw hlS
      subst Γ₀; subst v
      simp only [BC.Value.WellFormedL] at hw
      have hdl := ih rfl hval hes hds
        (BC.Value.WellFormedL.mutLoan_iff.mpr hw.2.2.2.2) (by lcv_close)
      have hcur := (BC.Forgettable.mutBorrow_inv' hguard).2
      exact ⟨⟨BCValueEndableSource_mono hD hw.2.2.2.1
 hce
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
        (BCValueEndableSource_mono hD hwfM
          (BC.SubtypeTF.resLoanRight (Α := ∅) rfl hd hpc hcf (.refl rfl) hwpR hwcR).toSubtype hes)
        ⟨hds.1.2 (by rwa [BC.LftVar.toFree?_monadLift]),
          hds.2 (by rwa [BC.LftVar.toFree?_monadLift])⟩ hw hlS
  case resBorrowRight =>
      intro Γ₀ Α v w α β p f ht hrest _ ih hctx hval hes hds hw hlS
      subst Γ₀; subst w
      have hwfM := (hrest.toSubtype.wellFormedL_iff hD).mp hw
      have hval_u := BC.Value.AllValidLifetimes_resBorrow.mp hval
      exact ih rfl (BC.Value.AllValidLifetimes_mutBorrow.mpr ⟨hval_u.2.1, hval_u.2.2.2, hval_u.2.2.1⟩)
        (BCValueEndableSource_mono hD hwfM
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
      exact BCValueEndableSource_mono hD hwfS.2.2
        hcurrent.toSubtype hcs
  case mutLoan =>
      intro Γ₀ Α₀ source target α β τ τ' hsource htarget hle hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      have hval_u := BC.Value.AllValidLifetimes_mutLoan.mp hval
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormedL.mutLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono hD hwfS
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
      exact ⟨BCValueEndableSource_mono hD hwfS
          hinner.toSubtype hcs,
        ih rfl hval_u.2 hcs hdeep hwfS (by lcv_close)
⟩
  case shrLoanSubsumed =>
      intro Γ₀ Α₀ v₀ v₁ α β τ τ' hsource htarget hmem hle hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst v₀; subst v₁
      rw [BC.Value.WellFormedL.shrLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono hD hwfS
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
      exact BCValueEndableSource_mono hD hwfS
        hinner.toSubtype hcs
  case tuple =>
      intro Γ₀ Α₀ source target τs τs' hsource htarget hlen hcomponents ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormedL.tuple_iff] at hwfS
      intro i hi
      exact BCValueEndableSource_mono hD (hwfS _ (List.getElem_mem hi))
        (hcomponents i hi).toSubtype (hcs i (by omega))
  case bot =>
      intro Γ₀ Α₀ source target τ τ_b hsource htarget hforget hcompat _
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source
      exact BCValueDeepSources_of_forgettable hD hwfS hforget
  case mutLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner hforget
        ihInner hctx hval hes hds hwfS hlS
      subst Γ₀; subst source
      exact BCValueDeepSources_of_forgettable hD hwfS hforget
  case mutLoanDeadLeft =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hdead hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      rw [BC.Value.WellFormedL.mutLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono hD hwfS
          hinner.toSubtype hes,
        ih rfl hval hes hds hwfS (by lcv_close)
⟩
  case shrLoanDeadLeft =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hdead hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      rw [BC.Value.WellFormedL.shrLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono hD hwfS
          hinner.toSubtype hes,
        ih rfl hval hes hds hwfS (by lcv_close)
⟩
  case mutLoanSame =>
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
      rintro - T_dg hdg n γs hγ k hk
      obtain rfl := hdg.unique hdB
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      have hk' : k < (T_dg.fieldTypes n αs' τs' γs).length := by
        simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
      have hargsM : ∀ j (hj : j < τs.length), BC.SubtypeMV D Δ.toBC (Γ.killSet Alpha)
          (T_dg.adtMode j .regular) (T_dg.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj)) := by
        intro j hj
        unfold BC.TypeDecl.adtMode
        split
        · exact hcall j hj ‹_›
        · exact hargs j hj
      exact BCValueEndableSource_mono hD
        (hl₀ := BC.TypeDecl.fieldTypes_getElem_closed hD hdg hlS.2 k hk)
        (BC.TypeDecl.fieldTypes_wellFormedL hD hdg hwfS k hk)
        (BC.TypeDecl.fieldTypes_subtype_exists (Α := ∅)
          (hD.consistent hdg) (hD.wfVarianceCond hdg)
          (hD.wellFormedCtors hdg) (hD.wfCallable hdg) γs hok hlenα hlft hlenτ hargsM
          hargsF.1 hargsF.2 k hk)
        (hcs hcT T_dg hdg n γs hγ k hk')
  case cons =>
      intro Γ₀ Α₀ source target T n τs τs' υs υs' hsource htarget
        hlenτ hcompat hlen hcomponents _ ihComponents hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormedL.cons_iff] at hwfS
      intro k hk
      exact BCValueEndableSource_mono hD (hwfS.2.2 _ (List.getElem_mem hk))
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
      exact BCValueEndableSource_mono hD (hwfS.2.2 _ (List.getElem_mem hk))
        (hcomponents k hk).toSubtype
        (hcs (adt_closed_of_compat hD hlenτ hcompat hlS.1) T_d hdB n [] (.inl hex) k (by omega))
  case adtStruct =>
      intro Γ₀ Α₀ source target T T_d αs τs τs' υs τf hsource htarget hdB
        hlenα hone hex0 hlenτ hcompat hτf hlenυ hcomponents _ _ ihComponents
        hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rintro - T_dg hdg n γs - k hk
      obtain rfl := hdB.unique hdg
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      by_cases hn0 : n = 0
      · subst hn0
        have hγ : T_d.fieldTypes 0 αs τs γs = T_d.fieldTypes 0 αs τs [] := by
          rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex0,
            BC.TypeDecl.fieldTypes_of_ctorExists_nil hex0]
        have hk₀ : k < (T_d.fieldTypes 0 αs τs []).length := hγ ▸ hk
        rw [List.getElem_of_eq hγ hk]
        have hkυ : k < υs.length := by omega
        exact BCValueEndableSource_mono hD
          (hl₀ := BC.TypeDecl.fieldTypes_getElem_closed hD hdB hlS.2 k hk₀)
          (BC.TypeDecl.fieldTypes_wellFormedL hD hdB hwfS k hk₀)
          (hcomponents k hk₀).toSubtype (hcs k hkυ)
      · rw [fieldTypes_eq_nil (by omega)] at hk
        exact absurd hk (by simp)
  case adtStructAdt =>
      intro Γ₀ Α₀ source target T T_d αs αs' τs τs' hsource htarget hdB hone hex0
        hlenα hlenα' hlenτ hcompat hwT hfields _ ihFields hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources, List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
        List.map_id'] at hcs
      rintro - T_dg hdg n γs - k hk
      obtain rfl := hdB.unique hdg
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      by_cases hn0 : n = 0
      · subst hn0
        have hγ : T_d.fieldTypes 0 αs τs γs = T_d.fieldTypes 0 αs τs [] := by
          rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex0,
            BC.TypeDecl.fieldTypes_of_ctorExists_nil hex0]
        have hk₀ : k < (T_d.fieldTypes 0 αs τs []).length := hγ ▸ hk
        rw [List.getElem_of_eq hγ hk]
        have hk' : k < (T_d.fieldTypes 0 αs' τs' []).length := by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk₀
        exact BCValueEndableSource_mono hD
          (hl₀ := BC.TypeDecl.fieldTypes_getElem_closed hD hdB hlS.2 k hk₀)
          (BC.TypeDecl.fieldTypes_wellFormedL hD hdB hwfS k hk₀)
          (hfields k hk₀).toSubtype
          (hcs (adt_closed_of_compat hD hlenτ hcompat hlS.2) T_d hdB 0 [] (.inl hex0) k hk')
      · rw [fieldTypes_eq_nil (by omega)] at hk
        exact absurd hk (by simp)
  case covariant | contravariant | invariant => intros; trivial

private theorem BCValueEndableSource_childSources {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwfτ : BC.Value.WellFormedL D Δ.toBC τ) (hτl : τ.ClosedIn [])
    (hsource : BCValueEndableSource D Δ Γ Alpha τ) :
    BCValueChildSources D Δ Γ Alpha τ := by
  rcases hsource with ⟨Α₂, target, hsub, hend, hlive⟩ | ⟨Α, inside, hforget⟩
  · have hwfTarget : BC.Value.WellFormedL D Δ.toBC target :=
      (BC.Subtype.wellFormedL_iff hD hsub).mp hwfτ
    exact (BCValueDeepSources_of_subtypeTF hD
      (BC.Subtype.toTransFreeRec hD (hwfτ.toWF hτl) hτl ((hsub.closed_iff hD).mp hτl) hsub) hlive
      (BCValueEndableSource_of_endable hend hlive)
      (endable_live_deepSources hD hwfTarget hend hlive) hwfτ hτl).childSources
  · exact BCValueChildSources_of_forgettable hD hwfτ hforget

private theorem BCValueEndableSource_mutBorrow_current {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    (hD : D.WellFormed)
    (hwf : BC.Value.WellFormedL D Δ.toBC (.mutBorrow α τ_p τ_c))
    (hl : (BC.Value.mutBorrow α τ_p τ_c).ClosedIn [])
    (hsource :
      BCValueEndableSource D Δ Γ Alpha
        (.mutBorrow α τ_p τ_c)) :
    BCValueEndableSource D Δ Γ Alpha τ_c := by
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
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime) :
    BC.Value → Prop
  | .mutBorrow α τ_p τ_c =>
      BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? α) →
        BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ τ_c τ_p
  | .mutLoan _ τ => BCValueDeadBorrow D Δ Γ Alpha τ
  | .shrLoan _ τ => BCValueDeadBorrow D Δ Γ Alpha τ
  | .resLoan α p c _ f =>
      (BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? α) →
        BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ c p ∧
          BC.Forgettable D Δ.toBC (Γ.killSet Alpha) ∅ true c) ∧
        (BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? α) → BCValueDeadBorrow D Δ Γ Alpha f)
  | .resBorrow _ p β f =>
      BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? β) →
        BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ p f
  | _ => True

/-- Endability's pending condition is exactly death in the target context. -/
private theorem endable_live_deadBorrow {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Value}, τ.WellFormedL D Δ.toBC → τ.Closed →
      τ.Endable D Δ.toBC (Γ.killSet Alpha) → τ.AllValidLifetimes Γ →
      BCValueDeadBorrow D Δ Γ Alpha τ := by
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
    {Γ : LftCtx} {Alpha : Finset Lifetime} :
    ∀ {τ : BC.Value} {Α : BC.LftSet} {inside : Bool},
      BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ →
      BCValueDeadBorrow D Δ Γ Alpha τ := by
  intro τ
  induction τ using BC.Value.induct with
  | resLoan α p c β f ihp ihc ihf =>
      intro Α inside hf
      cases hf with
      | resLoan hv hb hl =>
          injection hv with hα hp hc hβ hf'
          subst hα hp hc hβ hf'
          obtain ⟨hsub, hfc⟩ := BC.Forgettable.mutBorrow_inv' hb
          rw [BC.LftVar.toFree?_monadLift] at hsub
          simp only [BCValueDeadBorrow, BC.LftVar.toFree?_monadLift]
          refine ⟨?_, ?_⟩
          · intro hd
            exact ⟨by simpa only [BC.LftCtx.kill_eq_of_dead hd] using hsub, hfc⟩
          · intro hd
            exact ihf (BC.Forgettable.mutLoan_inv' hl).1
      | var hv | box hv | tuple hv | lit hv | mutLoan hv | shrBorrow hv | shrLoan hv | mutBorrow hv
      | resBorrow hv | adt hv | cons hv | struct hv | bot hv
      | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
  | resBorrow α p β f ihp ihf =>
      intro Α inside hf
      cases hf with
      | resBorrow hv hb =>
          injection hv with hα hp hβ hf'
          subst hα hp hβ hf'
          obtain ⟨hs, hc⟩ := BC.Forgettable.mutBorrow_inv' hb
          rw [BC.LftVar.toFree?_monadLift] at hs
          intro hd
          rw [BC.LftVar.toFree?_monadLift] at hd
          simpa only [BC.LftCtx.kill_eq_of_dead hd] using hs
      | var hv | box hv | tuple hv | lit hv | mutLoan hv | shrBorrow hv | shrLoan hv | mutBorrow hv
      | resLoan hv | adt hv | cons hv | struct hv | bot hv
      | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
  | mutBorrow α τ_p τ_c _ _ =>
      intro Α inside hforget hdead
      obtain ⟨hsub, _⟩ := BC.Forgettable.mutBorrow_inv' hforget
      rwa [killDead_eq_self hdead] at hsub
  | mutLoan α τ ih =>
      intro Α inside hforget
      exact ih (BC.Forgettable.mutLoan_inv' hforget).1
  | shrLoan α τ ih =>
      intro Α inside hforget
      exact ih (BC.Forgettable.shrLoan_inv' hforget).1
  | lit _ | symbolic _ _ | ifThenElse _ _ _ _ _ | var _ | tuple _ _ | shrBorrow _ _ _ | box _ _
  | adt _ _ _ _ | cons _ _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro _ _ _
      trivial

set_option maxHeartbeats 1000000 in
/-- **Dead-borrow soundness is preserved by going down a subtyping.** The
    induction runs on the trans-free normal form, whose every source is a
    component of the original source and is therefore closed outside its
    layout annotations, as the forgettability transport of a dead reserved
    loan's current needs. -/
private theorem BCValueDeadBorrow_of_subtypeTF {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {source target : BC.Value}
    {Α₁ : BC.LftSet}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormedL D Δ.toBC) (hsourceL : source.Closed)
    (hsub : BC.SubtypeTF D Δ.toBC (Γ.killSet Alpha) Α₁ source target) :
    BCValueDeadBorrow D Δ Γ Alpha target →
    BCValueDeadBorrow D Δ Γ Alpha source := by
  refine BC.SubtypeTF.rec
    (motive_1 := fun ctx _Α₀ source target _ =>
      ctx = Γ.killSet Alpha →
      source.WellFormedL D Δ.toBC → source.Closed →
      BCValueDeadBorrow D Δ Γ Alpha target →
      BCValueDeadBorrow D Δ Γ Alpha source)
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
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
          BC.Subtype.forgettable_leftRecCS hD hw.2.2.2.1 (by lcv_close) hc0 htarget.2⟩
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
      intro Γ₀ Α v w α β p c f e hs hpc hcf hce hcompat hguard hrest _ ih
        hctx hw hl hd
      subst Γ₀; subst v
      simp only [BCValueDeadBorrow, BC.LftVar.toFree?_monadLift] at hd ⊢
      rw [BC.Value.WellFormedL.resLoan_iff] at hw
      have hdl := ih rfl (BC.Value.WellFormedL.mutLoan_iff.mpr hw.2.2.2.2) (by lcv_close) hd
      obtain ⟨hep, hfe⟩ := BC.Forgettable.mutBorrow_inv' hguard
      refine ⟨fun hdead => ?_, fun _ => hdl⟩
      have hce0 := hce.to_empty_alpha (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h)
      exact ⟨.transRule hce0 (by simpa only [BC.LftVar.toFree?,
          BC.LftCtx.kill_eq_of_dead BC.LftDead.empty] using hep),
        BC.Subtype.forgettable_leftRecCS hD hw.2.2.2.1 (by lcv_close) hce0 hfe⟩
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
  case mutLoanSame | shrLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner ih hctx hw hl hd
      subst Γ₀; subst source; subst target
      exact ih rfl hw hl hd
  case bot =>
      intro Γ₀ Α₀ source target τ τ_b hsource htarget hforget hcompat _ hctx hw hl hd
      subst Γ₀; subst source
      exact BCValueDeadBorrow_of_forgettable hforget
  case mutLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner hforget ihInner hctx hw hl hd
      subst Γ₀; subst source
      exact BCValueDeadBorrow_of_forgettable hforget
  case covariant | contravariant | invariant => intros; trivial

private theorem BCValueEndableSource.deadBorrow {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hsource : BCValueEndableSource D Δ Γ Alpha τ)
    (hD : D.WellFormed) (hw : τ.WellFormed D Δ.toBC) (hτl : τ.Closed) :
    BCValueDeadBorrow D Δ Γ Alpha τ := by
  rcases hsource with ⟨Α, target, hs, he, hl⟩ | ⟨Α, inside, hf⟩
  · have htc := (hs.closed_iff hD).mp hτl
    exact BCValueDeadBorrow_of_subtypeTF hD hw.toL hτl (hs.toTransFreeRec hD hw hτl htc)
      (endable_live_deadBorrow hD ((BC.Subtype.wellFormedL_iff hD hs).mp hw.toL) htc he hl)
  · exact BCValueDeadBorrow_of_forgettable hf

private theorem BCValueEndableSource_pending_mutBorrow {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    (hD : D.WellFormed)
    (hw : (BC.Value.mutBorrow α τ_p τ_c).WellFormed D Δ.toBC)
    (hl : (BC.Value.mutBorrow α τ_p τ_c).Closed)
    (hpending : BC.LftDead (Γ.killSet Alpha) α)
    (hsource :
      BCValueEndableSource D Δ Γ Alpha
        (.mutBorrow α τ_p τ_c)) :
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ τ_c τ_p := by
  exact hsource.deadBorrow hD hw hl (by rwa [BC.LftVar.toFree?_monadLift])

private theorem Env.ReorgInvariant.mutBorrow_current_pending {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v : Value}
    (hread : EnvRead Ω π
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hα₀ : ¬ BC.LftLive (Γ.killSet Alpha) α₀) :
    BC.LftDead (Γ.killSet Alpha) α :=
  .leDead (.mem hα₀) (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf).1

/-- Proof-only: forgettable evidence at `v` (in `Γe`, at the innermost forgotten borrow `μ^?`,
    with budget `Y`) is *clean* for the killed context `Γk`: `Γe` is no stronger than `Γk`
    (together with `Γk ≤ Γe`, the two are equivalent), and `μ^?` is dead or below every lifetime
    of the budget and every hidden lifetime of `v` — the provenance condition under which the
    assumptions `μ^? ≤ η⃗` of Forgettable-Adt hold in `Γk` and `μ^?` may be replaced by `∅`
    (`ForgettableU.mu_none_of_le`). -/
private def ForgetClean (Γk : LftCtx) (Γe : BC.ExtLftCtx) (μ : Option Lifetime)
    (Y : Multiset Lifetime) (v : Value) : Prop :=
  BC.Ctx.Le Γe.ctx Γk.toLftCtx ∧
    (BC.LftDead Γe.ctx μ ∨ ∀ x, x ∈ Y ∨ x ∈ v.hiddenOf → BC.LftLe Γe.ctx μ (some x))

/-- Evidence that a value read on the way to an ending target is endable. The forgettable
    case is read in any extended context strengthening `ext(Γ.killSet Alpha)` and binding and
    consuming nothing: the fields of an ADT value with hidden lifetimes are forgotten in
    `ext(Γ) ∪ {μ^? ≤ η⃗}` (Forgettable-Adt). A flag `clean` records when the evidence is
    `ForgetClean` (equivalent to the killed context, `μ^?` dead or entailed below the budget and
    the hidden lifetimes); Lean-only restatement of Session 59, so that the heads can replace
    `μ^?` by `∅` and the context by `ext(Γ.killSet Alpha)`. -/
private inductive Value.EndableEvidence
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (v : Value) : Prop where
  | endable : ∀ {source : Value},
      v = source →
      source.Endable D Δ (Γ.killSet Alpha) →
      EndableEvidence D Δ Γ Alpha v
  | forgettable : ∀ {source : Value} {Γe : BC.ExtLftCtx} {μ : Option Lifetime}
      {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool},
      v = source →
      Γe.exists = ∅ →
      Γe.consumed = ∅ →
      BC.Ctx.Le (Γ.killSet Alpha) Γe.ctx →
      ∀ clean : Bool, (clean = true → ForgetClean (Γ.killSet Alpha) Γe μ Y source) →
      Forgettable D Δ Γe μ Α Y inside source →
      EndableEvidence D Δ Γ Alpha v
  | source : ∀ {source : Value},
      v = source →
      BCValueEndableSource D Δ Γ Alpha source.toBC →
      EndableEvidence D Δ Γ Alpha v

/-- Forgettable evidence, flagged clean exactly when it is (classically). -/
private theorem Value.EndableEvidence.ofForgettable {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {v : Value} {Γe : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    (hX : Γe.exists = ∅) (hC : Γe.consumed = ∅) (hle : BC.Ctx.Le (Γ.killSet Alpha) Γe.ctx)
    (h : Forgettable D Δ Γe μ Α Y inside v) : v.EndableEvidence D Δ Γ Alpha := by
  by_cases hcl : ForgetClean (Γ.killSet Alpha) Γe μ Y v
  · exact .forgettable rfl hX hC hle true (fun _ => hcl) h
  · exact .forgettable rfl hX hC hle false (fun h => Bool.noConfusion h) h

private theorem Value.EndableEvidence.of_hasType (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {allowDead : Bool}
    {v : Value} {τ_p τ_f : BC.Value}
    (hwfv : v.WellFormed D Δ (Γ.killSet Alpha) Α allowDead)
    (htype : HasType D Δ (Γ.killSet Alpha) Α v τ_p)
    (hfuture : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α τ_p τ_f)
    (hsource : BCValueEndableSource D Δ Γ Alpha τ_f) (hl : v.toBC.Closed) :
    v.EndableEvidence D Δ Γ Alpha := by
  have hsub' :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α v.toBC τ_f := by
    -- TODO(exadt-w3): the typing `htype` is extended (option (A′)), while the BC endable
    -- source (`BCValueEndableSource`) is read along plain BC subtyping; it must come
    -- from BC's Reorg-EndLifetimes premise on `toBC(Ω)` (plain → plain).
    exact sorry
  exact .source rfl
    (BCValueEndableSource_mono hD hwfv.toBC hsub' hsource hl)

/-- The evidence at a value is either LLBCα forgettability (in a context strengthening
    `ext(Γ.killSet Alpha)` and binding and consuming nothing) or a plain endable source of
    its BC image. -/
private theorem Value.EndableEvidence.forgettable_or_source {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Α : BC.LftSet} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ (Γ.killSet Alpha) Α true)
    (hl : v.AllValidLifetimes Γ) (he : v.EndableEvidence D Δ Γ Alpha) :
    (∃ (Γe : BC.ExtLftCtx) (μ : Option Lifetime) (Α' : BC.LftSet) (Y : Multiset Lifetime)
        (inside : Bool), Γe.exists = ∅ ∧ Γe.consumed = ∅ ∧
        BC.Ctx.Le (Γ.killSet Alpha) Γe.ctx ∧ Forgettable D Δ Γe μ Α' Y inside v) ∨
      BCValueEndableSource D Δ Γ Alpha v.toBC := by
  cases he with
  | endable hv hend =>
      subst hv
      exact .inr (BCValueEndableSource_of_endable (hend.toBC hw)
        (toBC_allLive (hw.weak hD) hl rfl))
  | forgettable hv hX hC hle _ _ hf =>
      subst hv
      exact .inl ⟨_, _, _, _, _, hX, hC, hle, hf⟩
  | source hv hs =>
      subst hv
      exact .inr hs

/-- The residual of the heads' forgettable branch once `μ^?` and the context are cleaned:
    LLBCα forgettability at `∅` in `ext(Γ.killSet Alpha)` gives an endable source of the BC
    image. -/
private theorem BCValueEndableSource_of_forgettableExt {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Α Α' : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ (Γ.killSet Alpha) Α true)
    (hl : v.AllValidLifetimes Γ)
    (h : Forgettable D Δ (.ext (Γ.killSet Alpha)) none Α' Y inside v) :
    BCValueEndableSource D Δ Γ Alpha v.toBC := by
  -- TODO(exadt-w3): (Task B, extended scheduling source) the BC image of LLBCα forgettability
  -- is *extended* (`chain_forget`: a chain in `ext(Γ)` then `ExtForgettable`), while
  -- `BCValueEndableSource` is plain BC; extended does not imply plain
  -- (reports/exadt-snapshot-typing.md §1.3). Needs `BCValueEndableSource` restated as the
  -- extended reference `endable_source` with its child decomposition.
  exact sorry

private theorem Value.EndableEvidence.toSource {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Α : BC.LftSet} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ (Γ.killSet Alpha) Α true)
    (hl : v.AllValidLifetimes Γ) (he : v.EndableEvidence D Δ Γ Alpha) :
    BCValueEndableSource D Δ Γ Alpha v.toBC := by
  cases he with
  | endable hv hend =>
      subst hv
      exact BCValueEndableSource_of_endable (hend.toBC hw) (toBC_allLive (hw.weak hD) hl rfl)
  | source hv hs =>
      subst hv
      exact hs
  | @forgettable _ Γe μ Α' Y inside hv hX hC hle cl hcl hf =>
      subst hv
      cases cl with
      | true =>
          -- Clean evidence: `μ^?` is replaced by `∅` and the context by `ext(Γ.killSet Alpha)`.
          obtain ⟨hback, hμ⟩ := hcl rfl
          have h₀ : Forgettable D Δ Γe none Α' Y inside v := by
            rcases hμ with hdead | hent
            · exact ForgettableU.mu_dead_none hdead hf
            · refine ForgettableU.mu_none_of_le (E := (Y + v.hiddenOf).toFinset) hf
                (fun x hx => hent x (Multiset.mem_add.mp (Multiset.mem_toFinset.mp hx)))
                (fun x hx => by rw [hX] at hx; exact absurd hx (Finset.notMem_empty x)) le_rfl
                (fun x hx => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (.inl hx)))
                (fun x hx => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (.inr hx)))
          have h₁ : Forgettable D Δ (.ext (Γ.killSet Alpha)) none Α' Y inside v :=
            h₀.equiv ⟨hback, hle, by simp [BC.ExtLftCtx.ext, hX], by simp [BC.ExtLftCtx.ext]⟩
          exact BCValueEndableSource_of_forgettableExt hD hw hl h₁
      | false =>
          -- TODO(exadt-w3): forgettable evidence at a head that is not `ForgetClean`: an
          -- assumption `μ^? ≤ η` of Forgettable-Adt on the read path, or the innermost
          -- forgotten borrow `μ^?` itself, is neither dead nor entailed by `Γ.killSet Alpha`.
          -- Needs, by the origin of the evidence (reports/exadt-implied-bounds.md, "Follow-up:
          -- RL roots and in-phase saturation"): below a forgotten root, the root saturation
          -- (`HiddenRootSaturated`, produced before Reorg-EndLifetimes by
          -- `reorganization_step_sim`) threaded to the heads; below a reserved loan with
          -- `res = false`, `.source` evidence from its plain typing `has_type(Γ, ∅, v_c, τ_p)`
          -- (F.1) instead of `Forgettable₀`; below a cyclic reserved loan, a plain typing of
          -- the content (F.2, candidate invariant conjunct, not adopted); below a subtree
          -- written by an in-phase give-back, the give-back's own evidence (F.4).
          exact sorry

private def EndableTargetShape
    (ℓ : LoanId) (target : Value) : Prop :=
  (∃ α₀ α τ_p_0 τ_p current,
    target = .mutBorrow ℓ α₀ α τ_p_0 τ_p current) ∨
  ∃ vis α₀ α τ_f τs,
    target = .mutLoan vis ℓ α₀ α τ_f τs

private def EndableTargetFact
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (ℓ : LoanId) (target : Value) : Prop :=
  (∃ α₀ α τ_p_0 τ_p current,
    target = .mutBorrow ℓ α₀ α τ_p_0 τ_p current ∧
    (BC.LftDead (Γ.killSet Alpha) α →
      HasType D Δ (Γ.killSet Alpha) ∅ current τ_p)) ∨
  ∃ vis α₀ α τ_f τs,
    target = .mutLoan vis ℓ α₀ α τ_f τs ∧
    BCValueEndableSource D Δ Γ Alpha (latestFuture τ_f τs)

private theorem Value.EndableEvidence.targetFact {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Α : BC.LftSet} {target : Value} {ℓ : LoanId}
    (hD : D.WellFormed) (hwf : target.WellFormed D Δ (Γ.killSet Alpha) Α true)
    (hvalid : target.AllValidLifetimes Γ) (hevidence : target.EndableEvidence D Δ Γ Alpha)
    (hshape : EndableTargetShape ℓ target) : EndableTargetFact D Δ Γ Alpha ℓ target := by
  rcases hshape with ⟨α₀, α, p₀, p, current, rfl⟩ | ⟨vis, α₀, α, f, ts, rfl⟩
  · have hs := hevidence.toSource hD hwf hvalid
    refine .inl ⟨α₀, α, p₀, p, current, rfl, ?_⟩
    intro hd
    refine HasType.of_subtype ?_
    exact BCValueEndableSource_pending_mutBorrow hD
      (by simpa only [Value.toBC] using (hwf.weak hD).toBCWF)
      (by simpa only [Value.toBC] using (hwf.weak hD).toBC_closed) hd
      (by simpa only [Value.toBC] using hs)
  · have hs := hevidence.toSource hD hwf hvalid
    have hlatest : BCValueEndableSource D Δ Γ Alpha (latestFuture f ts) := by
      cases vis with
      | false => simpa only [Value.toBC] using hs
      | true =>
          simpa only [Value.toBC, BCValueChildSources] using
            BCValueEndableSource_childSources hD hwf.toBC (by simpa only [Value.toBC,
                BC.Value.Closed] using (hwf.weak hD).toBC_closed) hs
    exact .inr ⟨vis, α₀, α, f, ts, rfl, hlatest⟩

/-- The hidden list of an ADT value read in the environment is hidden in the killed context. -/
private theorem Env.ReorgInvariant.adt_hidden_killSet {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π : Path} {T : String} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))}
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime}
    (hr : EnvRead Ω π (.adt T n cons αs? τs vs ηs)) :
    ∀ η ∈ ηs, η ∈ (Γ.killSet Alpha).hidden := fun _ hη =>
  LftCtx.hidden_subset_killSet hhid (hinv.hiddenInv.hiddenSub
    (hr.hiddenOf_subset (Multiset.mem_toFinset.mpr (Value.mem_hiddenOf_adt_own hη))))

/-- A folded ADT's field inherits its declared field type's endable-source
    evidence, using the actual local typing of that physical field. -/
private theorem BCValueEndableSource_foldedAdt_field {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {T : String} {n : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {i : Nat} {Α : BC.LftSet} {allowDead : Bool}
    (hD : D.WellFormed)
    (hwf : Value.WellFormed D Δ (Γ.killSet Alpha) Α
      (.adt T n cons αs τs vs ηs) allowDead)
    (hcons : cons = false) (hi : i < vs.length)
    (hsource : BCValueEndableSource D Δ Γ Alpha (.adt T αs τs))
    (hτlc : BC.Values.ClosedIn [] τs)
    (hηs : ∀ η ∈ ηs, η ∈ (Γ.killSet Alpha).hidden) :
    BCValueEndableSource D Δ Γ Alpha vs[i].toBC := by
  obtain ⟨⟨T_d, hd, _, hα, hτ, _, -, hfields⟩, hwfvs, hwfArgs⟩ := hwf
  have hwfAdt : BC.Value.WellFormedL D Δ.toBC (.adt T αs τs) :=
    BC.Value.WellFormedL.adt_iff.mpr
      ⟨⟨T_d, hd, (hα αs rfl).symm.trans (length_coe αs).symm, hτ.symm⟩,
        fun τ hτ => (hwfArgs τ hτ).toL⟩
  obtain ⟨hlenf, _, hhas⟩ := hfields (T_d.fieldTypes n αs τs (ηs.map some)) rfl
  obtain ⟨-, hlenη, hhas⟩ := hhas hcons
  have hiField : i < (T_d.fieldTypes n αs τs (ηs.map some)).length := by
    rw [← hlenf]; exact hi
  refine BCValueEndableSource_mono hD
    (Values.WellFormed.get hwfvs i hi).toBC (Α₁ := Α)
    (τ₁ := (T_d.fieldTypes n αs τs (ηs.map some))[i]) (by
      -- TODO(exadt-w3): the field typing is extended (option (A′)), while the BC endable
      -- source is read along plain BC subtyping; it must come from BC's
      -- Reorg-EndLifetimes premise on `toBC(Ω)` (plain → plain).
      exact sorry) ?_
    ((Value.WellFormed.weak (Values.WellFormed.get hwfvs i hi) hD).toBC_closed)
  have hcs := BCValueEndableSource_childSources hD hwfAdt
    ⟨coeList_LC αs, BC.Values.LC_iff.mpr fun τ hτ => (hwfArgs τ hτ).closed⟩ hsource
    ⟨coeList_LC αs, hτlc⟩ T_d hd n (ηs.map some)
    (.inr ⟨by rw [List.length_map, hlenη], fun γ hγ => by
      obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
      exact ⟨η, rfl, hηs η hη⟩⟩)
  simp only [map_toFree?_coe] at hcs
  exact hcs i hiField

/-! ### Carrying the endable evidence down a read

Ordinary mutable-borrow descent carries `Value.EndableEvidence`
unconditionally. A cyclic mutable borrow supplies the erased current's
evidence through its stored current type:

* at a pending mutable borrow, `Value.Endable` yields `v_c.Endable` directly;
* at a cyclic mutable borrow, whose retained value is invisible to BC, the
  stored current type `τ_c` carries endable evidence and `Value.WellFormed` types
  the retained value at it, while forgettable evidence is carried to the retained
  value directly.

Forgettable evidence is always carried by inverting LLBCα forgettability at the
read value, never through `Value.EndableEvidence.toSource`.

Correspondingly `BCValueChildSources`' mutable-borrow clause is the plain
`BCValueEndableSource τ_c`, with no `∨ Γ' ⊢ τ_c ≤ τ_p` escape hatch. -/

private theorem Env.ReorgInvariant.read_endableEvidence {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hhid : Alpha ∩ Γ.hidden = ∅)
    {source target : Value} {π : Path} {Α : BC.LftSet}
    (henv : EnvRead Ω π source)
    (hwf : source.WellFormed D Δ (Γ.killSet Alpha) Α true)
    (hvalid : source.AllValidLifetimes Γ)
    (hevidence : source.EndableEvidence D Δ Γ Alpha)
    {P : PathElems} (hread : Read source P target) :
    target.EndableEvidence D Δ Γ Alpha := by
  have hDw := hinv.wellFormed.declsWf
  induction hread generalizing π Α with
  | @ifThenElse source current target s b τ_i_0 τ P Q hv hP hi ih =>
      subst hv; subst hP
      have henv' := henv.append (.ifThenElse rfl rfl (.base rfl rfl))
      rcases hevidence.forgettable_or_source hinv.wellFormed.declsWf hwf hvalid with
        ⟨Γe, μ, Α', Y, inside, hX, hC, hle, hforget⟩ | hsource
      · cases hforget with
        | ifThenElse htarget hinner _ =>
            injection htarget
            subst_vars
            exact ih henv' hwf.1 hvalid.1 (.ofForgettable hX hC hle hinner)
        | _ => simp only [reduceCtorEq] at *
      have hchildren := BCValueEndableSource_childSources
        hinv.wellFormed.declsWf hwf.toBC (by simpa only [Value.toBC, BC.Value.Closed] using
            (hwf.weak hinv.wellFormed.declsWf).toBC_closed) hsource
      refine ih henv' hwf.1 hvalid.1 (.source rfl ?_)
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
      | false => exact .ofForgettable rfl rfl (BC.Ctx.Le.refl _) ((hwf.2.2.2.2.2.2.2.1 rfl).2.2)
      | true =>
          rcases hevidence.forgettable_or_source hinv.wellFormed.declsWf hwf hvalid with
            ⟨Γe, μ, Α', Y, inside, hX, hC, hle, hforget⟩ | hs
          · cases hforget with
            | resLoan htarget _ _ _ _ hinner _ =>
                injection htarget
                subst_vars
                exact .ofForgettable hX hC hle hinner
            | _ => simp only [reduceCtorEq] at *
          have hc := BCValueEndableSource_childSources hinv.wellFormed.declsWf hwf.toBC (by simpa
              only [Value.toBC, BC.Value.Closed] using (hwf.weak
              hinv.wellFormed.declsWf).toBC_closed) hs
          simp only [Value.toBC, BCValueChildSources] at hc
          exact .source rfl hc.1
  | cyclicResLoan hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.cyclicResLoan rfl rfl (.base rfl rfl))
      exact ih henv' hwf.2.2.2.1 hvalid.2.2.2.1
        (.ofForgettable rfl rfl (BC.Ctx.Le.refl _) (hinv.wellFormed.crlCurrentForgettable henv))
  | @activatedResLoan source result current α β p c f P Q _ hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.activatedResLoan rfl rfl (.base rfl rfl))
      rcases hevidence.forgettable_or_source hinv.wellFormed.declsWf hwf hvalid with
        ⟨Γe, μ, Α', Y, inside, hX, hC, hle, hforget⟩ | hs
      · cases hforget with
        | activatedResLoan htarget _ _ hinner =>
            injection htarget
            subst_vars
            exact ih henv' hwf.2.2.1 hvalid.2.2.1 (.ofForgettable hX hC hle hinner)
        | _ => simp only [reduceCtorEq] at *
      have hm := BC.Value.WellFormed.resLoan_iff.mp hwf.2.1
      have hbc : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α
          (.mutLoan β f) (.resLoan α p c β f) :=
        .resLoanDeadRight rfl rfl (by decide) hwf.1 hm.1 (hm.1.symm.trans hm.2.1)
      exact ih henv' hwf.2.2.1 hvalid.2.2.1
        (.of_hasType hinv.wellFormed.declsWf hwf.2.2.1 hwf.2.2.2 hbc
          (by simpa only [Value.toBC] using hs)
          ((hwf.2.2.1.weak hDw).toBC_closed))
  | @activatedResBorrow source result current α β p f P Q hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.activatedResBorrow rfl rfl (.base rfl rfl))
      rcases hevidence.forgettable_or_source hinv.wellFormed.declsWf hwf hvalid with
        ⟨Γe, μ, Α', Y, inside, hX, hC, hle, hforget⟩ | hs
      · cases hforget with
        | activatedResBorrow htarget _ hinner =>
            injection htarget
            subst_vars
            exact ih henv' hwf.2.1 hvalid.2.2.1 (.ofForgettable hX hC hle hinner)
        | _ => simp only [reduceCtorEq] at *
      have hbc : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α
          (.mutBorrow β f p) (.resBorrow α p β f) :=
        .transRule (.resBorrowRight (α := none) rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl))
      exact ih henv' hwf.2.1 hvalid.2.2.1
        (.of_hasType hinv.wellFormed.declsWf hwf.2.1 hwf.2.2 hbc
          (by simpa only [Value.toBC] using hs)
          ((hwf.2.1.weak hDw).toBC_closed))
  | base hP htarget =>
      subst_vars
      exact hevidence
  | var hvalue hP hinner ih =>
      subst_vars
      obtain ⟨_, _, hwfInner, _, hfrozen, _⟩ := hwf
      have henv' := henv.append
        (Read.var rfl rfl (Read.base rfl rfl))
      refine ih henv' hwfInner hvalid ?_
      /- The payload is frozen in `hiddenAsFrozen(Γ.killSet Alpha)`, whose frozen lifetimes
         (the frozen and hidden lifetimes of `Γ.killSet Alpha`) are live there. -/
      exact .endable rfl (Value.Endable.of_wellFormed_frozenIn hwfInner hfrozen
        (fun hα => (Γ.killSet Alpha).hiddenAsFrozen.frozenLive hα) hDw)
  | ghost hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append (Read.ghost rfl rfl (Read.base rfl rfl))
      refine ih henv' (by simpa only [Value.WellFormed] using hwf)
        (by simpa only [Value.AllValidLifetimes] using hvalid) ?_
      cases hevidence with
      | endable heq hend =>
          subst_vars
          exact .endable rfl (by simpa only [Value.Endable] using hend)
      | forgettable heq hX hC hle _ _ hforget =>
          subst_vars
          cases hforget with
          | ghost htarget hin =>
              injection htarget
              subst_vars
              exact .ofForgettable hX hC hle hin
          | _ => simp only [reduceCtorEq] at *
      | source heq hsource =>
          subst_vars
          exact .source rfl (by simpa only [Value.toBC] using hsource)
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
        | forgettable heq hX hC hle _ _ hforget =>
            subst_vars
            cases hforget with
            | box htarget hforgetInner =>
                injection htarget
                subst_vars
                exact .ofForgettable hX hC hle hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            exact .source rfl (by
              simpa [Value.toBC, BCValueChildSources] using
                BCValueEndableSource_childSources hinv.wellFormed.declsWf
                   (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                       BC.Value.Closed] using (hwf.weak hinv.wellFormed.declsWf).toBC_closed)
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
        | forgettable heq hX hC hle _ _ hforget =>
            subst_vars
            cases hforget with
            | mutBorrow htarget _ _ hsub _ hforgetInner =>
                injection htarget
                subst_vars
                exact .ofForgettable hX hC hle hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            have hwhole :
                BCValueEndableSource D Δ Γ Alpha
                  (.mutBorrow α τ_p current.toBC) := by
              simpa [Value.toBC] using hsource
            exact .source rfl
              (BCValueEndableSource_mutBorrow_current
                hinv.wellFormed.declsWf
                (by simpa only [Value.toBC] using hwf.toBC)
                (by simpa only [Value.toBC, BC.Value.Closed] using (hwf.weak hinv.wellFormed.declsWf).toBC_closed)
 hwhole)
  | @cyclicMutBorrow v target v_c k Α_c β σ_p_0 σ_p σ_c_0 σ_c projs Pi
      hvalue hP hinner ih =>
      /- `Read-CyclicMutableBorrow`: BC does not see the retained value, but the
         borrow *stores* its current type `σ_c`, `Value.WellFormed` types the
         retained value at it. Endability yields an endable source for `σ_c`
         (`Value.Endable`'s clause is BC's own on the projection, whose recursion
         into the current type is unconditional), and so does an endable source
         (BC's projection is `mut_borrow β σ_p σ_c`); forgettability is carried to
         the retained value directly. -/
      subst_vars
      have henv' := henv.append
        (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))
      /- Forgettable evidence is carried to the retained value itself: the last premise of
         Forgettable-CyclicMutableBorrow is LLBCα forgettability of `v_c` (at `μ^? = α`, in
         the same context), so no endable source of `σ_c` is needed. -/
      have hcurrentSource : (∃ (Γe : BC.ExtLftCtx) (μ : Option Lifetime) (Α' : BC.LftSet)
            (Y : Multiset Lifetime), Γe.exists = ∅ ∧ Γe.consumed = ∅ ∧
            BC.Ctx.Le (Γ.killSet Alpha) Γe.ctx ∧ Forgettable D Δ Γe μ Α' Y true v_c) ∨
          BCValueEndableSource D Δ Γ Alpha σ_c := by
        cases hevidence with
        | endable heq hend =>
            subst_vars
            simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at hend
            exact .inr (Or.inl ⟨∅, σ_c, .refl rfl, (BC.Value.Endable_mutBorrow.mp hend).2,
              hvalid.2.2.2.2.2.1⟩)
        | forgettable heq hX hC hle _ _ hforget =>
            subst_vars
            cases hforget with
            | cyclicMutBorrow htarget _ _ _ hforgetInner =>
                injection htarget
                subst_vars
                exact .inl ⟨_, _, _, _, hX, hC, hle, hforgetInner⟩
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            exact .inr (BCValueEndableSource_mutBorrow_current
              hinv.wellFormed.declsWf
              (by simpa only [Value.toBC] using hwf.toBC)
              (by simpa only [Value.toBC, BC.Value.Closed] using (hwf.weak hinv.wellFormed.declsWf).toBC_closed)
              (by simpa [Value.toBC] using hsource))
      rcases hcurrentSource with ⟨Γe, μ, Α', Y, hX, hC, hle, hforgetInner⟩ | hcurrentSource
      · exact ih henv' hwf.2.2.2.1 hvalid.2.2.2.2.2.2 (.ofForgettable hX hC hle hforgetInner)
      exact ih henv' hwf.2.2.2.1 hvalid.2.2.2.2.2.2
        (Value.EndableEvidence.of_hasType hinv.wellFormed.declsWf
          hwf.2.2.2.1 (hwf.2.2.1.mono_alpha (Finset.empty_subset _))
          (BC.SubtypeM.refl rfl) hcurrentSource
          ((hwf.2.2.2.1.weak hinv.wellFormed.declsWf).toBC_closed))
  | virtualMutLoan hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.1 hvalid.2.2.1
        (.ofForgettable rfl rfl (BC.Ctx.Le.refl _) hwf.2.2.2.2.1)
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
        | forgettable heq hX hC hle _ _ hforget =>
            subst_vars
            cases hforget with
            | fakeMutLoan htarget hallow hforgetInner =>
                injection htarget
                subst_vars
                exact .ofForgettable hX hC hle hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            exact .source rfl (by
              simpa [Value.toBC, BCValueChildSources] using
                BCValueEndableSource_childSources hinv.wellFormed.declsWf
                   (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                       BC.Value.Closed] using (hwf.weak hinv.wellFormed.declsWf).toBC_closed)
                       hsource)
  | bot hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.bot rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.2.2.1 hvalid
        (.ofForgettable rfl rfl (BC.Ctx.Le.refl _) hwf.1)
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
        | forgettable heq hX hC hle _ _ hforget =>
            subst_vars
            cases hforget with
            | shrLoan htarget hallow hforgetInner =>
                injection htarget
                subst_vars
                exact .ofForgettable hX hC hle hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            refine .source rfl ?_
            cases vis with
            | true =>
                simpa [Value.toBC, BCValueChildSources] using
                  BCValueEndableSource_childSources
                    hinv.wellFormed.declsWf
                    (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                        BC.Value.Closed] using (hwf.weak hinv.wellFormed.declsWf).toBC_closed)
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
        | forgettable heq hX hC hle _ _ hforget =>
            have hforgetTuple := heq.symm ▸ hforget
            obtain ⟨_, hforgetComponent⟩ :=
              hforgetTuple.tuple_get index hi
            rw [hget] at hforgetComponent
            exact .ofForgettable hX hC hle hforgetComponent
        | source heq hsource =>
            have hsourceTuple :
                BCValueEndableSource D Δ Γ Alpha
                  (Value.tuple values).toBC :=
              heq.symm ▸ hsource
            exact .source rfl
              (by
                have hs :=
                  BCValueEndableSource_childSources hinv.wellFormed.declsWf
                     (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                         BC.Value.Closed] using (hwf.weak hinv.wellFormed.declsWf).toBC_closed)
                         hsourceTuple
                simp only [Value.toBC, BCValueChildSources] at hs
                have hcomponentSource :=
                  hs index (by simpa using hi)
                simpa only [List.getElem_map, hget] using
                  hcomponentSource)
  | @fieldAdt _ _ component T n consFlag αs τs values ηs index _ Q
      hvalue hlookup hP hinner ih =>
      subst hvalue
      have henv' := henv.append
        (Read.fieldAdt rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hwfComponent := Values.WellFormed.get hwf.2.1 index hi
      have hvalidFields : Values.AllValidLifetimes Γ values := by
        cases αs with
        | none => simpa only [Value.AllValidLifetimes] using hvalid.1
        | some lfts =>
            simp only [Value.AllValidLifetimes] at hvalid
            exact hvalid.2.2.1
      have hvalidComponent :=
        Values.AllValidLifetimes.get hvalidFields index hi
      rw [hget] at hwfComponent hvalidComponent
      refine ih henv' hwfComponent hvalidComponent ?_
      · cases hevidence with
        | endable heq hend =>
            have hendAdt :
                (Value.adt T n consFlag αs τs values ηs).Endable
                  D Δ (Γ.killSet Alpha) :=
              heq.symm ▸ hend
            cases consFlag with
            | false =>
                simp only [Value.Endable] at hendAdt
                obtain ⟨lfts, he, hendBC⟩ := hendAdt
                subst αs
                have hηs := hinv.adt_hidden_killSet hhid henv
                obtain ⟨⟨T_d, hd, _, hα, hτ, _, -, hfields⟩, _, hwτs⟩ := hwf
                have hlenβ := (hα lfts rfl).symm
                have hlenτ := hτ.symm
                have hfieldData := hfields
                  (T_d.fieldTypes n lfts τs (ηs.map some)) rfl
                have hiField :
                    index < (T_d.fieldTypes n lfts τs (ηs.map some)).length := by
                  rw [← hfieldData.1]
                  exact hi
                have htype :=
                  (hfieldData.2.2 rfl).2.2 index hi hiField
                rw [hget] at htype
                have hwheader : BC.Value.WellFormedL D Δ.toBC (.adt T lfts τs) :=
                  BC.Value.WellFormedL.adt_iff.mpr
                    ⟨⟨T_d, hd, hlenβ.trans (length_coe lfts).symm, hlenτ⟩,
                      fun τ hτ => (hwτs τ hτ).toL⟩
                have hvalid_u := hvalid
                simp only [Value.AllValidLifetimes] at hvalid_u
                have hlive : (BC.Value.adt T lfts τs).AllValidLifetimes Γ := by
                  refine BC.Value.AllValidLifetimes_adt.mpr ⟨fun α hα => ?_, hvalid_u.2.1⟩
                  rw [coeLft_eq_map] at hα
                  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
                  exact BC.LftLiveOptV_ofOpt.mpr (hvalid_u.1 a ha)
                have hsourceFields :=
                  endable_live_childSources hinv.wellFormed.declsWf hwheader hendBC hlive
                    ⟨coeList_LC lfts,
                      BC.Values.LC_iff.mpr (fun τ hτ => (hwτs τ hτ).closed)⟩
                    T_d hd n (ηs.map some)
                    (.inr ⟨by rw [List.length_map, (hfieldData.2.2 rfl).2.1], fun γ hγ => by
                      obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
                      exact ⟨η, rfl, hηs η hη⟩⟩)
                simp only [map_toFree?_coe] at hsourceFields
                have hsourceField := hsourceFields index hiField
                exact Value.EndableEvidence.of_hasType
                  hinv.wellFormed.declsWf hwfComponent htype
                  (.refl rfl) hsourceField (by lcv_close)
            | true =>
                simp only [Value.Endable] at hendAdt
                exact .endable rfl
                  (by
                    have hcomponent :=
                      hendAdt values[index] (List.getElem_mem hi)
                    rwa [hget] at hcomponent)
        | forgettable heq hX hC hle cl hcl hforget =>
            have hforgetAdt := heq.symm ▸ hforget
            cases cl with
            | true =>
                obtain ⟨-, hμ⟩ := hcl rfl
                rw [← heq] at hμ
                obtain ⟨Y', -, hcomponent⟩ :=
                  Forgettable.adt_get_clean hforgetAdt hX hC hμ index hi
                rw [hget] at hcomponent
                exact .ofForgettable hX hC hle hcomponent
            | false =>
                obtain ⟨C, _, hcomponent⟩ :=
                  Forgettable.adt_get hforgetAdt index hi
                rw [hget] at hcomponent
                exact .ofForgettable (ExtLftCtx.extendC_withConsumed_exists hX C) rfl
                  (hle.trans (BC.ExtLftCtx.ctxLe_extendC _ C)) hcomponent
        | source heq hsource =>
            have hsourceAdt :
                BCValueEndableSource D Δ Γ Alpha
                  (Value.adt T n consFlag αs τs values ηs).toBC :=
              heq.symm ▸ hsource
            refine .source rfl ?_
            have hunfold :
                consFlag = true →
                  BCValueEndableSource D Δ Γ Alpha component.toBC := by
              intro hcons
              subst hcons
              simp only [Value.toBC] at hsourceAdt
              have hs :=
                BCValueEndableSource_childSources hinv.wellFormed.declsWf
                  (by simpa only [Value.toBC] using hwf.toBC)
                  (by simpa only [Value.toBC, BC.Value.Closed] using (hwf.weak hinv.wellFormed.declsWf).toBC_closed)
                  hsourceAdt
              simp only [BCValueChildSources] at hs
              have hcomponentSource :=
                hs index (by simpa using hi)
              simpa only [List.getElem_map, hget] using
                hcomponentSource
            cases consFlag with
            | false =>
                cases αs with
                | none =>
                    obtain ⟨T_d, hd, hshape, _⟩ := hwf.1
                    simp at hshape
                | some lfts =>
                    simp only [Value.toBC] at hsourceAdt
                    simpa only [hget] using
                      BCValueEndableSource_foldedAdt_field
                        hinv.wellFormed.declsWf hwf rfl hi hsourceAdt
                        (BC.Values.LC_iff.mpr (fun τ hτ => (hwf.2.2 τ hτ).closed))
                        (hinv.adt_hidden_killSet hhid henv)
            | true => exact hunfold rfl

/-- The endable evidence below a root covered by endable sources
    (`Value.HardCovered`): following the read, the first endable source met gives the
    evidence, which `read_endableEvidence` carries down to the target; the target cannot
    be met before, since its head has a dying hard lifetime. -/
private theorem Env.ReorgInvariant.hardCovered_endableEvidence {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {P : PathElems} :
    ∀ {pos : Nat} {π : PathElems} {root target : Value},
      EnvRead Ω ⟨pos, π⟩ root →
      root.HardCovered D Δ (Γ.killSet Alpha) →
      Read root P target →
      ¬ target.HardHeadLive (Γ.killSet Alpha) →
      target.EndableEvidence D Δ Γ Alpha := by
  induction P with
  | nil =>
      intro pos π root target henv hcov hread hhard
      have heq : target = root := by
        cases hread with
        | base _ h => exact h
        | var _ hP | derefBox _ hP | derefMutBorrow _ hP | cyclicMutBorrow _ hP
        | virtualMutLoan _ hP | fakeMutLoan _ hP | bot _ hP | shrLoan _ hP
        | activatedResBorrow _ hP | resLoan _ hP | activatedResLoan _ hP
        | cyclicResLoan _ hP | fieldTuple _ _ hP | fieldAdt _ _ hP
        | ifThenElse _ hP | ghost _ hP => cases hP
      subst heq
      cases hcov with
      | source hsub hend hvalid =>
          exact .source rfl (Or.inl ⟨∅, _, hsub, hend,
            hvalid.mono (fun _ h => (Finset.mem_filter.mp h).1)⟩)
      | node hh _ => exact absurd hh hhard
  | cons e Q ih =>
      intro pos π root target henv hcov hread hhard
      obtain ⟨c, hc, hrest⟩ := Read.cons_iff.mp hread
      cases hcov with
      | source hsub hend hvalid =>
          exact hinv.read_endableEvidence hhid henv
            (Env.wellFormed_read_at hinv.wellFormed.bindingsWf henv hinv.wellFormed.declsWf)
            (hinv.allValid.read henv)
            (.source rfl (Or.inl ⟨∅, _, hsub, hend,
              hvalid.mono (fun _ h => (Finset.mem_filter.mp h).1)⟩)) hread
      | node _ hch =>
          exact ih (henv.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)) (hch e c hc)
            hrest hhard

/-- **The endable evidence available at a read of the current frame.**

    A read starts at a binding: a named one is `Endable` by
    `Env.ReorgInvariant.endable`, an anonymous one is `Forgettable` by
    `Env.ReorgInvariant.anonDroppable`. Both are `Value.EndableEvidence`, which
    `read_endableEvidence` then carries down to the read target, with the
    precisely documented retained-CRL boundary above.

    The `endable` field is the reference's `endable(D, Δ, Γ, Α, Ω)`
    (`doc/Proofs/llbca.typ`, § Reorganizations), which sees the named bindings of
    the current frame only — hence `hcur`. Scheduled give-backs have a concrete
    initial lifetime dead in `Γ.kill Α`, possibly a predecessor outside `Α`.
    The `outerFrozen` field and frozen survival from `group` force such reads
    into the current frame. The `anonDroppable` field is a whole-environment
    invariant and needs no such restriction. -/
private theorem Env.ReorgInvariant.envRead_endableEvidence {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hhid : Alpha ∩ Γ.hidden = ∅)
    {π : Path} {target : Value}
    (htarget : EnvRead Ω π target)
    (hcur : π.pos < Ω.curFrame.bindings.length)
    (hhard : ¬ target.HardHeadLive (Γ.killSet Alpha)) :
    target.EndableEvidence D Δ Γ Alpha := by
  cases htarget with
  | @base root hlook hinner =>
      obtain ⟨binding, hget, hroot⟩ :=
        Option.map_eq_some_iff.mp hlook
      have hmem : binding ∈ Ω.bindings :=
        List.mem_of_getElem? hget
      have hmemCur : binding ∈ Ω.curFrame.bindings :=
        List.mem_of_getElem?
          (by rw [Env.curFrame_bindings_getElem? hcur]; exact hget)
      have hrootRead : EnvRead Ω ⟨π.pos, []⟩ root :=
        EnvRead.base hlook (Read.base rfl rfl)
      have hrootWf :=
        Env.wellFormed_read_at hinv.wellFormed.bindingsWf hrootRead hinv.wellFormed.declsWf
      have hrootValid :=
        hinv.allValid.read hrootRead
      obtain ⟨binder, root'⟩ := binding
      change root' = root at hroot
      subst root'
      cases binder with
      | named x =>
          rcases hinv.endable hmemCur with hend | hnh | hcov
          · exact hinv.read_endableEvidence hhid hrootRead hrootWf hrootValid (.endable rfl hend)
              hinner
          · exact absurd (hnh.read hinner).hardHeadLive hhard
          · exact hinv.hardCovered_endableEvidence hhid hrootRead hcov hinner hhard
      | anon =>
          have hanon : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω :=
            hinv.anonDroppable
          exact hinv.read_endableEvidence hhid hrootRead hrootWf hrootValid
            (.ofForgettable rfl rfl (BC.Ctx.Le.refl _) (hanon (b := .anon) (v := root) hmem rfl)) hinner

private theorem Env.ReorgInvariant.envRead_endableTargetFact {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hhid : Alpha ∩ Γ.hidden = ∅)
    {π : Path} {target : Value} {ℓ : LoanId}
    (htarget : EnvRead Ω π target)
    (hcur : π.pos < Ω.curFrame.bindings.length)
    (hhard : ¬ target.HardHeadLive (Γ.killSet Alpha))
    (hshape : EndableTargetShape ℓ target) :
    EndableTargetFact D Δ Γ Alpha ℓ target :=
  (hinv.envRead_endableEvidence hhid htarget hcur hhard).targetFact hinv.wellFormed.declsWf
    (Env.wellFormed_read_at hinv.wellFormed.bindingsWf htarget hinv.wellFormed.declsWf)
    (hinv.allValid.read htarget) hshape

private theorem Env.ReorgInvariant.endableEvidence_of_deadReal {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π : Path} {v : Value} {a : Lifetime} (hr : EnvRead Ω π v)
    (hd : BC.LftDead (Γ.killSet Alpha) (some a))
    (hreal : v.FrozenLifetimes Γ → BC.LftLive Γ.frozenOrHidden a)
    (hnh : v.HardHeadLive (Γ.killSet Alpha) → BC.LftLive (Γ.killSet Alpha) a) :
    v.EndableEvidence D Δ Γ Alpha := by
  have hcur : π.pos < Ω.curFrame.bindings.length := by
    by_contra hout
    have hf := Env.frozenLifetimes_of_envRead_not_curFrame hinv.outerFrozen hr hout
    exact hinv.frozenOrHidden_not_dead hhid hd (hreal hf)
  exact hinv.envRead_endableEvidence hhid hr hcur (fun h => hd.not_live (hnh h))

private theorem Env.ReorgInvariant.pending_resLoan_current {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π : Path} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β : Option Lifetime}
    {α : Option Lifetime} {p f : BC.Value} {ts : List BC.Value} {current : Value}
    (hr : EnvRead Ω π (.resLoan res ℓ α₀ α p current vis β₀ β f ts))
    (hd : BC.LftDead (Γ.killSet Alpha) (some α₀)) :
    HasType D Δ (Γ.killSet Alpha) ∅ current p ∧
      Forgettable₀ D Δ (.ext (Γ.killSet Alpha)) ∅ true current := by
  have hDw := hinv.wellFormed.declsWf
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf
  cases res with
  | false =>
      obtain ⟨-, ht, hf⟩ := hw.2.2.2.2.2.2.2.1 rfl
      exact ⟨ht, hf.change_alpha_core
        (.of_kept fun _ h => Or.inl (BC.LftSet.dead_of_mem_filterLe hd h))
        (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext])
        (fun _ ha => Multiset.mem_toFinset.mpr ha) (fun _ ha => Multiset.mem_toFinset.mpr ha)⟩
  | true =>
      have he := hinv.endableEvidence_of_deadReal hhid hr hd (fun hf => hf.1) (fun h => h.1)
      have hs := he.toSource hinv.wellFormed.declsWf hw (hinv.allValid.read hr)
      have hs' : BCValueEndableSource D Δ Γ Alpha
          (.resLoan α p current.toBC β (latestFuture f ts)) := by
        simpa only [Value.toBC] using hs
      obtain ⟨ht, hf⟩ := (hs'.deadBorrow hinv.wellFormed.declsWf
        (by simpa only [Value.toBC] using (hw.weak hDw).toBCWF)
        (by simpa only [Value.toBC] using (hw.weak hDw).toBC_closed)).1 (by rw [BC.LftVar.toFree?_monadLift]; exact .leDead hd hw.1)
      have hdist : current.HiddenDistinct :=
        (hinv.hiddenInv.hiddenDistinct.read hr).read (.resLoan rfl rfl (.base rfl rfl))
      have hcurHidden : ∀ a ∈ current.hiddenOf, a ∈ (Γ.killSet Alpha).hidden :=
        Read.hiddenOf_mem (fun _ ha => LftCtx.hidden_subset_killSet hhid
          (hinv.hiddenInv.hiddenSub (hr.hiddenOf_subset (Multiset.mem_toFinset.mpr ha))))
          (.resLoan rfl rfl (.base rfl rfl))
      exact ⟨HasType.of_subtype ht, transportForgettableBackward_budget hinv.wellFormed.declsWf
        (hw.2.2.2.1.to_empty_alpha (fun _ h => BC.LftSet.dead_of_mem_filterLe hd h)) le_rfl hdist
        hcurHidden rfl (BC.Forgettable.toExt hf)⟩

private theorem Env.ReorgInvariant.pending_resBorrow_return {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω π (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f))
    (hd : BC.LftDead (Γ.killSet Alpha) (some β₀)) :
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ (latestFuture p ts) f := by
  have hDw := hinv.wellFormed.declsWf
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf
  have he := hinv.endableEvidence_of_deadReal hhid hr hd (fun hf => hf.2.2.1) (fun h => h.2.2)
  have hs := he.toSource hinv.wellFormed.declsWf hw (hinv.allValid.read hr)
  cases res_b with
  | false =>
      have hs' : BCValueEndableSource D Δ Γ Alpha
          (.mutBorrow β f (latestFuture p ts)) := by
        simpa only [Value.toBC] using hs
      exact hs'.deadBorrow hinv.wellFormed.declsWf
        (by simpa only [Value.toBC] using (hw.weak hDw).toBCWF)
        (by simpa only [Value.toBC] using (hw.weak hDw).toBC_closed) (by rw [BC.LftVar.toFree?_monadLift]; exact .leDead hd hw.2.1)
  | true =>
      have hs' : BCValueEndableSource D Δ Γ Alpha
          (.resBorrow (some α) (latestFuture p ts) β f) := by
        simpa only [Value.toBC] using hs
      exact hs'.deadBorrow hinv.wellFormed.declsWf
        (by simpa only [Value.toBC] using (hw.weak hDw).toBCWF)
        (by simpa only [Value.toBC] using (hw.weak hDw).toBC_closed) (by rw [BC.LftVar.toFree?_monadLift]; exact .leDead hd hw.2.1)

private theorem Env.ReorgInvariant.pending_cyclicResBorrow_return {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π : Path} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts))
    (hd : BC.LftDead (Γ.killSet Alpha) (some β₀)) :
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ (latestFuture p ts) f := by
  have hDw := hinv.wellFormed.declsWf
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf
  have he := hinv.endableEvidence_of_deadReal hhid hr hd (fun hf => hf.1) (fun h => h)
  have hs := he.toSource hinv.wellFormed.declsWf hw (hinv.allValid.read hr)
  have hs' : BCValueEndableSource D Δ Γ Alpha
      (.mutBorrow β f (latestFuture p ts)) := by
    simpa only [Value.toBC] using hs
  exact hs'.deadBorrow hinv.wellFormed.declsWf
    (by simpa only [Value.toBC] using (hw.weak hDw).toBCWF)
    (by simpa only [Value.toBC] using (hw.weak hDw).toBC_closed) (by rw [BC.LftVar.toFree?_monadLift]; exact .leDead hd hw.1)

/-- **A pending mutable borrow's retained value has its loan's future type.**

    Two halves, both already at `Γ.kill Α` so no context transport is needed:

    * The reference's `endable` mutable-borrow clause
      (`doc/Proofs/llbca.typ`, Definition `endable`), mechanized by `Value.Endable`,
      includes `Γ.kill Α ⊢ α† → Γ.kill Α ⊢ v : τ_p`, alongside unconditional
      endability of `v`. A target-dead initial lifetime makes the current
      lifetime target-dead (`mutBorrow_current_pending`), so the give-back
      implication applies;
    * `Env.WellFormed.mlToMb` relates the loan to *that* borrow (unicity of
      mutable borrows) with `relatedMutb`, whose second component is
      `Γ.kill Α ⊢ τ_p ≤ τ_f`.

    Composing the two inside `HasType` gives `Γ.kill Α ⊢ v : τ_f`. No induction over
    the borrow graph is involved — that graph is cyclic. -/
private theorem Env.ReorgInvariant.pending_mutBorrow_hasFutureType {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v : Value}
    (hread : EnvRead Ω π
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hα₀ : ¬ BC.LftLive (Γ.killSet Alpha) α₀)
    {π_l : Path} {vis : Bool} {α_l : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hloan : EnvRead Ω π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs)) :
    HasType D Δ (Γ.killSet Alpha) ∅ v τ_f := by
  have hcur : π.pos < Ω.curFrame.bindings.length := by
    by_contra hout
    have hfrozen := Env.frozenLifetimes_of_envRead_not_curFrame
      hinv.outerFrozen hread hout
    exact hinv.frozenOrHidden_not_dead hhid (.mem hα₀) hfrozen.1
  have htarget :=
    hinv.envRead_endableTargetFact hhid hread hcur (fun h => hα₀ h)
      (Or.inl ⟨α₀, α, τ_p_0, τ_p, v, rfl⟩)
  have hpromise :
      HasType D Δ (Γ.killSet Alpha) ∅ v τ_p := by
    rcases htarget with
      ⟨α'₀, α', τ'_p_0, τ'_p, current', heq, htype⟩ |
      ⟨vis', α'₀, α', τ'_f, τs', heq, hsource⟩
    · injection heq
      subst_vars
      exact htype
        (hinv.mutBorrow_current_pending hread hα₀)
    · simp at heq
  obtain ⟨π'_b, α'₀, α', τ'_p_0, τ'_p, current',
      hborrow', hfixed, hrelated⟩ :=
    hinv.wellFormed.mlToMb hloan
  have hpath :=
    hinv.wellFormed.mbUnique hread hborrow'
  subst π'_b
  have hvalue := EnvRead.det hread hborrow'
  injection hvalue
  subst_vars
  exact hpromise.trans_ext hrelated

inductive Env.HardReady
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime) (Ω : Env) : Prop where
  | resBorrow : ∀ {π : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
      {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value},
      EnvRead Ω π (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f) →
      BC.LftDead (Γ.killSet Alpha) (some α₀) →
      (∀ {π_l : Path} {res vis : Bool} {α_l β_l : Option Lifetime}
        {p_l f_l : BC.Value} {ts_l : List BC.Value} {current : Value},
        EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l) →
        HasType D Δ (Γ.killSet Alpha) ∅ current p ∧
          Forgettable₀ D Δ (.ext (Γ.killSet Alpha)) ∅ true current) →
      (BC.LftDead (Γ.killSet Alpha) (some β₀) →
        BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ (latestFuture p ts) f) →
      HardReady D Δ Γ Alpha Ω
  | cyclicResBorrow : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value},
      EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) →
      BC.LftDead (Γ.killSet Alpha) (some β₀) →
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ (latestFuture p ts) f →
      HardReady D Δ Γ Alpha Ω
  | shrBorrow : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {τ : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ) →
      (¬ BC.LftLive (Γ.killSet Alpha) α₀) →
      HardReady D Δ Γ Alpha Ω
  | virtualMutLoan : ∀ {π : Path} {α₀ α : Lifetime}
      {v : Value} {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs) →
      (¬ BC.LftLive (Γ.killSet Alpha) α₀) →
      v.NoHardPendingIn (Γ.killSet Alpha) →
      HardReady D Δ Γ Alpha Ω
  | mutBorrow : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Value} {v : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) →
      (¬ BC.LftLive (Γ.killSet Alpha) α₀) →
      (∀ {π_l : Path} {vis : Bool} {α_l : Lifetime}
        {τ_f : BC.Value} {τs : List BC.Value},
        EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
        HasType D Δ (Γ.killSet Alpha) ∅ v τ_f) →
      HardReady D Δ Γ Alpha Ω
  /-- A hard cyclic mutable loan has a nonempty target-dead current lifetime. It
      stores no value and has no initial lifetime, so `ReorgEnd-CyclicMutableLoan`
      ends it in a single simple step. -/
  | cyclicMutLoan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      (¬ BC.LftLiveOpt (Γ.killSet Alpha) α) →
      HardReady D Δ Γ Alpha Ω

private theorem Env.ReorgInvariant.ready_resBorrow {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω π (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f))
    (hd : BC.LftDead (Γ.killSet Alpha) (some α₀)) : Env.HardReady D Δ Γ Alpha Ω := by
  refine .resBorrow hr hd ?_ (hinv.pending_resBorrow_return hhid hr)
  intro π_l res vis α_l β_l p_l f_l ts_l current hloan
  obtain ⟨π_l', res', vis', α_l', β_l', p_l', f_l', ts_l', current', hloan', hp, hf⟩ :=
    hinv.wellFormed.rbToRl hr
  have hpath := hinv.wellFormed.loanUnique hloan hloan' rfl rfl
  subst π_l'
  cases hloan.det hloan'
  obtain ⟨ht, hf⟩ := hinv.pending_resLoan_current hhid hloan hd
  exact ⟨ht.trans_ext hp, hf⟩

private theorem Env.ReorgInvariant.ready_cyclicResBorrow {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π : Path} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts))
    (hd : BC.LftDead (Γ.killSet Alpha) (some β₀)) : Env.HardReady D Δ Γ Alpha Ω :=
  .cyclicResBorrow hr hd (hinv.pending_cyclicResBorrow_return hhid hr hd)

private theorem Env.ReorgInvariant.ready_of_hardMutBorrowSet {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hne : (Ω.hardMutBorrowSetFor (Γ.killSet Alpha)).Nonempty) :
    Env.HardReady D Δ Γ Alpha Ω := by
  /- **No scheduling.**  Recursive ADTs make the borrow graph cyclic, so there
     is no acyclicity to search a leaf in. Any element of the nonempty set is
     taken instead: `Env.ReorgInvariant.end_mutBorrow` does not demand that the
     retained value be free of hard obligations, so *every* hard mutable borrow
     is ready, and progress comes from the finite runtime `Env.hardCountIn`
     alone. -/
  obtain ⟨ℓ, hℓ⟩ := hne
  obtain ⟨π, α₀, α, τ_p_0, τ_p, v, hborrow, hα₀⟩ :=
    Env.mem_hardMutBorrowSetFor.mp hℓ
  exact .mutBorrow hborrow hα₀ (fun hloan =>
    hinv.pending_mutBorrow_hasFutureType hhid hborrow hα₀ hloan)

private theorem Env.ReorgInvariant.exists_hardReady {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hpos : 0 < Ω.hardCountIn (Γ.killSet Alpha)) :
    Env.HardReady D Δ Γ Alpha Ω := by
  by_cases hne : (Ω.hardMutBorrowSetFor (Γ.killSet Alpha)).Nonempty
  · exact hinv.ready_of_hardMutBorrowSet hhid hne
  · obtain ⟨π, r, hread, hhead, hinner⟩ :=
      Env.hardCount_pos_ready_read hpos
    cases hhead with
    | resBorrow hr hpending =>
        subst hr
        have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
        refine hinv.ready_resBorrow hhid hread (.mem ?_)
        intro hl
        exact hpending ⟨hl, hw.1.live hl, hw.2.2.1.live hl⟩
    | resLoan hr hpending =>
        subst hr
        have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
        obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hborrow, hp, hf⟩ :=
          hinv.wellFormed.rlToRb hread
        refine hinv.ready_resBorrow hhid hborrow (.mem ?_)
        intro hl
        have hβ₀ := hw.2.2.1.live hl
        obtain ⟨β, he, hβ⟩ := hw.2.1.live_right _ rfl hβ₀
        refine hpending ⟨hl, hβ₀, ?_⟩
        rw [he]
        exact hβ
    | cyclicResBorrow hr hpending =>
        subst hr
        exact hinv.ready_cyclicResBorrow hhid hread (.mem hpending)
    | cyclicResLoan hr hpending =>
        subst hr
        have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
        obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hborrow, ht, hf⟩ :=
          hinv.wellFormed.crlToCrb hread
        refine hinv.ready_cyclicResBorrow hhid hborrow (.mem ?_)
        intro hl
        exact hpending ⟨hl, hw.1.live hl⟩
    | @mutLoanFixed vis' ℓ' α'₀ α' τ'_f τs' hr hfixed =>
        subst hr
        obtain ⟨π_b, β, τ_p_0, τ_p, v, hborrow, hdisj, hα₀⟩ :=
          hinv.pending_mutLoan_borrow hread (Or.inl hfixed)
        exact (hne ⟨ℓ', Env.mem_hardMutBorrowSetFor.mpr
          ⟨π_b, α'₀, β, τ_p_0, τ_p, v, hborrow, hα₀⟩⟩).elim
    | @mutLoanCurrent vis' ℓ' α'₀ α' τ'_f τs' hr hcurrent =>
        subst hr
        obtain ⟨π_b, β, τ_p_0, τ_p, v, hborrow, hdisj, hα₀⟩ :=
          hinv.pending_mutLoan_borrow hread (Or.inr hcurrent)
        exact (hne ⟨ℓ', Env.mem_hardMutBorrowSetFor.mpr
          ⟨π_b, α'₀, β, τ_p_0, τ_p, v, hborrow, hα₀⟩⟩).elim
    | @mutBorrow ℓ' α'₀ α' τ'_p_0 τ'_p v' hr hfixed =>
        subst hr
        exact (hne ⟨ℓ', Env.mem_hardMutBorrowSetFor.mpr
          ⟨π, α'₀, α', τ'_p_0, τ'_p, v', hread, hfixed⟩⟩).elim
    | @virtualMutLoanFixed α'₀ α' v' τ'_f τs' hr hfixed =>
        subst hr
        exact .virtualMutLoan hread hfixed hinner
    | @virtualMutLoanCurrent α'₀ α' v' τ'_f τs' hr hcurrent =>
        subst hr
        have hfixed : ¬ BC.LftLive (Γ.killSet Alpha) α'₀ := by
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

private theorem Env.HardReady.perform_checked {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hready : Env.HardReady D Δ Γ Alpha Ω)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha)) :
    ∃ Ω',
      ReorgEnd.Checked D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) ∧
      Ω'.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) ∧
      BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r := by
  cases hready with
  | @resBorrow π_b res_b ℓ α₀ α_b β₀ β_b p_b f_b_0 f_b ts_b hborrow hdead htyped hreturn =>
      obtain ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, current, hloan, hpromise, hfuture⟩ :=
        hinv.wellFormed.rbToRl hborrow
      obtain ⟨hcurrent, hforgetCurrent⟩ := htyped hloan
      rcases hloan.resBorrow_disjoint_or_inside hborrow with hdisj | ⟨P, hπ, hinner⟩
      · by_cases hpaired : ∃ (k : LoanId) (a₀ : Lifetime) (a_l : Option Lifetime)
            (p_i : BC.Value) (child : Value) (b₀ b_l : Lifetime)
            (f_i : BC.Value) (ts_i : List BC.Value)
            (π_i : Path) (res_b_i : Bool) (a_b : Lifetime) (b_b : Option Lifetime)
            (p_ib f_ib_0 f_ib : BC.Value) (ts_ib : List BC.Value),
            current = .resLoan false k a₀ a_l p_i child true b₀ b_l f_i ts_i ∧
            EnvRead Ω π_i (.resBorrow res_b_i k a₀ a_b p_ib ts_ib b₀ b_b f_ib_0 f_ib) ∧
            BC.LftDead (Γ.killSet Alpha) (some a₀) ∧
            child.NoHardPendingIn (Γ.killSet Alpha) ∧
            BC.LftLive (Γ.killSet Alpha) b₀ ∧ BC.LftLive (Γ.killSet Alpha) b_l ∧
            π_l.pos ≠ π_b.pos ∧ π_i.pos ≠ π_l.pos ∧ π_i.pos ≠ π_b.pos
        case pos =>
          obtain ⟨k, a₀, a_l, p_i, child, b₀, b_l, f_i, ts_i,
            π_i, res_b_i, a_b, b_b, p_ib, f_ib_0, f_ib, ts_ib, he, hinnerBorrow,
            hinnerDead, hnh, hb₀, hb_l, houterPos, hinnerLoanPos, hinnerBorrowPos⟩ := hpaired
          subst current
          have hinnerLoan := hloan.append (.resLoan rfl rfl (.base rfl rfl))
          obtain ⟨π_i', res_b_i', a_b', b_b', p_ib', f_ib_0', f_ib', ts_ib', hpartner, hp_i, hf_i⟩ :=
            hinv.wellFormed.rlToRb hinnerLoan
          have hpath := hinv.wellFormed.borrowUnique hinnerBorrow hpartner rfl rfl
          subst π_i'
          cases hinnerBorrow.det hpartner
          exact hinv.resBorrow_activate_paired_checked hhid hnosb hloan hborrow hinnerBorrow
            hdead hinnerDead hcurrent hfuture hp_i hf_i hnh hb₀ hb_l
            houterPos hinnerLoanPos hinnerBorrowPos
        case neg =>
          obtain ⟨Ω₁, Ω₂, returned, hseq, hto, hw, hl, hlinks, hretained, hwLoan, hwBorrow, hstep,
              hstrict, htarget⟩ :=
            hinv.resBorrow_activation_step hhid hloan hborrow hdead hdisj hcurrent
          have hnosb₂ : Ω₂.NoHardShrBorrow (Γ.killSet Alpha) :=
            Env.resBorrow_activation_noHardShr hloan hlinks hwLoan hwBorrow hnosb
          have hlocal := hinv.resBorrow_activation_local hhid hloan hborrow hdead hdisj hw hto hl
            hwLoan hwBorrow hseq.hiddenAdtM_eq hretained
          refine ⟨Ω₂, ReorgEnd.Checked.single hinv.wellFormed hinv.cyclicResPairsUnderVar hstep,
            ?_, hnosb₂, hstrict, htarget⟩
          have hlLoan := hinv.allValid.read hloan
          have hlBorrow := hinv.allValid.read hborrow
          have hwCurrent := (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf).2.2.2.1
          have hlCurrentBC : current.toBC.AllValidLifetimes Γ :=
            toBC_allLive (hwCurrent.weak hinv.wellFormed.declsWf) hlLoan.2.2.2.2.1 rfl
          have hl₁ := hwLoan.allValid hinv.allValid hloan (Value.resLoan_activated_lifetimes hlLoan hlCurrentBC)
          have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
          have hl₂ := hwBorrow.allValid hl₁ hb₁ (Value.resBorrow_activated_lifetimes hlBorrow hl)
          have hcurL : π_l.pos < Ω.curFrame.bindings.length := by
            by_contra hout
            have hf := Env.frozenLifetimes_of_envRead_not_curFrame hinv.outerFrozen hloan hout
            exact hinv.frozenOrHidden_not_dead hhid hdead hf.1
          have hcurB : π_b.pos < Ω.curFrame.bindings.length := by
            by_contra hout
            have hf := Env.frozenLifetimes_of_envRead_not_curFrame hinv.outerFrozen hborrow hout
            exact hinv.frozenOrHidden_not_dead hhid hdead hf.1
          have hf₁ := hinv.outerFrozen.envWrite_of_lt hwLoan hcurL
          have hf₂ := hf₁.envWrite_of_lt hwBorrow (by rw [hwLoan.curFrame_bindings_length]; exact hcurB)
          suffices hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω₂ true by
            exact
              { group := hinv.group
                endable := hlocal.endable
                allValid := hl₂
                outerFrozen := hf₂
                bcEnd := ⟨Ω₂.toBC, rfl, htarget⟩
                wellFormed := hwf
                anonDroppable := hlocal.anonDroppable
                cyclicPairsSameFrame := hinv.cyclicPairsSameFrame.envWrite₂
                  hinv.wellFormed hwf hwLoan hwBorrow (.inl ⟨hcurL, hcurB⟩)
                cyclicResPairsUnderVar := Env.CyclicResPairsUnderVar.transfer_two_writes
                  hinv.cyclicResPairsUnderVar hinv.wellFormed hwf hloan hwLoan hb₁ hwBorrow
                  (hinv.wellFormed.envRead_no_var_of_not_frozen hloan
                    (fun hf => hdead.not_live (LftCtx.hiddenAsFrozen_live hf.1)))
                  (hinv.wellFormed.envRead_no_var_of_not_frozen hborrow
                    (fun hf => hdead.not_live (LftCtx.hiddenAsFrozen_live hf.1)))
                  (by simp only [Value.activationMutLoan, Value.reservedFutureView,
                        apply_ite Call.varPayloads, Call.varPayloads, ite_self])
                  (by simp only [Call.varPayloads])
                  (by simpa only [apply_ite Call.varPayloads, Call.varPayloads, ite_self]
                        using Call.sequence_varPayloads hseq)
                borrowDepAcyclic := hstep.borrowDepAcyclic hinv.borrowDepAcyclic
                hiddenInv := (by
                  have hrestCov : Env.CyclicSetsCoveredAt (Γ.killSet Alpha) Ω₂ ∧
                      Ω₂.TransportHiddenFree := by
                    -- TODO(exadt-w3): after activating a disjoint reserved pair (two writes), as in
                    -- `Env.ReorgInvariant.resBorrow_activate_from_sequence_checked`: (1) the
                    -- cyclic-set coverage and (2) the transport hidden-freeness of the moved,
                    -- subtyped current value (interior: `Env.HeadReadsBackFree` given the BC side
                    -- `Value.HeadReadsBackFree … returned … current`), of the new mutable pair (from
                    -- clauses 4 and 7 of `Env.TransportHiddenFree`), and of the pairs whose content
                    -- encloses `π_b ++ [deref]` (they gain `hidden_adt(current)`; no invariant
                    -- makes their views / content image avoid it).
                    exact sorry
                  have hrest : returned.retained.toFinset ⊆ current.hiddenOf.toFinset ∧
                      Env.CyclicSetsCoveredAt (Γ.killSet Alpha) Ω₂ ∧
                      Ω₂.TransportHiddenFree := by
                    refine ⟨?_, hrestCov⟩
                    rw [hretained]
                    exact Multiset.toFinset_subset.mpr
                      (Multiset.subset_of_le (Multiset.le_add_left _ _))
                  obtain ⟨hsub, hdistinct⟩ := hinv.hiddenInv.resBorrow_activation_hidden hloan
                    hborrow hdisj hseq.hiddenAdtM_eq hrest.1 hwLoan hwBorrow
                  exact ⟨hsub, hdistinct, hrest.2.1, hrest.2.2⟩) }
          have hlocal₁ := hinv.resBorrow_activation_loan_local hhid hloan hdead hwLoan
          have hcontents : Ω₂.CyclicContents D Δ (Γ.killSet Alpha) := by
            -- TODO(exadt-w3): the content conjuncts of `Env.WellFormed` (P-SHV) after activating a
            -- reserved pair (two writes, at the loan and at the borrow): a retained value (of a cyclic
            -- mutable borrow / cyclic reserved loan) containing either endpoint is rewritten, and its
            -- typing at the loan's base future type / borrow's promised type needs a typing transport
            -- along the activation writes (`HasType.write_congr`, keeping the hidden lifetimes).
            sorry
          exact Env.activateReserved_wellFormed hinv.wellFormed hloan hborrow hdisj hlinks
            hwLoan hwBorrow hlocal₁.bindingsWf hlocal.bindingsWf
            hdead hcurrent hfuture hseq hw hto hnosb hcontents
      · obtain ⟨Ω', cut, hwrite, hlocal, hto, houterWrite, hstep, hstrict, htarget⟩ :=
          hinv.resBorrow_cyclic_step hhid hloan hinner hdead
        have hnosb' : Ω'.NoHardShrBorrow (Γ.killSet Alpha) :=
          Env.resBorrow_cyclic_noHardShr hloan hwrite houterWrite hnosb
        have hforgetCut : Forgettable₀ D Δ (.ext (Γ.killSet Alpha)) ∅ true cut :=
          hlocal.forgettable ForgetSide.tied (.root _ _) le_rfl
            (Value.hiddenSub_child (hinv.read_hiddenOf_live hhid hloan) (e := .loan) rfl)
            hforgetCurrent
        have hlLoan := hinv.allValid.read hloan
        have hlBorrow := hinv.allValid.read hborrow
        have hlCut : cut.AllValidLifetimes Γ :=
          hlLoan.2.2.2.2.1.write hwrite (Value.resBorrow_cyclic_lifetimes hlBorrow)
        have hadtCut : cut.hiddenAdt ⊆ current.hiddenAdt := fun x hx => by
          rcases Finset.mem_union.mp (Write.hiddenAdt_subset_union hwrite hinner hx) with h | h
          · exact h
          · cases res_b with
            | false => simp [Value.hiddenAdt] at h
            | true => simp [Value.hiddenAdt] at h
        have hlocal' := hinv.resBorrow_cyclic_local hhid hloan hdead hlocal.wellFormed hto
          hforgetCut hlCut hadtCut houterWrite
          (hwrite.hiddenGrows hinner
            (.of_noHidden (by simp only [Value.hiddenAdt]) (by simp only [Value.retained])))
          (by
            have hadd := hwrite.hiddenAdtM_add hinner
            refine Multiset.le_iff_count.mpr fun x => ?_
            have h1 := congrArg (Multiset.count x) hadd
            cases res_b with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenAdtM, Multiset.count_add,
                  Multiset.count_zero] at h1
                omega
            | true =>
                simp only [↓reduceIte, Value.hiddenAdtM, Multiset.count_add,
                  Multiset.count_zero] at h1
                omega)
          (fun hf => Forgettable.resLoan_cyclicActivation
            (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf).2.1 hf)
        refine ⟨Ω', ReorgEnd.Checked.single hinv.wellFormed hinv.cyclicResPairsUnderVar hstep,
          ?_, hnosb', hstrict, htarget⟩
        have hlCutBC : cut.toBC.AllValidLifetimes Γ :=
          toBC_allLive (hlocal.wellFormed.weak hinv.wellFormed.declsWf) hlCut rfl
        have hlOut := houterWrite.allValid hinv.allValid hloan
          (Value.resLoan_cyclic_lifetimes hlLoan hlCut hlCutBC)
        have hcur : π_l.pos < Ω.curFrame.bindings.length := by
          by_contra hout
          have hf := Env.frozenLifetimes_of_envRead_not_curFrame hinv.outerFrozen hloan hout
          exact hinv.frozenOrHidden_not_dead hhid hdead hf.1
        suffices hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω' true by
          exact
            { group := hinv.group
              endable := hlocal'.endable
              allValid := hlOut
              outerFrozen := hinv.outerFrozen.envWrite_of_lt houterWrite hcur
              bcEnd := ⟨Ω'.toBC, rfl, htarget⟩
              wellFormed := hwf
              anonDroppable := hlocal'.anonDroppable
              cyclicPairsSameFrame := hinv.cyclicPairsSameFrame.envWrite hinv.wellFormed hwf houterWrite
              cyclicResPairsUnderVar := Env.CyclicResPairsUnderVar.envWrite_no_var
                hinv.cyclicResPairsUnderVar hinv.wellFormed hwf hloan houterWrite
                (hinv.wellFormed.envRead_no_var_of_not_frozen hloan
                  (fun hf => hdead.not_live (LftCtx.hiddenAsFrozen_live hf.1)))
                (by
                  have he := hwrite.varPayloads_eq_of_no_var hinner
                    (hinv.wellFormed.read_no_var_of_not_frozen
                      (hloan.append (.resLoan rfl rfl (.base rfl rfl))) hinner
                      (fun hf => hdead.not_live (LftCtx.hiddenAsFrozen_live hf.1)))
                    (by simp only [apply_ite Call.varPayloads, Call.varPayloads, ite_self])
                  simpa only [Value.activationCyclicResLoan, Value.reservedFutureView,
                    apply_ite Call.varPayloads, Call.varPayloads, ite_self] using he)
              borrowDepAcyclic := hstep.borrowDepAcyclic hinv.borrowDepAcyclic
              hiddenInv := (by
                have hcutM : cut.hiddenAdtM = current.hiddenAdtM := by
                  have h := Write.hiddenAdtM_add hwrite hinner
                  cases res_b with
                  | false =>
                      simpa only [Bool.false_eq_true, ↓reduceIte, Value.hiddenAdtM,
                        add_zero] using h
                  | true => simpa only [↓reduceIte, Value.hiddenAdtM, add_zero] using h
                have hcutSub : cut.hiddenOf.toFinset ⊆ current.hiddenOf.toFinset := by
                  intro x hx
                  rcases hwrite.mem_hiddenOf hinner (Multiset.mem_toFinset.mp hx) with h | h
                  case inl => exact Multiset.mem_toFinset.mpr h
                  case inr =>
                    cases res_b with
                    | false =>
                        simp [Value.hiddenOf, Value.hiddenAdt, Value.retained] at h
                    | true =>
                        simp [Value.hiddenOf, Value.hiddenAdt, Value.retained] at h
                have hA : (Value.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut).hiddenOf =
                    cut.hiddenOf ∧
                    (Value.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut).hiddenAdtM =
                    cut.hiddenAdtM := by
                  unfold Value.activationCyclicResLoan Value.reservedFutureView
                  split
                  case isTrue =>
                    simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained,
                      Value.hiddenAdtM, and_self]
                  case isFalse =>
                    simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained,
                      Value.hiddenAdtM, and_self]
                have hnew : (if res then
                      Value.activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
                        (.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut)
                        current.hiddenOf.toList
                    else .activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut).hiddenOf.toFinset ⊆
                      current.hiddenOf.toFinset ∧
                    (if res then
                      Value.activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
                        (.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut)
                        current.hiddenOf.toList
                    else .activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut).hiddenAdtM =
                      current.hiddenAdtM := by
                  cases res with
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [hA.1, hA.2]
                      exact ⟨hcutSub, hcutM⟩
                  | true =>
                      simp only [↓reduceIte]
                      constructor
                      case left =>
                        intro x hx
                        have hx' : x ∈ (Value.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l
                            cut).hiddenAdt.val +
                            ((Value.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l cut).retained +
                              ↑current.hiddenOf.toList) := by
                          simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using
                            Multiset.mem_toFinset.mp hx
                        rw [← add_assoc] at hx'
                        rcases Multiset.mem_add.mp hx' with h | h
                        case inl =>
                          have h' : x ∈ (Value.activationCyclicResLoan vis ℓ ∅ β₀ β_l f_l ts_l
                              cut).hiddenOf := h
                          rw [hA.1] at h'
                          exact hcutSub (Multiset.mem_toFinset.mpr h')
                        case inr =>
                          rw [Multiset.coe_toList] at h
                          exact Multiset.mem_toFinset.mpr h
                      case right =>
                        simp only [Value.hiddenAdtM]
                        rw [hA.2, hcutM]
                have hcurSub : current.hiddenOf.toFinset ⊆ Γ.hidden := by
                  have h := hloan.hiddenOf_subset.trans hinv.hiddenInv.hiddenSub
                  simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using h
                have hadtCutEq : cut.hiddenAdt = current.hiddenAdt := Finset.ext fun x => by
                  rw [← Value.mem_hiddenAdtM, ← Value.mem_hiddenAdtM, hcutM]
                have hrest : Env.CyclicSetsCoveredAt (Γ.killSet Alpha) Ω' ∧
                    Ω'.TransportHiddenFree :=
                  Env.cyclicCut_coveredAndTransportFree hinv.hiddenInv.cyclicCover
                    hinv.hiddenInv.transportFree hinv.wellFormed.loanUnique
                    hinv.wellFormed.borrowUnique hloan hinner hdead hwrite hto hadtCutEq
                    houterWrite
                exact ⟨houterWrite.hiddenOf_toFinset_subset hloan hinv.hiddenInv.hiddenSub
                    (hnew.1.trans hcurSub),
                  houterWrite.hiddenListsDistinct hloan hinv.hiddenInv.hiddenDistinct
                    (by rw [hnew.2]; simp only [Value.hiddenAdtM, le_refl]),
                  hrest.1, hrest.2⟩) }
        exact Env.activateCyclic_wellFormed hinv.wellFormed hloan hinner hwrite hto houterWrite
          hlocal.wellFormed hlocal'.bindingsWf hdead hcurrent hfuture hforgetCurrent hnosb
  | @cyclicResBorrow π_b ℓ Α_c β₀ β_b f_b_0 f_b p ts_b hborrow hdead hreturn =>
      obtain ⟨π_l, vis, β_l, f_l, ts_l, current, hloan, -, hfuture⟩ :=
        hinv.wellFormed.crbToCrl hborrow
      have hcurrent := hinv.wellFormed.crlContent_hasType hloan hborrow
      rcases hloan.cyclicResBorrow_disjoint_or_inside hborrow with hdisj | hinside
      · exact hinv.end_cyclicResBorrow_disjoint_checked hhid hnosb hloan hborrow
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
            hwF, hlF, hlinksP, hlinksF, hmass, hcutMass, hretF⟩ :=
          hinv.prepare_cyclicResBorrow_return hhid hloan hinner hcurrent hfuture hdead hreturn
        obtain ⟨Ω', β'_l, hβ, houterWrite, hstep, hstrict, htarget⟩ :=
          hinv.cyclicResBorrow_return_step hloan hinner hdead hwrite hseqP hseqF htoF
            (lt_of_le_of_lt hmass hcutMass)
        have hnosb' : Ω'.NoHardShrBorrow (Γ.killSet Alpha) :=
          Env.cyclicResBorrow_return_noHardShrBorrow hloan hwrite hlinksP hlinksF houterWrite hnosb
        refine ⟨Ω', ReorgEnd.Checked.single hinv.wellFormed hinv.cyclicResPairsUnderVar hstep,
          ?_, hnosb', hstrict, htarget⟩
        have hgrowF : Value.HiddenGrows current v_f :=
          ((Write.hiddenGrows hwrite hinner
            (.of_noHidden (by simp only [Value.hiddenAdt]) (by simp only [Value.retained]))).trans
            (subtypedValSequence.hiddenGrows hseqP)).trans
            (subtypedValSequence.hiddenGrows hseqF)
        have hcutM : cut.hiddenAdtM = current.hiddenAdtM := by
          simpa only [Value.hiddenAdtM, add_zero] using Write.hiddenAdtM_add hwrite hinner
        have hlocal := hinv.preserve_cyclicResBorrow_return_local hhid hloan hdead hβ htoF hwF hlF
          houterWrite hgrowF ((hseqF.hiddenAdtM_eq.trans hseqP.hiddenAdtM_eq).trans hcutM) hretF
        have hlLoan := hinv.allValid.read hloan
        have hβValid : BC.LftLiveOpt Γ β'_l := by
          rw [hβ]
          split
          · trivial
          · exact hlLoan.2.1
        have hlNew : (if vis then Value.fakeMutLoan β'_l v_f else v_f).AllValidLifetimes Γ := by
          cases vis with
          | false => exact hlF
          | true => exact ⟨hβValid, hlF⟩
        have hcurFrame : π_l.pos < Ω.curFrame.bindings.length := by
          by_contra hout
          have hf := Env.frozenLifetimes_of_envRead_not_curFrame hinv.outerFrozen hloan hout
          exact hinv.frozenOrHidden_not_dead hhid hdead hf.1
        suffices hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω' true by
          exact
            { group := hinv.group
              endable := hlocal.endable
              allValid := houterWrite.allValid hinv.allValid hloan hlNew
              outerFrozen := hinv.outerFrozen.envWrite_of_lt houterWrite hcurFrame
              bcEnd := ⟨Ω'.toBC, rfl, htarget⟩
              wellFormed := hwf
              anonDroppable := hlocal.anonDroppable
              cyclicPairsSameFrame := hinv.cyclicPairsSameFrame.envWrite hinv.wellFormed hwf houterWrite
              cyclicResPairsUnderVar := Env.CyclicResPairsUnderVar.envWrite_no_var
                hinv.cyclicResPairsUnderVar hinv.wellFormed hwf hloan houterWrite
                (hinv.wellFormed.envRead_no_var_of_not_frozen hloan
                  (fun hf => hdead.not_live (LftCtx.hiddenAsFrozen_live hf.1)))
                (by
                  have he := hwrite.varPayloads_eq_of_no_var hinner
                    (hinv.wellFormed.read_no_var_of_not_frozen
                      (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl))) hinner
                      (fun hf => hdead.not_live (LftCtx.hiddenAsFrozen_live hf.1)))
                    (by simp only [Call.varPayloads])
                  have hs := (Call.sequence_varPayloads hseqF).trans
                    ((Call.sequence_varPayloads hseqP).trans he)
                  cases vis with
                  | false | true =>
                      simpa only [Bool.false_eq_true, ↓reduceIte, Call.varPayloads] using hs)
              borrowDepAcyclic := hstep.borrowDepAcyclic hinv.borrowDepAcyclic
              hiddenInv := (by
                have hfBack : Value.HeadReadsBackFree (Γ.killSet Alpha) Γ.hidden
                    (Ω.alphaAt (Γ.killSet Alpha) π_l) v_f Α_c current := by
                  -- TODO(exadt-w3): after returning a nested cyclic reservation (the loan's current
                  -- value, cut at the borrow and subtyped twice, replaces the loan): the BC side of
                  -- the two subtyping sequences, in `toBC(Γ)`: `v_f` reads back to `current` (the
                  -- cut only replaces the borrow by a headless dead borrow) with the stored views of
                  -- its pairs extended only by views free of `Γ.hidden`, content images gaining only
                  -- non-hidden lifetimes, and anchor indices covered from the stored `Α_c` to the
                  -- loan's place (`Value.HeadReadsBackFree`). Needs the transport to conclude it for
                  -- target types valid in `toBC(Γ)`, the targets `p :: ts_b` and `f_l :: ts_l` valid
                  -- in `toBC(Γ)` (stored views; no invariant records it), and, at a
                  -- Subtype-SharedLoan visible → hidden flip, a cover live in `toBC(Γ)` (WF gives a
                  -- live one, not a non-hidden one; see `end_virtualMutLoan_dead_checked`).
                  exact sorry
                have hrest : v_f.retained.toFinset ⊆ current.hiddenOf.toFinset ∧
                    Value.HeadReadsBackFree (Γ.killSet Alpha) Γ.hidden
                      (Ω.alphaAt (Γ.killSet Alpha) π_l) v_f Α_c current := by
                  refine ⟨?_, hfBack⟩
                  rw [hretF]
                  exact Multiset.toFinset_subset.mpr
                    (Multiset.subset_of_le (Multiset.le_add_left _ _))
                have hfM : v_f.hiddenAdtM = current.hiddenAdtM :=
                  (hseqF.hiddenAdtM_eq.trans hseqP.hiddenAdtM_eq).trans hcutM
                have hnew : (if vis then Value.fakeMutLoan β'_l v_f else v_f).hiddenOf =
                    v_f.hiddenOf ∧
                    (if vis then Value.fakeMutLoan β'_l v_f else v_f).hiddenAdtM =
                    v_f.hiddenAdtM := by
                  cases vis with
                  | false => exact ⟨rfl, rfl⟩
                  | true =>
                      simp only [↓reduceIte, Value.hiddenOf, Value.hiddenAdt, Value.retained,
                        Value.hiddenAdtM, and_self]
                have hcurSub : current.hiddenOf.toFinset ⊆ Γ.hidden := by
                  have h := hloan.hiddenOf_subset.trans hinv.hiddenInv.hiddenSub
                  simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using h
                have hsub : Ω'.hiddenOf.toFinset ⊆ Γ.hidden := by
                  refine houterWrite.hiddenOf_toFinset_subset hloan hinv.hiddenInv.hiddenSub ?_
                  rw [hnew.1]
                  exact (Value.hiddenOf_toFinset_subset_of hfM.le hrest.1).trans hcurSub
                have hdistinct : Ω'.HiddenListsDistinct := by
                  refine houterWrite.hiddenListsDistinct hloan hinv.hiddenInv.hiddenDistinct ?_
                  rw [hnew.2, hfM]
                  simp only [Value.hiddenAdtM, le_refl]
                have hnewM : (if vis then Value.fakeMutLoan β'_l v_f else v_f).hiddenAdtM ≤
                    (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).hiddenAdtM := by
                  rw [hnew.2, hfM]
                  simp only [Value.hiddenAdtM, le_refl]
                have hV : Value.HeadReadsBackFree (Γ.killSet Alpha) Γ.hidden
                    (Ω.alphaAt (Γ.killSet Alpha) π_l) (if vis then Value.fakeMutLoan β'_l v_f else v_f)
                    (Ω.alphaAt (Γ.killSet Alpha) π_l)
                    (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current) := by
                  cases vis with
                  | false =>
                      exact Value.HeadReadsBackFree.wrapOld (e := .loan) rfl hrest.2
                  | true =>
                      refine Value.HeadReadsBackFree.wrapNew (e := .loan) rfl rfl ?_
                        (Value.HeadReadsBackFree.wrapOld (e := .loan) rfl hrest.2)
                      intro e₁ c₁ h
                      cases e₁ with
                      | loan => rfl
                      | deref | bot | var | cycle | field | ifThenElse =>
                          simp [Value.childAt] at h
                have hBC : ∀ x ∈ (if vis then Value.fakeMutLoan β'_l v_f else v_f).toBC.lifetimes,
                    x ∈ (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).toBC.lifetimes ∨
                      x ∉ Γ.hidden := by
                  intro x hx
                  left
                  cases vis with
                  | false => simpa [Value.toBC, htoF] using hx
                  | true =>
                      simp only [↓reduceIte, Value.toBC, htoF, BC.Value.lifetimes] at hx ⊢
                      rw [hβ] at hx
                      split at hx
                      · simp_all
                      · simp_all
                have hreadsBack : Env.HeadReadsBackFree (Γ.killSet Alpha) Γ.hidden Ω' Ω :=
                  houterWrite.headReadsBackFree hloan hV
                    (fun x hx => by
                      rw [← Value.mem_hiddenAdtM] at hx ⊢
                      exact Multiset.subset_of_le hnewM hx)
                    hBC
                exact ⟨hsub, hdistinct, hinv.hiddenInv.cyclicCover.of_headReadsBackFree hreadsBack,
                  hinv.hiddenInv.transportFree.of_headReadsBackFree hreadsBack
                    ((Env.hiddenAdt_subset_hiddenOf Ω').trans hsub)⟩) }
        have hlinks := hlinksP.compose hlinksF
        have hwBorrow := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
        have hβDead : BC.LftDead (Γ.killSet Alpha) β_b := .leDead hdead hwBorrow.1
        have hbackCut : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.deadMutBorrow none f_b_0 f_b p (latestFuture p ts_b) []).toBC
            (Value.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b).toBC := by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hβDead) (.refl rfl) (.refl rfl)
        have hbackRoot : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (if vis then Value.fakeMutLoan β'_l v_f else v_f).toBC
            (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).toBC := by
          have hle : BC.LftLe (Γ.killSet Alpha) β'_l (some β_l) := by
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
        have hcontents : Ω'.CyclicContents D Δ (Γ.killSet Alpha) := by
          -- TODO(exadt-w3): the content conjuncts of `Env.WellFormed` (P-SHV) after returning a
          -- cyclic reserved borrow (the cut of its loan's retained value is written back): a
          -- retained value containing the written place is rewritten, and its typing at the
          -- loan's base future type / borrow's promised type needs a typing transport along the
          -- write (`Value.RetainedTransform`-like, keeping the hidden lifetimes).
          sorry
        have hreserved := Env.returnReserved_reservedPairs hloan hinner hwrite hlinks houterWrite
          (hcontents := hcontents)
          hbackCut hbackRoot hinv.wellFormed
        have hcutShared : cut.SharedLoanUnique :=
          Env.returnReserved_cut_sharedLoanUnique hloan hwrite hinv.wellFormed
        have hreturnedShared : v_f.SharedLoanUnique :=
          hseqF.sharedLoanUnique (hseqP.sharedLoanUnique hcutShared)
        have htypeF : HasType D Δ (Γ.killSet Alpha) ∅ v_p f_l := by
          refine HasType.trans_ext (HasType.of_subtype ?_) hfuture
          rw [htoP]
          exact hreturn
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
        refine
          { declsWf := hinv.wellFormed.declsWf
            tyVarsWf := hinv.wellFormed.tyVarsWf
            bindingsWf := hlocal.bindingsWf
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
            mlToMb := Env.returnReserved_mlToMb hloan hinner hwrite hlinks houterWrite hinv.wellFormed
            mbToMl := Env.returnReserved_mbToMl hloan hinner hwrite hlinks houterWrite hinv.wellFormed
            cmlToCmb := Env.returnReserved_cmlToCmb hloan hinner hwrite hlinks houterWrite
              hbackCut hbackRoot hinv.wellFormed hlocal.bindingsWf
            cmbToCml := Env.returnReserved_cmbToCml hloan hinner hwrite hlinks houterWrite
              hbackCut hbackRoot hinv.wellFormed hlocal.bindingsWf
            rlToRb := hreserved.rlToRb
            rbToRl := hreserved.rbToRl
            crlToCrb := hreserved.crlToCrb
            crbToCrl := hreserved.crbToCrl
            cmbContent := hcontents.1
            crlContent := hcontents.2
            loanUnique := Env.returnReserved_loanUnique hloan hwrite hlinks houterWrite
              hinv.wellFormed hreturnedShared
            borrowUnique := Env.returnReserved_borrowUnique hloan hwrite hlinks houterWrite hinv.wellFormed
            sbToSl := Env.returnReserved_sbToSl hinv.wellFormed hloan hinner hwrite hcut.wellFormed
              hseqP hseqF htypeF htoF hwF hdead houterWrite hlocal.bindingsWf hnosb
              (Env.returnReserved_loanUnique hloan hwrite hlinks houterWrite
                hinv.wellFormed hreturnedShared) }
  | shrBorrow hread hα₀ =>
      exact (hα₀ (hnosb hread)).elim
  | virtualMutLoan hread hα₀ hhard =>
      obtain ⟨Ω', v, α, hsteps, hread',
          hvalid, hnone, hlt, htarget, hinv', hnosb'⟩ :=
        hinv.end_virtualMutLoan_dead_checked hhid hread (.mem hα₀) hhard hnosb
      exact ⟨Ω', hsteps, hinv', hnosb', hlt, htarget⟩
  | mutBorrow hread hα₀ hfuture =>
      rcases hinv.end_mutBorrow_dead_checked hhid hread (.mem hα₀) hfuture hnosb with
        ⟨π_l, Ω', v, α, τ_p_0, τ_p, τ_c_0, τ_c, _,
          hsteps, hborrow, hloan, hvalid, hlt,
          htarget, hinv', hnosb'⟩ |
        ⟨Ω', ℓ, τ_p_0, τ_p, τ_c_0, τ_c, v_c,
          hsteps, hborrow, hvalid, hlt, htarget, hinv', hnosb'⟩
      · exact ⟨Ω', hsteps, hinv', hnosb', hlt, htarget⟩
      · exact ⟨Ω', hsteps, hinv', hnosb', hlt, htarget⟩
  | @cyclicMutLoan π vis ℓ Α_c α τ_f τs hread hmem =>
      /- ReorgEnd-CyclicMutableLoan: a single `DirectSimpleEnd` step drops the
         loan's current lifetime to `∅`. -/
      have hdead : BC.LftDead (Γ.killSet Alpha) α := by
        cases α with
        | none => exact (hmem trivial).elim
        | some a => exact .mem hmem
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists (new := .cyclicMutLoan vis ℓ Α_c none τ_f τs)
      have hstep : DirectSimpleEnd (Γ.killSet Alpha) Ω Ω' :=
        .cyclicMutLoan hread hmem hdead hwrite
      obtain ⟨hinv', hnosb'⟩ := hinv.preserve_simple hhid hnosb hstep
      obtain ⟨Ω_r, hto, hend⟩ := hinv.bcEnd
      rw [← hto] at hend
      refine ⟨Ω', ReorgEnd.Checked.single hinv.wellFormed hinv.cyclicResPairsUnderVar hstep.toDirect,
        hinv', hnosb', ?_,
        hstep.endTarget hend⟩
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
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hready : Env.HardReady D Δ Γ Alpha Ω)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha)) :
    ∃ Ω',
      ReorgEnd D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) ∧
      Ω'.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) ∧
      BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r := by
  obtain ⟨Ω', hs, hi, hn, hm, ht⟩ := hready.perform_checked hinv hhid hnosb
  exact ⟨Ω', hs.toReorgEnd, hi, hn, hm, ht⟩

theorem Env.ReorgInvariant.runHard_checked {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha)) :
    ∃ Ω',
      ReorgEnd.Checked D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) ∧
      Ω'.AllNoHard (Γ.killSet Alpha) := by
  induction hmeasure : Ω.hardCountIn (Γ.killSet Alpha) using
      Nat.strong_induction_on generalizing Ω with
  | h n ih =>
    by_cases hzero : Ω.hardCountIn (Γ.killSet Alpha) = 0
    · exact ⟨Ω, .refl, hinv, hnosb,
        Env.hardCount_eq_zero.mp hzero⟩
    · have hpos : 0 < Ω.hardCountIn (Γ.killSet Alpha) :=
        Nat.pos_of_ne_zero hzero
      have hready := hinv.exists_hardReady hhid hpos
      obtain ⟨Ω₁, hsteps, hinv₁, hnosb₁,
          hlt, htarget⟩ :=
        hready.perform_checked hinv hhid hnosb
      obtain ⟨Ω', hrest, hinv', hnosb', hhard'⟩ :=
        ih (Ω₁.hardCountIn (Γ.killSet Alpha)) (by omega)
          hinv₁ hnosb₁ rfl
      exact ⟨Ω', hsteps.trans hrest,
        hinv', hnosb', hhard'⟩

theorem Env.ReorgInvariant.runHard {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha)) :
    ∃ Ω',
      ReorgEnd D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) ∧
      Ω'.AllNoHard (Γ.killSet Alpha) := by
  obtain ⟨Ω', hs, hi, hn, hh⟩ := hinv.runHard_checked hhid hnosb
  exact ⟨Ω', hs.toReorgEnd, hi, hn, hh⟩

end BorrowCheck.LLBCA

end
