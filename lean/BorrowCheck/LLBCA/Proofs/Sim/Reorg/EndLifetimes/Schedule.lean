module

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
    (Ξ : BC.LftCtx) (Ω : Env) : Finset LoanId := by
  classical
  exact Ω.loanSet.filter fun ℓ =>
    ∃ π α₀ α τ_p_0 τ_p v,
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧
      ¬ BC.LftLive Ξ α₀

@[simp] theorem Env.mem_hardMutBorrowSetFor
    {Ξ : BC.LftCtx} {Ω : Env} {ℓ : LoanId} :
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
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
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
  | deadMutBorrow htarget => cases htarget
  | mutLoan htarget hinner => cases htarget
  | cyclicMutLoan htarget hinner => cases htarget
  | cyclicMutBorrow htarget => cases htarget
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
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {values : List Value} {ηs : List Lifetime} {τ_h_0? : Option BC.Value}
    (h : Forgettable D Δ Γ Α inside
      (.adt T n? cons αs τs values ηs τ_h_0?))
    (i : Nat) (hi : i < values.length) :
    Forgettable D Δ Γ Α inside values[i] := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | adt htarget _ _ _ _ _ _ hfields =>
      injection htarget
      subst_vars
      exact hfields i hi
  | var htarget hconstraint => cases htarget
  | tuple htarget hcomponents => cases htarget
  | lit htarget => cases htarget
  | mutBorrow htarget hsub hinner => cases htarget
  | deadMutBorrow htarget => cases htarget
  | mutLoan htarget hinner => cases htarget
  | cyclicMutLoan htarget hinner => cases htarget
  | cyclicMutBorrow htarget => cases htarget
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hend : τ.Endable D Δ.toBC (Γ.killSet Alpha)) (hlive : τ.AllValidLifetimes Γ) :
    BCEndableSource D Δ Γ Alpha τ :=
  Or.inl ⟨∅, τ, .refl rfl, hend, hlive⟩

private theorem BCValueEndableSource_of_forgettable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ) :
    BCEndableSource D Δ Γ Alpha τ :=
  Or.inr (Or.inl ⟨Α, inside, h⟩)

/-- An instantiated declaration-forgettable type is its own endable source. -/
private theorem BCValueEndableSource_of_inst {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (h : BCEndableInstForgettable D Δ Γ Alpha τ) :
    BCEndableSource D Δ Γ Alpha τ :=
  Or.inr (Or.inr ⟨∅, τ, .refl rfl, h⟩)

private theorem BCValueEndableSource_mono {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α₁ : BC.LftSet} {τ₀ τ₁ : BC.Value}
    (hsub : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α₁ τ₀ τ₁)
    (hsource : BCEndableSource D Δ Γ Alpha τ₁) :
    BCEndableSource D Δ Γ Alpha τ₀ := by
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
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime) :
    BC.Value → Prop
  | .lit _ => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ =>
      BCEndableSource D Δ Γ Alpha τ₀ ∧
        BCEndableSource D Δ Γ Alpha τ₁
  | .var _ => True
  | .tuple τs =>
      ∀ i (hi : i < τs.length),
        BCEndableSource D Δ Γ Alpha τs[i]
  /- `BC.Value.Endable`'s mutable-borrow clause recurses into the current
     type *unconditionally*, so the child of a borrow always has a genuine
     endable source and no `∨ Γ' ⊢ τ_c ≤ τ_p` escape hatch is needed by any
     producer. -/
  | .mutBorrow _ _ τ_c =>
      BCEndableSource D Δ Γ Alpha τ_c
  | .shrBorrow _ _ => True
  | .mutLoan _ τ =>
      BCEndableSource D Δ Γ Alpha τ
  | .shrLoan _ τ =>
      BCEndableSource D Δ Γ Alpha τ
  /- `BC.Value.Endable`'s reserved-loan clause recurses into the future type
     unconditionally, and Subtype-ReservedLoan is covariant in it. -/
  | .resLoan _ _ current _ future =>
      BCEndableSource D Δ Γ Alpha current ∧
        BCEndableSource D Δ Γ Alpha future
  | .resBorrow _ promise _ _ =>
      BCEndableSource D Δ Γ Alpha promise
  | .box τ =>
      BCEndableSource D Δ Γ Alpha τ
  /- A folded ADT exposes no BC child directly: `BC.Access` never descends into
     one. What a `Read` does reach are the *declared* field types at the ADT's
     type arguments, which is what an LLBCα field value is typed against.
     The clause is only claimed for a closed ADT (lifetime and type arguments). -/
  | .adt T βs τs' =>
      (BC.Value.adt T βs τs').Closed →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (n k : Nat), T_d.ctorExists n = [] →
          ∀ (hk : k < (T_d.fieldTypes n (βs.map BC.LftVar.toFree?) τs' []).length),
          BCEndableSource D Δ Γ Alpha (T_d.fieldTypes n (βs.map BC.LftVar.toFree?) τs' [])[k]
  | .cons _ _ _ υs =>
      ∀ k (hk : k < υs.length),
        BCEndableSource D Δ Γ Alpha υs[k]
  | .bot _ => True
  | .fnPtr _ _ _ _ => True

private theorem BCValueChildSources.symbolic_iff {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {s : SymbolId} {τ : BC.Literal.Ty} :
    BCValueChildSources D Δ Γ Alpha (.symbolic s τ) ↔ True := Iff.rfl

private theorem BCValueChildSources.ifThenElse_iff {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {s : SymbolId} {τ₀ τ₁ : BC.Value} :
    BCValueChildSources D Δ Γ Alpha (.ifThenElse s τ₀ τ₁) ↔
      BCEndableSource D Δ Γ Alpha τ₀ ∧
        BCEndableSource D Δ Γ Alpha τ₁ := Iff.rfl

private theorem fieldTypes_eq_nil {T_d : BC.TypeDecl} {n : Nat}
    (hn : T_d.constructors.length ≤ n)
    {αs : List (Option Lifetime)} {τs : List BC.Value} {γs : List (Option Lifetime)} :
    T_d.fieldTypes n αs τs γs = [] := by
  simp [BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
    List.getElem?_eq_none hn]

private theorem BCValueChildSources_of_forgettable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwfτ : BC.Value.WellFormedL D Δ.toBC τ) (hlc : τ.Closed)
    (hforget :
      BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ) :
    BCValueChildSources D Δ Γ Alpha τ := by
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
        BCValueEndableSource_of_forgettable hH.2.2.1⟩
  | resBorrow _ _ _ _ =>
      simp only [BC.ForgetHead] at hH
      exact BCValueEndableSource_of_forgettable hH.2
  | box _ =>
      simp only [BC.ForgetHead] at hH
      exact BCValueEndableSource_of_forgettable hH
  | adt _ _ _ =>
      simp only [BC.ForgetHead] at hH
      intro _ T_d hd n k _ hk
      exact BCValueEndableSource_of_forgettable (hH T_d hd n [] _ (List.getElem_mem hk))
  | cons _ _ _ _ =>
      simp only [BC.ForgetHead] at hH
      intro k hk
      exact BCValueEndableSource_of_forgettable (hH _ (List.getElem_mem hk))
  | bot _ => trivial
  | fnPtr _ _ _ _ => trivial

/-- A field type of an instantiation satisfying `EndableInstArgs` is an instantiated
    declaration-forgettable type: the declaration's fields are forgettable
    (`WfForgettable`). -/
private theorem BCEndableInstForgettable.fieldType {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {T : String} {T_d : BC.TypeDecl} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hd : D.HasTypeDecl T T_d) (hargs : EndableInstArgs D Δ Γ Alpha T_d αs τs)
    (hadt : BC.AdtLftForgettable D (Γ.killSet Alpha) T αs)
    (n k : Nat) (hex : T_d.ctorExists n = [])
    (hk : k < (T_d.fieldTypes n αs τs []).length) :
    BCEndableInstForgettable D Δ Γ Alpha (T_d.fieldTypes n αs τs [])[k] := by
  have hk' : k < (T_d.ctor n).types.length := by
    simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
  obtain ⟨f, hfk⟩ : ∃ f, (T_d.ctor n).types[k] = f := ⟨_, rfl⟩
  have hf : f ∈ (T_d.ctor n).types := hfk ▸ List.getElem_mem hk'
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [BC.TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  have hn : n < T_d.constructors.length := by
    by_contra hge
    simp only [BC.TypeDecl.ctor, List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hf
    simp at hf
  have hwfd := hD.typeDecl hd
  have hcon := hwfd.1
  have hforget := hwfd.forgettable hn hf
  rw [BC.TypeDecl.ctorLftCtx_of_ctorExists_nil hcon hex] at hforget
  refine ⟨T, T_d, hcon, αs, τs, ∅, false, f, hd, hargs, hadt,
    hforget, hD.ctor_wellFormed hd n hf, ?_, hcon.2.1 _ hctor f hf, ?_⟩
  · refine BC.Value.allLive_of_lifetimes f (BC.TypeDecl.ctor_fields_LC hD hd n hf) fun a ha => ?_
    rcases Finset.mem_union.mp ((hcon.1 _ hctor f hf).1 (f.lifetimes_subset_allLifetimes ha))
      with h | h
    · exact h
    · simp [show (T_d.ctor n).exists = [] from hex] at h
  · simp only [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex, List.getElem_map, hfk]

/-- **O7**: the fields of a folded header with an endable source, instantiated at existential
    lifetimes live in `kill(Γ, Α)`, inherit an endable source from the header
    (`reports/p19-restate.md`, Checkpoints 20.5 and 27.3). -/
private theorem BCEndableSource_adt_fieldType_core (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hwf : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ.toBC)
    (hs : BCEndableSource D Δ Γ Alpha (.adt T (αs.map BC.LftVar.ofOpt) τs))
    (hd : D.HasTypeDecl T T_d) (n k : Nat) (γs : List (Option Lifetime))
    (hle : (T_d.ctorExists n).length ≤ γs.length)
    (hγ : ∀ γ ∈ γs, ∃ η, γ = some η ∧ BC.LftLive (Γ.killSet Alpha) η)
    (hk : k < (T_d.fieldTypes n αs τs γs).length) :
    BCEndableSource D Δ Γ Alpha (T_d.fieldTypes n αs τs γs)[k] := by
  -- TODO(selfref): O7 (`reports/p19-restate.md` Checkpoints 20.5, 21.4 and 27.3) the fields of a folded header `T⟨α⃗, τ⃗⟩` with an endable source in `kill(Γ, Α)`, at `field_types(T_d, n, α⃗, τ⃗, γ⃗)` with every `γ_l` live in `kill(Γ, Α)`, have endable sources. Two cases are open: (1) constructors with existential lifetimes (O7-gen, live case only): generalise `EndableInstArgs` and the InstForgettable machinery from `(T_d.lifetimes, lftCtx)` to `(ctorBinders n, ctorLftCtx n)` (an `inst_forgettable` at constructor binders, proposed in Checkpoint 27.3); (2) since `inst_forgettable` requires `adt_lft_forgettable`, the header that is endable by Endable-Adt (not pending) and violates its declared lifetime constraints, which BC allows (`bc-fold-constraints.md`): its fields have no dead lifetime, so the source must avoid the declaration's forgettability, e.g. an endable supertype obtained by unfolding the nested structures (conjecture of Checkpoint 27.3). Also reached, through `unkeptChild_endableEvidence`, below the unkept children of a current-frame `HardCovered` root (the caller's named bindings after Eval-CallPtr-Body-Return).
  sorry

/-- **A type that is itself endable and live has endable-source children.**

    This is the base of the development: the case of
    `BCValueEndableSource_childSources` where the type is its own endable
    source. -/
private theorem endable_live_childSources {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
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
        BCValueEndableSource_of_endable hf hlive.2.2.2.2⟩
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
      have hsrc : BCEndableSource D Δ Γ Alpha (.adt T (αs.map BC.LftVar.ofOpt) τs) :=
        BCValueEndableSource_of_endable (.adt rfl hd hnp hsel) hlive
      intro hlc T_d' hd' n k hex hk
      obtain rfl := hd.unique hd'
      obtain ⟨⟨T_d'', hd'', hlenα, hlenτ⟩, hargsL⟩ := BC.Value.WellFormedL.adt_iff.mp hwfS
      obtain rfl := hd.unique hd''
      rw [BC.Value.AllValidLifetimes_adt] at hlive
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      have hτc : ∀ v ∈ τs, v.Closed := fun v hv => BC.Values.LC_iff.mp hlc.2 v hv
      have hargs : EndableInstArgs D Δ Γ Alpha T_d αs τs :=
        ⟨by simpa only [List.length_map] using hlenα, hlenτ,
          fun i hi hdead => hnp ⟨i, hi, hdead⟩, hsel,
          fun α hα => BC.LftLiveOptV_ofOpt.mp (hlive.1 _ (List.mem_map_of_mem hα)),
          BC.Values.AllValidLifetimes.of_forall hlive.2,
          fun v hv => (hargsL v hv).toWF (hτc v hv)⟩
      by_cases hadt : BC.AdtLftForgettable D (Γ.killSet Alpha) T αs
      · exact BCValueEndableSource_of_inst
          (BCEndableInstForgettable.fieldType hD hd hargs hadt n k hex hk)
      · exact BCEndableSource_adt_fieldType_core hD (hwfS.toWF hlc) hsrc hd n k []
          (by simp [hex]) (by simp) hk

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
private theorem EndableInstArgs.tyVar {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {T_d : BC.TypeDecl} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hc : T_d.Consistent) (hargs : EndableInstArgs D Δ Γ Alpha T_d αs τs) {a : String}
    (ha : BC.TyVarForget T_d.tyVarCtx a) :
    ((T_d.tyArg τs a).getD (.var a)).Endable D Δ.toBC (Γ.killSet Alpha) ∧
      ((T_d.tyArg τs a).getD (.var a)).AllValidLifetimes Γ ∧
      ((T_d.tyArg τs a).getD (.var a)).WellFormed D Δ.toBC := by
  have hend := BC.Value.Endable.tyArg hc.2.2.2.2.2.2.1 hargs.2.1 hargs.2.2.2.1 ha
  obtain ⟨j, hj, heq⟩ := tyArg_forget_eq hc.2.2.2.2.2.2.1 hargs.2.1 ha
  rw [heq] at hend ⊢
  exact ⟨hend, BC.Values.allValid_iff.mp hargs.2.2.2.2.2.1 _ (List.getElem_mem hj),
    hargs.2.2.2.2.2.2 _ (List.getElem_mem hj)⟩

/-- **The children of an instantiated declaration-forgettable type have endable
    sources.** -/
private theorem instForgettable_childSources {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {T : String} {T_d : BC.TypeDecl} {hc : T_d.Consistent}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hd : D.HasTypeDecl T T_d) (hargs : EndableInstArgs D Δ Γ Alpha T_d αs τs)
    (hadt : BC.AdtLftForgettable D (Γ.killSet Alpha) T αs)
    {Α_d : BC.LftSet} {inside : Bool} {f : BC.Value}
    (hforget : BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α_d inside f)
    (hwf : f.WellFormed D T_d.tyVarCtx) (hval : f.AllValidLifetimes (T_d.lftCtx hc))
    (hne : f.noEmptyLifetime) :
    BCValueChildSources D Δ Γ Alpha (f.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) := by
  have src : ∀ {Α' : BC.LftSet} {inside' : Bool} {g : BC.Value},
      BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α' inside' g →
      g.WellFormed D T_d.tyVarCtx → g.AllValidLifetimes (T_d.lftCtx hc) → g.noEmptyLifetime →
      BCEndableSource D Δ Γ Alpha (g.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) :=
    fun hf hw hv hn =>
      BCValueEndableSource_of_inst
        ⟨T, T_d, hc, αs, τs, _, _, _, hd, hargs, hadt, hf, hw, hv, hn, rfl⟩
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
        src hH.2.2.1 hwf.2.2.2.2.1 hval.2.2.2.2 hne.2.2.2.2⟩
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
      intro _ U_d' hdU' n k hex hk
      obtain rfl := hdU.unique hdU'
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt] at hk ⊢
      have hk' : k < (U_d.fieldTypes n βs' As []).length := by
        simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
      rw [← BC.TypeDecl.fieldTypes_substDecl_getElem hD hdU (Nat.le_of_eq hlenA) hk']
      have hmem := List.getElem_mem hk'
      exact src (hH U_d hdU n [] _ hmem)
        (BC.TypeDecl.fieldTypes_wellFormed hD hdU hwf k hk')
        (BC.TypeDecl.fieldTypes_allLive hD hdU hβl (BC.Values.AllValidLifetimes.of_forall hval.2)
          n (fun _ h => absurd h List.not_mem_nil) hmem)
        (BC.TypeDecl.fieldTypes_noEmptyLifetime hD hdU (by simpa using hlenβ) hβn hne.2
          (by simp [hex]) (fun _ h => absurd h List.not_mem_nil) hmem)

/-! ### Closing `BCValueChildSources` under loan unwrapping

`BCEndableSource` composes along subtyping (`BCValueEndableSource_mono`)
but does not decompose; `BCValueChildSources` decomposes but does not compose.
Their conjunction is still not preserved by `Subtype-MutableLoan-Same` and
`-SharedLoan-Right`, which unwrap the *target* from `loan α τ'` to `τ'`: the
target's own child clause is `BCEndableSource τ'`, and the induction
hypothesis wants `BCValueChildSources τ'`.

`BCValueDeepSources` closes the predicate under exactly that unwrapping, and is
what makes the transport compositional — `Subtype-Trans` composes because the
*conclusion* is deep too. -/

private def BCValueDeepSources
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime) :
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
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

/-- An instantiated declaration-forgettable type is deeply sourced: `ForgetHead`
    is hereditary through loans. -/
private theorem instForgettable_deepSources {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {T : String} {T_d : BC.TypeDecl} {hc : T_d.Consistent}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hd : D.HasTypeDecl T T_d) (hargs : EndableInstArgs D Δ Γ Alpha T_d αs τs)
    (hadt : BC.AdtLftForgettable D (Γ.killSet Alpha) T αs) :
    ∀ {f : BC.Value} {Α_d : BC.LftSet} {inside : Bool},
      BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α_d inside f →
      f.WellFormed D T_d.tyVarCtx → f.AllValidLifetimes (T_d.lftCtx hc) → f.noEmptyLifetime →
      BCValueDeepSources D Δ Γ Alpha (f.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) := by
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
      have hchild := instForgettable_childSources hD hd hargs hadt hforget hwf hval hne
      rw [BC.Value.WellFormed.resLoan_iff] at hwf
      rw [BC.Value.AllValidLifetimes_resLoan] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      simp only [BC.Value.substDecl] at hchild ⊢
      exact ⟨hchild, fun _ => ihf hH.2.2.1 hwf.2.2.2.2.1 hval.2.2.2.2 hne.2.2.2.2⟩
  | mutLoan α τ ih =>
      intro Α_d inside hforget hwf hval hne
      have hH := hforget.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      have hchild := instForgettable_childSources hD hd hargs hadt hforget hwf hval hne
      rw [BC.Value.WellFormed.mutLoan_iff] at hwf
      rw [BC.Value.AllValidLifetimes_mutLoan] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      simp only [BC.Value.substDecl] at hchild ⊢
      exact ⟨hchild, ih hH.2.1 hwf.1 hval.2 hne.2⟩
  | shrLoan α τ ih =>
      intro Α_d inside hforget hwf hval hne
      have hH := hforget.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      have hchild := instForgettable_childSources hD hd hargs hadt hforget hwf hval hne
      rw [BC.Value.WellFormed.shrLoan_iff] at hwf
      rw [BC.Value.AllValidLifetimes_shrLoan] at hval
      simp only [BC.Value.noEmptyLifetime] at hne
      simp only [BC.Value.substDecl] at hchild ⊢
      exact ⟨hchild, ih hH.2.1 hwf.1 hval.2 hne.2⟩
  | resBorrow _ _ _ _ _ _ | lit _ | symbolic _ _ | ifThenElse _ _ _ _ _
  | tuple _ _ | mutBorrow _ _ _ _ _ | shrBorrow _ _ _
  | box _ _ | adt _ _ _ _ | cons _ _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro Α_d inside hforget hwf hval hne
      have hchild := instForgettable_childSources hD hd hargs hadt hforget hwf hval hne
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Value} {Α : BC.LftSet} {inside : Bool},
      BC.Value.WellFormedL D Δ.toBC τ → τ.Closed →
      BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ →
      BCValueDeepSources D Δ Γ Alpha τ := by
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
    `Subtype-MutableLoan-Same` and `-SharedLoan-Right` hand the unwrapped
    target to the induction hypothesis. The induction is over the trans-free
    normal form so that every intermediate target is a component of the
    original one and inherits its lifetime validity: a folded ADT target's
    lifetime arguments are then closed, as its `BCValueChildSources` clause
    requires. -/
private theorem BCValueDeepSources_of_subtypeTF {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {source target : BC.Value}
    {Α₁ : BC.LftSet}
    (hsub : BC.SubtypeTF D Δ.toBC (Γ.killSet Alpha) Α₁ source target) :
    target.AllValidLifetimes Γ →
    BCEndableSource D Δ Γ Alpha target →
    BCValueDeepSources D Δ Γ Alpha target →
    BC.Value.WellFormedL D Δ.toBC source → source.ClosedIn [] →
    BCValueDeepSources D Δ Γ Alpha source := by
  refine BC.SubtypeTF.rec
    (motive_1 := fun ctx _Α₀ source target _ =>
      ctx = Γ.killSet Alpha →
      target.AllValidLifetimes Γ →
      BCEndableSource D Δ Γ Alpha target →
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
      exact ⟨BCValueEndableSource_mono h₀.toSubtype hds.1,
        BCValueEndableSource_mono h₁.toSubtype hds.2⟩
  case resLoan =>
      intro Γ₀ Α v w α α' β β' p p' c c' f f' hs ht ha hb hp hc hf _ ihp ihc ihf
        hctx hval hes hds hw hlS
      subst Γ₀; subst v; subst w
      simp only [BC.Value.WellFormedL] at hw
      refine ⟨⟨BCValueEndableSource_mono hc.toSubtype hds.1.1,
        BCValueEndableSource_mono hf.toSubtype hds.1.2⟩, ?_⟩
      · intro hd
        rw [BC.LftVar.toFree?_monadLift] at hd
        have hd' : BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? (BC.LftVar.ofOpt α')) := by
          rw [BC.LftVar.toFree?_ofOpt]
          exact .leDead hd ha
        rw [← BC.LftVar.monadLift_eq_ofOpt] at hd'
        exact ihf rfl (BC.Value.AllValidLifetimes_resLoan.mp hval).2.2.2.2 hds.1.2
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
        (BCValueEndableSource_of_forgettable hcur), hdl.1⟩, fun _ => hdl.2⟩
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
        ⟨hds.1.2, hds.2 (by rwa [BC.LftVar.toFree?_monadLift])⟩ hw hlS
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
  case mutLoanRight =>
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
      rintro - T_dg hdg n k hexn hk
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
        (hcs hcT T_dg hdg n k hexn hk')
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
        (hcs (adt_closed_of_compat hD hlenτ hcompat hlS.1) T_d hdB n k hex (by omega))
  case adtStruct =>
      intro Γ₀ Α₀ source target T T_d αs τs τs' υs τf hsource htarget hdB
        hlenα hone hex hlenτ hcompat hτf hlenυ hcomponents _ _ ihComponents
        hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rintro - T_dg hdg n k - hk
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
      rintro - T_dg hdg n k - hk
      obtain rfl := hdB.unique hdg
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      by_cases hn0 : n = 0
      · subst hn0
        have hk' : k < (T_d.fieldTypes 0 αs' τs' []).length := by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
        exact BCValueEndableSource_mono
          (hfields k hk).toSubtype
          (hcs (adt_closed_of_compat hD hlenτ hcompat hlS.2) T_d hdB 0 k hex hk')
      · rw [fieldTypes_eq_nil (by omega)] at hk
        exact absurd hk (by simp)
  case covariant | contravariant | invariant => intros; trivial

private theorem BCValueEndableSource_childSources {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwfτ : BC.Value.WellFormedL D Δ.toBC τ) (hτl : τ.ClosedIn [])
    (hsource : BCEndableSource D Δ Γ Alpha τ) :
    BCValueChildSources D Δ Γ Alpha τ := by
  rcases hsource with ⟨Α₂, target, hsub, hend, hlive⟩ | ⟨Α, inside, hforget⟩ |
    ⟨Α₂, target, hsub, hinst⟩
  · have hwfTarget : BC.Value.WellFormedL D Δ.toBC target :=
      (BC.Subtype.wellFormedL_iff hD hsub).mp hwfτ
    exact (BCValueDeepSources_of_subtypeTF hD
      (BC.Subtype.toTransFreeRec hD (hwfτ.toWF hτl) hτl ((hsub.closed_iff hD).mp hτl) hsub) hlive
      (BCValueEndableSource_of_endable hend hlive)
      (endable_live_deepSources hD hwfTarget hend hlive) hwfτ hτl).childSources
  · exact BCValueChildSources_of_forgettable hD hwfτ hτl hforget
  · obtain ⟨T, T_d, hc, αs, τs, Α_d, inside, f, hd, hargs, hadt, hforget, hwff, hvalf, hnef, rfl⟩ :=
      hinst
    have hlive := BC.Value.substDecl_allValid (T_d := T_d) f hvalf hargs.2.2.2.2.1 hargs.2.2.2.2.2.1
    exact (BCValueDeepSources_of_subtypeTF hD
      (BC.Subtype.toTransFreeRec hD (hwfτ.toWF hτl) hτl ((hsub.closed_iff hD).mp hτl) hsub) hlive
      (BCValueEndableSource_of_inst
        ⟨T, T_d, hc, αs, τs, Α_d, inside, f, hd, hargs, hadt, hforget, hwff, hvalf, hnef, rfl⟩)
      (instForgettable_deepSources hD hd hargs hadt hforget hwff hvalf hnef) hwfτ hτl).childSources

private theorem BCValueEndableSource_mutBorrow_current {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    (hD : D.WellFormed)
    (hwf : BC.Value.WellFormedL D Δ.toBC (.mutBorrow α τ_p τ_c))
    (hl : (BC.Value.mutBorrow α τ_p τ_c).ClosedIn [])
    (hsource :
      BCEndableSource D Δ Γ Alpha
        (.mutBorrow α τ_p τ_c)) :
    BCEndableSource D Δ Γ Alpha τ_c := by
  exact BCValueEndableSource_childSources hD hwf hl hsource

/-! ### L1: the consumer of `self_cover`

The cover of a cyclic loan's base future type `τ_f` by its ghost `τ_c` carries an endable
source of `τ_c` in `kill(Γ, Α)` to one of `τ_f` (`reports/p19-restate.md`, Checkpoint 2).
Reading along `uread` follows the child sources of `BCValueChildSources`, whose reserved-loan
clause gives the future type unconditionally. -/

section SelfCoverSource

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}

/-- **O7-gen**: the fields of a folded header, instantiated at existential lifetimes `γ⃗` live
    in `kill(Γ, Α)`, inherit an endable source from the header (`reports/p19-restate.md`,
    Checkpoints 20.5 and 27). -/
theorem BCEndableSource_adt_fieldType (hD : D.WellFormed) {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hwf : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ.toBC)
    (hs : BCEndableSource D Δ Γ Alpha (.adt T (αs.map BC.LftVar.ofOpt) τs))
    (hd : D.HasTypeDecl T T_d) (n k : Nat) (γs : List (Option Lifetime))
    (hle : (T_d.ctorExists n).length ≤ γs.length)
    (hγ : ∀ γ ∈ γs, ∃ η, γ = some η ∧ BC.LftLive (Γ.killSet Alpha) η)
    (hk : k < (T_d.fieldTypes n αs τs γs).length) :
    BCEndableSource D Δ Γ Alpha (T_d.fieldTypes n αs τs γs)[k] := by
  by_cases hex : T_d.ctorExists n = []
  · have hγs : T_d.fieldTypes n αs τs γs = T_d.fieldTypes n αs τs [] := by
      rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex, BC.TypeDecl.fieldTypes_of_ctorExists_nil hex]
    simp only [hγs] at hk ⊢
    have hc := BCValueEndableSource_childSources hD hwf.toL (hwf.closed _) hs
    have hαs : (αs.map BC.LftVar.ofOpt).map BC.LftVar.toFree? = αs := by
      simp [List.map_map, Function.comp_def]
    have hsrc := hc (hwf.closed _) T_d hd n k hex (by rw [hαs]; exact hk)
    simpa only [hαs] using hsrc
  · exact BCEndableSource_adt_fieldType_core hD hwf hs hd n k γs hle hγ hk

/-- One `uread` step keeps well-formedness and carries an endable source, when the
    instantiations of the path are live in `kill(Γ, Α)`. -/
theorem SelfCover.URead.source (hD : D.WellFormed) {τ τ' : BC.Value} {Pi : List SelfCover.UProj}
    (h : SelfCover.URead D τ Pi τ') (hwf : τ.WellFormed D Δ.toBC)
    (hs : BCEndableSource D Δ Γ Alpha τ) (hinst : SelfCover.InstLive (Γ.killSet Alpha) Pi) :
    τ'.WellFormed D Δ.toBC ∧ BCEndableSource D Δ Γ Alpha τ' := by
  induction h with
  | nil he =>
      subst he
      exact ⟨hwf, hs⟩
  | mutLoan he _ _ ih =>
      subst he
      have hc := BCValueEndableSource_childSources hD hwf.toL (hwf.closed _) hs
      exact ih (BC.Value.WellFormed.mutLoan_iff.mp hwf).1 hc hinst
  | shrLoan he _ _ ih =>
      subst he
      have hc := BCValueEndableSource_childSources hD hwf.toL (hwf.closed _) hs
      exact ih (BC.Value.WellFormed.shrLoan_iff.mp hwf).1 hc hinst
  | resLoan he _ _ ih =>
      subst he
      have hc := BCValueEndableSource_childSources hD hwf.toL (hwf.closed _) hs
      exact ih (BC.Value.WellFormed.resLoan_iff.mp hwf).2.2.2.2.1 hc.2 hinst
  | box he hPi _ ih =>
      subst he
      have hc := BCValueEndableSource_childSources hD hwf.toL (hwf.closed _) hs
      exact ih (BC.Value.WellFormed.box_iff.mp hwf) hc (hinst.tail hPi)
  | mutBorrow he hPi _ ih =>
      subst he
      have hc := BCValueEndableSource_childSources hD hwf.toL (hwf.closed _) hs
      exact ih (BC.Value.WellFormed.mutBorrow_iff.mp hwf).2.2.1 hc (hinst.tail hPi)
  | resBorrow he hPi _ ih =>
      subst he
      have hc := BCValueEndableSource_childSources hD hwf.toL (hwf.closed _) hs
      exact ih (BC.Value.WellFormed.resBorrow_iff.mp hwf).2.1 hc (hinst.tail hPi)
  | @tuple τ τ_k τ' τs k Pi Pi' he hPi hk _ ih =>
      subst he
      have hc := BCValueEndableSource_childSources hD hwf.toL (hwf.closed _) hs
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      exact ih (BC.Value.WellFormed.tuple_iff.mp hwf _ (List.getElem_mem hlt)) (hc k hlt)
        (hinst.tail hPi)
  | @cons τ υ_k τ' T n k τs υs ηs Pi Pi' he hPi hk _ ih =>
      subst he
      have hc := BCValueEndableSource_childSources hD hwf.toL (hwf.closed _) hs
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      exact ih ((BC.Value.WellFormed.cons_iff.mp hwf).2.2 _ (List.getElem_mem hlt)) (hc k hlt)
        (hinst.tail hPi)
  | @adt τ τ_k τ' T T_d n k αs τs ηs Pi Pi' he hPi hd hle hk _ ih =>
      subst he
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      have hsrc := BCEndableSource_adt_fieldType hD hwf hs hd n k (ηs.map some)
        (by simpa using hle)
        (fun γ hγ => by
          obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
          exact ⟨η, rfl, hinst.head hPi η hη⟩) hlt
      exact ih (BC.TypeDecl.fieldTypes_wellFormed hD hd hwf k hlt) hsrc (hinst.tail hPi)

/-- `uread^k` keeps well-formedness and carries an endable source. -/
theorem SelfCover.UReadIter.source (hD : D.WellFormed) {τ τ' : BC.Value} {Pi : List SelfCover.UProj}
    {k : Nat} (h : SelfCover.UReadIter D τ Pi k τ') (hwf : τ.WellFormed D Δ.toBC)
    (hs : BCEndableSource D Δ Γ Alpha τ) (hinst : SelfCover.InstLive (Γ.killSet Alpha) Pi) :
    τ'.WellFormed D Δ.toBC ∧ BCEndableSource D Δ Γ Alpha τ' := by
  induction h with
  | zero he =>
      subst he
      exact ⟨hwf, hs⟩
  | succ _ hread ih =>
      exact hread.source hD ih.1 ih.2 hinst

/-- `strip` carries an endable source. -/
theorem SelfCover.strip_source (hD : D.WellFormed) (τ : BC.Value) (hwf : τ.WellFormed D Δ.toBC)
    (hs : BCEndableSource D Δ Γ Alpha τ) :
    BCEndableSource D Δ Γ Alpha (SelfCover.strip τ) := by
  induction τ using SelfCover.strip_induct with
  | case1 α σ ih =>
      have hc := BCValueEndableSource_childSources hD hwf.toL (hwf.closed _) hs
      simpa only [SelfCover.strip_mutLoan] using ih (BC.Value.WellFormed.mutLoan_iff.mp hwf).1 hc
  | case2 α σ ih =>
      have hc := BCValueEndableSource_childSources hD hwf.toL (hwf.closed _) hs
      simpa only [SelfCover.strip_shrLoan] using ih (BC.Value.WellFormed.shrLoan_iff.mp hwf).1 hc
  | case3 α p c β f ih =>
      have hc := BCValueEndableSource_childSources hD hwf.toL (hwf.closed _) hs
      simpa only [SelfCover.strip_resLoan] using
        ih (BC.Value.WellFormed.resLoan_iff.mp hwf).2.2.2.2.1 hc.2
  | case4 τ h₁ h₂ h₃ =>
      rw [SelfCover.strip_eq_self τ h₁ h₂ h₃]
      exact hs

/-- **L1, the consumer of `self_cover`.** The cover of `τ_f` by a well-formed ghost `τ_c`
    (`covers(Γ', τ_f, τ_c)`, the cyclic-loan clause of `Env.SelfCover`, in a context `Γ'`
    below `kill(Γ, Α)`, with hidden lifetimes `H` live in `kill(Γ, Α)`) carries an endable
    source of `τ_c` in `kill(Γ, Α)` to one of `τ_f`. -/
theorem SelfCover.cover_source (hD : D.WellFormed) {Γ' : BC.LftCtx} {H : Finset Lifetime}
    (hle : BC.Ctx.Le Γ' (Γ.killSet Alpha)) (hH : ∀ η ∈ H, η ∈ (Γ.killSet Alpha).live)
    {τ_c τ_f : BC.Value}
    (hwf : τ_c.WellFormed D Δ.toBC) (hs : BCEndableSource D Δ Γ Alpha τ_c)
    (hcover : SelfCover.CoversBC D Δ.toBC Γ' H τ_f τ_c) :
    BCEndableSource D Δ Γ Alpha τ_f := by
  rcases hcover with ⟨τ', Α, Α', hsub, hforget⟩ | ⟨Pi, k₀, -, hinst, hcov⟩
  · exact BCValueEndableSource_mono (hsub.mono hle)
      (BCValueEndableSource_of_forgettable (hforget.mono hle))
  · obtain ⟨⟨τ, hτ⟩, hall⟩ := hcov k₀ (Nat.le_refl k₀)
    obtain ⟨hwfτ, hsτ⟩ := hτ.source hD hwf hs fun hm η hη =>
      hH η (hinst hm (List.mem_toFinset.mpr hη))
    obtain ⟨Α, hs⟩ := hall τ hτ
    exact BCValueEndableSource_mono (hs.mono hle)
      (SelfCover.strip_source hD τ hwfτ hsτ)

end SelfCoverSource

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
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime) :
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Value} {Α : BC.LftSet} {inside : Bool},
      τ.WellFormedL D Δ.toBC → τ.Closed →
      BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ →
      BCValueDeadBorrow D Δ Γ Alpha τ := by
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
  case mutLoanSame | shrLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner ih hctx hw hl hd
      subst Γ₀; subst source; subst target
      exact ih rfl hw hl hd
  case bot =>
      intro Γ₀ Α₀ source target τ τ_b hsource htarget hforget hcompat _ hctx hw hl hd
      subst Γ₀; subst source
      exact BCValueDeadBorrow_of_forgettable hD hw hl hforget
  case mutLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner hforget ihInner hctx hw hl hd
      subst Γ₀; subst source
      exact BCValueDeadBorrow_of_forgettable hD hw hl hforget
  case covariant | contravariant | invariant => intros; trivial

/-- A valid, nonempty declared lifetime is instantiated with a lifetime that is
    not dead. -/
private theorem EndableInstArgs.not_dead {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {T_d : BC.TypeDecl} {hc : T_d.Consistent} {αs : List (Option Lifetime)}
    {τs : List BC.Value} (hargs : EndableInstArgs D Δ Γ Alpha T_d αs τs) {β : Option BC.LftVar}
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {T_d : BC.TypeDecl} {hc : T_d.Consistent}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hargs : EndableInstArgs D Δ Γ Alpha T_d αs τs) :
    ∀ {f : BC.Value} {Α_d : BC.LftSet} {inside : Bool},
      BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α_d inside f →
      f.WellFormed D T_d.tyVarCtx → f.AllValidLifetimes (T_d.lftCtx hc) → f.noEmptyLifetime →
      BCValueDeadBorrow D Δ Γ Alpha (f.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) := by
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

private theorem BCEndableSource.deadBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hsource : BCEndableSource D Δ Γ Alpha τ)
    (hD : D.WellFormed) (hw : τ.WellFormed D Δ.toBC) (hτl : τ.Closed) :
    BCValueDeadBorrow D Δ Γ Alpha τ := by
  rcases hsource with ⟨Α, target, hs, he, hl⟩ | ⟨Α, inside, hf⟩ | ⟨Α, target, hs, hinst⟩
  · have htc := (hs.closed_iff hD).mp hτl
    exact BCValueDeadBorrow_of_subtypeTF hD hw.toL hτl (hs.toTransFreeRec hD hw hτl htc)
      (endable_live_deadBorrow hD ((BC.Subtype.wellFormedL_iff hD hs).mp hw.toL) htc he hl)
  · exact BCValueDeadBorrow_of_forgettable hD hw.toL hτl hf
  · obtain ⟨T, T_d, hc, αs, τs, Α_d, inside, f, hd, hargs, -, hforget, hwff, hvalf, hnef, rfl⟩ :=
      hinst
    have htc := (hs.closed_iff hD).mp hτl
    exact BCValueDeadBorrow_of_subtypeTF hD hw.toL hτl (hs.toTransFreeRec hD hw hτl htc)
      (instForgettable_deadBorrow hD hargs hforget hwff hvalf hnef)

private theorem BCValueEndableSource_pending_mutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    (hD : D.WellFormed)
    (hw : (BC.Value.mutBorrow α τ_p τ_c).WellFormed D Δ.toBC)
    (hl : (BC.Value.mutBorrow α τ_p τ_c).Closed)
    (hpending : BC.LftDead (Γ.killSet Alpha) α)
    (hsource :
      BCEndableSource D Δ Γ Alpha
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

private inductive Value.EndableEvidence
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (v : Value) : Prop where
  | endable : ∀ {source : Value},
      v = source →
      source.Endable D Δ (Γ.killSet Alpha) →
      EndableEvidence D Δ Γ Alpha v
  | forgettable : ∀ {source : Value} {Α : BC.LftSet}
      {inside : Bool},
      v = source →
      Forgettable D Δ (Γ.killSet Alpha) Α inside source →
      EndableEvidence D Δ Γ Alpha v
  | source : ∀ {source : Value},
      v = source →
      BCEndableSource D Δ Γ Alpha source.toBC →
      EndableEvidence D Δ Γ Alpha v

private theorem Value.EndableEvidence.of_hasType {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {v : Value} {τ_p τ_f : BC.Value}
    (htype : HasType D Δ (Γ.killSet Alpha) Α v τ_p)
    (hfuture : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α τ_p τ_f)
    (hsource : BCEndableSource D Δ Γ Alpha τ_f) :
    v.EndableEvidence D Δ Γ Alpha := by
  have hsub' :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α v.toBC τ_f :=
    BC.Subtype.trans htype hfuture
  exact .source rfl
    (BCValueEndableSource_mono hsub' hsource)

private theorem Value.EndableEvidence.toSource {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Α : BC.LftSet} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ (Γ.killSet Alpha) Α true)
    (hl : v.AllValidLifetimes Γ) (he : v.EndableEvidence D Δ Γ Alpha) :
    BCEndableSource D Δ Γ Alpha v.toBC := by
  cases he with
  | endable hv hend =>
      subst hv
      exact BCValueEndableSource_of_endable (hend.toBC hw) (toBC_allLive (hw.weak hD) hl rfl)
  | forgettable hv hf =>
      subst hv
      exact BCValueEndableSource_of_forgettable (hf.toBC hw)
  | source hv hs =>
      subst hv
      exact hs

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
    BCEndableSource D Δ Γ Alpha τ_f

private theorem Value.EndableEvidence.targetFact {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Α : BC.LftSet} {target : Value} {ℓ : LoanId}
    (hD : D.WellFormed) (hwf : target.WellFormed D Δ (Γ.killSet Alpha) Α true)
    (hvalid : target.AllValidLifetimes Γ) (hevidence : target.EndableEvidence D Δ Γ Alpha)
    (hshape : EndableTargetShape ℓ target) : EndableTargetFact D Δ Γ Alpha ℓ target := by
  rcases hshape with ⟨α₀, α, p₀, p, current, rfl⟩ | ⟨vis, α₀, α, f, ts, rfl⟩
  · have hs := hevidence.toSource hD hwf hvalid
    refine .inl ⟨α₀, α, p₀, p, current, rfl, ?_⟩
    intro hd
    exact BCValueEndableSource_pending_mutBorrow hD
      (by simpa only [Value.toBC] using (hwf.weak hD).toBCWF)
      (by simpa only [Value.toBC] using (hwf.weak hD).toBC_closed) hd
      (by simpa only [Value.toBC] using hs)
  · have hs := hevidence.toSource hD hwf hvalid
    have hlatest : BCEndableSource D Δ Γ Alpha (latestFuture f ts) := by
      cases vis with
      | false => simpa only [Value.toBC] using hs
      | true =>
          simpa only [Value.toBC, BCValueChildSources] using
            BCValueEndableSource_childSources hD hwf.toBC (by simpa only [Value.toBC,
                BC.Value.Closed] using (hwf.weak hD).toBC_closed) hs
    refine .inr ⟨vis, α₀, α, f, ts, rfl, ?_⟩
    exact BCValueEndableSource_mono
      (hwf.2.2.1.baseToLatest) hlatest

/-- A folded ADT's field inherits its declared field type's endable-source
    evidence, using the actual local typing of that physical field. -/
private theorem BCValueEndableSource_foldedAdt_field {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {T : String} {n : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {τ_h_0? : Option BC.Value}
    {i : Nat} {Α : BC.LftSet} {allowDead : Bool}
    (hD : D.WellFormed)
    (hwf : Value.WellFormed D Δ (Γ.killSet Alpha) Α
      (.adt T n cons αs τs vs ηs τ_h_0?) allowDead)
    (hcons : cons = false) (hi : i < vs.length)
    (hsource : BCEndableSource D Δ Γ Alpha (.adt T αs τs))
    (hτlc : BC.Values.ClosedIn [] τs)
    (hηlive : ∀ η ∈ ηs, BC.LftLive (Γ.killSet Alpha) η) :
    BCEndableSource D Δ Γ Alpha vs[i].toBC := by
  obtain ⟨-, hwfArgs, T_d, hd, -, -, hτ, hα, hηs, hηne, hlenf, -, htype, -, -⟩ := hwf
  by_cases hex : T_d.ctorExists n = []
  · have hηs0 : ηs = [] := by
      rcases hηs with h | h
      · exact h
      · rw [hex] at h
        exact List.eq_nil_of_length_eq_zero h
    subst hηs0
    have hwfAdt : BC.Value.WellFormedL D Δ.toBC (.adt T αs τs) :=
      BC.Value.WellFormedL.adt_iff.mpr
        ⟨⟨T_d, hd, (hα αs rfl).symm.trans (length_coe αs).symm, hτ.symm⟩,
          fun τ hτ => (hwfArgs τ hτ).toL⟩
    have hiField : i < (T_d.fieldTypes n αs τs []).length := by
      rw [← length_eq_fieldTypes hlenf αs τs []]; exact hi
    have hhas := htype αs ⟨rfl, hcons⟩ i hi hiField
    refine BCValueEndableSource_mono hhas ?_
    have hcs := BCValueEndableSource_childSources hD hwfAdt
      ⟨coeList_LC αs, BC.Values.LC_iff.mpr fun τ hτ => (hwfArgs τ hτ).closed⟩ hsource
      ⟨coeList_LC αs, hτlc⟩ T_d hd n
    simp only [map_toFree?_coe] at hcs
    exact hcs i hex hiField
  · have hlenη : ηs.length = (T_d.ctorExists n).length := by
      rcases hηs with h | h
      · exact absurd h (hηne ⟨hcons, hex⟩)
      · exact h
    have hwfAdt : BC.Value.WellFormed D Δ.toBC (.adt T αs τs) :=
      BC.Value.WellFormed.adt_iff.mpr
        ⟨⟨T_d, hd, (hα αs rfl).symm.trans (length_coe αs).symm, hτ.symm⟩, hwfArgs,
          coeList_LC αs⟩
    rw [coeLft_eq_map] at hwfAdt hsource
    have hiField : i < (T_d.fieldTypes n αs τs (ηs.map some)).length := by
      rw [← length_eq_fieldTypes hlenf αs τs (ηs.map some)]; exact hi
    have hhas := htype αs ⟨rfl, hcons⟩ i hi hiField
    refine BCValueEndableSource_mono hhas ?_
    exact BCEndableSource_adt_fieldType hD hwfAdt hsource hd n i (ηs.map some)
      (by simp [hlenη])
      (fun γ hγ => by
        obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
        exact ⟨η, rfl, hηlive η hη⟩)
      hiField

/-- The endable evidence of the child of an entry `inits_kept` does not descend into
    (`Value.UnkeptChild`: `var`, `⊥`, virtual mutable loan, cyclic mutable borrow, cyclic
    reserved loan). It comes from the entry's local well-formedness and the invariant
    alone, whatever the evidence at the entry. -/
private theorem Env.ReorgInvariant.unkeptChild_endableEvidence {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {u c : Value} {e : PathElem} {π : Path} {Α : BC.LftSet}
    (henv : EnvRead Ω π u)
    (hwf : u.WellFormed D Δ (Γ.killSet Alpha) Α true)
    (hu : Value.UnkeptChild u e c) :
    c.EndableEvidence D Δ Γ Alpha := by
  cases hu with
  | var hv _ =>
      subst hv
      obtain ⟨_, _, hwfInner, _, hfrozen, _⟩ := hwf
      exact .endable rfl
        (Value.Endable.of_wellFormed_frozenValue hinv.wellFormed.declsWf
          (fun γ hmem => by
            change γ ∈ (Γ.killSet Alpha).frozen at hmem
            exact (Finset.mem_filter.mp hmem).1)
          hinv.group hwfInner hfrozen)
  | bot hv _ =>
      subst hv
      exact .forgettable rfl hwf.1
  | virtualMutLoan hv _ =>
      subst hv
      exact .forgettable rfl hwf.2.2.2.2.1
  | cyclicMutBorrow hv _ =>
      subst hv
      /- (CML-src') of the partner cyclic loan: `cmbToCml` types the retained value at its
         base future type `τ_f`. -/
      obtain ⟨π_l, vis, α, τ_f, τs, hloan, hty⟩ := hinv.wellFormed.cmbToCml henv
      refine .of_hasType hty (.refl rfl) ?_
      rcases hinv.cmlSource hloan with hs | _hcov
      · exact hs
      · -- TODO(selfref): design G (#19, `reports/p19-restate.md` Checkpoint 18; `reports/integration-vre.md`): `τ_f` is only covered by the borrow's ghost `σ_c` (L1, `SelfCover.cover_source`), which needs an endable source for `σ_c`, i.e. endable evidence at the cyclic mutable borrow itself. `read_endableEvidence` has it; this lemma is also reached, through `hardCovered_endableEvidence`, below the unkept children of a current-frame `HardCovered` root (the caller's named bindings after Eval-CallPtr-Body-Return), whose `node` clause gives no evidence at the borrow.
        sorry
  | cyclicResLoan hv _ =>
      subst hv
      exact .forgettable rfl (hinv.wellFormed.crlCurrentForgettable henv)

/-! ### Carrying the endable evidence down a read

Ordinary mutable-borrow descent carries `Value.EndableEvidence`
unconditionally. A cyclic mutable borrow supplies the erased current's
evidence through its stored current type:

* at a pending mutable borrow, `Value.Endable` yields `v_c.Endable` directly;
* at a cyclic mutable borrow, whose retained value is invisible to BC, the
  stored current type `τ_c` carries the evidence and `Value.WellFormed` types
  the retained value at it.

Correspondingly `BCValueChildSources`' mutable-borrow clause is the plain
`BCEndableSource τ_c`, with no `∨ Γ' ⊢ τ_c ≤ τ_p` escape hatch. -/

private theorem Env.ReorgInvariant.read_endableEvidence {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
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
      have hsource := hevidence.toSource hinv.wellFormed.declsWf hwf hvalid
      have hchildren := BCValueEndableSource_childSources
        hinv.wellFormed.declsWf hwf.toBC (by simpa only [Value.toBC, BC.Value.Closed] using
            (hwf.weak hinv.wellFormed.declsWf).toBC_closed) hsource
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
      | false => exact .forgettable rfl ((hwf.2.2.2.2.2.2.2.1 rfl).2.2)
      | true =>
          have hs := hevidence.toSource hinv.wellFormed.declsWf hwf hvalid
          have hc := BCValueEndableSource_childSources hinv.wellFormed.declsWf hwf.toBC (by simpa
              only [Value.toBC, BC.Value.Closed] using (hwf.weak
              hinv.wellFormed.declsWf).toBC_closed) hs
          simp only [Value.toBC, BCValueChildSources] at hc
          exact .source rfl hc.1
  | cyclicResLoan hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.cyclicResLoan rfl rfl (.base rfl rfl))
      exact ih henv' hwf.2.2.2.1 hvalid.2.2.2.1
        (hinv.unkeptChild_endableEvidence henv hwf (.cyclicResLoan rfl rfl))
  | @activatedResLoan source result current α β p c f P Q hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.activatedResLoan rfl rfl (.base rfl rfl))
      have hs := hevidence.toSource hinv.wellFormed.declsWf hwf hvalid
      have hm := BC.Value.WellFormed.resLoan_iff.mp hwf.2.1
      have hbc : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α
          (.mutLoan β f) (.resLoan α p c β f) :=
        .resLoanDeadRight rfl rfl (by decide) hwf.1 hm.1 (hm.1.symm.trans hm.2.1)
      exact ih henv' hwf.2.2.1 hvalid.2.2.1
        (.of_hasType hwf.2.2.2 hbc
          (by simpa only [Value.toBC] using hs))
  | @activatedResBorrow source result current α β p f P Q hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.activatedResBorrow rfl rfl (.base rfl rfl))
      have hs := hevidence.toSource hinv.wellFormed.declsWf hwf hvalid
      have hbc : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α
          (.mutBorrow β f p) (.resBorrow α p β f) :=
        .transRule (.resBorrowRight (α := none) rfl rfl)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl))
      exact ih henv' hwf.2.1 hvalid.2.2.1
        (.of_hasType hwf.2.2 hbc
          (by simpa only [Value.toBC] using hs))
  | base hP htarget =>
      subst_vars
      exact hevidence
  | var hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.var rfl rfl (Read.base rfl rfl))
      have hchild := hinv.unkeptChild_endableEvidence henv hwf (.var rfl rfl)
      obtain ⟨_, _, hwfInner, _⟩ := hwf
      exact ih henv' hwfInner hvalid hchild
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
        | forgettable heq hforget =>
            subst_vars
            cases hforget with
            | box htarget hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hforgetInner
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
        | forgettable heq hforget =>
            subst_vars
            cases hforget with
            | mutBorrow htarget _ _ _ _ _ _ _ hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl (Forgettable.of_extendC hforgetInner)
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            have hwhole :
                BCEndableSource D Δ Γ Alpha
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
      subst_vars
      have henv' := henv.append
        (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf.2.2.2.1 hvalid.2.2.2.2.2.2 ?_
      /- (CML-src') of the partner cyclic loan: `cmbToCml` types the retained value at its
         base future type `τ_f`, which has an endable source, directly or through the cover
         by this borrow's ghost `σ_c` (L1), whose source is the borrow's own evidence. -/
      obtain ⟨π_l, vis, α, τ_f, τs, hloan, hty⟩ := hinv.wellFormed.cmbToCml henv
      refine .of_hasType hty (.refl rfl) ?_
      rcases hinv.cmlSource hloan with hs | hcov
      · exact hs
      · have hD := hinv.wellFormed.declsWf
        have hwhole := hevidence.toSource hD hwf hvalid
        have hsσ : BCEndableSource D Δ Γ Alpha σ_c :=
          BCValueEndableSource_mutBorrow_current hD
            (by simpa only [Value.toBC] using hwf.toBC)
            (by simpa only [Value.toBC, BC.Value.Closed] using (hwf.weak hD).toBC_closed)
            (by simpa only [Value.toBC] using hwhole)
        have hcovσ := hcov henv
        rw [SelfCover.covers_eq] at hcovσ
        exact SelfCover.cover_source hD (by simpa using BC.Ctx.Le.refl _)
          (fun η hη => (Finset.mem_inter.mp hη).2) hwf.2.2.2.2.2.1 hsσ hcovσ
  | virtualMutLoan hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.1 hvalid.2.2.1
        (hinv.unkeptChild_endableEvidence henv hwf (.virtualMutLoan rfl rfl))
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
        | forgettable heq hforget =>
            subst_vars
            cases hforget with
            | fakeMutLoan htarget hallow hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hforgetInner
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
        (hinv.unkeptChild_endableEvidence henv hwf (.bot rfl rfl))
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
        | forgettable heq hforget =>
            subst_vars
            cases hforget with
            | shrLoan htarget hallow hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hforgetInner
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
        | forgettable heq hforget =>
            have hforgetTuple := heq.symm ▸ hforget
            have hforgetComponent :=
              hforgetTuple.tuple_get index hi
            rw [hget] at hforgetComponent
            exact .forgettable rfl hforgetComponent
        | source heq hsource =>
            have hsourceTuple :
                BCEndableSource D Δ Γ Alpha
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
  | @fieldAdt _ _ component T n consFlag αs τs values ηs τ_h_0? index _ Q
      hvalue hlookup hP hinner ih =>
      subst hvalue
      have henv' := henv.append
        (Read.fieldAdt rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hwfComponent := Values.WellFormed.get hwf.1 index hi
      have hvalidFields : Values.AllValidLifetimes Γ values := by
        cases αs with
        | none =>
            simp only [Value.AllValidLifetimes] at hvalid
            exact hvalid.1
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
                (Value.adt T n consFlag αs τs values ηs τ_h_0?).Endable
                  D Δ (Γ.killSet Alpha) :=
              heq.symm ▸ hend
            cases consFlag with
            | false =>
                simp only [Value.Endable] at hendAdt
                obtain ⟨lfts, he, hendBC⟩ := hendAdt
                subst αs
                have hvalid_u := hvalid
                simp only [Value.AllValidLifetimes] at hvalid_u
                have hlive : (BC.Value.adt T lfts τs).AllValidLifetimes Γ := by
                  refine BC.Value.AllValidLifetimes_adt.mpr ⟨fun α hα => ?_, hvalid_u.2.1⟩
                  rw [coeLft_eq_map] at hα
                  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
                  exact BC.LftLiveOptV_ofOpt.mpr (hvalid_u.1 a ha)
                refine .source rfl ?_
                simpa only [hget] using
                  BCValueEndableSource_foldedAdt_field hinv.wellFormed.declsWf hwf rfl hi
                    (BCValueEndableSource_of_endable hendBC hlive)
                    (BC.Values.LC_iff.mpr (fun τ hτ => (hwf.2.1 τ hτ).closed))
                    (hinv.listsLive henv)
            | true =>
                simp only [Value.Endable] at hendAdt
                exact .endable rfl
                  (by
                    have hcomponent :=
                      hendAdt values[index] (List.getElem_mem hi)
                    rwa [hget] at hcomponent)
        | forgettable heq hforget =>
            have hforgetAdt := heq.symm ▸ hforget
            have hcomponent :=
              Forgettable.adt_get hforgetAdt index hi
            rw [hget] at hcomponent
            exact .forgettable rfl hcomponent
        | source heq hsource =>
            have hsourceAdt :
                BCEndableSource D Δ Γ Alpha
                  (Value.adt T n consFlag αs τs values ηs τ_h_0?).toBC :=
              heq.symm ▸ hsource
            refine .source rfl ?_
            have hunfold :
                consFlag = true →
                  BCEndableSource D Δ Γ Alpha component.toBC := by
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
                    obtain ⟨-, -, T_d, hd, hshape, -⟩ := hwf
                    simp at hshape
                | some lfts =>
                    simp only [Value.toBC] at hsourceAdt
                    simpa only [hget] using
                      BCValueEndableSource_foldedAdt_field
                        hinv.wellFormed.declsWf hwf rfl hi hsourceAdt
                        (BC.Values.LC_iff.mpr (fun τ hτ => (hwf.2.1 τ hτ).closed))
                        (hinv.listsLive henv)
            | true => exact hunfold rfl

/-- The endable evidence below a root covered by endable sources
    (`Value.HardCovered`): following the read, the first endable source met gives the
    evidence, which `read_endableEvidence` carries down to the target; the target cannot
    be met before, since its head has a dying hard lifetime. Below an unkept child, which
    `HardCovered` exempts, the evidence comes from `unkeptChild_endableEvidence`. -/
private theorem Env.ReorgInvariant.hardCovered_endableEvidence {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {P : PathElems} :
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
        | ifThenElse _ hP => cases hP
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
          exact hinv.read_endableEvidence henv
            (Env.wellFormed_read_at hinv.wellFormed.bindingsWf henv hinv.wellFormed.declsWf)
            (hinv.allValid.read henv)
            (.source rfl (Or.inl ⟨∅, _, hsub, hend,
              hvalid.mono (fun _ h => (Finset.mem_filter.mp h).1)⟩)) hread
      | node _ hch =>
          have hc' := henv.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
          by_cases hu : Value.UnkeptChild root e c
          · exact hinv.read_endableEvidence hc'
              (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hc' hinv.wellFormed.declsWf)
              (hinv.allValid.read hc')
              (hinv.unkeptChild_endableEvidence henv
                (Env.wellFormed_read_at hinv.wellFormed.bindingsWf henv hinv.wellFormed.declsWf)
                hu) hrest
          · exact ih hc' (hch e c hc hu) hrest hhard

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
    Reads outside the current frame go through
    `Env.ReorgInvariant.envRead_endableEvidence_framing`. The `anonDroppable` field is a
    whole-environment invariant and needs no such restriction. -/
private theorem Env.ReorgInvariant.envRead_endableEvidence {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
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
          · exact hinv.read_endableEvidence hrootRead hrootWf hrootValid (.endable rfl hend)
              hinner
          · exact absurd (hnh.read hinner).hardHeadLive hhard
          · exact hinv.hardCovered_endableEvidence hrootRead hcov hinner hhard
      | anon =>
          have hanon : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω :=
            hinv.anonDroppable
          exact hinv.read_endableEvidence hrootRead hrootWf hrootValid
            (.forgettable rfl (hanon (b := .anon) (v := root) hmem rfl)) hinner

/-- **B1: the endable evidence available at a read of any frame** (the framing-rule
    replacement of `envRead_endableEvidence`, without `hcur`). Outside the current frame, an
    anonymous root is `Forgettable` by `Env.ReorgInvariant.anonDroppable`; for a named root,
    the read leaves the descent of `inits_kept` (`hcases`, given by `Env.dyingTarget_cases_*`),
    so it crosses an entry `Value.UnkeptChild` whose child has evidence from the entry's local
    well-formedness (`unkeptChild_endableEvidence`), carried down by `read_endableEvidence`. -/
private theorem Env.ReorgInvariant.envRead_endableEvidence_framing {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {target : Value}
    (htarget : EnvRead Ω π target)
    (hcases : π.pos < Ω.curFrame.bindings.length ∨
      ∃ b root, Ω.bindings[π.pos]? = some (b, root) ∧
        (b = .anon ∨ ¬ Value.KeptPath root π.projs target))
    (hhard : ¬ target.HardHeadLive (Γ.killSet Alpha)) :
    target.EndableEvidence D Δ Γ Alpha := by
  rcases hcases with hcur | ⟨b, root, hget, hb⟩
  · exact hinv.envRead_endableEvidence htarget hcur hhard
  · cases htarget with
    | @base root' hlook hinner =>
        have hlook' : Ω.lookup π.pos = some root := by
          simp only [Env.lookup, hget, Option.map_some]
        rw [hlook'] at hlook
        injection hlook with hroot
        subst root'
        have hmem : (b, root) ∈ Ω.bindings := List.mem_of_getElem? hget
        have hrootRead : EnvRead Ω ⟨π.pos, []⟩ root := .base hlook' (.base rfl rfl)
        rcases hb with hanon | hnk
        · subst hanon
          exact hinv.read_endableEvidence hrootRead
            (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hrootRead hinv.wellFormed.declsWf)
            (hinv.allValid.read hrootRead)
            (.forgettable rfl (hinv.anonDroppable (b := .anon) (v := root) hmem rfl)) hinner
        · rcases Read.keptPath_or_unkept hinner with hk | ⟨Q, R, e, u, c, -, hk, hu, hr⟩
          · exact absurd hk hnk
          · have hu' : EnvRead Ω ⟨π.pos, Q⟩ u := .base hlook' hk.read
            have hc' := hu'.append hu.read
            exact hinv.read_endableEvidence hc'
              (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hc' hinv.wellFormed.declsWf)
              (hinv.allValid.read hc')
              (hinv.unkeptChild_endableEvidence hu'
                (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hu' hinv.wellFormed.declsWf)
                hu) hr

/-- `envRead_endableEvidence_framing` at a mutable borrow whose initial lifetime dies. -/
private theorem Env.ReorgInvariant.mutBorrow_endableEvidence_framing {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hkept : Env.OuterFramesInitsKept Γ Ω)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {v : Value} (hread : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hα₀ : ¬ BC.LftLive (Γ.killSet Alpha) α₀)
    (hhard : ¬ (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).HardHeadLive (Γ.killSet Alpha)) :
    (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).EndableEvidence D Δ Γ Alpha :=
  hinv.envRead_endableEvidence_framing hread
    (Env.dyingTarget_cases_mutBorrow hinv.group hinv.hiddenKillLive hkept hinv.hiddenListsWf
      hread hα₀) hhard

/-- `envRead_endableEvidence_framing` at a mutable loan whose initial lifetime dies. -/
private theorem Env.ReorgInvariant.mutLoan_endableEvidence_framing {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hkept : Env.OuterFramesInitsKept Γ Ω)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value} (hread : EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs))
    (hα₀ : ¬ BC.LftLive (Γ.killSet Alpha) α₀)
    (hhard : ¬ (Value.mutLoan vis ℓ α₀ α τ_f τs).HardHeadLive (Γ.killSet Alpha)) :
    (Value.mutLoan vis ℓ α₀ α τ_f τs).EndableEvidence D Δ Γ Alpha :=
  hinv.envRead_endableEvidence_framing hread
    (Env.dyingTarget_cases_mutLoan hinv.group hinv.hiddenKillLive hkept hinv.hiddenListsWf
      hread hα₀) hhard

private theorem Env.ReorgInvariant.envRead_endableTargetFact {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {target : Value} {ℓ : LoanId}
    (htarget : EnvRead Ω π target)
    (hcases : π.pos < Ω.curFrame.bindings.length ∨
      ∃ b root, Ω.bindings[π.pos]? = some (b, root) ∧
        (b = .anon ∨ ¬ Value.KeptPath root π.projs target))
    (hhard : ¬ target.HardHeadLive (Γ.killSet Alpha))
    (hshape : EndableTargetShape ℓ target) :
    EndableTargetFact D Δ Γ Alpha ℓ target :=
  (hinv.envRead_endableEvidence_framing htarget hcases hhard).targetFact hinv.wellFormed.declsWf
    (Env.wellFormed_read_at hinv.wellFormed.bindingsWf htarget hinv.wellFormed.declsWf)
    (hinv.allValid.read htarget) hshape

private theorem Env.ReorgInvariant.endableEvidence_of_deadReal {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {v : Value} {a : Lifetime} (hr : EnvRead Ω π v)
    (hd : BC.LftDead (Γ.killSet Alpha) (some a))
    (hcases : π.pos < Ω.curFrame.bindings.length ∨
      ∃ b root, Ω.bindings[π.pos]? = some (b, root) ∧
        (b = .anon ∨ ¬ Value.KeptPath root π.projs v))
    (hnh : v.HardHeadLive (Γ.killSet Alpha) → BC.LftLive (Γ.killSet Alpha) a) :
    v.EndableEvidence D Δ Γ Alpha :=
  hinv.envRead_endableEvidence_framing hr hcases (fun h => hd.not_live (hnh h))

private theorem Env.ReorgInvariant.pending_resLoan_current {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β : Option Lifetime}
    {α : Option Lifetime} {p f : BC.Value} {ts : List BC.Value} {current : Value}
    (hr : EnvRead Ω π (.resLoan res ℓ α₀ α p current vis β₀ β f ts))
    (hd : BC.LftDead (Γ.killSet Alpha) (some α₀)) :
    HasType D Δ (Γ.killSet Alpha) ∅ current p ∧
      Forgettable D Δ (Γ.killSet Alpha) ∅ true current := by
  have hDw := hinv.wellFormed.declsWf
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf
  cases res with
  | false => exact (hw.2.2.2.2.2.2.2.1 rfl).2
  | true =>
      have he := hinv.endableEvidence_of_deadReal hr hd
        (Env.dyingTarget_cases hinv.group hinv.hiddenKillLive hinv.outerKept hinv.hiddenListsWf hr
          (fun _ hY => hY.resLoan_inv.1) hd.not_live) (fun h => h.1)
      have hs := he.toSource hinv.wellFormed.declsWf hw (hinv.allValid.read hr)
      have hs' : BCEndableSource D Δ Γ Alpha
          (.resLoan α p current.toBC β (latestFuture f ts)) := by
        simpa only [Value.toBC] using hs
      obtain ⟨ht, hf⟩ := (hs'.deadBorrow hinv.wellFormed.declsWf
        (by simpa only [Value.toBC] using (hw.weak hDw).toBCWF)
        (by simpa only [Value.toBC] using (hw.weak hDw).toBC_closed)).1 (by rw [BC.LftVar.toFree?_monadLift]; exact .leDead hd hw.1)
      exact ⟨ht, transportForgettableBackward_of_listsFree hinv.wellFormed.declsWf
        (hw.2.2.2.1.to_empty_alpha (fun _ h => BC.LftSet.dead_of_mem_filterLe hd h))
        (hinv.allValid.read hr).2.2.2.2.1
        ((hinv.hiddenListsWf.listsFree_killSet Alpha hr).of_subset Value.hiddenLists_resLoan.ge)
        rfl hf⟩

private theorem Env.ReorgInvariant.pending_resBorrow_return {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω π (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f))
    (hd : BC.LftDead (Γ.killSet Alpha) (some β₀)) :
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ (latestFuture p ts) f := by
  have hDw := hinv.wellFormed.declsWf
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf
  have he := hinv.endableEvidence_of_deadReal hr hd
    (Env.dyingTarget_cases hinv.group hinv.hiddenKillLive hinv.outerKept hinv.hiddenListsWf hr
      (fun _ hY => hY.resBorrow_inv.2) hd.not_live) (fun h => h.2.2)
  have hs := he.toSource hinv.wellFormed.declsWf hw (hinv.allValid.read hr)
  cases res_b with
  | false =>
      have hs' : BCEndableSource D Δ Γ Alpha
          (.mutBorrow β f (latestFuture p ts)) := by
        simpa only [Value.toBC] using hs
      exact hs'.deadBorrow hinv.wellFormed.declsWf
        (by simpa only [Value.toBC] using (hw.weak hDw).toBCWF)
        (by simpa only [Value.toBC] using (hw.weak hDw).toBC_closed) (by rw [BC.LftVar.toFree?_monadLift]; exact .leDead hd hw.2.1)
  | true =>
      have hs' : BCEndableSource D Δ Γ Alpha
          (.resBorrow (some α) (latestFuture p ts) β f) := by
        simpa only [Value.toBC] using hs
      exact hs'.deadBorrow hinv.wellFormed.declsWf
        (by simpa only [Value.toBC] using (hw.weak hDw).toBCWF)
        (by simpa only [Value.toBC] using (hw.weak hDw).toBC_closed) (by rw [BC.LftVar.toFree?_monadLift]; exact .leDead hd hw.2.1)

private theorem Env.ReorgInvariant.pending_cyclicResBorrow_return {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts))
    (hd : BC.LftDead (Γ.killSet Alpha) (some β₀)) :
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ (latestFuture p ts) f := by
  have hDw := hinv.wellFormed.declsWf
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf
  have he := hinv.endableEvidence_of_deadReal hr hd
    (hinv.outerCycleTargetsUnkept.framingWritePos hr (by simp)).dyingCases (fun h => h)
  have hs := he.toSource hinv.wellFormed.declsWf hw (hinv.allValid.read hr)
  have hs' : BCEndableSource D Δ Γ Alpha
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
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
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
  have htarget :=
    hinv.envRead_endableTargetFact hread
      (Env.dyingTarget_cases_mutBorrow hinv.group hinv.hiddenKillLive hinv.outerKept
        hinv.hiddenListsWf hread hα₀) (fun h => hα₀ h)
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
  exact BC.Subtype.trans hpromise hrelated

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
          Forgettable D Δ (Γ.killSet Alpha) ∅ true current) →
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
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω π (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f))
    (hd : BC.LftDead (Γ.killSet Alpha) (some α₀)) : Env.HardReady D Δ Γ Alpha Ω := by
  refine .resBorrow hr hd ?_ (hinv.pending_resBorrow_return hr)
  intro π_l res vis α_l β_l p_l f_l ts_l current hloan
  obtain ⟨π_l', res', vis', α_l', β_l', p_l', f_l', ts_l', current', hloan', hp, hf⟩ :=
    hinv.wellFormed.rbToRl hr
  have hpath := hinv.wellFormed.loanUnique hloan hloan' rfl rfl
  subst π_l'
  cases hloan.det hloan'
  obtain ⟨ht, hf⟩ := hinv.pending_resLoan_current hloan hd
  exact ⟨BC.Subtype.trans ht hp, hf⟩

private theorem Env.ReorgInvariant.ready_cyclicResBorrow {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts))
    (hd : BC.LftDead (Γ.killSet Alpha) (some β₀)) : Env.HardReady D Δ Γ Alpha Ω :=
  .cyclicResBorrow hr hd (hinv.pending_cyclicResBorrow_return hr hd)

private theorem Env.ReorgInvariant.ready_of_hardMutBorrowSet {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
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
    hinv.pending_mutBorrow_hasFutureType hborrow hα₀ hloan)

private theorem Env.ReorgInvariant.exists_hardReady {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hpos : 0 < Ω.hardCountIn (Γ.killSet Alpha)) :
    Env.HardReady D Δ Γ Alpha Ω := by
  by_cases hne : (Ω.hardMutBorrowSetFor (Γ.killSet Alpha)).Nonempty
  · exact hinv.ready_of_hardMutBorrowSet hne
  · obtain ⟨π, r, hread, hhead, hinner⟩ :=
      Env.hardCount_pos_ready_read hpos
    cases hhead with
    | resBorrow hr hpending =>
        subst hr
        have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
        refine hinv.ready_resBorrow hread (.mem ?_)
        intro hl
        exact hpending ⟨hl, hw.1.live hl, hw.2.2.1.live hl⟩
    | resLoan hr hpending =>
        subst hr
        have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
        obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hborrow, hp, hf⟩ :=
          hinv.wellFormed.rlToRb hread
        refine hinv.ready_resBorrow hborrow (.mem ?_)
        intro hl
        have hβ₀ := hw.2.2.1.live hl
        obtain ⟨β, he, hβ⟩ := hw.2.1.live_right _ rfl hβ₀
        refine hpending ⟨hl, hβ₀, ?_⟩
        rw [he]
        exact hβ
    | cyclicResBorrow hr hpending =>
        subst hr
        exact hinv.ready_cyclicResBorrow hread (.mem hpending)
    | cyclicResLoan hr hpending =>
        subst hr
        have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
        obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hborrow, ht, hf⟩ :=
          hinv.wellFormed.crlToCrb hread
        refine hinv.ready_cyclicResBorrow hborrow (.mem ?_)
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
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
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
          exact hinv.resBorrow_activate_paired_checked hnosb hloan hborrow hinnerBorrow
            hdead hinnerDead hcurrent hfuture hp_i hf_i hnh hb₀ hb_l
            houterPos hinnerLoanPos hinnerBorrowPos
        case neg =>
          obtain ⟨Ω₁, Ω₂, returned, hseq, hto, hw, hl, hlinks, hwLoan, hwBorrow, hstep, hstrict, htarget⟩ :=
            hinv.resBorrow_activation_step hloan hborrow hdead hdisj hcurrent
          have hnosb₂ : Ω₂.NoHardShrBorrow (Γ.killSet Alpha) :=
            Env.resBorrow_activation_noHardShr hloan hlinks hwLoan hwBorrow hnosb
          have hlocal := hinv.resBorrow_activation_local hloan hborrow hdead hdisj hw hto hl
            (hinv.hiddenListsWf.listsFree_killSet_of_kept Alpha
              (hloan.append (.resLoan rfl rfl (.base rfl rfl))) (hseq.listsKept rfl))
            hwLoan hwBorrow
          refine ⟨Ω₂, ReorgEnd.Checked.single hinv hstep,
            ?_, hnosb₂, hstrict, htarget⟩
          have hlLoan := hinv.allValid.read hloan
          have hlBorrow := hinv.allValid.read hborrow
          have hwCurrent := (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf).2.2.2.1
          have hlCurrentBC : current.toBC.AllValidLifetimes Γ :=
            toBC_allLive (hwCurrent.weak hinv.wellFormed.declsWf) hlLoan.2.2.2.2.1 rfl
          have hl₁ := hwLoan.allValid hinv.allValid hloan (Value.resLoan_activated_lifetimes hlLoan hlCurrentBC)
          have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
          have hl₂ := hwBorrow.allValid hl₁ hb₁ (Value.resBorrow_activated_lifetimes hlBorrow hl)
          obtain ⟨hview₂, hkept₂, hcyc₂⟩ := Env.dying₂_framing hinv.group hinv.hiddenKillLive
            hinv.outerView hinv.outerKept hinv.outerCycleTargetsUnkept hinv.hiddenListsWf
            hloan (fun _ hY => hY.resLoan_inv.1) hdead.not_live hwLoan
            (Value.activationLoan_hiddenLists _ _ _ _ _ _ _ _ _ _ _)
            hb₁ (fun _ hY => hY.resBorrow_inv.1) hdead.not_live hwBorrow (by
              have hcurRead : EnvRead Ω (π_l ++ [PathElem.loan]) current :=
                hloan.append (.resLoan rfl rfl (.base rfl rfl))
              have hret := ((hseq.listsKept rfl) (hinv.hiddenListsWf.2.read hcurRead).1).2.trans
                hcurRead.hiddenLists_subset
              cases res_b with
              | false =>
                  rw [if_neg (by simp), Value.hiddenLists_mutBorrow]
                  exact hret
              | true =>
                  rw [if_pos rfl, Value.hiddenLists_activatedResBorrow, Value.hiddenLists_mutBorrow]
                  exact hret)
          suffices hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω₂ true by
            exact
              { hiddenLive := hinv.hiddenLive
                hiddenKillLive := hinv.hiddenKillLive
                group := hinv.group
                endable := hlocal.endable
                allValid := hl₂
                outerView := hview₂
                outerKept := hkept₂
                bcEnd := ⟨Ω₂.toBC, rfl, htarget⟩
                wellFormed := hwf
                anonDroppable := hlocal.anonDroppable
                outerCycleTargetsUnkept := hcyc₂
                cyclicResPairsUnderVar := Env.CyclicResPairsUnderVar.transfer_two_writes
                  hinv.cyclicResPairsUnderVar hinv.wellFormed hwf hloan hwLoan hb₁ hwBorrow
                  (hinv.wellFormed.envRead_no_var_of_not_frozen hloan
                    (fun hf => hdead.not_live (LftCtx.killSet_hiddenFrozen_live hf.1)))
                  (hinv.wellFormed.envRead_no_var_of_not_frozen hborrow
                    (fun hf => hdead.not_live (LftCtx.killSet_hiddenFrozen_live hf.1)))
                  (by simp only [Value.activationMutLoan, Value.reservedFutureView,
                        apply_ite Call.varPayloads, Call.varPayloads, ite_self])
                  (by simp only [Call.varPayloads])
                  (by simpa only [apply_ite Call.varPayloads, Call.varPayloads, ite_self]
                        using Call.sequence_varPayloads hseq)
                borrowDepAcyclic := hstep.borrowDepAcyclic hinv.borrowDepAcyclic
                hiddenListsWf := ⟨hinv.hiddenListsWf.1, hinv.hiddenListsWf.2.giveBack (π_b := π_l)
                  (hloan.append (.resLoan rfl rfl (.base rfl rfl))) ⟨rfl, List.prefix_append _ _⟩
                  hwLoan (Value.activationLoan_hiddenLists _ _ _ _ _ _ _ _ _ _ _) hwBorrow (by
                    cases res_b with
                    | false =>
                        simpa only [Bool.false_eq_true, ↓reduceIte] using
                          (hseq.listsKept rfl).mutBorrow_right _ _ _ _ _
                    | true =>
                        simpa only [↓reduceIte] using
                          ((hseq.listsKept rfl).mutBorrow_right _ _ _ _ _).activatedResBorrow_right
                            _ _ _ _)⟩
                cmlSource := Env.CmlCoverSource.transfer_ghosts hinv.cmlSource hinv.wellFormed
                  (Env.activateReserved_cmlGhostsFrom hloan hborrow hdisj hlinks hto hwLoan
                    hwBorrow (hseq.cmbGhostOrigins rfl)
                    (fun q hq => (hinv.wellFormed.bindingsWf q hq).weak hinv.wellFormed.declsWf)) }
          have hlocal₁ := hinv.resBorrow_activation_loan_local hloan hdead hwLoan
          exact Env.activateReserved_wellFormed hinv.wellFormed hloan hborrow hdisj hlinks
            hwLoan hwBorrow hlocal₁.bindingsWf hlocal.bindingsWf
            hdead hcurrent hfuture hseq hw hto hnosb
      · obtain ⟨Ω', cut, hwrite, hlocal, hto, houterWrite, hstep, hstrict, htarget⟩ :=
          hinv.resBorrow_cyclic_step hloan hinner hdead
        have hnosb' : Ω'.NoHardShrBorrow (Γ.killSet Alpha) :=
          Env.resBorrow_cyclic_noHardShr hloan hwrite houterWrite hnosb
        have hforgetCut := hlocal.forgettable ForgetSide.inside hforgetCurrent
        have hlLoan := hinv.allValid.read hloan
        have hlBorrow := hinv.allValid.read hborrow
        have hlCut : cut.AllValidLifetimes Γ :=
          hlLoan.2.2.2.2.1.write hwrite (Value.resBorrow_cyclic_lifetimes hlBorrow)
        have hkeptCut : Value.ListsKept current cut := hwrite.listsKept_of_empty (by
          cases res_b with
          | false =>
              simpa only [Bool.false_eq_true, ↓reduceIte] using
                Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))))))))
          | true =>
              simpa only [↓reduceIte, Value.hiddenLists_activatedResBorrow] using
                Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)))))))))
        have hlocal' := hinv.resBorrow_cyclic_local hloan hdead hlocal.wellFormed hto
          hforgetCut hlCut hkeptCut houterWrite
        refine ⟨Ω', ReorgEnd.Checked.single hinv hstep,
          ?_, hnosb', hstrict, htarget⟩
        have hlCutBC : cut.toBC.AllValidLifetimes Γ :=
          toBC_allLive (hlocal.wellFormed.weak hinv.wellFormed.declsWf) hlCut rfl
        have hlOut := houterWrite.allValid hinv.allValid hloan
          (Value.resLoan_cyclic_lifetimes hlLoan hlCut hlCutBC)
        have hpos : Env.FramingWritePos Ω π_l :=
          Env.framingWritePos_of_dying hinv.group hinv.hiddenKillLive hinv.outerKept
            hinv.hiddenListsWf hloan (fun _ hY => hY.resLoan_inv.1) hdead.not_live
        obtain ⟨hlw', hnewLists⟩ := hinv.hiddenListsWf.2.write_kept_lists hloan houterWrite
          (Value.ListsKept.resLoan_left
                  (hkeptCut.activationCyclic_right _ _ _ _ _ _ _ _ _ _ _ _))
        suffices hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω' true by
          exact
            { hiddenLive := hinv.hiddenLive
              hiddenKillLive := hinv.hiddenKillLive
              group := hinv.group
              endable := hlocal'.endable
              allValid := hlOut
              outerView := hinv.outerView.envWrite_framing houterWrite hnewLists hpos
              outerKept := hinv.outerKept.envWrite_framing houterWrite hnewLists hpos
              bcEnd := ⟨Ω'.toBC, rfl, htarget⟩
              wellFormed := hwf
              anonDroppable := hlocal'.anonDroppable
              outerCycleTargetsUnkept := hinv.outerCycleTargetsUnkept.envWrite_framing houterWrite hpos
              cyclicResPairsUnderVar := Env.CyclicResPairsUnderVar.envWrite_no_var
                hinv.cyclicResPairsUnderVar hinv.wellFormed hwf hloan houterWrite
                (hinv.wellFormed.envRead_no_var_of_not_frozen hloan
                  (fun hf => hdead.not_live (LftCtx.killSet_hiddenFrozen_live hf.1)))
                (by
                  have he := hwrite.varPayloads_eq_of_no_var hinner
                    (hinv.wellFormed.read_no_var_of_not_frozen
                      (hloan.append (.resLoan rfl rfl (.base rfl rfl))) hinner
                      (fun hf => hdead.not_live (LftCtx.killSet_hiddenFrozen_live hf.1)))
                    (by simp only [apply_ite Call.varPayloads, Call.varPayloads, ite_self])
                  simpa only [Value.activationCyclicResLoan, Value.reservedFutureView,
                    apply_ite Call.varPayloads, Call.varPayloads, ite_self] using he)
              borrowDepAcyclic := hstep.borrowDepAcyclic hinv.borrowDepAcyclic
              hiddenListsWf := ⟨hinv.hiddenListsWf.1, hlw'⟩
              cmlSource := Env.CmlCoverSource.transfer_ghosts hinv.cmlSource hinv.wellFormed
                (Env.activateCyclic_cmlGhostsFrom hloan hinner hwrite hto houterWrite) }
        exact Env.activateCyclic_wellFormed hinv.wellFormed hloan hinner hwrite hto houterWrite
          hlocal.wellFormed hlocal'.bindingsWf hdead hcurrent hfuture hforgetCurrent hnosb hlCut
          (hinv.hiddenListsWf.listsFree_killSet_of_kept Alpha
            (hloan.append (.resLoan rfl rfl (.base rfl rfl))) hkeptCut)
  | @cyclicResBorrow π_b ℓ Α_c β₀ β_b f_b_0 f_b p ts_b hborrow hdead hreturn =>
      obtain ⟨π_l, vis, β_l, f_l, ts_l, current, hloan, hcurrent, hfuture⟩ :=
        hinv.wellFormed.crbToCrl hborrow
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
            hwF, hlF, hlinksP, hlinksF, hmass, hcutMass, hkeptF, hghostF⟩ :=
          hinv.prepare_cyclicResBorrow_return hloan hinner hcurrent hfuture hdead hreturn
        obtain ⟨Ω', β'_l, hβ, houterWrite, hstep, hstrict, htarget⟩ :=
          hinv.cyclicResBorrow_return_step hloan hinner hdead hwrite hseqP hseqF htoF
            (lt_of_le_of_lt hmass hcutMass)
        have hnosb' : Ω'.NoHardShrBorrow (Γ.killSet Alpha) :=
          Env.cyclicResBorrow_return_noHardShrBorrow hloan hwrite hlinksP hlinksF houterWrite hnosb
        refine ⟨Ω', ReorgEnd.Checked.single hinv hstep,
          ?_, hnosb', hstrict, htarget⟩
        have hlocal := hinv.preserve_cyclicResBorrow_return_local hloan hdead hβ htoF hwF hlF
          hkeptF houterWrite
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
        have hpos : Env.FramingWritePos Ω π_l :=
          Env.framingWritePos_of_dying hinv.group hinv.hiddenKillLive hinv.outerKept
            hinv.hiddenListsWf hloan (fun _ hY => hY.cyclicResLoan_inv) hdead.not_live
        obtain ⟨hlw', hnewLists⟩ := hinv.hiddenListsWf.2.write_kept_lists hloan houterWrite
          (Value.ListsKept.cyclicResLoan_left (by
                  cases vis with
                  | false => simpa only [Bool.false_eq_true, ↓reduceIte] using hkeptF
                  | true => simpa only [↓reduceIte] using hkeptF.fakeMutLoan_right β'_l))
        suffices hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω' true by
          exact
            { hiddenLive := hinv.hiddenLive
              hiddenKillLive := hinv.hiddenKillLive
              group := hinv.group
              endable := hlocal.endable
              allValid := houterWrite.allValid hinv.allValid hloan hlNew
              outerView := hinv.outerView.envWrite_framing houterWrite hnewLists hpos
              outerKept := hinv.outerKept.envWrite_framing houterWrite hnewLists hpos
              bcEnd := ⟨Ω'.toBC, rfl, htarget⟩
              wellFormed := hwf
              anonDroppable := hlocal.anonDroppable
              outerCycleTargetsUnkept := hinv.outerCycleTargetsUnkept.envWrite_framing houterWrite hpos
              cyclicResPairsUnderVar := Env.CyclicResPairsUnderVar.envWrite_no_var
                hinv.cyclicResPairsUnderVar hinv.wellFormed hwf hloan houterWrite
                (hinv.wellFormed.envRead_no_var_of_not_frozen hloan
                  (fun hf => hdead.not_live (LftCtx.killSet_hiddenFrozen_live hf.1)))
                (by
                  have he := hwrite.varPayloads_eq_of_no_var hinner
                    (hinv.wellFormed.read_no_var_of_not_frozen
                      (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl))) hinner
                      (fun hf => hdead.not_live (LftCtx.killSet_hiddenFrozen_live hf.1)))
                    (by simp only [Call.varPayloads])
                  have hs := (Call.sequence_varPayloads hseqF).trans
                    ((Call.sequence_varPayloads hseqP).trans he)
                  cases vis with
                  | false | true =>
                      simpa only [Bool.false_eq_true, ↓reduceIte, Call.varPayloads] using hs)
              borrowDepAcyclic := hstep.borrowDepAcyclic hinv.borrowDepAcyclic
              hiddenListsWf := ⟨hinv.hiddenListsWf.1, hlw'⟩
              cmlSource := Env.CmlCoverSource.transfer_ghosts hinv.cmlSource hinv.wellFormed
                (Env.returnReserved_cmlGhostsFrom hloan hinner hwrite (hlinksP.compose hlinksF)
                  houterWrite
                  (by
                    have hwBorrow := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow
                      hinv.wellFormed.declsWf
                    simp only [Value.toBC]
                    exact .mutBorrow rfl rfl (.deadLe (.leDead hdead hwBorrow.1)) (.refl rfl)
                      (.refl rfl))
                  hghostF (Env.AnnotationsWf.of_wellFormed hinv.wellFormed.bindingsWf)) }
        have hlinks := hlinksP.compose hlinksF
        have hwBorrow := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
        have hβDead : BC.LftDead (Γ.killSet Alpha) β_b := .leDead hdead hwBorrow.1
        have hbackCut : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.deadMutBorrow none f_b_0 f_b p (latestFuture p ts_b)).toBC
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
        have hreserved := Env.returnReserved_reservedPairs hloan hinner hwrite hlinks houterWrite
          hbackCut hbackRoot hinv.wellFormed
        have hcutShared : cut.SharedLoanUnique :=
          Env.returnReserved_cut_sharedLoanUnique hloan hwrite hinv.wellFormed
        have hreturnedShared : v_f.SharedLoanUnique :=
          hseqF.sharedLoanUnique (hseqP.sharedLoanUnique hcutShared)
        have htypeF : HasType D Δ (Γ.killSet Alpha) ∅ v_p f_l := by
          unfold HasType
          rw [htoP]
          exact BC.Subtype.trans hreturn hfuture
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
              hbackCut hbackRoot hinv.wellFormed
            cmbToCml := Env.returnReserved_cmbToCml hloan hinner hwrite hlinks houterWrite
              hbackCut hbackRoot hinv.wellFormed
            rlToRb := hreserved.rlToRb
            rbToRl := hreserved.rbToRl
            crlToCrb := hreserved.crlToCrb
            crbToCrl := hreserved.crbToCrl
            loanUnique := Env.returnReserved_loanUnique hloan hwrite hlinks houterWrite
              hinv.wellFormed hreturnedShared
            borrowUnique := Env.returnReserved_borrowUnique hloan hwrite hlinks houterWrite hinv.wellFormed
            sbToSl := Env.returnReserved_sbToSl hinv.wellFormed hloan hinner hwrite hcut.wellFormed
              hseqP hseqF htoF hwF hdead houterWrite hlocal.bindingsWf hnosb }
  | shrBorrow hread hα₀ =>
      exact (hα₀ (hnosb hread)).elim
  | virtualMutLoan hread hα₀ hhard =>
      obtain ⟨Ω', v, α, hsteps, hread',
          hvalid, hnone, hlt, htarget, hinv', hnosb'⟩ :=
        hinv.end_virtualMutLoan_dead_checked hread (.mem hα₀) hhard hnosb
      exact ⟨Ω', hsteps, hinv', hnosb', hlt, htarget⟩
  | @mutBorrow π_b ℓ α₀ α τ_p_0 τ_p v hread hα₀ hfuture =>
      /- The base future type of the loan has an endable source: the loan is read with the
         endable evidence of the framing rule (`envRead_endableTargetFact`), since `α₀` is
         dead. -/
      have hsource : ∀ {vis : Bool} {π_l : Path} {α_l : Lifetime}
          {τ_f : BC.Value} {τs : List BC.Value},
          EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
          ¬ Path.Disjoint π_l π_b → BCEndableSource D Δ Γ Alpha τ_f := by
        intro vis π_l α_l τ_f τs hloan _
        rcases hinv.envRead_endableTargetFact hloan
            (Env.dyingTarget_cases_mutLoan hinv.group hinv.hiddenKillLive hinv.outerKept
              hinv.hiddenListsWf hloan hα₀) (fun h => hα₀ h.1)
            (Or.inr ⟨vis, α₀, α_l, τ_f, τs, rfl⟩) with
          ⟨_, _, _, _, _, heq, _⟩ | ⟨_, _, _, _, _, heq, hs⟩
        · simp at heq
        · injection heq
          subst_vars
          exact hs
      rcases hinv.end_mutBorrow_dead_checked hread (.mem hα₀) hfuture hsource hnosb with
        ⟨π_l, Ω', v, α, τ_p_0, τ_p, τ_c_0, τ_c,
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
      obtain ⟨hinv', hnosb'⟩ := hinv.preserve_simple hnosb hstep
      obtain ⟨Ω_r, hto, hend⟩ := hinv.bcEnd
      rw [← hto] at hend
      refine ⟨Ω', ReorgEnd.Checked.single hinv hstep.toDirect,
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
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha)) :
    ∃ Ω',
      ReorgEnd D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) ∧
      Ω'.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) ∧
      BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r := by
  obtain ⟨Ω', hs, hi, hn, hm, ht⟩ := hready.perform_checked hinv hnosb
  exact ⟨Ω', hs.toReorgEnd, hi, hn, hm, ht⟩

theorem Env.ReorgInvariant.runHard_checked {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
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
      have hready := hinv.exists_hardReady hpos
      obtain ⟨Ω₁, hsteps, hinv₁, hnosb₁,
          hlt, htarget⟩ :=
        hready.perform_checked hinv hnosb
      obtain ⟨Ω', hrest, hinv', hnosb', hhard'⟩ :=
        ih (Ω₁.hardCountIn (Γ.killSet Alpha)) (by omega)
          hinv₁ hnosb₁ rfl
      exact ⟨Ω', hsteps.trans hrest,
        hinv', hnosb', hhard'⟩

theorem Env.ReorgInvariant.runHard {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha)) :
    ∃ Ω',
      ReorgEnd D Δ (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) ∧
      Ω'.AllNoHard (Γ.killSet Alpha) := by
  obtain ⟨Ω', hs, hi, hn, hh⟩ := hinv.runHard_checked hnosb
  exact ⟨Ω', hs.toReorgEnd, hi, hn, hh⟩

end BorrowCheck.LLBCA

end
