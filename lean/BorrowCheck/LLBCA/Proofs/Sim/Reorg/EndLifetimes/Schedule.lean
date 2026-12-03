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
public import BorrowCheck.BC.Proofs.Basic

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
    | variants T n τs vs V =>
        simp only [Value.hardCountIn_variants] at hpos
        obtain ⟨i, hi, hcomponent⟩ :=
          Values.hardCount_pos hpos
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf vs[i]) (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp at hsize
            omega) hcomponent rfl
        exact ⟨.field i :: Q, r,
          .fieldVariants rfl (List.getElem?_eq_getElem hi) rfl hr,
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
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α τ_f τs))
    (hpending :
      (¬ BC.LftLive (Γ.kill Alpha) α₀) ∨
      (¬ BC.LftLive (Γ.kill Alpha) α)) :
    ∃ (π_b : Path) (β : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ β τ_p_0 τ_p v) ∧
      (Path.Disjoint π_l π_b ∨
        Path.IsPrefix (π_b ++ [PathElem.deref]) π_l) ∧
      ¬ BC.LftLive (Γ.kill Alpha) α₀ := by
  obtain ⟨π_b, β₀, β, τ_p_0, τ_p, v, hborrow, hrelated⟩ :=
    hinv.wellFormed.mlToMb hloan
  have hfixed : β₀ = α₀ := hrelated.1.symm
  subst β₀
  have hα₀ : ¬ BC.LftLive (Γ.kill Alpha) α₀ := by
    rcases hpending with hα₀ | hα
    · exact hα₀
    · intro hα₀Live
      have hle :=
        (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf).1
      have hαLive : BC.LftLive (Γ.kill Alpha) α :=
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

/-- The arguments of an instantiation of `T_d`: its lifetime arguments are not dead
    in the killed context, its forget-selected type arguments are endable there,
    and all of them are valid and well formed. -/
private def InstArgs
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (T_d : BC.TypeDecl) (αs : List (Option Lifetime)) (τs : List BC.Ty) : Prop :=
  T_d.lifetimes.length = αs.length ∧ T_d.typeVars.length = τs.length ∧
    (∀ i (hi : i < αs.length), ¬ BC.LftDead (Γ.kill Alpha) αs[i]) ∧
    (∀ j (hj : j < τs.length), T_d.varIsForget j = true →
      τs[j].Endable D Δ.toBC (Γ.kill Alpha)) ∧
    (∀ α ∈ αs, BC.LftValid Γ α) ∧ BC.Tys.ValidLifetimes Γ τs ∧
    (∀ v ∈ τs, v.WellFormed D Δ.toBC)

/-- `σ(f)` for a type `f` forgettable in the declaration context of `T_d`, under an
    instantiation `σ` satisfying `InstArgs`: the proof-level form of LLBCα's
    `InstForgettable`, with the validity of `f` and of the arguments. -/
private def BCValueInstForgettable
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (τ : BC.Ty) : Prop :=
  ∃ (T : String) (T_d : BC.TypeDecl) (hc : T_d.Consistent)
    (αs : List (Option Lifetime)) (τs : List BC.Ty)
    (Α_d : BC.LftSet) (inside : Bool) (f : BC.Ty),
    D.HasTypeDecl T T_d ∧ InstArgs D Δ Γ Alpha T_d αs τs ∧
    BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α_d inside f ∧
    f.WellFormed D T_d.tyVarCtx ∧ f.ValidLifetimes (T_d.lftCtx hc) ∧
    f.noEmptyLifetime ∧
    τ = f.substDecl T_d (αs.map BC.LftVar.ofOpt) τs

private def BCValueEndableSource
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (τ : BC.Ty) : Prop :=
  (∃ (Α : BC.LftSet) (τ' : BC.Ty),
    BC.Subtype D Δ.toBC (Γ.kill Alpha) Α τ τ' ∧
    τ'.Endable D Δ.toBC (Γ.kill Alpha) ∧
    τ'.ValidLifetimes Γ) ∨
  (∃ (Α : BC.LftSet) (inside : Bool),
    BC.Forgettable D Δ.toBC (Γ.kill Alpha) Α inside τ) ∨
  ∃ (Α : BC.LftSet) (τ' : BC.Ty),
    BC.Subtype D Δ.toBC (Γ.kill Alpha) Α τ τ' ∧
    BCValueInstForgettable D Δ Γ Alpha τ'


private theorem BC.Tys.ValidLifetimes.of_forall {Γ : BC.LftCtx}
    {τs : List BC.Ty} (h : ∀ τ ∈ τs, τ.ValidLifetimes Γ) :
    BC.Tys.ValidLifetimes Γ τs :=
  BC.Tys.allValid_iff.mpr h

private theorem Values.Endable.get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value}
    (h : Values.Endable D Δ (Γ.kill Alpha) vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].Endable D Δ (Γ.kill Alpha) := by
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
  | virtualMutLoan htarget houter hinner => cases htarget
  | fakeMutLoan htarget hallow hinner => cases htarget
  | shrLoan htarget hallow hinner => cases htarget
  | shrBorrow htarget => cases htarget
  | deadShrBorrow htarget => cases htarget
  | box htarget hinner => cases htarget
  | bot htarget => cases htarget
  | adt | variants =>
      simp only [reduceCtorEq] at *

private theorem Forgettable.adt_get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Ty}
    {values : List Value}
    (h : Forgettable D Δ Γ Α inside
      (.adt T n? cons αs τs values))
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
  | variants htarget => cases htarget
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

private theorem Forgettable.variants_get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {T : String} {n : Nat} {τs : List BC.Ty} {values : List Value}
    {V : List (Option (List BC.Ty))}
    (h : Forgettable D Δ Γ Α inside (.variants T n τs values V))
    (i : Nat) (hi : i < values.length) :
    Forgettable D Δ Γ Α inside values[i] := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | variants htarget hfields _ =>
      injection htarget
      subst_vars
      exact hfields i hi
  | adt htarget => cases htarget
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
private theorem map_toFree?_coe (αs : List (Option Lifetime)) :
    (αs : List (Option BC.LftVar)).map BC.LftVar.toFree? = αs := by
  rw [coeLft_eq_map, List.map_map]
  simp only [Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id']

/-- An endable, live type is its own endable source. -/
private theorem BCValueEndableSource_of_endable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Ty}
    (hend : τ.Endable D Δ.toBC (Γ.kill Alpha)) (hlive : τ.ValidLifetimes Γ) :
    BCValueEndableSource D Δ Γ Alpha τ :=
  Or.inl ⟨∅, τ, .refl, hend, hlive⟩

private theorem BCValueEndableSource_of_forgettable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Ty}
    (h : BC.Forgettable D Δ.toBC (Γ.kill Alpha) Α inside τ) :
    BCValueEndableSource D Δ Γ Alpha τ :=
  Or.inr (Or.inl ⟨Α, inside, h⟩)

/-- An instantiated declaration-forgettable type is its own endable source. -/
private theorem BCValueEndableSource_of_inst {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Ty}
    (h : BCValueInstForgettable D Δ Γ Alpha τ) :
    BCValueEndableSource D Δ Γ Alpha τ :=
  Or.inr (Or.inr ⟨∅, τ, .refl, h⟩)

private theorem BCValueEndableSource_mono {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α₁ : BC.LftSet} {τ₀ τ₁ : BC.Ty}
    (hsub : BC.Subtype D Δ.toBC (Γ.kill Alpha) Α₁ τ₀ τ₁)
    (hsource : BCValueEndableSource D Δ Γ Alpha τ₁) :
    BCValueEndableSource D Δ Γ Alpha τ₀ := by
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
    BC.Ty → Prop
  | .lit _ => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ =>
      BCValueEndableSource D Δ Γ Alpha τ₀ ∧
        BCValueEndableSource D Δ Γ Alpha τ₁
  | .var _ => True
  | .tuple τs =>
      ∀ i (hi : i < τs.length),
        BCValueEndableSource D Δ Γ Alpha τs[i]
  /- `BC.Ty.Endable`'s mutable-borrow clause recurses into the current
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
        (BC.LftDead (Γ.kill Alpha) (BC.LftVar.toFree? α) →
          BCValueEndableSource D Δ Γ Alpha future)
  | .resBorrow _ promise _ _ =>
      BCValueEndableSource D Δ Γ Alpha promise
  | .box τ =>
      BCValueEndableSource D Δ Γ Alpha τ
  /- A folded ADT exposes no BC child directly: `BC.Ty.PlaceProj` never descends into
     one. What a `Read` does reach are the *declared* field types at the ADT's
     type arguments, which is what an LLBCα field value is typed against.
     The clause is only claimed for a closed ADT (lifetime and type arguments). -/
  | .adt T βs τs' =>
      (BC.Ty.adt T βs τs').Closed →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (n k : Nat) (hk : k < (T_d.fieldTypes n (βs.map BC.LftVar.toFree?) τs').length),
          BCValueEndableSource D Δ Γ Alpha (T_d.fieldTypes n (βs.map BC.LftVar.toFree?) τs')[k]
  | .cons _ _ _ υs =>
      ∀ k (hk : k < υs.length),
        BCValueEndableSource D Δ Γ Alpha υs[k]
  /- A set of variants exposes the fields of each of its variants, as `cons`. -/
  | .variants _ _ V =>
      ∀ n υs, BC.Variants.lookup V n = some υs → ∀ k (hk : k < υs.length),
        BCValueEndableSource D Δ Γ Alpha υs[k]
  | .bot _ => True
  | .fnPtr _ _ _ _ => True

private theorem BCValueChildSources.symbolic_iff {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {s : SymbolicId} {τ : BC.Literal.Ty} :
    BCValueChildSources D Δ Γ Alpha (.symbolic s τ) ↔ True := Iff.rfl

private theorem BCValueChildSources.ifThenElse_iff {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {s : SymbolicId} {τ₀ τ₁ : BC.Ty} :
    BCValueChildSources D Δ Γ Alpha (.ifThenElse s τ₀ τ₁) ↔
      BCValueEndableSource D Δ Γ Alpha τ₀ ∧
        BCValueEndableSource D Δ Γ Alpha τ₁ := Iff.rfl

private theorem fieldTypes_eq_nil {T_d : BC.TypeDecl} {n : Nat}
    (hn : T_d.constructors.length ≤ n)
    {αs : List (Option Lifetime)} {τs : List BC.Ty} :
    T_d.fieldTypes n αs τs = [] := by
  simp [BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
    List.getElem?_eq_none hn]

private theorem BCValueChildSources_of_forgettable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Ty}
    (hD : D.WellFormed)
    (hwfτ : BC.Ty.WellFormedL D Δ.toBC τ) (hlc : τ.Closed)
    (hforget :
      BC.Forgettable D Δ.toBC (Γ.kill Alpha) Α inside τ) :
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
        fun _ => BCValueEndableSource_of_forgettable hH.2.2.1⟩
  | resBorrow _ _ _ _ =>
      simp only [BC.ForgetHead] at hH
      exact BCValueEndableSource_of_forgettable hH.2
  | box _ =>
      simp only [BC.ForgetHead] at hH
      exact BCValueEndableSource_of_forgettable hH
  | adt _ _ _ =>
      simp only [BC.ForgetHead] at hH
      intro _ T_d hd n k hk
      exact BCValueEndableSource_of_forgettable (hH T_d hd n _ (List.getElem_mem hk))
  | cons _ _ _ _ =>
      simp only [BC.ForgetHead] at hH
      intro k hk
      exact BCValueEndableSource_of_forgettable (hH _ (List.getElem_mem hk))
  | variants _ _ _ =>
      simp only [BC.ForgetHead] at hH
      intro n υs hlk k hk
      exact BCValueEndableSource_of_forgettable
        (hH υs (BC.Variants.lookup_mem hlk) _ (List.getElem_mem hk))
  | bot _ => trivial
  | fnPtr _ _ _ _ => trivial

/-- A field type of an instantiation satisfying `InstArgs` is an instantiated
    declaration-forgettable type: the declaration's fields are forgettable
    (`WfForgettable`). -/
private theorem BCValueInstForgettable.fieldType {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {T : String} {T_d : BC.TypeDecl} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hd : D.HasTypeDecl T T_d) (hargs : InstArgs D Δ Γ Alpha T_d αs τs)
    (n k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length) :
    BCValueInstForgettable D Δ Γ Alpha (T_d.fieldTypes n αs τs)[k] := by
  have hk' : k < (T_d.ctor n).types.length := by
    simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
  obtain ⟨f, hfk⟩ : ∃ f, (T_d.ctor n).types[k] = f := ⟨_, rfl⟩
  have hf : f ∈ (T_d.ctor n).types := hfk ▸ List.getElem_mem hk'
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [BC.TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  have hwfd := hD.typeDecl hd
  have hcon := hwfd.1
  refine ⟨T, T_d, hcon, αs, τs, ∅, false, f, hd, hargs,
    BC.TypeDecl.WfForgettable.types hwfd.2.2.2.2.2.1 hctor hf, hD.ctor_wellFormed hd n hf, ?_,
    hcon.2.1 _ hctor f hf, ?_⟩
  · exact BC.Ty.allLive_of_lifetimes f
      (fun a ha => (hcon.1 _ hctor f hf).1 ha)
  · simp only [BC.TypeDecl.fieldTypes, List.getElem_map, hfk, BC.Ty.subst_substParams]

/-- **A type that is itself endable and live has endable-source children.**

    This is the base of the development: the case of
    `BCValueEndableSource_childSources` where the type is its own endable
    source. -/
private theorem endable_live_childSources {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {τ : BC.Ty} (hwfS : BC.Ty.WellFormedL D Δ.toBC τ)
    (hend : τ.Endable D Δ.toBC (Γ.kill Alpha)) (hlive : τ.ValidLifetimes Γ) :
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
      exact Or.inl ⟨∅, _, .refl, h i hi, hlive _ (List.getElem_mem hi)⟩
  | mutBorrow hv _ hc =>
      subst hv
      rw [BC.Ty.ValidLifetimes_mutBorrow] at hlive
      /- The recursion into the current type is unconditional, so the
         `endable-source` disjunct is available whether or not the borrow is
         pending. -/
      exact Or.inl ⟨∅, _, .refl, hc, hlive.2.2⟩
  | mutLoan hv h =>
      subst hv
      rw [BC.Ty.ValidLifetimes_mutLoan] at hlive
      exact Or.inl ⟨∅, _, .refl, h, hlive.2⟩
  | shrLoan hv h =>
      subst hv
      rw [BC.Ty.ValidLifetimes_shrLoan] at hlive
      exact Or.inl ⟨∅, _, .refl, h, hlive.2⟩
  | box hv h =>
      subst hv
      rw [BC.Ty.ValidLifetimes_box] at hlive
      exact Or.inl ⟨∅, _, .refl, h, hlive⟩
  | cons hv h =>
      subst hv
      rw [BC.Ty.ValidLifetimes_cons] at hlive
      intro k hk
      exact Or.inl ⟨∅, _, .refl, h k hk, hlive _ (List.getElem_mem hk)⟩
  | variants hv h =>
      subst hv
      rw [BC.Ty.ValidLifetimes_variants] at hlive
      intro n υs hlk k hk
      exact Or.inl ⟨∅, _, .refl, h n υs hlk k hk,
        hlive υs (BC.Variants.lookup_mem hlk) _ (List.getElem_mem hk)⟩
  | adtPending hv _ _ hf =>
      subst hv
      intro hlc
      exact BCValueChildSources_of_forgettable hD hwfS hlc hf hlc
  | @adt v T T_d αs τs hv hd hnp hsel =>
      subst hv
      intro hlc T_d' hd' n k hk
      obtain rfl := hd.unique hd'
      obtain ⟨⟨T_d'', hd'', hlenα, hlenτ⟩, hargsL⟩ := BC.Ty.WellFormedL.adt_iff.mp hwfS
      obtain rfl := hd.unique hd''
      rw [BC.Ty.ValidLifetimes_adt] at hlive
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      have hτc : ∀ v ∈ τs, v.Closed := fun v hv => BC.Tys.LC_iff.mp hlc.2 v hv
      have hargs : InstArgs D Δ Γ Alpha T_d αs τs :=
        ⟨by simpa only [List.length_map] using hlenα, hlenτ,
          fun i hi hdead => hnp ⟨i, hi, hdead⟩, hsel,
          fun α hα => BC.LftValidV_ofOpt.mp (hlive.1 _ (List.mem_map_of_mem hα)),
          BC.Tys.ValidLifetimes.of_forall hlive.2,
          fun v hv => (hargsL v hv).toWF (hτc v hv)⟩
      exact BCValueEndableSource_of_inst (BCValueInstForgettable.fieldType hD hd hargs n k hk)

/-! ### Instantiated declaration-forgettable types

`ForgetHead` gives the forgettability of every structural child of a
declaration-forgettable type in the same declaration context, and instantiation
commutes with the children (with the field types of a nested ADT,
`TypeDecl.fieldTypes_substDecl_getElem`). The only head that is not structural is
a type variable, which is `Forget`, so its argument is endable. -/

/-- A `Forget` type variable of a declaration is instantiated with one of the
    type arguments. -/
private theorem tyArg_forget_eq {T_d : BC.TypeDecl} {τs : List BC.Ty}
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
private theorem InstArgs.tyVar {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {T_d : BC.TypeDecl} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hc : T_d.Consistent) (hargs : InstArgs D Δ Γ Alpha T_d αs τs) {a : String}
    (ha : BC.TyVarForget T_d.tyVarCtx a) :
    ((T_d.tyArg τs a).getD (.var a)).Endable D Δ.toBC (Γ.kill Alpha) ∧
      ((T_d.tyArg τs a).getD (.var a)).ValidLifetimes Γ ∧
      ((T_d.tyArg τs a).getD (.var a)).WellFormed D Δ.toBC := by
  have hend := BC.Ty.Endable.tyArg hc.2.2.2.2.1 hargs.2.1 hargs.2.2.2.1 ha
  obtain ⟨j, hj, heq⟩ := tyArg_forget_eq hc.2.2.2.2.1 hargs.2.1 ha
  rw [heq] at hend ⊢
  exact ⟨hend, BC.Tys.allValid_iff.mp hargs.2.2.2.2.2.1 _ (List.getElem_mem hj),
    hargs.2.2.2.2.2.2 _ (List.getElem_mem hj)⟩

/-- **The children of an instantiated declaration-forgettable type have endable
    sources.** -/
private theorem instForgettable_childSources {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {T : String} {T_d : BC.TypeDecl} {hc : T_d.Consistent}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hd : D.HasTypeDecl T T_d) (hargs : InstArgs D Δ Γ Alpha T_d αs τs)
    {Α_d : BC.LftSet} {inside : Bool} {f : BC.Ty}
    (hforget : BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α_d inside f)
    (hwf : f.WellFormed D T_d.tyVarCtx) (hval : f.ValidLifetimes (T_d.lftCtx hc))
    (hne : f.noEmptyLifetime) :
    BCValueChildSources D Δ Γ Alpha (f.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) := by
  have src : ∀ {Α' : BC.LftSet} {inside' : Bool} {g : BC.Ty},
      BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α' inside' g →
      g.WellFormed D T_d.tyVarCtx → g.ValidLifetimes (T_d.lftCtx hc) → g.noEmptyLifetime →
      BCValueEndableSource D Δ Γ Alpha (g.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) :=
    fun hf hw hv hn =>
      BCValueEndableSource_of_inst ⟨T, T_d, hc, αs, τs, _, _, _, hd, hargs, hf, hw, hv, hn, rfl⟩
  -- A declared type with `∅` only in its layout annotations is a source once they are
  -- filled by a lifetime not bound by `T_d`: filling changes neither its instantiation
  -- (`Value.substDecl_fillEmpty`) nor its layout (`Value.LayoutEquivalent.of_erase`).
  have src' : ∀ {Α' : BC.LftSet} {inside' : Bool} {g : BC.Ty},
      BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α' inside' g →
      g.WellFormed D T_d.tyVarCtx → g.ValidLifetimes (T_d.lftCtx hc) →
      g.eraseLayout.noEmptyLifetime →
      BCValueEndableSource D Δ Γ Alpha (g.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) := by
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
  | variants _ _ V =>
      simp only [BC.ForgetHead] at hH
      have hwfs := (BC.Ty.WellFormed.variants_inv hwf).2
      rw [BC.Ty.ValidLifetimes_variants] at hval
      simp only [BC.Ty.noEmptyLifetime] at hne
      rw [BC.Ty.substDecl_variants]
      intro n υs hlk k hk
      obtain ⟨υs₀, hlk₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hlk
      have hk' : k < υs₀.length := by simpa only [List.length_map] using hk
      rw [List.getElem_map]
      have hmem₀ := BC.Variants.lookup_mem hlk₀
      have hmem := List.getElem_mem hk'
      exact src (hH _ hmem₀ _ hmem) (hwfs n υs₀ hlk₀ k hk') (hval _ hmem₀ _ hmem)
        (hne.2 _ hmem₀ _ hmem)
  | adt U βs As =>
      simp only [BC.ForgetHead] at hH
      obtain ⟨⟨U_d, hdU, hlenβ, hlenA⟩, -, -⟩ := BC.Ty.WellFormed.adt_iff.mp hwf
      rw [BC.Ty.ValidLifetimes_adt] at hval
      simp only [BC.Ty.noEmptyLifetime] at hne
      obtain ⟨βs', rfl⟩ : ∃ βs' : List (Option Lifetime), βs = βs'.map BC.LftVar.ofOpt := by
        refine ⟨βs.map BC.LftVar.toFree?, ?_⟩
        rw [List.map_map]
        conv_lhs => rw [← List.map_id βs]
        refine List.map_congr_left fun β hβ => ?_
        obtain ⟨b, rfl⟩ :=
          BC.LftVar.closed_iff_exists_ofOpt.mp ((BC.Ty.WellFormed.closed _ hwf).1 β hβ)
        simp only [Function.comp_apply, BC.LftVar.toFree?_ofOpt, id]
      have hβl : ∀ β ∈ βs', BC.LftValid (T_d.lftCtx hc) β := fun β hβ =>
        BC.LftValidV_ofOpt.mp (hval.1 _ (List.mem_map_of_mem hβ))
      have hβn : ∀ β ∈ βs', β ≠ none := fun β hβ hβn =>
        hne.1 _ (List.mem_map_of_mem hβ) (by rw [hβn]; rfl)
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hH
      simp only [BC.Ty.substDecl, BC.TypeDecl.map_substLftVar_ofOpt, BCValueChildSources]
      intro _ U_d' hdU' n k hk
      obtain rfl := hdU.unique hdU'
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt] at hk ⊢
      have hk' : k < (U_d.fieldTypes n βs' As).length := by
        simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
      rw [← BC.TypeDecl.fieldTypes_substDecl_getElem hD hdU (Nat.le_of_eq hlenA) hk']
      have hmem := List.getElem_mem hk'
      exact src' (hH U_d hdU n _ hmem)
        (BC.TypeDecl.fieldTypes_wellFormed hD hdU hwf k hk')
        (BC.TypeDecl.fieldTypes_allLive hβl (BC.Tys.ValidLifetimes.of_forall hval.2)
          n hmem)
        (BC.TypeDecl.fieldTypes_noEmptyLifetime_eraseLayout hD hdU (by simpa using hlenβ) hβn
          hne.2 hmem)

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
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime) :
    BC.Ty → Prop
  | .mutLoan α τ =>
      BCValueChildSources D Δ Γ Alpha (.mutLoan α τ) ∧
        BCValueDeepSources D Δ Γ Alpha τ
  | .shrLoan α τ =>
      BCValueChildSources D Δ Γ Alpha (.shrLoan α τ) ∧
        BCValueDeepSources D Δ Γ Alpha τ
  | τ@(.resLoan α _ _ _ future) =>
      BCValueChildSources D Δ Γ Alpha τ ∧
        (BC.LftDead (Γ.kill Alpha) (BC.LftVar.toFree? α) →
          BCValueDeepSources D Δ Γ Alpha future)
  | τ => BCValueChildSources D Δ Γ Alpha τ

/-- The reflexive unwrapping. -/
private theorem BCValueDeepSources.childSources {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
    ∀ {τ : BC.Ty}, BCValueDeepSources D Δ Γ Alpha τ →
      BCValueChildSources D Δ Γ Alpha τ := by
  intro τ h
  match τ with
  | .mutLoan _ _ => exact h.1
  | .shrLoan _ _ => exact h.1
  | .resLoan .. => exact h.1
  | .lit _ | .symbolic .. | .ifThenElse .. | .var _ | .tuple _ | .mutBorrow .. | .shrBorrow ..
  | .box _ | .adt .. | .cons .. | .variants .. | .bot _ | .resBorrow .. | .fnPtr .. => exact h

/-- A loan payload is below the loan, so anything the loan is below, the payload
    is below too. -/
private theorem BC.Subtype.le_mutLoan {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} (α : Option Lifetime) (τ : BC.Ty) :
    BC.Subtype D Δ.toBC Γ Α τ (.mutLoan α τ) :=
  .mutLoanRightOld rfl rfl (.refl)

private theorem BC.Subtype.le_shrLoan {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} (α : Option Lifetime) (τ : BC.Ty) :
    BC.Subtype D Δ.toBC Γ Α τ (.shrLoan α τ) :=
  .shrLoanRightOld rfl rfl (.refl)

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
private theorem endable_live_deepSources {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Ty}, BC.Ty.WellFormedL D Δ.toBC τ →
      τ.Endable D Δ.toBC (Γ.kill Alpha) → τ.ValidLifetimes Γ →
      BCValueDeepSources D Δ Γ Alpha τ := by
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
  | box _ _ | adt _ _ _ _ | cons _ _ _ _ _ _ | variants _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro hwf hend hlive
      exact endable_live_childSources hD hwf hend hlive

/-- An instantiated declaration-forgettable type is deeply sourced: `ForgetHead`
    is hereditary through loans. -/
private theorem instForgettable_deepSources {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {T : String} {T_d : BC.TypeDecl} {hc : T_d.Consistent}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hd : D.HasTypeDecl T T_d) (hargs : InstArgs D Δ Γ Alpha T_d αs τs) :
    ∀ {f : BC.Ty} {Α_d : BC.LftSet} {inside : Bool},
      BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α_d inside f →
      f.WellFormed D T_d.tyVarCtx → f.ValidLifetimes (T_d.lftCtx hc) → f.noEmptyLifetime →
      BCValueDeepSources D Δ Γ Alpha (f.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) := by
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
  | box _ _ | adt _ _ _ _ | cons _ _ _ _ _ _ | variants _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro Α_d inside hforget hwf hval hne
      have hchild := instForgettable_childSources hD hd hargs hforget hwf hval hne
      simp only [BC.Ty.substDecl] at hchild ⊢
      exact hchild

/-- Inversion of BC's `Forgettable-MutableLoan`. -/
private theorem BC.Forgettable.mutLoan_inv' {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option BC.LftVar} {τ : BC.Ty} (hD : D.WellFormed)
    (hw : BC.Ty.WellFormedL D Δ (.mutLoan β τ)) (hc : (BC.Ty.mutLoan β τ).Closed)
    (h : BC.Forgettable D Δ Γ Α inside (.mutLoan β τ)) :
    BC.Forgettable D Δ Γ Α inside τ ∧ (inside = true ∨ BC.LftDead Γ (BC.LftVar.toFree? β)) := by
  have hh := h.forgetHead hD (hw.toWF hc)
  simp only [BC.ForgetHead] at hh
  exact ⟨hh.2.1, hh.1⟩

/-- Inversion of BC's `Forgettable-SharedLoan`. -/
private theorem BC.Forgettable.shrLoan_inv' {Δ : BC.TyVarCtx}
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
private theorem BC.Forgettable.mutBorrow_inv' {Δ : BC.TyVarCtx}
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
private theorem BCValueDeepSources_of_forgettable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Ty} {Α : BC.LftSet} {inside : Bool},
      BC.Ty.WellFormedL D Δ.toBC τ → τ.Closed →
      BC.Forgettable D Δ.toBC (Γ.kill Alpha) Α inside τ →
      BCValueDeepSources D Δ Γ Alpha τ := by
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
  | box _ _ | adt _ _ _ _ | cons _ _ _ _ _ _ | variants _ _ _ _ _ | bot _ _ | fnPtr _ =>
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {source target : BC.Ty}
    {Α₁ : BC.LftSet}
    (hsub : BC.SubtypeTF D Δ.toBC (Γ.kill Alpha) Α₁ source target) :
    target.ValidLifetimes Γ →
    BCValueEndableSource D Δ Γ Alpha target →
    BCValueDeepSources D Δ Γ Alpha target →
    BC.Ty.WellFormedL D Δ.toBC source → source.ClosedIn [] →
    BCValueDeepSources D Δ Γ Alpha source := by
  refine BC.SubtypeTF.rec
    (motive_1 := fun ctx _Α₀ source target _ =>
      ctx = Γ.kill Alpha →
      target.ValidLifetimes Γ →
      BCValueEndableSource D Δ Γ Alpha target →
      BCValueDeepSources D Δ Γ Alpha target →
      BC.Ty.WellFormedL D Δ.toBC source → source.ClosedIn [] →
      BCValueDeepSources D Δ Γ Alpha source)
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?variants ?consVariants ?variantsAdt ?adtVariants ?variantsStruct
    ?variantsCons ?covariant ?contravariant ?invariant hsub rfl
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
      rintro - T_dg hdg n k hk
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
        (hcs hcT T_dg hdg n k hk')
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
        hdB hlenα hlenτ hcompat hwT hn hτf hlenυ hcomponents ihComponents
        hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources, List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
        List.map_id'] at hcs
      rw [BC.Ty.WellFormedL.cons_iff] at hwfS
      intro k hk
      exact BCValueEndableSource_mono
        (hcomponents k hk).toSubtype
        (hcs (adt_closed_of_compat hD hlenτ hcompat hlS.1) T_d hdB n k (by omega))
  case adtStruct =>
      intro Γ₀ Α₀ source target T T_d αs τs τs' υs τf _ hsource htarget hdB
        hlenα hone hlenτ hcompat hτf hlenυ hcomponents _ _ ihComponents
        hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rintro - T_dg hdg n k hk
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
      intro Γ₀ Α₀ source target T T_d αs αs' τs τs' _ hsource htarget hdB hone
        hlenα hlenα' hlenτ hcompat hwT hfields _ ihFields hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources, List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
        List.map_id'] at hcs
      rintro - T_dg hdg n k hk
      obtain rfl := hdB.unique hdg
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      by_cases hn0 : n = 0
      · subst hn0
        have hk' : k < (T_d.fieldTypes 0 αs' τs').length := by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
        exact BCValueEndableSource_mono
          (hfields k hk).toSubtype
          (hcs (adt_closed_of_compat hD hlenτ hcompat hlS.2) T_d hdB 0 k hk')
      · rw [fieldTypes_eq_nil (by omega)] at hk
        exact absurd hk (by simp)
  case variants =>
      intro Γ₀ Α₀ source target T τs τs' V V' hsource htarget hsub hpres hlens hcomponents
        ihComponents hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      intro n υs hlk k hk
      obtain ⟨υs', hlk'⟩ := Option.ne_none_iff_exists'.mp
        (hpres n (by simp only [hlk, ne_eq, reduceCtorEq, not_false_eq_true]))
      have hk' : k < υs'.length := by rw [← hlens n υs υs' ⟨hlk, hlk'⟩]; exact hk
      exact BCValueEndableSource_mono
        (hcomponents n υs υs' ⟨hlk, hlk'⟩ k hk hk').toSubtype (hcs n υs' hlk' k hk')
  case consVariants =>
      intro Γ₀ Α₀ source target T n τs τs' υs υs' V' hsource htarget hsub hlk hlenυ hcomponents
        ihComponents hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      intro k hk
      exact BCValueEndableSource_mono
        (hcomponents k hk).toSubtype (hcs n υs' hlk k (by omega))
  case variantsAdt =>
      intro Γ₀ Α₀ source target T T_d αs' τs τs' V hsource htarget hsub hdB hlens hcomponents
        ihComponents hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources, List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
        List.map_id'] at hcs
      intro n υs hlk k hk
      have hk' : k < (T_d.fieldTypes n αs' τs').length := by rw [← hlens n υs hlk]; exact hk
      exact BCValueEndableSource_mono (hcomponents n υs hlk k hk hk').toSubtype
        (hcs ((hsub.closed_iff hD).mp hlS) T_d hdB n k hk')
  case adtVariants =>
      intro Γ₀ Α₀ source target T T_d αs τs τs' υs' V' hsource htarget hsub hdB hone hlk hlen
        hcomponents ihComponents hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rintro - T_dg hdg n k hk
      obtain rfl := hdB.unique hdg
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      by_cases hn0 : n = 0
      · subst hn0
        exact BCValueEndableSource_mono
          (hcomponents k hk).toSubtype (hcs 0 υs' hlk k (by omega))
      · rw [fieldTypes_eq_nil (by omega)] at hk
        exact absurd hk (by simp)
  case variantsStruct =>
      intro Γ₀ Α₀ source target T T_d τs τs' υs' V hsource htarget hsub hdB hone hlens
        hcomponents ihComponents hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      obtain ⟨-, ⟨T_d', hd', -, hlenV, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hwfS
      obtain rfl := hdB.unique hd'
      intro n ws hlk k hk
      have hn : n < V.length := by
        by_contra hge
        simp only [BC.Variants.lookup, List.getElem?_eq_none (Nat.le_of_not_lt hge),
          Option.join_none, reduceCtorEq] at hlk
      have hn0 : n = 0 := by omega
      subst hn0
      have hk' : k < υs'.length := by rw [← hlens ws hlk]; exact hk
      exact BCValueEndableSource_mono
        (hcomponents ws hlk k hk hk').toSubtype (hcs k hk')
  case variantsCons =>
      intro Γ₀ Α₀ source target T n τs τs' υs' V hsource htarget hsub hnone hlens hcomponents
        ihComponents hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      intro m ws hlk k hk
      have hmn : m = n := by
        by_contra hne
        simp only [hnone m hne, reduceCtorEq] at hlk
      subst hmn
      have hk' : k < υs'.length := by rw [← hlens ws hlk]; exact hk
      exact BCValueEndableSource_mono
        (hcomponents ws hlk k hk hk').toSubtype (hcs k hk')
  case covariant | contravariant | invariant => intros; trivial

private theorem BCValueEndableSource_childSources {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Ty}
    (hD : D.WellFormed)
    (hwfτ : BC.Ty.WellFormedL D Δ.toBC τ) (hτl : τ.ClosedIn [])
    (hsource : BCValueEndableSource D Δ Γ Alpha τ) :
    BCValueChildSources D Δ Γ Alpha τ := by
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

private theorem BCValueEndableSource_mutBorrow_current {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ_p τ_c : BC.Ty}
    (hD : D.WellFormed)
    (hwf : BC.Ty.WellFormedL D Δ.toBC (.mutBorrow α τ_p τ_c))
    (hl : (BC.Ty.mutBorrow α τ_p τ_c).ClosedIn [])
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
    {α : Option Lifetime} (hdead : BC.LftDead Γ₀ α) : Γ₀.killOpt α = Γ₀ := by
  exact BC.LftCtx.kill_eq_of_dead hdead

private def BCValueDeadBorrow
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime) :
    BC.Ty → Prop
  | .mutBorrow α τ_p τ_c =>
      BC.LftDead (Γ.kill Alpha) (BC.LftVar.toFree? α) →
        BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ τ_c τ_p
  | .mutLoan _ τ => BCValueDeadBorrow D Δ Γ Alpha τ
  | .shrLoan _ τ => BCValueDeadBorrow D Δ Γ Alpha τ
  | .resLoan α p c _ f =>
      (BC.LftDead (Γ.kill Alpha) (BC.LftVar.toFree? α) →
        BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ c p ∧
          BC.Forgettable D Δ.toBC (Γ.kill Alpha) ∅ true c) ∧
        (BC.LftDead (Γ.kill Alpha) (BC.LftVar.toFree? α) → BCValueDeadBorrow D Δ Γ Alpha f)
  | .resBorrow _ p β f =>
      BC.LftDead (Γ.kill Alpha) (BC.LftVar.toFree? β) →
        BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ p f
  | _ => True

/-- Endability's pending condition is exactly death in the target context. -/
private theorem endable_live_deadBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Ty}, τ.WellFormedL D Δ.toBC → τ.Closed →
      τ.Endable D Δ.toBC (Γ.kill Alpha) → τ.ValidLifetimes Γ →
      BCValueDeadBorrow D Δ Γ Alpha τ := by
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
  | adt _ _ _ _ | cons _ _ _ _ _ _ | variants _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro _ _ _ _
      trivial

/-- A forgettable type is dead-borrow sound: `Forgettable-MutableBorrow` states
    its subtyping premise at `Γ'.kill α`, which a dead `α` collapses to `Γ'`. -/
private theorem BCValueDeadBorrow_of_forgettable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Ty} {Α : BC.LftSet} {inside : Bool},
      τ.WellFormedL D Δ.toBC → τ.Closed →
      BC.Forgettable D Δ.toBC (Γ.kill Alpha) Α inside τ →
      BCValueDeadBorrow D Δ Γ Alpha τ := by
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
  | adt _ _ _ _ | cons _ _ _ _ _ _ | variants _ _ _ _ _ | bot _ _ | fnPtr _ =>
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
    {source target : BC.Ty}
    {Α₁ : BC.LftSet}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormedL D Δ.toBC) (hsourceL : source.Closed)
    (hsub : BC.SubtypeTF D Δ.toBC (Γ.kill Alpha) Α₁ source target) :
    BCValueDeadBorrow D Δ Γ Alpha target →
    BCValueDeadBorrow D Δ Γ Alpha source := by
  refine BC.SubtypeTF.rec
    (motive_1 := fun ctx _Α₀ source target _ =>
      ctx = Γ.kill Alpha →
      source.WellFormedL D Δ.toBC → source.Closed →
      BCValueDeadBorrow D Δ Γ Alpha target →
      BCValueDeadBorrow D Δ Γ Alpha source)
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?variants ?consVariants ?variantsAdt ?adtVariants ?variantsStruct
    ?variantsCons ?covariant ?contravariant ?invariant hsub rfl hsourceWf hsourceL
  case refl =>
      intro Γ₀ Α₀ v₀ τ he _ _ _ hd
      subst he
      exact hd
  case literalValue | symbolicElim | symbolicSubtype | symbolicLeft | shrBorrow | fnPtr
    | ifThenElse | box | tuple | adt | variants | cons | consAdt | adtStruct | adtStructAdt
    | consVariants | variantsAdt | adtVariants | variantsStruct | variantsCons =>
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
        exact ⟨BC.SubtypeM.trans hc0 (BC.SubtypeM.trans htarget.1 hp.toSubtype),
          BC.Subtype.forgettable_leftRecCS hc0 htarget.2⟩
      · intro hdead
        exact ihf rfl hw.2.2.2.2 (by lcv_close) (hd.2 (.leDead hdead ha))
  case resBorrow =>
      intro Γ₀ Α v w α α' β β' p p' f f' hs ht ha hb hp hf _ ihp ihf hctx hw hl hd
      subst Γ₀; subst v; subst w
      simp only [BCValueDeadBorrow, BC.LftVar.toFree?_monadLift] at hd ⊢
      intro hdead
      exact BC.SubtypeM.trans
        (hp.toSubtype.to_empty_alpha (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h))
        (BC.SubtypeM.trans (hd (hdead.leDead hb)) hf.toSubtype)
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
      exact ⟨BC.SubtypeM.trans hce0
          (by simpa only [BC.LftVar.toFree?,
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
private theorem InstArgs.not_dead {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {T_d : BC.TypeDecl} {hc : T_d.Consistent} {αs : List (Option Lifetime)}
    {τs : List BC.Ty} (hargs : InstArgs D Δ Γ Alpha T_d αs τs) {β : Option BC.LftVar}
    (hl : BC.LftValidV (T_d.lftCtx hc) β) (hcl : BC.LftVar.ClosedIn [] β) (hne : β ≠ none) :
    ¬ BC.LftDead (Γ.kill Alpha)
      (BC.LftVar.toFree? (T_d.substLftVar (αs.map BC.LftVar.ofOpt) β)) := by
  obtain ⟨b, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hcl
  have hb := BC.LftValidV_ofOpt.mp hl
  rw [BC.TypeDecl.substLftVar_ofOpt, BC.LftVar.toFree?_ofOpt]
  rcases b with _ | a
  · exact (hne rfl).elim
  · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (BC.TypeDecl.lftArg_mem (BC.LftValid_some.mp hb) hargs.1)
    rw [Option.bind_some, ← heq]
    exact hargs.2.2.1 i hi

/-- An instantiated declaration-forgettable type is dead-borrow sound: the
    lifetimes of its borrow heads instantiate declared lifetimes, which are not
    dead, and a type-variable head is instantiated with an endable argument. -/
private theorem instForgettable_deadBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {T_d : BC.TypeDecl} {hc : T_d.Consistent}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hargs : InstArgs D Δ Γ Alpha T_d αs τs) :
    ∀ {f : BC.Ty} {Α_d : BC.LftSet} {inside : Bool},
      BC.Forgettable D T_d.tyVarCtx (T_d.lftCtx hc) Α_d inside f →
      f.WellFormed D T_d.tyVarCtx → f.ValidLifetimes (T_d.lftCtx hc) → f.noEmptyLifetime →
      BCValueDeadBorrow D Δ Γ Alpha (f.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) := by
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
  | adt _ _ _ _ | cons _ _ _ _ _ _ | variants _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro Α_d inside _ _ _ _
      simp only [BC.Ty.substDecl, BCValueDeadBorrow]

private theorem BCValueEndableSource.deadBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Ty}
    (hsource : BCValueEndableSource D Δ Γ Alpha τ)
    (hD : D.WellFormed) (hw : τ.WellFormed D Δ.toBC) (hτl : τ.Closed) :
    BCValueDeadBorrow D Δ Γ Alpha τ := by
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ_p τ_c : BC.Ty}
    (hD : D.WellFormed)
    (hw : (BC.Ty.mutBorrow α τ_p τ_c).WellFormed D Δ.toBC)
    (hl : (BC.Ty.mutBorrow α τ_p τ_c).Closed)
    (hpending : BC.LftDead (Γ.kill Alpha) α)
    (hsource :
      BCValueEndableSource D Δ Γ Alpha
        (.mutBorrow α τ_p τ_c)) :
    BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ τ_c τ_p := by
  exact hsource.deadBorrow hD hw hl (by rwa [BC.LftVar.toFree?_monadLift])

private theorem Env.ReorgInvariant.mutBorrow_current_pending {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v : Value}
    (hread : EnvRead Ω π
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hα₀ : ¬ BC.LftLive (Γ.kill Alpha) α₀) :
    BC.LftDead (Γ.kill Alpha) α :=
  .leDead (.dead rfl hα₀) (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf).1

private inductive Value.EndableEvidence
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (v : Value) : Prop where
  | endable : ∀ {source : Value},
      v = source →
      source.Endable D Δ (Γ.kill Alpha) →
      EndableEvidence D Δ Γ Alpha v
  | forgettable : ∀ {source : Value} {Α : BC.LftSet}
      {inside : Bool},
      v = source →
      Forgettable D Δ (Γ.kill Alpha) Α inside source →
      EndableEvidence D Δ Γ Alpha v
  | source : ∀ {source : Value},
      v = source →
      BCValueEndableSource D Δ Γ Alpha source.toBC →
      EndableEvidence D Δ Γ Alpha v

private theorem Value.EndableEvidence.of_hasType {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {v : Value} {τ_p τ_f : BC.Ty}
    (htype : HasType D Δ (Γ.kill Alpha) Α v τ_p)
    (hfuture : BC.Subtype D Δ.toBC (Γ.kill Alpha) Α τ_p τ_f)
    (hsource : BCValueEndableSource D Δ Γ Alpha τ_f) :
    v.EndableEvidence D Δ Γ Alpha := by
  have hsub' :
      BC.Subtype D Δ.toBC (Γ.kill Alpha) Α v.toBC τ_f :=
    BC.Subtype.trans htype hfuture
  exact .source rfl
    (BCValueEndableSource_mono hsub' hsource)

private theorem Value.EndableEvidence.toSource {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Α : BC.LftSet} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ (Γ.kill Alpha) Α true)
    (hl : v.AllValidLifetimes Γ) (he : v.EndableEvidence D Δ Γ Alpha) :
    BCValueEndableSource D Δ Γ Alpha v.toBC := by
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
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (ℓ : LoanId) (target : Value) : Prop :=
  (∃ α₀ α τ_p_0 τ_p current,
    target = .mutBorrow ℓ α₀ α τ_p_0 τ_p current ∧
    (BC.LftDead (Γ.kill Alpha) α →
      HasType D Δ (Γ.kill Alpha) ∅ current τ_p)) ∨
  ∃ vis α₀ α τ_f τs,
    target = .mutLoan vis ℓ α₀ α τ_f τs ∧
    BCValueEndableSource D Δ Γ Alpha τ_f

private theorem Value.EndableEvidence.targetFact {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Α : BC.LftSet} {target : Value} {ℓ : LoanId}
    (hD : D.WellFormed) (hwf : target.WellFormed D Δ (Γ.kill Alpha) Α true)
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
    have hlatest : BCValueEndableSource D Δ Γ Alpha (latestFuture f ts) := by
      cases vis with
      | false => simpa only [Value.toBC] using hs
      | true =>
          simpa only [Value.toBC, BCValueChildSources] using
            BCValueEndableSource_childSources hD hwf.toBC (by simpa only [Value.toBC,
                BC.Ty.Closed] using (hwf.weak hD).toBC_closed) hs
    refine .inr ⟨vis, α₀, α, f, ts, rfl, ?_⟩
    exact BCValueEndableSource_mono
      (hwf.2.2.1.baseToLatest) hlatest

/-- A folded ADT's field inherits its declared field type's endable-source
    evidence, using the actual local typing of that physical field. -/
private theorem BCValueEndableSource_foldedAdt_field {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {T : String} {n : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    {vs : List Value} {i : Nat} {Α : BC.LftSet} {allowDead : Bool}
    (hD : D.WellFormed)
    (hwf : Value.WellFormed D Δ (Γ.kill Alpha) Α
      (.adt T n cons αs τs vs) allowDead)
    (hcons : cons = false) (hi : i < vs.length)
    (hsource : BCValueEndableSource D Δ Γ Alpha (.adt T αs τs))
    (hτlc : BC.Tys.ClosedIn [] τs) :
    BCValueEndableSource D Δ Γ Alpha vs[i].toBC := by
  obtain ⟨⟨T_d, hd, _, hα, hτ, _, hfields⟩, hwfvs, hwfArgs⟩ := hwf
  have hwfAdt : BC.Ty.WellFormedL D Δ.toBC (.adt T αs τs) :=
    BC.Ty.WellFormedL.adt_iff.mpr
      ⟨⟨T_d, hd, (hα αs rfl).symm.trans (length_coe αs).symm, hτ.symm⟩,
        fun τ hτ => (hwfArgs τ hτ).toL⟩
  obtain ⟨hlenf, _, hhas⟩ := hfields (T_d.fieldTypes n αs τs) rfl
  have hiField : i < (T_d.fieldTypes n αs τs).length := by
    rw [← hlenf]; exact hi
  refine BCValueEndableSource_mono (hhas hcons i hi hiField) ?_
  have hcs := BCValueEndableSource_childSources hD hwfAdt
    ⟨coeList_LC αs, BC.Tys.LC_iff.mpr fun τ hτ => (hwfArgs τ hτ).closed⟩ hsource
    ⟨coeList_LC αs, hτlc⟩ T_d hd n
  simp only [map_toFree?_coe] at hcs
  exact hcs i hiField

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

private theorem Env.ReorgInvariant.read_endableEvidence {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {source target : Value} {π : Path} {Α : BC.LftSet}
    (henv : EnvRead Ω π source)
    (hwf : source.WellFormed D Δ (Γ.kill Alpha) Α true)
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
        hinv.wellFormed.declsWf hwf.toBC (by simpa only [Value.toBC, BC.Ty.Closed] using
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
              only [Value.toBC, BC.Ty.Closed] using (hwf.weak
              hinv.wellFormed.declsWf).toBC_closed) hs
          simp only [Value.toBC, BCValueChildSources] at hc
          exact .source rfl hc.1
  | cyclicResLoan hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.cyclicResLoan rfl rfl (.base rfl rfl))
      exact ih henv' hwf.2.2.2.1 hvalid.2.2.2.1
        (.forgettable rfl (hinv.wellFormed.crlCurrentForgettable henv))
  | @activatedResLoan source result current α β p c f P Q hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.activatedResLoan rfl rfl (.base rfl rfl))
      have hs := hevidence.toSource hinv.wellFormed.declsWf hwf hvalid
      have hm := BC.Ty.WellFormed.resLoan_iff.mp hwf.2.1
      have hbc : BC.Subtype D Δ.toBC (Γ.kill Alpha) Α
          (.mutLoan β f) (.resLoan α p c β f) :=
        .resLoanDeadRight rfl rfl (by decide) hwf.1 hm.1 (hm.1.symm.trans hm.2.1)
      exact ih henv' hwf.2.2.1 hvalid.2.2.1
        (.of_hasType hwf.2.2.2 hbc
          (by simpa only [Value.toBC] using hs))
  | @activatedResBorrow source result current α β p f P Q hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.activatedResBorrow rfl rfl (.base rfl rfl))
      have hs := hevidence.toSource hinv.wellFormed.declsWf hwf hvalid
      have hbc : BC.Subtype D Δ.toBC (Γ.kill Alpha) Α
          (.mutBorrow β f p) (.resBorrow α p β f) :=
        BC.SubtypeM.trans (.resBorrowRight (α := none) rfl rfl)
          (.resBorrow rfl rfl (.deadLe (.emptyDead rfl)) (.refl) (.refl) (.refl))
      exact ih henv' hwf.2.1 hvalid.2.2.1
        (.of_hasType hwf.2.2 hbc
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
            change γ ∈ (Γ.kill Alpha).frozen at hmem
            exact (Finset.mem_filter.mp hmem).1)
          hwfInner hfrozen hinv.group)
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
                       BC.Ty.Closed] using (hwf.weak hinv.wellFormed.declsWf).toBC_closed)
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
            | mutBorrow htarget hsub hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hforgetInner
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
                (by simpa only [Value.toBC, BC.Ty.Closed] using (hwf.weak hinv.wellFormed.declsWf).toBC_closed)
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
      have hcurrentSource : BCValueEndableSource D Δ Γ Alpha σ_c := by
        cases hevidence with
        | endable heq hend =>
            subst_vars
            simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at hend
            exact Or.inl ⟨∅, σ_c, .refl, (BC.Ty.Endable_mutBorrow.mp hend).2,
              hvalid.2.2.2.2.2.1⟩
        | forgettable heq hforget =>
            subst_vars
            cases hforget with
            | cyclicMutBorrow htarget hsub hforgetInner =>
                injection htarget
                subst_vars
                exact BCValueEndableSource_of_forgettable hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            exact BCValueEndableSource_mutBorrow_current
              hinv.wellFormed.declsWf
              (by simpa only [Value.toBC] using hwf.toBC)
              (by simpa only [Value.toBC, BC.Ty.Closed] using (hwf.weak hinv.wellFormed.declsWf).toBC_closed)
              (by simpa [Value.toBC] using hsource)
      exact ih henv' hwf.2.2.2.1 hvalid.2.2.2.2.2.2
        (Value.EndableEvidence.of_hasType hwf.2.2.1 (BC.SubtypeM.refl) hcurrentSource)
  | virtualMutLoan hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.1 hvalid.2.2.1
        (.forgettable rfl hwf.2.2.2.2.1)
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
                       BC.Ty.Closed] using (hwf.weak hinv.wellFormed.declsWf).toBC_closed)
                       hsource)
  | bot hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.bot rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.2.2.1 hvalid
        (.forgettable rfl hwf.1)
  | deadMutBorrow hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.deadMutBorrow rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.2.2.2.2.2.2.2.2.2 hvalid.2.2.2.2.2
        (.forgettable rfl hwf.2.2.2.2.2.2.2.1)
  | deadShrBorrow hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.deadShrBorrow rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.2.2.2.2.2.2 hvalid.2.2.2
        (.forgettable rfl hwf.2.2.2.2.1)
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
                        BC.Ty.Closed] using (hwf.weak hinv.wellFormed.declsWf).toBC_closed)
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
        | forgettable heq hforget =>
            have hforgetTuple := heq.symm ▸ hforget
            have hforgetComponent :=
              hforgetTuple.tuple_get index hi
            rw [hget] at hforgetComponent
            exact .forgettable rfl hforgetComponent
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
                         BC.Ty.Closed] using (hwf.weak hinv.wellFormed.declsWf).toBC_closed)
                         hsourceTuple
                simp only [Value.toBC, BCValueChildSources] at hs
                have hcomponentSource :=
                  hs index (by simpa using hi)
                simpa only [List.getElem_map, hget] using
                  hcomponentSource)
  | @fieldAdt _ _ component T n consFlag αs τs values index _ Q
      hvalue hlookup hP hinner ih =>
      subst hvalue
      have henv' := henv.append
        (Read.fieldAdt rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hwfComponent := Values.WellFormed.get hwf.2.1 index hi
      have hvalidFields : Values.AllValidLifetimes Γ values := by
        cases αs with
        | none => simpa only [Value.AllValidLifetimes] using hvalid
        | some lfts =>
            simp only [Value.AllValidLifetimes] at hvalid
            exact hvalid.2.2
      have hvalidComponent :=
        Values.AllValidLifetimes.get hvalidFields index hi
      rw [hget] at hwfComponent hvalidComponent
      refine ih henv' hwfComponent hvalidComponent ?_
      · cases hevidence with
        | endable heq hend =>
            have hendAdt :
                (Value.adt T n consFlag αs τs values).Endable
                  D Δ (Γ.kill Alpha) :=
              heq.symm ▸ hend
            cases consFlag with
            | false =>
                simp only [Value.Endable] at hendAdt
                obtain ⟨lfts, he, hendBC⟩ := hendAdt
                subst αs
                obtain ⟨⟨T_d, hd, _, hα, hτ, _, hfields⟩, _, hwτs⟩ := hwf
                have hlenβ := (hα lfts rfl).symm
                have hlenτ := hτ.symm
                have hfieldData := hfields
                  (T_d.fieldTypes n lfts τs) rfl
                have hiField :
                    index < (T_d.fieldTypes n lfts τs).length := by
                  rw [← hfieldData.1]
                  exact hi
                have htype :=
                  hfieldData.2.2 rfl index hi hiField
                rw [hget] at htype
                have hwheader : BC.Ty.WellFormedL D Δ.toBC (.adt T lfts τs) :=
                  BC.Ty.WellFormedL.adt_iff.mpr
                    ⟨⟨T_d, hd, hlenβ.trans (length_coe lfts).symm, hlenτ⟩,
                      fun τ hτ => (hwτs τ hτ).toL⟩
                have hvalid_u := hvalid
                simp only [Value.AllValidLifetimes] at hvalid_u
                have hlive : (BC.Ty.adt T lfts τs).ValidLifetimes Γ := by
                  refine BC.Ty.ValidLifetimes_adt.mpr ⟨fun α hα => ?_, hvalid_u.2.1⟩
                  rw [coeLft_eq_map] at hα
                  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
                  exact BC.LftValidV_ofOpt.mpr (hvalid_u.1 a ha)
                have hsourceFields :=
                  endable_live_childSources hinv.wellFormed.declsWf hwheader hendBC hlive
                    ⟨coeList_LC lfts,
                      BC.Tys.LC_iff.mpr (fun τ hτ => (hwτs τ hτ).closed)⟩
                    T_d hd n
                simp only [map_toFree?_coe] at hsourceFields
                have hsourceField := hsourceFields index hiField
                exact Value.EndableEvidence.of_hasType htype
                  (.refl) hsourceField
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
                BCValueEndableSource D Δ Γ Alpha
                  (Value.adt T n consFlag αs τs values).toBC :=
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
                  (by simpa only [Value.toBC, BC.Ty.Closed] using (hwf.weak hinv.wellFormed.declsWf).toBC_closed)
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
                        (BC.Tys.LC_iff.mpr (fun τ hτ => (hwf.2.2 τ hτ).closed))
            | true => exact hunfold rfl
  | @fieldVariants _ _ component T n τs values V index _ Q
      hvalue hlookup hP hinner ih =>
      subst hvalue
      have henv' := henv.append
        (Read.fieldVariants rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hwfComponent := Values.WellFormed.get hwf.2.2 index hi
      have hvalidComponent :=
        Values.AllValidLifetimes.get hvalid.1 index hi
      rw [hget] at hwfComponent hvalidComponent
      refine ih henv' hwfComponent hvalidComponent ?_
      · cases hevidence with
        | endable heq hend =>
            have hendVariants :
                (Value.variants T n τs values V).Endable D Δ (Γ.kill Alpha) :=
              heq.symm ▸ hend
            simp only [Value.Endable] at hendVariants
            exact .endable rfl
              (by
                have hcomponent :=
                  hendVariants.1 values[index] (List.getElem_mem hi)
                rwa [hget] at hcomponent)
        | forgettable heq hforget =>
            have hforgetVariants := heq.symm ▸ hforget
            have hcomponent :=
              Forgettable.variants_get hforgetVariants index hi
            rw [hget] at hcomponent
            exact .forgettable rfl hcomponent
        | source heq hsource =>
            have hsourceVariants :
                BCValueEndableSource D Δ Γ Alpha
                  (Value.variants T n τs values V).toBC :=
              heq.symm ▸ hsource
            refine .source rfl ?_
            obtain ⟨T_d', hd', hn, hV, -⟩ := hwf.2.1
            obtain ⟨-, ⟨T_d, hd, -, hlenV, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hV.toL
            obtain rfl := hd.unique hd'
            rw [List.length_set] at hlenV
            have hs :=
              BCValueEndableSource_childSources hinv.wellFormed.declsWf
                (by simpa only [Value.toBC] using hwf.toBC)
                (by simpa only [Value.toBC, BC.Ty.Closed] using
                  (hwf.weak hinv.wellFormed.declsWf).toBC_closed)
                hsourceVariants
            simp only [Value.toBC, BCValueChildSources] at hs
            have hcomponentSource :=
              hs n _ (BC.Variants.lookup_set_self (by omega)) index (by simpa using hi)
            simpa only [List.getElem_map, hget] using hcomponentSource

/-- The endable evidence below a root covered by endable sources
    (`Value.HardCovered`): following the read, the first endable source met gives the
    evidence, which `read_endableEvidence` carries down to the target; the target cannot
    be met before, since its head has a dying hard lifetime. -/
private theorem Env.ReorgInvariant.hardCovered_endableEvidence {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {P : PathElems} :
    ∀ {pos : Nat} {π : PathElems} {root target : Value},
      EnvRead Ω ⟨pos, π⟩ root →
      root.HardCovered D Δ (Γ.kill Alpha) →
      Read root P target →
      ¬ target.HardHeadLive (Γ.kill Alpha) →
      target.EndableEvidence D Δ Γ Alpha := by
  induction P with
  | nil =>
      intro pos π root target henv hcov hread hhard
      have heq : target = root := by
        cases hread with
        | base _ h => exact h
        | var _ hP | derefBox _ hP | derefMutBorrow _ hP | cyclicMutBorrow _ hP
        | virtualMutLoan _ hP | fakeMutLoan _ hP | bot _ hP | shrLoan _ hP
        | deadShrBorrow _ hP | deadMutBorrow _ hP
        | activatedResBorrow _ hP | resLoan _ hP | activatedResLoan _ hP
        | cyclicResLoan _ hP | fieldTuple _ _ hP | fieldAdt _ _ hP | fieldVariants _ _ hP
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {target : Value}
    (htarget : EnvRead Ω π target)
    (hcur : π.pos < Ω.curFrame.bindings.length)
    (hhard : ¬ target.HardHeadLive (Γ.kill Alpha)) :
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
          have hanon : Env.AnonDroppable D Δ (Γ.kill Alpha) Ω :=
            hinv.anonDroppable
          exact hinv.read_endableEvidence hrootRead hrootWf hrootValid
            (.forgettable rfl (hanon (b := .anon) (v := root) hmem rfl)) hinner

private theorem Env.ReorgInvariant.envRead_endableTargetFact {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {target : Value} {ℓ : LoanId}
    (htarget : EnvRead Ω π target)
    (hcur : π.pos < Ω.curFrame.bindings.length)
    (hhard : ¬ target.HardHeadLive (Γ.kill Alpha))
    (hshape : EndableTargetShape ℓ target) :
    EndableTargetFact D Δ Γ Alpha ℓ target :=
  (hinv.envRead_endableEvidence htarget hcur hhard).targetFact hinv.wellFormed.declsWf
    (Env.wellFormed_read_at hinv.wellFormed.bindingsWf htarget hinv.wellFormed.declsWf)
    (hinv.allValid.read htarget) hshape

private theorem Env.ReorgInvariant.endableEvidence_of_deadReal {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {v : Value} {a : Lifetime} (hr : EnvRead Ω π v)
    (hd : BC.LftDead (Γ.kill Alpha) (some a))
    (hreal : v.FrozenLifetimes Γ → a ∈ Γ.frozen)
    (hnh : v.HardHeadLive (Γ.kill Alpha) → BC.LftLive (Γ.kill Alpha) a) :
    v.EndableEvidence D Δ Γ Alpha := by
  have hcur : π.pos < Ω.curFrame.bindings.length := by
    by_contra hout
    have hf := Env.frozenLifetimes_of_envRead_not_curFrame hinv.outerFrozen hr hout
    exact hd.not_live (hinv.group.frozen_live (hreal hf))
  exact hinv.envRead_endableEvidence hr hcur (fun h => hd.not_live (hnh h))

private theorem Env.ReorgInvariant.pending_resLoan_current {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β : Option Lifetime}
    {α : Option Lifetime} {p f : BC.Ty} {ts : List BC.Ty} {current : Value}
    (hr : EnvRead Ω π (.resLoan res ℓ α₀ α p current vis β₀ β f ts))
    (hd : BC.LftDead (Γ.kill Alpha) (some α₀)) :
    HasType D Δ (Γ.kill Alpha) ∅ current p ∧
      Forgettable D Δ (Γ.kill Alpha) ∅ true current := by
  have hDw := hinv.wellFormed.declsWf
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf
  cases res with
  | false => exact (hw.2.2.2.2.2.2.2.1 rfl).2
  | true =>
      have he := hinv.endableEvidence_of_deadReal hr hd (fun hf => hf.1) (fun h => h.1)
      have hs := he.toSource hinv.wellFormed.declsWf hw (hinv.allValid.read hr)
      have hs' : BCValueEndableSource D Δ Γ Alpha
          (.resLoan α p current.toBC β (latestFuture f ts)) := by
        simpa only [Value.toBC] using hs
      obtain ⟨ht, hf⟩ := (hs'.deadBorrow hinv.wellFormed.declsWf
        (by simpa only [Value.toBC] using (hw.weak hDw).toBCWF)
        (by simpa only [Value.toBC] using (hw.weak hDw).toBC_closed)).1 (by rw [BC.LftVar.toFree?_monadLift]; exact .leDead hd hw.1)
      exact ⟨ht, Forgettable.of_toBC hinv.wellFormed.declsWf
        (hw.2.2.2.1.to_empty_alpha (fun _ h => BC.LftSet.dead_of_mem_filterLe hd h))
        (hinv.allValid.read hr).2.2.2.2.1 rfl hf⟩

private theorem Env.ReorgInvariant.pending_resBorrow_return {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Ty} {ts : List BC.Ty}
    (hr : EnvRead Ω π (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f))
    (hd : BC.LftDead (Γ.kill Alpha) (some β₀)) :
    BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ (latestFuture p ts) f := by
  have hDw := hinv.wellFormed.declsWf
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf
  have he := hinv.endableEvidence_of_deadReal hr hd (fun hf => hf.2.2.1) (fun h => h.2.2)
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Ty} {ts : List BC.Ty}
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts))
    (hd : BC.LftDead (Γ.kill Alpha) (some β₀)) :
    BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ (latestFuture p ts) f := by
  have hDw := hinv.wellFormed.declsWf
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf
  have he := hinv.endableEvidence_of_deadReal hr hd (fun hf => hf.1) (fun h => h)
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v : Value}
    (hread : EnvRead Ω π
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hα₀ : ¬ BC.LftLive (Γ.kill Alpha) α₀)
    {π_l : Path} {vis : Bool} {α_l : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hloan : EnvRead Ω π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs)) :
    HasType D Δ (Γ.kill Alpha) ∅ v τ_f := by
  have hcur : π.pos < Ω.curFrame.bindings.length := by
    by_contra hout
    have hfrozen := Env.frozenLifetimes_of_envRead_not_curFrame
      hinv.outerFrozen hread hout
    exact hα₀ (hinv.group.frozen_live hfrozen.1)
  have htarget :=
    hinv.envRead_endableTargetFact hread hcur (fun h => hα₀ h)
      (Or.inl ⟨α₀, α, τ_p_0, τ_p, v, rfl⟩)
  have hpromise :
      HasType D Δ (Γ.kill Alpha) ∅ v τ_p := by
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
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime) (Ω : Env) : Prop where
  | resBorrow : ∀ {π : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
      {β : Option Lifetime} {p f₀ f : BC.Ty} {ts : List BC.Ty},
      EnvRead Ω π (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f) →
      BC.LftDead (Γ.kill Alpha) (some α₀) →
      (∀ {π_l : Path} {res vis : Bool} {α_l β_l : Option Lifetime}
        {p_l f_l : BC.Ty} {ts_l : List BC.Ty} {current : Value},
        EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l) →
        HasType D Δ (Γ.kill Alpha) ∅ current p ∧
          Forgettable D Δ (Γ.kill Alpha) ∅ true current) →
      (BC.LftDead (Γ.kill Alpha) (some β₀) →
        BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ (latestFuture p ts) f) →
      HardReady D Δ Γ Alpha Ω
  | cyclicResBorrow : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β : Option Lifetime} {f₀ f p : BC.Ty} {ts : List BC.Ty},
      EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) →
      BC.LftDead (Γ.kill Alpha) (some β₀) →
      BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ (latestFuture p ts) f →
      HardReady D Δ Γ Alpha Ω
  | shrBorrow : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Ty}
      {α : Option Lifetime} {τ : BC.Ty},
      EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ) →
      (¬ BC.LftLive (Γ.kill Alpha) α₀) →
      HardReady D Δ Γ Alpha Ω
  | virtualMutLoan : ∀ {π : Path} {α₀ α : Lifetime}
      {v : Value} {τ_f : BC.Ty} {τs : List BC.Ty},
      EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs) →
      (¬ BC.LftLive (Γ.kill Alpha) α₀) →
      v.NoHardPendingIn (Γ.kill Alpha) →
      HardReady D Δ Γ Alpha Ω
  | mutBorrow : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {v : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) →
      (¬ BC.LftLive (Γ.kill Alpha) α₀) →
      (∀ {π_l : Path} {vis : Bool} {α_l : Lifetime}
        {τ_f : BC.Ty} {τs : List BC.Ty},
        EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
        HasType D Δ (Γ.kill Alpha) ∅ v τ_f) →
      HardReady D Δ Γ Alpha Ω
  /-- A hard cyclic mutable loan has a nonempty target-dead current lifetime. It
      stores no value and has no initial lifetime, so `ReorgEnd-CyclicMutableLoan`
      ends it in a single simple step. -/
  | cyclicMutLoan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty},
      EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      (¬ BC.LftValid (Γ.kill Alpha) α) →
      HardReady D Δ Γ Alpha Ω

private theorem Env.ReorgInvariant.ready_resBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Ty} {ts : List BC.Ty}
    (hr : EnvRead Ω π (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f))
    (hd : BC.LftDead (Γ.kill Alpha) (some α₀)) : Env.HardReady D Δ Γ Alpha Ω := by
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Ty} {ts : List BC.Ty}
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts))
    (hd : BC.LftDead (Γ.kill Alpha) (some β₀)) : Env.HardReady D Δ Γ Alpha Ω :=
  .cyclicResBorrow hr hd (hinv.pending_cyclicResBorrow_return hr hd)

private theorem Env.ReorgInvariant.ready_of_hardMutBorrowSet {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hne : (Ω.hardMutBorrowSetFor (Γ.kill Alpha)).Nonempty) :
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hpos : 0 < Ω.hardCountIn (Γ.kill Alpha)) :
    Env.HardReady D Δ Γ Alpha Ω := by
  by_cases hne : (Ω.hardMutBorrowSetFor (Γ.kill Alpha)).Nonempty
  · exact hinv.ready_of_hardMutBorrowSet hne
  · obtain ⟨π, r, hread, hhead, hinner⟩ :=
      Env.hardCount_pos_ready_read hpos
    cases hhead with
    | resBorrow hr hpending =>
        subst hr
        have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
        refine hinv.ready_resBorrow hread (.dead rfl ?_)
        intro hl
        exact hpending ⟨hl, hw.1.live hl, hw.2.2.1.live hl⟩
    | resLoan hr hpending =>
        subst hr
        have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
        obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hborrow, hp, hf⟩ :=
          hinv.wellFormed.rlToRb hread
        refine hinv.ready_resBorrow hborrow (.dead rfl ?_)
        intro hl
        have hβ₀ := hw.2.2.1.live hl
        obtain ⟨β, he, hβ⟩ := hw.2.1.live_right _ rfl hβ₀
        refine hpending ⟨hl, hβ₀, ?_⟩
        rw [he]
        exact BC.LftValid_some.mpr hβ
    | cyclicResBorrow hr hpending =>
        subst hr
        exact hinv.ready_cyclicResBorrow hread (.dead rfl hpending)
    | cyclicResLoan hr hpending =>
        subst hr
        have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
        obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hborrow, ht, hf⟩ :=
          hinv.wellFormed.crlToCrb hread
        refine hinv.ready_cyclicResBorrow hborrow (.dead rfl ?_)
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
        have hfixed : ¬ BC.LftLive (Γ.kill Alpha) α'₀ := by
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hready : Env.HardReady D Δ Γ Alpha Ω)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Γ.kill Alpha)) :
    ∃ Ω',
      ReorgEnd.Checked D Δ (Γ.kill Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.kill Alpha) ∧
      Ω'.hardCountIn (Γ.kill Alpha) < Ω.hardCountIn (Γ.kill Alpha) ∧
      BC.Env.EndLifetimes D (Γ.kill Alpha) Ω'.toBC Ω'_r := by
  cases hready with
  | @resBorrow π_b res_b ℓ α₀ α_b β₀ β_b p_b f_b_0 f_b ts_b hborrow hdead htyped hreturn =>
      obtain ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, current, hloan, hpromise, hfuture⟩ :=
        hinv.wellFormed.rbToRl hborrow
      obtain ⟨hcurrent, hforgetCurrent⟩ := htyped hloan
      rcases hloan.resBorrow_disjoint_or_inside hborrow with hdisj | ⟨P, hπ, hinner⟩
      · by_cases hpaired : ∃ (k : LoanId) (a₀ : Lifetime) (a_l : Option Lifetime)
            (p_i : BC.Ty) (child : Value) (b₀ b_l : Lifetime)
            (f_i : BC.Ty) (ts_i : List BC.Ty)
            (π_i : Path) (res_b_i : Bool) (a_b : Lifetime) (b_b : Option Lifetime)
            (p_ib f_ib_0 f_ib : BC.Ty) (ts_ib : List BC.Ty),
            current = .resLoan false k a₀ a_l p_i child true b₀ b_l f_i ts_i ∧
            EnvRead Ω π_i (.resBorrow res_b_i k a₀ a_b p_ib ts_ib b₀ b_b f_ib_0 f_ib) ∧
            BC.LftDead (Γ.kill Alpha) (some a₀) ∧
            child.NoHardPendingIn (Γ.kill Alpha) ∧
            BC.LftLive (Γ.kill Alpha) b₀ ∧ BC.LftLive (Γ.kill Alpha) b_l ∧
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
            hdead hinnerDead hcurrent hfuture hp_i hf_i hnh hb₀ (BC.LftValid_some.mpr (hb_l))
            houterPos hinnerLoanPos hinnerBorrowPos
        case neg =>
          obtain ⟨Ω₁, Ω₂, returned, hseq, hto, hw, hl, hlinks, hwLoan, hwBorrow, hstep, hstrict, htarget⟩ :=
            hinv.resBorrow_activation_step hloan hborrow hdead hdisj hcurrent
          have hnosb₂ : Ω₂.NoHardShrBorrow (Γ.kill Alpha) :=
            Env.resBorrow_activation_noHardShr hloan hlinks hwLoan hwBorrow hnosb
          have hlocal := hinv.resBorrow_activation_local hloan hborrow hdead hdisj hw hto hl
            hwLoan hwBorrow
          refine ⟨Ω₂, ReorgEnd.Checked.single hinv.wellFormed hinv.cyclicResPairsUnderVar hstep,
            ?_, hnosb₂, hstrict, htarget⟩
          have hlLoan := hinv.allValid.read hloan
          have hlBorrow := hinv.allValid.read hborrow
          have hwCurrent := (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf).2.2.2.1
          have hlCurrentBC : current.toBC.ValidLifetimes Γ :=
            toBC_allLive (hwCurrent.weak hinv.wellFormed.declsWf) hlLoan.2.2.2.2.1 rfl
          have hl₁ := hwLoan.allValid hinv.allValid hloan (Value.resLoan_activated_lifetimes hlLoan hlCurrentBC)
          have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
          have hl₂ := hwBorrow.allValid hl₁ hb₁ (Value.resBorrow_activated_lifetimes hlBorrow hl)
          have hcurL : π_l.pos < Ω.curFrame.bindings.length := by
            by_contra hout
            have hf := Env.frozenLifetimes_of_envRead_not_curFrame hinv.outerFrozen hloan hout
            exact hdead.not_live (hinv.group.frozen_live hf.1)
          have hcurB : π_b.pos < Ω.curFrame.bindings.length := by
            by_contra hout
            have hf := Env.frozenLifetimes_of_envRead_not_curFrame hinv.outerFrozen hborrow hout
            exact hdead.not_live (hinv.group.frozen_live hf.1)
          have hf₁ := hinv.outerFrozen.envWrite_of_lt hwLoan hcurL
          have hf₂ := hf₁.envWrite_of_lt hwBorrow (by rw [hwLoan.curFrame_bindings_length]; exact hcurB)
          suffices hwf : Env.WellFormed D Δ (Γ.kill Alpha) Ω₂ true by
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
                    (fun hf => hdead.not_live ((Γ.kill Alpha).frozenLive hf.1)))
                  (hinv.wellFormed.envRead_no_var_of_not_frozen hborrow
                    (fun hf => hdead.not_live ((Γ.kill Alpha).frozenLive hf.1)))
                  (by simp only [Value.activationMutLoan, Value.reservedFutureView,
                        apply_ite Call.varPayloads, Call.varPayloads, ite_self])
                  (by simp only [Call.varPayloads])
                  (by simpa only [apply_ite Call.varPayloads, Call.varPayloads, ite_self]
                        using Call.sequence_varPayloads hseq)
                borrowDepAcyclic := hstep.borrowDepAcyclic hinv.borrowDepAcyclic }
          have hlocal₁ := hinv.resBorrow_activation_loan_local hloan hdead hwLoan
          exact Env.activateReserved_wellFormed hinv.wellFormed hloan hborrow hdisj hlinks
            hwLoan hwBorrow hlocal₁.bindingsWf hlocal.bindingsWf
            hdead hcurrent hfuture hseq hw hto hnosb
      · obtain ⟨Ω', cut, hwrite, hlocal, hto, houterWrite, hstep, hstrict, htarget⟩ :=
          hinv.resBorrow_cyclic_step hloan hinner hdead
        have hnosb' : Ω'.NoHardShrBorrow (Γ.kill Alpha) :=
          Env.resBorrow_cyclic_noHardShr hloan hwrite houterWrite hnosb
        have hforgetCut := hlocal.forgettable ForgetSide.inside hforgetCurrent
        have hlLoan := hinv.allValid.read hloan
        have hlBorrow := hinv.allValid.read hborrow
        have hlCut : cut.AllValidLifetimes Γ :=
          hlLoan.2.2.2.2.1.write hwrite (Value.resBorrow_cyclic_lifetimes hlBorrow)
        have hlocal' := hinv.resBorrow_cyclic_local hloan hdead hlocal.wellFormed hto
          hforgetCut hlCut houterWrite
        refine ⟨Ω', ReorgEnd.Checked.single hinv.wellFormed hinv.cyclicResPairsUnderVar hstep,
          ?_, hnosb', hstrict, htarget⟩
        have hlCutBC : cut.toBC.ValidLifetimes Γ :=
          toBC_allLive (hlocal.wellFormed.weak hinv.wellFormed.declsWf) hlCut rfl
        have hlOut := houterWrite.allValid hinv.allValid hloan
          (Value.resLoan_cyclic_lifetimes hlLoan hlCut hlCutBC)
        have hcur : π_l.pos < Ω.curFrame.bindings.length := by
          by_contra hout
          have hf := Env.frozenLifetimes_of_envRead_not_curFrame hinv.outerFrozen hloan hout
          exact hdead.not_live (hinv.group.frozen_live hf.1)
        suffices hwf : Env.WellFormed D Δ (Γ.kill Alpha) Ω' true by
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
                  (fun hf => hdead.not_live ((Γ.kill Alpha).frozenLive hf.1)))
                (by
                  have he := hwrite.varPayloads_eq_of_no_var hinner
                    (hinv.wellFormed.read_no_var_of_not_frozen
                      (hloan.append (.resLoan rfl rfl (.base rfl rfl))) hinner
                      (fun hf => hdead.not_live ((Γ.kill Alpha).frozenLive hf.1)))
                    (by simp only [apply_ite Call.varPayloads, Call.varPayloads, ite_self])
                  simpa only [Value.activationCyclicResLoan, Value.reservedFutureView,
                    apply_ite Call.varPayloads, Call.varPayloads, ite_self] using he)
              borrowDepAcyclic := hstep.borrowDepAcyclic hinv.borrowDepAcyclic }
        exact Env.activateCyclic_wellFormed hinv.wellFormed hloan hinner hwrite hto houterWrite
          hlocal.wellFormed hlocal'.bindingsWf hdead hcurrent hfuture hforgetCurrent hnosb hlCut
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
            hwF, hlF, hlinksP, hlinksF, hmass, hcutMass⟩ :=
          hinv.prepare_cyclicResBorrow_return hloan hinner hcurrent hfuture hdead hreturn
        obtain ⟨Ω', β'_l, hβ, houterWrite, hstep, hstrict, htarget⟩ :=
          hinv.cyclicResBorrow_return_step hloan hinner hdead hwrite hseqP hseqF htoF
            (lt_of_le_of_lt hmass hcutMass)
        have hnosb' : Ω'.NoHardShrBorrow (Γ.kill Alpha) :=
          Env.cyclicResBorrow_return_noHardShrBorrow hloan hwrite hlinksP hlinksF houterWrite hnosb
        refine ⟨Ω', ReorgEnd.Checked.single hinv.wellFormed hinv.cyclicResPairsUnderVar hstep,
          ?_, hnosb', hstrict, htarget⟩
        have hlocal := hinv.preserve_cyclicResBorrow_return_local hloan hdead hβ htoF hwF hlF
          houterWrite
        have hlLoan := hinv.allValid.read hloan
        have hβValid : BC.LftValid Γ β'_l := by
          rw [hβ]
          split
          · exact Or.inl rfl
          · exact (BC.LftValid_some.mpr (hlLoan.2.1))
        have hlNew : (if vis then Value.fakeMutLoan β'_l v_f else v_f).AllValidLifetimes Γ := by
          cases vis with
          | false => exact hlF
          | true => exact ⟨hβValid, hlF⟩
        have hcurFrame : π_l.pos < Ω.curFrame.bindings.length := by
          by_contra hout
          have hf := Env.frozenLifetimes_of_envRead_not_curFrame hinv.outerFrozen hloan hout
          exact hdead.not_live (hinv.group.frozen_live hf.1)
        suffices hwf : Env.WellFormed D Δ (Γ.kill Alpha) Ω' true by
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
                  (fun hf => hdead.not_live ((Γ.kill Alpha).frozenLive hf.1)))
                (by
                  have he := hwrite.varPayloads_eq_of_no_var hinner
                    (hinv.wellFormed.read_no_var_of_not_frozen
                      (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl))) hinner
                      (fun hf => hdead.not_live ((Γ.kill Alpha).frozenLive hf.1)))
                    (by simp only [Call.varPayloads])
                  have hs := (Call.sequence_varPayloads hseqF).trans
                    ((Call.sequence_varPayloads hseqP).trans he)
                  cases vis with
                  | false | true =>
                      simpa only [Bool.false_eq_true, ↓reduceIte, Call.varPayloads] using hs)
              borrowDepAcyclic := hstep.borrowDepAcyclic hinv.borrowDepAcyclic }
        have hlinks := hlinksP.compose hlinksF
        have hwBorrow := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
        have hβDead : BC.LftDead (Γ.kill Alpha) β_b := .leDead hdead hwBorrow.1
        have hbackCut : BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅
            (Value.deadMutBorrow none f_b_0 f_b p (latestFuture p ts_b) none).toBC
            (Value.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b).toBC := by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hβDead) (.refl) (.refl)
        have hbackRoot : BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅
            (if vis then Value.fakeMutLoan β'_l v_f else v_f).toBC
            (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).toBC := by
          have hle : BC.LftLe (Γ.kill Alpha) β'_l (some β_l) := by
            rw [hβ]
            split
            · exact .deadLe (.emptyDead rfl)
            · exact .refl
          cases vis with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, htoF]
              exact .refl
          | true =>
              simp only [↓reduceIte, Value.toBC, htoF]
              exact .mutLoan rfl rfl hle (.refl)
        have hreserved := Env.returnReserved_reservedPairs hloan hinner hwrite hlinks houterWrite
          hbackCut hbackRoot hinv.wellFormed
        have hcutShared : cut.SharedLoanUnique :=
          Env.returnReserved_cut_sharedLoanUnique hloan hwrite hinv.wellFormed
        have hreturnedShared : v_f.SharedLoanUnique :=
          hseqF.sharedLoanUnique (hseqP.sharedLoanUnique hcutShared)
        have htypeF : HasType D Δ (Γ.kill Alpha) ∅ v_p f_l := by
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
              hseqP hseqF htypeF htoF hwF hdead houterWrite hlocal.bindingsWf hnosb }
  | shrBorrow hread hα₀ =>
      exact (hα₀ (hnosb hread)).elim
  | virtualMutLoan hread hα₀ hhard =>
      obtain ⟨Ω', v, α, hsteps, hread',
          hvalid, hnone, hlt, htarget, hinv', hnosb'⟩ :=
        hinv.end_virtualMutLoan_dead_checked hread (.dead rfl hα₀) hhard hnosb
      exact ⟨Ω', hsteps, hinv', hnosb', hlt, htarget⟩
  | mutBorrow hread hα₀ hfuture =>
      rcases hinv.end_mutBorrow_dead_checked hread (.dead rfl hα₀) hfuture hnosb with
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
      have hdead : BC.LftDead (Γ.kill Alpha) α := by
        cases α with
        | none => exact (hmem (Or.inl rfl)).elim
        | some a => exact .dead rfl (fun h => hmem (BC.LftValid_some.mpr h))
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists (new := .cyclicMutLoan vis ℓ Α_c none τ_f τs)
      have hstep : DirectSimpleEnd (Γ.kill Alpha) Ω Ω' :=
        .cyclicMutLoan hread hmem hdead hwrite
      obtain ⟨hinv', hnosb'⟩ := hinv.preserve_simple hnosb hstep
      obtain ⟨Ω_r, hto, hend⟩ := hinv.bcEnd
      rw [← hto] at hend
      refine ⟨Ω', ReorgEnd.Checked.single hinv.wellFormed hinv.cyclicResPairsUnderVar hstep.toDirect,
        hinv', hnosb', ?_,
        hstep.endTarget hend⟩
      refine Env.hardCount_write_lt hread hwrite ?_
      cases α with
      | none => exact (hmem (Or.inl rfl)).elim
      | some a =>
          rw [Value.hardCountIn_cyclicMutLoan, Value.hardCountIn_cyclicMutLoan]
          rw [if_pos hmem]
          split
          · next hnone => exact absurd (Or.inl rfl) hnone
          · exact Nat.zero_lt_one

private theorem Env.HardReady.perform {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hready : Env.HardReady D Δ Γ Alpha Ω)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Γ.kill Alpha)) :
    ∃ Ω',
      ReorgEnd D Δ (Γ.kill Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.kill Alpha) ∧
      Ω'.hardCountIn (Γ.kill Alpha) < Ω.hardCountIn (Γ.kill Alpha) ∧
      BC.Env.EndLifetimes D (Γ.kill Alpha) Ω'.toBC Ω'_r := by
  obtain ⟨Ω', hs, hi, hn, hm, ht⟩ := hready.perform_checked hinv hnosb
  exact ⟨Ω', hs.toReorgEnd, hi, hn, hm, ht⟩

theorem Env.ReorgInvariant.runHard_checked {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Γ.kill Alpha)) :
    ∃ Ω',
      ReorgEnd.Checked D Δ (Γ.kill Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.kill Alpha) ∧
      Ω'.AllNoHard (Γ.kill Alpha) := by
  induction hmeasure : Ω.hardCountIn (Γ.kill Alpha) using
      Nat.strong_induction_on generalizing Ω with
  | h n ih =>
    by_cases hzero : Ω.hardCountIn (Γ.kill Alpha) = 0
    · exact ⟨Ω, .refl, hinv, hnosb,
        Env.hardCount_eq_zero.mp hzero⟩
    · have hpos : 0 < Ω.hardCountIn (Γ.kill Alpha) :=
        Nat.pos_of_ne_zero hzero
      have hready := hinv.exists_hardReady hpos
      obtain ⟨Ω₁, hsteps, hinv₁, hnosb₁,
          hlt, htarget⟩ :=
        hready.perform_checked hinv hnosb
      obtain ⟨Ω', hrest, hinv', hnosb', hhard'⟩ :=
        ih (Ω₁.hardCountIn (Γ.kill Alpha)) (by omega)
          hinv₁ hnosb₁ rfl
      exact ⟨Ω', hsteps.trans hrest,
        hinv', hnosb', hhard'⟩

theorem Env.ReorgInvariant.runHard {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Γ.kill Alpha)) :
    ∃ Ω',
      ReorgEnd D Δ (Γ.kill Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.kill Alpha) ∧
      Ω'.AllNoHard (Γ.kill Alpha) := by
  obtain ⟨Ω', hs, hi, hn, hh⟩ := hinv.runHard_checked hnosb
  exact ⟨Ω', hs.toReorgEnd, hi, hn, hh⟩

end BorrowCheck.LLBCA

end
