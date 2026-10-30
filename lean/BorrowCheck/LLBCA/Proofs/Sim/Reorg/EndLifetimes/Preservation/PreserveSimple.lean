module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.UnderVar

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Endpoint
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.DeadLifetimes
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenInvWrite
public import BorrowCheck.LLBCA.Proofs.Typing.ChainDeadNorm

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem dead_of_invalid {Γ : BC.LftCtx} {α : Option Lifetime}
    (h : ¬ BC.LftLiveOpt Γ α) : BC.LftDead Γ α := by
  cases α with
  | none => exact .empty
  | some a => exact .mem h

private theorem normalize_le {Γ : BC.LftCtx} (α : Option Lifetime) :
    BC.LftLe Γ (BC.LftCtx.endLft Γ α) α := by
  by_cases hd : BC.LftDead Γ α
  · simpa only [BC.LftCtx.endLft, if_pos hd] using (BC.LftLe.deadLe (β := α) .empty)
  · simpa only [BC.LftCtx.endLft, if_neg hd] using (BC.LftLe.refl (α := α) rfl)

private theorem le_normalize {Γ : BC.LftCtx} (α : Option Lifetime) :
    BC.LftLe Γ α (BC.LftCtx.endLft Γ α) := by
  by_cases hd : BC.LftDead Γ α
  · simpa only [BC.LftCtx.endLft, if_pos hd] using (BC.LftLe.deadLe (β := none) hd)
  · simpa only [BC.LftCtx.endLft, if_neg hd] using (BC.LftLe.refl (α := α) rfl)

private theorem normalize_dead {Γ : BC.LftCtx} {α : Option Lifetime} :
    BC.LftDead Γ (BC.LftCtx.endLft Γ α) ↔ BC.LftDead Γ α :=
  ⟨fun hd => .leDead hd (le_normalize α), fun hd => .leDead hd (normalize_le α)⟩

private theorem kill_normalize (Γ : BC.LftCtx) (α : Option Lifetime) :
    Γ.kill (BC.LftCtx.endLft Γ α) = Γ.kill α := by
  by_cases hd : BC.LftDead Γ α
  · rw [BC.LftCtx.endLft, if_pos hd, BC.LftCtx.kill_eq_of_dead hd]
    rfl
  · rw [BC.LftCtx.endLft, if_neg hd]

private theorem endLftOpt_coe (Γ : BC.LftCtx) (α : Option Lifetime) :
    endLftOpt Γ α = BC.LftCtx.endLft Γ α := rfl

private theorem normalizeL_le {Γ : BC.LftCtx} (α : Option Lifetime) :
    BC.LftLe Γ (endLftOpt Γ α) α :=
  normalize_le α

private theorem le_normalizeL {Γ : BC.LftCtx} (α : Option Lifetime) :
    BC.LftLe Γ α (endLftOpt Γ α) :=
  le_normalize α

private theorem notForbidden_endLft {Γ : BC.ExtLftCtx} {α : Option Lifetime}
    (h : Γ.NotForbidden α) : Γ.NotForbidden (BC.LftCtx.endLft Γ.ctx α) := by
  by_cases hd : BC.LftDead Γ.ctx α
  · rw [BC.LftCtx.endLft, if_pos hd]
    intro a ha
    cases ha
  · rw [BC.LftCtx.endLft, if_neg hd]
    exact h

private theorem extKill_normalize (Γ : BC.ExtLftCtx) (α : Option Lifetime) :
    Γ.kill (BC.LftCtx.endLft Γ.ctx α) = Γ.kill α := by
  simp only [BC.ExtLftCtx.kill, kill_normalize]

private theorem extKill_dead {Γ : BC.ExtLftCtx} {α : Option Lifetime}
    (hd : BC.LftDead Γ.ctx α) : Γ.kill α = Γ.kill none := by
  simp only [BC.ExtLftCtx.kill, BC.LftCtx.kill_eq_of_dead hd,
    BC.LftCtx.kill_eq_of_dead BC.LftDead.empty]

private theorem extSealRefl {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ₀ : BC.LftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} (τ : BC.Value) :
    BC.ExtSubtype D Δ (BC.ExtLftCtx.ext Γ₀).seal Α m τ τ := by
  rw [BC.ExtLftCtx.seal_ext]
  exact BC.ExtSubtype.refl_ext τ

private theorem extForgettable_normalize_borrow {D Δ} {Γ : BC.ExtLftCtx} {μ Α inside}
    {α : Option Lifetime} {p c}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.mutBorrow α p c)) :
    BC.ExtForgettable D Δ Γ μ Α inside (.mutBorrow (BC.LftCtx.endLft Γ.ctx α) p c) := by
  cases h with
  | symbolic hv | ifThenElse hv => cases hv
  | mutBorrow hv hnf hs hf =>
      injection hv with hα hp hc
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hp hc
      exact .mutBorrow rfl (notForbidden_endLft hnf) (by rw [extKill_normalize]; exact hs)
        hf.mu_endLft.change_alpha_inside
  | lit hv | var hv | tuple hv | shrBorrow hv | mutLoan hv | shrLoan hv
  | resLoan hv | resBorrow hv | box hv | bot hv | adt hv | cons hv | consExists hv
  | struct hv | fnPtr hv => cases hv

private theorem extForgettable_normalize_loan {D Δ} {Γ : BC.ExtLftCtx} {μ Α inside}
    {α : Option Lifetime} {f}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.mutLoan α f)) :
    BC.ExtForgettable D Δ Γ μ Α inside (.mutLoan (BC.LftCtx.endLft Γ.ctx α) f) := by
  cases h with
  | symbolic hv | ifThenElse hv => cases hv
  | mutLoan hv hnf hf hs =>
      injection hv with hα hf'
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hf'
      exact .mutLoan rfl (notForbidden_endLft hnf) hf (hs.imp_right normalize_dead.mpr)
  | lit hv | var hv | tuple hv | shrBorrow hv | mutBorrow hv | shrLoan hv
  | resLoan hv | resBorrow hv | box hv | bot hv | adt hv | cons hv | consExists hv
  | struct hv | fnPtr hv => cases hv

private theorem extForgettable_normalize_reservedLoan {D Δ} {Γ : BC.ExtLftCtx} {μ Α inside}
    {α β : Option Lifetime} {p c f}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.resLoan α p c β f)) :
    BC.ExtForgettable D Δ Γ μ Α inside
      (.resLoan (BC.LftCtx.endLft Γ.ctx α) p c (BC.LftCtx.endLft Γ.ctx β) f) := by
  cases h with
  | symbolic hv | ifThenElse hv => cases hv
  | resLoan hv hb hl =>
      injection hv with hα hp hc hβ hf
      rw [BC.LftVar.monadLift_inj] at hα hβ
      subst hα hp hc hβ hf
      exact .resLoan rfl (extForgettable_normalize_borrow hb)
        (extForgettable_normalize_loan hl)
  | lit hv | var hv | tuple hv | shrBorrow hv | mutBorrow hv | shrLoan hv
  | mutLoan hv | resBorrow hv | box hv | bot hv | adt hv | cons hv | consExists hv
  | struct hv | fnPtr hv => cases hv

private theorem extForgettable_normalize_reservedBorrow {D Δ} {Γ : BC.ExtLftCtx} {μ Α inside}
    {α β : Option Lifetime} {p f}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.resBorrow α p β f)) :
    BC.ExtForgettable D Δ Γ μ Α inside
      (.resBorrow (BC.LftCtx.endLft Γ.ctx α) p (BC.LftCtx.endLft Γ.ctx β) f) := by
  cases h with
  | symbolic hv | ifThenElse hv => cases hv
  | resBorrow hv hb =>
      injection hv with hα hp hβ hf
      rw [BC.LftVar.monadLift_inj] at hα hβ
      subst hα hp hβ hf
      exact .resBorrow rfl (extForgettable_normalize_borrow hb)
  | lit hv | var hv | tuple hv | shrBorrow hv | mutBorrow hv | shrLoan hv
  | mutLoan hv | resLoan hv | box hv | bot hv | adt hv | cons hv | consExists hv
  | struct hv | fnPtr hv => cases hv

private theorem frozenOpt_not_dead
    {Γ : LftCtx} {α : Option Lifetime}
    (hfrozen : BC.LftFrozenOpt Γ.hiddenAsFrozen α)
    (hdead : BC.LftDead Γ α) : False := by
  cases α with
  | none => exact hfrozen
  | some α =>
      cases hdead with
      | mem hn => exact hn (Γ.hiddenAsFrozen.frozenLive hfrozen)

private theorem frozenOpt_valid {Γ : LftCtx} {α : Option Lifetime}
    (hf : BC.LftFrozenOpt Γ.hiddenAsFrozen α) : BC.LftLiveOpt Γ α := by
  cases α with
  | none => trivial
  | some a => exact Γ.hiddenAsFrozen.frozenLive hf

/-- Inversion of `BC.ExtForgettable-MutableBorrow`. -/
private theorem extForgettable_mutBorrow_inv {Δ' : BC.TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool}
    {β : Option Lifetime} {τ_p τ_c : BC.Value}
    (h : BC.ExtForgettable D Δ' Γ μ Α inside (.mutBorrow β τ_p τ_c)) :
    Γ.NotForbidden β ∧ BC.ExtSubtype D Δ' (Γ.kill β) ∅ .regular τ_c τ_p ∧
      BC.ExtForgettable D Δ' Γ β ∅ true τ_c := by
  cases h with
  | mutBorrow htarget hnf hsub hinner =>
      injection htarget with hβ hp hc
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ
      subst hp
      subst hc
      exact ⟨hnf, hsub, hinner.change_alpha_inside⟩
  | _ => simp_all

/-- Inversion of `BC.ExtForgettable-MutableLoan`. -/
private theorem extForgettable_mutLoan_inv {Δ' : BC.TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool}
    {β : Option Lifetime} {τ : BC.Value}
    (h : BC.ExtForgettable D Δ' Γ μ Α inside (.mutLoan β τ)) :
    BC.ExtForgettable D Δ' Γ.seal μ Α inside τ := by
  cases h with
  | mutLoan htarget hnf hinner _ =>
      injection htarget with hβ hτ
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ
      subst hτ
      exact hinner
  | _ => simp_all

/-- Inversion of `Forgettable-CyclicMutableLoan`; the LLBCα counterpart of the
    `*_inv` family of `Preserve.lean`. -/
private theorem Forgettable.cyclicMutLoan_inv {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : Forgettable D Δ Γ μ Α Y inside (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    chainForget D Δ Γ μ Α Y inside (.mutLoan α (latestFuture τ_f τs)) := by
  cases h with
  | cyclicMutLoan htarget hbc =>
      injection htarget with hvis hℓ hA hα hf hs
      subst hvis
      subst hℓ
      subst hα
      subst hf
      subst hs
      exact hbc
  | _ => simp_all


/-- A simple ending step relabels one node: every read of the target comes back with the same
    head fields, and every anchor index keeps the source one (it only loses the dead lifetime of
    an ended visible shared loan). -/
theorem DirectSimpleEnd.hiddenInvReads {Γ : LftCtx} {Ω Ω' : Env}
    (h : DirectSimpleEnd Γ Ω Ω') :
    Env.HeadReadsBack Ω' Ω ∧
      ∀ {q : Path} {w' : Value}, EnvRead Ω' q w' →
        LftSetKept Γ (Ω.alphaAt Γ q) (Ω'.alphaAt Γ q) := by
  have hshr : ∀ {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value} (A : BC.LftSet)
      (e : PathElem), BC.LftDead Γ α →
      LftSetKept Γ (Value.alphaAt Γ A (.shrLoan vis ℓ α v) [e])
        (Value.alphaAt Γ A (.shrLoan vis ℓ none v) [e]) := by
    intro vis ℓ α v A e hdead
    cases e with
    | loan =>
        cases vis with
        | true =>
            simp only [Value.alphaAt, if_true]
            intro γ hγ
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            case inl => exact Or.inr hdead
            case inr => exact Or.inl (Finset.mem_insert_of_mem hγ)
        | false =>
            simp only [Value.alphaAt, Bool.false_eq_true, if_false]
            exact LftSetKept.refl _ _
    | var | deref | cycle | bot | field | ifThenElse =>
        simp only [Value.alphaAt]
        exact LftSetKept.refl _ _
  have hend : ∀ (α : Option Lifetime),
      (endLftOpt Γ.toLftCtx α).toList.toFinset ⊆ α.toList.toFinset := by
    intro α
    unfold endLftOpt
    split
    case isTrue =>
      intro x hx
      simp at hx
    case isFalse => exact Finset.Subset.refl _
  cases h with
  | @shrLoan π vis ℓ α v hr hd hdead hw =>
      refine ⟨hw.headReadsBack hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) rfl (by simp only [Value.hiddenAdt]) ?_,
        fun hq => hw.alphaKept hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (fun A e => hshr A e hdead) hq⟩
      cases vis with
      | true => simp [Value.toBC, BC.Value.lifetimes]
      | false => simp [Value.toBC]
  | @resLoanKeep π res vis ℓ α₀ α p c β₀ β f ts hr hd hl hw =>
      refine ⟨hw.headReadsBack hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) rfl (by simp only [Value.hiddenAdt]) ?_,
        fun hq => hw.alphaKept hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (fun A e => LftSetKept.of_eq (by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp only [Value.alphaAt])) hq⟩
      cases res with
      | true => simp [Value.toBC, BC.Value.lifetimes]
      | false =>
          cases vis with
          | true => simp [Value.toBC]
          | false => simp [Value.toBC]
  | @resBorrowKeep π res_b ℓ α₀ α p ts β₀ β f₀ f hr hd hl hw =>
      refine ⟨hw.headReadsBack hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) rfl (by simp only [Value.hiddenAdt]) ?_,
        fun hq => hw.alphaKept hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (fun A e => LftSetKept.of_eq (by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp only [Value.alphaAt])) hq⟩
      cases res_b with
      | true =>
          simp only [Value.toBC, BC.Value.lifetimes]
          intro x hx
          simp only [Finset.mem_union] at hx ⊢
          tauto
      | false => simp [Value.toBC, BC.Value.lifetimes]
  | cyclicResBorrowKeep hr hd hl hw =>
      refine ⟨hw.headReadsBack hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) rfl (by simp only [Value.hiddenAdt]) ?_,
        fun hq => hw.alphaKept hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (fun A e => LftSetKept.of_eq (by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp only [Value.alphaAt])) hq⟩
      simp [Value.toBC, BC.Value.lifetimes]
  | activatedResLoan hr hd hw =>
      refine ⟨hw.headReadsBack hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) rfl (by simp only [Value.hiddenAdt]) ?_,
        fun hq => hw.alphaKept hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (fun A e => LftSetKept.of_eq (by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp only [Value.alphaAt])) hq⟩
      simp [Value.toBC, BC.Value.lifetimes]
      exact Finset.union_subset_union (hend _) (Finset.union_subset_union (Finset.Subset.refl _)
        (Finset.union_subset_union (Finset.Subset.refl _)
          (Finset.union_subset_union (hend _) (Finset.Subset.refl _))))
  | activatedResBorrow hr hd hw =>
      refine ⟨hw.headReadsBack hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) rfl (by simp only [Value.hiddenAdt]) ?_,
        fun hq => hw.alphaKept hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (fun A e => LftSetKept.of_eq (by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp only [Value.alphaAt])) hq⟩
      simp [Value.toBC, BC.Value.lifetimes]
      exact Finset.union_subset_union (hend _) (Finset.union_subset_union (Finset.Subset.refl _)
        (Finset.union_subset_union (hend _) (Finset.Subset.refl _)))
  | deadMutBorrow hr hd hw =>
      refine ⟨hw.headReadsBack hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) rfl (by simp only [Value.hiddenAdt]) ?_,
        fun hq => hw.alphaKept hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (fun A e => LftSetKept.of_eq (by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp only [Value.alphaAt])) hq⟩
      simp [Value.toBC, BC.Value.lifetimes]
  | deadShrBorrow hr hd hw =>
      refine ⟨hw.headReadsBack hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) rfl (by simp only [Value.hiddenAdt]) ?_,
        fun hq => hw.alphaKept hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (fun A e => LftSetKept.of_eq (by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp only [Value.alphaAt])) hq⟩
      simp [Value.toBC, BC.Value.lifetimes]
  | shrBorrowKeep hr hd hdead hl hw =>
      refine ⟨hw.headReadsBack hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) rfl (by simp only [Value.hiddenAdt]) ?_,
        fun hq => hw.alphaKept hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (fun A e => LftSetKept.of_eq (by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp only [Value.alphaAt])) hq⟩
      simp [Value.toBC, BC.Value.lifetimes]
  | mutBorrowKeep hr hd hdead hl hw =>
      refine ⟨hw.headReadsBack hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) rfl (by simp only [Value.hiddenAdt]) ?_,
        fun hq => hw.alphaKept hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (fun A e => LftSetKept.of_eq (by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp only [Value.alphaAt])) hq⟩
      simp [Value.toBC, BC.Value.lifetimes]
  | cyclicMutBorrowKeep hr hd hw =>
      refine ⟨hw.headReadsBack hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) rfl (by simp only [Value.hiddenAdt]) ?_,
        fun hq => hw.alphaKept hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (fun A e => LftSetKept.of_eq (by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp only [Value.alphaAt])) hq⟩
      simp [Value.toBC, BC.Value.lifetimes]
  | fakeMutLoan hr hd hdead hw =>
      refine ⟨hw.headReadsBack hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) rfl (by simp only [Value.hiddenAdt]) ?_,
        fun hq => hw.alphaKept hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (fun A e => LftSetKept.of_eq (by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp only [Value.alphaAt])) hq⟩
      simp [Value.toBC, BC.Value.lifetimes]
  | @cyclicMutLoan π vis ℓ Α_c α τ_f τs hr hd hdead hw =>
      refine ⟨hw.headReadsBack hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) rfl (by simp only [Value.hiddenAdt]) ?_,
        fun hq => hw.alphaKept hr (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (fun A e => LftSetKept.of_eq (by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp only [Value.alphaAt])) hq⟩
      cases vis with
      | true => simp [Value.toBC, BC.Value.lifetimes]
      | false => simp [Value.toBC]

/-- Ending an optional lifetime only removes it. -/
private theorem endLftOpt_toFinset_subset {Γ : BC.LftCtx} (α : Option Lifetime) :
    (endLftOpt Γ α).toList.toFinset ⊆ α.toList.toFinset := by
  unfold endLftOpt
  split
  case isTrue =>
    intro x hx
    simp at hx
  case isFalse => exact Finset.Subset.refl _

/-- Ending an optional lifetime replaces it by `∅` when it is dead. -/
private theorem lftDeadNorm_endLftOpt (Γ₀ : BC.LftCtx) (α : Option Lifetime) :
    BC.LftDeadNorm Γ₀ (endLftOpt Γ₀ α) α := by
  unfold LLBCA.endLftOpt
  split
  case isTrue hd => exact Or.inr ⟨rfl, hd⟩
  case isFalse => exact Or.inl rfl

private theorem notForbidden_endLftOpt {Γ₀ : BC.LftCtx} {Γ : BC.ExtLftCtx} {α : Option Lifetime}
    (h : Γ.NotForbidden α) : Γ.NotForbidden (endLftOpt Γ₀ α) := by
  unfold LLBCA.endLftOpt
  split
  case isTrue =>
    intro a ha
    cases ha
  case isFalse => exact h

/-- Lean-only: the value-level replacement performed by one `DirectSimpleEnd` step, with the
    ended lifetime metadata dead in `Γ`. Proof-only. -/
private inductive SimpleEndPair (Γ : BC.LftCtx) (old new : Value) : Prop where
  | resLoanKeep : ∀ {res ℓ α₀ α p c vis β₀ β f ts},
      old = .resLoan res ℓ α₀ α p c vis β₀ β f ts →
      new = .resLoan res ℓ α₀ none p c vis β₀ β f ts → BC.LftDead Γ α →
      SimpleEndPair Γ old new
  | resBorrowKeep : ∀ {res_b ℓ α₀ α p ts β₀ β f₀ f},
      old = .resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f →
      new = .resBorrow res_b ℓ α₀ α p ts β₀ none f₀ f → BC.LftDead Γ β →
      SimpleEndPair Γ old new
  | cyclicResBorrowKeep : ∀ {ℓ Α_c β₀ β f₀ f p ts},
      old = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts →
      new = .cyclicResBorrow ℓ Α_c β₀ none f₀ f p ts → BC.LftDead Γ β →
      SimpleEndPair Γ old new
  | activatedResLoan : ∀ {α p c β f v} {ηs : List Lifetime},
      old = .activatedResLoan α p c β f v ηs →
      new = .activatedResLoan (endLftOpt Γ α) p c (endLftOpt Γ β) f v ηs →
      SimpleEndPair Γ old new
  | activatedResBorrow : ∀ {α p β f v},
      old = .activatedResBorrow α p β f v →
      new = .activatedResBorrow (endLftOpt Γ α) p (endLftOpt Γ β) f v →
      SimpleEndPair Γ old new
  | deadMutBorrow : ∀ {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value}
      {ηs : List Lifetime},
      old = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs →
      new = .deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs → SimpleEndPair Γ old new
  | deadShrBorrow : ∀ {α : Option Lifetime} {τ₀ τ : BC.Value},
      old = .deadShrBorrow α τ₀ τ → new = .deadShrBorrow none τ₀ τ → SimpleEndPair Γ old new
  | shrBorrowKeep : ∀ {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime}
      {τ : BC.Value},
      old = .shrBorrow ℓ α₀ τ₀ α τ → new = .shrBorrow ℓ α₀ τ₀ none τ → SimpleEndPair Γ old new
  | shrLoan : ∀ {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value},
      old = .shrLoan vis ℓ α v → new = .shrLoan vis ℓ none v → BC.LftDead Γ α →
      SimpleEndPair Γ old new
  | mutBorrowKeep : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Value} {v : Value},
      old = .mutBorrow ℓ α₀ α τ_p_0 τ_p v → new = .mutBorrow ℓ α₀ none τ_p_0 τ_p v →
      BC.LftDead Γ α → SimpleEndPair Γ old new
  | cyclicMutBorrowKeep : ∀ {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v : Value},
      old = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v →
      new = .cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v → BC.LftDead Γ β →
      SimpleEndPair Γ old new
  | fakeMutLoan : ∀ {α : Option Lifetime} {v : Value},
      old = .fakeMutLoan α v → new = .fakeMutLoan none v → SimpleEndPair Γ old new
  | cyclicMutLoan : ∀ {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      old = .cyclicMutLoan vis ℓ Α_c α τ_f τs → new = .cyclicMutLoan vis ℓ Α_c none τ_f τs →
      BC.LftDead Γ α → SimpleEndPair Γ old new

private theorem SimpleEndPair.own_eq {Γ : BC.LftCtx} {old new : Value}
    (h : SimpleEndPair Γ old new) : new.own = old.own := by
  cases h with
  | resLoanKeep hold hnew _ => subst hold hnew; rfl
  | resBorrowKeep hold hnew _ => subst hold hnew; rfl
  | cyclicResBorrowKeep hold hnew _ => subst hold hnew; rfl
  | activatedResLoan hold hnew => subst hold hnew; rfl
  | activatedResBorrow hold hnew => subst hold hnew; rfl
  | deadMutBorrow hold hnew => subst hold hnew; rfl
  | deadShrBorrow hold hnew => subst hold hnew; rfl
  | shrBorrowKeep hold hnew => subst hold hnew; rfl
  | shrLoan hold hnew _ => subst hold hnew; rfl
  | mutBorrowKeep hold hnew _ => subst hold hnew; rfl
  | cyclicMutBorrowKeep hold hnew _ => subst hold hnew; rfl
  | fakeMutLoan hold hnew => subst hold hnew; rfl
  | cyclicMutLoan hold hnew _ => subst hold hnew; rfl

/-- The reserved borrows of a value whose head satisfies the reserved-borrow conjunct and whose
    children are children of `old` satisfy it when those of `old` do. -/
private theorem Value.HiddenRBs.of_head {Γ : LftCtx} {old new : Value}
    (h : old.HiddenRBs Γ)
    (hhead : ∀ res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f,
      new = .resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f → HiddenRBOk Γ α₀ α β)
    (hch : ∀ e c, new.childAt e = some c → old.childAt e = some c) : new.HiddenRBs Γ := by
  intro S res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
  cases S with
  | nil => exact hhead _ _ _ _ _ _ _ _ _ _ (hr.det (.base rfl rfl)).symm
  | cons e S' =>
    obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
    exact h (e :: S') _ _ _ _ _ _ _ _ _ _ (Read.cons_iff.mpr ⟨c, hch e c hc, hrc⟩)

private theorem childAt_same {old new : Value}
    (h : ∀ e, new.childAt e = old.childAt e) :
    ∀ e c, new.childAt e = some c → old.childAt e = some c :=
  fun e _ hc => (h e) ▸ hc

/-- A simple ending step keeps the reserved-borrow conjunct of `hidden_wf` (a reserved borrow
    only loses its dead borrow lifetime, and `∅` is dead). -/
private theorem SimpleEndPair.hiddenRBs {Γk : BC.LftCtx} {Γ : LftCtx} {old new : Value}
    (h : SimpleEndPair Γk old new) (ho : old.HiddenRBs Γ) : new.HiddenRBs Γ := by
  cases h with
  | resBorrowKeep hold hnew _ =>
    subst hold hnew
    refine ho.of_head (fun res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f he => ?_) (childAt_same (fun e => by cases e with
      | var => rfl | deref => rfl | loan => rfl | cycle => rfl | bot => rfl | field => rfl
      | ifThenElse => rfl))
    cases he
    obtain ⟨h₁, -, -⟩ := ho [] _ _ _ _ _ _ _ _ _ _ (.base rfl rfl)
    refine ⟨h₁, ⟨fun b hb _ => ?_, Or.inl BC.LftDead.empty⟩⟩
    cases hb
  | resLoanKeep hold hnew _ | cyclicResBorrowKeep hold hnew _ | shrLoan hold hnew _
  | mutBorrowKeep hold hnew _ | cyclicMutBorrowKeep hold hnew _ | cyclicMutLoan hold hnew _ =>
    subst hold hnew
    exact ho.of_head (fun _ _ _ _ _ _ _ _ _ _ he => by cases he) (childAt_same (fun e => by cases e with
      | var => rfl | deref => rfl | loan => rfl | cycle => rfl | bot => rfl | field => rfl
      | ifThenElse => rfl))
  | activatedResLoan hold hnew | activatedResBorrow hold hnew | deadMutBorrow hold hnew
  | deadShrBorrow hold hnew | shrBorrowKeep hold hnew | fakeMutLoan hold hnew =>
    subst hold hnew
    exact ho.of_head (fun _ _ _ _ _ _ _ _ _ _ he => by cases he) (childAt_same (fun e => by cases e with
      | var => rfl | deref => rfl | loan => rfl | cycle => rfl | bot => rfl | field => rfl
      | ifThenElse => rfl))

private theorem SimpleEndPair.childAt {Γk : BC.LftCtx} {old new : Value}
    (h : SimpleEndPair Γk old new) : ∀ e c, new.childAt e = some c → old.childAt e = some c := by
  have hsame : ∀ {old new : Value}, (∀ e, new.childAt e = old.childAt e) →
      ∀ e c, new.childAt e = some c → old.childAt e = some c := fun h => childAt_same h
  cases h with
  | resLoanKeep hold hnew _ | resBorrowKeep hold hnew _ | cyclicResBorrowKeep hold hnew _
  | shrLoan hold hnew _ | mutBorrowKeep hold hnew _ | cyclicMutBorrowKeep hold hnew _
  | cyclicMutLoan hold hnew _ =>
    subst hold hnew
    exact hsame (fun e => by cases e with
      | var => rfl | deref => rfl | loan => rfl | cycle => rfl | bot => rfl | field => rfl
      | ifThenElse => rfl)
  | activatedResLoan hold hnew | activatedResBorrow hold hnew | deadMutBorrow hold hnew
  | deadShrBorrow hold hnew | shrBorrowKeep hold hnew | fakeMutLoan hold hnew =>
    subst hold hnew
    exact hsame (fun e => by cases e with
      | var => rfl | deref => rfl | loan => rfl | cycle => rfl | bot => rfl | field => rfl
      | ifThenElse => rfl)

/-- A simple ending step keeps the reserved borrows of the rewritten value, with their `α₀`, at
    their paths. -/
private theorem SimpleEndPair.rbsWithin {Γk : BC.LftCtx} {old new : Value}
    (h : SimpleEndPair Γk old new) : new.RBsWithin old := by
  intro P res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
  cases P with
  | nil =>
    have he := hr.det (.base rfl rfl)
    cases h with
    | resBorrowKeep hold hnew _ =>
      subst hold hnew
      simp only [Value.resBorrow.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, rfl, rfl⟩ := he
      exact ⟨[], _, _, _, _, _, _, _, _, _, rfl, .base rfl rfl⟩
    | resLoanKeep _ hnew _ | cyclicResBorrowKeep _ hnew _ | shrLoan _ hnew _
    | mutBorrowKeep _ hnew _ | cyclicMutBorrowKeep _ hnew _ | cyclicMutLoan _ hnew _ =>
      subst hnew; cases he
    | activatedResLoan _ hnew | activatedResBorrow _ hnew | deadMutBorrow _ hnew
    | deadShrBorrow _ hnew | shrBorrowKeep _ hnew | fakeMutLoan _ hnew =>
      subst hnew; cases he
  | cons e P' =>
    obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
    exact ⟨e :: P', res, ℓ, α, τ_p, τ_s, β₀, β, τ_f_0, τ_f, rfl,
      Read.cons_iff.mpr ⟨c, h.childAt e c hc, hrc⟩⟩

private theorem endLftOpt_eq_or_none (Γ : BC.LftCtx) (β : Option Lifetime) :
    endLftOpt Γ β = β ∨ endLftOpt Γ β = none := by
  unfold endLftOpt
  split
  case isTrue => exact Or.inr rfl
  case isFalse => exact Or.inl rfl

/-- A view holder rewritten by a simple ending step is a shell of the original one. -/
private theorem SimpleEndPair.shellOf {Γk : BC.LftCtx} {old new : Value}
    (h : SimpleEndPair Γk old new) (hx : new.ViewHolder) : old.ShellOf new := by
  cases h with
  | resLoanKeep hold hnew _ => subst hold hnew; exact .resLoan rfl rfl .refl
  | resBorrowKeep hold hnew _ => subst hold hnew; exact .resBorrow rfl rfl
  | cyclicResBorrowKeep hold hnew _ => subst hold hnew; exact .cyclicResBorrow rfl rfl
  | activatedResBorrow hold hnew =>
    subst hold hnew
    exact .activatedResBorrow rfl rfl (endLftOpt_eq_or_none _ _) .refl
  | mutBorrowKeep hold hnew _ => subst hold hnew; exact .mutBorrow rfl rfl .refl
  | cyclicMutBorrowKeep hold hnew _ => subst hold hnew; exact .cyclicMutBorrow rfl rfl .refl
  | cyclicMutLoan hold hnew _ => subst hold hnew; exact .cyclicMutLoan rfl rfl
  | activatedResLoan _ hnew | deadMutBorrow _ hnew | deadShrBorrow _ hnew
  | shrBorrowKeep _ hnew | shrLoan _ hnew _ | fakeMutLoan _ hnew =>
    subst hnew; simp [Value.ViewHolder] at hx

private theorem optLftSet_cons_none_subset (α : Option Lifetime) (l : List (Option Lifetime)) :
    optLftSet (none :: l) ⊆ optLftSet (α :: l) := by
  intro x hx
  cases α with
  | none => exact hx
  | some a =>
    simp only [optLftSet, List.filterMap_cons, id] at hx ⊢
    exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hx))

/-- A dead lifetime keeps no enclosing shared loan below it. -/
private theorem filterLe_dead {Γ : BC.LftCtx} {α : Option Lifetime} (hd : BC.LftDead Γ α)
    (Α : BC.LftSet) : BC.LftSet.filterLe Γ α Α = ∅ := by
  cases α with
  | none => rfl
  | some a =>
    ext x
    simp only [BC.LftSet.filterLe, Finset.mem_image, Finset.mem_filter, Finset.notMem_empty,
      iff_false, not_exists, not_and]
    intro γ hγ _
    have hdγ : BC.LftDead Γ (some γ) := hd.leDead hγ.2.1
    cases hdγ with
    | mem hn => exact hn hγ.1

/-- **The forgettability leaf of a metadata-only `ReorgEnd` write**, in a context reached by the
    growth write-backs. -/
private theorem ForgettableU.simpleEnd {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {old new : Value} (hpair : SimpleEndPair Γ₀ old new)
    (hwf : old.WeakWellFormed D Δ) {Γ : BC.ExtLftCtx}
    (hle : BC.Ctx.Le Γ₀ Γ.ctx) {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime}
    {inside : Bool} (h : ForgettableU D Δ Γ μ Α Y U inside old) :
    ForgettableU D Δ Γ μ Α Y U inside new := by
  cases hpair with
  | resLoanKeep hold hnew hd =>
    subst hold hnew
    have hd' := hle.lftDead hd
    cases h with
    | resLoan hv hY hcs ht hnf hc hl =>
      cases hv
      rw [extKill_dead hd'] at ht hnf
      exact .resLoan rfl hY hcs ht hnf (hc.mu_dead_none hd') hl
    | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
    | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
    | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resBorrow hv | activatedResLoan hv
    | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv
    | fnPtr hv | ghost hv | ifThenElse hv => cases hv
  | resBorrowKeep hold hnew hd =>
    subst hold hnew
    cases h with
    | resBorrow hv hbT hbF =>
      cases hv
      obtain ⟨hpf, hp, hf, -, -, hts⟩ := hwf
      obtain ⟨hlw, hpl⟩ := weak_latestFutureWF hp hts
      exact .resBorrow rfl
        (fun hr => (hbT hr).deadNorm hD hle
          (BC.Value.WellFormed.resBorrow_iff.mpr ⟨hpl.symm.trans hpf, hlw, hf, by simp, by simp⟩)
          (.resBorrow (α₀ := some _) (α := some _) rfl rfl (.rfl' _) (Or.inr ⟨rfl, hd⟩))
          (.rfl' _))
        (fun hr => (hbF hr).deadNorm hD hle
          (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hpf.symm.trans hpl, hf, hlw, by simp⟩)
          (.mutBorrow rfl rfl (Or.inr ⟨rfl, hd⟩)) (.rfl' _))
    | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
    | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
    | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | activatedResLoan hv
    | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv
    | fnPtr hv | ghost hv | ifThenElse hv => cases hv
  | cyclicResBorrowKeep hold hnew hd =>
    subst hold hnew
    cases h with
    | cyclicResBorrow hv hb =>
      cases hv
      obtain ⟨hfp, hf, -, -, hp, hts⟩ := hwf
      obtain ⟨hlw, hpl⟩ := weak_latestFutureWF hp hts
      exact .cyclicResBorrow rfl (hb.deadNorm hD hle
        (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hfp.trans hpl, hf, hlw, by simp⟩)
        (.mutBorrow rfl rfl (Or.inr ⟨rfl, hd⟩)) (.rfl' _))
    | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
    | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
    | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
    | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | box hv | adt hv | bot hv
    | fnPtr hv | ghost hv | ifThenElse hv => cases hv
  | activatedResLoan hold hnew =>
    subst hold hnew
    cases h with
    | activatedResLoan hv hnf hloan hi =>
      cases hv
      have hf := (BC.Value.WellFormed.resLoan_iff.mp hwf.1).2.2.2.2.1
      exact .activatedResLoan rfl (notForbidden_endLftOpt hnf)
        (hloan.deadNorm hD hle (BC.Value.WellFormed.mutLoan_iff.mpr ⟨hf, by simp⟩)
          (.mutLoan rfl rfl (lftDeadNorm_endLftOpt _ _) (.refl rfl)) (.rfl' _)) hi
    | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
    | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
    | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
    | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv
    | fnPtr hv | ghost hv | ifThenElse hv => cases hv
  | activatedResBorrow hold hnew =>
    subst hold hnew
    cases h with
    | activatedResBorrow hv hm hi =>
      cases hv
      exact .activatedResBorrow rfl
        (hm.deadNorm hD hle hwf.1
          (.resBorrow rfl rfl (lftDeadNorm_endLftOpt _ _) (lftDeadNorm_endLftOpt _ _)) (.rfl' _))
        hi
    | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
    | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
    | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
    | activatedResLoan hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv
    | fnPtr hv | ghost hv | ifThenElse hv => cases hv
  | deadMutBorrow hold hnew =>
    subst hold hnew
    exact .deadMutBorrow rfl (fun _ h => nomatch h)
  | deadShrBorrow hold hnew =>
    subst hold hnew
    exact .deadShrBorrow rfl
  | shrBorrowKeep hold hnew =>
    subst hold hnew
    exact .shrBorrow rfl
  | @shrLoan vis ℓ α v hold hnew hd =>
    subst hold hnew
    have hd' := hle.lftDead hd
    cases h with
    | shrLoan hv _ hc =>
      cases hv
      cases vis with
      | false => exact .shrLoan rfl (fun hf => nomatch hf) hc
      | true =>
        refine .shrLoan rfl (fun _ => Or.inr (Or.inl .empty)) ?_
        simp only [↓reduceIte] at hc ⊢
        exact hc.change_alpha_core (S := Γ.forbidden ∪ Y.toFinset ∪ U.toFinset ∪ _)
          (fun β hβ => by
            rcases Finset.mem_insert.mp hβ with rfl | hβ
            case inl => exact Or.inl hd'
            case inr => exact Or.inr (Or.inl (Finset.mem_insert_of_mem hβ)))
          (fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ hx)))
          (fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hx))))
          (fun _ hx => Finset.mem_union_left _ (Finset.mem_union_right _
            (Multiset.mem_toFinset.mpr hx)))
          (fun _ hx => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hx))
    | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
    | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
    | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv | activatedResLoan hv
    | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv
    | fnPtr hv | ghost hv | ifThenElse hv => cases hv
  | mutBorrowKeep hold hnew hd =>
    subst hold hnew
    have hd' := hle.lftDead hd
    cases h with
    | mutBorrow hv hY hcs hch hnf hc =>
      cases hv
      rw [extKill_dead hd'] at hch hnf
      exact .mutBorrow rfl hY hcs hch hnf (hc.mu_dead_none hd')
    | var hv | lit hv | tuple hv | deadMutBorrow hv | mutLoan hv
    | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
    | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
    | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
    | box hv | adt hv | bot hv | fnPtr hv | ghost hv | ifThenElse hv => cases hv
  | cyclicMutBorrowKeep hold hnew hd =>
    subst hold hnew
    have hd' := hle.lftDead hd
    cases h with
    | cyclicMutBorrow hv hY hcs hch hc =>
      cases hv
      exact .cyclicMutBorrow rfl hY hcs hch (hc.mu_dead_none hd')
    | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
    | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
    | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
    | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
    | box hv | adt hv | bot hv | fnPtr hv | ghost hv | ifThenElse hv => cases hv
  | fakeMutLoan hold hnew =>
    subst hold hnew
    cases h with
    | fakeMutLoan hv _ hi =>
      cases hv
      exact .fakeMutLoan rfl (Or.inr .empty) hi
    | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
    | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv
    | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
    | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
    | box hv | adt hv | bot hv | fnPtr hv | ghost hv | ifThenElse hv => cases hv
  | cyclicMutLoan hold hnew hd =>
    subst hold hnew
    cases h with
    | cyclicMutLoan hv hbc =>
      cases hv
      obtain ⟨hf, hts⟩ := hwf
      exact .cyclicMutLoan rfl (hbc.deadNorm hD hle
        (BC.Value.WellFormed.mutLoan_iff.mpr ⟨(weak_latestFutureWF hf hts).1, by simp⟩)
        (.mutLoan rfl rfl (Or.inr ⟨rfl, hd⟩) (.refl rfl)) (.rfl' _))
    | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
    | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
    | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
    | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
    | box hv | adt hv | bot hv | fnPtr hv | ghost hv | ifThenElse hv => cases hv

/-- A simple ending keeps the list held by a dead mutable borrow or an activated reserved loan. -/
private theorem SimpleEndPair.bindable {Γ : BC.LftCtx} {old new : Value} (h : SimpleEndPair Γ old new)
    {ηs : List Lifetime} (hb : old.Bindable ηs) : new.Bindable ηs := by
  cases hb with
  | deadMutBorrow hv =>
    subst hv
    cases h with
    | deadMutBorrow hold hnew =>
      cases hold
      exact .deadMutBorrow hnew
    | resLoanKeep hold | resBorrowKeep hold | cyclicResBorrowKeep hold | activatedResLoan hold
    | activatedResBorrow hold | deadShrBorrow hold | shrBorrowKeep hold | shrLoan hold
    | mutBorrowKeep hold | cyclicMutBorrowKeep hold | fakeMutLoan hold | cyclicMutLoan hold => cases hold
  | activatedResLoan hv =>
    subst hv
    cases h with
    | activatedResLoan hold hnew =>
      cases hold
      exact .activatedResLoan hnew
    | resLoanKeep hold | resBorrowKeep hold | cyclicResBorrowKeep hold | activatedResBorrow hold
    | deadMutBorrow hold | deadShrBorrow hold | shrBorrowKeep hold | shrLoan hold
    | mutBorrowKeep hold | cyclicMutBorrowKeep hold | fakeMutLoan hold | cyclicMutLoan hold => cases hold

/-- **The positional-typing leaf of a metadata-only `ReorgEnd` write**, in a context reached
    by the growth write-backs: HasType-Exact / -Tail / -Bot as in `HasTypeY.leaf_of_step_le`;
    the structural typings of a mutable borrow, a reserved loan and a hidden shared loan are
    rebuilt for the written node (the ended lifetime is dead, so it bounds every lifetime it
    bounded and keeps no enclosing shared loan). -/
private theorem HasTypeY.simpleEnd {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {H : Finset Lifetime} {old new : Value} (hpair : SimpleEndPair Γ₀ old new)
    (hwf : old.WeakWellFormed D Δ) (hsame : new.hiddenOf = old.hiddenOf)
    (hoH : old.hiddenOf.toFinset ⊆ H)
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, LeafCtx Γ₀ H Γ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value}
    (hL : LeafCtx Γ₀ H Γ) (hYH : Y.toFinset ⊆ H) (hUH : U.toFinset ⊆ H)
    (h : HasTypeY D Δ Γ Α Y U old τ) :
    HasTypeY D Δ Γ Α (Y + 0) U new τ := by
  have hS : new.hiddenOf = old.hiddenOf + 0 := by rw [add_zero, hsame]
  have hown : new.hiddenOf - (new.own : Multiset Lifetime) ≤
      old.hiddenOf - (old.own : Multiset Lifetime) + 0 := by
    rw [add_zero, hsame, hpair.own_eq]
  have hF : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, LeafCtx Γ₀ H Γ →
      ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α (Y + 0) U inside new :=
    fun hL hf => by
      rw [add_zero]
      exact ForgettableU.simpleEnd hD hpair hwf hL.2.1 hf
  generalize hv : old = v at h
  induction h with
  | exact htgt hY hnf =>
    subst hv htgt
    exact HasTypeY.leaf_exact_le hown hleafStep hL hY hnf
  | tail _ hch hY hU hU₁ hbind hcons hnf ih =>
    subst hv
    exact HasTypeY.leaf_tail_le hYH hUH (fun h₁ h₂ => ih hL h₁ h₂ rfl) hch hY hU hU₁
      (fun hne => by
        obtain ⟨ηs, hb, hle⟩ := hbind hne
        exact ⟨ηs, hpair.bindable hb, hle⟩) hcons hnf
  | bot htgt hY hYh hc hch hxf hcompat hf hct hnf =>
    subst hv htgt
    exact HasTypeY.leaf_bot_le hD hwf hS hoH hleafStep hF hL hYH hUH hY hYh hc hch hxf
      hcompat hf hct hnf
  | fold hsrc =>
    subst hv hsrc
    cases hpair with
    | resLoanKeep hold | resBorrowKeep hold | cyclicResBorrowKeep hold | activatedResLoan hold
    | activatedResBorrow hold | deadMutBorrow hold | deadShrBorrow hold | shrBorrowKeep hold
    | shrLoan hold | mutBorrowKeep hold | cyclicMutBorrowKeep hold | fakeMutLoan hold
    | cyclicMutLoan hold => cases hold
  | cyclicMutBorrow hsrc htgt hge hnf hp hnfp hnfp' hY₂ hY₂U hcs hch hnfc hc =>
    subst hv hsrc htgt
    cases hpair with
    | cyclicMutBorrowKeep hold hnew hd =>
      cases hold
      subst hnew
      have hd' := hL.2.1.lftDead hd
      rw [add_zero]
      exact .cyclicMutBorrow rfl rfl (.deadLe (hd'.leDead hge)) ⟨(fun _ h => nomatch h), hnf.2⟩
        hp hnfp hnfp' hY₂ hY₂U hcs hch hnfc hc
    | resLoanKeep hold | resBorrowKeep hold | cyclicResBorrowKeep hold | activatedResLoan hold
    | activatedResBorrow hold | deadMutBorrow hold | deadShrBorrow hold | shrBorrowKeep hold
    | shrLoan hold | mutBorrowKeep hold | fakeMutLoan hold | cyclicMutLoan hold => cases hold
  | tuple hsrc =>
    subst hv hsrc
    cases hpair with
    | resLoanKeep hold | resBorrowKeep hold | cyclicResBorrowKeep hold | activatedResLoan hold
    | activatedResBorrow hold | deadMutBorrow hold | deadShrBorrow hold | shrBorrowKeep hold
    | shrLoan hold | mutBorrowKeep hold | cyclicMutBorrowKeep hold | fakeMutLoan hold
    | cyclicMutLoan hold => cases hold
  | cons hsrc =>
    subst hv hsrc
    cases hpair with
    | resLoanKeep hold | resBorrowKeep hold | cyclicResBorrowKeep hold | activatedResLoan hold
    | activatedResBorrow hold | deadMutBorrow hold | deadShrBorrow hold | shrBorrowKeep hold
    | shrLoan hold | mutBorrowKeep hold | cyclicMutBorrowKeep hold | fakeMutLoan hold
    | cyclicMutLoan hold => cases hold
  | mutBorrow hsrc htgt hge hnf hp hnfp hnfp' hYc hUc hUcY hdisj hc =>
    subst hv hsrc htgt
    cases hpair with
    | mutBorrowKeep hold hnew hd =>
      cases hold
      subst hnew
      have hd' := hL.2.1.lftDead hd
      rw [filterLe_dead hd'] at hc
      rw [add_zero]
      refine .mutBorrow rfl rfl (.deadLe (hd'.leDead hge)) ⟨(fun _ h => nomatch h), hnf.2⟩ hp
        hnfp hnfp' hYc hUc hUcY ?_ hc
      refine Finset.subset_empty.mp (hdisj ▸ Finset.inter_subset_inter subset_rfl ?_)
      exact Finset.union_subset_union (Finset.union_subset_union
        (optLftSet_cons_none_subset _ _) subset_rfl) subset_rfl
    | resLoanKeep hold | resBorrowKeep hold | cyclicResBorrowKeep hold | activatedResLoan hold
    | activatedResBorrow hold | deadMutBorrow hold | deadShrBorrow hold | shrBorrowKeep hold
    | shrLoan hold | cyclicMutBorrowKeep hold | fakeMutLoan hold
    | cyclicMutLoan hold => cases hold
  | resLoan hsrc htgt hge hle hnf hp hf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj hc =>
    subst hv hsrc htgt
    cases hpair with
    | resLoanKeep hold hnew hd =>
      cases hold
      subst hnew
      have hd' := hL.2.1.lftDead hd
      rw [filterLe_dead hd'] at hc
      rw [add_zero]
      refine .resLoan rfl rfl (.deadLe (hd'.leDead hge)) hle
        ⟨(fun _ h => nomatch h), hnf.2.1, hnf.2.2.1, hnf.2.2.2⟩ hp hf hnfp hnfp' hnff hnff' hYc
        hUc hUcY ?_ hc
      refine Finset.subset_empty.mp (hdisj ▸ Finset.inter_subset_inter subset_rfl ?_)
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
        (Finset.union_subset_union (optLftSet_cons_none_subset _ _) subset_rfl) subset_rfl)
        subset_rfl) subset_rfl
    | resBorrowKeep hold | cyclicResBorrowKeep hold | activatedResLoan hold
    | activatedResBorrow hold | deadMutBorrow hold | deadShrBorrow hold | shrBorrowKeep hold
    | shrLoan hold | mutBorrowKeep hold | cyclicMutBorrowKeep hold | fakeMutLoan hold
    | cyclicMutLoan hold => cases hold
  | shrLoanHidden hsrc hin =>
    subst hv hsrc
    cases hpair with
    | shrLoan hold hnew _ =>
      cases hold
      subst hnew
      rw [add_zero]
      exact .shrLoanHidden rfl hin
    | resLoanKeep hold | resBorrowKeep hold | cyclicResBorrowKeep hold | activatedResLoan hold
    | activatedResBorrow hold | deadMutBorrow hold | deadShrBorrow hold | shrBorrowKeep hold
    | mutBorrowKeep hold | cyclicMutBorrowKeep hold | fakeMutLoan hold
    | cyclicMutLoan hold => cases hold
  | ghost hsrc =>
    subst hv hsrc
    cases hpair with
    | resLoanKeep hold | resBorrowKeep hold | cyclicResBorrowKeep hold | activatedResLoan hold
    | activatedResBorrow hold | deadMutBorrow hold | deadShrBorrow hold | shrBorrowKeep hold
    | shrLoan hold | mutBorrowKeep hold | cyclicMutBorrowKeep hold | fakeMutLoan hold
    | cyclicMutLoan hold => cases hold
  | box hsrc =>
    subst hv hsrc
    cases hpair with
    | resLoanKeep hold | resBorrowKeep hold | cyclicResBorrowKeep hold | activatedResLoan hold
    | activatedResBorrow hold | deadMutBorrow hold | deadShrBorrow hold | shrBorrowKeep hold
    | shrLoan hold | mutBorrowKeep hold | cyclicMutBorrowKeep hold | fakeMutLoan hold
    | cyclicMutLoan hold => cases hold
  | ifThenElseTrue hsrc =>
    subst hv hsrc
    cases hpair with
    | resLoanKeep hold | resBorrowKeep hold | cyclicResBorrowKeep hold | activatedResLoan hold
    | activatedResBorrow hold | deadMutBorrow hold | deadShrBorrow hold | shrBorrowKeep hold
    | shrLoan hold | mutBorrowKeep hold | cyclicMutBorrowKeep hold | fakeMutLoan hold
    | cyclicMutLoan hold => cases hold
  | ifThenElseFalse hsrc =>
    subst hv hsrc
    cases hpair with
    | resLoanKeep hold | resBorrowKeep hold | cyclicResBorrowKeep hold | activatedResLoan hold
    | activatedResBorrow hold | deadMutBorrow hold | deadShrBorrow hold | shrBorrowKeep hold
    | shrLoan hold | mutBorrowKeep hold | cyclicMutBorrowKeep hold | fakeMutLoan hold
    | cyclicMutLoan hold => cases hold

/-- **The leaf obligations of a metadata-only `ReorgEnd` write** (`Value.EndWriteLeaf`): every
    `DirectSimpleEnd` step replaces a node by the same node with some of its lifetime metadata
    ended (its hidden lifetimes, children and stored types unchanged), so the positional typings
    and forgettability of the replaced node transfer to the written one in every context the
    growth write-backs reach (the ended metadata is dead in `kill(Γ, Α)`, hence in every
    weakening). -/
private theorem SimpleEndPair.endWriteLeaf {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {old new : Value} (hpair : SimpleEndPair Γ.toLftCtx old new)
    (hwf : old.WeakWellFormed D Δ) (hsame : new.hiddenOf = old.hiddenOf)
    (hoH : old.hiddenOf.toFinset ⊆ Γ.hidden)
    (hnewOrigin : BCOriginStep D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hnewBC : ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ Γ.hidden) :
    Value.EndWriteLeaf D Δ Γ old new := by
  have hz : new.hiddenOf - old.hiddenOf = 0 := by
    rw [hsame]
    ext x
    simp only [Multiset.count_sub, Nat.sub_self, Multiset.count_zero]
  refine ⟨fun hL hYH hUH ht => ?_, fun hL hf => ?_⟩
  · rw [hz]
    exact HasTypeY.simpleEnd hD hpair hwf hsame hoH
      (fun hL' hnf => BCOriginStep.endWriteLeafStep hnewOrigin hnewBC hL' hnf) hL hYH hUH ht
  · rw [hz, add_zero]
    exact ForgettableU.simpleEnd hD hpair hwf hL.2.1 hf

/-- One `ReorgEnd` step that rewrites a single value in place.

    **The three local data are supplied as transports, not as absolute facts.**
    The write position's enclosing-shared-loan index is discovered by the
    descent inside `Value.endWrite_preserves_transport`, and the replacement is
    in general *not* well formed at `∅` — a `ReorgEnd` step under a live visible
    shared loan rewrites a value that only exists at the accumulated index. -/
private theorem Env.ReorgInvariant.preserve_simple_write {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hstep : DirectSimpleEnd
      (Γ.killSet Alpha) Ω Ω')
    (hpair : SimpleEndPair (Γ.killSet Alpha) old new)
    (hnewWf : ∀ {Α : BC.LftSet},
      old.WellFormed D Δ (Γ.killSet Alpha) Α true →
      new.WellFormed D Δ (Γ.killSet Alpha) Α true)
    (hnewForget : ∀ {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool},
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside old →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside new)
    (hnewEndable :
      old.Endable D Δ (Γ.killSet Alpha) →
      new.Endable D Δ (Γ.killSet Alpha))
    (hnewNoHard :
      old.NoHardPendingIn (Γ.killSet Alpha) →
      new.NoHardPendingIn (Γ.killSet Alpha))
    (hnewCovered :
      old.HardHeadLive (Γ.killSet Alpha) →
      (∀ e c, old.childAt e = some c → c.HardCovered D Δ (Γ.killSet Alpha)) →
      new.HardCovered D Δ (Γ.killSet Alpha))
    (hnewFrozen :
      old.FrozenValue (Γ.killSet Alpha) →
      new.FrozenValue (Γ.killSet Alpha))
    (hsub : ∀ {Α : BC.LftSet},
      old.WellFormed D Δ (Γ.killSet Alpha) Α true →
      Subtype D Δ (.ext (Γ.killSet Alpha)) Α Ω.loanSet old new)
    (hback :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    (hnewOrigin : BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    (hnewHidden : new.hiddenAdt = old.hiddenAdt ∧ new.retained = old.retained)
    (hnewM : new.hiddenAdtM = old.hiddenAdtM)
    (hnewLfts : new.toBC.lifetimes ⊆ old.toBC.lifetimes) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) := by
  have hnewFresh : ∀ x ∈ new.hiddenAdt, x ∈ Ω.hiddenAdt → x ∈ old.hiddenAdt :=
    fun x hx _ => hnewHidden.1 ▸ hx
  have hnewHidden' := hnewHidden
  have hnewHidden : Value.HiddenGrows old new := .of_eq hnewHidden.1 hnewHidden.2
  have hlocalTransform : ∀ {Α : BC.LftSet},
      old.WellFormed D Δ (Γ.killSet Alpha) Α true →
      Value.EndTransform D Δ (Γ.killSet Alpha) Α Ω.loanSet old new :=
    fun hwf =>
      (hsub hwf).toEndTransform hinv.wellFormed.declsWf hwf hback
  have hnewVal : new.AllValidLifetimes Γ :=
    (hstep.allValid hinv.allValid).read hwrite.read_written
  have hnewLeaf : Value.EndWriteLeaf D Δ (Γ.killSet Alpha) old new := by
    obtain ⟨_, hwfOld⟩ := hinv.wellFormed.wellFormed_read hread
    exact SimpleEndPair.endWriteLeaf hinv.wellFormed.declsWf hpair
      (hwfOld.weak hinv.wellFormed.declsWf)
      (by simp only [Value.hiddenOf, hnewHidden'.1, hnewHidden'.2])
      (hinv.read_hiddenOf_live hhid hread) hnewOrigin (Value.newBC_of_subset hnewLfts)
  have hlocalPres :=
    hwrite.endWrite_preserves_transport hinv.wellFormed.declsWf
      hinv.wellFormed.bindingsWf
      hinv.endable
      hinv.anonDroppable
      hread (fun {mode} hm => by
        have hmt : mode = true := hm rfl
        subst hmt
        exact hnewWf) hnewForget hnewEndable hnewNoHard hnewCovered hnewFrozen hback hnewOrigin
      hinv.allValid hnewVal hnewHidden hnewFresh (Value.newBC_of_subset hnewLfts)
      (hinv.hiddenOf_live hhid) hnewLeaf
      (EnvRead.growAlong_of_congr hread hnewHidden'.1 hnewHidden'.2)
  have htargetRootWf : ∀ {root target : Value},
      Ω.lookup π.pos = some root →
      Write root π.projs new target →
      target.WellFormed D Δ (Γ.killSet Alpha) ∅ true := by
    intro root target hlook hwriteValue
    obtain ⟨⟨binder, root₀⟩, hget, hvalue⟩ :=
      Option.map_eq_some_iff.mp hlook
    simp only at hvalue
    subst root₀
    have hrootWf :=
      hinv.wellFormed.bindingsWf (binder, root)
        (List.mem_of_getElem? hget)
    exact (Value.endWrite_preserves_transport (hidden := true)
      hinv.wellFormed.declsWf
      hrootWf (fun hhidden => by simp at hhidden)
      (by
        cases hread with
        | base hlook' hreadValue =>
            have hrootEq :=
              Option.some.inj (hlook.symm.trans hlook')
            subst root
            exact hreadValue)
      hwriteValue (fun {mode} hm => by
        have hmt : mode = true := hm rfl
        subst hmt
        exact hnewWf) hnewForget hnewEndable hnewFrozen hback hnewOrigin
      (hinv.allValid (binder, root) (List.mem_of_getElem? hget)) hnewVal hnewHidden
      (fun x hx _ => hnewHidden'.1 ▸ hx) (Value.newBC_of_subset hnewLfts)
      (hinv.read_hiddenOf_live hhid (π := ⟨π.pos, []⟩) (.base hlook (.base rfl rfl))) hnewLeaf
      (EnvRead.growAlong_of_congr hread hnewHidden'.1 hnewHidden'.2 hlook)).wellFormed
  obtain ⟨hwf', hnosb'⟩ :=
    hwrite.endWrite_rootPreserves
      hinv.wellFormed hnosb
      hread
      hlocalTransform htargetRootWf
      (hstep.toDirect (D := D) (Δ := Δ)).symbolicOrigin
      (hstep.toDirect (D := D) (Δ := Δ)).conditionalOrigin
  obtain ⟨Ω_r, hto, hend⟩ :=
    hinv.bcEnd
  rw [← hto] at hend
  have hend' := hstep.endTarget hend
  have hvalid' := hstep.allValid hinv.allValid
  obtain ⟨hback, hkept⟩ := hstep.hiddenInvReads
  have hcover := hinv.hiddenInv.cyclicCover.of_headReadsBack hback hkept
  have hfree := hinv.hiddenInv.transportFree.of_headReadsBack hback
  exact ⟨⟨hinv.group, hlocalPres.endable,
    hvalid', hstep.outerFramesFrozen hinv.outerFrozen,
    ⟨Ω'.toBC, rfl, hend'⟩,
    hwf', hlocalPres.anonDroppable,
    Env.CyclicPairsSameFrame.envWrite hinv.cyclicPairsSameFrame
      hinv.wellFormed hwf' hwrite,
    hstep.cyclicResPairsUnderVar hinv.cyclicResPairsUnderVar hinv.wellFormed hwf',
    (SimpleReorgEnd.toReorgEnd (D := D) (Δ := Δ) (.tail .refl hstep)).borrowDepAcyclic
      hinv.borrowDepAcyclic,
    { hiddenSub := hwrite.hiddenOf_toFinset_subset hread hinv.hiddenInv.hiddenSub
        (by
          have hof : new.hiddenOf = old.hiddenOf := by
            simp only [Value.hiddenOf, hnewHidden'.1, hnewHidden'.2]
          rw [hof]
          exact hread.hiddenOf_subset.trans hinv.hiddenInv.hiddenSub)
      hiddenDistinct :=
        hwrite.hiddenListsDistinct hread hinv.hiddenInv.hiddenDistinct hnewM.le
      cyclicCover := hcover
      transportFree := hfree
      hiddenRBs := hinv.hiddenInv.hiddenRBs.write
        (hpair.hiddenRBs (hinv.hiddenInv.hiddenRBs.read hread)) hwrite
      futureViews := by
        refine Env.HiddenFutureViews.of_shells (fun {σ x} hr hx => ?_) hinv.hiddenInv.futureViews
        rcases hwrite.shell_cases hread hpair.rbsWithin hr hx with ⟨S, hrS⟩ | hsh
        · cases S with
          | nil =>
            obtain rfl := hrS.det (.base rfl rfl)
            exact ⟨π, old, hread, hpair.shellOf hx⟩
          | cons e S' =>
            obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hrS
            exact ⟨⟨π.pos, π.projs ++ e :: S'⟩, x,
              hread.append (Read.cons_iff.mpr ⟨c, hpair.childAt e c hc, hrc⟩), .same rfl⟩
        · exact hsh }⟩,
    hnosb'⟩

theorem Env.ReorgInvariant.preserve_simple {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hstep : DirectSimpleEnd
      (Γ.killSet Alpha) Ω Ω') :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) := by
  cases hstep with
  | activatedResLoan hread hmem hwrite =>
      rename_i π α p c β f current ηs
      obtain ⟨Α₀, hw₀⟩ := hinv.wellFormed.wellFormed_read hread
      have ha := hw₀.1
      have hsub : ∀ {Α : BC.LftSet},
          (Value.activatedResLoan α p c β f current ηs).WellFormed D Δ (Γ.killSet Alpha) Α true →
          Subtype D Δ (.ext (Γ.killSet Alpha)) Α Ω.loanSet
            (.activatedResLoan α p c β f current ηs)
            (.activatedResLoan (endLftOpt (Γ.killSet Alpha) α) p c
              (endLftOpt (Γ.killSet Alpha) β) f current ηs) := by
        intro Α hw
        refine .activatedResLoan rfl rfl
          (Chain.of_ext (BC.Subtype.toExt (.resLoan rfl rfl (normalizeL_le α) (le_normalizeL β)
            (.refl rfl) (.refl rfl) (.refl rfl))))
          (by rw [endLftOpt_coe]; exact normalize_dead.mpr hw.1) (.refl rfl)
          (hw.2.2.2.trans_subtype (.mutLoan rfl rfl (le_normalizeL β) (.refl rfl)))
      obtain ⟨Αo, hwOld⟩ := hinv.wellFormed.wellFormed_read hread
      refine hinv.preserve_simple_write hhid hnosb hread hwrite
        (hnewLfts := by
          simp [Value.toBC, BC.Value.lifetimes]
          exact Finset.union_subset_union (endLftOpt_toFinset_subset _)
            (Finset.union_subset_union (Finset.Subset.refl _)
              (Finset.union_subset_union (Finset.Subset.refl _)
                (Finset.union_subset_union (endLftOpt_toFinset_subset _) (Finset.Subset.refl _)))))
        (hnewHidden := ⟨by simp only [Value.hiddenAdt], by simp only [Value.retained]⟩)
        (hnewM := by simp only [Value.hiddenAdtM])
        (hnewCovered := Value.HardCovered.of_head id fun e _ h => by
          cases e with
          | loan => exact h
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (.activatedResLoan hread hmem hwrite) (.activatedResLoan rfl rfl)
        (fun hw => hw.subtype hinv.wellFormed.declsWf (hsub hw)) ?_ ?_ (fun h => h) ?_ hsub ?_ ?_
      · intro μ Α Y inside hf
        cases hf with
        | ifThenElse hv => cases hv
        | activatedResLoan hv hnf hloan hi =>
            cases hv
            refine .activatedResLoan rfl (BC.ExtLftCtx.notForbidden_ext _ _) ?_ hi
            exact hloan.of_subtype (.mutLoan rfl rfl (normalizeL_le β) (.refl rfl))
        | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
        | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
        | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
        | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv
        | fnPtr hv | ghost hv => cases hv
      · intro he
        simp only [Value.Endable, endLftOpt_coe] at he ⊢
        have he' := he
        rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.monadLift_eq_ofOpt] at he'
        obtain ⟨hc', hf', hdα⟩ := BC.Value.Endable_resLoan.mp he'
        rw [← BC.LftVar.monadLift_eq_ofOpt] at hdα
        refine .resLoan rfl hc' hf' (fun hd => ?_)
        rw [normalize_dead] at hd
        have hrl := BC.Value.WellFormed.resLoan_iff.mp hw₀.2.1
        obtain ⟨ht, hf⟩ := (hdα hd).mutBorrow_selfBot_current hinv.wellFormed.declsWf
          (BC.Value.WellFormed.mutBorrow_iff.mpr
            ⟨hrl.1, hrl.2.2.1, hrl.2.2.2.1, lftVar_LC_bind _ []⟩)
        rw [BC.LftCtx.kill_eq_of_dead hd] at ht
        exact .bot rfl rfl
          (.mutBorrow rfl (ht.mono (BC.Ctx.Le.kill_self _ _)) hf.change_alpha_inside) (.refl rfl)
          nofun
      · intro hf
        exact (hmem ⟨frozenOpt_valid hf.1, frozenOpt_valid hf.2.1⟩).elim
      · simp only [Value.toBC]
        exact .resLoan rfl rfl
          (le_normalizeL α) (normalizeL_le β) (.refl rfl)
          (.refl rfl) (.refl rfl)
      · simp only [Value.toBC]
        exact BCOriginStep.resLoan_lft (le_normalizeL α) (normalizeL_le β)
  | activatedResBorrow hread hmem hwrite =>
      rename_i π α p β f current
      have hsub : ∀ {Α : BC.LftSet},
          (Value.activatedResBorrow α p β f current).WellFormed D Δ (Γ.killSet Alpha) Α true →
          Subtype D Δ (.ext (Γ.killSet Alpha)) Α Ω.loanSet
            (.activatedResBorrow α p β f current)
            (.activatedResBorrow (endLftOpt (Γ.killSet Alpha) α) p
              (endLftOpt (Γ.killSet Alpha) β) f current) := by
        intro Α hw
        refine .activatedResBorrow rfl rfl
          (BC.Subtype.toExt
            (.resBorrow rfl rfl (le_normalizeL α) (normalizeL_le β) (.refl rfl) (.refl rfl)))
          (.refl rfl)
          (hw.2.2.trans_subtype
            (.mutBorrow rfl rfl (normalizeL_le β) (.refl rfl)
              (.refl rfl)))
      obtain ⟨Αo, hwOld⟩ := hinv.wellFormed.wellFormed_read hread
      refine hinv.preserve_simple_write hhid hnosb hread hwrite
        (hnewLfts := by
          simp [Value.toBC, BC.Value.lifetimes]
          exact Finset.union_subset_union (endLftOpt_toFinset_subset _)
            (Finset.union_subset_union (Finset.Subset.refl _)
              (Finset.union_subset_union (endLftOpt_toFinset_subset _) (Finset.Subset.refl _))))
        (hnewHidden := ⟨by simp only [Value.hiddenAdt], by simp only [Value.retained]⟩)
        (hnewM := by simp only [Value.hiddenAdtM])
        (hnewCovered := Value.HardCovered.of_head id fun e _ h => by
          cases e with
          | loan => exact h
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (.activatedResBorrow hread hmem hwrite) (.activatedResBorrow rfl rfl)
        (fun hw => hw.subtype hinv.wellFormed.declsWf (hsub hw)) ?_ ?_ (fun h => h) ?_ hsub ?_ ?_
      · intro μ Α Y inside hf
        cases hf with
        | ifThenElse hv => cases hv
        | activatedResBorrow hv hm hi =>
            cases hv
            refine .activatedResBorrow rfl ?_ hi
            exact hm.of_subtype
              (.resBorrow rfl rfl (normalizeL_le α) (le_normalizeL β) (.refl rfl) (.refl rfl))
        | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
        | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
        | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv | activatedResLoan hv
        | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv | fnPtr hv | ghost hv => cases hv
      · intro he
        simp only [Value.Endable, endLftOpt_coe] at he ⊢
        rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.monadLift_eq_ofOpt] at he ⊢
        obtain ⟨hp', hdβ⟩ := BC.Value.Endable_resBorrow.mp he
        exact BC.Value.Endable_resBorrow.mpr ⟨hp', fun hd => hdβ (normalize_dead.mp hd)⟩
      · intro hf
        exact (hmem ⟨frozenOpt_valid hf.1, frozenOpt_valid hf.2.1⟩).elim
      · simp only [Value.toBC]
        exact .resBorrow rfl rfl (normalizeL_le α) (le_normalizeL β) (.refl rfl) (.refl rfl)
      · simp only [Value.toBC]
        exact BCOriginStep.resBorrow_lft (normalizeL_le α) (le_normalizeL β)
  | resLoanKeep hread hmem hlive hwrite =>
      rename_i π res vis ℓ α₀ α p current β₀ β f ts
      have hd := dead_of_invalid hmem
      have hsub : ∀ {Α : BC.LftSet},
          (Value.resLoan res ℓ α₀ α p current vis β₀ β f ts).WellFormed
            D Δ (Γ.killSet Alpha) Α true →
          Subtype D Δ (.ext (Γ.killSet Alpha)) Α Ω.loanSet
            (.resLoan res ℓ α₀ α p current vis β₀ β f ts)
            (.resLoan res ℓ α₀ none p current vis β₀ β f ts) := by
        intro Α hw
        exact .resLoan rfl rfl (.deadLe .empty) (.refl rfl) (extSealRefl _)
          (.refl rfl) List.prefix_rfl hw.2.2.2.2.2.2.1 (fun _ => .empty)
          (fun hv => (hw.2.2.2.2.2.2.2.1 hv).2.2)
          (fun hv => (hw.2.2.2.2.2.2.2.1 hv).2.1)
          hw.2.2.2.2.2.2.2.2.1
      obtain ⟨Αo, hwOld⟩ := hinv.wellFormed.wellFormed_read hread
      refine hinv.preserve_simple_write hhid hnosb hread hwrite
        (hnewLfts := by
          cases res with
          | true => simp [Value.toBC, BC.Value.lifetimes]
          | false =>
              cases vis with
              | true => simp [Value.toBC]
              | false => simp [Value.toBC])
        (hnewHidden := ⟨by simp only [Value.hiddenAdt], by simp only [Value.retained]⟩)
        (hnewM := by simp only [Value.hiddenAdtM])
        (hnewCovered := Value.HardCovered.of_head id fun e _ h => by
          cases e with
          | loan => exact h
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (.resLoanKeep hread hmem hlive hwrite) (.resLoanKeep rfl rfl hd)
        (fun hw => hw.subtype hinv.wellFormed.declsWf (hsub hw)) ?_ ?_ (fun h => h) ?_ hsub ?_ ?_
      · intro μ Α Y inside hf
        cases hf with
        | ifThenElse hv => cases hv
        | resLoan hv hY hcs ht _ hc hl =>
            cases hv
            rw [extKill_dead hd] at ht
            exact .resLoan rfl hY hcs ht (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _) (hc.mu_dead_none hd) hl
        | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
        | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
        | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resBorrow hv | activatedResLoan hv
        | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv
        | fnPtr hv | ghost hv => cases hv
      · intro he
        have hD := hinv.wellFormed.declsWf
        have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread
        have hgate : res = true → ∀ α' : Option Lifetime,
            BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ (.mutBorrow α' p current.toBC)
              (.bot (.mutBorrow α' p current.toBC)) := by
          intro hres
          subst hres
          exact he.resLoan_dead_gate hD hw hd
        simp only [Value.Endable] at he ⊢
        exact ⟨he.1, fun hv => ⟨(he.2 hv).1, fun _ => hgate hv _⟩⟩
      · intro hf
        exact (frozenOpt_not_dead hf.2.1 hd).elim
      · cases res with
        | false =>
            cases vis with
            | false => exact .refl (by simp only [Value.toBC])
            | true => exact .refl (by simp only [Value.toBC])
        | true =>
            simp only [Value.toBC]
            exact .resLoan rfl rfl
              (.deadLe hd) (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl)
      · cases res with
        | false =>
            cases vis with
            | false => exact BCOriginStep.refl (by simp only [Value.toBC])
            | true => exact BCOriginStep.refl (by simp only [Value.toBC])
        | true =>
            simp only [Value.toBC]
            exact BCOriginStep.resLoan_lft (.deadLe hd) (.refl rfl)
  | resBorrowKeep hread hmem hlive hwrite =>
      rename_i π res_b ℓ α₀ α p ts β₀ β f₀ f
      have hd := dead_of_invalid hmem
      have hsub : ∀ {Α : BC.LftSet},
          (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f).WellFormed D Δ (Γ.killSet Alpha) Α true →
          Subtype D Δ (.ext (Γ.killSet Alpha)) Α Ω.loanSet
            (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f) (.resBorrow res_b ℓ α₀ α p ts β₀ none f₀ f) := by
        intro Α hw
        exact .resBorrow rfl rfl (.refl rfl) (.deadLe .empty) List.prefix_rfl
          hw.2.2.2.2.1 (extSealRefl _) hw.2.2.2.1
      obtain ⟨Αo, hwOld⟩ := hinv.wellFormed.wellFormed_read hread
      refine hinv.preserve_simple_write hhid hnosb hread hwrite
        (hnewLfts := by
          cases res_b with
          | true =>
              simp only [Value.toBC, BC.Value.lifetimes]
              intro x hx
              simp only [Finset.mem_union] at hx ⊢
              tauto
          | false => simp [Value.toBC, BC.Value.lifetimes])
        (hnewHidden := ⟨by simp only [Value.hiddenAdt], by simp only [Value.retained]⟩)
        (hnewM := by simp only [Value.hiddenAdtM])
        (hnewCovered := Value.HardCovered.of_head id fun _ _ h => by simp [Value.childAt] at h)
        (.resBorrowKeep hread hmem hlive hwrite) (.resBorrowKeep rfl rfl hd)
        (fun hw => hw.subtype hinv.wellFormed.declsWf (hsub hw)) ?_ ?_ (fun h => h) ?_ hsub ?_ ?_
      · intro μ Α Y inside hf
        cases hf with
        | ifThenElse hv => cases hv
        | resBorrow hv hbT hbF =>
            cases hv
            exact .resBorrow rfl
              (fun h => (hbT h).of_subtype
                (.resBorrow (α := some α) (α' := some α) rfl rfl (.refl rfl) (.deadLe hd)
                  (.refl rfl) (.refl rfl)))
              (fun h => (hbF h).of_subtype (.mutBorrow rfl rfl (.deadLe hd) (.refl rfl) (.refl rfl)))
        | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
        | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
        | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | activatedResLoan hv
        | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv
        | fnPtr hv | ghost hv => cases hv
      · intro he
        simp only [Value.Endable] at he ⊢
        exact ⟨he.1, fun _ => he.2 hd⟩
      · intro hf
        exact (frozenOpt_not_dead hf.2.2.2.1 hd).elim
      · cases res_b with
        | false =>
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe hd) (.refl rfl) (.refl rfl)
        | true =>
            simp only [Value.toBC]
            exact .resBorrow (α := some α) (α' := some α) rfl rfl
              (.refl rfl) (.deadLe hd) (.refl rfl) (.refl rfl)
      · cases res_b with
        | false =>
            simp only [Value.toBC]
            exact BCOriginStep.mutBorrow_ge (.deadLe hd) (BCOriginStep.refl rfl)
        | true =>
            simp only [Value.toBC]
            exact BCOriginStep.resBorrow_lft (α := some α) (α' := some α) (.refl rfl) (.deadLe hd)
  | cyclicResBorrowKeep hread hmem hlive hwrite =>
      rename_i π ℓ Α_c β₀ β f₀ f p ts
      have hd := dead_of_invalid hmem
      have hsub : ∀ {Α : BC.LftSet},
          (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).WellFormed D Δ (Γ.killSet Alpha) Α true →
          Subtype D Δ (.ext (Γ.killSet Alpha)) Α Ω.loanSet
            (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) (.cyclicResBorrow ℓ Α_c β₀ none f₀ f p ts) := by
        intro Α hw
        exact .cyclicResBorrow rfl rfl (.deadLe .empty) List.prefix_rfl
          (extSealRefl _) hw.2.2.2.2.1
      obtain ⟨Αo, hwOld⟩ := hinv.wellFormed.wellFormed_read hread
      refine hinv.preserve_simple_write hhid hnosb hread hwrite
        (hnewLfts := by simp [Value.toBC, BC.Value.lifetimes])
        (hnewHidden := ⟨by simp only [Value.hiddenAdt], by simp only [Value.retained]⟩)
        (hnewM := by simp only [Value.hiddenAdtM])
        (hnewCovered := Value.HardCovered.of_head id fun _ _ h => by simp [Value.childAt] at h)
        (.cyclicResBorrowKeep hread hmem hlive hwrite)
        (.cyclicResBorrowKeep rfl rfl hd)
        (fun hw => hw.subtype hinv.wellFormed.declsWf (hsub hw)) ?_ ?_ (fun h => h) ?_ hsub ?_ ?_
      · intro μ Α Y inside hf
        cases hf with
        | ifThenElse hv => cases hv
        | cyclicResBorrow hv hb =>
            cases hv
            exact .cyclicResBorrow rfl
              (hb.of_subtype (.mutBorrow rfl rfl (.deadLe hd) (.refl rfl) (.refl rfl)))
        | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
        | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
        | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv | activatedResLoan hv
        | activatedResBorrow hv | cyclicResLoan hv | box hv | adt hv | bot hv | fnPtr hv | ghost hv => cases hv
      · intro he
        simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at he ⊢
        obtain ⟨hdβ, hc⟩ := BC.Value.Endable_mutBorrow.mp he
        exact BC.Value.Endable_mutBorrow.mpr ⟨fun _ => hdβ hd, hc⟩
      · intro hf
        exact (frozenOpt_not_dead hf.2.1 hd).elim
      · simp only [Value.toBC]
        exact .mutBorrow rfl rfl
          (.deadLe hd) (.refl rfl) (.refl rfl)
      · simp only [Value.toBC]
        exact BCOriginStep.mutBorrow_ge (.deadLe hd) (BCOriginStep.refl rfl)
  | deadMutBorrow hread hmem hwrite =>
      rename_i π α τ_p_0 τ_p τ_c_0 τ_c ηs
      have hdead : BC.LftDead (Γ.killSet Alpha) α := by
        cases α with
        | none => exact .empty
        | some a => exact .mem hmem
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs).WellFormed
              D Δ (Γ.killSet Alpha) Α true := by
        intro Α holdWf
        exact ⟨holdWf.1, .empty, holdWf.2.2⟩
      have hnewForget : ∀ {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool},
          Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside
              (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs) →
            Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside
              (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs) := by
        intro μ Α Y inside _
        exact .deadMutBorrow rfl (fun _ h => nomatch h)
      have hnewEnd :
          (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs).Endable
            D Δ (Γ.killSet Alpha) →
          (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs).Endable
            D Δ (Γ.killSet Alpha) := by
        /- As for `cyclicMutBorrowKeep`: dropping the (pending) lifetime to `∅`
           makes the give-back check unconditional, and it is available because
           the old lifetime was pending. -/
        intro holdEnd
        simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at holdEnd ⊢
        obtain ⟨hdβ, hc⟩ := BC.Value.Endable_mutBorrow.mp holdEnd
        exact BC.Value.Endable_mutBorrow.mpr ⟨fun _ => hdβ hdead, hc⟩
      have hsub : ∀ {Α : BC.LftSet},
          (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            Subtype D Δ (.ext (Γ.killSet Alpha)) Α Ω.loanSet
              (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs)
              (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs) :=
        fun hw => .deadMutBorrow rfl rfl (.deadLe .empty)
          (extSealRefl _) (Chain.refl _)
      have hnewFrozen :
          (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs).FrozenValue
              (Γ.killSet Alpha) →
            (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs).FrozenValue
              (Γ.killSet Alpha) := by
        intro hfrozen
        simp only [Value.FrozenValue, Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead hfrozen.1 hdead).elim
      obtain ⟨Αo, hwOld⟩ := hinv.wellFormed.wellFormed_read hread
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs).toBC
            (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs).toBC := by
        simpa only [Value.toBC] using
          BC.SubtypeM.mutBorrow rfl rfl (.deadLe hdead)
            (.refl rfl) (.refl rfl)
      have horigin :
          BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs).toBC
            (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs).toBC := by
        simp only [Value.toBC]
        exact BCOriginStep.mutBorrow_ge (.deadLe hdead) (BCOriginStep.refl rfl)
      exact hinv.preserve_simple_write hhid hnosb hread hwrite
        (hnewLfts := by simp [Value.toBC, BC.Value.lifetimes])
        (hnewHidden := ⟨by simp only [Value.hiddenAdt], by simp only [Value.retained]⟩)
        (hnewM := by simp only [Value.hiddenAdtM])
        (hnewCovered := Value.HardCovered.of_head id fun _ _ h => by simp [Value.childAt] at h)
        (.deadMutBorrow hread hmem hwrite) (.deadMutBorrow rfl rfl)
        hnewWf hnewForget hnewEnd (fun h => h) hnewFrozen hsub hback horigin
  | deadShrBorrow hread hmem hwrite =>
      rename_i π α τ₀ τ
      have hdead : BC.LftDead (Γ.killSet Alpha) α := by
        cases α with
        | none => exact .empty
        | some a => exact .mem hmem
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.deadShrBorrow α τ₀ τ).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            (Value.deadShrBorrow none τ₀ τ).WellFormed
              D Δ (Γ.killSet Alpha) Α true := by
        intro Α holdWf
        exact ⟨holdWf.1.shrBorrow_reanchor (.deadLe hdead) (.deadLe .empty), .empty,
          holdWf.2.2.1, holdWf.2.2.2⟩
      have hnewForget : ∀ {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool},
          Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside
              (.deadShrBorrow α τ₀ τ) →
            Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside
              (.deadShrBorrow none τ₀ τ) :=
        fun _ => .deadShrBorrow rfl
      have hnewEnd :
          (Value.deadShrBorrow α τ₀ τ).Endable
            D Δ (Γ.killSet Alpha) →
          (Value.deadShrBorrow none τ₀ τ).Endable
            D Δ (Γ.killSet Alpha) := by
        intro _
        simp only [Value.Endable]
      have hsub : ∀ {Α : BC.LftSet},
          (Value.deadShrBorrow α τ₀ τ).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            Subtype D Δ (.ext (Γ.killSet Alpha)) Α Ω.loanSet
              (.deadShrBorrow α τ₀ τ)
              (.deadShrBorrow none τ₀ τ) :=
        fun _ => .deadShrBorrow rfl rfl (.deadLe .empty)
          (extSealRefl _)
      have hnewFrozen :
          (Value.deadShrBorrow α τ₀ τ).FrozenValue
              (Γ.killSet Alpha) →
            (Value.deadShrBorrow none τ₀ τ).FrozenValue
              (Γ.killSet Alpha) := by
        intro hfrozen
        simp only [Value.FrozenValue, Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead hfrozen.1 hdead).elim
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.deadShrBorrow none τ₀ τ).toBC
            (Value.deadShrBorrow α τ₀ τ).toBC := by
        simpa only [Value.toBC] using
          BC.SubtypeM.shrBorrow rfl rfl (.deadLe hdead) (.refl rfl)
      have horigin :
          BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.deadShrBorrow none τ₀ τ).toBC
            (Value.deadShrBorrow α τ₀ τ).toBC := by
        simp only [Value.toBC]
        exact BCOriginStep.shrBorrow_ge (.deadLe hdead)
      exact hinv.preserve_simple_write hhid hnosb hread hwrite
        (hnewLfts := by simp [Value.toBC, BC.Value.lifetimes])
        (hnewHidden := ⟨by simp only [Value.hiddenAdt], by simp only [Value.retained]⟩)
        (hnewM := by simp only [Value.hiddenAdtM])
        (hnewCovered := Value.HardCovered.of_head id fun _ _ h => by simp [Value.childAt] at h)
        (.deadShrBorrow hread hmem hwrite) (.deadShrBorrow rfl rfl)
        hnewWf hnewForget hnewEnd (fun h => h) hnewFrozen hsub hback horigin
  | shrBorrowKeep hread hmem hdead hlive hwrite =>
      rename_i π ℓ α₀ τ₀ α τ
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.shrBorrow ℓ α₀ τ₀ α τ).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            (Value.shrBorrow ℓ α₀ τ₀ none τ).WellFormed
              D Δ (Γ.killSet Alpha) Α true :=
        fun holdWf => ⟨holdWf.1.shrBorrow_reanchor (a' := some α₀) (b' := none) (.refl rfl)
          (.deadLe .empty), .deadLe .empty,
          holdWf.2.2⟩
      have hnewForget : ∀ {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool},
          Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside
              (.shrBorrow ℓ α₀ τ₀ α τ) →
            Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside
              (.shrBorrow ℓ α₀ τ₀ none τ) :=
        fun _ => .shrBorrow rfl
      have hnewEnd :
          (Value.shrBorrow ℓ α₀ τ₀ α τ).Endable
            D Δ (Γ.killSet Alpha) →
          (Value.shrBorrow ℓ α₀ τ₀ none τ).Endable
            D Δ (Γ.killSet Alpha) := by
        intro _
        simp [Value.Endable]
      have hsub : ∀ {Α : BC.LftSet},
          (Value.shrBorrow ℓ α₀ τ₀ α τ).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            Subtype D Δ (.ext (Γ.killSet Alpha)) Α Ω.loanSet
              (.shrBorrow ℓ α₀ τ₀ α τ)
              (.shrBorrow ℓ α₀ τ₀ none τ) :=
        fun _ => .shrBorrow rfl rfl (.deadLe .empty) (extSealRefl _)
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.shrBorrow ℓ α₀ τ₀ none τ).toBC
            (Value.shrBorrow ℓ α₀ τ₀ α τ).toBC := by
        simpa only [Value.toBC] using
          BC.SubtypeM.shrBorrow rfl rfl (.deadLe hdead) (.refl rfl)
      have horigin :
          BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.shrBorrow ℓ α₀ τ₀ none τ).toBC
            (Value.shrBorrow ℓ α₀ τ₀ α τ).toBC := by
        simp only [Value.toBC]
        exact BCOriginStep.shrBorrow_ge (.deadLe hdead)
      have hnewFrozen :
          (Value.shrBorrow ℓ α₀ τ₀ α τ).FrozenValue
              (Γ.killSet Alpha) →
            (Value.shrBorrow ℓ α₀ τ₀ none τ).FrozenValue
              (Γ.killSet Alpha) := by
        intro hfrozen
        simp only [Value.FrozenValue, Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead
          hfrozen.2.2.1 hdead).elim
      exact hinv.preserve_simple_write hhid hnosb hread hwrite
        (hnewLfts := by simp [Value.toBC, BC.Value.lifetimes])
        (hnewHidden := ⟨by simp only [Value.hiddenAdt], by simp only [Value.retained]⟩)
        (hnewM := by simp only [Value.hiddenAdtM])
        (hnewCovered := Value.HardCovered.of_head id fun _ _ h => by simp [Value.childAt] at h)
        (.shrBorrowKeep hread hmem hdead hlive hwrite) (.shrBorrowKeep rfl rfl)
        hnewWf hnewForget hnewEnd (fun h => h) hnewFrozen hsub hback horigin
  | shrLoan hread hmem hdead hwrite =>
      rename_i π vis ℓ α inner
      /- The payload moves from `insert α Α` to `insert none Α`; the extra
         lifetime `α` is dead, which is exactly what
         `Value.WellFormed.change_alpha` asks of it. -/
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.shrLoan vis ℓ α inner).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            (Value.shrLoan vis ℓ none inner).WellFormed
              D Δ (Γ.killSet Alpha) Α true := by
        intro Α holdWf
        refine ⟨fun _ => Or.inl ⟨rfl, BC.LftDead.empty⟩, ?_⟩
        have hpayload := holdWf.2
        cases vis with
        | false => simpa using hpayload
        | true =>
            refine hpayload.change_alpha_core (.of_kept ?_)
            intro β hβ
            rcases Finset.mem_insert.mp hβ with rfl | hβ
            · exact Or.inl (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hdead)
            · exact Or.inr (Finset.mem_insert_of_mem hβ)
      have hnewForget : ∀ {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool},
          Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside
              (.shrLoan vis ℓ α inner) →
            Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside
              (.shrLoan vis ℓ none inner) :=
        fun hf => by
          refine .shrLoan rfl (fun _ => Or.inr (Or.inl BC.LftDead.empty)) ?_
          refine (Forgettable.shrLoan_inv hf).2.change_alpha_core (.of_kept fun b hb => ?_)
            Forgettable.witnessCover_forbidden Forgettable.witnessCover_budget
            Forgettable.witnessCover_hidden
          split at hb
          case isTrue =>
            rw [if_pos (by assumption)]
            rcases Finset.mem_insert.mp hb with rfl | hb
            · exact Or.inl hdead
            · exact Or.inr (Finset.mem_insert_of_mem hb)
          case isFalse =>
            rw [if_neg (by assumption)]
            exact Or.inr hb
      have hnewEnd :
          (Value.shrLoan vis ℓ α inner).Endable
            D Δ (Γ.killSet Alpha) →
          (Value.shrLoan vis ℓ none inner).Endable
            D Δ (Γ.killSet Alpha) := by
        intro holdEnd
        simpa only [Value.Endable] using holdEnd
      have hsub : ∀ {Α : BC.LftSet},
          (Value.shrLoan vis ℓ α inner).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            Subtype D Δ (.ext (Γ.killSet Alpha)) Α Ω.loanSet
              (.shrLoan vis ℓ α inner) (.shrLoan vis ℓ none inner) :=
        fun _ =>
          .shrLoan rfl rfl (.deadLe hdead) (fun _ => Or.inr (fun _ h => nomatch h))
            (fun _ => Or.inr (Or.inl BC.LftDead.empty)) (.refl rfl)
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.shrLoan vis ℓ none inner).toBC
            (Value.shrLoan vis ℓ α inner).toBC := by
        -- `Value.toBC` does not reduce at a shared loan until `vis` is literal.
        cases vis with
        | false =>
            simp only [Value.toBC]
            exact .refl rfl
        | true =>
            simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_none] using
              BC.SubtypeM.shrLoan rfl rfl (.deadLe .empty) (.refl rfl)
      have horigin :
          BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.shrLoan vis ℓ none inner).toBC
            (Value.shrLoan vis ℓ α inner).toBC := by
        -- `Value.toBC` does not reduce at a shared loan until `vis` is literal.
        cases vis with
        | false =>
            simp only [Value.toBC]
            exact BCOriginStep.refl rfl
        | true =>
            simp only [Value.toBC]
            exact BCOriginStep.shrLoan_le (.deadLe .empty)
      have hnewFrozen :
          (Value.shrLoan vis ℓ α inner).FrozenValue (Γ.killSet Alpha) →
            (Value.shrLoan vis ℓ none inner).FrozenValue
              (Γ.killSet Alpha) := by
        intro hfrozen
        simp only [Value.FrozenValue, Value.Frozen] at hfrozen ⊢
        rcases hfrozen.1 with hvis | hα
        · exact ⟨Or.inl hvis, hfrozen.2⟩
        · exact (frozenOpt_not_dead hα hdead).elim
      exact hinv.preserve_simple_write hhid hnosb hread hwrite
        (hnewLfts := by
          cases vis with
          | true => simp [Value.toBC, BC.Value.lifetimes]
          | false => simp [Value.toBC])
        (hnewHidden := ⟨by simp only [Value.hiddenAdt], by simp only [Value.retained]⟩)
        (hnewM := by simp only [Value.hiddenAdtM])
        (hnewCovered := Value.HardCovered.of_head id fun e _ h => by
          cases e with
          | loan => exact h
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (.shrLoan hread hmem hdead hwrite) (.shrLoan rfl rfl hdead)
        hnewWf hnewForget hnewEnd (fun h => h) hnewFrozen hsub hback horigin
  | mutBorrowKeep hread hmem hdead hlive hwrite =>
      rename_i π ℓ α₀ α τ_p_0 τ_p current
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p current).WellFormed
              D Δ (Γ.killSet Alpha) Α true :=
        fun holdWf => ⟨.deadLe .empty, holdWf.2⟩
      /- `Forgettable-MutableBorrow` states the give-back check in `Γ ∖ β`;
         killing the already-dead `α` is a no-op in the `Ctx.Le` order
         (`Ctx.Le.kill_dead`), so the check transfers to `Γ ∖ ∅ = Γ`. -/
      have hnewForget : ∀ {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool},
          Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside
              (.mutBorrow ℓ α₀ α τ_p_0 τ_p current) →
            Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside
              (.mutBorrow ℓ α₀ none τ_p_0 τ_p current) := by
        intro μ Α Y inside hf
        obtain ⟨Y₁, hY₁, hsub_cf, hinner_cf⟩ :=
          Forgettable.mutBorrow_inv hf
        rw [extKill_dead (Γ := BC.ExtLftCtx.ext (Γ.killSet Alpha).toLftCtx) hdead] at hsub_cf
        exact .mutBorrow rfl hY₁ (Finset.inter_empty _) hsub_cf (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _)
          (hinner_cf.mu_dead_none hdead)
      have hnewEnd :
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).Endable
            D Δ (Γ.killSet Alpha) →
          (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p current).Endable
            D Δ (Γ.killSet Alpha) := by
        intro holdEnd
        simp only [Value.Endable] at holdEnd ⊢
        exact ⟨fun _ => holdEnd.1 hdead, holdEnd.2⟩
      have hsub : ∀ {Α : BC.LftSet},
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            Subtype D Δ (.ext (Γ.killSet Alpha)) Α Ω.loanSet
              (.mutBorrow ℓ α₀ α τ_p_0 τ_p current)
              (.mutBorrow ℓ α₀ none τ_p_0 τ_p current) :=
        fun hw => .mutBorrow rfl rfl (.deadLe .empty)
          (extSealRefl _) (.refl rfl)
      obtain ⟨Αo, hwOld⟩ := hinv.wellFormed.wellFormed_read hread
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p current).toBC
            (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).toBC := by
        simpa only [Value.toBC] using
          BC.SubtypeM.mutBorrow rfl rfl (.deadLe hdead)
            (.refl rfl) (.refl rfl)
      have horigin :
          BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p current).toBC
            (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).toBC := by
        simp only [Value.toBC]
        exact BCOriginStep.mutBorrow_ge (.deadLe hdead) (BCOriginStep.refl rfl)
      have hnewFrozen :
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).FrozenValue
              (Γ.killSet Alpha) →
            (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p current).FrozenValue
              (Γ.killSet Alpha) := by
        intro hfrozen
        simp only [Value.FrozenValue, Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead hfrozen.2.1 hdead).elim
      exact hinv.preserve_simple_write hhid hnosb hread hwrite
        (hnewLfts := by simp [Value.toBC, BC.Value.lifetimes])
        (hnewHidden := ⟨by simp only [Value.hiddenAdt], by simp only [Value.retained]⟩)
        (hnewM := by simp only [Value.hiddenAdtM])
        (hnewCovered := Value.HardCovered.of_head id fun e _ h => by
          cases e with
          | deref => exact h
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (.mutBorrowKeep hread hmem hdead hlive hwrite)
        (.mutBorrowKeep rfl rfl hdead)
        hnewWf hnewForget hnewEnd (fun h => h) hnewFrozen hsub hback horigin
  | cyclicMutBorrowKeep hread hmem hwrite =>
      rename_i π ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current
      have hdead : BC.LftDead (Γ.killSet Alpha) β := by
        cases β with
        | none => exact .empty
        | some b => exact .mem hmem
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c current).WellFormed
              D Δ (Γ.killSet Alpha) Α true :=
        fun holdWf => ⟨holdWf.1, .empty, holdWf.2.2⟩
      have hnewForget : ∀ {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool},
          Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside
              (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current) →
            Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside
              (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c current) := by
        intro μ Α Y inside hf
        obtain ⟨Y₁, hY₁, hsub_cf, hin_cf⟩ := Forgettable.cyclicMutBorrow_inv hf
        exact .cyclicMutBorrow rfl hY₁ (Finset.inter_empty _) hsub_cf
          (hin_cf.mu_dead_none hdead)
      have hnewEnd :
          (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current).Endable
            D Δ (Γ.killSet Alpha) →
          (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c current).Endable
            D Δ (Γ.killSet Alpha) := by
        intro holdEnd
        simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at holdEnd ⊢
        obtain ⟨hdβ, hc⟩ := BC.Value.Endable_mutBorrow.mp holdEnd
        exact BC.Value.Endable_mutBorrow.mpr ⟨fun _ => hdβ hdead, hc⟩
      have hsub : ∀ {Α : BC.LftSet},
          (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            Subtype D Δ (.ext (Γ.killSet Alpha)) Α Ω.loanSet
              (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current)
              (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c current) :=
        fun hw => .cyclicMutBorrow rfl rfl (.deadLe .empty)
          (extSealRefl _) (Chain.of_ext (BC.ExtSubtype.refl_ext _)) (.refl rfl) hw.2.2.1
      obtain ⟨Αo, hwOld⟩ := hinv.wellFormed.wellFormed_read hread
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c current).toBC
            (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current).toBC := by
        simpa only [Value.toBC] using
          BC.SubtypeM.mutBorrow rfl rfl (.deadLe hdead)
            (.refl rfl) (.refl rfl)
      have horigin :
          BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c current).toBC
            (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current).toBC := by
        simp only [Value.toBC]
        exact BCOriginStep.mutBorrow_ge (.deadLe hdead) (BCOriginStep.refl rfl)
      have hnewFrozen :
          (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current).FrozenValue
              (Γ.killSet Alpha) →
            (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c current).FrozenValue
              (Γ.killSet Alpha) := by
        intro hfrozen
        simp only [Value.FrozenValue, Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead hfrozen.1 hdead).elim
      exact hinv.preserve_simple_write hhid hnosb hread hwrite
        (hnewLfts := by simp [Value.toBC, BC.Value.lifetimes])
        (hnewHidden := ⟨by simp only [Value.hiddenAdt], by simp only [Value.retained]⟩)
        (hnewM := by simp only [Value.hiddenAdtM])
        (hnewCovered := Value.HardCovered.of_head id fun e _ h => by
          cases e with
          | cycle => exact h
          | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at h)
        (.cyclicMutBorrowKeep hread hmem hwrite) (.cyclicMutBorrowKeep rfl rfl hdead)
        hnewWf hnewForget hnewEnd (fun h => h) hnewFrozen hsub hback horigin
  | fakeMutLoan hread hmem hdead hwrite =>
      rename_i π α inner
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.fakeMutLoan α inner).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            (Value.fakeMutLoan none inner).WellFormed
              D Δ (Γ.killSet Alpha) Α true :=
        fun holdWf => holdWf
      have hnewForget : ∀ {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool},
          Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside
              (.fakeMutLoan α inner) →
            Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside
              (.fakeMutLoan none inner) :=
        fun hf =>
          .fakeMutLoan rfl (Or.inr BC.LftDead.empty)
            (Forgettable.fakeMutLoan_inv hf).2
      have hnewEnd :
          (Value.fakeMutLoan α inner).Endable
            D Δ (Γ.killSet Alpha) →
          (Value.fakeMutLoan none inner).Endable
            D Δ (Γ.killSet Alpha) := by
        intro holdEnd
        simpa only [Value.Endable] using holdEnd
      have hsub : ∀ {Α : BC.LftSet},
          (Value.fakeMutLoan α inner).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            Subtype D Δ (.ext (Γ.killSet Alpha)) Α Ω.loanSet
              (.fakeMutLoan α inner) (.fakeMutLoan none inner) :=
        fun _ => .fakeMutLoan rfl rfl (.deadLe hdead) (.refl rfl)
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.fakeMutLoan none inner).toBC
            (Value.fakeMutLoan α inner).toBC := by
        simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_none] using
          BC.SubtypeM.mutLoan rfl rfl (.deadLe .empty) (.refl rfl)
      have horigin :
          BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.fakeMutLoan none inner).toBC
            (Value.fakeMutLoan α inner).toBC := by
        simp only [Value.toBC]
        exact BCOriginStep.mutLoan_le (.deadLe .empty)
      have hnewFrozen :
          (Value.fakeMutLoan α inner).FrozenValue (Γ.killSet Alpha) →
            (Value.fakeMutLoan none inner).FrozenValue
              (Γ.killSet Alpha) := by
        intro hfrozen
        simp only [Value.FrozenValue, Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead hfrozen.1 hdead).elim
      exact hinv.preserve_simple_write hhid hnosb hread hwrite
        (hnewLfts := by simp [Value.toBC, BC.Value.lifetimes])
        (hnewHidden := ⟨by simp only [Value.hiddenAdt], by simp only [Value.retained]⟩)
        (hnewM := by simp only [Value.hiddenAdtM])
        (hnewCovered := Value.HardCovered.of_head id fun e _ h => by
          cases e with
          | loan => exact h
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (.fakeMutLoan hread hmem hdead hwrite) (.fakeMutLoan rfl rfl)
        hnewWf hnewForget hnewEnd (fun h => h) hnewFrozen hsub hback horigin
  | cyclicMutLoan hread hmem hdead hwrite =>
      rename_i π vis ℓ Α_c α τ_f τs
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            (Value.cyclicMutLoan vis ℓ Α_c none τ_f τs).WellFormed
              D Δ (Γ.killSet Alpha) Α true :=
        fun holdWf =>
          ⟨fun _ => .empty, holdWf.2.1, holdWf.2.2.1, holdWf.2.2.2⟩
      have hnewForget : ∀ {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool},
          Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside
              (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
            Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside
              (.cyclicMutLoan vis ℓ Α_c none τ_f τs) :=
        fun hf =>
          .cyclicMutLoan rfl
            ((Forgettable.cyclicMutLoan_inv hf).of_subtype
              (.mutLoan rfl rfl (.deadLe .empty) (.refl rfl)))
      have hnewEnd :
          (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).Endable
            D Δ (Γ.killSet Alpha) →
          (Value.cyclicMutLoan vis ℓ Α_c none τ_f τs).Endable
            D Δ (Γ.killSet Alpha) := by
        intro holdEnd
        simpa only [Value.Endable] using holdEnd
      have hsub : ∀ {Α : BC.LftSet},
          (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).WellFormed
              D Δ (Γ.killSet Alpha) Α true →
            Subtype D Δ (.ext (Γ.killSet Alpha)) Α Ω.loanSet
              (.cyclicMutLoan vis ℓ Α_c α τ_f τs)
              (.cyclicMutLoan vis ℓ Α_c none τ_f τs) :=
        fun holdWf => .cyclicMutLoan rfl rfl (.deadLe hdead)
          (List.prefix_refl τs) holdWf.2.2.1 (fun _ => .empty)
      have hback :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.cyclicMutLoan vis ℓ Α_c none τ_f τs).toBC
            (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).toBC := by
        cases vis with
        | false =>
            simp only [Value.toBC]
            exact .refl rfl
        | true =>
            simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_none] using
              BC.SubtypeM.mutLoan rfl rfl (.deadLe .empty) (.refl rfl)
      have horigin :
          BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅
            (Value.cyclicMutLoan vis ℓ Α_c none τ_f τs).toBC
            (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).toBC := by
        cases vis with
        | false =>
            simp only [Value.toBC]
            exact BCOriginStep.refl rfl
        | true =>
            simp only [Value.toBC]
            exact BCOriginStep.mutLoan_le (.deadLe .empty)
      have hnewFrozen :
          (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).FrozenValue
              (Γ.killSet Alpha) →
            (Value.cyclicMutLoan vis ℓ Α_c none τ_f τs).FrozenValue
              (Γ.killSet Alpha) := by
        intro hfrozen
        -- `Value.Frozen` of a cyclic mutable loan is `False`.
        simp only [Value.FrozenValue, Value.Frozen] at hfrozen
      exact hinv.preserve_simple_write hhid hnosb hread hwrite
        (hnewLfts := by
          cases vis with
          | true => simp [Value.toBC, BC.Value.lifetimes]
          | false => simp [Value.toBC])
        (hnewHidden := ⟨by simp only [Value.hiddenAdt], by simp only [Value.retained]⟩)
        (hnewM := by simp only [Value.hiddenAdtM])
        (hnewCovered := Value.HardCovered.of_head
          (fun _ => by simp only [Value.HardHeadLive, BC.LftLiveOpt])
          fun _ _ h => by simp [Value.childAt] at h)
        (.cyclicMutLoan hread hmem hdead hwrite) (.cyclicMutLoan rfl rfl hdead)
        hnewWf hnewForget hnewEnd
        (fun _ => by simp only [Value.NoHardPendingIn, BC.LftLiveOpt]) hnewFrozen hsub hback horigin

theorem SimpleReorgEnd.preserve {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hsteps : SimpleReorgEnd
      (Γ.killSet Alpha) Ω Ω')
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha)) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) := by
  induction hsteps with
  | refl =>
      exact ⟨hinv, hnosb⟩
  | tail hprefix hlast ih =>
      obtain ⟨hinv₁, hnosb₁⟩ := ih
      exact hinv₁.preserve_simple hhid hnosb₁ hlast

end BorrowCheck.LLBCA

end
