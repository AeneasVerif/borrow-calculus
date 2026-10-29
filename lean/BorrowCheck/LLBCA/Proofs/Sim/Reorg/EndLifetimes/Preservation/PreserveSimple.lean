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

/-- **The leaf obligations of a metadata-only `ReorgEnd` write** (`Value.EndWriteLeaf`): every
    `DirectSimpleEnd` step replaces a node by the same node with some of its lifetime metadata
    ended (its hidden lifetimes, children and stored types unchanged), so the positional typings
    and forgettability of the replaced node transfer to the written one in every context the
    growth write-backs reach. -/
private theorem DirectSimpleEnd.endWriteLeaf {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {π : Path} {old new : Value} (hD : D.WellFormed)
    (hstep : DirectSimpleEnd (Γ.killSet Alpha) Ω Ω')
    (hread : EnvRead Ω π old) (hwrite : EnvWrite Ω π new Ω')
    (hwf : ∃ Α, old.WellFormed D Δ (Γ.killSet Alpha) Α true) :
    Value.EndWriteLeaf D Δ (Γ.killSet Alpha) old new := by
  /- TODO(exadt-w3): per `DirectSimpleEnd` constructor (resLoanKeep, resBorrowKeep,
     cyclicResBorrowKeep, activatedResLoan, activatedResBorrow, deadMutBorrow, deadShrBorrow,
     shrBorrowKeep, shrLoan, mutBorrowKeep, cyclicMutBorrowKeep, fakeMutLoan, cyclicMutLoan):
     invert `HasTypeY` / `ForgettableU` of the node in a context `Γ'` with `LeafCtx` (binding
     nothing, weakening `kill(Γ, Α)`, consuming hidden lifetimes) and rebuild them for the
     written node (the growth is `0`: hidden lists and retained lists are unchanged). The
     constructors without structural typing (`Value.NoStructuralTyping`) go through
     HasType-Exact / -Tail / -Bot with the leaf step of the write's BC-origin step; the ended
     metadata is checked against `Γ'` (dead in `kill(Γ, Α)`, hence in every weakening). -/
  sorry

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
  have hnewLeaf : Value.EndWriteLeaf D Δ (Γ.killSet Alpha) old new :=
    DirectSimpleEnd.endWriteLeaf hinv.wellFormed.declsWf hstep hread hwrite
      (hinv.wellFormed.wellFormed_read hread)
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
      transportFree := hfree }⟩,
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
        (.activatedResLoan hread hmem hwrite)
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
        (.activatedResBorrow hread hmem hwrite)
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
        (.resLoanKeep hread hmem hlive hwrite)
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
        (.resBorrowKeep hread hmem hlive hwrite)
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
        (.deadMutBorrow hread hmem hwrite)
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
        (.deadShrBorrow hread hmem hwrite)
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
        (.shrBorrowKeep hread hmem hdead hlive hwrite)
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
        (.shrLoan hread hmem hdead hwrite)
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
          (extSealRefl _) (BC.ExtSubtype.refl_ext _) (.refl rfl) hw.2.2.1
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
        (.cyclicMutBorrowKeep hread hmem hwrite)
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
        (.fakeMutLoan hread hmem hdead hwrite)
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
        (.cyclicMutLoan hread hmem hdead hwrite)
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
