module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.UnderVar

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Endpoint
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenCtx
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem dead_of_invalid {Γ : BC.LftCtx} {α : Option Lifetime}
    (h : ¬ BC.LftValid Γ α) : BC.LftDead Γ α := by
  cases α with
  | none => exact (.emptyDead rfl)
  | some a => exact .dead rfl (fun h' => h (BC.LftValid_some.mpr h'))

/- The normalization below decides deadness in the step context `Ξ`; the facts about it hold in
   any context `Γ` in which every lifetime dead in `Ξ` is dead. -/
private theorem normalize_le {Ξ Γ : BC.LftCtx} (α : Option Lifetime) :
    BC.LftLe Γ (BC.LftCtx.endLft Ξ α) α := by
  by_cases hd : BC.LftDead Ξ α
  · simpa only [BC.LftCtx.endLft, if_pos hd] using (BC.LftLe.deadLe (β := α) (.emptyDead rfl))
  · simpa only [BC.LftCtx.endLft, if_neg hd] using (BC.LftLe.reflOld (α := α) rfl)

private theorem le_normalize {Ξ Γ : BC.LftCtx} (hΞ : ∀ α, BC.LftDead Ξ α → BC.LftDead Γ α) (α : Option Lifetime) :
    BC.LftLe Γ α (BC.LftCtx.endLft Ξ α) := by
  by_cases hd : BC.LftDead Ξ α
  · simpa only [BC.LftCtx.endLft, if_pos hd] using (BC.LftLe.deadLe (β := none) (hΞ _ hd))
  · simpa only [BC.LftCtx.endLft, if_neg hd] using (BC.LftLe.reflOld (α := α) rfl)

private theorem normalize_dead {Ξ Γ : BC.LftCtx} (hΞ : ∀ α, BC.LftDead Ξ α → BC.LftDead Γ α) {α : Option Lifetime} :
    BC.LftDead Γ (BC.LftCtx.endLft Ξ α) ↔ BC.LftDead Γ α :=
  ⟨fun hd => .leDead hd (le_normalize hΞ α), fun hd => .leDead hd (normalize_le α)⟩

private theorem endLftOpt_coe (Γ : BC.LftCtx) (α : Option Lifetime) :
    endLftOpt Γ α = BC.LftCtx.endLft Γ α := rfl

private theorem normalizeL_le {Ξ Γ : BC.LftCtx} (α : Option Lifetime) :
    BC.LftLe Γ (endLftOpt Ξ α) α :=
  normalize_le α

private theorem le_normalizeL {Ξ Γ : BC.LftCtx} (hΞ : ∀ α, BC.LftDead Ξ α → BC.LftDead Γ α) (α : Option Lifetime) :
    BC.LftLe Γ α (endLftOpt Ξ α) :=
  le_normalize hΞ α

private theorem bcForgettable_normalize_borrow {D Δ Ξ Γ Α inside} (hΞ : ∀ α, BC.LftDead Ξ α → BC.LftDead Γ α)
    {α : Option Lifetime} {p c}
    (h : BC.Forgettable D Δ Γ Α inside (.mutBorrow α p c)) :
    BC.Forgettable D Δ Γ Α inside (.mutBorrow (BC.LftCtx.endLft Ξ α) p c) :=
  .subtype (.mutBorrow rfl rfl (le_normalize hΞ α) (.refl) (.refl)) h

private theorem bcForgettable_normalize_loan {D Δ Ξ Γ Α inside} {α : Option Lifetime} {f}
    (h : BC.Forgettable D Δ Γ Α inside (.mutLoan α f)) :
    BC.Forgettable D Δ Γ Α inside (.mutLoan (BC.LftCtx.endLft Ξ α) f) :=
  .subtype (.mutLoan rfl rfl (normalize_le α) (.refl)) h

private theorem bcForgettable_normalize_reservedLoan {D Δ Ξ Γ Α inside} (hΞ : ∀ α, BC.LftDead Ξ α → BC.LftDead Γ α)
    {α β : Option Lifetime} {p c f}
    (h : BC.Forgettable D Δ Γ Α inside (.resLoan α p c β f)) :
    BC.Forgettable D Δ Γ Α inside
      (.resLoan (BC.LftCtx.endLft Ξ α) p c (BC.LftCtx.endLft Ξ β) f) :=
  .subtype (.resLoan rfl rfl (le_normalize hΞ α) (normalize_le β) (.refl) (.refl)
    (.refl)) h

private theorem bcForgettable_normalize_reservedBorrow {D Δ Ξ Γ Α inside} (hΞ : ∀ α, BC.LftDead Ξ α → BC.LftDead Γ α)
    {α β : Option Lifetime} {p f}
    (h : BC.Forgettable D Δ Γ Α inside (.resBorrow α p β f)) :
    BC.Forgettable D Δ Γ Α inside
      (.resBorrow (BC.LftCtx.endLft Ξ α) p (BC.LftCtx.endLft Ξ β) f) :=
  .subtype (.resBorrow rfl rfl (normalize_le α) (le_normalize hΞ β) (.refl) (.refl)) h

private theorem frozenOpt_not_dead
    {Γ : BC.LftCtx} {α : Option Lifetime}
    (hfrozen : BC.LftFrozenOpt Γ α)
    (hdead : BC.LftDead Γ α) : False := by
  cases α with
  | none => exact hfrozen
  | some α =>
      exact hdead.not_live (Γ.frozenLive hfrozen)

private theorem frozenOpt_valid {Γ : BC.LftCtx} {α : Option Lifetime}
    (hf : BC.LftFrozenOpt Γ α) : BC.LftValid Γ α := by
  cases α with
  | none => trivial
  | some a => exact BC.LftValid_some.mpr (Γ.frozenLive hf)

private theorem frozenOpt_valid_ext {Γe Ξ : BC.LftCtx}
    (hfr : ∀ a ∈ Γe.frozen, a ∈ Ξ.live) {α : Option Lifetime} (hf : BC.LftFrozenOpt Γe α) :
    BC.LftValid Ξ α := by
  cases α with
  | none => trivial
  | some a => exact BC.LftValid_some.mpr (hfr a hf)

/-- A forgettable BC mutable loan has a forgettable view
    (Subtype-MutableLoan-Right). -/
private theorem bcForgettable_mutLoan_inv {Δ' : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option Lifetime} {τ : BC.Ty}
    (h : BC.Forgettable D Δ' Γ Α inside (.mutLoan β τ)) :
    BC.Forgettable D Δ' Γ Α inside τ :=
  .subtype (.mutLoanRightOld rfl rfl (.refl)) h

/-- Inversion of `Forgettable-CyclicMutableLoan`; the LLBCα counterpart of the
    `*_inv` family of `Preserve.lean`. -/
private theorem Forgettable.cyclicMutLoan_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : Forgettable D Δ Γ Α inside (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    BC.Forgettable D Δ.toBC Γ Α inside (.mutLoan α (latestFuture τ_f τs)) := by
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

/-- **Endability lifts through a value write.** `Value.Endable` reads the BC image of a borrowed
    value only through `HasType`/the reserved-loan gate, both of which the BC step back
    `new.toBC ≤ old.toBC` lifts through the write (`Value.write_subtype_back`), and it does not
    look below bottoms, into cyclic or pinned mutable borrows, or into the fields of a folded
    value. No well-formedness is needed, only the annotations the write leaves unchanged. -/
theorem Value.Endable.write {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {old : Value} :
    ∀ {root root' : Value} {P : PathElems} {new : Value}, Write root P new root' →
      BC.Subtype D Δ.toBC Γ ∅ new.toBC old.toBC →
      (old.Endable D Δ Γ → new.Endable D Δ Γ) →
      Read root P old → root.AnnotationsWf D Δ.toBC → root.Endable D Δ Γ →
      root'.Endable D Δ Γ := by
  intro root root' P new hw
  induction hw with
  | base hP hout =>
      intro _ hnew hread _ hend
      subst hP hout
      cases hread with
      | base _ h =>
          subst h
          exact hnew hend
      | var _ hP | derefBox _ hP | derefMutBorrow _ hP | pinnedMutBorrow _ hP | cyclicMutBorrow _ hP
      | virtualMutLoan _ hP | fakeMutLoan _ hP | bot _ hP | shrLoan _ hP
      | deadMutBorrow _ hP | deadShrBorrow _ hP
      | activatedResBorrow _ hP | resLoan _ hP | activatedResLoan _ hP
      | cyclicResLoan _ hP | fieldTuple _ _ hP | fieldAdt _ _ hP | fieldVariants _ _ hP
      | ifThenElse _ hP => cases hP
  | var hv hP hout hw ih =>
      intro hback hnew hread hann hend
      subst hv hP hout
      simp only [Value.Endable] at hend ⊢
      exact ih hback hnew (hread.after_child rfl) (hann.child (e := .var) rfl) hend
  | derefBox hv hP hout hw ih =>
      intro hback hnew hread hann hend
      subst hv hP hout
      simp only [Value.Endable] at hend ⊢
      exact ih hback hnew (hread.after_child rfl) (hann.child (e := .deref) rfl) hend
  | derefMutBorrow hv hP hout hw ih =>
      intro hback hnew hread hann hend
      subst hv hP hout
      simp only [Value.Endable] at hend ⊢
      refine ⟨fun hd => ?_,
        ih hback hnew (hread.after_child rfl) (hann.child (e := .deref) rfl) hend.2⟩
      have hs := Value.write_subtype_back (Α := ∅) (hread.after_child rfl) hw hback
        (hann.child (e := .deref) rfl)
      unfold HasType at hend ⊢
      exact hs.trans (hend.1 hd)
  | pinnedMutBorrow hv hP hout hw ih =>
      intro _ _ _ _ hend
      subst hv hP hout
      simpa only [Value.Endable] using hend
  | cyclicMutBorrow hv hP hout hw ih =>
      intro _ _ _ _ hend
      subst hv hP hout
      simpa only [Value.Endable] using hend
  | virtualMutLoan hv hP hout hw ih =>
      intro _ _ _ _ hend
      subst hv hP hout
      simpa only [Value.Endable] using hend
  | deadMutBorrow hv hP hout hw ih =>
      intro _ _ _ _ hend
      subst hv hP hout
      simpa only [Value.Endable] using hend
  | deadShrBorrow hv hP hout hw ih =>
      intro _ _ _ _ _
      subst hv hP hout
      simp only [Value.Endable]
  | fakeMutLoan hv hP hout hw ih =>
      intro hback hnew hread hann hend
      subst hv hP hout
      simp only [Value.Endable] at hend ⊢
      exact ih hback hnew (hread.after_child rfl) (hann.child (e := .loan) rfl) hend
  | bot hv hP hout hw ih =>
      intro _ _ _ _ _
      subst hv hP hout
      simp only [Value.Endable]
  | shrLoan hv hP hout hw ih =>
      intro hback hnew hread hann hend
      subst hv hP hout
      simp only [Value.Endable] at hend ⊢
      exact ih hback hnew (hread.after_child rfl) (hann.child (e := .loan) rfl) hend
  | activatedResBorrow hv hP hout hw ih =>
      intro _ _ _ _ hend
      subst hv hP hout
      simpa only [Value.Endable] using hend
  | resLoan hv hP hout hw ih =>
      intro hback hnew hread hann hend
      subst hv hP hout
      simp only [Value.Endable] at hend ⊢
      refine ⟨hend.1, fun hres => ⟨ih hback hnew (hread.after_child rfl)
        (hann.child (e := .loan) rfl) (hend.2 hres).1, fun hd => ?_⟩⟩
      have hs := Value.write_subtype_back (Α := ∅) (hread.after_child rfl) hw hback
        (hann.child (e := .loan) rfl)
      refine BC.Subtype.selfBot_of_subtype ?_ ((hend.2 hres).2 hd)
      exact .mutBorrow rfl rfl (.reflOld rfl) (.reflOld rfl) (hs.mono_alpha (Finset.empty_subset _))
  | activatedResLoan hv hP hout hw ih =>
      intro _ _ _ _ hend
      subst hv hP hout
      simpa only [Value.Endable] using hend
  | cyclicResLoan hv hP hout hw ih =>
      intro _ _ _ _ hend
      subst hv hP hout
      simpa only [Value.Endable] using hend
  | @fieldTuple _ _ _ _ _ _ i _ _ hv hi hP hout hw ih =>
      intro hback hnew hread hann hend
      subst hv hP hout
      simp only [Value.Endable] at hend ⊢
      intro w hw'
      rcases List.mem_or_eq_of_mem_set hw' with h | rfl
      · exact hend w h
      · exact ih hback hnew (hread.after_child (e := .field i) hi)
          (hann.child (e := .field i) hi) (hend _ (List.mem_of_getElem? hi))
  | @fieldAdt _ _ _ _ _ _ _ _ _ _ _ _ _ _ i _ _ hv hi hP hout hw ih =>
      intro hback hnew hread hann hend
      subst hv hP hout
      simp only [Value.Endable] at hend ⊢
      split
      · next hc =>
          rw [if_pos hc] at hend
          intro w hw'
          rcases List.mem_or_eq_of_mem_set hw' with h | rfl
          · exact hend w h
          · exact ih hback hnew (hread.after_child (e := .field i) hi)
              (hann.child (e := .field i) hi) (hend _ (List.mem_of_getElem? hi))
      · next hc => rwa [if_neg hc] at hend
  | @fieldVariants _ _ _ _ _ _ _ _ _ _ i _ _ hv hi hP hout hw ih =>
      intro hback hnew hread hann hend
      subst hv hP hout
      simp only [Value.Endable] at hend ⊢
      refine ⟨fun w hw' => ?_, hend.2⟩
      rcases List.mem_or_eq_of_mem_set hw' with h | rfl
      · exact hend.1 w h
      · exact ih hback hnew (hread.after_child (e := .field i) hi)
          (hann.child (e := .field i) hi) (hend.1 _ (List.mem_of_getElem? hi))
  | ifThenElse hv hP hout hw ih =>
      intro hback hnew hread hann hend
      subst hv hP hout
      simp only [Value.Endable] at hend ⊢
      exact ⟨ih hback hnew (hread.after_child rfl) (hann.child (e := .ifThenElse) rfl) hend.1,
        hend.2⟩

/-- **Endability of an environment through a write, in `K`, from the annotations alone.** The
    written root keeps whichever disjunct of `Env.EndableOrNoHard` it had: endability lifts by
    `Value.Endable.write`, the absence of hard obligations by `Value.NoHardPendingIn.write`, and
    the hard cover by `Value.HardCovered.write`. Unlike `EnvWrite.endWrite_preserves_transport`,
    no well-formedness in `K` is needed. -/
theorem EnvWrite.endableOrNoHard {D : BC.DeclCtx} {Δ : TyVarCtx} {K Γh : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hall : Env.EndableOrNoHard D Δ K Γh Ω)
    (hann : ∀ p ∈ Ω.bindings, p.2.AnnotationsWf D Δ.toBC)
    (hread : EnvRead Ω π old) (hwrite : EnvWrite Ω π new Ω')
    (hback : BC.Subtype D Δ.toBC K ∅ new.toBC old.toBC)
    (hnewEndable : old.Endable D Δ K → new.Endable D Δ K)
    (hnewNoHard : old.NoHardPendingIn Γh → new.NoHardPendingIn Γh)
    (hnewCovered : old.HardHeadLive Γh →
      (∀ e c, old.childAt e = some c → old.forgetSourceAt e = none → c.HardCovered D Δ Γh) → new.HardCovered D Δ Γh)
    (hbackH : BC.Subtype D Δ.toBC Γh ∅ new.toBC old.toBC)
    (hnewKill : ¬ old.HardHeadLive Γh → old.KillStepCovered D Δ Γh →
      new.HardCovered D Δ Γh) :
    Env.EndableOrNoHard D Δ K Γh Ω' := by
  cases hread with
  | @base root hlook hreadValue =>
      cases hwrite with
      | @base root' out hlook' hwriteValue hΩ =>
          have hroot : root' = root := Option.some.inj (hlook'.symm.trans hlook)
          subst root'
          subst Ω'
          obtain ⟨⟨b, root₀⟩, hget, hvalue⟩ := Option.map_eq_some_iff.mp hlook
          simp only at hvalue
          subst root₀
          have hannRoot := hann (b, root) (List.mem_of_getElem? hget)
          intro x' v' hp
          by_cases hlt : π.pos < Ω.curFrame.bindings.length
          · have hgetC : Ω.curFrame.bindings[π.pos]? = some (b, root) := by
              rw [Env.curFrame_bindings_getElem? hlt]
              exact hget
            rw [Env.curFrame_bindings_update Ω π.pos out hgetC] at hp
            rcases List.mem_or_eq_of_mem_set hp with hp | heq
            · exact hall hp
            · injection heq with hbinder hvalue
              subst hvalue
              subst b
              rcases hall (List.mem_of_getElem? hgetC) with hroot | hroot | hroot
              · exact Or.inl (Value.Endable.write hwriteValue hback hnewEndable hreadValue
                  hannRoot hroot)
              · exact Or.inr (Or.inl
                  (hroot.write (hnewNoHard (hroot.read hreadValue)) hwriteValue))
              · exact Or.inr (Or.inr (Value.HardCovered.write hwriteValue hbackH
                  hnewCovered hnewKill hreadValue hannRoot hroot))
          · rw [Env.curFrame_bindings_update_of_none Ω π.pos out
              (List.getElem?_eq_none (by omega))] at hp
            exact hall hp

/-- The local facts of one in-place `ReorgEnd` step rewriting `old` into `new`, in a context
    `Γe`. The step decides deadness in `Ξ = kill(Γ, Α) ∪ {hidden(Ω), ∅}`; its local facts are
    needed there (well-formedness) and in `kill(Γ, Α)` (endability, droppability, the BC ending),
    both below `Ξ` with its frozen lifetimes. -/
private structure SimpleLocal (D : BC.DeclCtx) (Δ : TyVarCtx) (Γe : BC.LftCtx)
    (Λ : Finset LoanId) (old new : Value) : Prop where
  wf : ∀ {Α : BC.LftSet}, old.WellFormed D Δ Γe Α true → new.WellFormed D Δ Γe Α true
  forget : ∀ {Α : BC.LftSet} {inside : Bool},
    Forgettable D Δ Γe Α inside old → Forgettable D Δ Γe Α inside new
  endable : old.Endable D Δ Γe → new.Endable D Δ Γe
  noHard : old.NoHardPendingIn Γe → new.NoHardPendingIn Γe
  covered : old.HardHeadLive Γe →
    (∀ e c, old.childAt e = some c → old.forgetSourceAt e = none → c.HardCovered D Δ Γe) →
    new.HardCovered D Δ Γe
  frozen : old.Frozen Γe → new.Frozen Γe
  sub : ∀ {Α : BC.LftSet}, old.WellFormed D Δ Γe Α true → Subtype D Δ Γe Α Λ old new
  back : BC.Subtype D Δ.toBC Γe ∅ new.toBC old.toBC

/-- **The endability in `Ξ` of a target environment, read in its own `Ξ'`**: the step keeps the
    typing context (`hW`). -/
theorem Env.EndableOrNoHard.of_hctx_eq {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hW : Env.hctx (Γ.kill Alpha) Ω' = Env.hctx (Γ.kill Alpha) Ω)
    (h : Env.EndableOrNoHard D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Env.hctx (Γ.kill Alpha) Ω) Ω') :
    Env.EndableOrNoHard D Δ (Env.hctx (Γ.kill Alpha) Ω')
      (Env.hctx (Γ.kill Alpha) Ω') Ω' := by
  rw [hW]; exact h

/-- A simple ending step rewrites lifetimes in place, so it keeps the contained fold anchors. -/
private theorem DirectSimpleEnd.containedStep {Γ Ξ : BC.LftCtx} {Ω Ω' : Env}
    (h : DirectSimpleEnd Γ Ω Ω') : Env.ContainedStep Ξ Ω Ω' := by
  cases h with
  | resLoanKeep hr _ _ hw => exact .single hr hw (fun _ h => h) (fun h => h)
  | resBorrowKeep hr _ _ hw => exact .single hr hw (fun _ h => h) (fun h => h)
  | cyclicResBorrowKeep hr _ _ hw => exact .single hr hw (fun _ h => h) (fun h => h)
  | activatedResLoan hr _ hw => exact .single hr hw (fun _ h => h) (fun h => h)
  | activatedResBorrow hr _ hw => exact .single hr hw (fun _ h => h) (fun h => h)
  | deadMutBorrow hr _ hw =>
      refine .single hr hw (fun _ h => h) (fun h => ?_)
      cases ‹Option Value› with
      | none => exact h
      | some _ => exact h
  | pinnedMutBorrowReset hr _ hw => exact .single hr hw (fun _ h => h) (fun h => h)
  | deadShrBorrow hr _ hw =>
      refine .single hr hw (fun _ h => h) (fun h => ?_)
      cases ‹Option Value› with
      | none => exact h
      | some _ => exact h
  | shrBorrowKeep hr _ _ _ hw => exact .single hr hw (fun _ h => h) (fun h => h)
  | shrLoan hr _ _ hw => exact .single hr hw (fun _ h => h) (fun h => h)
  | mutBorrowKeep hr _ _ _ hw => exact .single hr hw (fun _ h => h) (fun h => h)
  | cyclicMutBorrowKeep hr _ hw => exact .single hr hw (fun _ h => h) (fun h => h)
  | fakeMutLoan hr _ _ hw => exact .single hr hw (fun _ h => h) (fun h => h)
  | cyclicMutLoan hr _ _ hw => exact .single hr hw (fun _ h => h) (fun h => h)

/-- One `ReorgEnd` step that rewrites a single value in place, deciding deadness in
    `Ξ = kill(Γ, Α) ∪ {hidden(Ω), ∅}`.

    **The local data are supplied as transports, not as absolute facts.**
    The write position's enclosing-shared-loan index is discovered by the
    descent inside `Value.endWrite_preserves_transport`, and the replacement is
    in general *not* well formed at `∅` — a `ReorgEnd` step under a live visible
    shared loan rewrites a value that only exists at the accumulated index.
    Well-formedness and the absence of hard shared borrows are transported in `Ξ`;
    endability, droppability and the BC ending in `kill(Γ, Α)`. -/
private theorem Env.ReorgInvariant.preserve_simple_write {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω))
    {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hstep : DirectSimpleEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω')
    (hkill : ¬ old.HardHeadLive (Env.hctx (Γ.kill Alpha) Ω) →
      old.KillStepCovered D Δ (Env.hctx (Γ.kill Alpha) Ω) →
      new.HardCovered D Δ (Env.hctx (Γ.kill Alpha) Ω))
    (hloc : ∀ {Γe : BC.LftCtx},
      (∀ α, BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α → BC.LftDead Γe α) →
      (∀ a ∈ Γe.frozen, a ∈ (Env.hctx (Γ.kill Alpha) Ω).live) →
      SimpleLocal D Δ Γe Ω.loanSet old new) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω') := by
  have hD := hinv.wellFormed.declsWf
  have hhid : Ω'.hidden = Ω.hidden := hstep.hidden_eq
  have hX := Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha
  have hX' : ∀ x ∈ Ω'.hidden, x ∉ (Γ.kill Alpha).live := hhid ▸ hX
  /- P5: the step keeps `Γ^Ω`; with I6, `Ξ = Env.hctx K Ω` is its own context before and after. -/
  have hP5 : ∀ Γ' : BC.LftCtx, Env.hctx Γ' Ω' = Env.hctx Γ' Ω := fun _ =>
    ReorgEnd.hctx_eq (SimpleReorgEnd.toReorgEnd (D := D) (Δ := Δ) (.tail .refl hstep))
  have hWK : Env.hctx (Γ.kill Alpha) Ω' = Env.hctx (Γ.kill Alpha) Ω := id (hP5 _)
  have hclΞ : Env.hctx (Env.hctx (Γ.kill Alpha) Ω) Ω = Env.hctx (Γ.kill Alpha) Ω :=
    Env.hctx_idem _ _
  have hclΞ' : Env.hctx (Env.hctx (Γ.kill Alpha) Ω) Ω' = Env.hctx (Γ.kill Alpha) Ω :=
    Env.hctx_hctx_of_hctx_eq _ (hP5 _)
  have hdeadK : ∀ α, BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α → BC.LftDead (Γ.kill Alpha) α :=
    fun _ h => BC.LftDead.of_extend_nil (BC.LftDead.hctx_iff.mp h)
  have hlocE : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Env.hctx (Γ.kill Alpha) Ω)
      (Env.hctx (Γ.kill Alpha) Ω) Γe → SimpleLocal D Δ Γe Ω.loanSet old new :=
    fun hΓe => hloc (fun _ h => hΓe.ctxLe.lftDead h)
      (fun a ha => (Env.hctx (Γ.kill Alpha) Ω).frozenLive (hΓe.2.1 ▸ ha))
  have hlocΞ := hloc (fun _ h => h) (fun a ha => (Env.hctx (Γ.kill Alpha) Ω).frozenLive ha)
  have hk0 := BC.LftCtx.killSet_empty (Env.hctx (Γ.kill Alpha) Ω)
  have hliveΞ : ∀ x ∈ Ω.hidden, x ∈ (Env.hctx (Γ.kill Alpha) Ω).live :=
    fun x hx => (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx)
  have hwfΞ : Env.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω true :=
    hinv.wellFormed.congr_hctx hclΞ.symm (TyVarCtx.WellFormed.hctx_of_declsWf hinv.wellFormed.declsWf hX hinv.wellFormed.tyVarsWf)
  have hnewVal : new.AllValidLifetimes (Γ.extend Ω.hidden []) := by
    have h := (hstep.allValid hinv.allValid).read hwrite.read_written
    rwa [hhid] at h
  /- Well-formedness and the absence of hard shared borrows, in `Ξ`. -/
  have hlocalTransform : ∀ {Α : BC.LftSet},
      old.WellFormed D Δ ((Env.hctx (Γ.kill Alpha) Ω).kill ∅) Α true →
      Value.EndTransform D Δ ((Env.hctx (Γ.kill Alpha) Ω).kill ∅) Α
        Ω.loanSet old new := by
    rw [hk0]
    exact fun hwf => (hlocΞ.sub hwf).toEndTransform hD hwf hlocΞ.back (hread.hiddenLive_hctx _)
  have htargetRootWf : ∀ {root target : Value},
      Ω.lookup π.pos = some root →
      Write root π.projs new target →
      target.WellFormed D Δ ((Env.hctx (Γ.kill Alpha) Ω).kill ∅) ∅ true := by
    intro root target hlook hwriteValue
    obtain ⟨⟨binder, root₀⟩, hget, hvalue⟩ :=
      Option.map_eq_some_iff.mp hlook
    simp only at hvalue
    subst root₀
    have hrootWf : root.WellFormed D Δ ((Env.hctx (Γ.kill Alpha) Ω).kill ∅) ∅ true := by
      rw [hk0]
      exact hinv.wellFormed.bindingsWf (binder, root) (List.mem_of_getElem? hget)
    refine (Value.endWrite_preserves_transport (hidden := true) hD (EndFieldCtx.self _)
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
        rw [hk0]
        exact hlocΞ.wf) ?_ ?_ ?_ ?_
      (hinv.allValid (binder, root) (List.mem_of_getElem? hget)) (Value.AllValidLifetimes.hctx_iff.mpr hnewVal)
      (fun η h => by rw [hk0]; exact hliveΞ η (Env.mem_hidden_of_lookup hlook η h))).wellFormed
    · exact fun {_} hΓe {_} {_} hf => (hlocE (hk0 ▸ hΓe)).forget hf
    · rw [hk0]
      exact hlocΞ.endable
    · rw [hk0]
      exact hlocΞ.frozen
    · exact fun hΓe => (hlocE (hk0 ▸ hΓe)).back
  have hrootPres := hwrite.endWrite_rootPreserves
    (by rw [hk0]; exact hwfΞ) (by rw [hk0]; exact hnosb) hread
    hlocalTransform htargetRootWf
    (hstep.toDirect (D := D) (Δ := Δ)).symbolicOrigin
    (hstep.toDirect (D := D) (Δ := Δ)).conditionalOrigin
    (by rw [hk0]; exact hclΞ) (by rw [hk0]; exact hclΞ')
  rw [hk0] at hrootPres
  obtain ⟨hwf'Ξ, hnosb'⟩ := hrootPres
  have hwf' : Env.WellFormed D Δ (Γ.kill Alpha) Ω' true := by
    exact hwf'Ξ.congr_hctx (hclΞ'.trans hWK.symm) hinv.wellFormed.tyVarsWf
  have hpinLinks' : Env.PinnedLinks D Δ (Γ.kill Alpha) Ω' := by
    have h := hwrite.endWrite_pinnedLinksAt
      (by rw [hk0]; exact hwfΞ) hread hlocalTransform htargetRootWf
      (by rw [hk0]; exact hclΞ) hwf'.borrowUnique (by rw [hk0]; exact hinv.pinnedLinks.at_hctx)
    rw [hk0, ← hWK] at h
    exact h.toPinnedLinks_hctx
  /- Droppability, in `Ξ`. -/
  have hdropΞ : Env.AnonDroppable D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω' := by
    have hbw : ∀ p ∈ Ω.bindings,
        p.2.WellFormed D Δ ((Env.hctx (Γ.kill Alpha) Ω).kill ∅) ∅ true := by
      rw [hk0]
      exact hinv.wellFormed.bindingsWf
    have hd : Env.AnonDroppable D Δ ((Env.hctx (Γ.kill Alpha) Ω).kill ∅) Ω := by
      rw [hk0]
      exact hinv.anonDroppable
    have h : Env.AnonDroppable D Δ ((Env.hctx (Γ.kill Alpha) Ω).kill ∅) Ω' :=
      hwrite.endWrite_anonDroppable hD (EndFieldCtx.self _) hbw hd hread
      (fun {mode} hm => by
        have hmt : mode = true := hm rfl
        subst hmt
        rw [hk0]
        exact hlocΞ.wf)
      (fun {_} hΓe {_} {_} _ hf => (hlocE (hk0 ▸ hΓe)).forget hf)
      (by rw [hk0]; exact hlocΞ.endable) (fun _ => by rw [hk0]; exact hlocΞ.frozen)
      (fun hΓe => (hlocE (hk0 ▸ hΓe)).back) hinv.allValid hnewVal (by rw [hk0]; exact hliveΞ)
    rwa [hk0] at h
  /- Endability, in `Ξ`: from the annotations alone. -/
  have hlocalEnd : Env.EndableOrNoHard D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Env.hctx (Γ.kill Alpha) Ω) Ω' :=
    hwrite.endableOrNoHard hinv.endable
      (fun p hp => (hinv.wellFormed.bindingsWf p hp).annotationsWf) hread hlocΞ.back
      hlocΞ.endable hlocΞ.noHard hlocΞ.covered hlocΞ.back hkill
  obtain ⟨Ω_r, hto, hend⟩ := hinv.bcEnd
  rw [← hto] at hend
  have hend' := hstep.endTargetOf (fun _ h => hdeadK _ h) hend
  have hvalid' := hstep.allValid hinv.allValid
  have hendable' : Env.EndableOrNoHard D Δ (Env.hctx (Γ.kill Alpha) Ω')
      (Env.hctx (Γ.kill Alpha) Ω') Ω' :=
    Env.EndableOrNoHard.of_hctx_eq hWK hlocalEnd
  rw [hWK]
  exact ⟨Env.ReorgInvariant.PreFlip.toReorgV
    (hvf := hstep.varFrozen hwfΞ hinv.varFrozen_hctx hinv.varFrozen) ⟨hinv.group, hendable',
    hvalid',
    ⟨Ω'.toBC, rfl, hend'⟩,
    hwf', by simp only [hWK]; exact hdropΞ,
    hstep.cyclicResPairsUnderVar hinv.cyclicResPairsUnderVar hwfΞ hinv.varFrozen_hctx hwf'Ξ,
    (SimpleReorgEnd.toReorgEnd (D := D) (Δ := Δ) (.tail .refl hstep)).borrowDepAcyclic
      hinv.borrowDepAcyclic,
    (Env.HiddenWfEnd.directReorgEnd_selfref_hctx (D := D) (Δ := Δ) hstep.toDirect hstep.containedStep
      hinv.hiddenWf).2, hpinLinks',
      (SimpleReorgEnd.toReorgEnd (D := D) (Δ := Δ) (.tail .refl hstep)).anchorsAcyclicW
        hinv.anchorsAcyclic,
      (hstep.toDirect (D := D) (Δ := Δ)).upWfPair hinv.upWf⟩,
    hnosb'⟩

theorem Env.ReorgInvariant.preserve_simple {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω))
    (hstep : DirectSimpleEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω') :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω') := by
  cases hstep with
  | activatedResLoan hread hmem hwrite =>
      rename_i π α p c β f current
      refine hinv.preserve_simple_write hnosb hread hwrite
        (.activatedResLoan hread hmem hwrite)
        (fun _ h => (h.elim rfl).elim) fun {Γe} hle hfr => ?_
      obtain ⟨Α₀, hw₀⟩ := hinv.wellFormed.wellFormed_read_hctx hread
      have ha := hw₀.1
      have hsub : ∀ {Α : BC.LftSet},
          (Value.activatedResLoan α p c β f current).WellFormed D Δ Γe Α true →
          Subtype D Δ Γe Α Ω.loanSet
            (.activatedResLoan α p c β f current)
            (.activatedResLoan (endLftOpt (Env.hctx (Γ.kill Alpha) Ω) α) p c
              (endLftOpt (Env.hctx (Γ.kill Alpha) Ω) β) f current) := by
        intro Α hw
        exact .activatedResLoan rfl rfl
          (.resLoan rfl rfl (normalizeL_le α) (le_normalizeL hle β)
            (.refl) (.refl) (.refl))
          (by rw [endLftOpt_coe]; exact (normalize_dead hle).mpr hw.1) (.refl rfl)
          (BC.Subtype.trans hw.2.2.2 (.mutLoan rfl rfl (le_normalizeL hle β) (.refl)))
      obtain ⟨Αo, hwOld⟩ := hinv.wellFormed.wellFormed_read_hctx hread
      have hwf : ∀ {Α : BC.LftSet},
          (Value.activatedResLoan α p c β f current).WellFormed D Δ Γe Α true →
          (Value.activatedResLoan (endLftOpt (Env.hctx (Γ.kill Alpha) Ω) α) p c
            (endLftOpt (Env.hctx (Γ.kill Alpha) Ω) β) f current).WellFormed
            D Δ Γe Α true := by
        intro Α hw
        have hrl := BC.Ty.WellFormed.resLoan_iff.mp hw.2.1
        exact ⟨by rw [endLftOpt_coe]; exact (normalize_dead hle).mpr hw.1,
          BC.Ty.WellFormed.resLoan_iff.mpr ⟨hrl.1, hrl.2.1, hrl.2.2.1, hrl.2.2.2.1,
            hrl.2.2.2.2.1, lftVar_LC_bind _ [], lftVar_LC_bind _ []⟩,
          hw.2.2.1,
          BC.Subtype.trans hw.2.2.2 (.mutLoan rfl rfl (le_normalizeL hle β) (.reflOld rfl))⟩
      refine ⟨hwf, ?_, ?_, fun h => h,
        Value.HardCovered.of_head id fun e _ h => by
          cases e with
          | loan => exact h
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h, ?_, hsub, ?_⟩
      · intro Α inside hf
        cases hf with
        | ifThenElse hv => cases hv
        | activatedResLoan hv hm hi =>
            cases hv
            have hdα : BC.LftDead Γe α := hle _ ha
            rw [BC.LftCtx.kill_eq_of_dead hdα] at hm
            refine .activatedResLoan rfl ?_ hi
            rw [endLftOpt_coe, BC.LftCtx.kill_eq_of_dead ((normalize_dead hle).mpr hdα)]
            exact hm
        | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
        | cyclicMutLoan hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv
        | fakeMutLoan hv
        | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
        | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv
        | fnPtr hv | variants hv => cases hv
      · intro he
        simp only [Value.Endable, endLftOpt_coe] at he ⊢
        have he' := he
        rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.monadLift_eq_ofOpt] at he'
        obtain ⟨hc', hf', hdα⟩ := BC.Ty.Endable_resLoan.mp he'
        rw [← BC.LftVar.monadLift_eq_ofOpt] at hdα
        refine .resLoan rfl hc' hf' (fun hd => ?_)
        rw [normalize_dead hle] at hd
        have hrl := BC.Ty.WellFormed.resLoan_iff.mp hw₀.2.1
        obtain ⟨ht, hf⟩ := (hdα hd).mutBorrow_selfBot_current hinv.wellFormed.declsWf
          (BC.Ty.WellFormed.mutBorrow_iff.mpr
            ⟨hrl.1, hrl.2.2.1, hrl.2.2.2.1, lftVar_LC_bind _ []⟩)
        rw [BC.LftCtx.kill_eq_of_dead hd] at ht
        exact .botOld rfl rfl
          (.mutBorrow rfl (ht.mono (BC.Ctx.Le.kill_self _ _)) hf.change_alpha_inside) .refl
          nofun
      · intro hf
        exact (hmem ⟨frozenOpt_valid_ext hfr hf.1, frozenOpt_valid_ext hfr hf.2.1⟩).elim
      · simp only [Value.toBC]
        exact .resLoan rfl rfl
          (le_normalizeL hle α) (normalizeL_le β) (.refl)
          (.refl) (.refl)
  | activatedResBorrow hread hmem hwrite =>
      rename_i π α p β f current
      refine hinv.preserve_simple_write hnosb hread hwrite
        (.activatedResBorrow hread hmem hwrite)
        (fun _ h => (h.elim rfl).elim) fun {Γe} hle hfr => ?_
      have hsub : ∀ {Α : BC.LftSet},
          (Value.activatedResBorrow α p β f current).WellFormed D Δ Γe Α true →
          Subtype D Δ Γe Α Ω.loanSet
            (.activatedResBorrow α p β f current)
            (.activatedResBorrow (endLftOpt (Env.hctx (Γ.kill Alpha) Ω) α) p
              (endLftOpt (Env.hctx (Γ.kill Alpha) Ω) β) f current) := by
        intro Α hw
        exact .activatedResBorrow rfl rfl
          (.resBorrow rfl rfl (le_normalizeL hle α) (normalizeL_le β) (.refl) (.refl))
          (.refl rfl)
          (BC.Subtype.trans hw.2.2
            (.mutBorrow rfl rfl (normalizeL_le β) (.refl)
              (.refl)))
      obtain ⟨Αo, hwOld⟩ := hinv.wellFormed.wellFormed_read_hctx hread
      have hwf : ∀ {Α : BC.LftSet},
          (Value.activatedResBorrow α p β f current).WellFormed D Δ Γe Α true →
          (Value.activatedResBorrow (endLftOpt (Env.hctx (Γ.kill Alpha) Ω) α) p
            (endLftOpt (Env.hctx (Γ.kill Alpha) Ω) β) f current).WellFormed
            D Δ Γe Α true := by
        intro Α hw
        have hrb := BC.Ty.WellFormed.resBorrow_iff.mp hw.1
        exact ⟨BC.Ty.WellFormed.resBorrow_iff.mpr ⟨hrb.1, hrb.2.1, hrb.2.2.1,
            lftVar_LC_bind _ [], lftVar_LC_bind _ []⟩,
          hw.2.1,
          BC.Subtype.trans hw.2.2
            (.mutBorrow rfl rfl (normalizeL_le β) (.reflOld rfl) (.reflOld rfl))⟩
      refine ⟨hwf, ?_, ?_, fun h => h,
        Value.HardCovered.of_head id fun e _ h => by
          cases e with
          | loan => exact h
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h, ?_, hsub, ?_⟩
      · intro Α inside hf
        cases hf with
        | ifThenElse hv => cases hv
        | activatedResBorrow hv hm hi =>
            cases hv
            refine .activatedResBorrow rfl ?_ hi
            rw [endLftOpt_coe, endLftOpt_coe]
            exact bcForgettable_normalize_reservedBorrow hle hm
        | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
        | cyclicMutLoan hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv
        | fakeMutLoan hv
        | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv | activatedResLoan hv
        | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv | fnPtr hv
            | variants hv => cases hv
      · intro he
        simp only [Value.Endable, endLftOpt_coe] at he ⊢
        rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.monadLift_eq_ofOpt] at he ⊢
        obtain ⟨hp', hdβ⟩ := BC.Ty.Endable_resBorrow.mp he
        exact BC.Ty.Endable_resBorrow.mpr ⟨hp', fun hd => hdβ ((normalize_dead hle).mp hd)⟩
      · intro hf
        exact (hmem ⟨frozenOpt_valid_ext hfr hf.1, frozenOpt_valid_ext hfr hf.2.1⟩).elim
      · simp only [Value.toBC]
        exact .resBorrow rfl rfl (normalizeL_le α) (le_normalizeL hle β) (.refl) (.refl)
  | resLoanKeep hread hmem hlive hwrite =>
      rename_i π res vis ℓ α₀ α p current β₀ β f ts
      refine hinv.preserve_simple_write hnosb hread hwrite
        (.resLoanKeep hread hmem hlive hwrite)
        (fun _ h => (h.elim rfl).elim) fun {Γe} hle hfr => ?_
      have hdΞ := dead_of_invalid hmem
      have hd := hle _ hdΞ
      have hsub : ∀ {Α : BC.LftSet},
          (Value.resLoan res ℓ α₀ α p current vis β₀ β f ts).WellFormed
            D Δ Γe Α true →
          Subtype D Δ Γe Α Ω.loanSet
            (.resLoan res ℓ α₀ α p current vis β₀ β f ts)
            (.resLoan res ℓ α₀ none p current vis β₀ β f ts) := by
        intro Α hw
        exact .resLoan rfl rfl (.deadLe (.emptyDead rfl)) (.refl) (.refl)
          (.refl rfl) List.prefix_rfl hw.2.2.2.2.2.2.1 (fun _ => (.emptyDead rfl))
          (fun hv => (hw.2.2.2.2.2.2.2.1 hv).2.2)
          (fun hv => (hw.2.2.2.2.2.2.2.1 hv).2.1)
          hw.2.2.2.2.2.2.2.2.1
      obtain ⟨Αo, hwOld⟩ := hinv.wellFormed.wellFormed_read_hctx hread
      have hwf : ∀ {Α : BC.LftSet},
          (Value.resLoan res ℓ α₀ α p current vis β₀ β f ts).WellFormed D Δ Γe Α true →
          (Value.resLoan res ℓ α₀ none p current vis β₀ β f ts).WellFormed D Δ Γe Α true :=
        fun hw => ⟨.deadLe (.emptyDead rfl), hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
          hw.2.2.2.2.2.2.1, fun hr => ⟨.emptyDead rfl, (hw.2.2.2.2.2.2.2.1 hr).2⟩,
          hw.2.2.2.2.2.2.2.2⟩
      refine ⟨hwf, ?_, ?_, fun h => h,
        Value.HardCovered.of_head id (fun e _ h => by
          cases e with
          | loan => exact h
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
          (fun _ h => Value.resLoan_forgetSourceAt_none h), ?_, hsub, ?_⟩
      · intro Α inside hf
        cases hf with
        | ifThenElse hv => cases hv
        | resLoan hv ht hc hl =>
            cases hv
            rw [BC.LftCtx.kill_eq_of_dead hd] at ht
            exact .resLoan rfl ht hc.change_alpha_inside hl
        | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
        | cyclicMutLoan hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv
        | fakeMutLoan hv
        | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resBorrow hv | activatedResLoan hv
        | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv
        | fnPtr hv | variants hv => cases hv
      · intro he
        have hmb : (BC.Ty.mutBorrow α p current.toBC).WellFormedL D Δ.toBC :=
          BC.Ty.WellFormedL.mutBorrow_iff.mpr
            ⟨hwOld.2.2.2.2.1.symm, hwOld.2.2.2.2.2.2.2.2.2.1.toL, hwOld.2.2.2.1.toBC⟩
        have hmbc : (BC.Ty.mutBorrow α p current.toBC).Closed := by lcv_close
        simp only [Value.Endable] at he ⊢
        exact ⟨he.1, fun hv => ⟨(he.2 hv).1, fun _ =>
          HasType.reservedEndableGate hinv.wellFormed.declsWf hmb hmbc hd ((he.2 hv).2 hd)⟩⟩
      · intro hf
        exact (frozenOpt_not_dead hf.2.1 hd).elim
      · cases res with
        | false =>
            cases vis with
            | false => exact .reflOld (by simp only [Value.toBC])
            | true => exact .reflOld (by simp only [Value.toBC])
        | true =>
            simp only [Value.toBC]
            exact .resLoan rfl rfl
              (.deadLe hd) (.refl) (.refl) (.refl) (.refl)
  | resBorrowKeep hread hmem hlive hwrite =>
      rename_i π res_b ℓ α₀ α p ts β₀ β f₀ f
      refine hinv.preserve_simple_write hnosb hread hwrite
        (.resBorrowKeep hread hmem hlive hwrite)
        (fun _ h => by
          rcases h with ⟨_, _, _, _, _, _, ⟨⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, heq, hk, hf⟩ |
            ⟨_, _, _, _, _, _, _, _, _, ⟨⟩, -⟩
          cases heq
          exact .resKillStep rfl hk hf) fun {Γe} hle hfr => ?_
      have hdΞ := dead_of_invalid hmem
      have hd := hle _ hdΞ
      have hsub : ∀ {Α : BC.LftSet},
          (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f).WellFormed D Δ Γe Α true →
          Subtype D Δ Γe Α Ω.loanSet
            (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f) (.resBorrow res_b ℓ α₀ α p ts β₀ none f₀ f) := by
        intro Α hw
        exact .resBorrow rfl rfl (.refl) (.deadLe (.emptyDead rfl)) List.prefix_rfl
          hw.2.2.2.2.1 (.refl) hw.2.2.2.1
      obtain ⟨Αo, hwOld⟩ := hinv.wellFormed.wellFormed_read_hctx hread
      refine ⟨fun hw => hw.subtype (hHL := fun _ h => nomatch h) hinv.wellFormed.declsWf (hsub hw), ?_, ?_, fun h => h,
        Value.HardCovered.of_head id fun _ _ h => by simp [Value.childAt] at h, ?_, hsub, ?_⟩
      · intro Α inside hf
        cases hf with
        | ifThenElse hv => cases hv
        | resBorrow hv hb =>
            cases hv
            apply Forgettable.resBorrow rfl
            simpa only [BC.LftCtx.endLft, if_pos hdΞ, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_none] using bcForgettable_normalize_borrow hle hb
        | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
        | cyclicMutLoan hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv
        | fakeMutLoan hv
        | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | activatedResLoan hv
        | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv
        | fnPtr hv | variants hv => cases hv
      · intro he
        simp only [Value.Endable] at he ⊢
        exact ⟨he.1, fun _ => he.2 hd⟩
      · intro hf
        exact (frozenOpt_not_dead hf.2.2.2.1 hd).elim
      · cases res_b with
        | false =>
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe hd) (.refl) (.refl)
        | true =>
            simp only [Value.toBC]
            exact .resBorrow (α := some α) (α' := some α) rfl rfl
              (.refl) (.deadLe hd) (.refl) (.refl)
  | cyclicResBorrowKeep hread hmem hlive hwrite =>
      rename_i π ℓ Α_c β₀ β f₀ f p ts
      refine hinv.preserve_simple_write hnosb hread hwrite
        (.cyclicResBorrowKeep hread hmem hlive hwrite)
        (fun hh _ => absurd hlive hh) fun {Γe} hle hfr => ?_
      have hdΞ := dead_of_invalid hmem
      have hd := hle _ hdΞ
      have hsub : ∀ {Α : BC.LftSet},
          (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).WellFormed D Δ Γe Α true →
          Subtype D Δ Γe Α Ω.loanSet
            (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) (.cyclicResBorrow ℓ Α_c β₀ none f₀ f p ts) := by
        intro Α hw
        exact .cyclicResBorrow rfl rfl (.deadLe (.emptyDead rfl)) List.prefix_rfl
          (.refl) hw.2.2.2.2.1
      obtain ⟨Αo, hwOld⟩ := hinv.wellFormed.wellFormed_read_hctx hread
      refine ⟨fun hw => hw.subtype (hHL := fun _ h => nomatch h) hinv.wellFormed.declsWf (hsub hw), ?_, ?_, fun h => h,
        Value.HardCovered.of_head id fun _ _ h => by simp [Value.childAt] at h, ?_, hsub, ?_⟩
      · intro Α inside hf
        cases hf with
        | ifThenElse hv => cases hv
        | cyclicResBorrow hv hb =>
            cases hv
            apply Forgettable.cyclicResBorrow rfl
            simpa only [BC.LftCtx.endLft, if_pos hdΞ, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_none] using bcForgettable_normalize_borrow hle hb
        | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
        | cyclicMutLoan hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv
        | fakeMutLoan hv
        | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv | activatedResLoan hv
        | activatedResBorrow hv | cyclicResLoan hv | box hv | adt hv | bot hv | fnPtr hv
            | variants hv => cases hv
      · intro he
        simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at he ⊢
        obtain ⟨hdβ, hc⟩ := BC.Ty.Endable_mutBorrow.mp he
        exact BC.Ty.Endable_mutBorrow.mpr ⟨fun _ => hdβ hd, hc⟩
      · intro hf
        exact (frozenOpt_not_dead hf.2.1 hd).elim
      · simp only [Value.toBC]
        exact .mutBorrow rfl rfl
          (.deadLe hd) (.refl) (.refl)
  | deadMutBorrow hread hmem hwrite =>
      rename_i π α τ_p_0 τ_p τ_c_0 τ_c inner
      refine hinv.preserve_simple_write hnosb hread hwrite
        (.deadMutBorrow hread hmem hwrite)
        (fun _ h => (h.elim rfl).elim) fun {Γe} hle hfr => ?_
      have hdead : BC.LftDead Γe α := by
        cases α with
        | none => exact .emptyDead rfl
        | some a => exact hle _ (.dead rfl fun h => hmem (BC.LftValid_some.mpr h))
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner).WellFormed
              D Δ Γe Α true →
            (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c inner).WellFormed
              D Δ Γe Α true := by
        intro Α holdWf
        cases inner with
        | none => exact ⟨holdWf.1, (.emptyDead rfl), holdWf.2.2⟩
        | some v =>
            obtain ⟨h₁, _, h₃, h₄, h₅, h₆, h₇, hf, hc, hw⟩ := holdWf
            exact ⟨h₁, (.emptyDead rfl), h₃, h₄, h₅, h₆, h₇, hf,
              .trans hc (.mutBorrow rfl rfl (.refl) (.refl)), hw⟩
      have hnewForget : ∀ {Α : BC.LftSet} {inside : Bool},
          Forgettable D Δ Γe Α inside
              (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner) →
            Forgettable D Δ Γe Α inside
              (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c inner) := by
        intro Α inside hf
        have h := Forgettable.deadMutBorrow_inv hf
        rw [BC.LftCtx.kill_eq_of_dead hdead] at h
        exact .deadMutBorrow rfl (by rwa [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)])
      have hnewEnd :
          (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner).Endable
            D Δ Γe →
          (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c inner).Endable
            D Δ Γe := by
        /- As for `cyclicMutBorrowKeep`: dropping the (pending) lifetime to `∅`
           makes the give-back check unconditional, and it is available because
           the old lifetime was pending. -/
        intro holdEnd
        simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at holdEnd ⊢
        obtain ⟨hdβ, hc⟩ := BC.Ty.Endable_mutBorrow.mp holdEnd
        exact BC.Ty.Endable_mutBorrow.mpr ⟨fun _ => hdβ hdead, hc⟩
      have hsub : ∀ {Α : BC.LftSet},
          (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner).WellFormed
              D Δ Γe Α true →
            Subtype D Δ Γe Α Ω.loanSet
              (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner)
              (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c inner) :=
        fun hw => .deadMutBorrow rfl rfl (.deadLe (.emptyDead rfl))
          (.refl) (.refl)
      have hnewFrozen :
          (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner).Frozen
              Γe →
            (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c inner).Frozen
              Γe := by
        intro hfrozen
        cases inner with
        | none => exact (frozenOpt_not_dead hfrozen.1 hdead).elim
        | some _ => exact (frozenOpt_not_dead hfrozen.1 hdead).elim
      obtain ⟨Αo, hwOld⟩ := hinv.wellFormed.wellFormed_read_hctx hread
      have hback :
          BC.Subtype D Δ.toBC Γe ∅
            (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c inner).toBC
            (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner).toBC := by
        simpa only [Value.toBC] using
          BC.SubtypeM.mutBorrow rfl rfl (.deadLe hdead)
            (.reflOld rfl) (.reflOld rfl)
      exact ⟨hnewWf, hnewForget, hnewEnd,
        (fun h => by
          cases inner with
          | none => trivial
          | some v => exact h),
        Value.HardCovered.of_head id (fun e c h => by
          cases inner with
          | none => simp [Value.childAt] at h
          | some v =>
              cases e with
              | bot => simpa only [Value.childAt] using h
              | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
          (fun e h => by
            cases inner with
            | none => exact h
            | some v =>
                cases e with
                | bot => simp [Value.forgetSourceAt] at h
                | var | deref | loan | cycle | field | ifThenElse => rfl),
        hnewFrozen, hsub, hback⟩
  | deadShrBorrow hread hmem hwrite =>
      rename_i π α τ₀ τ inner
      refine hinv.preserve_simple_write hnosb hread hwrite
        (.deadShrBorrow hread hmem hwrite)
        (fun _ h => (h.elim rfl).elim) fun {Γe} hle hfr => ?_
      have hdead : BC.LftDead Γe α := by
        cases α with
        | none => exact .emptyDead rfl
        | some a => exact hle _ (.dead rfl fun h => hmem (BC.LftValid_some.mpr h))
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.deadShrBorrow α τ₀ τ inner).WellFormed
              D Δ Γe Α true →
            (Value.deadShrBorrow none τ₀ τ inner).WellFormed
              D Δ Γe Α true := by
        intro Α holdWf
        cases inner with
        | none => exact ⟨(.emptyDead rfl), holdWf.2⟩
        | some v =>
            obtain ⟨_, h₂, h₃, h₄, hf, hc, hw⟩ := holdWf
            exact ⟨(.emptyDead rfl), h₂, h₃, h₄, hf, .trans hc (.shrBorrow rfl rfl (.refl)), hw⟩
      have hnewForget : ∀ {Α : BC.LftSet} {inside : Bool},
          Forgettable D Δ Γe Α inside
              (.deadShrBorrow α τ₀ τ inner) →
            Forgettable D Δ Γe Α inside
              (.deadShrBorrow none τ₀ τ inner) :=
        fun _ => .deadShrBorrow rfl
      have hnewEnd :
          (Value.deadShrBorrow α τ₀ τ inner).Endable
            D Δ Γe →
          (Value.deadShrBorrow none τ₀ τ inner).Endable
            D Δ Γe := by
        intro _
        simp only [Value.Endable]
      have hsub : ∀ {Α : BC.LftSet},
          (Value.deadShrBorrow α τ₀ τ inner).WellFormed
              D Δ Γe Α true →
            Subtype D Δ Γe Α Ω.loanSet
              (.deadShrBorrow α τ₀ τ inner)
              (.deadShrBorrow none τ₀ τ inner) :=
        fun _ => .deadShrBorrow rfl rfl (.deadLe (.emptyDead rfl))
          (.refl)
      have hnewFrozen :
          (Value.deadShrBorrow α τ₀ τ inner).Frozen
              Γe →
            (Value.deadShrBorrow none τ₀ τ inner).Frozen
              Γe := by
        intro hfrozen
        cases inner with
        | none => exact (frozenOpt_not_dead hfrozen.1 hdead).elim
        | some _ => exact (frozenOpt_not_dead hfrozen.1 hdead).elim
      have hback :
          BC.Subtype D Δ.toBC Γe ∅
            (Value.deadShrBorrow none τ₀ τ inner).toBC
            (Value.deadShrBorrow α τ₀ τ inner).toBC := by
        simpa only [Value.toBC] using
          BC.SubtypeM.shrBorrow rfl rfl (.deadLe hdead) (.reflOld rfl)
      exact ⟨hnewWf, hnewForget, hnewEnd,
        (fun h => by
          cases inner with
          | none => trivial
          | some v => exact h),
        Value.HardCovered.of_head id (fun e c h => by
          cases inner with
          | none => simp [Value.childAt] at h
          | some v =>
              cases e with
              | bot => simpa only [Value.childAt] using h
              | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
          (fun e h => by
            cases inner with
            | none => exact h
            | some v =>
                cases e with
                | bot => simp [Value.forgetSourceAt] at h
                | var | deref | loan | cycle | field | ifThenElse => rfl),
        hnewFrozen, hsub, hback⟩
  | shrBorrowKeep hread hmem hdead hlive hwrite =>
      rename_i π ℓ α₀ τ₀ α τ
      refine hinv.preserve_simple_write hnosb hread hwrite
        (.shrBorrowKeep hread hmem hdead hlive hwrite)
        (fun _ h => (h.elim rfl).elim) fun {Γe} hle hfr => ?_
      have hdead := hle _ hdead
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.shrBorrow ℓ α₀ τ₀ α τ).WellFormed
              D Δ Γe Α true →
            (Value.shrBorrow ℓ α₀ τ₀ none τ).WellFormed
              D Δ Γe Α true :=
        fun holdWf => ⟨.deadLe (.emptyDead rfl), holdWf.2⟩
      have hnewForget : ∀ {Α : BC.LftSet} {inside : Bool},
          Forgettable D Δ Γe Α inside
              (.shrBorrow ℓ α₀ τ₀ α τ) →
            Forgettable D Δ Γe Α inside
              (.shrBorrow ℓ α₀ τ₀ none τ) :=
        fun _ => .shrBorrow rfl
      have hnewEnd :
          (Value.shrBorrow ℓ α₀ τ₀ α τ).Endable
            D Δ Γe →
          (Value.shrBorrow ℓ α₀ τ₀ none τ).Endable
            D Δ Γe := by
        intro _
        simp [Value.Endable]
      have hsub : ∀ {Α : BC.LftSet},
          (Value.shrBorrow ℓ α₀ τ₀ α τ).WellFormed
              D Δ Γe Α true →
            Subtype D Δ Γe Α Ω.loanSet
              (.shrBorrow ℓ α₀ τ₀ α τ)
              (.shrBorrow ℓ α₀ τ₀ none τ) :=
        fun _ => .shrBorrow rfl rfl (.deadLe (.emptyDead rfl)) (.refl)
      have hback :
          BC.Subtype D Δ.toBC Γe ∅
            (Value.shrBorrow ℓ α₀ τ₀ none τ).toBC
            (Value.shrBorrow ℓ α₀ τ₀ α τ).toBC := by
        simpa only [Value.toBC] using
          BC.SubtypeM.shrBorrow rfl rfl (.deadLe hdead) (.refl)
      have hnewFrozen :
          (Value.shrBorrow ℓ α₀ τ₀ α τ).Frozen
              Γe →
            (Value.shrBorrow ℓ α₀ τ₀ none τ).Frozen
              Γe := by
        intro hfrozen
        simp only [Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead
          hfrozen.2.2.1 hdead).elim
      exact ⟨hnewWf, hnewForget, hnewEnd, (fun h => h),
        Value.HardCovered.of_head id fun _ _ h => by simp [Value.childAt] at h, hnewFrozen, hsub, hback⟩
  | shrLoan hread hmem hdead hwrite =>
      rename_i π vis ℓ α inner
      refine hinv.preserve_simple_write hnosb hread hwrite
        (.shrLoan hread hmem hdead hwrite)
        (fun _ h => (h.elim rfl).elim) fun {Γe} hle hfr => ?_
      /- A hidden lifetime of the payload is live in `Ξ`, where `α` is dead: the dropped `α`
         is not one of them. -/
      have hnotHid : ∀ η ∈ inner.hidden, some η ≠ α := fun η hη he =>
        (he ▸ hdead).not_live (hread.hiddenLive_hctx _ η hη)
      have hdead := hle _ hdead
      /- The payload moves from `insert α Α` to `insert none Α`; the extra
         lifetime `α` is dead, which is exactly what
         `Value.WellFormed.change_alpha` asks of it. -/
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.shrLoan vis ℓ α inner).WellFormed
              D Δ Γe Α true →
            (Value.shrLoan vis ℓ none inner).WellFormed
              D Δ Γe Α true := by
        intro Α holdWf
        refine ⟨fun _ => Or.inl ⟨rfl, (BC.LftDead.emptyDead rfl)⟩, ?_⟩
        have hpayload := holdWf.2
        cases vis with
        | false => simpa using hpayload
        | true =>
            refine hpayload.change_alpha_of_hidden ?_ ?_
            · intro β hβ
              rcases Finset.mem_insert.mp hβ with rfl | hβ
              · exact Or.inl (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hdead)
              · exact Or.inr ⟨β, Finset.mem_insert_of_mem hβ,
                  BC.LftLe.reflOld rfl⟩
            · intro η hη hm _
              rcases Finset.mem_insert.mp hm with he | hm
              · exact absurd (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using he) (hnotHid η hη)
              · exact Finset.mem_insert_of_mem hm
      have hnewForget : ∀ {Α : BC.LftSet} {inside : Bool},
          Forgettable D Δ Γe Α inside
              (.shrLoan vis ℓ α inner) →
            Forgettable D Δ Γe Α inside
              (.shrLoan vis ℓ none inner) :=
        fun hf => by
          refine .shrLoan rfl (fun _ => Or.inr (Or.inl (BC.LftDead.emptyDead rfl))) ?_
          obtain ⟨-, hinner⟩ := Forgettable.shrLoan_inv hf
          cases vis with
          | false => simpa only [Bool.false_eq_true, if_false] using hinner
          | true =>
              simp only [if_true] at hinner ⊢
              refine hinner.change_alpha_of_hidden ?_ ?_
              · intro β hβ
                rcases Finset.mem_insert.mp hβ with rfl | hβ
                · exact Or.inr (Or.inl (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hdead))
                · exact Or.inr (Or.inr ⟨β, Finset.mem_insert_of_mem hβ, BC.LftLe.refl⟩)
              · intro η hη hm _
                rcases Finset.mem_insert.mp hm with he | hm
                · exact absurd (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using he)
                    (hnotHid η hη)
                · exact Or.inr (Finset.mem_insert_of_mem hm)
      have hnewEnd :
          (Value.shrLoan vis ℓ α inner).Endable
            D Δ Γe →
          (Value.shrLoan vis ℓ none inner).Endable
            D Δ Γe := by
        intro holdEnd
        simpa only [Value.Endable] using holdEnd
      have hsub : ∀ {Α : BC.LftSet},
          (Value.shrLoan vis ℓ α inner).WellFormed
              D Δ Γe Α true →
            Subtype D Δ Γe Α Ω.loanSet
              (.shrLoan vis ℓ α inner) (.shrLoan vis ℓ none inner) :=
        fun _ =>
          .shrLoan rfl rfl (.deadLe hdead)
            (fun _ => Or.inl (BC.LftDead.emptyDead rfl)) (.refl rfl)
      have hback :
          BC.Subtype D Δ.toBC Γe ∅
            (Value.shrLoan vis ℓ none inner).toBC
            (Value.shrLoan vis ℓ α inner).toBC := by
        -- `Value.toBC` does not reduce at a shared loan until `vis` is literal.
        cases vis with
        | false =>
            simp only [Value.toBC]
            exact .refl
        | true =>
            simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_none] using
              BC.SubtypeM.shrLoan rfl rfl (.deadLe (.emptyDead rfl)) (.refl)
      have hnewFrozen :
          (Value.shrLoan vis ℓ α inner).Frozen Γe →
            (Value.shrLoan vis ℓ none inner).Frozen
              Γe := by
        intro hfrozen
        simp only [Value.Frozen] at hfrozen ⊢
        rcases hfrozen.1 with hvis | hα
        · exact ⟨Or.inl hvis, hfrozen.2⟩
        · exact (frozenOpt_not_dead hα hdead).elim
      exact ⟨hnewWf, hnewForget, hnewEnd, (fun h => h),
        Value.HardCovered.of_head id fun e _ h => by
          cases e with
          | loan => exact h
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h, hnewFrozen, hsub, hback⟩
  | mutBorrowKeep hread hmem hdead hlive hwrite =>
      rename_i π ℓ α₀ α τ_p_0 τ_p current
      refine hinv.preserve_simple_write hnosb hread hwrite
        (.mutBorrowKeep hread hmem hdead hlive hwrite)
        (fun hh _ => absurd hlive hh) fun {Γe} hle hfr => ?_
      have hdead := hle _ hdead
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).WellFormed
              D Δ Γe Α true →
            (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p current).WellFormed
              D Δ Γe Α true :=
        fun holdWf => ⟨.deadLe (.emptyDead rfl), holdWf.2⟩
      /- `Forgettable-MutableBorrow` states the give-back check in `Γ ∖ β`;
         killing the already-dead `α` is a no-op in the `Ctx.Le` order
         (`Ctx.Le.kill_dead`), so the check transfers to `Γ ∖ ∅ = Γ`. -/
      have hnewForget : ∀ {Α : BC.LftSet} {inside : Bool},
          Forgettable D Δ Γe Α inside
              (.mutBorrow ℓ α₀ α τ_p_0 τ_p current) →
            Forgettable D Δ Γe Α inside
              (.mutBorrow ℓ α₀ none τ_p_0 τ_p current) := by
        intro Α inside hf
        obtain ⟨hsub_cf, hinner_cf⟩ :=
          Forgettable.mutBorrow_inv hf
        exact .mutBorrow rfl
          (hsub_cf.mono (BC.Ctx.Le.kill_dead hdead)) hinner_cf
      have hnewEnd :
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).Endable
            D Δ Γe →
          (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p current).Endable
            D Δ Γe := by
        intro holdEnd
        simp only [Value.Endable] at holdEnd ⊢
        exact ⟨fun _ => holdEnd.1 hdead, holdEnd.2⟩
      have hsub : ∀ {Α : BC.LftSet},
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).WellFormed
              D Δ Γe Α true →
            Subtype D Δ Γe Α Ω.loanSet
              (.mutBorrow ℓ α₀ α τ_p_0 τ_p current)
              (.mutBorrow ℓ α₀ none τ_p_0 τ_p current) :=
        fun hw => .mutBorrow rfl rfl (.deadLe (.emptyDead rfl))
          (.refl) (.refl rfl)
      obtain ⟨Αo, hwOld⟩ := hinv.wellFormed.wellFormed_read_hctx hread
      have hback :
          BC.Subtype D Δ.toBC Γe ∅
            (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p current).toBC
            (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).toBC := by
        simpa only [Value.toBC] using
          BC.SubtypeM.mutBorrow rfl rfl (.deadLe hdead)
            (.refl) (.refl)
      have hnewFrozen :
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).Frozen
              Γe →
            (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p current).Frozen
              Γe := by
        intro hfrozen
        simp only [Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead hfrozen.2.1 hdead).elim
      exact ⟨hnewWf, hnewForget, hnewEnd, (fun h => h),
        Value.HardCovered.of_head id fun e _ h => by
          cases e with
          | deref => exact h
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h, hnewFrozen, hsub, hback⟩
  | cyclicMutBorrowKeep hread hmem hwrite =>
      rename_i π ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current
      refine hinv.preserve_simple_write hnosb hread hwrite
        (.cyclicMutBorrowKeep hread hmem hwrite)
        (fun _ h => (h.elim rfl).elim) fun {Γe} hle hfr => ?_
      have hdead : BC.LftDead Γe β := by
        cases β with
        | none => exact .emptyDead rfl
        | some b => exact hle _ (.dead rfl fun h => hmem (BC.LftValid_some.mpr h))
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current).WellFormed
              D Δ Γe Α true →
            (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c current).WellFormed
              D Δ Γe Α true :=
        fun holdWf => ⟨holdWf.1, (.emptyDead rfl), holdWf.2.2⟩
      have hnewForget : ∀ {Α : BC.LftSet} {inside : Bool},
          Forgettable D Δ Γe Α inside
              (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current) →
            Forgettable D Δ Γe Α inside
              (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c current) := by
        intro Α inside hf
        obtain ⟨hsub_cf, hbc_cf⟩ := Forgettable.cyclicMutBorrow_inv hf
        exact .cyclicMutBorrow rfl hsub_cf hbc_cf.change_alpha_inside
      have hnewEnd :
          (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current).Endable
            D Δ Γe →
          (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c current).Endable
            D Δ Γe := by
        intro holdEnd
        simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at holdEnd ⊢
        obtain ⟨hdβ, hc⟩ := BC.Ty.Endable_mutBorrow.mp holdEnd
        exact BC.Ty.Endable_mutBorrow.mpr ⟨fun _ => hdβ hdead, hc⟩
      have hsub : ∀ {Α : BC.LftSet},
          (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current).WellFormed
              D Δ Γe Α true →
            Subtype D Δ Γe Α Ω.loanSet
              (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current)
              (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c current) :=
        fun hw => .cyclicMutBorrow rfl rfl (.deadLe (.emptyDead rfl))
          (.refl) (.refl)
      obtain ⟨Αo, hwOld⟩ := hinv.wellFormed.wellFormed_read_hctx hread
      have hback :
          BC.Subtype D Δ.toBC Γe ∅
            (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c current).toBC
            (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current).toBC := by
        simpa only [Value.toBC] using
          BC.SubtypeM.mutBorrow rfl rfl (.deadLe hdead)
            (.refl) (.refl)
      have hnewFrozen :
          (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current).Frozen
              Γe →
            (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c current).Frozen
              Γe := by
        intro hfrozen
        simp only [Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead hfrozen.1 hdead).elim
      exact ⟨hnewWf, hnewForget, hnewEnd, (fun h => h),
        Value.HardCovered.of_head id fun e _ h => by
          cases e with
          | cycle => exact h
          | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at h, hnewFrozen, hsub, hback⟩
  | pinnedMutBorrowReset hread hnotLive hwrite =>
      rename_i π ℓ α₀ β τ_p_0 τ_p τ_c current
      refine hinv.preserve_simple_write hnosb hread hwrite
        (.pinnedMutBorrowReset hread hnotLive hwrite)
        (fun hh _ => (hh trivial).elim) fun {Γe} hle hfr => ?_
      have hdead : BC.LftDead Γe β := by
        cases β with
        | none => exact .emptyDead rfl
        | some b => exact hle _ (.dead rfl fun h => hnotLive (BC.LftValid_some.mpr h))
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c current).WellFormed
              D Δ Γe Α true →
            (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p τ_c current).WellFormed
              D Δ Γe Α true :=
        fun holdWf => ⟨holdWf.1, holdWf.2.1, holdWf.2.2.1, holdWf.2.2.2.1, holdWf.2.2.2.2.1,
          holdWf.2.2.2.2.2.1, .emptyDead rfl⟩
      have hnewForget : ∀ {Α : BC.LftSet} {inside : Bool},
          Forgettable D Δ Γe Α inside
              (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c current) →
            Forgettable D Δ Γe Α inside
              (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p τ_c current) := by
        intro Α inside hf
        obtain ⟨hsub_cf, hbc_cf⟩ := Forgettable.pinnedMutBorrow_inv hf
        exact .pinnedMutBorrow rfl (hsub_cf.mono (BC.Ctx.Le.kill_dead hdead))
          hbc_cf.change_alpha_inside
      have hnewEnd :
          (Value.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c current).Endable
            D Δ Γe →
          (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p τ_c current).Endable
            D Δ Γe := by
        intro holdEnd
        simp only [Value.Endable, BC.LftVar.monadLift_eq_ofOpt] at holdEnd ⊢
        obtain ⟨hdβ, hc⟩ := BC.Ty.Endable_mutBorrow.mp holdEnd
        exact BC.Ty.Endable_mutBorrow.mpr ⟨fun _ => hdβ hdead, hc⟩
      have hsub : ∀ {Α : BC.LftSet},
          (Value.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c current).WellFormed
              D Δ Γe Α true →
            Subtype D Δ Γe Α Ω.loanSet
              (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c current)
              (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p τ_c current) :=
        fun _ => .pinnedMutBorrow rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl) (.reflOld rfl)
      have hback :
          BC.Subtype D Δ.toBC Γe ∅
            (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p τ_c current).toBC
            (Value.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c current).toBC := by
        simpa only [Value.toBC] using
          BC.SubtypeM.mutBorrow rfl rfl (.deadLe hdead)
            (.reflOld rfl) (.reflOld rfl)
      exact ⟨hnewWf, hnewForget, hnewEnd, (fun h => h),
        Value.HardCovered.of_head id fun e _ h => by
          cases e with
          | deref => exact h
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h,
        (fun h => h), hsub, hback⟩
  | fakeMutLoan hread hmem hdead hwrite =>
      rename_i π α inner
      refine hinv.preserve_simple_write hnosb hread hwrite
        (.fakeMutLoan hread hmem hdead hwrite)
        (fun _ h => (h.elim rfl).elim) fun {Γe} hle hfr => ?_
      have hdead := hle _ hdead
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.fakeMutLoan α inner).WellFormed
              D Δ Γe Α true →
            (Value.fakeMutLoan none inner).WellFormed
              D Δ Γe Α true :=
        fun holdWf => holdWf
      have hnewForget : ∀ {Α : BC.LftSet} {inside : Bool},
          Forgettable D Δ Γe Α inside
              (.fakeMutLoan α inner) →
            Forgettable D Δ Γe Α inside
              (.fakeMutLoan none inner) :=
        fun hf =>
          .fakeMutLoan rfl (Or.inr (BC.LftDead.emptyDead rfl))
            (Forgettable.fakeMutLoan_inv hf).2
      have hnewEnd :
          (Value.fakeMutLoan α inner).Endable
            D Δ Γe →
          (Value.fakeMutLoan none inner).Endable
            D Δ Γe := by
        intro holdEnd
        simpa only [Value.Endable] using holdEnd
      have hsub : ∀ {Α : BC.LftSet},
          (Value.fakeMutLoan α inner).WellFormed
              D Δ Γe Α true →
            Subtype D Δ Γe Α Ω.loanSet
              (.fakeMutLoan α inner) (.fakeMutLoan none inner) :=
        fun _ => .fakeMutLoan rfl rfl (.deadLe hdead) (.refl rfl)
      have hback :
          BC.Subtype D Δ.toBC Γe ∅
            (Value.fakeMutLoan none inner).toBC
            (Value.fakeMutLoan α inner).toBC := by
        simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_none] using
          BC.SubtypeM.mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.refl)
      have hnewFrozen :
          (Value.fakeMutLoan α inner).Frozen Γe →
            (Value.fakeMutLoan none inner).Frozen
              Γe := by
        intro hfrozen
        simp only [Value.Frozen] at hfrozen
        exact (frozenOpt_not_dead hfrozen.1 hdead).elim
      exact ⟨hnewWf, hnewForget, hnewEnd, (fun h => h),
        Value.HardCovered.of_head id fun e _ h => by
          cases e with
          | loan => exact h
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h, hnewFrozen, hsub, hback⟩
  | cyclicMutLoan hread hmem hdead hwrite =>
      rename_i π vis ℓ Α_c α τ_f τs
      refine hinv.preserve_simple_write hnosb hread hwrite
        (.cyclicMutLoan hread hmem hdead hwrite)
        (fun _ h => (h.elim rfl).elim) fun {Γe} hle hfr => ?_
      have hdead := hle _ hdead
      have hnewWf : ∀ {Α : BC.LftSet},
          (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).WellFormed
              D Δ Γe Α true →
            (Value.cyclicMutLoan vis ℓ Α_c none τ_f τs).WellFormed
              D Δ Γe Α true :=
        fun holdWf =>
          ⟨fun _ => (.emptyDead rfl), holdWf.2.1, holdWf.2.2.1, holdWf.2.2.2⟩
      have hnewForget : ∀ {Α : BC.LftSet} {inside : Bool},
          Forgettable D Δ Γe Α inside
              (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
            Forgettable D Δ Γe Α inside
              (.cyclicMutLoan vis ℓ Α_c none τ_f τs) :=
        fun hf =>
          .cyclicMutLoan rfl
            (.mutLoan rfl
              (bcForgettable_mutLoan_inv (Forgettable.cyclicMutLoan_inv hf))
              (Or.inr (BC.LftDead.emptyDead rfl)))
      have hnewEnd :
          (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).Endable
            D Δ Γe →
          (Value.cyclicMutLoan vis ℓ Α_c none τ_f τs).Endable
            D Δ Γe := by
        intro holdEnd
        simpa only [Value.Endable] using holdEnd
      have hsub : ∀ {Α : BC.LftSet},
          (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).WellFormed
              D Δ Γe Α true →
            Subtype D Δ Γe Α Ω.loanSet
              (.cyclicMutLoan vis ℓ Α_c α τ_f τs)
              (.cyclicMutLoan vis ℓ Α_c none τ_f τs) :=
        fun holdWf => .cyclicMutLoan rfl rfl (.deadLe hdead)
          (List.prefix_refl τs) holdWf.2.2.1 (fun _ => (.emptyDead rfl))
      have hback :
          BC.Subtype D Δ.toBC Γe ∅
            (Value.cyclicMutLoan vis ℓ Α_c none τ_f τs).toBC
            (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).toBC := by
        cases vis with
        | false =>
            simp only [Value.toBC]
            exact .refl
        | true =>
            simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_none] using
              BC.SubtypeM.mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.refl)
      have hnewFrozen :
          (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).Frozen
              Γe →
            (Value.cyclicMutLoan vis ℓ Α_c none τ_f τs).Frozen
              Γe := by
        intro hfrozen
        -- `Value.Frozen` of a cyclic mutable loan is `False`.
        simp only [Value.Frozen] at hfrozen
      exact ⟨hnewWf, hnewForget, hnewEnd, (fun _ => by simp only [Value.NoHardPendingIn, BC.LftValid, true_or]),
        Value.HardCovered.of_head
          (fun _ => by simp only [Value.HardHeadLive])
          fun _ _ h => by simp [Value.childAt] at h, hnewFrozen, hsub, hback⟩

theorem SimpleReorgEnd.preserve {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hsteps : SimpleReorgEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω')
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω)) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω') := by
  induction hsteps with
  | refl =>
      exact ⟨hinv, hnosb⟩
  | tail hprefix hlast ih =>
      obtain ⟨hinv₁, hnosb₁⟩ := ih
      simp only [id (ReorgEnd.hctx_eq
        (SimpleReorgEnd.toReorgEnd (D := D) (Δ := Δ) hprefix)).symm] at hlast
      exact hinv₁.preserve_simple hnosb₁ hlast

end BorrowCheck.LLBCA

end
