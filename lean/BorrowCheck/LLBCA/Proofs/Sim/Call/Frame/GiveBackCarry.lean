module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksLower

/-!
# The kill-step carry across the moving steps of the cleanup run

The moving `ReorgEnd` steps (the give-backs, the cyclic conversions, the reserved activations and
returns) may write into the frames of the callers. Each write lowers the BC view of the written
node, so the carried kill-steps survive it everywhere but at the mutable borrows of the moved
content, below the written path (`Env.CallerKillSteps.write_le_below`). Those are re-typed from the
state reached by the step (`Env.CallerKillStepsBelowP.of_state`): a mutable borrow at a position BC
does not see lies in a forgettable context, which gives its kill-step, unless it lies below a typed
container or a var payload (`Env.killStep_or_container`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

theorem Value.NoMutBorrow.of_childless {v : Value} (hleaf : ∀ e, v.childAt e = none)
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, v ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) : v.NoMutBorrow :=
  .of_children hnmb fun e c hc => by rw [hleaf e] at hc; cases hc

/-! ### The BC views of the moving writes -/

section Views

variable {K : BC.LftCtx}

theorem Value.giveBack_mutLoan_le {vis_l : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {α'_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_f : Value}
    (hto : v_f.toBC = latestFuture τ_f τs) (hsplit : α'_l = some α_l ∨ α'_l = none)
    (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC K Α (if vis_l then Value.fakeMutLoan α'_l v_f else v_f).toBC
      (Value.mutLoan vis_l ℓ α₀ α_l τ_f τs).toBC := by
  cases vis_l with
  | false => exact .reflOld (by simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto])
  | true =>
      simp only [↓reduceIte, Value.toBC, hto]
      rcases hsplit with rfl | rfl
      · exact .mutLoan (α := some α_l) (β := some α_l) rfl rfl (.reflOld rfl) (.reflOld rfl)
      · exact .mutLoan (α := none) (β := some α_l) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

theorem Value.giveBack_cyclicMutLoan_le {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_f : Value}
    (hto : v_f.toBC = latestFuture τ_f τs) (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC K Α (if vis_l then Value.fakeMutLoan α_l v_f else v_f).toBC
      (Value.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs).toBC := by
  cases vis_l with
  | false => exact .reflOld (by simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto])
  | true => exact .reflOld (by simp only [↓reduceIte, Value.toBC, hto])

theorem Value.giveBack_virtualMutLoan_le {α₀ α : Lifetime} {α' : Option Lifetime}
    {v v_f : Value} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hto : v_f.toBC = latestFuture τ_f τs) (hsplit : α' = some α ∨ α' = none) (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC K Α (Value.fakeMutLoan α' v_f).toBC
      (Value.virtualMutLoan α₀ α v τ_f τs).toBC := by
  simp only [Value.toBC, hto]
  rcases hsplit with rfl | rfl
  · exact .mutLoan (α := some α) (β := some α) rfl rfl (.reflOld rfl) (.reflOld rfl)
  · exact .mutLoan (α := none) (β := some α) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

theorem Value.cyclicMutLoan_le_mutLoan {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α₀ α_l : Lifetime} {α'_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hsplit : α'_l = some α_l ∨ α'_l = none) (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC K Α (Value.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs).toBC
      (Value.mutLoan vis_l ℓ α₀ α_l τ_f τs).toBC := by
  cases vis_l with
  | false => exact .reflOld (by simp only [Value.toBC])
  | true =>
      simp only [Value.toBC]
      rcases hsplit with rfl | rfl
      · exact .mutLoan (α := some α_l) (β := some α_l) rfl rfl (.reflOld rfl) (.reflOld rfl)
      · exact .mutLoan (α := none) (β := some α_l) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

/-- The loan side of ReorgEnd-ReservedBorrow-Activate: same BC view, no mutable borrow. -/
theorem Value.resActivate_loan {res_l vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α_l β_l : Option Lifetime} {τ_p_l τ_f_l : BC.Ty} {τ_s_l : List BC.Ty} {v_c : Value} :
    (if res_l then
        Value.activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)).toBC =
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC ∧
    (if res_l then
        Value.activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)).NoMutBorrow := by
  have hnoML : ∀ v : Value, v = (if vis && β_l.isNone then
      .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l) → v.NoMutBorrow := by
    intro v hv
    subst hv
    split
    · exact Value.NoMutBorrow.mutLoan.fakeMutLoan
    · exact Value.NoMutBorrow.mutLoan
  refine ⟨?_, ?_⟩
  · cases res_l <;> cases vis <;> cases β_l <;> simp [Value.toBC]
  · cases res_l
    · exact hnoML _ (by simp)
    · exact (hnoML _ rfl).activatedResLoan

/-- The borrow side of ReorgEnd-ReservedBorrow-Activate: same BC view. -/
theorem Value.resActivate_borrow {res_b : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_b : Option Lifetime} {τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_b : List BC.Ty} {v_p : Value}
    (hto : v_p.toBC = latestFuture τ_p_b τ_s_b) :
    (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
      else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p).toBC =
      (Value.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b).toBC := by
  cases res_b <;> simp [Value.toBC, hto]

/-- The inner write of ReorgEnd-ReservedBorrow-Cyclic: same BC view. -/
theorem Value.resCyclic_borrow {res_b : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α₀ α_b β₀ : Lifetime} {β_b : Option Lifetime} {τ_p_b τ_f_b_0 τ_f_b : BC.Ty}
    {τ_s_b : List BC.Ty} :
    (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
      else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b).toBC =
      (Value.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b).toBC := by
  cases res_b <;> simp [Value.toBC]

/-- The loan side of ReorgEnd-ReservedBorrow-Cyclic: its BC view lowers with the content's. -/
theorem Value.resCyclic_loan_le {res_l vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α₀ β₀ : Lifetime} {α_l β_l : Option Lifetime} {τ_p_l τ_f_l : BC.Ty}
    {τ_s_l : List BC.Ty} {v_c v'_c : Value}
    (hle : ∀ Α, BC.Subtype D Δ.toBC K Α v'_c.toBC v_c.toBC) (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC K Α (if res_l then
        Value.activatedResLoan α_l τ_p_l v'_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (if vis && β_l.isNone then
            .fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l
              τ_s_l v'_c)
          else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
      else (if vis && β_l.isNone then
            .fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l
              τ_s_l v'_c)
          else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)).toBC
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC := by
  cases res_l with
  | true =>
      simp only [↓reduceIte, Value.toBC]
      exact .resLoan rfl rfl (.reflOld rfl) (.reflOld rfl) (.reflOld rfl) (hle _) (.reflOld rfl)
  | false => exact .reflOld (by cases vis <;> cases β_l <;> simp [Value.toBC])

theorem Value.cyclicResLoan_mutLoan {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} :
    (Value.mutLoan vis ℓ β₀ β τ_f τs).toBC = (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).toBC :=
  by cases vis <;> simp [Value.toBC]

theorem Value.cyclicResBorrow_mutBorrow {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
    {β_b : Option Lifetime} {τ_b_0 τ_b τ_p : BC.Ty} {τs' : List BC.Ty} {v_p : Value}
    (hto : v_p.toBC = latestFuture τ_p τs') :
    (Value.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p).toBC =
      (Value.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs').toBC := by
  simp [Value.toBC, hto]

/-- ReorgEnd-CyclicReservedBorrow-MutReturn: the returned content behind a fake loan at a
    lifetime below the cyclic loan's. -/
theorem Value.mutReturn_le {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β_l : Lifetime}
    {β' : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_c v_f : Value}
    (hto : v_f.toBC = latestFuture τ_f τs) (hβ : BC.LftLe K β' (some β_l)) (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC K Α (if vis then Value.fakeMutLoan β' v_f else v_f).toBC
      (Value.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c).toBC := by
  cases vis with
  | false => exact .reflOld (by simp [Value.toBC, hto])
  | true =>
      simp only [↓reduceIte, Value.toBC, hto]
      exact .mutLoan rfl rfl hβ (.reflOld rfl)

end Views

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- A write is, at every depth below the current frame, either outside the frames there, or the
    same write there. -/
theorem EnvWrite.iterate_outFrames {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (k : Nat) :
    Env.outFrames^[k] Ω' = Env.outFrames^[k] Ω ∨
      ∃ π', EnvRead (Env.outFrames^[k] Ω) π' old ∧
        EnvWrite (Env.outFrames^[k] Ω) π' new (Env.outFrames^[k] Ω') := by
  induction k generalizing Ω Ω' π with
  | zero => exact .inr ⟨π, hr, hw⟩
  | succ k ih =>
      simp only [Function.iterate_succ_apply]
      by_cases hc : π.pos < Ω.curFrame.bindings.length
      · left
        cases hw with
        | base _ _ hΩ =>
            subst hΩ
            rw [Env.outFrames_update_of_lt Ω _ _ hc]
      · have hle : Ω.curFrame.bindings.length ≤ π.pos := by omega
        exact ih (hr.outFrames_of_ge hle) (hw.outFrames_of_ge hle)

/-- **The frozen hidden lifetimes across a write adding no initial lifetime and keeping the anchor
    pairs.** -/
theorem Env.FrzCarry.of_write {L : Nat → Finset Lifetime} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hnew : new.initLfts ⊆ old.initLfts)
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.FrzCarry L Ω Ω' := by
  intro k F _ h x v' hm
  have h' : ∀ x v, (BC.Binder.named x, v) ∈ (Env.outFrames^[k + 1] Ω).bindings →
      v.initLfts ⊆ F ∪ Ω.reach F := h
  have hreach := Env.reach_mono_of_anchors (Z := F) subset_rfl ha
  rcases EnvWrite.iterate_outFrames hr hw (k + 1) with heq | ⟨π', hr', hw'⟩
  · rw [heq] at hm
    exact (h' x v' hm).trans (Finset.union_subset_union subset_rfl hreach)
  · generalize Env.outFrames^[k + 1] Ω = E at hr' hw' h'
    generalize Env.outFrames^[k + 1] Ω' = E' at hw' hm
    obtain ⟨hl, hrd⟩ := hr'
    cases hw' with
    | @base v₀ w hl₀ hwr hE =>
    subst hE
    have hv := Option.some.inj (hl₀.symm.trans hl)
    subst hv
    obtain ⟨⟨b₀, u₀⟩, hget⟩ : ∃ p, E.bindings[π'.pos]? = some p := by
      unfold Env.lookup at hl₀
      cases hb : E.bindings[π'.pos]? with
      | none => rw [hb] at hl₀; cases hl₀
      | some p => exact ⟨p, rfl⟩
    have hu₀ : u₀ = v₀ := by
      unfold Env.lookup at hl₀
      rw [hget] at hl₀
      cases hl₀
      rfl
    subst hu₀
    obtain ⟨⟨b, u⟩, hu, hbx, hle⟩ : ∃ p ∈ E.bindings, p.1 = .named x ∧
        v'.initLfts ⊆ p.2.initLfts := by
      rw [Env.bindings_update _ _ _ hget] at hm
      rcases List.mem_or_eq_of_mem_set hm with hm' | he
      · exact ⟨_, hm', rfl, subset_rfl⟩
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨_, List.mem_of_getElem? hget, rfl, Write.initLfts_mono hwr hrd hnew⟩
    change b = .named x at hbx
    subst hbx
    exact hle.trans ((h' x u hu).trans (Finset.union_subset_union subset_rfl hreach))

/-- Proof-only: the number of bindings in the `k` frames above `outFrames^[k] Ω`, by which the
    positions of `outFrames^[k] Ω` are shifted in `Ω`. -/
def Env.outOffset : Nat → Env → Nat
  | 0, _ => 0
  | k + 1, Ω => Ω.curFrame.bindings.length + Env.outOffset k Ω.outFrames

/-- A write keeps the frame offsets. -/
theorem EnvWrite.outOffset_eq {Ω Ω' : Env} {π : Path} {new : Value} (hw : EnvWrite Ω π new Ω')
    (k : Nat) : Env.outOffset k Ω' = Env.outOffset k Ω := by
  induction k generalizing Ω Ω' π with
  | zero => rfl
  | succ k ih =>
      have hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
        cases hw with
        | base _ _ hΩ =>
            subst hΩ
            exact Env.curFrame_bindings_length_update _ _ _
      simp only [Env.outOffset, hlen]
      by_cases hc : π.pos < Ω.curFrame.bindings.length
      · cases hw with
        | base _ _ hΩ =>
            subst hΩ
            rw [Env.outFrames_update_of_lt Ω _ _ hc]
      · exact congrArg _ (ih (hw.outFrames_of_ge (by omega)))

/-- `EnvWrite.iterate_outFrames`, with the position of the write there. -/
theorem EnvWrite.iterate_outFrames_offset {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (k : Nat) :
    Env.outFrames^[k] Ω' = Env.outFrames^[k] Ω ∨
      ∃ π', π'.pos + Env.outOffset k Ω = π.pos ∧ π'.projs = π.projs ∧
        EnvRead (Env.outFrames^[k] Ω) π' old ∧
        EnvWrite (Env.outFrames^[k] Ω) π' new (Env.outFrames^[k] Ω') := by
  induction k generalizing Ω Ω' π with
  | zero => exact .inr ⟨π, rfl, rfl, hr, hw⟩
  | succ k ih =>
      simp only [Function.iterate_succ_apply]
      by_cases hc : π.pos < Ω.curFrame.bindings.length
      · left
        cases hw with
        | base _ _ hΩ =>
            subst hΩ
            rw [Env.outFrames_update_of_lt Ω _ _ hc]
      · have hle : Ω.curFrame.bindings.length ≤ π.pos := by omega
        rcases ih (hr.outFrames_of_ge hle) (hw.outFrames_of_ge hle) with h | ⟨π', hp, hq, h₁, h₂⟩
        · exact .inl h
        · refine .inr ⟨π', ?_, hq, h₁, h₂⟩
          simp only [Env.outOffset] at hp ⊢
          omega

/-- Proof-only: the clauses of `Env.CallerKillSteps` at the mutable borrows read at `π ++ S`. -/
def Env.CallerKillStepsBelow (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (F : Finset Lifetime) (X : List Lifetime) (Ω : Env) (π : Path) : Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω (π ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath (π ++ S) →
    Ω.OutsideCurFrame (π ++ S) → α₀ ∈ F → α₀ ∉ Γ.frozen →
    (α = none ∨ ¬ Ω.InsideFoldedHiding (π ++ S) α₀) →
    ((α = none ∨ Ω.InsideFoldedNotHiding (π ++ S) α₀) → HasType D Δ (Γ.extend X []) ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ ((Γ.extend X []).killOpt (some α₀)) ∅ w τ_p)

/-- **The carried kill-steps across a write whose BC view lowers**, given the clauses at and below
    the written path: above it the contents of the mutable borrows lower
    (`Write.subtype_back_le`), elsewhere nothing changes. -/
theorem Env.CallerKillSteps.write_le_below {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Ω Ω' : Env} (h : Env.CallerKillSteps D Δ Γ F (Γ.extend X []) Ω) {π : Path}
    {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Γ.extend X []) Α new.toBC old.toBC)
    (hin : Env.CallerKillStepsBelow D Δ Γ F X Ω' π) :
    Env.CallerKillSteps D Δ Γ F (Γ.extend X []) Ω' := by
  have hout : ∀ ρ : Path, Ω'.OutsideCurFrame ρ ↔ Ω.OutsideCurFrame ρ := by
    intro ρ
    cases hw with
    | base _ _ hΩ =>
        subst hΩ
        unfold Env.OutsideCurFrame
        rw [Env.curFrame_bindings_length_update]
  intro π_b ℓ a₀ a p₀ p w hx hnv hout' hF hfr hfold
  by_cases hbelow : ∃ S : PathElems, π_b = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    exact hin S ℓ a₀ a p₀ p w hx hnv hout' hF hfr hfold
  have hout₀ : Ω.OutsideCurFrame π_b := (hout _).mp hout'
  have hρ : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) :=
    fun e S hh => hbelow ⟨e :: S, hh⟩
  have hnv₀ : ¬ Ω.VisiblePath π_b := fun hv => hnv ((hw.visiblePath_iff _ hρ).mpr hv)
  have hfold₀ : a = none ∨ ¬ Ω.InsideFoldedHiding π_b a₀ :=
    hfold.imp_right fun hn hi => hn ((hw.insideFoldedHiding_iff _ hρ).mpr hi)
  have hnh : (a = none ∨ Ω'.InsideFoldedNotHiding π_b a₀) →
      a = none ∨ Ω.InsideFoldedNotHiding π_b a₀ :=
    fun hh => hh.imp_right (hw.insideFoldedNotHiding_iff _ hρ).mp
  have hty : ∀ {K : BC.LftCtx} {u u₀ : Value},
      (∀ Α, BC.Subtype D Δ.toBC K Α u.toBC u₀.toBC) →
      HasType D Δ K ∅ u₀ p → HasType D Δ K ∅ u p := by
    intro K u u₀ hle hh
    unfold HasType at hh ⊢
    exact (hle ∅).trans hh
  rcases EnvWrite.read_cases hw hx with ⟨-, hx₀⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
  · exact (h π_b ℓ a₀ a p₀ p w hx₀ hnv₀ hout₀ hF hfr hfold₀).imp (fun hh hα => hh (hnh hα)) id
  · exact absurd ⟨S, hS⟩ hbelow
  · cases S with
    | nil => exact absurd rfl hSne
    | cons e S =>
        obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
        have hread₀ : Read w₀ S old := by
          obtain ⟨πp, πP⟩ := π
          obtain ⟨bp, bP⟩ := π_b
          have hpos : πp = bp := congrArg Path.pos hS
          have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
          subst hpos hprojs
          obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
          obtain rfl := EnvRead.det hm hy
          obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
          simp only [Value.childAt, Option.some.injEq] at hce
          subst hce
          exact hcs
        have hle : ∀ Α, BC.Subtype D Δ.toBC (Γ.extend X []) Α w.toBC w₀.toBC :=
          hw₀.subtype_back_le hread₀ hsub
        obtain ⟨hn₀, hs₀⟩ := h π_b ℓ a₀ a p₀ p w₀ hy hnv₀ hout₀ hF hfr hfold₀
        exact ⟨fun ha => hty hle (hn₀ (hnh ha)), fun ha => hty
          (fun Α => (hle Α).mono (BC.Ctx.Le.kill_self _ _)) (hs₀ ha)⟩

/-- The clauses below a path whose written value has no mutable borrow hold vacuously. -/
theorem Env.CallerKillStepsBelow.of_noMutBorrow {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Ω Ω' : Env} {π : Path} {new : Value} (hw : EnvWrite Ω π new Ω')
    (hno : new.NoMutBorrow) : Env.CallerKillStepsBelow D Δ Γ F X Ω' π := by
  intro S ℓ α₀ α τ_p_0 τ_p w hx
  obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
  obtain rfl := EnvRead.det hv₁ hw.read_written
  exact absurd hrx (hno S ℓ α₀ α τ_p_0 τ_p w)

/-- **A write at every depth below the current frame**: either it leaves the frames there alone,
    or it is the same write there, and the carried kill-steps survive it given its lowering and the
    clauses below the written path in the frames reached (`hin`). -/
theorem Env.CallerKillSteps.iterate_write {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Ω Ω' : Env} {π : Path} {old new : Value} (k : Nat)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Γ.extend X []) Α new.toBC old.toBC)
    (hin : ∀ π', π'.pos + Env.outOffset k Ω = π.pos → π'.projs = π.projs →
      EnvWrite (Env.outFrames^[k] Ω) π' new (Env.outFrames^[k] Ω') →
      Env.CallerKillStepsBelow D Δ Γ F X (Env.outFrames^[k] Ω') π')
    (h : Env.CallerKillSteps D Δ Γ F (Γ.extend X []) (Env.outFrames^[k] Ω)) :
    Env.CallerKillSteps D Δ Γ F (Γ.extend X []) (Env.outFrames^[k] Ω') := by
  rcases EnvWrite.iterate_outFrames_offset hr hw k with heq | ⟨π', hp, hq, hr', hw'⟩
  · rw [heq]
    exact h
  · exact h.write_le_below hr' hw' hsub (hin π' hp hq hw')

/-- **`Env.killStep_or_typedContainer` for any initial lifetime**: a mutable borrow at a position
    BC does not see has its kill-step at its current lifetime, or lies below a typed container (an
    anchored value or one visible up to folded values), or below a var payload. The carried
    kill-steps track initial lifetimes that may be frozen, so the var payloads (frozen) are not
    excluded. -/
theorem Env.killStep_or_container {K : BC.LftCtx} {E : Env} {ad : Bool}
    {Γv : BC.LftCtx} (hD : D.WellFormed) (hwfb : ∀ p ∈ E.bindings, p.2.WellFormed D Δ K ∅ ad)
    (hval : ∀ p ∈ E.bindings, p.2.AllValidLifetimes Γv)
    (hlive : ∀ η ∈ E.hidden, η ∈ K.live) (hanon : Env.AnonDroppable D Δ K E)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead E π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hnv : ¬ E.VisiblePath π) :
    HasType D Δ (K.killOpt α) ∅ w τ_p ∨
      ∃ (π_y : Path) (y : Value) (e : PathElem) (c : Value) (R : PathElems),
        EnvRead E π_y y ∧
        ((y.IsTypedContainer ∧ (y.IsAnchored ∨ E.VisiblePathUpToFolded π_y)) ∨
          ∃ name, y = .var name c) ∧
        y.childAt e = some c ∧ Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ π_y.pos = π.pos ∧
        π.projs = π_y.projs ++ e :: R := by
  obtain ⟨p, P⟩ := π
  obtain ⟨root, hl', hrr⟩ : ∃ root, E.lookup p = some root ∧
      Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨⟨b, root'⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl'
  change root' = root at hroot
  subst hroot
  have hmem : (b, root') ∈ E.bindings := List.mem_of_getElem? hget
  have hwfr : root'.WellFormed D Δ K ∅ ad := hwfb _ hmem
  have hlv : ∀ {Q : PathElems} {c : Value}, Read root' Q c → ∀ η ∈ c.hidden, η ∈ K.live :=
    fun hQ η hη => hlive η (List.mem_flatMap.mpr ⟨(b, root'), hmem, hQ.hidden_subset η hη⟩)
  have hforget : ∀ {Q R : PathElems} {c : Value} {Α : BC.LftSet} {inside : Bool},
      Read root' Q c → Forgettable D Δ K Α inside c →
      Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → P = Q ++ R →
      HasType D Δ (K.killOpt α) ∅ w τ_p ∨
        ∃ (π_y : Path) (y : Value) (e : PathElem) (c : Value) (R : PathElems),
          EnvRead E π_y y ∧
          ((y.IsTypedContainer ∧ (y.IsAnchored ∨ E.VisiblePathUpToFolded π_y)) ∨
            ∃ name, y = .var name c) ∧
          y.childAt e = some c ∧ Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ π_y.pos = p ∧
          P = π_y.projs ++ e :: R := by
    intro Q R c Α inside hQ hf hR hP
    obtain ⟨Α', hwfc⟩ := hwfr.read hQ hD
    rcases Forgettable.killStep_or_blocked hD hf hwfc (hlv hQ) ((hval _ hmem).read hQ) hR with
      hk | ⟨Q', e, R', y, d, rfl, hy, hyd, hdR, ⟨name, rfl⟩ |
        ⟨T, n, cons, αs, τs, υs, ηs, z, φ, rfl⟩⟩
    · exact .inl hk
    · exact .inr ⟨⟨p, Q ++ Q'⟩, _, e, d, R', .base hl' (hQ.append hy), .inr ⟨name, rfl⟩,
        hyd, hdR, rfl, by simp [hP]⟩
    · exact .inr ⟨⟨p, Q ++ Q'⟩, _, e, d, R', .base hl' (hQ.append hy), .inl ⟨.inr rfl, .inl rfl⟩,
        hyd, hdR, rfl, by simp [hP]⟩
  cases b with
  | anon => exact hforget (Q := []) (.base rfl rfl) (hanon hmem rfl) hrr rfl
  | named x =>
      rcases hrr.visibleAlong_cover' with hvis | ⟨Q, e, R, y, c, rfl, hQv, hy, hyc, hyv, hcR⟩
      · exact absurd ⟨x, root', hget, hvis⟩ hnv
      have hQc : Read root' (Q ++ [e]) c := hy.append (Read.cons_iff.mpr ⟨c, hyc, .base rfl rfl⟩)
      have hP : Q ++ e :: R = (Q ++ [e]) ++ R := by simp
      obtain ⟨Α'', hwfy⟩ := hwfr.read hy hD
      rcases Value.visibleBlocked_cases hyc hyv with
        ⟨name, rfl⟩ | htc | ⟨α₀', α', τ_f, τs, rfl⟩ |
          ⟨ℓ', α₀', α', τ_p', vis, β₀, β, τ_f, τs, rfl⟩ | ⟨vis, ℓ', Α_c, β₀, β, τ_f, τs, rfl⟩ |
          ⟨τ, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · exact .inr ⟨⟨p, Q⟩, _, e, c, R, .base hl' hy, .inr ⟨name, rfl⟩, hyc, hcR, rfl, rfl⟩
      · exact .inr ⟨⟨p, Q⟩, y, e, c, R, .base hl' hy,
          .inl ⟨htc, .inr ⟨x, root', hget, hQv.upToFolded⟩⟩, hyc, hcR, rfl, rfl⟩
      · exact hforget hQc hwfy.2.2.2.2.1 hcR hP
      · exact hforget hQc (hwfy.2.2.2.2.2.2.2.1 rfl).2.2 hcR hP
      · exact hforget hQc hwfy.2.2.2.2.1 hcR hP
      · exact hforget hQc hwfy.1 hcR hP
      · exact hforget hQc hwfy.2.2.2.2.2.2.2.1 hcR hP
      · exact hforget hQc hwfy.2.2.2.2.1 hcR hP

/-- Proof-only: the clauses of `Env.CallerKillSteps` below `π` at the mutable borrows that lie below
    a typed container (an anchored value, or one visible up to folded values) or a var payload: the
    residual of `Env.CallerKillStepsBelowP.of_state`. The live form may instead be pending (`Pd`):
    G3 item 7's F2 route (`reports/bc3-assess-g3-item7.md` §2.1), where a borrow given back into a
    frame below the current one by an End phase gets its live form only from the post-phase
    outer-frame P7d′ (the pending predicate is open: `reports/bc3-refute-outercov.md` §6). With
    `Pd = fun _ => False` it is the plain clause. -/
def Env.CallerContainerBelow (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (F : Finset Lifetime) (X : List Lifetime) (Pd : Path → Prop) (E : Env) (π : Path) : Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value) (π_y : Path) (y : Value) (e : PathElem) (c : Value) (R : PathElems),
    EnvRead E (π ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ E.VisiblePath (π ++ S) →
    E.OutsideCurFrame (π ++ S) → α₀ ∈ F → α₀ ∉ Γ.frozen →
    EnvRead E π_y y →
    ((y.IsTypedContainer ∧ (y.IsAnchored ∨ E.VisiblePathUpToFolded π_y)) ∨
      ∃ name, y = .var name c) →
    y.childAt e = some c → Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    π_y.pos = (π ++ S).pos → (π ++ S).projs = π_y.projs ++ e :: R →
    (α = none ∨ ¬ E.InsideFoldedHiding (π ++ S) α₀) →
    ((α = none ∨ E.InsideFoldedNotHiding (π ++ S) α₀) →
        HasType D Δ (Γ.extend X []) ∅ w τ_p ∨ Pd (π ++ S)) ∧
    (α ≠ none → HasType D Δ ((Γ.extend X []).killOpt (some α₀)) ∅ w τ_p)

/-- Proof-only: `Env.CallerKillStepsBelow` with the live form possibly pending (`Pd`), as in
    `Env.CallerContainerBelow`. -/
def Env.CallerKillStepsBelowP (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (F : Finset Lifetime) (X : List Lifetime) (Pd : Path → Prop) (Ω : Env) (π : Path) : Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω (π ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath (π ++ S) →
    Ω.OutsideCurFrame (π ++ S) → α₀ ∈ F → α₀ ∉ Γ.frozen →
    (α = none ∨ ¬ Ω.InsideFoldedHiding (π ++ S) α₀) →
    ((α = none ∨ Ω.InsideFoldedNotHiding (π ++ S) α₀) →
        HasType D Δ (Γ.extend X []) ∅ w τ_p ∨ Pd (π ++ S)) ∧
    (α ≠ none → HasType D Δ ((Γ.extend X []).killOpt (some α₀)) ∅ w τ_p)

/-- With nothing pending, the clauses are the plain ones. -/
theorem Env.CallerKillStepsBelowP.plain {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Ω : Env} {π : Path}
    (h : Env.CallerKillStepsBelowP D Δ Γ F X (fun _ => False) Ω π) :
    Env.CallerKillStepsBelow D Δ Γ F X Ω π :=
  fun S ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold =>
    have h' := h S ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    ⟨fun hc => (h'.1 hc).resolve_right id, h'.2⟩

/-- **The clauses below a written path, from the state reached**: the state is well formed in
    a context `K` weaker than the carry's (`hle`); the kill-step at the current lifetime
    (`Env.killStep_or_container`) gives the killed form by kill monotonicity along `α ≤ α₀`, and
    the live form when the current lifetime is `∅`; a borrow inside a folded value not hiding its
    initial lifetime, and any borrow below a typed container or a var payload, are
    `Env.CallerContainerBelow`. -/
theorem Env.CallerKillStepsBelowP.of_state {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Pd : Path → Prop} {K : BC.LftCtx} {E : Env} {π : Path} {ad : Bool}
    {Γv : BC.LftCtx}
    (hD : D.WellFormed) (hwfb : ∀ p ∈ E.bindings, p.2.WellFormed D Δ K ∅ ad)
    (hval : ∀ p ∈ E.bindings, p.2.AllValidLifetimes Γv)
    (hlive : ∀ η ∈ E.hidden, η ∈ K.live) (hanon : Env.AnonDroppable D Δ K E)
    (hle : BC.Ctx.Le K (Γ.extend X []))
    (hres : Env.CallerContainerBelow D Δ Γ F X Pd E π) :
    Env.CallerKillStepsBelowP D Δ Γ F X Pd E π := by
  intro S ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  have hres' := fun π_y y e c R h₁ h₂ h₃ h₄ h₅ h₆ =>
    hres S ℓ α₀ α τ_p_0 τ_p w π_y y e c R hr hnv hout hF hfr h₁ h₂ h₃ h₄ h₅ h₆ hfold
  rcases Env.killStep_or_container hD hwfb hval hlive hanon hr hnv with hk |
    ⟨π_y, y, e, c, R, h₁, h₂, h₃, h₄, h₅, h₆⟩
  · obtain ⟨Α, hv⟩ : ∃ Α, (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).WellFormed D Δ K Α true := by
      cases hr with
      | base hl hrd =>
          obtain ⟨⟨b, root⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
          change root = _ at hroot
          subst hroot
          exact (hwfb _ (List.mem_of_getElem? hget)).read hrd hD
    refine ⟨fun ha => ?_, fun _ => HasType.mono (hle.kill (some α₀)) (HasType.kill_le hk hv.1)⟩
    rcases ha with rfl | hi
    · exact .inl (HasType.mono hle hk)
    · obtain ⟨⟨fp, Q⟩, k, S₀, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrf, -, hυ, -⟩ := id hi
      have hr' : EnvRead E ⟨fp, Q ++ PathElem.field k :: S₀⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
        obtain ⟨wp, Wp⟩ := π
        change fp = wp at hpos
        subst hpos
        change Wp ++ S = Q ++ PathElem.field k :: S₀ at hQ
        change EnvRead E ⟨fp, Wp ++ S⟩ _ at hr
        rwa [hQ] at hr
      obtain ⟨m, hm, hmr⟩ := EnvRead.split hr'
      obtain rfl := EnvRead.det hm hrf
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hmr
      exact (hres' ⟨fp, Q⟩ _ (PathElem.field k) d S₀ hrf (.inl ⟨.inl rfl, .inr hvf⟩) hd hdr hpos
        hQ).1 (.inr hi)
  · exact hres' π_y y e c R h₁ h₂ h₃ h₄ h₅ h₆

theorem Env.mem_bindings_of_mem_iterate_outFrames {Ω : Env} {p : Binder × Value} (k : Nat)
    (hp : p ∈ (Env.outFrames^[k] Ω).bindings) : p ∈ Ω.bindings := by
  induction k generalizing Ω with
  | zero => exact hp
  | succ k ih =>
      rw [Function.iterate_succ_apply] at hp
      exact Env.mem_bindings_of_mem_outFrames (ih hp)

theorem Env.mem_hidden_of_mem_iterate_outFrames {Ω : Env} {a : Lifetime} (k : Nat)
    (ha : a ∈ (Env.outFrames^[k] Ω).hidden) : a ∈ Ω.hidden := by
  obtain ⟨p, hp, ha'⟩ := List.mem_flatMap.mp ha
  exact List.mem_flatMap.mpr ⟨p, Env.mem_bindings_of_mem_iterate_outFrames k hp, ha'⟩

/-- Proof-only: the facts of a state of the cleanup run that re-type the moved content
    (`Env.CallerKillStepsBelowP.of_state`): its bindings are well formed in `K`, with valid
    lifetimes, its anonymous bindings droppable in `K`, and its fold anchors outside bottoms dead
    in `K` (`hidden_wf_end`). -/
def Env.CleanupFacts (D : BC.DeclCtx) (Δ : TyVarCtx) (K : BC.LftCtx) (Ω : Env) : Prop :=
  (∀ p ∈ Ω.bindings, p.2.WellFormed D Δ K ∅ true) ∧ Env.AnonDroppable D Δ K Ω ∧
    (∀ p ∈ Ω.bindings, p.2.AnchorsDead K) ∧ ∃ Γv, ∀ p ∈ Ω.bindings, p.2.AllValidLifetimes Γv

theorem Env.CleanupFacts.congr_hidden {K : BC.LftCtx} {X Y : List Lifetime} {Ω : Env}
    (hXY : ∀ a, a ∈ Y ↔ a ∈ X) (h : Env.CleanupFacts D Δ (K.extend X []) Ω) :
    Env.CleanupFacts D Δ (K.extend Y []) Ω := by
  have hext : K.extend Y [] = K.extend X [] := BC.LftCtx.extend_nil_congr K hXY
  rw [hext]
  exact h

/-- **The clauses below a written path in the frames at depth `k` of a cleanup state**, in the
    thawed context of the run, up to `Env.CallerContainerBelow`. -/
theorem Env.CallerKillStepsBelowP.of_facts {Ξ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Pd : Path → Prop} {Ω : Env} (k : Nat) {π : Path} (hD : D.WellFormed)
    (hf : Env.CleanupFacts D Δ (Ξ.extend X []) Ω) (hX : ∀ a ∈ Ω.hidden, a ∈ X)
    (hres : Env.CallerContainerBelow D Δ Ξ.thaw F X Pd (Env.outFrames^[k] Ω) π) :
    Env.CallerKillStepsBelowP D Δ Ξ.thaw F X Pd (Env.outFrames^[k] Ω) π := by
  obtain ⟨hwfb, hanon, -, Γv, hval⟩ := hf
  exact Env.CallerKillStepsBelowP.of_state hD
    (fun p hp => hwfb p (Env.mem_bindings_of_mem_iterate_outFrames k hp))
    (fun p hp => hval p (Env.mem_bindings_of_mem_iterate_outFrames k hp))
    (fun η hη => (BC.LftCtx.extend_nil_live _ _ η).2
      (Or.inr (hX η (Env.mem_hidden_of_mem_iterate_outFrames k hη))))
    (fun hp hb => hanon (Env.mem_bindings_of_mem_iterate_outFrames k hp) hb)
    (BC.Ctx.Le.extend_thaw Ξ X) hres

/-- `Env.CallerKillStepsBelowP.of_facts` with nothing pending. -/
theorem Env.CallerKillStepsBelow.of_facts {Ξ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Ω : Env} (k : Nat) {π : Path} (hD : D.WellFormed)
    (hf : Env.CleanupFacts D Δ (Ξ.extend X []) Ω) (hX : ∀ a ∈ Ω.hidden, a ∈ X)
    (hres : Env.CallerContainerBelow D Δ Ξ.thaw F X (fun _ => False) (Env.outFrames^[k] Ω) π) :
    Env.CallerKillStepsBelow D Δ Ξ.thaw F X (Env.outFrames^[k] Ω) π :=
  (Env.CallerKillStepsBelowP.of_facts k hD hf hX hres).plain

/-! ### The run form of the carried kill-steps

Along a cleanup run of `Reorg-EndLifetimes` in the context `Env.hctx Ξ Ω`, the carried kill-steps
(typed in `Env.hctx Ξ.thaw Ω`) are read as `Env.KillStepsOutside` in the thawed run context
`(Env.hctx Ξ Ω).thaw` with the hidden lifetimes of `Ω`, which is at least the carried context and
at most the carried context of any state with the same `Env.hctx Ξ`. -/

/-- The thawed run context already has the hidden lifetimes of `Ω` live. -/
theorem Env.hctx_thaw_extend_hidden (Ξ : BC.LftCtx) (Ω : Env) :
    (Env.hctx Ξ Ω).thaw.extend Ω.hidden [] = (Env.hctx Ξ Ω).thaw :=
  BC.LftCtx.extend_nil_of_live fun x hx => (Env.hctx_live_mem_iff Ξ Ω x).2 (.inr hx)

/-- The carried context is below the thawed run context. -/
theorem Env.hctx_thaw_le_run (Ξ : BC.LftCtx) (Ω : Env) :
    BC.Ctx.Le (Env.hctx Ξ.thaw Ω) ((Env.hctx Ξ Ω).thaw.extend Ω.hidden []) := by
  rw [Env.hctx_thaw_extend_hidden]
  exact (Env.hctx_thaw_le Ξ Ω).trans (BC.Ctx.Le.thaw_self _)

/-- The thawed run context is below the carried context of a state with the same run context. -/
theorem Env.hctx_run_le_thaw {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω') :
    BC.Ctx.Le ((Env.hctx Ξ Ω).thaw.extend Ω.hidden []) (Env.hctx Ξ.thaw Ω') := by
  rw [Env.hctx_thaw_extend_hidden, hK]
  exact (BC.Ctx.Le.of_thaw _).trans (Env.hctx_le_thaw Ξ Ω')

/-- The carried kill-steps in the run form. -/
theorem Env.CallerKillSteps.toRun {Ξ : BC.LftCtx} {F : Finset Lifetime} {Ω E : Env}
    (h : Env.CallerKillSteps D Δ Ξ.thaw F (Env.hctx Ξ.thaw Ω) E) :
    Env.KillStepsOutside D Δ (Env.hctx Ξ Ω).thaw F Ω.hidden E :=
  h.mono_ctx (Env.hctx_thaw_le_run Ξ Ω) fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩

/-- The run form back to the carried kill-steps, in a state with the same run context. -/
theorem Env.KillStepsOutside.ofRun {Ξ : BC.LftCtx} {F : Finset Lifetime} {Ω Ω' E : Env}
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (h : Env.KillStepsOutside D Δ (Env.hctx Ξ Ω).thaw F Ω.hidden E) :
    Env.CallerKillSteps D Δ Ξ.thaw F (Env.hctx Ξ.thaw Ω') E :=
  Env.CallerKillSteps.mono_ctx (Γ := (Env.hctx Ξ Ω).thaw)
    (Θ := (Env.hctx Ξ Ω).thaw.extend Ω.hidden []) (Env.hctx_run_le_thaw hK)
    (fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩) h

/-- A lifetime dead in the run context is dead in the thawed run context. -/
theorem Env.lftDead_run {Ξ : BC.LftCtx} {Ω : Env} {α : Option Lifetime}
    (hd : BC.LftDead (Env.hctx Ξ Ω) α) :
    BC.LftDead ((Env.hctx Ξ Ω).thaw.extend Ω.hidden []) α := by
  rw [Env.hctx_thaw_extend_hidden]
  exact (BC.Ctx.Le.thaw_self _).lftDead hd

/-- Proof-only: the clauses below the projections of `π` in the frames below the current one,
    at every depth, in the state `Ω'` a step from `Ω` reaches, for the tracked sets of the carry
    from `Ω`. -/
def Env.KillCarryBelow (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Ξ : BC.LftCtx) (Ω Ω' : Env) (π : Path) : Prop :=
  ∀ (k : Nat) (F : Finset Lifetime), F ⊆ L k \ Φ k →
    Env.CallerKillSteps D Δ Ξ.thaw F (Env.hctx Ξ.thaw Ω) (Env.outFrames^[k] Ω) →
    ∀ π' : Path, π'.pos + Env.outOffset k Ω = π.pos → π'.projs = π.projs →
      Env.CallerKillStepsBelow D Δ (Env.hctx Ξ Ω).thaw F Ω.hidden (Env.outFrames^[k] Ω') π'

/-- **The carry across a step made of one lowering write**, given the clauses below it, the run
    context `Env.hctx Ξ` being kept. -/
theorem Env.KillStepsCarry.one_write {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new.toBC old.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω') (hin : Env.KillCarryBelow D Δ L Φ Ξ Ω Ω' π) :
    Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ Ω' := fun k F hF hk => by
  have hin' := hin k F hF hk
  exact Env.KillStepsOutside.ofRun hK
    (Env.CallerKillSteps.iterate_write k hr hw (fun Α => (hsub Α).mono (Env.hctx_thaw_le_run Ξ Ω))
      (fun π' hp hq _ => hin' π' hp hq) hk.toRun)

/-- **The carry across a step made of two lowering writes**, the first one writing no mutable
    borrow, given the clauses below the second one. -/
theorem Env.KillStepsCarry.two_writes {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω₁ Ω' : Env}
    {π₀ π₁ : Path} {old₀ new₀ old₁ new₁ : Value} (hr₀ : EnvRead Ω π₀ old₀)
    (hw₀ : EnvWrite Ω π₀ new₀ Ω₁)
    (hsub₀ : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new₀.toBC old₀.toBC)
    (hno₀ : new₀.NoMutBorrow) (hr₁ : EnvRead Ω₁ π₁ old₁) (hw₁ : EnvWrite Ω₁ π₁ new₁ Ω')
    (hsub₁ : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new₁.toBC old₁.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω') (hin : Env.KillCarryBelow D Δ L Φ Ξ Ω Ω' π₁) :
    Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ Ω' := fun k F hF hk => by
  have hin' := hin k F hF hk
  have h₁ := Env.CallerKillSteps.iterate_write k hr₀ hw₀
    (fun Α => (hsub₀ Α).mono (Env.hctx_thaw_le_run Ξ Ω))
    (fun _ _ _ hw' => .of_noMutBorrow hw' hno₀) hk.toRun
  refine Env.KillStepsOutside.ofRun hK (Env.CallerKillSteps.iterate_write k hr₁ hw₁
    (fun Α => (hsub₁ Α).mono (Env.hctx_thaw_le_run Ξ Ω)) (fun π' hp hq _ => ?_) h₁)
  exact hin' π' (by rw [← EnvWrite.outOffset_eq hw₀ k]; exact hp) hq


end BorrowCheck.LLBCA.Call

end
