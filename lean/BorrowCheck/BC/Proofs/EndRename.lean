/-
  BorrowCheck.BC.Proofs.EndRename — lifetime ending, strong lifetime ending,
  strong endability and `has_dead_borrow` are invariant under renaming the
  lifetimes along a permutation, hence do not depend on the choice of the fresh
  lifetimes opening a function-pointer binder.

  As in `BC/Proofs/Equivariance.lean`: renaming along a permutation `ρ` maps a
  witness `β⃗` to the witness `ρ(β⃗)` (`*.substLifetimes`); a permutation
  exchanging two fresh choices fixes the context and the pointer (and, for the
  judgements with an output, the output), so the premises of the
  function-pointer rules hold at every fresh choice as soon as they hold at one
  (`*.fnPtr_at`). Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.Proofs.SigRename
public import BorrowCheck.BC.Proofs.CallableShape

@[expose] public section

namespace BorrowCheck.BC

section perm
variable (ρ : Equiv.Perm Lifetime)

/-! ### Ending lifetimes and constraints -/

theorem LftCtx.endLft_substLifetimes (Γ : LftCtx) (a : Option Lifetime) :
    (Γ.substLifetimes ρ).endLft (a.map ρ) = (Γ.endLft a).map ρ := by
  by_cases h : LftDead Γ a
  · have h' : LftDead (Γ.substLifetimes ρ) (a.map ρ) := (LftDead.substLifetimes_iff ρ).mpr h
    simp only [LftCtx.endLft, if_pos h, if_pos h', Option.map_none]
  · have h' : ¬ LftDead (Γ.substLifetimes ρ) (a.map ρ) :=
      fun h' => h ((LftDead.substLifetimes_iff ρ).mp h')
    simp only [LftCtx.endLft, if_neg h, if_neg h']

theorem endConstraints_substLifetimes (Γ : LftCtx) (C : List LftOptConstraint) :
    endConstraints (Γ.substLifetimes ρ) (LftOptConstraint.substLifetimes ρ C) =
      LftOptConstraint.substLifetimes ρ (endConstraints Γ C) := by
  simp only [endConstraints, LftOptConstraint.substLifetimes, List.map_map, Function.comp_def,
    LftCtx.endLft_substLifetimes]

theorem LftOptConstraint.closeBody_substLifetimes (βs : List Lifetime)
    (C : List LftOptConstraint) :
    LftVarConstraint.substLifetimes ρ (LftOptConstraint.closeBody βs C) =
      LftOptConstraint.closeBody (βs.map ρ) (LftOptConstraint.substLifetimes ρ C) := by
  simp only [LftOptConstraint.closeBody, LftVarConstraint.closeBody]
  rw [LftVarConstraint.closeLft_substLifetimes ρ.injective]
  congr 1
  simp only [LftVarConstraint.substLifetimes, LftOptConstraint.substLifetimes, List.map_map,
    Function.comp_def, LftOptConstraint.toVar, LftVar.map_rename_ofOpt]

/-! ### `has_dead_borrow` -/

/-- `has_dead_borrow(Γ, τ)` is invariant under renaming along a permutation. -/
theorem Value.HasDeadBorrow.substLifetimes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ : Value}
    (h : τ.HasDeadBorrow D Δ Γ) : (τ.substLifetimes ρ).HasDeadBorrow D Δ (Γ.substLifetimes ρ) := by
  have hd : ∀ {Γ : LftCtx} {α : Option Lifetime}, LftDead Γ α →
      LftDead (Γ.substLifetimes ρ) (α.map ρ) := fun h => LftDead.substLifetimes ρ h
  induction h with
  | tuple heq hi _ ih =>
    subst heq
    simp only [Value.substLifetimes]
    exact .tuple rfl (by simpa using hi) (by simpa only [List.getElem_map] using ih)
  | adtLifetime heq hi hdead =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    exact .adtLifetime rfl (by simpa using hi) (by simpa only [List.getElem_map] using hd hdead)
  | adtArg heq hj _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    exact .adtArg rfl (by simpa using hj) (by simpa only [List.getElem_map] using ih)
  | cons heq hk _ ih =>
    subst heq
    simp only [Value.substLifetimes]
    exact .cons rfl (by simpa using hk) (by simpa only [List.getElem_map] using ih)
  | box heq _ ih =>
    subst heq
    simp only [Value.substLifetimes]
    exact .box rfl ih
  | mutBorrowDead heq hdead =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutBorrowDead rfl (hd hdead)
  | mutBorrowPromised heq _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutBorrowPromised rfl ih
  | mutBorrowCurrent heq _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutBorrowCurrent rfl ih
  | shrBorrowDead heq hdead =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrBorrowDead rfl (hd hdead)
  | shrBorrow heq _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrBorrow rfl ih
  | mutLoan heq _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoan rfl ih
  | shrLoan heq _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoan rfl ih
  | @fnPtrNotCallable Γ v n C τs τ heq hncs =>
    subst heq
    refine .fnPtrNotCallable (Value.substLifetimes_fnPtr ρ n C τs τ) (fun hcs => hncs ?_)
    rw [← Value.substLifetimes_fnPtr] at hcs
    have := Value.Callable.substLifetimes ρ.symm _ hcs
    rwa [Value.substLifetimes_comp, show (⇑ρ.symm ∘ ⇑ρ) = id from funext (fun x => by simp),
      Value.substLifetimes_id] at this
  | @fnPtrInput Γ v n C τs τ βs k heq hfr hk _ ih =>
    subst heq
    rw [Value.substLifetimes_fnPtr]
    refine .fnPtrInput (βs := βs.map ρ) (k := k) rfl ?_ (by simpa using hk) ?_
    · rw [← Value.substLifetimes_fnPtr]
      exact hfr.substLifetimes_fnPtr ρ
    · rw [List.getElem_map, ← Value.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact ih
  | @fnPtrOutput Γ v n C τs τ βs heq hfr _ ih =>
    subst heq
    rw [Value.substLifetimes_fnPtr]
    refine .fnPtrOutput (βs := βs.map ρ) rfl ?_ ?_
    · rw [← Value.substLifetimes_fnPtr]
      exact hfr.substLifetimes_fnPtr ρ
    · rw [← Value.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact ih
  | @fnPtrConstraint Γ v n C τs τ βs γ γ' heq hfr hmem hdead =>
    subst heq
    rw [Value.substLifetimes_fnPtr]
    refine .fnPtrConstraint (βs := βs.map ρ) (γ := γ.map ρ) (γ' := γ'.map ρ) rfl ?_ ?_ ?_
    · rw [← Value.substLifetimes_fnPtr]
      exact hfr.substLifetimes_fnPtr ρ
    · have := (LftVarConstraint.mem_substLifetimes (σ := ρ)).mpr ⟨_, hmem, rfl⟩
      rw [LftVarConstraint.substLifetimes_openBody] at this
      simpa only [LftVar.map_rename_bind] using this
    · rw [← LftCtx.addLives_substLifetimes]
      exact hd hdead
  | resBorrowDead heq hdead =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resBorrowDead rfl (hd hdead)
  | resBorrowPromised heq _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resBorrowPromised rfl ih
  | resBorrowFuture heq _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resBorrowFuture rfl ih
  | resLoanDead heq hdead _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resLoanDead rfl (hd hdead) ih
  | resLoanPromised heq hlive _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resLoanPromised rfl (fun h => hlive ((LftDead.substLifetimes_iff ρ).mp h)) ih
  | resLoanCurrent heq hlive _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resLoanCurrent rfl (fun h => hlive ((LftDead.substLifetimes_iff ρ).mp h)) ih
  | resLoanFuture heq hlive _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resLoanFuture rfl (fun h => hlive ((LftDead.substLifetimes_iff ρ).mp h)) ih
  | ifThenElseLeft heq _ ih =>
    subst heq
    simp only [Value.substLifetimes]
    exact .ifThenElseLeft rfl ih
  | ifThenElseRight heq _ ih =>
    subst heq
    simp only [Value.substLifetimes]
    exact .ifThenElseRight rfl ih

theorem Value.HasDeadBorrow.substLifetimes_iff {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ : Value} :
    (τ.substLifetimes ρ).HasDeadBorrow D Δ (Γ.substLifetimes ρ) ↔ τ.HasDeadBorrow D Δ Γ := by
  refine ⟨fun h => ?_, Value.HasDeadBorrow.substLifetimes ρ⟩
  have := Value.HasDeadBorrow.substLifetimes ρ.symm h
  rwa [LftCtx.substLifetimes_symm, Value.substLifetimes_comp,
    show (⇑ρ.symm ∘ ⇑ρ) = id from funext (fun x => by simp), Value.substLifetimes_id] at this

/-! ### Lifetime ending -/

/-- The constraints of an ended function pointer, renamed. -/
theorem endConstraints_closeBody_substLifetimes (Γ : LftCtx) (βs : List Lifetime)
    (C : List LftVarConstraint) :
    LftVarConstraint.substLifetimes ρ (LftOptConstraint.closeBody βs
        (endConstraints (Γ.addLives βs) (LftVarConstraint.openFree (βs.map some) C))) =
      LftOptConstraint.closeBody (βs.map ρ)
        (endConstraints ((Γ.substLifetimes ρ).addLives (βs.map ρ))
          (LftVarConstraint.openFree ((βs.map ρ).map some)
            (LftVarConstraint.substLifetimes ρ C))) := by
  rw [LftOptConstraint.closeBody_substLifetimes, ← endConstraints_substLifetimes,
    LftVarConstraint.substLifetimes_openFree, LftCtx.addLives_substLifetimes]

/-- Opened constraints stay closed under renaming. -/
theorem LftVarConstraint.closed_openBody_substLifetimes {βs : List Lifetime}
    {C : List LftVarConstraint}
    (h : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C)) :
    LftVarConstraint.Closed (LftVarConstraint.openBody ((βs.map ρ).map some)
      (LftVarConstraint.substLifetimes ρ C)) := by
  rw [← LftVarConstraint.substLifetimes_openBody, LftVarConstraint.closed_substLifetimes_iff]
  exact h

/-- Lifetime ending is invariant under renaming along a permutation. -/
theorem Value.EndLifetimes.substLifetimes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : τ.EndLifetimes D Δ Γ τ') :
    (τ.substLifetimes ρ).EndLifetimes D Δ (Γ.substLifetimes ρ) (τ'.substLifetimes ρ) := by
  have hl : ∀ {Γ : LftCtx} {α : Option Lifetime}, LftLiveNonempty Γ α →
      LftLiveNonempty (Γ.substLifetimes ρ) (α.map ρ) :=
    fun h => (LftLiveNonempty.substLifetimes_iff ρ).mpr h
  have hd : ∀ {Γ : LftCtx} {α : Option Lifetime}, LftDead Γ α →
      LftDead (Γ.substLifetimes ρ) (α.map ρ) := fun h => LftDead.substLifetimes ρ h
  induction h with
  | lit h₀ h₁ => subst h₀ h₁; simp only [Value.substLifetimes]; exact .lit rfl rfl
  | var h₀ h₁ => subst h₀ h₁; simp only [Value.substLifetimes]; exact .var rfl rfl
  | symbolic h₀ h₁ => subst h₀ h₁; simp only [Value.substLifetimes]; exact .symbolic rfl rfl
  | tuple h₀ h₁ hlen _ ih =>
    subst h₀ h₁
    simp only [Value.substLifetimes]
    exact .tuple rfl rfl (by simpa using hlen) (fun i hi => by
      simpa only [List.getElem_map] using ih i (by simpa using hi))
  | adt h₀ h₁ hlenα hα hlen _ ih =>
    subst h₀ h₁
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    refine .adt rfl rfl (by simpa using hlenα) (fun i hi => ?_) (by simpa using hlen)
      (fun j hj => by simpa only [List.getElem_map] using ih j (by simpa using hj))
    simp only [List.getElem_map]
    rw [hα i (by simpa using hi), LftCtx.endLft_substLifetimes]
  | cons h₀ h₁ hlenτ hc hwf hlenυ _ ih =>
    subst h₀ h₁
    simp only [Value.substLifetimes]
    exact .cons rfl rfl (by simpa using hlenτ)
      (fun j hj => by
        simpa only [List.getElem_map] using (hc j (by simpa using hj)).substLifetimes ρ)
      (fun j hj => by simpa only [List.getElem_map] using (hwf j (by simpa using hj)).substLifetimesR ρ)
      (by simpa using hlenυ)
      (fun k hk => by simpa only [List.getElem_map] using ih k (by simpa using hk))
  | mutBorrowDead h₀ h₁ hdead _ _ ihp ihc =>
    subst h₀ h₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutBorrowDead rfl rfl (hd hdead) ihp ihc
  | mutBorrowLive h₀ h₁ hlive _ _ ihp ihc =>
    subst h₀ h₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutBorrowLive rfl rfl (hl hlive) ihp ihc
  | shrBorrowDead h₀ h₁ hdead _ ih =>
    subst h₀ h₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrBorrowDead rfl rfl (hd hdead) ih
  | shrBorrowLive h₀ h₁ hlive _ ih =>
    subst h₀ h₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrBorrowLive rfl rfl (hl hlive) ih
  | mutLoanDead h₀ h₁ hdead _ ih =>
    subst h₀ h₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoanDead rfl rfl (hd hdead) ih
  | mutLoanLive h₀ h₁ hlive _ ih =>
    subst h₀ h₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoanLive rfl rfl (hl hlive) ih
  | shrLoanDead h₀ h₁ hdead _ ih =>
    subst h₀ h₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoanDead rfl rfl (hd hdead) ih
  | shrLoanLive h₀ h₁ hlive _ ih =>
    subst h₀ h₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoanLive rfl rfl (hl hlive) ih
  | resBorrow h₀ h₁ hα hβ _ _ ihp ihf =>
    subst h₀ h₁ hα hβ
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resBorrow rfl rfl (LftCtx.endLft_substLifetimes ρ _ _).symm
      (LftCtx.endLft_substLifetimes ρ _ _).symm ihp ihf
  | resLoan h₀ h₁ hα hβ _ _ _ ihp ihc ihf =>
    subst h₀ h₁ hα hβ
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resLoan rfl rfl (LftCtx.endLft_substLifetimes ρ _ _).symm
      (LftCtx.endLft_substLifetimes ρ _ _).symm ihp ihc ihf
  | box h₀ h₁ _ ih =>
    subst h₀ h₁
    simp only [Value.substLifetimes]
    exact .box rfl rfl ih
  | bot h₀ h₁ hc hwf =>
    subst h₀ h₁
    simp only [Value.substLifetimes]
    exact .bot rfl rfl (hc.substLifetimes ρ) (hwf.substLifetimesR ρ)
  | ifThenElse h₀ h₁ _ _ ih₀ ih₁ =>
    subst h₀ h₁
    simp only [Value.substLifetimes]
    exact .ifThenElse rfl rfl ih₀ ih₁
  | @fnPtr Γ Γ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs h₀ h₁ hfr hΓ' hlen hlen' _ hτs' _
      hτ'₀ hC hC' ihs ih =>
    subst h₀ h₁ hΓ' hτ'₀ hC'
    rw [Value.substLifetimes_fnPtr, Value.substLifetimes_fnPtr,
      endConstraints_closeBody_substLifetimes, Value.closeBody_substLifetimes ρ.injective]
    refine .fnPtr (βs := βs.map ρ) (τs'' := τs''.map (Value.substLifetimes ρ)) rfl rfl ?_ rfl
      (by simpa using hlen) (by simpa using hlen') (fun k hk => ?_) (fun k hk => ?_) ?_ rfl
      (LftVarConstraint.closed_openBody_substLifetimes ρ hC) rfl
    · rw [← Value.substLifetimes_fnPtr]
      exact hfr.substLifetimes_fnPtr ρ
    · have hk' : k < τs.length := by simpa using hk
      rw [List.getElem_map, List.getElem_map, ← Value.substLifetimes_openBody,
        ← LftCtx.addLives_substLifetimes]
      exact ihs k hk'
    · have hk' : k < τs.length := by simpa using hk
      rw [List.getElem_map, List.getElem_map, hτs' k hk',
        Value.closeBody_substLifetimes ρ.injective]
    · rw [← Value.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact ih

/-! ### Strong lifetime ending and strong endability -/

/-- Strong lifetime ending is invariant under renaming along a permutation. -/
theorem Value.StrongEndLifetimes.substLifetimes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : τ.StrongEndLifetimes D Δ Γ τ') :
    (τ.substLifetimes ρ).StrongEndLifetimes D Δ (Γ.substLifetimes ρ) (τ'.substLifetimes ρ) := by
  have hl : ∀ {Γ : LftCtx} {α : Option Lifetime}, LftLiveNonempty Γ α →
      LftLiveNonempty (Γ.substLifetimes ρ) (α.map ρ) :=
    fun h => (LftLiveNonempty.substLifetimes_iff ρ).mpr h
  have hd : ∀ {Γ : LftCtx} {α : Option Lifetime}, LftDead Γ α →
      LftDead (Γ.substLifetimes ρ) (α.map ρ) := fun h => LftDead.substLifetimes ρ h
  have hhd : ∀ {Γ : LftCtx} {v : Value}, v.HasDeadBorrow D Δ Γ →
      (v.substLifetimes ρ).HasDeadBorrow D Δ (Γ.substLifetimes ρ) :=
    fun h => Value.HasDeadBorrow.substLifetimes ρ h
  have hnd : ∀ {Γ : LftCtx} {v : Value}, ¬ v.HasDeadBorrow D Δ Γ →
      ¬ (v.substLifetimes ρ).HasDeadBorrow D Δ (Γ.substLifetimes ρ) :=
    fun h h' => h ((Value.HasDeadBorrow.substLifetimes_iff ρ).mp h')
  induction h with
  | lit h₀ h₁ => subst h₀ h₁; simp only [Value.substLifetimes]; exact .lit rfl rfl
  | var h₀ h₁ => subst h₀ h₁; simp only [Value.substLifetimes]; exact .var rfl rfl
  | symbolic h₀ h₁ => subst h₀ h₁; simp only [Value.substLifetimes]; exact .symbolic rfl rfl
  | tuple h₀ h₁ hlen _ ih =>
    subst h₀ h₁
    simp only [Value.substLifetimes]
    exact .tuple rfl rfl (by simpa using hlen) (fun i hi => by
      simpa only [List.getElem_map] using ih i (by simpa using hi))
  | box h₀ h₁ _ ih =>
    subst h₀ h₁
    simp only [Value.substLifetimes]
    exact .box rfl rfl ih
  | adtDead h₀ h₁ hdead hc hwf =>
    subst h₀ h₁
    have hdead' := hhd hdead
    have hc' := hc.substLifetimes ρ
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename] at hdead' hc' ⊢
    exact .adtDead rfl rfl hdead' hc' (hwf.substLifetimesR ρ)
  | adt h₀ h₁ hclean hlen _ ih =>
    subst h₀ h₁
    have hclean' := hnd hclean
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename] at hclean' ⊢
    exact .adt rfl rfl hclean' (by simpa using hlen) (fun j hj => by
      simpa only [List.getElem_map] using ih j (by simpa using hj))
  | cons h₀ h₁ hlenτ hc hwf hlenυ _ ih =>
    subst h₀ h₁
    simp only [Value.substLifetimes]
    exact .cons rfl rfl (by simpa using hlenτ)
      (fun j hj => by
        simpa only [List.getElem_map] using (hc j (by simpa using hj)).substLifetimes ρ)
      (fun j hj => by simpa only [List.getElem_map] using (hwf j (by simpa using hj)).substLifetimesR ρ)
      (by simpa using hlenυ)
      (fun k hk => by simpa only [List.getElem_map] using ih k (by simpa using hk))
  | mutBorrowDead h₀ h₁ hdead hc hwf =>
    subst h₀ h₁
    have hdead' := hhd hdead
    have hc' := hc.substLifetimes ρ
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at hdead' hc' ⊢
    exact .mutBorrowDead rfl rfl hdead' hc' (hwf.substLifetimesR ρ)
  | mutBorrowLive h₀ h₁ hclean _ _ ihp ihc =>
    subst h₀ h₁
    have hclean' := hnd hclean
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at hclean' ⊢
    exact .mutBorrowLive rfl rfl hclean' ihp ihc
  | shrBorrowDead h₀ h₁ hdead hc hwf =>
    subst h₀ h₁
    have hdead' := hhd hdead
    have hc' := hc.substLifetimes ρ
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at hdead' hc' ⊢
    exact .shrBorrowDead rfl rfl hdead' hc' (hwf.substLifetimesR ρ)
  | shrBorrowLive h₀ h₁ hclean _ ih =>
    subst h₀ h₁
    have hclean' := hnd hclean
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at hclean' ⊢
    exact .shrBorrowLive rfl rfl hclean' ih
  | mutLoanDead h₀ h₁ hdead _ ih =>
    subst h₀ h₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoanDead rfl rfl (hd hdead) ih
  | mutLoanLive h₀ h₁ hlive _ ih =>
    subst h₀ h₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoanLive rfl rfl (hl hlive) ih
  | shrLoanDead h₀ h₁ hdead _ ih =>
    subst h₀ h₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoanDead rfl rfl (hd hdead) ih
  | shrLoanLive h₀ h₁ hlive _ ih =>
    subst h₀ h₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoanLive rfl rfl (hl hlive) ih
  | resBorrowActivate h₀ hdead _ ih =>
    subst h₀
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
    exact .resBorrowActivate rfl (hd hdead) ih
  | resBorrowDead h₀ h₁ hlive hdead hc hwf =>
    subst h₀ h₁
    have hdead' := hhd hdead
    have hc' := hc.substLifetimes ρ
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at hdead' hc' ⊢
    exact .resBorrowDead rfl rfl (hl hlive) hdead' hc' (hwf.substLifetimesR ρ)
  | resBorrowLive h₀ h₁ hlive hclean _ _ ihp ihf =>
    subst h₀ h₁
    have hclean' := hnd hclean
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at hclean' ⊢
    exact .resBorrowLive rfl rfl (hl hlive) hclean' ihp ihf
  | resLoanActivate h₀ hdead _ ih =>
    subst h₀
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
    exact .resLoanActivate rfl (hd hdead) ih
  | resLoanLive h₀ h₁ hlive _ _ _ ihp ihc ihf =>
    subst h₀ h₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resLoanLive rfl rfl (hl hlive) ihp ihc ihf
  | bot h₀ h₁ hc hwf =>
    subst h₀ h₁
    simp only [Value.substLifetimes]
    exact .bot rfl rfl (hc.substLifetimes ρ) (hwf.substLifetimesR ρ)
  | fnPtrDead h₀ h₁ hdead hc hwf =>
    subst h₀ h₁
    have hdead' := hhd hdead
    have hc' := hc.substLifetimes ρ
    rw [Value.substLifetimes_fnPtr] at hdead' hc' ⊢
    simp only [Value.substLifetimes] at hc' ⊢
    exact .fnPtrDead rfl rfl hdead' hc' (hwf.substLifetimesR ρ)
  | ifThenElse h₀ h₁ _ _ ih₀ ih₁ =>
    subst h₀ h₁
    simp only [Value.substLifetimes]
    exact .ifThenElse rfl rfl ih₀ ih₁
  | @fnPtrLive Γ Γ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs h₀ h₁ hclean hfr hΓ' hlen hlen' _
      hτs' _ hτ'₀ hC hC' ihs ih =>
    subst h₀ h₁ hΓ' hτ'₀ hC'
    have hclean' := hnd hclean
    rw [Value.substLifetimes_fnPtr] at hclean'
    rw [Value.substLifetimes_fnPtr, Value.substLifetimes_fnPtr,
      endConstraints_closeBody_substLifetimes, Value.closeBody_substLifetimes ρ.injective]
    refine .fnPtrLive (βs := βs.map ρ) (τs'' := τs''.map (Value.substLifetimes ρ)) rfl rfl
      hclean' ?_ rfl (by simpa using hlen) (by simpa using hlen') (fun k hk => ?_)
      (fun k hk => ?_) ?_ rfl (LftVarConstraint.closed_openBody_substLifetimes ρ hC) rfl
    · rw [← Value.substLifetimes_fnPtr]
      exact hfr.substLifetimes_fnPtr ρ
    · have hk' : k < τs.length := by simpa using hk
      rw [List.getElem_map, List.getElem_map, ← Value.substLifetimes_openBody,
        ← LftCtx.addLives_substLifetimes]
      exact ihs k hk'
    · have hk' : k < τs.length := by simpa using hk
      rw [List.getElem_map, List.getElem_map, hτs' k hk',
        Value.closeBody_substLifetimes ρ.injective]
    · rw [← Value.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact ih

/-- Strong endability is invariant under renaming along a permutation. -/
theorem Value.StrongEndable.substLifetimes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ : Value} (h : τ.StrongEndable D Δ Γ) :
    (τ.substLifetimes ρ).StrongEndable D Δ (Γ.substLifetimes ρ) := by
  have hl : ∀ {Γ : LftCtx} {α : Option Lifetime}, LftLiveNonempty Γ α →
      LftLiveNonempty (Γ.substLifetimes ρ) (α.map ρ) :=
    fun h => (LftLiveNonempty.substLifetimes_iff ρ).mpr h
  have hd : ∀ {Γ : LftCtx} {α : Option Lifetime}, LftDead Γ α →
      LftDead (Γ.substLifetimes ρ) (α.map ρ) := fun h => LftDead.substLifetimes ρ h
  have hnd' : ∀ {Γ : LftCtx} {α : Option Lifetime}, ¬ LftDead Γ α →
      ¬ LftDead (Γ.substLifetimes ρ) (α.map ρ) :=
    fun h h' => h ((LftDead.substLifetimes_iff ρ).mp h')
  have hhd : ∀ {Γ : LftCtx} {v : Value}, v.HasDeadBorrow D Δ Γ →
      (v.substLifetimes ρ).HasDeadBorrow D Δ (Γ.substLifetimes ρ) :=
    fun h => Value.HasDeadBorrow.substLifetimes ρ h
  have hnd : ∀ {Γ : LftCtx} {v : Value}, ¬ v.HasDeadBorrow D Δ Γ →
      ¬ (v.substLifetimes ρ).HasDeadBorrow D Δ (Γ.substLifetimes ρ) :=
    fun h h' => h ((Value.HasDeadBorrow.substLifetimes_iff ρ).mp h')
  have hf : ∀ {Γ : LftCtx} {v : Value}, Forgettable D Δ Γ ∅ false v →
      Forgettable D Δ (Γ.substLifetimes ρ) ∅ false (v.substLifetimes ρ) := fun h => by
    simpa only [Finset.image_empty] using Forgettable.substLifetimesR ρ h
  induction h with
  | lit h₀ => subst h₀; simp only [Value.substLifetimes]; exact .lit rfl
  | var h₀ => subst h₀; simp only [Value.substLifetimes]; exact .var rfl
  | symbolic h₀ => subst h₀; simp only [Value.substLifetimes]; exact .symbolic rfl
  | bot h₀ => subst h₀; simp only [Value.substLifetimes]; exact .bot rfl
  | tuple h₀ _ ih =>
    subst h₀
    simp only [Value.substLifetimes]
    exact .tuple rfl (fun i hi => by simpa only [List.getElem_map] using ih i (by simpa using hi))
  | adtDead h₀ hdead hfg =>
    subst h₀
    have hdead' := hhd hdead
    have hfg' := hf hfg
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename] at hdead' hfg' ⊢
    exact .adtDead rfl hdead' hfg'
  | adt h₀ hclean _ ih =>
    subst h₀
    have hclean' := hnd hclean
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename] at hclean' ⊢
    exact .adt rfl hclean' (fun j hj => by
      simpa only [List.getElem_map] using ih j (by simpa using hj))
  | cons h₀ _ ih =>
    subst h₀
    simp only [Value.substLifetimes]
    exact .cons rfl (fun k hk => by simpa only [List.getElem_map] using ih k (by simpa using hk))
  | box h₀ _ ih =>
    subst h₀
    simp only [Value.substLifetimes]
    exact .box rfl ih
  | mutBorrowDead h₀ hdead hfg =>
    subst h₀
    have hdead' := hhd hdead
    have hfg' := hf hfg
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at hdead' hfg' ⊢
    exact .mutBorrowDead rfl hdead' hfg'
  | mutBorrowLive h₀ hclean _ _ ihp ihc =>
    subst h₀
    have hclean' := hnd hclean
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at hclean' ⊢
    exact .mutBorrowLive rfl hclean' ihp ihc
  | shrBorrowDead h₀ hdead hfg =>
    subst h₀
    have hdead' := hhd hdead
    have hfg' := hf hfg
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at hdead' hfg' ⊢
    exact .shrBorrowDead rfl hdead' hfg'
  | shrBorrowLive h₀ hclean _ ih =>
    subst h₀
    have hclean' := hnd hclean
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at hclean' ⊢
    exact .shrBorrowLive rfl hclean' ih
  | mutLoan h₀ _ ih =>
    subst h₀
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoan rfl ih
  | shrLoan h₀ _ ih =>
    subst h₀
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoan rfl ih
  | fnPtrDead h₀ hdead =>
    subst h₀
    have hdead' := hhd hdead
    rw [Value.substLifetimes_fnPtr] at hdead' ⊢
    exact .fnPtrDead rfl hdead'
  | @fnPtrLive Γ v n C τs τ βs h₀ hclean hfr _ _ ihs ih =>
    subst h₀
    have hclean' := hnd hclean
    rw [Value.substLifetimes_fnPtr] at hclean' ⊢
    refine .fnPtrLive (βs := βs.map ρ) rfl hclean' ?_ (fun k hk => ?_) ?_
    · rw [← Value.substLifetimes_fnPtr]
      exact hfr.substLifetimes_fnPtr ρ
    · have hk' : k < τs.length := by simpa using hk
      rw [List.getElem_map, ← Value.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact ihs k hk'
    · rw [← Value.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact ih
  | resBorrowActivate h₀ hle hdead _ ih =>
    subst h₀
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
    exact .resBorrowActivate rfl (hle.substLifetimes ρ) (hd hdead) ih
  | resBorrowDead h₀ hle hlive hdead hfg =>
    subst h₀
    have hdead' := hhd hdead
    have hfg' := hf hfg
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at hdead' hfg' ⊢
    exact .resBorrowDead rfl (hle.substLifetimes ρ) (hnd' hlive) hdead' hfg'
  | resBorrowLive h₀ hle hlive hclean _ _ ihp ihf =>
    subst h₀
    have hclean' := hnd hclean
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at hclean' ⊢
    exact .resBorrowLive rfl (hle.substLifetimes ρ) (hnd' hlive) hclean' ihp ihf
  | resLoanActivate h₀ hle hdead hfg _ ih =>
    subst h₀
    have hfg' := hf hfg
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at hfg' ih ⊢
    exact .resLoanActivate rfl (hle.substLifetimes ρ) (hd hdead) hfg' ih
  | resLoanLive h₀ hle hlive hclean _ _ _ ihp ihc ihf =>
    subst h₀
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resLoanLive rfl (hle.substLifetimes ρ) (hnd' hlive) (hnd hclean) ihp ihc ihf
  | ifThenElse h₀ _ _ ih₀ ih₁ =>
    subst h₀
    simp only [Value.substLifetimes]
    exact .ifThenElse rfl ih₀ ih₁

end perm

/-- Constraints closed under a binder are closed once opened. -/
theorem LftVarConstraint.closed_openBody_of_closedIn {n : Nat} {βs : List Lifetime}
    (hβ : βs.length = n) {C : List LftVarConstraint}
    (h : ∀ c ∈ C, LftVar.ClosedIn [n] c.shorter ∧ LftVar.ClosedIn [n] c.longer) :
    LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) := by
  intro c hc
  simp only [LftVarConstraint.openBody, LftVarConstraint.openLft, List.mem_map] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  exact ⟨LftVar.LC_openLft (A := []) (by simpa using hβ) (h c₀ hc₀).1,
    LftVar.LC_openLft (A := []) (by simpa using hβ) (h c₀ hc₀).2⟩

/-! ### Closing back ended constraints -/

theorem LftOptConstraint.openBody_closeBody (βs : List Lifetime) (E : List LftOptConstraint) :
    LftVarConstraint.openBody (βs.map some) (LftOptConstraint.closeBody βs E) =
      E.map LftOptConstraint.toVar :=
  LftVarConstraint.openBody_closeBody βs (LftVarConstraint.closed_map_toVar E)

theorem LftOptConstraint.openFree_closeBody (βs : List Lifetime) (E : List LftOptConstraint) :
    LftVarConstraint.openFree (βs.map some) (LftOptConstraint.closeBody βs E) = E := by
  rw [LftVarConstraint.openFree, LftOptConstraint.openBody_closeBody, List.map_map]
  conv_rhs => rw [← List.map_id E]
  refine List.map_congr_left (fun c _ => ?_)
  simp [LftVarConstraint.toFree, LftOptConstraint.toVar, LftVar.toFree?_ofOpt]

open Classical in
/-- Extending a context with constraints weakens the context extended without. -/
theorem Ctx.Le.addLives_extend (Γ : LftCtx) (βs : List Lifetime) (C : List LftOptConstraint) :
    Ctx.Le (Γ.addLives βs) (Γ.extend βs C) := by
  rw [LftCtx.addLives, LftCtx.extend_eq_killSet, LftCtx.extend_eq_killSet]
  refine (Ctx.Le.of_subset ?_ ?_).trans (Ctx.Le.killSet_self _ _)
  · intro c hc
    have hc' := (Finset.mem_filter.mp hc).1
    simp only [LftCtx.extendPre, Finset.mem_union] at hc' ⊢
    rcases hc' with hc' | hc'
    · exact Or.inl hc'
    · simp at hc'
  · intro x hx
    refine .mem (fun hlive => hx ?_)
    have hx' : x ∈ (Γ.extendPre βs []).live := by
      rw [LftCtx.mem_extendPre_live] at hlive ⊢
      exact hlive
    refine Finset.mem_filter.mpr ⟨hx', ?_⟩
    rintro ⟨α, hα, -⟩
    simp [LftCtx.extendKilled] at hα

/-! ### Every fresh choice of opening lifetimes -/

/-- A function pointer closed at `β⃗` does not mention `β⃗`. -/
theorem Value.not_mem_allLifetimes_fnPtr_closeBody {βs : List Lifetime} {β : Lifetime}
    (hβ : β ∈ βs) (n : Nat) (E : List LftOptConstraint) (τs : List Value) (τ : Value) :
    β ∉ (Value.fnPtr n (LftOptConstraint.closeBody βs E) (τs.map (Value.closeBody βs))
      (τ.closeBody βs)).allLifetimes := by
  simp only [Value.allLifetimes, Finset.mem_union, not_or]
  refine ⟨⟨LftVarConstraint.not_mem_lifetimes_closeLft hβ _, fun h => ?_⟩,
    Value.not_mem_allLifetimes_closeLft hβ τ 0⟩
  obtain ⟨τ', hτ', hm⟩ := (Values.mem_foldl_allLifetimes_iff.mp h).resolve_left
    (Finset.notMem_empty β)
  obtain ⟨τ₀, -, rfl⟩ := List.mem_map.mp hτ'
  exact Value.not_mem_allLifetimes_closeLft hβ τ₀ 0 hm

/-- `Fresh` for a union of three sets, from the freshness for the first two and
    the avoidance of the third. -/
theorem Fresh.union_of_not_mem {n : Nat} {βs : List Lifetime} {X Y : Finset Lifetime}
    (h : Fresh n βs X) (hY : ∀ β ∈ βs, β ∉ Y) : Fresh n βs (X ∪ Y) := by
  refine ⟨h.1, h.2.1, ?_⟩
  ext x
  simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_union, Finset.notMem_empty,
    iff_false, not_and, not_or]
  exact fun hx => ⟨h.not_mem hx, hY x hx⟩

/-- **The premises of `End-FnPtr` hold at every fresh choice of opening
    lifetimes** (fresh for the context, the pointer and its ending). -/
theorem Value.EndLifetimes.fnPtr_at {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ₀ out : Value}
    (h : (Value.fnPtr n C τs τ₀).EndLifetimes D Δ Γ out) {βs : List Lifetime}
    (hfr : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ₀).allLifetimes ∪ out.allLifetimes)) :
    ∃ (τs'' : List Value) (τ''₀ : Value) (hlen : τs.length = τs''.length),
      (∀ k (hk : k < τs.length),
        EndLifetimes D Δ (Γ.addLives βs) (τs[k].openBody (βs.map some)) (τs''[k]'(hlen ▸ hk))) ∧
      EndLifetimes D Δ (Γ.addLives βs) (τ₀.openBody (βs.map some)) τ''₀ ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) ∧
      out = .fnPtr n (LftOptConstraint.closeBody βs
          (endConstraints (Γ.addLives βs) (LftVarConstraint.openFree (βs.map some) C)))
        (τs''.map (Value.closeBody βs)) (τ''₀.closeBody βs) := by
  cases h with
  | @fnPtr _ _ _ _ _ _ τ₁₀ _ _ C' _ τs' τs₁ βs₁ h₀ h₁ hfr₁ hΓ' hlen hlen' hends hτs' hend hτ'₀ hC
      hC' =>
    cases h₀
    subst hΓ' hτ'₀ hC' h₁
    have hout : ∀ k (hk : k < τs.length), τs'[k] = τs₁[k].closeBody βs₁ := hτs'
    have hτs'eq : τs' = τs₁.map (Value.closeBody βs₁) :=
      List.ext_getElem (by simp; omega) (fun k hk _ => by
        simp only [List.getElem_map]; exact hout k (by omega))
    subst hτs'eq
    have hfr₁' := hfr₁.union_of_not_mem (Y := (Value.fnPtr n
      (LftOptConstraint.closeBody βs₁
        (endConstraints (Γ.addLives βs₁) (LftVarConstraint.openFree (βs₁.map some) C)))
      (τs₁.map (Value.closeBody βs₁)) (τ₁₀.closeBody βs₁)).allLifetimes)
      (fun β hβ => Value.not_mem_allLifetimes_fnPtr_closeBody hβ n _ _ _)
    obtain ⟨ρ, hβρ, hfix⟩ := hfr₁'.exists_perm hfr
    have hΓρ : Γ.substLifetimes ρ = Γ := LftCtx.substLifetimes_eq_self ρ fun x hx =>
      hfix x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    obtain ⟨hCv, hτsv, hτv⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
      (τs := τs) (τ := τ₀)
    have hfixv : ∀ x ∈ (Value.fnPtr n C τs τ₀).allLifetimes, ρ x = x := fun x hx =>
      hfix x (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have hCρ : LftVarConstraint.substLifetimes ρ C = C :=
      LftVarConstraint.substLifetimes_eq_self fun x hx => hfixv x (hCv x hx)
    have hopen : ∀ x : Value, (∀ y ∈ x.allLifetimes, ρ y = y) →
        (Γ.addLives βs₁).substLifetimes ρ = Γ.addLives βs ∧
        (x.openBody (βs₁.map some)).substLifetimes ρ = x.openBody (βs.map some) := fun x hx =>
      fnPtr_fresh_swap_open hβρ hΓρ (Value.substLifetimes_eq_self hx)
    have houtρ := Value.substLifetimes_eq_self (f := ρ) (τ := Value.fnPtr n
      (LftOptConstraint.closeBody βs₁
        (endConstraints (Γ.addLives βs₁) (LftVarConstraint.openFree (βs₁.map some) C)))
      (τs₁.map (Value.closeBody βs₁)) (τ₁₀.closeBody βs₁))
      (fun x hx => hfix x (Finset.mem_union_right _ hx))
    rw [Value.substLifetimes_fnPtr, endConstraints_closeBody_substLifetimes,
      Value.closeBody_substLifetimes ρ.injective, hΓρ, hCρ, hβρ, List.map_map] at houtρ
    refine ⟨τs₁.map (Value.substLifetimes ρ), τ₁₀.substLifetimes ρ, by simpa using hlen,
      fun k hk => ?_, ?_, ?_, ?_⟩
    · have := (hends k hk).substLifetimes ρ
      rw [(hopen _ fun y hy => hfixv y (hτsv _ (List.getElem_mem hk) y hy)).1,
        (hopen _ fun y hy => hfixv y (hτsv _ (List.getElem_mem hk) y hy)).2] at this
      simpa only [List.getElem_map] using this
    · have := hend.substLifetimes ρ
      rwa [(hopen _ fun y hy => hfixv y (hτv y hy)).1,
        (hopen _ fun y hy => hfixv y (hτv y hy)).2] at this
    · have := LftVarConstraint.closed_openBody_substLifetimes ρ hC
      rwa [hCρ, hβρ] at this
    · rw [← houtρ]
      congr 1
      simp only [List.map_map]
      refine List.map_congr_left (fun x _ => ?_)
      simp only [Function.comp_apply, Value.closeBody_substLifetimes ρ.injective, hβρ]
  | _ => simp only [reduceCtorEq] at *

theorem Value.StrongEndLifetimes.fnPtr_at {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ₀ out : Value}
    (h : (Value.fnPtr n C τs τ₀).StrongEndLifetimes D Δ Γ out)
    (hclean : ¬ (Value.fnPtr n C τs τ₀).HasDeadBorrow D Δ Γ) {βs : List Lifetime}
    (hfr : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ₀).allLifetimes ∪ out.allLifetimes)) :
    ∃ (τs'' : List Value) (τ''₀ : Value) (hlen : τs.length = τs''.length),
      (∀ k (hk : k < τs.length),
        StrongEndLifetimes D Δ (Γ.addLives βs) (τs[k].openBody (βs.map some)) (τs''[k]'(hlen ▸ hk))) ∧
      StrongEndLifetimes D Δ (Γ.addLives βs) (τ₀.openBody (βs.map some)) τ''₀ ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) ∧
      out = .fnPtr n (LftOptConstraint.closeBody βs
          (endConstraints (Γ.addLives βs) (LftVarConstraint.openFree (βs.map some) C)))
        (τs''.map (Value.closeBody βs)) (τ''₀.closeBody βs) := by
  cases h with
  | @fnPtrLive _ _ _ _ _ _ τ₁₀ _ _ C' _ τs' τs₁ βs₁ h₀ h₁ _ hfr₁ hΓ' hlen hlen' hends hτs' hend hτ'₀
      hC hC' =>
    cases h₀
    subst hΓ' hτ'₀ hC' h₁
    have hout : ∀ k (hk : k < τs.length), τs'[k] = τs₁[k].closeBody βs₁ := hτs'
    have hτs'eq : τs' = τs₁.map (Value.closeBody βs₁) :=
      List.ext_getElem (by simp; omega) (fun k hk _ => by
        simp only [List.getElem_map]; exact hout k (by omega))
    subst hτs'eq
    have hfr₁' := hfr₁.union_of_not_mem (Y := (Value.fnPtr n
      (LftOptConstraint.closeBody βs₁
        (endConstraints (Γ.addLives βs₁) (LftVarConstraint.openFree (βs₁.map some) C)))
      (τs₁.map (Value.closeBody βs₁)) (τ₁₀.closeBody βs₁)).allLifetimes)
      (fun β hβ => Value.not_mem_allLifetimes_fnPtr_closeBody hβ n _ _ _)
    obtain ⟨ρ, hβρ, hfix⟩ := hfr₁'.exists_perm hfr
    have hΓρ : Γ.substLifetimes ρ = Γ := LftCtx.substLifetimes_eq_self ρ fun x hx =>
      hfix x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    obtain ⟨hCv, hτsv, hτv⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
      (τs := τs) (τ := τ₀)
    have hfixv : ∀ x ∈ (Value.fnPtr n C τs τ₀).allLifetimes, ρ x = x := fun x hx =>
      hfix x (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have hCρ : LftVarConstraint.substLifetimes ρ C = C :=
      LftVarConstraint.substLifetimes_eq_self fun x hx => hfixv x (hCv x hx)
    have hopen : ∀ x : Value, (∀ y ∈ x.allLifetimes, ρ y = y) →
        (Γ.addLives βs₁).substLifetimes ρ = Γ.addLives βs ∧
        (x.openBody (βs₁.map some)).substLifetimes ρ = x.openBody (βs.map some) := fun x hx =>
      fnPtr_fresh_swap_open hβρ hΓρ (Value.substLifetimes_eq_self hx)
    have houtρ := Value.substLifetimes_eq_self (f := ρ) (τ := Value.fnPtr n
      (LftOptConstraint.closeBody βs₁
        (endConstraints (Γ.addLives βs₁) (LftVarConstraint.openFree (βs₁.map some) C)))
      (τs₁.map (Value.closeBody βs₁)) (τ₁₀.closeBody βs₁))
      (fun x hx => hfix x (Finset.mem_union_right _ hx))
    rw [Value.substLifetimes_fnPtr, endConstraints_closeBody_substLifetimes,
      Value.closeBody_substLifetimes ρ.injective, hΓρ, hCρ, hβρ, List.map_map] at houtρ
    refine ⟨τs₁.map (Value.substLifetimes ρ), τ₁₀.substLifetimes ρ, by simpa using hlen,
      fun k hk => ?_, ?_, ?_, ?_⟩
    · have := (hends k hk).substLifetimes ρ
      rw [(hopen _ fun y hy => hfixv y (hτsv _ (List.getElem_mem hk) y hy)).1,
        (hopen _ fun y hy => hfixv y (hτsv _ (List.getElem_mem hk) y hy)).2] at this
      simpa only [List.getElem_map] using this
    · have := hend.substLifetimes ρ
      rwa [(hopen _ fun y hy => hfixv y (hτv y hy)).1,
        (hopen _ fun y hy => hfixv y (hτv y hy)).2] at this
    · have := LftVarConstraint.closed_openBody_substLifetimes ρ hC
      rwa [hCρ, hβρ] at this
    · rw [← houtρ]
      congr 1
      simp only [List.map_map]
      refine List.map_congr_left (fun x _ => ?_)
      simp only [Function.comp_apply, Value.closeBody_substLifetimes ρ.injective, hβρ]
  | fnPtrDead h₀ _ hdead _ =>
    cases h₀
    exact absurd hdead hclean
  | _ => simp only [reduceCtorEq] at *

/-- **The premises of `StrongEndable-FnPtr` hold at every fresh choice of opening
    lifetimes**, when the pointer uses no dead lifetime. -/
theorem Value.StrongEndable.fnPtr_at {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ₀ : Value}
    (h : (Value.fnPtr n C τs τ₀).StrongEndable D Δ Γ)
    (hclean : ¬ (Value.fnPtr n C τs τ₀).HasDeadBorrow D Δ Γ) {βs : List Lifetime}
    (hfr : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ₀).allLifetimes)) :
    (∀ k (hk : k < τs.length),
      StrongEndable D Δ (Γ.addLives βs) (τs[k].openBody (βs.map some))) ∧
    StrongEndable D Δ (Γ.addLives βs) (τ₀.openBody (βs.map some)) := by
  cases h with
  | fnPtrDead h₀ hdead => cases h₀; exact absurd hdead hclean
  | @fnPtrLive _ _ _ _ _ _ βs₁ h₀ _ hfr₁ hτs hτ =>
    cases h₀
    obtain ⟨ρ, hβ, hΓ, -, hτsρ, hτρ⟩ := fnPtr_fresh_swap hfr₁ hfr
    refine ⟨fun k hk => ?_, ?_⟩
    · have := Value.StrongEndable.substLifetimes ρ (hτs k hk)
      rwa [(fnPtr_fresh_swap_open hβ hΓ (hτsρ _ (List.getElem_mem hk))).1,
        (fnPtr_fresh_swap_open hβ hΓ (hτsρ _ (List.getElem_mem hk))).2] at this
    · have := Value.StrongEndable.substLifetimes ρ hτ
      rwa [(fnPtr_fresh_swap_open hβ hΓ hτρ).1, (fnPtr_fresh_swap_open hβ hΓ hτρ).2] at this
  | _ => simp only [reduceCtorEq] at *

end BorrowCheck.BC

end
