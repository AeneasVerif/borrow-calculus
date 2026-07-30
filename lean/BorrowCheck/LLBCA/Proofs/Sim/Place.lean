/-
  BorrowCheck.LLBCA.Proofs.Sim.Place — Reusable place, write-existence, liveness, and moveability
  infrastructure.

  Provides:
  * `read_write_exists` — a value readable along a path can be written along it.
  * `placeEval_mut_read` — a `.mut` place evaluation corresponds to a structural `Read` on the
    starting value (no environment jump under `.mut`).
  * `writeExists_of_place` — from a `.mut` `Place`, an `EnvWrite` of any new value exists at the
    accessed path.
  * `moveable_transfer` — under liveness, a value whose BC type is moveable is itself moveable.
-/
import BorrowCheck.LLBCA.Proofs.Sim.TypeInversion
import BorrowCheck.BC.Proofs.Subtyping

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

/-! ### Write existence along a readable path -/

/-- A value readable along `P` can be written along `P` with any new value. -/
theorem read_write_exists {v r : Value} {P : PathElems} (h : Read v P r) :
    ∀ nv, ∃ out, Write v P nv out := by
  induction h with
  | base hp hv => intro nv; exact ⟨nv, Write.base hp rfl⟩
  | derefBox hv hp _ ih =>
      intro nv; obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, Write.derefBox hv hp rfl hw⟩
  | derefMutBorrow hv hp _ ih =>
      intro nv; obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, Write.derefMutBorrow hv hp rfl hw⟩
  | virtualMutLoan hv hp _ ih =>
      intro nv; obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, Write.virtualMutLoan hv hp rfl hw⟩
  | bot hv hp _ ih =>
      intro nv; obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, Write.bot hv hp rfl hw⟩
  | shrLoan hv hp _ ih =>
      intro nv; obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, Write.shrLoan hv hp rfl hw⟩
  | fieldFst hv hp _ ih =>
      intro nv; obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, Write.fieldFst hv hp rfl hw⟩
  | fieldSnd hv hp _ ih =>
      intro nv; obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, Write.fieldSnd hv hp rfl hw⟩

/-- Reading a sub-value of an all-live value yields an all-live value. -/
theorem Value.AllLive.read {Γ : LftCtx} {w r : Value} {P : PathElems}
    (hal : Value.AllLive Γ w) (hr : Read w P r) : Value.AllLive Γ r := by
  induction hr with
  | base _ hv => subst hv; exact hal
  | derefBox he0 _ _ ih => subst he0; exact ih hal
  | derefMutBorrow he0 _ _ ih => subst he0; exact ih hal.2.2
  | virtualMutLoan he0 _ _ ih => subst he0; exact ih hal.2.2.1
  | bot he0 _ _ ih => subst he0; exact ih hal
  | shrLoan he0 _ _ ih => subst he0; exact ih hal.2
  | fieldFst he0 _ _ ih => subst he0; exact ih hal.1
  | fieldSnd he0 _ _ ih => subst he0; exact ih hal.2

/-! ### `.mut` place evaluation is a structural read -/

/-- Under `.mut`, place evaluation performs no environment jump, so it corresponds to a `Read`
    of the accessed value along the produced path suffix. -/
theorem placeEval_mut_read {Γ : LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : BC.Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') :
    k = .mut → ∃ Pi : PathElems, π' = ⟨π.pos, π.projs ++ Pi⟩ ∧ Read v Pi v' := by
  induction h with
  | base hP hv =>
      intro _
      refine ⟨[], ?_, ?_⟩
      · subst hv; simp
      · subst hv; exact Read.base rfl rfl
  | @derefBox π π' v v₀ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.deref :: Pi, ?_, ?_⟩
      · rw [hπ]; simp [List.append_assoc]
      · exact Read.derefBox hv rfl hread
  | @derefMutBorrow π π' v v_c v' ℓ α τ_p P Q k hv hP _ _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.deref :: Pi, ?_, ?_⟩
      · rw [hπ]; simp [List.append_assoc]
      · exact Read.derefMutBorrow hv rfl hread
  | derefMutBorrowDerefCapa _ _ hkcap _ _ _ _ =>
      intro hk
      rw [hk] at hkcap
      cases hkcap
  | derefShrBorrow _ _ _ hallow _ _ =>
      intro hk
      subst hk
      rcases hallow with h | ⟨β, h, _⟩
      · cases h
      · cases h
  | enterSharedLoan _ hkne _ _ => intro hk; exact absurd hk hkne
  | enterVirtualMutLoan _ hallow _ _ =>
      intro hk
      subst hk
      rcases hallow with h | ⟨β, h⟩
      · cases h
      · cases h
  | @enterVirtualBottom π π' v v₀ v' τ P k hv _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.bot :: Pi, ?_, Read.bot hv rfl hread⟩
      rw [hπ]
      simp [List.append_assoc]
  | @fieldFst π π' v v₁ v₂ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.fst :: Pi, ?_, ?_⟩
      · rw [hπ]; simp [List.append_assoc]
      · exact Read.fieldFst hv rfl hread
  | @fieldSnd π π' v v₁ v₂ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.snd :: Pi, ?_, ?_⟩
      · rw [hπ]; simp [List.append_assoc]
      · exact Read.fieldSnd hv rfl hread

/-- From a `.mut` `Place` reaching value `v` at path `⟨i, Pi⟩`, an `EnvWrite` of any new value
    exists at that path. -/
theorem writeExists_of_place {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {i : Nat} {Pi : PathElems}
    (h : Place Γ Ω p .mut v ⟨i, Pi⟩) :
    ∀ nv, ∃ Ω', EnvWrite Ω ⟨i, Pi⟩ nv Ω' := by
  intro nv
  cases h with
  | base hfind hlook hpe =>
      obtain ⟨Pi', hπ, hread⟩ := placeEval_mut_read hpe rfl
      simp only [Path.mk.injEq, List.nil_append] at hπ
      obtain ⟨hpos, hPi⟩ := hπ
      subst hpos; subst hPi
      obtain ⟨out, hw⟩ := read_write_exists hread nv
      exact ⟨_, EnvWrite.base hlook hw rfl⟩

/-! ### Moveability transfer -/

/-- `ToBC` preserves moveability: a value and its BC image have the same moveability. -/
theorem toBC_isMoveable {v : Value} {τ_v : BC.Value} (h : ToBC v τ_v) :
    v.isMoveable = τ_v.isMoveable := by
  induction h with
  | lit hv hτ => subst hv; subst hτ; rfl
  | pair hv hτ _ _ ih₁ ih₂ =>
      subst hv; subst hτ; simp only [Value.isMoveable, BC.Value.isMoveable, ih₁, ih₂]
  | mutLoan hv hτ => subst hv; subst hτ; rfl
  | mutBorrow hv _ hτ _ => subst hv; subst hτ; rfl
  | virtualMutLoan hv hτ => subst hv; subst hτ; rfl
  | shrLoan hv _ hτ _ => subst hv; subst hτ; rfl
  | shrBorrow hv hτ => subst hv; subst hτ; rfl
  | box hv _ hτ _ => subst hv; subst hτ; rfl
  | bot hv hτ => subst hv; subst hτ; rfl

/-- `ToBC` maps a live value to a BC type all of whose lifetimes are live. -/
theorem toBC_allLive {Γ : LftCtx} {v : Value} {τ_v : BC.Value}
    (hal : Value.AllLive Γ v) (h : ToBC v τ_v) : BCValueAllLive Γ τ_v := by
  induction h with
  | lit _ hτ => subst hτ; trivial
  | pair hv hτ _ _ ih₁ ih₂ =>
      subst hv; subst hτ
      simp only [Value.AllLive] at hal
      exact ⟨ih₁ hal.1, ih₂ hal.2⟩
  | mutLoan hv hτ =>
      subst hv
      subst hτ
      simp only [Value.AllLive] at hal
      exact ⟨hal.2.1, hal.2.2.2⟩
  | mutBorrow hv _ hτ ih =>
      subst hv; subst hτ
      simp only [Value.AllLive] at hal
      exact ⟨hal.1, hal.2.1, ih hal.2.2⟩
  | virtualMutLoan hv hτ =>
      subst hv; subst hτ
      simp only [Value.AllLive] at hal
      exact ⟨hal.2.1, hal.2.2.2.2⟩
  | shrLoan hv _ hτ ih =>
      subst hv; subst hτ
      simp only [Value.AllLive] at hal
      exact ⟨hal.1, ih hal.2⟩
  | shrBorrow hv hτ =>
      subst hv; subst hτ; simp only [Value.AllLive] at hal; exact hal
  | box hv _ hτ ih =>
      subst hv; subst hτ; simp only [Value.AllLive] at hal; exact ih hal
  | bot hv hτ => subst hv; subst hτ; trivial

/-- Backward preservation of moveability along BC subtyping, under liveness: if `τ_v ≤ τ`, all
    lifetimes in `τ_v` are live, and `τ` is moveable, then `τ_v` is moveable. Liveness rules out
    the dead-lifetime loan-forgetting rules that would let a loan subtype a moveable type. -/
theorem forgettable_moveable {Γ : LftCtx} {τ : BC.Value}
    (h : BC.Forgettable Γ none τ) (hal : BCValueAllLive Γ τ)
    (hwf : LftCtxWellFormed Γ) : τ.isMoveable = true := by
  have key : ∀ n, ∀ {τ : BC.Value}, BC.Forgettable Γ none τ →
      BCValueAllLive Γ τ → sizeOf τ < n → τ.isMoveable = true := by
    intro n
    induction n with
    | zero => intro _ _ hlt; omega
    | succ n ih =>
      intro τ h hal hlt
      cases h with
      | box hv _ => subst hv; rfl
      | pair hv h₁ h₂ =>
          subst hv
          simp only [BCValueAllLive] at hal
          simp only [BC.Value.isMoveable, Bool.and_eq_true]
          exact ⟨ih h₁ hal.1 (by simp_all; omega),
            ih h₂ hal.2 (by simp_all; omega)⟩
      | lit hv => subst hv; rfl
      | mutBorrow hv _ _ => subst hv; rfl
      | shrBorrow hv => subst hv; rfl
      | mutLoanOuter hv _ hdead =>
          subst hv
          exact absurd hal.1 (lftDead_not_live hwf hdead)
      | shrLoanOuter hv _ hdead =>
          subst hv
          exact absurd hal.1 (lftDead_not_live hwf hdead)
      | bot hv => subst hv; rfl
  exact key (sizeOf τ + 1) h hal (Nat.lt_succ_self _)

theorem bc_subtype_moveable {Γ : LftCtx} {τ_v τ : BC.Value} (hsub : BC.Subtype Γ τ_v τ) :
    BCValueAllLive Γ τ_v → LftCtxWellFormed Γ → τ.isMoveable = true → τ_v.isMoveable = true := by
  intro hal hwf hmv
  have key : ∀ n, ∀ {τ_v τ : BC.Value}, BC.Subtype Γ τ_v τ →
      BCValueAllLive Γ τ_v → LftCtxWellFormed Γ →
      τ.isMoveable = true → sizeOf τ_v + sizeOf τ < n →
      τ_v.isMoveable = true := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ hlt; omega
    | succ n ih =>
      intro τ_v τ hsub hal hwf hmv hlt
      cases hsub with
      | refl h => rw [h]; exact hmv
      | mutBorrow hv _ _ _ _ => subst hv; rfl
      | shrBorrow hv _ _ _ => subst hv; rfl
      | box hv _ _ => subst hv; rfl
      | pair hv₀ hv₁ h₁ h₂ =>
          subst hv₀; subst hv₁
          simp only [BCValueAllLive] at hal
          simp only [BC.Value.isMoveable, Bool.and_eq_true] at hmv ⊢
          exact ⟨ih h₁ hal.1 hwf hmv.1 (by simp_all; omega),
            ih h₂ hal.2 hwf hmv.2 (by simp_all; omega)⟩
      | bot hv _ hforget _ =>
          subst hv
          exact forgettable_moveable hforget hal hwf
      | mutBorrowDeadRight _ _ hforget _ =>
          exact forgettable_moveable hforget hal hwf
      | shrBorrowDeadRight _ _ hforget _ =>
          exact forgettable_moveable hforget hal hwf
      | mutLoan _ hv₁ _ _ =>
          rw [hv₁] at hmv
          simp [BC.Value.isMoveable] at hmv
      | shrLoan _ hv₁ _ _ =>
          rw [hv₁] at hmv
          simp [BC.Value.isMoveable] at hmv
      | mutLoanRight _ hv₁ _ =>
          rw [hv₁] at hmv
          simp [BC.Value.isMoveable] at hmv
      | shrLoanRight _ hv₁ _ =>
          rw [hv₁] at hmv
          simp [BC.Value.isMoveable] at hmv
      | mutLoanDeadLeft hv₀ _ hdead _ =>
          subst hv₀
          exact absurd hal.1 (lftDead_not_live hwf hdead)
      | shrLoanDeadLeft hv₀ _ hdead _ =>
          subst hv₀
          exact absurd hal.1 (lftDead_not_live hwf hdead)
  exact key (sizeOf τ_v + sizeOf τ + 1) hsub hal hwf hmv
    (Nat.lt_succ_self _)

/-
  induction hsub with
  | refl h => intro _ _ hmv; rw [h]; exact hmv
  | mutBorrow hv₀ _ _ _ _ => intro _ _ _; subst hv₀; rfl
  | shrBorrow hv₀ _ _ _ => intro _ _ _; subst hv₀; rfl
  | box hv₀ _ _ => intro _ _ _; subst hv₀; rfl
  | pair hv₀ hv₁ _ _ ih₁ ih₂ =>
      intro hal hwf hmv; subst hv₀; subst hv₁
      simp only [BCValueAllLive] at hal
      simp only [BC.Value.isMoveable, Bool.and_eq_true] at hmv ⊢
      exact ⟨ih₁ hal.1 hwf hmv.1, ih₂ hal.2 hwf hmv.2⟩
  | boxBot hv₀ _ _ _ _ => intro _ _ _; subst hv₀; rfl
  | pairBot hv₀ _ _ _ _ ih₁ ih₂ =>
      intro hal hwf _; subst hv₀
      simp only [BCValueAllLive] at hal
      simp only [BC.Value.isMoveable, Bool.and_eq_true]
      exact ⟨ih₁ hal.1 hwf rfl, ih₂ hal.2 hwf rfl⟩
  | litBot hv₀ _ _ => intro _ _ _; subst hv₀; rfl
  | mutBorrowBot hv₀ _ _ _ _ => intro _ _ _; subst hv₀; rfl
  | shrBorrowBot hv₀ _ _ => intro _ _ _; subst hv₀; rfl
  | botBot hv₀ _ _ => intro _ _ _; subst hv₀; rfl
  | mutLoan _ hv₁ _ _ => intro _ _ hmv; rw [hv₁] at hmv; simp [BC.Value.isMoveable] at hmv
  | shrLoan _ hv₁ _ _ => intro _ _ hmv; rw [hv₁] at hmv; simp [BC.Value.isMoveable] at hmv
  | mutLoanRight hv₀ hv₁ _ => intro _ _ hmv; rw [hv₁] at hmv; simp [BC.Value.isMoveable] at hmv
  | shrLoanRight hv₀ hv₁ _ => intro _ _ hmv; rw [hv₁] at hmv; simp [BC.Value.isMoveable] at hmv
  | mutLoanDeadLeft hv₀ _ hdead _ =>
      intro hal hwf _; subst hv₀
      simp only [BCValueAllLive] at hal
      exact absurd hal.1 (lftDead_not_live hwf hdead)
  | shrLoanDeadLeft hv₀ _ hdead _ =>
      intro hal hwf _; subst hv₀
      simp only [BCValueAllLive] at hal
      exact absurd hal.1 (lftDead_not_live hwf hdead)

-/

/-- A live value whose BC type is moveable is itself moveable. -/
theorem moveable_transfer {Γ : LftCtx} {Ω : Env}
    {v : Value} {τ : BC.Value}
    (hwf : LftCtxWellFormed Γ) (hal : Value.AllLive Γ v)
    (hty : HasType Γ Ω v τ) (hmv : τ.isMoveable = true) :
    v.isMoveable = true := by
  -- TEMPORARY: the former proof converted `HasType` to canonical BC
  -- subtyping. That conversion is false under the current mutable-borrow
  -- future/promise split, so this needs a direct structural LLBCα proof.
  sorry
/-
  obtain ⟨τ_v, hto, hsub⟩ := hty
  rw [toBC_isMoveable hto]
  exact bc_subtype_moveable hsub (toBC_allLive hal hto) hwf hmv
-/

/-! ### Invariant preservation under a move (write `⊥`, hold the value) -/

/-- `⊥(τ_v)` (an LLBC^α bottom value) has BC type `⊥(τ)` whenever `τ_v ≤ τ`. Uses the
    `Subtype-Bot-Bot` rule (bottoms are interchangeable up to compatibility). -/
theorem hasType_bot_bot {Γ : LftCtx} {Ω : Env}
    {τ_v τ : BC.Value}
    (hsub : BC.Subtype Γ τ_v τ) :
    HasType Γ Ω (.bot none τ_v) (.bot τ) :=
  .intro
    (.botBotEmpty rfl rfl hsub.toCompat)
    (ToBC.bot rfl rfl)


end BorrowCheck.LLBCA
