import BorrowCheck.LLBCA.Proofs.Sim.TypeInversion
import BorrowCheck.BC.Proofs.Subtyping

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

theorem read_write_exists {v r : Value} {P : PathElems}
    (h : Read v P r) : ∀ nv, ∃ out, Write v P nv out := by
  induction h with
  | base hp hv =>
      intro nv
      exact ⟨nv, .base hp rfl⟩
  | derefBox hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .derefBox hv hp rfl hw⟩
  | derefMutBorrow hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .derefMutBorrow hv hp rfl hw⟩
  | deadMutBorrow hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .deadMutBorrow hv hp rfl hw⟩
  | deadShrBorrow hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .deadShrBorrow hv hp rfl hw⟩
  | virtualMutLoan hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .virtualMutLoan hv hp rfl hw⟩
  | fakeMutLoan hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .fakeMutLoan hv hp rfl hw⟩
  | bot hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .bot hv hp rfl hw⟩
  | shrLoan hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .shrLoan hv hp rfl hw⟩
  | fieldFst hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .fieldFst hv hp rfl hw⟩
  | fieldSnd hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .fieldSnd hv hp rfl hw⟩

theorem Value.AllLive.read {Γ : LftCtx} {w r : Value}
    {P : PathElems} (hal : Value.AllLive Γ w)
    (hr : Read w P r) : Value.AllLive Γ r :=
  Value.AllValidLifetimes.read hal hr

theorem placeEval_mut_read {Γ : LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : BC.Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') :
    k = .mut →
      ∃ Pi : PathElems,
        π' = ⟨π.pos, π.projs ++ Pi⟩ ∧ Read v Pi v' := by
  induction h with
  | base hP hv =>
      intro _
      refine ⟨[], ?_, ?_⟩
      · subst hv
        simp
      · subst hv
        exact .base rfl rfl
  | @derefBox π π' v v₀ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.deref :: Pi, ?_, .derefBox hv rfl hread⟩
      rw [hπ]
      simp [List.append_assoc]
  | @derefMutBorrow π π' v v_c v' ℓ α₀ α τ_p P Q k
      hv hP _ _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.deref :: Pi, ?_, .derefMutBorrow hv rfl hread⟩
      rw [hπ]
      simp [List.append_assoc]
  | derefMutBorrowDerefCapa _ _ hkcap _ _ _ =>
      intro hk
      rw [hk] at hkcap
      cases hkcap
  | derefShrBorrow _ _ _ hk _ _ =>
      intro hmut
      subst hmut
      rcases hk with hk | ⟨β, hk, _⟩
      · cases hk
      · cases hk
  | enterDeadMutBorrow _ hk _ _ =>
      intro hmut
      subst hmut
      rcases hk with hk | ⟨β, hk⟩
      · cases hk
      · cases hk
  | enterDeadShrBorrow _ hk _ _ =>
      intro hmut
      subst hmut
      rcases hk with hk | ⟨β, hk⟩
      · cases hk
      · cases hk
  | enterSharedLoan _ hk _ _ =>
      intro hmut
      exact absurd hmut hk
  | enterVirtualMutLoan _ hk _ _ =>
      intro hmut
      subst hmut
      rcases hk with hk | ⟨β, hk⟩
      · cases hk
      · cases hk
  | enterFakeMutLoan _ hk _ _ =>
      intro hmut
      subst hmut
      rcases hk with hk | ⟨β, hk⟩
      · cases hk
      · cases hk
  | @enterVirtualBottom π π' v v₀ v' τ P k hv _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.bot :: Pi, ?_, .bot hv rfl hread⟩
      rw [hπ]
      simp [List.append_assoc]
  | @fieldFst π π' v v₁ v₂ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.fst :: Pi, ?_, .fieldFst hv rfl hread⟩
      rw [hπ]
      simp [List.append_assoc]
  | @fieldSnd π π' v v₁ v₂ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.snd :: Pi, ?_, .fieldSnd hv rfl hread⟩
      rw [hπ]
      simp [List.append_assoc]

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
      subst hpos
      subst hPi
      obtain ⟨out, hw⟩ := read_write_exists hread nv
      exact ⟨_, .base hlook hw rfl⟩

theorem toBC_isMoveable {v : Value} {τ_v : BC.Value}
    (h : ToBC v τ_v) : v.isMoveable = τ_v.isMoveable := by
  induction h with
  | lit hv hτ =>
      subst hv
      subst hτ
      rfl
  | pair hv hτ _ _ ih₁ ih₂ =>
      subst hv
      subst hτ
      simp only [Value.isMoveable, BC.Value.isMoveable, ih₁, ih₂]
  | mutLoan hv hτ =>
      subst hv
      subst hτ
      rfl
  | mutBorrow hv _ hτ _ =>
      subst hv
      subst hτ
      rfl
  | deadMutBorrow hv hτ =>
      subst hv
      subst hτ
      rfl
  | virtualMutLoan hv hτ =>
      subst hv
      subst hτ
      rfl
  | fakeMutLoan hv _ hτ _ =>
      subst hv
      subst hτ
      rfl
  | shrLoan hv _ hτ _ =>
      subst hv
      subst hτ
      rfl
  | shrBorrow hv hτ =>
      subst hv
      subst hτ
      rfl
  | deadShrBorrow hv hτ =>
      subst hv
      subst hτ
      rfl
  | box hv _ hτ _ =>
      subst hv
      subst hτ
      rfl
  | bot hv hτ =>
      subst hv
      subst hτ
      rfl

theorem latestFuture_allLive {Γ : LftCtx} {τ_f : BC.Value}
    {τs : List BC.Value}
    (hbase : BC.Value.AllLive Γ τ_f)
    (hseq : ∀ τ ∈ τs, BC.Value.AllLive Γ τ) :
    BC.Value.AllLive Γ (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil =>
      exact hbase
  | cons τ τs ih =>
      apply ih (hseq τ (by simp))
      intro τ' hτ'
      exact hseq τ' (by simp [hτ'])

theorem toBC_allLive {Γ : LftCtx} {v : Value} {τ_v : BC.Value}
    (hal : Value.AllLive Γ v) (h : ToBC v τ_v) :
    BCValueAllLive Γ τ_v := by
  induction h with
  | lit _ hτ =>
      subst hτ
      trivial
  | pair hv hτ _ _ ih₁ ih₂ =>
      subst hv
      subst hτ
      exact ⟨ih₁ hal.1, ih₂ hal.2⟩
  | mutLoan hv hτ =>
      subst hv
      subst hτ
      exact ⟨hal.2.1, latestFuture_allLive hal.2.2.1 hal.2.2.2⟩
  | mutBorrow hv _ hτ ih =>
      subst hv
      subst hτ
      exact ⟨hal.2.1, hal.2.2.1, ih hal.2.2.2⟩
  | deadMutBorrow hv hτ =>
      rename_i α τ_p τ_c v_inner
      subst hv
      subst hτ
      cases v_inner with
      | none => exact ⟨hal.1, hal.2.1, hal.2.2⟩
      | some v_inner => exact ⟨hal.1, hal.2.1, hal.2.2.1⟩
  | virtualMutLoan hv hτ =>
      subst hv
      subst hτ
      exact ⟨hal.2.1,
        latestFuture_allLive hal.2.2.2.1 hal.2.2.2.2⟩
  | fakeMutLoan hv _ hτ ih =>
      subst hv
      subst hτ
      exact ⟨hal.1, ih hal.2⟩
  | shrLoan hv _ hτ ih =>
      subst hv
      subst hτ
      exact ⟨hal.1, ih hal.2⟩
  | shrBorrow hv hτ =>
      subst hv
      subst hτ
      exact ⟨hal.2.2.1, hal.2.2.2⟩
  | deadShrBorrow hv hτ =>
      rename_i α τ_b v_inner
      subst hv
      subst hτ
      cases v_inner with
      | none => exact ⟨hal.1, hal.2⟩
      | some v_inner => exact ⟨hal.1, hal.2.1⟩
  | box hv _ hτ ih =>
      subst hv
      subst hτ
      exact ih hal
  | bot hv hτ =>
      subst hv
      subst hτ
      trivial

theorem hasType_bot_bot {Γ : LftCtx} {τ_v τ : BC.Value}
    (hsub : BC.Subtype Γ τ_v τ) :
    HasType Γ (.bot none τ_v) (.bot τ) := by
  refine ⟨.bot τ_v, ToBC.bot rfl rfl, ?_⟩
  exact BC.Subtype.bot rfl rfl (.bot rfl)
    (BC.Compat.symm (BC.Compat.bot rfl hsub.toCompat))

end BorrowCheck.LLBCA

