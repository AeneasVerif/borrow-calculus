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

theorem EnvWrite.read_written
    {Ω Ω' : Env} {π : Path} {v : Value}
    (hwrite : EnvWrite Ω π v Ω') :
    EnvRead Ω' π v := by
  cases hwrite with
  | base hlook hwriteValue hΩ =>
      subst hΩ
      exact EnvRead.base
        (Env.lookup_update_self hlook)
        (Write.readback hwriteValue)

theorem Value.AllLive.read {Γ : LftCtx} {w r : Value}
    {P : PathElems} (hal : Value.AllLive Γ w)
    (hr : Read w P r) : Value.AllLive Γ r :=
  Value.AllValidLifetimes.read hal hr

inductive WriteRead : Value → PathElems → Value → Prop where
  | base : ∀ {v out : Value} {Pi : PathElems},
      Pi = [] → out = v → WriteRead v Pi out
  | derefBox : ∀ {v inner out : Value} {Pi Q : PathElems},
      v = .box inner → Pi = .deref :: Q →
      WriteRead inner Q out → WriteRead v Pi out
  | derefMutBorrow : ∀ {v current out : Value}
      {Pi Q : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p current →
      Pi = .deref :: Q →
      WriteRead current Q out → WriteRead v Pi out
  | shrLoan : ∀ {v inner out : Value} {Pi Q : PathElems}
      {ℓ : LoanId} {α : Option Lifetime},
      v = .shrLoan ℓ α inner → Pi = .loan :: Q →
      WriteRead inner Q out → WriteRead v Pi out
  | fakeMutLoan : ∀ {v inner out : Value} {Pi Q : PathElems}
      {α : Option Lifetime},
      v = .fakeMutLoan α inner → Pi = .loan :: Q →
      WriteRead inner Q out → WriteRead v Pi out
  | virtualBottom : ∀ {v inner out : Value}
      {Pi Q : PathElems} {τ : BC.Value},
      v = .bot (some inner) τ → Pi = .bot :: Q →
      WriteRead inner Q out → WriteRead v Pi out
  | fieldFst : ∀ {v left right out : Value} {Pi Q : PathElems},
      v = .pair left right → Pi = .fst :: Q →
      WriteRead left Q out → WriteRead v Pi out
  | fieldSnd : ∀ {v left right out : Value} {Pi Q : PathElems},
      v = .pair left right → Pi = .snd :: Q →
      WriteRead right Q out → WriteRead v Pi out

theorem WriteRead.toRead {v out : Value} {Pi : PathElems}
    (hread : WriteRead v Pi out) : Read v Pi out := by
  induction hread with
  | base hPi hout => exact .base hPi hout
  | derefBox hv hPi hinner ih => exact .derefBox hv hPi ih
  | derefMutBorrow hv hPi hinner ih =>
      exact .derefMutBorrow hv hPi ih
  | shrLoan hv hPi hinner ih => exact .shrLoan hv hPi ih
  | fakeMutLoan hv hPi hinner ih => exact .fakeMutLoan hv hPi ih
  | virtualBottom hv hPi hinner ih => exact .bot hv hPi ih
  | fieldFst hv hPi hinner ih => exact .fieldFst hv hPi ih
  | fieldSnd hv hPi hinner ih => exact .fieldSnd hv hPi ih

theorem WriteRead.split {v₀ v₂ : Value} {P₀ P₁ : PathElems}
    (hread : WriteRead v₀ (P₀ ++ P₁) v₂) :
    ∃ v₁, WriteRead v₀ P₀ v₁ ∧ WriteRead v₁ P₁ v₂ := by
  induction P₀ generalizing v₀ with
  | nil => exact ⟨v₀, .base rfl rfl, hread⟩
  | cons e P ih =>
      cases hread with
      | base hP hv => simp at hP
      | derefBox hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .derefBox hv rfl hleft, hright⟩
      | derefMutBorrow hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .derefMutBorrow hv rfl hleft, hright⟩
      | shrLoan hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .shrLoan hv rfl hleft, hright⟩
      | fakeMutLoan hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .fakeMutLoan hv rfl hleft, hright⟩
      | virtualBottom hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .virtualBottom hv rfl hleft, hright⟩
      | fieldFst hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .fieldFst hv rfl hleft, hright⟩
      | fieldSnd hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .fieldSnd hv rfl hleft, hright⟩

theorem placeEval_writeRead {Γ : LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : BC.Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') :
    k = .mut ∨ k = .noShrDeref →
      ∃ Pi : PathElems,
        π' = ⟨π.pos, π.projs ++ Pi⟩ ∧ WriteRead v Pi v' := by
  induction h with
  | base hP hv =>
      intro _
      subst hv
      exact ⟨[], by simp, .base rfl rfl⟩
  | @derefBox π π' v v₀ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨.deref :: Pi, by
        rw [hπ]
        simp [List.append_assoc],
        .derefBox hv rfl hread⟩
  | @derefMutBorrow π π' v v_c v' ℓ α₀ α τ_p P Q k
      hv hP _ _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨.deref :: Pi, by
        rw [hπ]
        simp [List.append_assoc],
        .derefMutBorrow hv rfl hread⟩
  | derefMutBorrowDerefCapa _ _ hkcap _ _ _ =>
      intro hk
      rcases hk with rfl | rfl
      · simp at hkcap
      · simp at hkcap
  | derefShrBorrow _ _ _ hallow _ _ =>
      intro hk
      rcases hk with rfl | rfl
      · simp at hallow
      · simp at hallow
  | enterDeadMutBorrow _ hallow _ _ =>
      intro hk
      rcases hk with rfl | rfl
      · simp at hallow
      · simp at hallow
  | enterDeadShrBorrow _ hallow _ _ =>
      intro hk
      rcases hk with rfl | rfl
      · simp at hallow
      · simp at hallow
  | @enterSharedLoan π π' v v₀ v' ℓ α P k hv hkne _ ih =>
      intro hk
      rcases hk with rfl | rfl
      · exact (hkne rfl).elim
      · obtain ⟨Pi, hπ, hread⟩ := ih (Or.inr rfl)
        exact ⟨.loan :: Pi, by
          rw [hπ]
          simp [List.append_assoc],
          .shrLoan hv rfl hread⟩
  | enterVirtualMutLoan _ hallow _ _ =>
      intro hk
      rcases hk with rfl | rfl
      · simp at hallow
      · simp at hallow
  | @enterFakeMutLoan π π' v v₀ v' α P k hv _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨.loan :: Pi, by
        rw [hπ]
        simp [List.append_assoc],
        .fakeMutLoan hv rfl hread⟩
  | @enterVirtualBottom π π' v v₀ v' τ P k hv _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨.bot :: Pi, by
        rw [hπ]
        simp [List.append_assoc],
        .virtualBottom hv rfl hread⟩
  | @fieldFst π π' v v₁ v₂ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨.fst :: Pi, by
        rw [hπ]
        simp [List.append_assoc],
        .fieldFst hv rfl hread⟩
  | @fieldSnd π π' v v₁ v₂ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨.snd :: Pi, by
        rw [hπ]
        simp [List.append_assoc],
        .fieldSnd hv rfl hread⟩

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
  | @enterFakeMutLoan π π' v v₀ v' α P k hv _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.loan :: Pi, ?_, .fakeMutLoan hv rfl hread⟩
      rw [hπ]
      simp [List.append_assoc]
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
