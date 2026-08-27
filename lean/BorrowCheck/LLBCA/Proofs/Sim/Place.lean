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
  | var hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .var hv hp rfl hw⟩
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
  | cyclicMutBorrow hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .cyclicMutBorrow hv hp rfl hw⟩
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
  | fieldTuple hv hlookup hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .fieldTuple hv hlookup hp rfl hw⟩
  | fieldAdt hv hlookup hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .fieldAdt hv hlookup hp rfl hw⟩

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
  | fieldTuple : ∀ {v v_i out : Value} {vs : List Value}
      {i : Nat} {Pi Q : PathElems},
      v = .tuple vs → vs[i]? = some v_i →
      Pi = .field i :: Q →
      WriteRead v_i Q out → WriteRead v Pi out
  | fieldAdt : ∀ {v v_i out : Value} {T : String} {n? : Option Nat}
      {cons : Bool} {αs : List (Option Lifetime)}
      {τs : List BC.Value} {vs : List Value}
      {i : Nat} {Pi Q : PathElems},
      v = .adt T n? cons αs τs vs → vs[i]? = some v_i →
      Pi = .field i :: Q →
      WriteRead v_i Q out → WriteRead v Pi out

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
  | fieldTuple hv hlookup hPi hinner ih =>
      exact .fieldTuple hv hlookup hPi ih
  | fieldAdt hv hlookup hPi hinner ih =>
      exact .fieldAdt hv hlookup hPi ih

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
      | fieldTuple hv hlookup hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .fieldTuple hv hlookup rfl hleft, hright⟩
      | fieldAdt hv hlookup hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .fieldAdt hv hlookup rfl hleft, hright⟩

/-- The root a `mut`/`noShrDeref` place evaluation ends up in: either the
    starting value itself, or — after `PlaceProj-CyclicMutableLoan` jumped to the
    matching cyclic mutable borrow — some other environment-reachable value.

    `PlaceProj-CyclicMutableLoan` carries no capability guard (the place holding
    a cyclic mutable loan must stay writable through to the value parked in its
    borrow), so unlike `PlaceProj-Deref-SharedBorrow` it is *not* excluded at
    `mut`, and a mutable place evaluation genuinely need not stay in its own
    root. -/
def PlaceRoot (Ω : Env) (π : Path) (v : Value) (π₀ : Path) (v₀ : Value) : Prop :=
  (π₀ = π ∧ v₀ = v) ∨ EnvRead Ω π₀ v₀

theorem placeEval_writeRead {Γ : LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : BC.Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') :
    k = .mut ∨ k = .noShrDeref →
      ∃ (π₀ : Path) (v₀ : Value) (Pi : PathElems),
        PlaceRoot Ω π v π₀ v₀ ∧
        π' = ⟨π₀.pos, π₀.projs ++ Pi⟩ ∧ WriteRead v₀ Pi v' := by
  induction h with
  | base hP hv =>
      intro _
      subst hv
      exact ⟨_, _, [], Or.inl ⟨rfl, rfl⟩, by simp, .base rfl rfl⟩
  | @derefBox π π' v v₀ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · exact ⟨_, _, .deref :: Pi, Or.inl ⟨rfl, rfl⟩, by
          rw [hπ]
          simp [List.append_assoc],
          .derefBox hv rfl hread⟩
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | @derefMutBorrow π π' v v_c v' ℓ α₀ α τ_p P Q k
      hv hP _ _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · exact ⟨_, _, .deref :: Pi, Or.inl ⟨rfl, rfl⟩, by
          rw [hπ]
          simp [List.append_assoc],
          .derefMutBorrow hv rfl hread⟩
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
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
      · obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih (Or.inr rfl)
        rcases hsrc with ⟨rfl, rfl⟩ | henv
        · exact ⟨_, _, .loan :: Pi, Or.inl ⟨rfl, rfl⟩, by
            rw [hπ]
            simp [List.append_assoc],
            .shrLoan hv rfl hread⟩
        · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | enterVirtualMutLoan _ hallow _ _ =>
      intro hk
      rcases hk with rfl | rfl
      · simp at hallow
      · simp at hallow
  | cyclicMutLoan hv hread _ ih =>
      /- The jump: place evaluation continues from the matching cyclic mutable
         borrow's retained value, so the reached root is that borrow's content,
         which the rule's own `EnvRead` premise makes environment-reachable. -/
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hwr⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · refine ⟨_, _, Pi, Or.inr ?_, hπ, hwr⟩
        exact hread.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hwr⟩
  | @enterFakeMutLoan π π' v v₀ v' α P k hv _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · exact ⟨_, _, .loan :: Pi, Or.inl ⟨rfl, rfl⟩, by
          rw [hπ]
          simp [List.append_assoc],
          .fakeMutLoan hv rfl hread⟩
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | @enterVirtualBottom π π' v v₀ v' τ P k hv _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · exact ⟨_, _, .bot :: Pi, Or.inl ⟨rfl, rfl⟩, by
          rw [hπ]
          simp [List.append_assoc],
          .virtualBottom hv rfl hread⟩
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | @fieldTuple π π' v v_i v' vs i P Q k
      hv hlookup hP _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · exact ⟨_, _, .field i :: Pi, Or.inl ⟨rfl, rfl⟩, by
          rw [hπ]
          simp [List.append_assoc],
          .fieldTuple hv hlookup rfl hread⟩
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | @fieldAdt π π' v v_i v' T n? cons αs τs vs i P Q k
      hv hlookup hP _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · exact ⟨_, _, .field i :: Pi, Or.inl ⟨rfl, rfl⟩, by
          rw [hπ]
          simp [List.append_assoc],
          .fieldAdt hv hlookup rfl hread⟩
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩

/-- **A writable place evaluation either stays `WriteRead`-reachable inside its
    own root, or its result path goes through a `cycle` projection.**

    The `PlaceRoot` form of `placeEval_writeRead` above says *where* the
    evaluation ended up; this form says instead that a jump is always visible in
    the resulting path.  Callers whose path comes from a BC access — which has
    no `cycle` rule — discharge the second disjunct with
    `BC.EnvAccess.cycle_not_mem`. -/
theorem placeEval_writeRead_or_cycle {Γ : LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : BC.Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') :
    k = .mut ∨ k = .noShrDeref →
      (∃ Pi : PathElems,
        π' = ⟨π.pos, π.projs ++ Pi⟩ ∧ WriteRead v Pi v') ∨
      PathElem.cycle ∈ π'.projs := by
  induction h with
  | base hP hv =>
      intro _
      subst hv
      exact Or.inl ⟨[], by simp, .base rfl rfl⟩
  | derefBox hv hP _ ih =>
      intro hk
      rcases ih hk with ⟨Pi, hπ, hread⟩ | hcyc
      · exact Or.inl ⟨.deref :: Pi, by
          rw [hπ]; simp [List.append_assoc], .derefBox hv rfl hread⟩
      · exact Or.inr hcyc
  | derefMutBorrow hv hP _ _ ih =>
      intro hk
      rcases ih hk with ⟨Pi, hπ, hread⟩ | hcyc
      · exact Or.inl ⟨.deref :: Pi, by
          rw [hπ]; simp [List.append_assoc], .derefMutBorrow hv rfl hread⟩
      · exact Or.inr hcyc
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
  | enterSharedLoan hv hkne _ ih =>
      intro hk
      rcases hk with rfl | rfl
      · exact (hkne rfl).elim
      · rcases ih (Or.inr rfl) with ⟨Pi, hπ, hread⟩ | hcyc
        · exact Or.inl ⟨.loan :: Pi, by
            rw [hπ]; simp [List.append_assoc], .shrLoan hv rfl hread⟩
        · exact Or.inr hcyc
  | enterVirtualMutLoan _ hallow _ _ =>
      intro hk
      rcases hk with rfl | rfl
      · simp at hallow
      · simp at hallow
  | @cyclicMutLoan π π_b π' v v_c v' vis ℓ α β τ_p τ_bc τ_f τ_seq P k
      hv hread _ ih =>
      intro hk
      rcases ih hk with ⟨Pi, hπ, _⟩ | hcyc
      · refine Or.inr ?_
        rw [hπ]
        simp
      · exact Or.inr hcyc
  | enterFakeMutLoan hv _ ih =>
      intro hk
      rcases ih hk with ⟨Pi, hπ, hread⟩ | hcyc
      · exact Or.inl ⟨.loan :: Pi, by
          rw [hπ]; simp [List.append_assoc], .fakeMutLoan hv rfl hread⟩
      · exact Or.inr hcyc
  | enterVirtualBottom hv _ ih =>
      intro hk
      rcases ih hk with ⟨Pi, hπ, hread⟩ | hcyc
      · exact Or.inl ⟨.bot :: Pi, by
          rw [hπ]; simp [List.append_assoc], .virtualBottom hv rfl hread⟩
      · exact Or.inr hcyc
  | @fieldTuple π π' v v_i v' vs i P Q k hv hlookup hP _ ih =>
      intro hk
      rcases ih hk with ⟨Pi, hπ, hread⟩ | hcyc
      · exact Or.inl ⟨.field i :: Pi, by
          rw [hπ]; simp [List.append_assoc],
          .fieldTuple hv hlookup rfl hread⟩
      · exact Or.inr hcyc
  | @fieldAdt π π' v v_i v' T n? cons αs τs vs i P Q k hv hlookup hP _ ih =>
      intro hk
      rcases ih hk with ⟨Pi, hπ, hread⟩ | hcyc
      · exact Or.inl ⟨.field i :: Pi, by
          rw [hπ]; simp [List.append_assoc],
          .fieldAdt hv hlookup rfl hread⟩
      · exact Or.inr hcyc

theorem placeEval_mut_read {Γ : LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : BC.Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') :
    k = .mut →
      ∃ (π₀ : Path) (v₀ : Value) (Pi : PathElems),
        PlaceRoot Ω π v π₀ v₀ ∧
        π' = ⟨π₀.pos, π₀.projs ++ Pi⟩ ∧ Read v₀ Pi v' := by
  induction h with
  | base hP hv =>
      intro _
      subst hv
      exact ⟨_, _, [], Or.inl ⟨rfl, rfl⟩, by simp, .base rfl rfl⟩
  | @derefBox π π' v v₀ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · refine ⟨_, _, PathElem.deref :: Pi, Or.inl ⟨rfl, rfl⟩, ?_,
          .derefBox hv rfl hread⟩
        rw [hπ]
        simp [List.append_assoc]
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | @derefMutBorrow π π' v v_c v' ℓ α₀ α τ_p P Q k
      hv hP _ _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · refine ⟨_, _, PathElem.deref :: Pi, Or.inl ⟨rfl, rfl⟩, ?_,
          .derefMutBorrow hv rfl hread⟩
        rw [hπ]
        simp [List.append_assoc]
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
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
  | cyclicMutLoan hv hread _ ih =>
      /- See `placeEval_writeRead`: this is the environment jump. -/
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hrd⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · refine ⟨_, _, Pi, Or.inr ?_, hπ, hrd⟩
        exact hread.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hrd⟩
  | @enterFakeMutLoan π π' v v₀ v' α P k hv _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · refine ⟨_, _, PathElem.loan :: Pi, Or.inl ⟨rfl, rfl⟩, ?_,
          .fakeMutLoan hv rfl hread⟩
        rw [hπ]
        simp [List.append_assoc]
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | @enterVirtualBottom π π' v v₀ v' τ P k hv _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · refine ⟨_, _, PathElem.bot :: Pi, Or.inl ⟨rfl, rfl⟩, ?_,
          .bot hv rfl hread⟩
        rw [hπ]
        simp [List.append_assoc]
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | @fieldTuple π π' v v_i v' vs i P Q k
      hv hlookup hP _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · refine ⟨_, _, PathElem.field i :: Pi, Or.inl ⟨rfl, rfl⟩, ?_,
          .fieldTuple hv hlookup rfl hread⟩
        rw [hπ]
        simp [List.append_assoc]
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | @fieldAdt π π' v v_i v' T n? cons αs τs vs i P Q k
      hv hlookup hP _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · refine ⟨_, _, PathElem.field i :: Pi, Or.inl ⟨rfl, rfl⟩, ?_,
          .fieldAdt hv hlookup rfl hread⟩
        rw [hπ]
        simp [List.append_assoc]
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩

/-- Whatever root a mutable place evaluation reaches, the resulting place is
    environment-reachable. -/
theorem placeEval_mut_envRead {Γ : LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : BC.Projs} {k : Capa}
    (hstart : EnvRead Ω π v)
    (h : PlaceEval Γ Ω π v P k v' π') (hk : k = .mut) :
    EnvRead Ω π' v' := by
  obtain ⟨π₀, v₀, Pi, hsrc, rfl, hread⟩ := placeEval_mut_read h hk
  rcases hsrc with ⟨rfl, rfl⟩ | henv
  · obtain ⟨pos, projs⟩ := π₀
    exact hstart.append hread
  · obtain ⟨pos, projs⟩ := π₀
    exact henv.append hread

theorem writeExists_of_place {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {i : Nat} {Pi : PathElems}
    (h : Place Γ Ω p .mut v ⟨i, Pi⟩) :
    ∀ nv, ∃ Ω', EnvWrite Ω ⟨i, Pi⟩ nv Ω' := by
  intro nv
  cases h with
  | @base i₀ v₀ hfind hlook hpe =>
      have hstart : EnvRead Ω ⟨i₀, []⟩ v₀ :=
        EnvRead.base hlook (.base rfl rfl)
      have hreach := placeEval_mut_envRead hstart hpe rfl
      cases hreach with
      | base hlook' hread' =>
          obtain ⟨out, hw⟩ := read_write_exists hread' nv
          exact ⟨_, .base hlook' hw rfl⟩
theorem hasType_bot_bot {Δ : TyVarCtx} {Γ : LftCtx}
    {τ_v τ : BC.Value}
    (hD : D.WellFormed) (hwf : BC.Value.WellFormed D Δ.toBC τ_v)
    (hsub : BC.Subtype D Δ.toBC Γ τ_v τ) :
    HasType D Δ Γ (.bot none τ_v) (.bot τ) := by
  refine ⟨.bot τ_v, ToBC.bot rfl rfl, ?_⟩
  exact BC.Subtype.bot rfl rfl (.bot rfl)
    (BC.Compat.symm (BC.Compat.bot rfl (hsub.toCompat hD hwf)))

end BorrowCheck.LLBCA
