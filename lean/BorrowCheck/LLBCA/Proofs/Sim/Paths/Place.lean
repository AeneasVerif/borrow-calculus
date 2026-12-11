module

public import BorrowCheck.LLBCA.Proofs.Sim.Core.TypeInversion
public import BorrowCheck.LLBCA.Proofs.Sim.Core.Helpers
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.BC.Proofs.Subtyping

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem read_write_exists {v r : Value} {P : PathElems}
    (h : Read v P r) : ∀ nv, ∃ out, Write v P nv out := by
  induction h with
  | base hp hv =>
      intro nv
      exact ⟨nv, .base hp rfl⟩
  | ifThenElse hv hp hi ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .ifThenElse hv hp rfl hw⟩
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
  | pinnedMutBorrow hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .pinnedMutBorrow hv hp rfl hw⟩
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
  | resLoan hv hp hi ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .resLoan hv hp rfl hw⟩
  | activatedResLoan hv hp hi ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .activatedResLoan hv hp rfl hw⟩
  | activatedResBorrow hv hp hi ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .activatedResBorrow hv hp rfl hw⟩
  | cyclicResLoan hv hp hi ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .cyclicResLoan hv hp rfl hw⟩
  | bot hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .bot hv hp rfl hw⟩
  | deadMutBorrow hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .deadMutBorrow hv hp rfl hw⟩
  | deadShrBorrow hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .deadShrBorrow hv hp rfl hw⟩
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
  | fieldVariants hv hlookup hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .fieldVariants hv hlookup hp rfl hw⟩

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

inductive WriteRead : Value → PathElems → Value → Prop where
  | base : ∀ {v out : Value} {Pi : PathElems},
      Pi = [] → out = v → WriteRead v Pi out
  | ifThenElse : ∀ {v child out : Value} {s : SymbolicId} {b : Bool}
      {τ_i_0 τ : BC.Ty} {Pi Q : PathElems},
      v = .ifThenElse s b child τ_i_0 τ → Pi = .ifThenElse :: Q →
      WriteRead child Q out → WriteRead v Pi out
  | derefBox : ∀ {v inner out : Value} {Pi Q : PathElems},
      v = .box inner → Pi = .deref :: Q →
      WriteRead inner Q out → WriteRead v Pi out
  | derefMutBorrow : ∀ {v current out : Value}
      {Pi Q : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p current →
      Pi = .deref :: Q →
      WriteRead current Q out → WriteRead v Pi out
  | shrLoan : ∀ {v inner out : Value} {Pi Q : PathElems}
      {vis : Bool} {ℓ : LoanId} {α : Option Lifetime},
      v = .shrLoan vis ℓ α inner → Pi = .loan :: Q →
      WriteRead inner Q out → WriteRead v Pi out
  | fakeMutLoan : ∀ {v inner out : Value} {Pi Q : PathElems}
      {α : Option Lifetime},
      v = .fakeMutLoan α inner → Pi = .loan :: Q →
      WriteRead inner Q out → WriteRead v Pi out
  | resLoan : ∀ {v inner out : Value} {Pi Q : PathElems} {res vis : Bool} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {β α : Option Lifetime} {p f : BC.Ty} {ts : List BC.Ty},
      v = .resLoan res ℓ α₀ α p inner vis β₀ β f ts → Pi = .loan :: Q →
      WriteRead inner Q out → WriteRead v Pi out
  | activatedResLoan : ∀ {v inner out : Value} {Pi Q : PathElems}
      {α β : Option Lifetime} {p c f : BC.Ty},
      v = .activatedResLoan α p c β f inner → Pi = .loan :: Q →
      WriteRead inner Q out → WriteRead v Pi out
  | activatedResBorrow : ∀ {v inner out : Value} {Pi Q : PathElems}
      {α β : Option Lifetime} {p f : BC.Ty},
      v = .activatedResBorrow α p β f inner → Pi = .loan :: Q →
      WriteRead inner Q out → WriteRead v Pi out
  | virtualBottom : ∀ {v inner out : Value}
      {Pi Q : PathElems} {τ : BC.Ty},
      v = .bot (some inner) τ → Pi = .bot :: Q →
      WriteRead inner Q out → WriteRead v Pi out
  | deadMutBorrow : ∀ {v inner out : Value}
      {Pi Q : PathElems} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some inner) → Pi = .bot :: Q →
      WriteRead inner Q out → WriteRead v Pi out
  | deadShrBorrow : ∀ {v inner out : Value}
      {Pi Q : PathElems} {α : Option Lifetime} {τ₀ τ : BC.Ty},
      v = .deadShrBorrow α τ₀ τ (some inner) → Pi = .bot :: Q →
      WriteRead inner Q out → WriteRead v Pi out
  | fieldTuple : ∀ {v v_i out : Value} {vs : List Value}
      {i : Nat} {Pi Q : PathElems},
      v = .tuple vs → vs[i]? = some v_i →
      Pi = .field i :: Q →
      WriteRead v_i Q out → WriteRead v Pi out
  | fieldAdt : ∀ {v v_i out : Value} {T : String} {n : Nat}
      {cons : Bool} {αs : Option AdtHeader}
      {τs : List BC.Ty} {vs : List Value}
      {i : Nat} {Pi Q : PathElems} {ηs ζ φ},
      v = .adt T n cons αs τs vs ηs ζ φ → vs[i]? = some v_i →
      Pi = .field i :: Q →
      WriteRead v_i Q out → WriteRead v Pi out
  | fieldVariants : ∀ {v v_i out : Value} {T : String} {n : Nat}
      {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))}
      {i : Nat} {Pi Q : PathElems},
      v = .variants T n τs vs V → vs[i]? = some v_i →
      Pi = .field i :: Q →
      WriteRead v_i Q out → WriteRead v Pi out

theorem WriteRead.toRead {v out : Value} {Pi : PathElems}
    (hread : WriteRead v Pi out) : Read v Pi out := by
  induction hread with
  | base hPi hout => exact .base hPi hout
  | ifThenElse hv hPi hinner ih => exact .ifThenElse hv hPi ih
  | derefBox hv hPi hinner ih => exact .derefBox hv hPi ih
  | derefMutBorrow hv hPi hinner ih =>
      exact .derefMutBorrow hv hPi ih
  | shrLoan hv hPi hinner ih => exact .shrLoan hv hPi ih
  | fakeMutLoan hv hPi hinner ih => exact .fakeMutLoan hv hPi ih
  | resLoan hv hPi hi ih => exact .resLoan hv hPi ih
  | activatedResLoan hv hPi hi ih => exact .activatedResLoan hv hPi ih
  | activatedResBorrow hv hPi hi ih => exact .activatedResBorrow hv hPi ih
  | virtualBottom hv hPi hinner ih => exact .bot hv hPi ih
  | deadMutBorrow hv hPi hinner ih => exact .deadMutBorrow hv hPi ih
  | deadShrBorrow hv hPi hinner ih => exact .deadShrBorrow hv hPi ih
  | fieldTuple hv hlookup hPi hinner ih =>
      exact .fieldTuple hv hlookup hPi ih
  | fieldAdt hv hlookup hPi hinner ih =>
      exact .fieldAdt hv hlookup hPi ih
  | fieldVariants hv hlookup hPi hinner ih =>
      exact .fieldVariants hv hlookup hPi ih

theorem WriteRead.split {v₀ v₂ : Value} {P₀ P₁ : PathElems}
    (hread : WriteRead v₀ (P₀ ++ P₁) v₂) :
    ∃ v₁, WriteRead v₀ P₀ v₁ ∧ WriteRead v₁ P₁ v₂ := by
  induction P₀ generalizing v₀ with
  | nil => exact ⟨v₀, .base rfl rfl, hread⟩
  | cons e P ih =>
      cases hread with
      | base hP hv => simp at hP
      | ifThenElse hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .ifThenElse hv rfl hleft, hright⟩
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
      | resLoan hv hP hinner =>
          injection hP with he hrest
          subst he; subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .resLoan hv rfl hleft, hright⟩
      | activatedResLoan hv hP hinner =>
          injection hP with he hrest
          subst he; subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .activatedResLoan hv rfl hleft, hright⟩
      | activatedResBorrow hv hP hinner =>
          injection hP with he hrest
          subst he; subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .activatedResBorrow hv rfl hleft, hright⟩
      | virtualBottom hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .virtualBottom hv rfl hleft, hright⟩
      | deadMutBorrow hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .deadMutBorrow hv rfl hleft, hright⟩
      | deadShrBorrow hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .deadShrBorrow hv rfl hleft, hright⟩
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
      | fieldVariants hv hlookup hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .fieldVariants hv hlookup rfl hleft, hright⟩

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

private theorem placeEval_writeRead {Γ : LftCtx} {Ω : Env} {π π' : Path}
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
  | ifThenElse hv hi ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · refine ⟨_, _, PathElem.ifThenElse :: Pi, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
        · rw [hπ]
          simp [List.append_assoc]
        · exact .ifThenElse hv rfl hread
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | @derefBox π π' v v₀ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · exact ⟨_, _, .deref :: Pi, Or.inl ⟨rfl, rfl⟩, by
          rw [hπ]
          simp [List.append_assoc],
          .derefBox hv rfl hread⟩
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | @derefMutBorrow π π' v v_c v' ℓ α₀ α τ_p_0 τ_p P Q k
      hv hP _ _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · exact ⟨_, _, .deref :: Pi, Or.inl ⟨rfl, rfl⟩, by
          rw [hπ]
          simp [List.append_assoc],
          .derefMutBorrow hv rfl hread⟩
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | derefPinnedMutBorrow _ _ hkp _ _ =>
      intro hk
      rcases hk with rfl | rfl <;> rcases hkp with h | ⟨γ, h, -⟩ <;> cases h
  | derefMutBorrowDerefCapa _ _ hkcap _ _ _ =>
      intro hk
      rcases hk with rfl | rfl
      · simp at hkcap
      · simp at hkcap
  | derefShrBorrow _ _ hallow _ _ =>
      intro hk
      rcases hk with rfl | rfl
      · simp at hallow
      · simp at hallow
  | @enterSharedLoan π π' v v₀ v' vis ℓ α P k hv hkne _ ih =>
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
  | cyclicResBorrow hv hP hcap hread hi ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hwr⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · exact ⟨_, _, Pi, Or.inr (hread.append (.cyclicResLoan rfl rfl (.base rfl rfl))), hπ, hwr⟩
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hwr⟩
  | enterReservedLoan hv hcap hi ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · exact ⟨_, _, .loan :: Pi, Or.inl ⟨rfl, rfl⟩,
          by rw [hπ]; simp [List.append_assoc], .resLoan hv rfl hread⟩
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | enterActivatedResLoan hv hi ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · exact ⟨_, _, .loan :: Pi, Or.inl ⟨rfl, rfl⟩,
          by rw [hπ]; simp [List.append_assoc], .activatedResLoan hv rfl hread⟩
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | enterActivatedResBorrow hv hi ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · exact ⟨_, _, .loan :: Pi, Or.inl ⟨rfl, rfl⟩,
          by rw [hπ]; simp [List.append_assoc], .activatedResBorrow hv rfl hread⟩
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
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
  | enterDeadMutBorrow hv _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · exact ⟨_, _, .bot :: Pi, Or.inl ⟨rfl, rfl⟩, by
          rw [hπ]
          simp [List.append_assoc],
          .deadMutBorrow hv rfl hread⟩
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | enterDeadShrBorrow hv _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · exact ⟨_, _, .bot :: Pi, Or.inl ⟨rfl, rfl⟩, by
          rw [hπ]
          simp [List.append_assoc],
          .deadShrBorrow hv rfl hread⟩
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
  | @fieldAdt π π' v v_i v' T n? cons αs τs vs _ _ _ i P Q k
      hv hlookup hP _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · exact ⟨_, _, .field i :: Pi, Or.inl ⟨rfl, rfl⟩, by
          rw [hπ]
          simp [List.append_assoc],
          .fieldAdt hv hlookup rfl hread⟩
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | @fieldVariants π π' v v_i v' T n? τs vs V i P Q k
      hv hlookup hP _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · exact ⟨_, _, .field i :: Pi, Or.inl ⟨rfl, rfl⟩, by
          rw [hπ]
          simp [List.append_assoc],
          .fieldVariants hv hlookup rfl hread⟩
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩

/-- A restricted writable evaluation from a locally cycle-closed root retains
    the established WriteRead-or-cycle interface. Local closure is essential:
    CRB can jump through CRL's `.loan` edge without a `.cycle` token. -/
theorem placeEval_writeRead_or_cycle {Γ : LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : BC.Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') (hclosed : v.ClosedCycles) :
    k = .mut ∨ k = .noShrDeref →
      (∃ Pi : PathElems,
        π' = ⟨π.pos, π.projs ++ Pi⟩ ∧ WriteRead v Pi v') ∨
      PathElem.cycle ∈ π'.projs := by
  induction h with
  | base hP hv =>
      intro _
      subst hv
      exact Or.inl ⟨[], by simp, .base rfl rfl⟩
  | ifThenElse hv hi ih =>
      intro hk
      have hc : _ := hv ▸ hclosed
      rcases ih (hc.child (e := .ifThenElse) trivial rfl) hk with ⟨Pi, hπ, hread⟩ | hcyc
      · refine Or.inl ⟨.ifThenElse :: Pi, ?_, ?_⟩
        · rw [hπ]
          simp [List.append_assoc]
        · exact .ifThenElse hv rfl hread
      · exact Or.inr hcyc
  | derefBox hv hP _ ih =>
      intro hk
      have hc : _ := hv ▸ hclosed
      rcases ih (hc.child (e := .deref) trivial rfl) hk with ⟨Pi, hπ, hread⟩ | hcyc
      · exact Or.inl ⟨.deref :: Pi, by
          rw [hπ]; simp [List.append_assoc], .derefBox hv rfl hread⟩
      · exact Or.inr hcyc
  | derefMutBorrow hv hP _ _ ih =>
      intro hk
      have hc : _ := hv ▸ hclosed
      rcases ih (hc.child (e := .deref) trivial rfl) hk with ⟨Pi, hπ, hread⟩ | hcyc
      · exact Or.inl ⟨.deref :: Pi, by
          rw [hπ]; simp [List.append_assoc], .derefMutBorrow hv rfl hread⟩
      · exact Or.inr hcyc
  | derefPinnedMutBorrow _ _ hkp _ _ =>
      intro hk
      rcases hk with rfl | rfl <;> rcases hkp with h | ⟨γ, h, -⟩ <;> cases h
  | derefMutBorrowDerefCapa _ _ hkcap _ _ _ =>
      intro hk
      rcases hk with rfl | rfl
      · simp at hkcap
      · simp at hkcap
  | derefShrBorrow _ _ hallow _ _ =>
      intro hk
      rcases hk with rfl | rfl
      · simp at hallow
      · simp at hallow
  | enterSharedLoan hv hkne _ ih =>
      intro hk
      rcases hk with rfl | rfl
      · exact (hkne rfl).elim
      · have hc : _ := hv ▸ hclosed
        rcases ih (hc.child (e := .loan) trivial rfl) (Or.inr rfl) with ⟨Pi, hπ, hread⟩ | hcyc
        · exact Or.inl ⟨.loan :: Pi, by
            rw [hπ]; simp [List.append_assoc], .shrLoan hv rfl hread⟩
        · exact Or.inr hcyc
  | enterVirtualMutLoan _ hallow _ _ =>
      intro hk
      rcases hk with rfl | rfl
      · simp at hallow
      · simp at hallow
  | @cyclicMutLoan π π_b π' v v_c v' vis ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_bc τ_f τ_seq P k
      hv hread _ ih =>
      intro hk
      subst hv
      exact hclosed.root_not_target.elim
  | cyclicResBorrow hv hP hcap hr hi ih =>
      intro hk
      subst hv
      exact hclosed.root_not_target.elim
  | enterReservedLoan hv hcap hi ih =>
      intro hk
      have hc : _ := hv ▸ hclosed
      rcases ih (hc.child (e := .loan) trivial rfl) hk with ⟨Pi, hπ, hread⟩ | hcyc
      · exact Or.inl ⟨.loan :: Pi, by rw [hπ]; simp [List.append_assoc], .resLoan hv rfl hread⟩
      · exact Or.inr hcyc
  | enterActivatedResLoan hv hi ih =>
      intro hk
      have hc : _ := hv ▸ hclosed
      rcases ih (hc.child (e := .loan) trivial rfl) hk with ⟨Pi, hπ, hread⟩ | hcyc
      · exact Or.inl ⟨.loan :: Pi, by rw [hπ]; simp [List.append_assoc], .activatedResLoan hv rfl hread⟩
      · exact Or.inr hcyc
  | enterActivatedResBorrow hv hi ih =>
      intro hk
      have hc : _ := hv ▸ hclosed
      rcases ih (hc.child (e := .loan) trivial rfl) hk with ⟨Pi, hπ, hread⟩ | hcyc
      · exact Or.inl ⟨.loan :: Pi, by rw [hπ]; simp [List.append_assoc], .activatedResBorrow hv rfl hread⟩
      · exact Or.inr hcyc
  | enterFakeMutLoan hv _ ih =>
      intro hk
      have hc : _ := hv ▸ hclosed
      rcases ih (hc.child (e := .loan) trivial rfl) hk with ⟨Pi, hπ, hread⟩ | hcyc
      · exact Or.inl ⟨.loan :: Pi, by
          rw [hπ]; simp [List.append_assoc], .fakeMutLoan hv rfl hread⟩
      · exact Or.inr hcyc
  | enterVirtualBottom hv _ ih =>
      intro hk
      have hc : _ := hv ▸ hclosed
      rcases ih (hc.child (e := .bot) trivial rfl) hk with ⟨Pi, hπ, hread⟩ | hcyc
      · exact Or.inl ⟨.bot :: Pi, by
          rw [hπ]; simp [List.append_assoc], .virtualBottom hv rfl hread⟩
      · exact Or.inr hcyc
  | enterDeadMutBorrow hv _ ih =>
      intro hk
      have hc : _ := hv ▸ hclosed
      rcases ih (hc.child (e := .bot) trivial rfl) hk with ⟨Pi, hπ, hread⟩ | hcyc
      · exact Or.inl ⟨.bot :: Pi, by
          rw [hπ]; simp [List.append_assoc], .deadMutBorrow hv rfl hread⟩
      · exact Or.inr hcyc
  | enterDeadShrBorrow hv _ ih =>
      intro hk
      have hc : _ := hv ▸ hclosed
      rcases ih (hc.child (e := .bot) trivial rfl) hk with ⟨Pi, hπ, hread⟩ | hcyc
      · exact Or.inl ⟨.bot :: Pi, by
          rw [hπ]; simp [List.append_assoc], .deadShrBorrow hv rfl hread⟩
      · exact Or.inr hcyc
  | @fieldTuple π π' v v_i v' vs i P Q k hv hlookup hP _ ih =>
      intro hk
      have hc : _ := hv ▸ hclosed
      rcases ih (hc.child (e := .field i) trivial hlookup) hk with ⟨Pi, hπ, hread⟩ | hcyc
      · exact Or.inl ⟨.field i :: Pi, by
          rw [hπ]; simp [List.append_assoc],
          .fieldTuple hv hlookup rfl hread⟩
      · exact Or.inr hcyc
  | @fieldAdt π π' v v_i v' T n? cons αs τs vs _ _ _ i P Q k hv hlookup hP _ ih =>
      intro hk
      have hc : _ := hv ▸ hclosed
      rcases ih (hc.child (e := .field i) trivial hlookup) hk with ⟨Pi, hπ, hread⟩ | hcyc
      · exact Or.inl ⟨.field i :: Pi, by
          rw [hπ]; simp [List.append_assoc],
          .fieldAdt hv hlookup rfl hread⟩
      · exact Or.inr hcyc
  | @fieldVariants π π' v v_i v' T n? τs vs V i P Q k hv hlookup hP _ ih =>
      intro hk
      have hc : _ := hv ▸ hclosed
      rcases ih (hc.child (e := .field i) trivial hlookup) hk with ⟨Pi, hπ, hread⟩ | hcyc
      · exact Or.inl ⟨.field i :: Pi, by
          rw [hπ]; simp [List.append_assoc],
          .fieldVariants hv hlookup rfl hread⟩
      · exact Or.inr hcyc

private theorem placeEval_mut_read {Γ : LftCtx} {Ω : Env} {π π' : Path}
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
  | ifThenElse hv hi ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · refine ⟨_, _, PathElem.ifThenElse :: Pi, Or.inl ⟨rfl, rfl⟩, ?_,
          .ifThenElse hv rfl hread⟩
        rw [hπ]
        simp [List.append_assoc]
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | @derefBox π π' v v₀ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · refine ⟨_, _, PathElem.deref :: Pi, Or.inl ⟨rfl, rfl⟩, ?_,
          .derefBox hv rfl hread⟩
        rw [hπ]
        simp [List.append_assoc]
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | @derefMutBorrow π π' v v_c v' ℓ α₀ α τ_p_0 τ_p P Q k
      hv hP _ _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · refine ⟨_, _, PathElem.deref :: Pi, Or.inl ⟨rfl, rfl⟩, ?_,
          .derefMutBorrow hv rfl hread⟩
        rw [hπ]
        simp [List.append_assoc]
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | derefPinnedMutBorrow _ _ hkp _ _ =>
      intro hk
      subst hk
      rcases hkp with h | ⟨γ, h, -⟩ <;> cases h
  | derefMutBorrowDerefCapa _ _ hkcap _ _ _ =>
      intro hk
      rw [hk] at hkcap
      cases hkcap
  | derefShrBorrow _ _ hk _ _ =>
      intro hmut
      subst hmut
      rcases hk with hk | ⟨β, hk, _⟩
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
  | cyclicResBorrow hv hP hcap hread hi ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hrd⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · exact ⟨_, _, Pi, Or.inr (hread.append (.cyclicResLoan rfl rfl (.base rfl rfl))), hπ, hrd⟩
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hrd⟩
  | enterReservedLoan hv hcap hi ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · exact ⟨_, _, .loan :: Pi, Or.inl ⟨rfl, rfl⟩,
          by rw [hπ]; simp [List.append_assoc], .resLoan hv rfl hread⟩
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | enterActivatedResLoan hv hi ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · exact ⟨_, _, .loan :: Pi, Or.inl ⟨rfl, rfl⟩,
          by rw [hπ]; simp [List.append_assoc], .activatedResLoan hv rfl hread⟩
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | enterActivatedResBorrow hv hi ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · exact ⟨_, _, .loan :: Pi, Or.inl ⟨rfl, rfl⟩,
          by rw [hπ]; simp [List.append_assoc], .activatedResBorrow hv rfl hread⟩
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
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
  | enterDeadMutBorrow hv _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · refine ⟨_, _, PathElem.bot :: Pi, Or.inl ⟨rfl, rfl⟩, ?_,
          .deadMutBorrow hv rfl hread⟩
        rw [hπ]
        simp [List.append_assoc]
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | enterDeadShrBorrow hv _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · refine ⟨_, _, PathElem.bot :: Pi, Or.inl ⟨rfl, rfl⟩, ?_,
          .deadShrBorrow hv rfl hread⟩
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
  | @fieldAdt π π' v v_i v' T n? cons αs τs vs _ _ _ i P Q k
      hv hlookup hP _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · refine ⟨_, _, PathElem.field i :: Pi, Or.inl ⟨rfl, rfl⟩, ?_,
          .fieldAdt hv hlookup rfl hread⟩
        rw [hπ]
        simp [List.append_assoc]
      · exact ⟨_, _, Pi, Or.inr henv, hπ, hread⟩
  | @fieldVariants π π' v v_i v' T n? τs vs V i P Q k
      hv hlookup hP _ ih =>
      intro hk
      obtain ⟨π₀, w₀, Pi, hsrc, hπ, hread⟩ := ih hk
      rcases hsrc with ⟨rfl, rfl⟩ | henv
      · refine ⟨_, _, PathElem.field i :: Pi, Or.inl ⟨rfl, rfl⟩, ?_,
          .fieldVariants hv hlookup rfl hread⟩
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
private theorem hasType_bot_bot {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_v τ : BC.Ty}
    (hD : D.WellFormed) (hwf : BC.Ty.WellFormed D Δ.toBC τ_v)
    (hsub : BC.Subtype D Δ.toBC Γ Α τ_v τ) :
    HasType D Δ Γ Α (.bot none τ_v) (.bot τ) := by
  simp only [HasType, Value.toBC]
  exact BC.SubtypeM.botOld rfl rfl (.bot rfl)
    (BC.Compat.symm (BC.Compat.bot rfl (hsub.toCompat hD hwf))) nofun

/-- The heads a function-pointer visible type cannot have: everything but a
    function-pointer type. -/
def visibleFnPtrForeignHead : BC.Ty → Bool
  | .fnPtr .. => false
  | _ => true

/-- A well-formed function pointer is never seen by BC through a structural,
    borrow, loan, literal, symbolic or conditional type: its visible type is a
    function-pointer type. -/
theorem Value.WellFormed.visibleFnPtr_foreign_absurd {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    (hhead : visibleFnPtrForeignHead τ_fn = true) : False := by
  obtain ⟨n, C, τs', τ', rfl⟩ := h.fnPtr_shape
  simp [visibleFnPtrForeignHead] at hhead

end BorrowCheck.LLBCA

end
