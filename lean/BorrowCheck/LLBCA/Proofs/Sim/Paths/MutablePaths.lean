module

public import BorrowCheck.LLBCA.Proofs.Path

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Physical paths supported by BC mutable access, rather than every raw
    annotated mutable place. In particular, no activated annotation is crossed. -/
inductive MutRead : Value → PathElems → Value → Prop where
  | base : ∀ {v v' : Value} {P : PathElems},
      P = [] → v' = v → MutRead v P v'
  | derefBox : ∀ {v v₀ v' : Value} {P Q : PathElems},
      v = .box v₀ → P = .deref :: Q →
      MutRead v₀ Q v' → MutRead v P v'
  | derefMutBorrow : ∀ {v v_c v' : Value} {P Q : PathElems}
      {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c → P = .deref :: Q →
      MutRead v_c Q v' → MutRead v P v'
  | fakeMutLoan : ∀ {v v₀ v' : Value} {P Q : PathElems} {α : Option Lifetime},
      v = .fakeMutLoan α v₀ → P = .loan :: Q →
      MutRead v₀ Q v' → MutRead v P v'
  | resLoan : ∀ {v v_c v' : Value} {P Q : PathElems}
      {vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β α : Option Lifetime}
      {τ_p τ_f : BC.Value} {τs : List BC.Value},
      v = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs → P = .loan :: Q →
      MutRead v_c Q v' → MutRead v P v'
  | virtualBottom : ∀ {v v₀ v' : Value} {P Q : PathElems} {τ : BC.Value},
      v = .bot (some v₀) τ → P = .bot :: Q →
      MutRead v₀ Q v' → MutRead v P v'
  | fieldTuple : ∀ {v v_i v' : Value} {vs : List Value} {i : Nat} {P Q : PathElems},
      v = .tuple vs → vs[i]? = some v_i → P = .field i :: Q →
      MutRead v_i Q v' → MutRead v P v'
  | fieldAdt : ∀ {v v_i v' : Value} {T : String} {n : Nat} {cons : Bool}
      {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
      {ηs : List Lifetime} {τ_h_0? : Option BC.Value} {i : Nat} {P Q : PathElems},
      v = .adt T n cons αs τs vs ηs τ_h_0? → vs[i]? = some v_i → P = .field i :: Q →
      MutRead v_i Q v' → MutRead v P v'

theorem MutRead.toRead {v v' : Value} {P : PathElems} (h : MutRead v P v') :
    Read v P v' := by
  induction h with
  | base hP hv => exact .base hP hv
  | derefBox hv hP hi ih => exact .derefBox hv hP ih
  | derefMutBorrow hv hP hi ih => exact .derefMutBorrow hv hP ih
  | fakeMutLoan hv hP hi ih => exact .fakeMutLoan hv hP ih
  | resLoan hv hP hi ih => exact .resLoan hv hP ih
  | virtualBottom hv hP hi ih => exact .bot hv hP ih
  | fieldTuple hv hg hP hi ih => exact .fieldTuple hv hg hP ih
  | fieldAdt hv hg hP hi ih => exact .fieldAdt hv hg hP ih

def Env.MutablePath (Ω : Env) (π : Path) (v : Value) : Prop :=
  ∀ root, Ω.lookup π.pos = some root → MutRead root π.projs v

theorem Env.MutablePath.nil_of_lookup {Ω : Env} {i : Nat} {v : Value}
    (hl : Ω.lookup i = some v) : Ω.MutablePath ⟨i, []⟩ v := by
  intro root hr
  have he := Option.some.inj (hr.symm.trans hl)
  subst root
  exact .base rfl rfl

end BorrowCheck.LLBCA

end
