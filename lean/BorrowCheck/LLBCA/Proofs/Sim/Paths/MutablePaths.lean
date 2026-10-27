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
  /-- A ghost holder is transparent for BC: a BC access crosses it without a BC step. -/
  | ghost : ∀ {v v₀ v' : Value} {P Q : PathElems} {ηs : List Lifetime},
      v = .ghost v₀ ηs → P = .loan :: Q →
      MutRead v₀ Q v' → MutRead v P v'
  | fieldTuple : ∀ {v v_i v' : Value} {vs : List Value} {i : Nat} {P Q : PathElems},
      v = .tuple vs → vs[i]? = some v_i → P = .field i :: Q →
      MutRead v_i Q v' → MutRead v P v'
  | fieldAdt : ∀ {v v_i v' : Value} {T : String} {n : Nat} {cons : Bool}
      {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
      {ηs : List Lifetime} {i : Nat} {P Q : PathElems},
      v = .adt T n cons αs τs vs ηs → vs[i]? = some v_i → P = .field i :: Q →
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
  | ghost hv hP hi ih => exact .ghost hv hP ih
  | fieldTuple hv hg hP hi ih => exact .fieldTuple hv hg hP ih
  | fieldAdt hv hg hP hi ih => exact .fieldAdt hv hg hP ih

/-! ### §2.4 — realising a BC path inside an LLBC^α value

`toBC`'s hidden-SL case erases a hidden shared loan from the BC view, and `toBC` is transparent
for a ghost holder `GH(v, η⃗)`, so a BC path carries no projection for either, while
`Write-SharedLoan`/`PlaceProj-Enter-SharedLoan` and `Write-Ghost`/`PlaceProj-Enter-Ghost` enter
them with a `loan` projection. A BC path is therefore **not** followed verbatim by LLBC^α: each
hidden shared loan or ghost holder crossed contributes one `loan` projection BC never emitted.

`Value.RealizesPath` is the resulting correspondence: `v.RealizesPath Pi Pi_l` says that `Pi_l`
is `ι(Pi)` with a `loan` element inserted at every hidden shared loan and every ghost holder met
on the way down. The insertions must be tied to the *value*: a purely list-level "insert `loan`
anywhere" relation would also let a BC `loan` step be matched against a visible loan while the
extra `loan` is spent elsewhere, and the alignment theorems are false for such a pairing. That
is why `Value.RealizesPath.step` carries the "not a hidden shared loan" guard (a ghost holder has
no `Value.ImagePathStep`). -/

/-- Runtime children whose writes change the corresponding BC component.
    Opaque snapshots and activated wrapper payloads are deliberately excluded. -/
def Value.ImagePathStep : Value → PathElem → Prop
  | .box _, .deref | .mutBorrow .., .deref => True
  | .fakeMutLoan .., .loan | .shrLoan true .., .loan | .resLoan true .., .loan => True
  | .tuple _, .field _ | .adt _ _ true _ _ _ _, .field _ => True
  | _, _ => False

/-- `v.RealizesPath Pi Pi_l`: the LLBC^α path `Pi_l` *realises* the BC path
    `Pi` inside `v` — it is `ι(Pi)` with one `loan` element inserted at each
    hidden shared loan and each ghost holder traversed. -/
inductive Value.RealizesPath : Value → BC.PathElems → PathElems → Prop where
  /-- A hidden shared loan is invisible to BC but still costs a projection. -/
  | hidden : ∀ {v u : Value} {ℓ : LoanId} {α : Option Lifetime}
      {Pi : BC.PathElems} {Pi_l Q : PathElems},
      v = .shrLoan false ℓ α u →
      Pi_l = PathElem.loan :: Q →
      Value.RealizesPath u Pi Q →
      Value.RealizesPath v Pi Pi_l
  /-- A ghost holder is invisible to BC but still costs a projection. -/
  | ghost : ∀ {v u : Value} {ηs : List Lifetime}
      {Pi : BC.PathElems} {Pi_l Q : PathElems},
      v = .ghost u ηs →
      Pi_l = PathElem.loan :: Q →
      Value.RealizesPath u Pi Q →
      Value.RealizesPath v Pi Pi_l
  /-- The BC path is exhausted. -/
  | nil : ∀ {v : Value} {Pi : BC.PathElems} {Pi_l : PathElems},
      Pi = [] → Pi_l = [] →
      Value.RealizesPath v Pi Pi_l
  /-- A genuine BC step, matched by its injection. -/
  | step : ∀ {v c : Value} {e : BC.PathElem}
      {Pi Pi₀ : BC.PathElems} {Pi_l Q : PathElems},
      (∀ (ℓ : LoanId) (α : Option Lifetime) (u : Value),
        v ≠ .shrLoan false ℓ α u) →
      Pi = e :: Pi₀ →
      v.childAt e.toLLBCA = some c →
      Pi_l = e.toLLBCA :: Q →
      Value.RealizesPath c Pi₀ Q →
      v.ImagePathStep e.toLLBCA →
      Value.RealizesPath v Pi Pi_l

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
