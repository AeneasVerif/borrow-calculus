import BorrowCheck.LLBCA.Env
import BorrowCheck.BC.Path
import BorrowCheck.BC.Rvalue
import BorrowCheck.BC.Proofs.Subtyping

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (PathElem PathElems Path Proj Projs)

/-- LLBC^α access capability. -/
inductive Capa where
  | mut : Capa
  | immut : Capa
  | noShrDeref : Capa
  | deref : Lifetime → Capa
  deriving DecidableEq, Inhabited

/-! ### Path read/write (no environment jump)

`Read`/`Write` traverse a value along path projections (`PathElems`) without jumping through
the environment. There is no shared-*borrow* rule (dereferencing a shared borrow requires an
environment jump, handled by `PlaceEval`); there is no reserved-loan rule (out of scope). -/

inductive Read : Value → PathElems → Value → Prop where
  | base : ∀ {v v' : Value} {projs : PathElems},
      projs = [] →
      v' = v →
      Read v projs v'
  | derefBox : ∀ {v v' v₀ : Value} {projs Pi : PathElems},
      v = .box v₀ →
      projs = .deref :: Pi →
      Read v₀ Pi v' →
      Read v projs v'
  | derefMutBorrow : ∀ {v v' : Value} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value} {projs Pi : PathElems},
      v = .mutBorrow ℓ α₀ α τ_p v_c →
      projs = .deref :: Pi →
      Read v_c Pi v' →
      Read v projs v'
  | deadMutBorrow : ∀ {v v' v_inner : Value} {α : Option Lifetime}
      {τ_p τ_c : BC.Value} {projs Pi : PathElems},
      v = .deadMutBorrow α τ_p τ_c (some v_inner) →
      projs = .bot :: Pi →
      Read v_inner Pi v' →
      Read v projs v'
  | deadShrBorrow : ∀ {v v' v_inner : Value} {α : Option Lifetime}
      {τ : BC.Value} {projs Pi : PathElems},
      v = .deadShrBorrow α τ (some v_inner) →
      projs = .bot :: Pi →
      Read v_inner Pi v' →
      Read v projs v'
  | virtualMutLoan : ∀ {v v' v_inner : Value} {α₀ α : Lifetime}
      {τ_f : BC.Value} {τ_seq : List BC.Value}
      {projs Pi : PathElems},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      projs = .loan :: Pi →
      Read v_inner Pi v' →
      Read v projs v'
  | fakeMutLoan : ∀ {v v' v_inner : Value} {α : Option Lifetime}
      {projs Pi : PathElems},
      v = .fakeMutLoan α v_inner →
      projs = .loan :: Pi →
      Read v_inner Pi v' →
      Read v projs v'
  | bot : ∀ {v v' v_inner : Value} {τ : BC.Value} {projs Pi : PathElems},
      v = .bot (some v_inner) τ →
      projs = .bot :: Pi →
      Read v_inner Pi v' →
      Read v projs v'
  | shrLoan : ∀ {v v' v_inner : Value} {ℓ : LoanId} {α : Option Lifetime}
      {projs Pi : PathElems},
      v = .shrLoan ℓ α v_inner →
      projs = .loan :: Pi →
      Read v_inner Pi v' →
      Read v projs v'
  | fieldFst : ∀ {v v' v₁ v₂ : Value} {projs Pi : PathElems},
      v = .pair v₁ v₂ →
      projs = .fst :: Pi →
      Read v₁ Pi v' →
      Read v projs v'
  | fieldSnd : ∀ {v v' v₁ v₂ : Value} {projs Pi : PathElems},
      v = .pair v₁ v₂ →
      projs = .snd :: Pi →
      Read v₂ Pi v' →
      Read v projs v'

inductive EnvRead (Ω : Env) (π : Path) (v : Value) : Prop where
  | base : ∀ {v₀ : Value},
      Ω.lookup π.pos = some v₀ →
      Read v₀ π.projs v →
      EnvRead Ω π v

inductive Write : Value → PathElems → Value → Value → Prop where
  | base : ∀ {v v_n out : Value} {projs : PathElems},
      projs = [] →
      out = v_n →
      Write v projs v_n out
  | derefBox : ∀ {v v_n out v₀ out' : Value} {projs Pi : PathElems},
      v = .box v₀ →
      projs = .deref :: Pi →
      out = .box out' →
      Write v₀ Pi v_n out' →
      Write v projs v_n out
  | derefMutBorrow : ∀ {v v_n out : Value} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p : BC.Value} {v_cur v'_cur : Value}
      {projs Pi : PathElems},
      v = .mutBorrow ℓ α₀ α τ_p v_cur →
      projs = .deref :: Pi →
      out = .mutBorrow ℓ α₀ α τ_p v'_cur →
      Write v_cur Pi v_n v'_cur →
      Write v projs v_n out
  | deadMutBorrow : ∀ {v v_n out v_inner out' : Value}
      {α : Option Lifetime} {τ_p τ_c : BC.Value} {projs Pi : PathElems},
      v = .deadMutBorrow α τ_p τ_c (some v_inner) →
      projs = .bot :: Pi →
      out = .deadMutBorrow α τ_p τ_c (some out') →
      Write v_inner Pi v_n out' →
      Write v projs v_n out
  | deadShrBorrow : ∀ {v v_n out v_inner out' : Value}
      {α : Option Lifetime} {τ : BC.Value} {projs Pi : PathElems},
      v = .deadShrBorrow α τ (some v_inner) →
      projs = .bot :: Pi →
      out = .deadShrBorrow α τ (some out') →
      Write v_inner Pi v_n out' →
      Write v projs v_n out
  | virtualMutLoan : ∀ {v v_n out v_inner out' : Value}
      {α₀ α : Lifetime} {τ_f : BC.Value} {τ_seq : List BC.Value}
      {projs Pi : PathElems},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      projs = .loan :: Pi →
      out = .virtualMutLoan α₀ α out' τ_f τ_seq →
      Write v_inner Pi v_n out' →
      Write v projs v_n out
  | fakeMutLoan : ∀ {v v_n out v_inner out' : Value}
      {α : Option Lifetime} {projs Pi : PathElems},
      v = .fakeMutLoan α v_inner →
      projs = .loan :: Pi →
      out = .fakeMutLoan α out' →
      Write v_inner Pi v_n out' →
      Write v projs v_n out
  | bot : ∀ {v v_n out v_inner out' : Value} {τ : BC.Value} {projs Pi : PathElems},
      v = .bot (some v_inner) τ →
      projs = .bot :: Pi →
      out = .bot (some out') τ →
      Write v_inner Pi v_n out' →
      Write v projs v_n out
  | shrLoan : ∀ {v v_n out v_inner out' : Value} {ℓ : LoanId}
      {α : Option Lifetime} {projs Pi : PathElems},
      v = .shrLoan ℓ α v_inner →
      projs = .loan :: Pi →
      out = .shrLoan ℓ α out' →
      Write v_inner Pi v_n out' →
      Write v projs v_n out
  | fieldFst : ∀ {v v_n out v₁ v₁' v₂ : Value} {projs Pi : PathElems},
      v = .pair v₁ v₂ →
      projs = .fst :: Pi →
      out = .pair v₁' v₂ →
      Write v₁ Pi v_n v₁' →
      Write v projs v_n out
  | fieldSnd : ∀ {v v_n out v₁ v₂ v₂' : Value} {projs Pi : PathElems},
      v = .pair v₁ v₂ →
      projs = .snd :: Pi →
      out = .pair v₁ v₂' →
      Write v₂ Pi v_n v₂' →
      Write v projs v_n out

inductive EnvWrite (Ω : Env) (π : Path) (v_n : Value) (Ω' : Env) : Prop where
  | base : ∀ {v v' : Value},
      Ω.lookup π.pos = some v →
      Write v π.projs v_n v' →
      Ω' = Ω.update π.pos v' →
      EnvWrite Ω π v_n Ω'

/-! ### Place evaluation

The judgement `jplaceval(Ω, π, v, P, k, v', π')` evaluates the place projections `P` over the
value `v` under capability `k`, starting from the value located at path prefix `π` in the
environment `Ω`. It yields the accessed value `v'` and the final path `π'`.

The environment `Ω` and prefix path `π` are threaded because, when dereferencing a shared
borrow, evaluation jumps to a shared loan located elsewhere in the environment (via `EnvRead`)
and continues from there.

`Field-Cons` is **out of scope** (no `Cons` value form; see `Env.lean`). -/
inductive PlaceEval (Γ : BC.LftCtx) (Ω : Env) :
    Path → Value → Projs → Capa → Value → Path → Prop where
  /-- PlaceProj-Base -/
  | base : ∀ {π : Path} {v v' : Value} {P : Projs} {k : Capa},
      P = [] →
      v' = v →
      PlaceEval Γ Ω π v P k v' π
  /-- PlaceProj-Deref-Box -/
  | derefBox : ∀ {π π' : Path} {v v₀ v' : Value} {P Q : Projs} {k : Capa},
      v = .box v₀ →
      P = Proj.deref :: Q →
      PlaceEval Γ Ω (π ++ [PathElem.deref]) v₀ Q k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  /-- PlaceProj-Deref-MutableBorrow -/
  | derefMutBorrow : ∀ {π π' : Path} {v v_c v' : Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value}
      {P Q : Projs} {k : Capa},
      v = .mutBorrow ℓ α₀ α τ_p v_c →
      P = Proj.deref :: Q →
      (k = .mut ∨ k = .immut ∨ k = .noShrDeref) →
      PlaceEval Γ Ω (π ++ [PathElem.deref]) v_c Q k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  | derefMutBorrowDerefCapa : ∀ {π π' : Path}
      {v v_c v' : Value} {ℓ : LoanId} {α₀ γ : Lifetime}
      {α : Option Lifetime} {τ_p : BC.Value} {P Q : Projs} {k : Capa},
      v = .mutBorrow ℓ α₀ α τ_p v_c →
      P = Proj.deref :: Q →
      k = .deref γ →
      BC.LftLe Γ γ α₀ →
      PlaceEval Γ Ω (π ++ [PathElem.deref]) v_c Q k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  /-- PlaceProj-Deref-SharedBorrow: immutable dereferencing jumps to the matching shared loan and
      continues from its value with the borrow's stored projections prepended. -/
  | derefShrBorrow : ∀ {π π' π'' : Path} {v vl v' : Value}
      {ℓ : LoanId} {P_b : Projs} {α₀ : Lifetime} {τ₀ : BC.Value}
      {α β : Option Lifetime} {τ : BC.Value}
      {P' P_k : Projs} {k : Capa},
      v = .shrBorrow ℓ P_b α₀ τ₀ α τ →
      EnvRead Ω π' (.shrLoan ℓ β vl) →
      P_k = P_b ++ P' →
      α ≠ none →
      (k = .immut ∨ ∃ γ, k = .deref γ ∧ BC.LftLe Γ γ α₀) →
      PlaceEval Γ Ω (π' ++ [PathElem.loan]) vl P_k k v' π'' →
      PlaceEval Γ Ω π v (Proj.deref :: P') k v' π''
  | enterDeadMutBorrow : ∀ {π π' : Path} {v v₀ v' : Value}
      {α : Option Lifetime} {τ_p τ_c : BC.Value}
      {P : Projs} {k : Capa},
      v = .deadMutBorrow α τ_p τ_c (some v₀) →
      (k = .immut ∨ ∃ β, k = .deref β) →
      PlaceEval Γ Ω (π ++ [PathElem.bot]) v₀ P k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  | enterDeadShrBorrow : ∀ {π π' : Path} {v v₀ v' : Value}
      {α : Option Lifetime} {τ : BC.Value}
      {P : Projs} {k : Capa},
      v = .deadShrBorrow α τ (some v₀) →
      (k = .immut ∨ ∃ β, k = .deref β) →
      PlaceEval Γ Ω (π ++ [PathElem.bot]) v₀ P k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  /-- PlaceProj-Enter-SharedLoan: for any non-`mut` capability, a shared loan is transparent
      (record a `loan` path element and recurse). -/
  | enterSharedLoan : ∀ {π π' : Path} {v v₀ v' : Value} {ℓ : LoanId}
      {α : Option Lifetime}
      {P : Projs} {k : Capa},
      v = .shrLoan ℓ α v₀ →
      k ≠ .mut →
      PlaceEval Γ Ω (π ++ [PathElem.loan]) v₀ P k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  | enterVirtualMutLoan : ∀ {π π' : Path} {v v₀ v' : Value}
      {α₀ α : Lifetime} {τ_f : BC.Value} {τ_seq : List BC.Value}
      {P : Projs} {k : Capa},
      v = .virtualMutLoan α₀ α v₀ τ_f τ_seq →
      (k = .immut ∨ ∃ β, k = .deref β) →
      PlaceEval Γ Ω (π ++ [PathElem.loan]) v₀ P k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  | enterFakeMutLoan : ∀ {π π' : Path} {v v₀ v' : Value}
      {α : Option Lifetime} {P : Projs} {k : Capa},
      v = .fakeMutLoan α v₀ →
      (k = .immut ∨ ∃ β, k = .deref β) →
      PlaceEval Γ Ω (π ++ [PathElem.loan]) v₀ P k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  /-- PlaceProj-Enter-VirtualBottom: a virtual bottom is transparent for every capability
      (record a `bot` path element and recurse into the preserved value). -/
  | enterVirtualBottom : ∀ {π π' : Path} {v v₀ v' : Value} {τ : BC.Value}
      {P : Projs} {k : Capa},
      v = .bot (some v₀) τ →
      PlaceEval Γ Ω (π ++ [PathElem.bot]) v₀ P k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  /-- PlaceProj-Field-Tuple (first component) -/
  | fieldFst : ∀ {π π' : Path} {v v₁ v₂ v' : Value} {P Q : Projs} {k : Capa},
      v = .pair v₁ v₂ →
      P = Proj.fst :: Q →
      PlaceEval Γ Ω (π ++ [PathElem.fst]) v₁ Q k v' π' →
      PlaceEval Γ Ω π v P k v' π'
  /-- PlaceProj-Field-Tuple (second component) -/
  | fieldSnd : ∀ {π π' : Path} {v v₁ v₂ v' : Value} {P Q : Projs} {k : Capa},
      v = .pair v₁ v₂ →
      P = Proj.snd :: Q →
      PlaceEval Γ Ω (π ++ [PathElem.snd]) v₂ Q k v' π' →
      PlaceEval Γ Ω π v P k v' π'

/-- Place evaluation `Ω ⊢ p ⇒[k] (v', π)` (Place-Base): look up the place's variable and
    evaluate its projections from the empty prefix path. -/
inductive Place (Γ : BC.LftCtx) (Ω : Env) (place : BC.Place) (k : Capa)
    (v' : Value) (π : Path) : Prop where
  | base : ∀ {i : Nat} {v : Value},
      Ω.findVarPos place.var = some i →
      Ω.lookup i = some v →
      PlaceEval Γ Ω ⟨i, []⟩ v place.elems k v' π →
      Place Γ Ω place k v' π

theorem PlaceEval.mono {Γ Δ : BC.LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : Projs} {k : Capa}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval Δ Ω π v P k v' π' := by
  induction h with
  | base hP hv => exact .base hP hv
  | derefBox hv hP _ ih => exact .derefBox hv hP ih
  | derefMutBorrow hv hP hallow _ ih =>
      refine .derefMutBorrow hv hP ?_ ih
      rcases hallow with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      exact .derefMutBorrowDerefCapa hv hP hk (hΓΔ.lftLe hle) ih
  | derefShrBorrow hv hread hPk hactive hallow _ ih =>
      refine .derefShrBorrow hv hread hPk hactive ?_ ih
      rcases hallow with h | ⟨β, h, hle⟩
      · exact Or.inl h
      · exact Or.inr ⟨β, h, hΓΔ.lftLe hle⟩
  | enterDeadMutBorrow hv hallow _ ih =>
      exact .enterDeadMutBorrow hv hallow ih
  | enterDeadShrBorrow hv hallow _ ih =>
      exact .enterDeadShrBorrow hv hallow ih
  | enterSharedLoan hv hk _ ih => exact .enterSharedLoan hv hk ih
  | enterVirtualMutLoan hv hallow _ ih =>
      exact .enterVirtualMutLoan hv hallow ih
  | enterFakeMutLoan hv hallow _ ih =>
      exact .enterFakeMutLoan hv hallow ih
  | enterVirtualBottom hv _ ih => exact .enterVirtualBottom hv ih
  | fieldFst hv hP _ ih => exact .fieldFst hv hP ih
  | fieldSnd hv hP _ ih => exact .fieldSnd hv hP ih

private theorem PlaceEval.deref_mono_aux
    {Γ : BC.LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : Projs} {k : Capa} {α β : Lifetime}
    (hle : BC.LftLe Γ α β)
    (hk : k = .deref β)
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval Γ Ω π v P (.deref α) v' π' := by
  induction h generalizing α β with
  | base hP hv => exact .base hP hv
  | derefBox hv hP _ ih => exact .derefBox hv hP (ih hle hk)
  | derefMutBorrow hv hP hallow _ ih =>
      rcases hallow with h | h | h
      · rw [hk] at h; cases h
      · rw [hk] at h; cases h
      · rw [hk] at h; cases h
  | derefMutBorrowDerefCapa hv hP hk' hδ _ ih =>
      have he := hk.symm.trans hk'
      injection he with e
      subst e
      exact .derefMutBorrowDerefCapa hv hP rfl
        (BC.LftLe.trans hle hδ) (ih hle hk)
  | derefShrBorrow hv hread hPk hactive hallow _ ih =>
      have ih' := ih hle hk
      rcases hallow with h | ⟨δ, hk', hδ⟩
      · rw [hk] at h; cases h
      · have he : Capa.deref β = Capa.deref δ := hk.symm.trans hk'
        injection he with e
        subst e
        exact .derefShrBorrow hv hread hPk hactive
          (Or.inr ⟨α, rfl, BC.LftLe.trans hle hδ⟩) ih'
  | enterDeadMutBorrow hv hallow _ ih =>
      exact .enterDeadMutBorrow hv (Or.inr ⟨α, rfl⟩) (ih hle hk)
  | enterDeadShrBorrow hv hallow _ ih =>
      exact .enterDeadShrBorrow hv (Or.inr ⟨α, rfl⟩) (ih hle hk)
  | enterSharedLoan hv hne _ ih =>
      exact .enterSharedLoan hv (by intro h; cases h) (ih hle hk)
  | enterVirtualMutLoan hv hallow _ ih =>
      exact .enterVirtualMutLoan hv (Or.inr ⟨α, rfl⟩) (ih hle hk)
  | enterFakeMutLoan hv hallow _ ih =>
      exact .enterFakeMutLoan hv (Or.inr ⟨α, rfl⟩) (ih hle hk)
  | enterVirtualBottom hv _ ih => exact .enterVirtualBottom hv (ih hle hk)
  | fieldFst hv hP _ ih => exact .fieldFst hv hP (ih hle hk)
  | fieldSnd hv hP _ ih => exact .fieldSnd hv hP (ih hle hk)

theorem PlaceEval.deref_mono {Γ : BC.LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : Projs} {α β : Lifetime}
    (hle : BC.LftLe Γ α β)
    (h : PlaceEval Γ Ω π v P (.deref β) v' π') :
    PlaceEval Γ Ω π v P (.deref α) v' π' :=
  PlaceEval.deref_mono_aux hle rfl h

private theorem PlaceEval.deref_to_immut_aux
    {Γ : BC.LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : Projs} {k : Capa} {β : Lifetime}
    (hk : k = .deref β)
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval Γ Ω π v P .immut v' π' := by
  induction h with
  | base hP hv => exact .base hP hv
  | derefBox hv hP _ ih => exact .derefBox hv hP (ih hk)
  | derefMutBorrow hv hP hallow _ ih =>
      exact .derefMutBorrow hv hP (Or.inr (Or.inl rfl)) (ih hk)
  | derefMutBorrowDerefCapa hv hP hk' hle _ ih =>
      exact .derefMutBorrow hv hP (Or.inr (Or.inl rfl)) (ih hk)
  | derefShrBorrow hv hread hPk hactive hallow _ ih =>
      exact .derefShrBorrow hv hread hPk hactive (Or.inl rfl) (ih hk)
  | enterDeadMutBorrow hv hallow _ ih =>
      exact .enterDeadMutBorrow hv (Or.inl rfl) (ih hk)
  | enterDeadShrBorrow hv hallow _ ih =>
      exact .enterDeadShrBorrow hv (Or.inl rfl) (ih hk)
  | enterSharedLoan hv hne _ ih =>
      exact .enterSharedLoan hv (by decide) (ih hk)
  | enterVirtualMutLoan hv hallow _ ih =>
      exact .enterVirtualMutLoan hv (Or.inl rfl) (ih hk)
  | enterFakeMutLoan hv hallow _ ih =>
      exact .enterFakeMutLoan hv (Or.inl rfl) (ih hk)
  | enterVirtualBottom hv _ ih => exact .enterVirtualBottom hv (ih hk)
  | fieldFst hv hP _ ih => exact .fieldFst hv hP (ih hk)
  | fieldSnd hv hP _ ih => exact .fieldSnd hv hP (ih hk)

theorem PlaceEval.deref_to_immut {Γ : BC.LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : Projs} {β : Lifetime}
    (h : PlaceEval Γ Ω π v P (.deref β) v' π') :
    PlaceEval Γ Ω π v P .immut v' π' :=
  PlaceEval.deref_to_immut_aux rfl h

/-! ### Path prefixes and disjointness (reused from BC)

The path/projection types are BC's, so LLBC^α proofs reuse BC's `PathElems.Disjoint`,
`Path.IsPrefix` and `Path.Disjoint`. -/

end BorrowCheck.LLBCA
