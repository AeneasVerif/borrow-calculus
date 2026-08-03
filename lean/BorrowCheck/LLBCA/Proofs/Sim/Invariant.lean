/-
  BorrowCheck.LLBCA.Proofs.Sim.Invariant — Auxiliary definitions for the LLBC^α ⇔ BC simulation.

  These formalize the invariant used to relate an LLBC^α state to a BC (Borrow Calculus) state.
  The core specification (`Env.WellFormed`) and the shapes below follow the user's hand-written
  specification for the simulation.

  ⚠ INFERRED / TO CONFIRM: the user supplied only the mutable-borrow case of `WellTyped`, and
  described `LftCtx.WellFormed`, `relatedMutb`, `Value.AllLive`, `Env.AllLive`, and
  `Env.WellFormed` informally. The non-mutable-borrow cases of `WellTyped` and a few small
  representation choices (documented inline) are the mechanizer's best-effort reading and should
  be confirmed on review.
-/
import BorrowCheck.LLBCA.EvalRvalue
import BorrowCheck.LLBCA.Typing
import BorrowCheck.LLBCA.Compatibility
import BorrowCheck.LLBCA.Proofs.Path
import BorrowCheck.LLBCA.Proofs.Subtyping
import BorrowCheck.LLBCA.Proofs.Lifetime
import BorrowCheck.BC.Subtyping

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftLe Path)

/-! ### Relation between a mutable loan and its mutable borrow -/

/-- Relation between `ML ℓ α_s α τ_s τ_f` and `MB ℓ β (τ_p | v_c)`. -/
def relatedMutb (Γ : LftCtx) (α_s α : Lifetime) (τ_s τ_f : BC.Value)
    (β : Lifetime) (τ_p τ_c : BC.Value) : Prop :=
  -- TODO: for `ML ℓ α_0 α τ_f τ_s` and `MB ℓ beta_0 beta^? (τ_p | v_c)` we should have (note that part
  -- of the current invariant is subsumed by WellTyped):
  -- Gamma |- τ_p <= τ_f
  -- Gamma |- beta_0 = α_0
  BC.Subtype Γ τ_p τ_s ∧
  BC.Subtype Γ τ_s τ_f ∧
  BC.SharedSubtype Γ τ_s τ_f ∧
  BC.Compat τ_c τ_p ∧
  LftLe Γ β α_s ∧
  LftLe Γ α_s α ∧
  LftLive Γ β

/-- Every concrete mutable loan inside `v` satisfies its regular/shared future contracts. -/
def Value.MutLoanLinked (Γ : LftCtx) (v : Value) : Prop :=
  ∀ {Q : BC.PathElems} {ℓ : LoanId} {α_s α : Lifetime}
    {τ_s τ_f : BC.Value},
    Read v Q (.mutLoan ℓ α_s α τ_s τ_f) →
    BC.LftLe Γ α_s α ∧
    BC.Subtype Γ τ_s τ_f ∧
    BC.SharedSubtype Γ τ_s τ_f

def Value.MutBorrowLinked (Γ : LftCtx) (Ω : Env) (v : Value) : Prop :=
  ∀ {Q : BC.PathElems} {ℓ : LoanId} {β : Lifetime}
    {τ_p : BC.Value} {v_c : Value},
    Read v Q (.mutBorrow ℓ β τ_p v_c) →
    ∃ (π_l : BC.Path) (α_s α : Lifetime) (τ_s τ_f : BC.Value),
      EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) ∧
      BC.LftLe Γ β α_s

def Value.SharedBorrowLinked (Γ : LftCtx) (Ω : Env) (v : Value) : Prop :=
  ∀ {Q : BC.PathElems} {ℓ : LoanId} {P : Projs}
    {α : Lifetime} {τ : BC.Value},
    Read v Q (.shrBorrow ℓ P α τ) →
    ∃ (π_l π' : BC.Path) (β : Lifetime) (v_l v' : Value),
      EnvRead Ω π_l (.shrLoan ℓ β v_l) ∧
      BC.LftLe Γ α β ∧
      PlaceEval Γ Ω π_l v_l P (.deref α) v' π' ∧
      SharedSubtypeVT Γ Ω v' τ

/-- Every virtual mutable loan inside `v` contains a value of its future type. -/
def Value.VmlTyped (Γ : LftCtx) (Ω : Env) (v : Value) : Prop :=
  ∀ {P : BC.PathElems} {α_s α : Lifetime} {w : Value}
    {τ_s τ_f : BC.Value},
    Read v P (.virtualMutLoan α_s α w τ_s τ_f) →
    HasType (Γ.kill α) Ω w τ_f

/-! ### Well-typedness of a value

`WellTyped Γ v` walks a value checking internal consistency. The mutable-borrow case (given by
the user) requires the current value to have a type compatible with the promise type. The other
cases are structural (INFERRED — see the file header). Shared loan/borrow *consistency* is
handled by `Env.WellFormed`, not here. -/
-- TODO: remove the `Ω : Env`: we don't need it
inductive WellTyped (Γ : LftCtx) (Ω : Env) : Value → Prop where
  | lit : ∀ {v : Value} {lv : Literal}, v = .lit lv → WellTyped Γ Ω v
  | pair : ∀ {v v₁ v₂ : Value},
      v = .pair v₁ v₂ →
      WellTyped Γ Ω v₁ →
      WellTyped Γ Ω v₂ →
      WellTyped Γ Ω v
  | mutLoan : ∀ {v : Value} {ℓ : LoanId} {α_s α : Lifetime} {τ_s τ_f : BC.Value},
      -- TODO: for `ML l alpha_0 alpha tau_f tau_s` we should have:
      -- Gamma |- alpha_s <= alpha
      -- subtypeSeq Gamma (tau_f :: tau_s)
      v = .mutLoan ℓ α_s α τ_s τ_f → WellTyped Γ Ω v
  /-- The interesting case: `Γ ⊢ v_cur ≤ τ_c` and `τ_c ~ τ_p`. -/
  | mutBorrow : ∀ {v v_cur : Value} {ℓ : LoanId} {α : Lifetime} {τ_p τ_c : BC.Value},
      -- TODO: for MB l alpha_0 alpha^? tau_p v_c we should have:
      -- Gamma |- alpha^? <= alpha_0
      -- v_c ~ tau_p
      v = .mutBorrow ℓ α τ_p v_cur →
      HasType Γ Ω v_cur τ_c →
      BC.Compat τ_c τ_p →
      WellTyped Γ Ω v_cur →
      WellTyped Γ Ω v
  | virtualMutLoan : ∀ {v v_inner : Value} {α_s α : Lifetime}
      {τ_s τ_f : BC.Value},
      -- TODO: for `VML l alpha_0 alpha v tau_f tau_s` we should have:
      -- Gamma |- alpha_0 <= alpha
      -- subtypeSequence (Gamma.kill alpha_0) tau_f tau_s
      -- Gamma.kill alpha_0 |- v <= tau_f // this means: ∃ tau, v.toBC tau /\ Gamma.kill alpha_0 |- tau <= tau_f
      v = .virtualMutLoan α_s α v_inner τ_s τ_f →
      WellTyped Γ Ω v_inner →
      WellTyped Γ Ω v
  | fakeMutLoan : ∀ {v v_inner : Value} {α : Option Lifetime},
      v = .fakeMutLoan α v_inner →
      WellTyped Γ Ω v_inner →
      WellTyped Γ Ω v
  | shrLoan : ∀ {v v_inner : Value} {ℓ : LoanId} {α : Lifetime},
      v = .shrLoan ℓ α v_inner →
      WellTyped Γ Ω v_inner →
      WellTyped Γ Ω v
  | shrBorrow : ∀ {v : Value} {ℓ : LoanId} {P : Projs} {α : Lifetime} {τ : BC.Value},
      -- TODO: for SB l p alpha_0 tau_0 alpha^? tau we should have:
      -- Gamma |- alpha^? <= alpha_0
      -- Gamma |- tau_0 <=^& tau
      v = .shrBorrow ℓ P α τ → WellTyped Γ Ω v
  | box : ∀ {v v_inner : Value},
      v = .box v_inner →
      WellTyped Γ Ω v_inner →
      WellTyped Γ Ω v
  | bot : ∀ {v : Value} {v_inner : Option Value} {τ : BC.Value},
      v = .bot v_inner τ →
      -- TODO: this is wrong. We should have:
      -- Gamma |- v_inner <= bot // forgettable
      -- v_inner ~ tau
      (∀ w ∈ v_inner, Forgettable Γ Ω none w) →
      (∀ w ∈ v_inner, ∃ τ_w, ToBC w τ_w ∧ BC.Compat τ_w τ) →
      (∀ w ∈ v_inner, WellTyped Γ Ω w) →
      WellTyped Γ Ω v

/-- Reading a sub-value of a well-typed value yields a well-typed value. -/
theorem WellTyped.read {Γ : LftCtx} {Ω : Env}
    {w r : Value} {P : BC.PathElems}
    (hwt : WellTyped Γ Ω w) (hr : Read w P r) :
    WellTyped Γ Ω r := by
  induction hr with
  | base _ hv => subst hv; exact hwt
  | derefBox he0 _ _ ih =>
      subst he0; cases hwt with
      | box he hb => injection he with h; subst h; exact ih hb
      | _ => simp_all
  | derefMutBorrow he0 _ _ ih =>
      subst he0; cases hwt with
      | mutBorrow he _ _ hb =>
          injection he with _ _ _ h; subst h; exact ih hb
      | _ => simp_all
  | virtualMutLoan he0 _ _ ih =>
      subst he0; cases hwt with
      | virtualMutLoan he hb =>
          injection he with _ _ h _ _
          subst h
          exact ih hb
      | _ => simp_all
  | fakeMutLoan he0 _ _ ih =>
      subst he0; cases hwt with
      | fakeMutLoan he hb =>
          injection he with _ h
          subst h
          exact ih hb
      | _ => simp_all
  | bot he0 _ _ ih =>
      subst he0; cases hwt with
      | bot he _ _ hb =>
          injection he with h _; subst h
          exact ih (hb _ (by simp))
      | _ => simp_all
  | shrLoan he0 _ _ ih =>
      subst he0; cases hwt with
      | shrLoan he hb => injection he with _ _ h; subst h; exact ih hb
      | _ => simp_all
  | fieldFst he0 _ _ ih =>
      subst he0; cases hwt with
      | pair he hb1 _ => injection he with h _; subst h; exact ih hb1
      | _ => simp_all
  | fieldSnd he0 _ _ ih =>
      subst he0; cases hwt with
      | pair he _ hb2 => injection he with _ h; subst h; exact ih hb2
      | _ => simp_all

theorem WellTyped.mapEnv {Γ : LftCtx} {Ω Ω' : Env} {v : Value}
    (hmap : Ω.MutLoansInto Ω') (h : WellTyped Γ Ω v) :
    WellTyped Γ Ω' v := by
  induction h with
  | lit hv => exact .lit hv
  | pair hv h₀ h₁ ih₀ ih₁ => exact .pair hv ih₀ ih₁
  | mutLoan hv => exact .mutLoan hv
  | mutBorrow hv hty hc hinner ih =>
      exact .mutBorrow hv
        (.intro (.refl rfl) (ToBC.total _))
        (BC.Compat.trans hty.toBCCompatible hc) ih
  | virtualMutLoan hv hinner ih => exact .virtualMutLoan hv ih
  | shrLoan hv hinner ih => exact .shrLoan hv ih
  | shrBorrow hv => exact .shrBorrow hv
  | box hv hinner ih => exact .box hv ih
  | bot hv hforget hcompat hinner ih =>
      exact .bot hv
        (fun w hw => (hforget w hw).mapEnv hmap)
        hcompat
        (fun w hw => ih w hw)

theorem Value.VmlTyped.mapEnv {Γ : LftCtx} {Ω Ω' : Env}
    {v : Value} (hmap : Ω.MutLoansInto Ω')
    (h : v.VmlTyped Γ Ω) :
    v.VmlTyped Γ Ω' := by
  intro P α_s α w τ_s τ_f hread
  exact (h hread).mapEnv hmap

/-! ### Environment well-formedness (the simulation invariant)

`Env.WellFormed Γ Ω` bundles all state invariants. Loans/borrows are located by reading the
environment at a path (`EnvRead Ω π (…)`); two such paths being *disjoint* (`Path.Disjoint`)
means the loan and borrow occupy distinct, non-nested locations. -/

/-- Interpret a place projection as a path projection, so a shared borrow's stored projection
    can be followed into the shared loan's value via `Read`. (INFERRED modeling of the
    reference's informal `v[proj]`.) -/
def projToPathElem : BC.Proj → BC.PathElem
  | .deref => .deref
  | .fst => .fst
  | .snd => .snd

structure Env.WellFormed (Γ : LftCtx) (Ω : Env) : Prop where
  /-- The lifetime context is well-formed. -/
  lftWf : LftCtxWellFormed Γ
  /-- Every binding value is well-typed. -/
  bindingsWt : ∀ p ∈ Ω.bindings, WellTyped Γ Ω p.2
  /-- Every mutable loan has a matching, disjoint mutable borrow (`relatedMutb`). -/
  mlToMb : ∀ {π_l : Path} {ℓ : LoanId} {α_s α : Lifetime}
      {τ_s τ_f : BC.Value},
      EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) →
      ∃ (π_b : Path) (β : Lifetime) (τ_p : BC.Value) (v_cur : Value) (τ_c : BC.Value),
        EnvRead Ω π_b (.mutBorrow ℓ β τ_p v_cur) ∧ ToBC v_cur τ_c ∧
        BC.Path.Disjoint π_l π_b ∧
        relatedMutb Γ α_s α τ_s τ_f β τ_p τ_c
  /-- Every mutable borrow has a matching, disjoint mutable loan (`relatedMutb`). -/
  mbToMl : ∀ {π_b : Path} {ℓ : LoanId} {β : Lifetime} {τ_p : BC.Value} {v_cur : Value},
      EnvRead Ω π_b (.mutBorrow ℓ β τ_p v_cur) →
      ∃ (π_l : Path) (α_s α : Lifetime) (τ_s τ_f τ_c : BC.Value),
        EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) ∧ ToBC v_cur τ_c ∧
        BC.Path.Disjoint π_l π_b ∧
        relatedMutb Γ α_s α τ_s τ_f β τ_p τ_c
  /-- For every mutable borrow, the promise type is compatible with the current type. -/
  -- TODO: remove: this is a local property, subsumed by WellTyped
  borrowPromiseCompat : ∀ {π : Path} {ℓ : LoanId} {β : Lifetime} {τ_p : BC.Value} {v_cur : Value},
      EnvRead Ω π (.mutBorrow ℓ β τ_p v_cur) →
      ∃ τ_c : BC.Value, ToBC v_cur τ_c ∧ BC.Compat τ_p τ_c
  /-- All lifetimes used in the environment are live. -/
  allLive : Env.AllLive Γ Ω
  /-- Mutable loans are unique per loan id. -/
  mlUnique : ∀ {π π' : Path} {ℓ : LoanId}
      {α_s α α'_s α' : Lifetime} {τ_s τ_f τ'_s τ'_f : BC.Value},
      EnvRead Ω π (.mutLoan ℓ α_s α τ_s τ_f) →
      EnvRead Ω π' (.mutLoan ℓ α'_s α' τ'_s τ'_f) → π' = π
  /-- Mutable borrows are unique per loan id. -/
  mbUnique : ∀ {π π' : Path} {ℓ : LoanId} {β β' : Lifetime} {τ_p τ_p' : BC.Value} {v v' : Value},
      EnvRead Ω π (.mutBorrow ℓ β τ_p v) → EnvRead Ω π' (.mutBorrow ℓ β' τ_p' v') → π' = π
  /-- Shared loans are unique per loan id. Shared borrows themselves need not be unique. -/
  slUnique : ∀ {π π' : Path} {ℓ : LoanId} {α α' : Lifetime} {v v' : Value},
      EnvRead Ω π (.shrLoan ℓ α v) →
      EnvRead Ω π' (.shrLoan ℓ α' v') → π' = π
  /-- Every shared borrow has a corresponding, disjoint shared loan; following the borrow's
      place projections into the loan value yields a value that shared-subtypes the borrow's
      type. Place evaluation is used here because it is insensitive to explicit retargeting
      wrappers such as shared loans and virtual bottoms. -/
  sbToSl : ∀ {π_b : Path} {ℓ : LoanId} {P : Projs} {α : Lifetime} {τ_b : BC.Value},
      EnvRead Ω π_b (.shrBorrow ℓ P α τ_b) →
      ∃ (π_l π' : Path) (β : Lifetime) (v_l v' : Value),
        EnvRead Ω π_l (.shrLoan ℓ β v_l) ∧ BC.Path.Disjoint π_l π_b ∧
        -- TODO: the lifetime comparison should be between the borrow initial lifetime α_0 and the loan lifetime
        -- TODO: no need for `BC.Compat v'.toBC τ_b`: this should be implied by
        -- `SharedSubtypeVT Γ Ω v' τ_b` (you will prove the relevant theorem if needs be)
        LftLe Γ α β ∧ PlaceEval Γ Ω π_l v_l Pv'.toBC τ_b (.deref α) v' π' ∧
        SharedSubtypeVT Γ Ω v' τ_b ∧ BC.Compat v'.toBC τ_b

theorem Env.virtualBottomForgettable_of_bindingsWt
    {Γ : LftCtx} {Ω : Env}
    (hwt : ∀ p ∈ Ω.bindings, WellTyped Γ Ω p.2)
    {π : Path} {v : Value} {τ : BC.Value}
    (hread : EnvRead Ω π (.bot (some v) τ)) :
    Forgettable Γ Ω none v := by
  cases hread with
  | base hlook hr =>
      obtain ⟨p, hp, hv⟩ := Option.map_eq_some_iff.mp hlook
      have hroot := hwt p (List.mem_of_getElem? hp)
      rw [hv] at hroot
      have hbot := WellTyped.read hroot hr
      cases hbot with
      | bot he hforget _ _ =>
          injection he with h _
          subst h
          exact hforget v (by simp)
      | _ => simp_all

theorem Env.WellFormed.virtualBottomForgettable
    {Γ : LftCtx} {Ω : Env} (h : Env.WellFormed Γ Ω)
    {π : Path} {v : Value} {τ : BC.Value}
    (hread : EnvRead Ω π (.bot (some v) τ)) :
    Forgettable Γ Ω none v :=
  Env.virtualBottomForgettable_of_bindingsWt h.bindingsWt hread

/-- Persistent anonymous bindings must be droppable. Held tuple intermediates are represented by
    a separate prefix and are intentionally excluded from this predicate. -/
def Env.AnonDroppable (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {b : TypedBinder} {v : Value}, (b, v) ∈ Ω.bindings → b.binder = .anon →
    Forgettable Γ Ω none v

def Env.VirtualBottomPartiallyForgettable
    (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {π : BC.Path} {v : Value} {τ : BC.Value},
    EnvRead Ω π (.bot (some v) τ) →
    PartialForgettable Γ Ω none v

/-- Every reachable virtual mutable loan satisfies its fixed shared/current contract. -/
def Env.VmlLinked (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {π : Path} {α_s α : Lifetime} {v : Value}
    {τ_s τ_f : BC.Value},
    EnvRead Ω π (.virtualMutLoan α_s α v τ_s τ_f) →
    BC.LftLe Γ α_s α ∧
    BC.Subtype Γ τ_s τ_f ∧
    BC.SharedSubtype Γ τ_s τ_f

/-- Every reachable virtual mutable loan contains a value of its future type. -/
def Env.VmlTyped (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {π : Path} {α_s α : Lifetime} {v : Value}
    {τ_s τ_f : BC.Value},
    EnvRead Ω π (.virtualMutLoan α_s α v τ_s τ_f) →
    HasType (Γ.kill α) Ω v τ_f

/-- One direct mutable-borrow dependency edge. -/
inductive DirectBorrowDep (Ω : Env) (source target : LoanId) : Prop where
  | mutLoan : ∀ {π : Path} {Q : BC.PathElems} {ℓ ℓ' : LoanId}
      {α α'_s α' : Lifetime} {τ_p τ'_s τ'_f : BC.Value} {v : Value},
      source = ℓ →
      target = ℓ' →
      EnvRead Ω π (.mutBorrow ℓ α τ_p v) →
      Read v Q (.mutLoan ℓ' α'_s α' τ'_s τ'_f) →
      DirectBorrowDep Ω source target
  | mutBorrow : ∀ {π : Path} {Q : BC.PathElems} {ℓ ℓ' : LoanId}
      {α β : Lifetime} {τ_p τ'_p : BC.Value} {v v' : Value},
      source = ℓ →
      target = ℓ' →
      EnvRead Ω π (.mutBorrow ℓ α τ_p v) →
      Read v Q (.mutBorrow ℓ' β τ'_p v') →
      DirectBorrowDep Ω source target

/-- Transitive borrow dependency `Ω ⊢ ℓ ↢ ℓ'`. -/
def BorrowDep (Ω : Env) : LoanId → LoanId → Prop :=
  Relation.TransGen (DirectBorrowDep Ω)

namespace BorrowDep

theorem trans {Ω : Env} {ℓ ℓ₀ ℓ' : LoanId}
    (h₀ : BorrowDep Ω ℓ ℓ₀) (h₁ : BorrowDep Ω ℓ₀ ℓ') :
    BorrowDep Ω ℓ ℓ' :=
  Relation.TransGen.trans h₀ h₁

theorem mutLoan {Ω : Env} {π : Path} {Q : BC.PathElems}
    {ℓ ℓ' : LoanId} {α α'_s α' : Lifetime}
    {τ_p τ'_s τ'_f : BC.Value} {v : Value}
    (hread : EnvRead Ω π (.mutBorrow ℓ α τ_p v))
    (hinner : Read v Q (.mutLoan ℓ' α'_s α' τ'_s τ'_f)) :
    BorrowDep Ω ℓ ℓ' :=
  Relation.TransGen.single (.mutLoan rfl rfl hread hinner)

theorem mutBorrow {Ω : Env} {π : Path} {Q : BC.PathElems}
    {ℓ ℓ' : LoanId} {α β : Lifetime} {τ_p τ'_p : BC.Value}
    {v v' : Value}
    (hread : EnvRead Ω π (.mutBorrow ℓ α τ_p v))
    (hinner : Read v Q (.mutBorrow ℓ' β τ'_p v')) :
    BorrowDep Ω ℓ ℓ' :=
  Relation.TransGen.single (.mutBorrow rfl rfl hread hinner)

end BorrowDep

/-- The transitive borrow-dependency graph has no cycle. -/
def Env.BorrowAcyclic (Ω : Env) : Prop :=
  ∀ ℓ ∈ Ω.loanSet, ¬ BorrowDep Ω ℓ ℓ

/-- The structural simulation invariant, excluding borrow-graph acyclicity. `held` is a
    distinguished prefix of intermediate operand results; only anonymous bindings in the
    persistent base `Ω` must be droppable. -/
def Env.CoreSimInvariant (Γ : LftCtx) (held : List Value) (Ω : Env) : Prop :=
  Env.WellFormed Γ (Env.consAnonList held Ω) ∧
  Env.VmlLinked Γ (Env.consAnonList held Ω) ∧
  Env.VmlTyped Γ (Env.consAnonList held Ω) ∧
  Env.VirtualBottomPartiallyForgettable Γ (Env.consAnonList held Ω) ∧
  Env.AnonDroppable Γ Ω

/-- Full simulation invariant: the core invariant plus an acyclic borrow graph. -/
def Env.SimInvariant (Γ : LftCtx) (held : List Value) (Ω : Env) : Prop :=
  Env.CoreSimInvariant Γ held Ω ∧
  Env.BorrowAcyclic (Env.consAnonList held Ω)

/-! ### Well-formedness of a value paired with an environment

`(v, Ω)` is well-formed iff the environment extended with an anonymous binding `_ ↦ v` is
well-formed (`Env.consAnon`, defined in `Env.lean`). The anonymous binder's type annotation is
immaterial to `Env.WellFormed` (whose conditions read binding *values*, not their annotations). -/

/-- `Γ ⊢ wellFormed (v, Ω)`. -/
def WellFormedVal (Γ : LftCtx) (v : Value) (Ω : Env) : Prop :=
  Env.WellFormed Γ (Env.consAnon v Ω)

end BorrowCheck.LLBCA
