/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant — Auxiliary definitions for the LLBC^α ⇔ BC simulation.

  These formalize the invariant used to relate an LLBC^α state to a BC (Borrow Calculus) state.
  The core specification (`Env.WellFormed`) and the shapes below follow the user's hand-written
  specification for the simulation.

  Value-local consistency is expressed by `Value.WellFormed`; this file only
  retains cross-value and environment-level obligations.
-/
module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.EvalRvalue
public import BorrowCheck.LLBCA.Proofs.Reorganization
public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Proofs.Anchors
public import BorrowCheck.LLBCA.HiddenCtx
public import BorrowCheck.LLBCA.Proofs.Stage7
public import BorrowCheck.LLBCA.Proofs.WfCtx
public import BorrowCheck.LLBCA.Proofs.ProtW
public import BorrowCheck.LLBCA.Proofs.FrzMono
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeadForms
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeepBot
public import BorrowCheck.LLBCA.Proofs.FlipTwins
public import BorrowCheck.LLBCA.Proofs.CheckedCyclicRefinement
public import BorrowCheck.LLBCA.Proofs.Expand
public import BorrowCheck.LLBCA.Compatibility
public import BorrowCheck.LLBCA.Proofs.Linkage
public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.Lifetime
public import BorrowCheck.LLBCA.Proofs.HasNoVariable
public import BorrowCheck.LLBCA.Proofs.TyVarCtx
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.Defs
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.FunDeclWellFormed
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.TargetSupport
public import BorrowCheck.LLBCA.Proofs.EraseCyclicSets
public import BorrowCheck.LLBCA.Proofs.FksV1
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeadFormsHeader

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftLe)

/-! ### Relation between a mutable loan and its mutable borrow -/

/-- Every concrete mutable loan inside `v` satisfies its regular/shared future contracts.

    The future sequence is quantified existentially over the enclosing
    shared-loan set: reading into `v` resets that set at every borrow and grows
    it at every visible shared loan, so no fixed index describes a loan found at
    an arbitrary depth. -/
def Value.MutLoanLinked (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v : Value) : Prop :=
  ∀ {Q : PathElems} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty},
    Read v Q (.mutLoan vis ℓ α₀ α τ_f τs) →
    BC.LftLe Γ (some α₀) (some α) ∧ ∃ Α : BC.LftSet, subtypeSequence D Δ Γ Α τ_f τs

/-! ### Environment well-formedness (the simulation invariant)

`Env.WellFormed D Δ Γ Ω` contains structural cross-value obligations;
`Env.WellFormedAndLive D Δ Γ Ω` additionally requires every lifetime stored
in the environment to be valid. The local well-formedness of the bindings and the
links between loans and borrows (the fields suffixed `H`) are stated in
`Γ^Ω` (`Env.hctx`, `doc/Proofs/llbca.typ`, § Self-referential values); the
theorems without the suffix restate the links in `Γ`. Lifetime-context well-formedness is intrinsic
to `Γ`. Loans/borrows are located by reading the
environment at a path (`EnvRead Ω π (…)`); two such paths being *disjoint*
(`Path.Disjoint`) means the loan and borrow occupy distinct, non-nested
locations. -/

structure Env.WellFormed (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (allowDead : Bool := false) : Prop where
  /-- Every type declaration of the declaration context is well formed. -/
  declsWf : D.WellFormed
  /-- Concretizations and all type-variable constraints are well formed. -/
  tyVarsWf : TyVarCtx.WellFormed D Δ Γ
  /-- Every binding value is well-formed in `Γ^Ω` (`Env.hctx`), in which the hidden
      lifetimes are live (`doc/Proofs/llbca.typ`, § Self-referential values). A top-level
      binding has no enclosing shared loan, so its index is `∅`. -/
  bindingsWf : ∀ p ∈ Ω.bindings,
    p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ allowDead
  /-- Every mutable loan has a matching mutable borrow (`relatedMutb`), which may be a pinned
      mutable borrow (`doc/Proofs/llbca.typ`, § Self-referential values, *Pinned links*).
      The obligation is imposed on visible and hidden loans alike: hiding a loan
      only removes it from the BC view, it does not remove it from the LLBCα
      environment.

      Because ADT declarations may be recursive, the borrow graph need not be
      acyclic and the loan may sit *inside* its own borrow, so no disjointness
      is claimed here. What does hold — and is a general fact about paths, not
      an invariant — is that the two paths are either disjoint or the loan lies
      under the borrow, since a mutable loan is a leaf. -/
  mlToMbH : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {α_l₀ α_l : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
      EnvRead Ω π_l (.mutLoan vis ℓ α_l₀ α_l τ_f τs) →
      ∃ (π_b : Path) (α_b₀ : Lifetime) (α_b : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (v_cur : Value),
        (EnvRead Ω π_b (.mutBorrow ℓ α_b₀ α_b τ_p_0 τ_p v_cur) ∨
          ∃ τ_c, EnvRead Ω π_b (.pinnedMutBorrow ℓ α_b₀ α_b τ_p_0 τ_p τ_c v_cur)) ∧
        relatedMutb D Δ (Env.hctx Γ Ω) α_l₀ α_b₀ τ_f τ_p
  /-- Every mutable borrow has a matching mutable loan (`relatedMutb`). -/
  mbToMlH : ∀ {π_b : Path} {ℓ : LoanId} {α_b₀ : Lifetime}
      {α_b : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_cur : Value},
      EnvRead Ω π_b (.mutBorrow ℓ α_b₀ α_b τ_p_0 τ_p v_cur) →
      ∃ (π_l : Path) (vis : Bool) (α_l₀ α_l : Lifetime)
        (τ_f : BC.Ty) (τs : List BC.Ty),
        EnvRead Ω π_l (.mutLoan vis ℓ α_l₀ α_l τ_f τs) ∧
        relatedMutb D Δ (Env.hctx Γ Ω) α_l₀ α_b₀ τ_f τ_p
  /-- Every cyclic mutable loan has a matching cyclic mutable borrow, whose
      content is typed at the loan's *base future type*. A cyclic mutable
      borrow is a dead borrow, so `Value.WellFormed` deliberately does not relate
      its content to its own promise type `τ_p`; this cross-value link is what
      `ReorgEnd-CyclicMutableBorrow` consumes to build its `subtypedValSequence`,
      exactly as `relatedMutb` serves `ReorgEnd-MutableBorrow-Kill`.

      Under `Env.ClosedCycles` the loan additionally lies inside that borrow;
      during lifetime-ending reorganization that containment is deliberately
      dropped, because breaking the cycle is exactly what moves the loan out.

      Both halves of the pair store the same lifetime set `Α_c`. -/
  cmlToCmbH : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty},
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ (π_b : Path) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Ty) (v_c : Value),
        EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) ∧
        HasType D Δ (Env.hctx Γ Ω) ∅ v_c τ_f
  /-- Every cyclic mutable borrow has a matching cyclic mutable loan, storing
      the same lifetime set `Α_c`. -/
  cmbToCmlH : ∀ {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value},
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ (π_l : Path) (vis : Bool) (α : Option Lifetime)
        (τ_f : BC.Ty) (τs : List BC.Ty),
        EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) ∧
        HasType D Δ (Env.hctx Γ Ω) ∅ v_c τ_f
  /-- Pending reservations agree on both real lifetimes and both base contracts. -/
  rlToRbH : ∀ {π_l : Path} {res vis : Bool} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime}
      {τ_p_l τ_f_l : BC.Ty} {τ_s_l : List BC.Ty} {v_c : Value},
      EnvRead Ω π_l (.resLoan res ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) →
      ∃ (π_b : Path) (res_b : Bool) (α_b : Lifetime) (β_b : Option Lifetime)
        (τ_p_b τ_f_b_0 τ_f_b : BC.Ty) (τ_s_b : List BC.Ty),
        EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) ∧
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ_p_l τ_p_b ∧
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ_f_b τ_f_l
  rbToRlH : ∀ {π_b : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
      {β_b : Option Lifetime} {τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_b : List BC.Ty},
      EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) →
      ∃ (π_l : Path) (res vis : Bool) (α_l β_l : Option Lifetime)
        (τ_p_l τ_f_l : BC.Ty) (τ_s_l : List BC.Ty) (v_c : Value),
        EnvRead Ω π_l (.resLoan res ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) ∧
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ_p_l τ_p_b ∧
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ_f_b τ_f_l
  /-- CRB is the whole borrow; CRL retains its current value at the base snapshot type.
      Both halves of the pair store the same lifetime set `Α_c`. -/
  crlToCrbH : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β_l : Lifetime} {τ_f_l : BC.Ty} {τ_s_l : List BC.Ty} {v_c : Value},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c) →
      ∃ (π_b : Path) (β_b : Option Lifetime) (τ_f_b_0 τ_f_b τ_p : BC.Ty)
        (τ_s_b : List BC.Ty),
        EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b) ∧
        HasType D Δ (Env.hctx Γ Ω) ∅ v_c τ_p ∧
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ_f_b τ_f_l
  crbToCrlH : ∀ {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β_b : Option Lifetime} {τ_f_b_0 τ_f_b τ_p : BC.Ty} {τ_s_b : List BC.Ty},
      EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b) →
      ∃ (π_l : Path) (vis : Bool) (β_l : Lifetime) (τ_f_l : BC.Ty)
        (τ_s_l : List BC.Ty) (v_c : Value),
        EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c) ∧
        HasType D Δ (Env.hctx Γ Ω) ∅ v_c τ_p ∧
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ_f_b τ_f_l
  /-- UNICITY (loans): a loan identifier designates at most one loan, of at most
      one kind. Mutable, shared, reserved, and cyclic loans share one namespace. -/
  loanUnique : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' →
      v.loanId = some ℓ → v'.loanId = some ℓ → π' = π
  /-- UNICITY (borrows): a loan identifier designates at most one mutable
      borrow, ordinary, reserved, or cyclic. Shared borrows are not unique, but cannot
      share an identifier with a mutable borrow, since both would then have to
      own a loan of their own kind at the same place. -/
  borrowUnique : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' →
      v.mutBorrowId = some ℓ → v'.mutBorrowId = some ℓ → π' = π
  /-- Every shared borrow has a corresponding shared loan, whose value shared-subtypes the
      borrow's initial type. The borrow may be nested inside its matching loan. -/
  sbToSlH : ∀ {π_b : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Ty}
      {α : Option Lifetime} {τ : BC.Ty},
      EnvRead Ω π_b (.shrBorrow ℓ α₀ τ₀ α τ) →
      ∃ (π_l : Path) (vis : Bool) (β : Option Lifetime) (v_l : Value),
        EnvRead Ω π_l (.shrLoan vis ℓ β v_l) ∧ LftLe (Env.hctx Γ Ω) (some α₀) β ∧
        SharedSubtypeVT D Δ (Env.hctx Γ Ω) v_l τ₀
  /-- Physical symbolic tags agree on their concrete value, regardless of flags. -/
  symbolicAgreement : ∀ {π π' : Path} {s : SymbolicId} {vis vis' : Bool}
      {v_lit v'_lit : Literal},
      EnvRead Ω π (.lit (some (s, vis)) v_lit) →
      EnvRead Ω π' (.lit (some (s, vis')) v'_lit) →
      v_lit.lit = v'_lit.lit
  /-- A conditional's selected payload agrees with any physical occurrence of its flag. -/
  symbolicConditionalAgreement : ∀ {π π' : Path} {s : SymbolicId} {v_lit : Literal}
      {vis b : Bool} {v : Value} {τ_i_0 τ : BC.Ty},
      EnvRead Ω π (.lit (some (s, vis)) v_lit) →
      EnvRead Ω π' (.ifThenElse s b v τ_i_0 τ) →
      v_lit.lit = .bool b
  /-- Every physical occurrence of a guard records the same selected branch. -/
  conditionalAgreement : ∀ {π π' : Path} {s : SymbolicId} {b b' : Bool}
      {v v' : Value} {τ_i_0 τ τ'_i_0 τ' : BC.Ty},
      EnvRead Ω π (.ifThenElse s b v τ_i_0 τ) →
      EnvRead Ω π' (.ifThenElse s b' v' τ'_i_0 τ') →
      b = b'

/-- `Γ ∪ {X, ∅}` derives the constraints of `Γ` and only adds live lifetimes: the facts that
    survive killing lifetimes (lifetime inclusion, subtyping, typing) transfer from it to `Γ`. -/
theorem BC.Ctx.Le.extend_nil (Γ : LftCtx) (X : List Lifetime) :
    BC.Ctx.Le (Γ.extend X []) Γ := by
  refine ⟨?_, ?_⟩
  · intro c hc
    have hc' : c ∈ Γ.constraints := by
      simpa [LftCtx.extend, LftCtx.kill] using hc
    exact LftLe.assum hc'
  · intro x hx
    exact BC.LftDead.dead rfl fun hΓ => hx ((BC.LftCtx.extend_nil_live Γ X x).2 (Or.inl hΓ))

/-- A lifetime dead in `Γ ∪ {X, ∅}` is dead in `Γ`. -/
theorem BC.LftDead.of_extend_nil {Γ : LftCtx} {X : List Lifetime} {α : Option Lifetime}
    (h : BC.LftDead (Γ.extend X []) α) : BC.LftDead Γ α := by
  cases h with
  | dead hdeq hα => cases hdeq; exact .dead rfl fun hΓ => hα ((BC.LftCtx.extend_nil_live Γ X _).2 (Or.inl hΓ))
  | emptyDead hdeq => cases hdeq; exact .emptyDead rfl

/-- `Γ ∪ {X, ∅}` has the frozen lifetimes of `Γ`. -/
theorem BC.LftCtx.extend_nil_frozen (Γ : LftCtx) (X : List Lifetime) :
    (Γ.extend X []).frozen = Γ.frozen := by
  simp [LftCtx.extend, LftCtx.kill]

/-- Adding lifetimes that are already live, with no constraint, leaves `Γ` unchanged. -/
theorem BC.LftCtx.extend_nil_of_live {Γ : LftCtx} {X : List Lifetime}
    (h : ∀ x ∈ X, x ∈ Γ.live) : Γ.extend X [] = Γ := by
  have hlive : Γ.live ∪ X.toFinset = Γ.live :=
    Finset.union_eq_left.mpr fun x hx => h x (List.mem_toFinset.mp hx)
  cases Γ
  simp only [LftCtx.extend, LftCtx.kill] at hlive ⊢
  simp [hlive]


/-- `Γ ∪ {X, ∅}` keeps the constraints of `Γ`. -/
theorem BC.LftCtx.mem_extend_nil_constraints {Γ : LftCtx} {X : List Lifetime}
    {c : BC.LftConstraint} : c ∈ (Γ.extend X []).constraints ↔ c ∈ Γ.constraints := by
  simp [LftCtx.extend, LftCtx.kill]



/-- Lifetime inclusion survives adding live lifetimes `X` that `Γ` does not know, as long
    as the shorter side is not among them. -/
theorem BC.LftLe.extend_nil {Γ : LftCtx} {X : List Lifetime} {α β : Option Lifetime}
    (hX : ∀ x ∈ X, x ∉ Γ.live) (h : BC.LftLe Γ α β) (hα : ∀ a, α = some a → a ∉ X) :
    BC.LftLe (Γ.extend X []) α β := by
  have hdead : ∀ {γ : Option Lifetime}, BC.LftDead Γ γ → (∀ a, γ = some a → a ∉ X) →
      BC.LftDead (Γ.extend X []) γ := by
    intro γ hd hγ
    cases hd with
    | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
    | dead hdeq hn =>
        cases hdeq
        exact .dead rfl fun hl => ((BC.LftCtx.extend_nil_live Γ X _).1 hl).elim hn (hγ _ rfl)
  revert hα
  induction h with
  | refl heq => exact fun _ => .reflOld heq
  | assum hc => exact fun _ => .assum (BC.LftCtx.mem_extend_nil_constraints.mpr hc)
  | @trans a m b h₁ _ ih₁ ih₂ =>
      intro hα
      by_cases hm : ∀ x, m = some x → x ∉ X
      · exact .trans (ih₁ hα) (ih₂ hm)
      · obtain ⟨x, rfl, hx⟩ : ∃ x, m = some x ∧ x ∈ X := by
          by_contra hne
          exact hm fun x hx hmem => hne ⟨x, hx, hmem⟩
        have hda : BC.LftDead Γ a := (BC.LftDead.dead rfl (hX x hx)).leDead h₁
        exact .deadLe (hdead hda hα)
  | deadLe hd => exact fun hα => .deadLe (hdead hd hα)

/-- A weakening `Γ ≤ Γ'` lifts to `Γ ∪ {X, ∅} ≤ Γ' ∪ {X, ∅}` for lifetimes `X` that neither
    context knows. -/
theorem BC.Ctx.Le.extend_nil_mono {Γ Γ' : LftCtx} {X : List Lifetime}
    (h : BC.Ctx.Le Γ Γ') (hX : ∀ x ∈ X, x ∉ Γ.live) (hX' : ∀ x ∈ X, x ∉ Γ'.live) :
    BC.Ctx.Le (Γ.extend X []) (Γ'.extend X []) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    have hc' := BC.LftCtx.mem_extend_nil_constraints.mp hc
    exact BC.LftLe.extend_nil hX' (h.1 c hc')
      (fun a ha => by
        cases ha
        exact fun hx => hX _ hx (Γ.liveValid c hc').1)
  · intro x hx
    have hnot : x ∉ Γ.live ∧ x ∉ X := by
      constructor
      · exact fun hl => hx ((BC.LftCtx.extend_nil_live Γ X x).2 (Or.inl hl))
      · exact fun hm => hx ((BC.LftCtx.extend_nil_live Γ X x).2 (Or.inr hm))
    cases h.2 x hnot.1 with
    | emptyDead hdeq => cases hdeq
    | dead hdeq hn =>
        cases hdeq
        exact .dead rfl fun hl => ((BC.LftCtx.extend_nil_live Γ' X x).1 hl).elim hn hnot.2

/-- The hidden lifetimes are not live in `Γ`. -/
theorem Env.HiddenWf.not_live {Γ : LftCtx} {Ω : Env} (h : Env.HiddenWf Γ Ω) :
    ∀ x ∈ Ω.hidden, x ∉ Γ.live := by
  intro x hx hl
  have hmem : x ∈ Ω.hidden.toFinset ∩ Γ.lifetimes := by
    simp only [Finset.mem_inter, List.mem_toFinset, LftCtx.lifetimes, Finset.mem_union]
    exact ⟨hx, Or.inl hl⟩
  rw [h.2.1] at hmem
  simp at hmem

/-- `hidden_wf_end` keeps the hidden lifetimes out of the live lifetimes of `Γ`. -/
theorem Env.HiddenWfEnd.not_live {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (h : Env.HiddenWfEnd Γ Alpha Ω) : ∀ x ∈ Ω.hidden, x ∉ Γ.live := by
  intro x hx hl
  have hmem : x ∈ Ω.hidden.toFinset ∩ Γ.lifetimes := by
    simp only [Finset.mem_inter, List.mem_toFinset, LftCtx.lifetimes, Finset.mem_union]
    exact ⟨hx, Or.inl hl⟩
  rw [h.2.1] at hmem
  simp at hmem

mutual
/-- Hidden fold anchors are dead in every context. -/
theorem Value.AnchorsHidden.anchorsDead {Γ : LftCtx} : ∀ {v : Value},
    v.AnchorsHidden → v.AnchorsDead Γ
  | .lit _ _, _ => trivial
  | .var _ v, h => Value.AnchorsHidden.anchorsDead (v := v) h
  | .tuple vs, h => Values.AnchorsHidden.anchorsDead (vs := vs) h
  | .mutLoan .., _ => trivial
  | .mutBorrow _ _ _ _ _ v, h => Value.AnchorsHidden.anchorsDead (v := v) h
  | .pinnedMutBorrow _ _ _ _ _ _ v, h => Value.AnchorsHidden.anchorsDead (v := v) h
  | .deadMutBorrow .., _ => trivial
  | .cyclicMutLoan .., _ => trivial
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, h => Value.AnchorsHidden.anchorsDead (v := v) h
  | .virtualMutLoan _ _ v _ _, h => Value.AnchorsHidden.anchorsDead (v := v) h
  | .fakeMutLoan _ v, h => Value.AnchorsHidden.anchorsDead (v := v) h
  | .shrLoan _ _ _ v, h => Value.AnchorsHidden.anchorsDead (v := v) h
  | .shrBorrow .., _ => trivial
  | .deadShrBorrow .., _ => trivial
  | .resBorrow .., _ => trivial
  | .activatedResBorrow _ _ _ _ v, h => Value.AnchorsHidden.anchorsDead (v := v) h
  | .cyclicResBorrow .., _ => trivial
  | .resLoan _ _ _ _ _ v _ _ _ _ _, h => Value.AnchorsHidden.anchorsDead (v := v) h
  | .activatedResLoan _ _ _ _ _ v, h => Value.AnchorsHidden.anchorsDead (v := v) h
  | .cyclicResLoan _ _ _ _ _ _ _ v, h => Value.AnchorsHidden.anchorsDead (v := v) h
  | .box v, h => Value.AnchorsHidden.anchorsDead (v := v) h
  | .adt _ _ _ _ _ vs _ _ _, ⟨hζ, h⟩ =>
      ⟨hζ ▸ BC.LftDead.emptyDead rfl, Values.AnchorsHidden.anchorsDead (vs := vs) h⟩
  | .bot _ _, _ => trivial
  | .fnPtr .., _ => trivial
  | .ifThenElse _ _ v _ _, h => Value.AnchorsHidden.anchorsDead (v := v) h

theorem Values.AnchorsHidden.anchorsDead {Γ : LftCtx} : ∀ {vs : List Value},
    Values.AnchorsHidden vs → Values.AnchorsDead Γ vs
  | [], _ => trivial
  | v :: vs, ⟨h, hs⟩ =>
      ⟨Value.AnchorsHidden.anchorsDead (v := v) h, Values.AnchorsHidden.anchorsDead (vs := vs) hs⟩
end

/-- `hidden_wf` and `anchors_contained` give `hidden_wf_end` at the entry of a lifetime-ending
    phase. -/
theorem Env.HiddenWf.toEnd {Γ : LftCtx} {Ω : Env} (h : Env.HiddenWf Γ Ω)
    (Alpha : Finset Lifetime)
    (hc : ∀ b v, (b, v) ∈ Ω.bindings →
      v.AnchorsContained (Env.hctx (Γ.kill Alpha) Ω)) :
    Env.HiddenWfEnd Γ Alpha Ω :=
  ⟨h.1, h.2.1, h.2.2.1, fun b v hv => (h.2.2.2 b v hv).anchorsDead, hc⟩

/-- `mlToMbH` in a context `Γ'` that `Env.hctx Γ Ω` derives. -/
theorem Env.WellFormed.mlToMb_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {allowDead : Bool} (h : Env.WellFormed D Δ Γ Ω allowDead)
    {Γ' : LftCtx} (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ')
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {α_l₀ α_l : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty}
    (hr : EnvRead Ω π_l (.mutLoan vis ℓ α_l₀ α_l τ_f τs)) :
    ∃ (π_b : Path) (α_b₀ : Lifetime) (α_b : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (v_cur : Value),
        (EnvRead Ω π_b (.mutBorrow ℓ α_b₀ α_b τ_p_0 τ_p v_cur) ∨
          ∃ τ_c, EnvRead Ω π_b (.pinnedMutBorrow ℓ α_b₀ α_b τ_p_0 τ_p τ_c v_cur)) ∧
        relatedMutb D Δ Γ' α_l₀ α_b₀ τ_f τ_p := by
  obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur, hb, hrel⟩ := h.mlToMbH hr
  exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur, hb, hrel.1, hrel.2.mono hcl⟩

/-- `mbToMlH` in a context `Γ'` that `Env.hctx Γ Ω` derives. -/
theorem Env.WellFormed.mbToMl_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {allowDead : Bool} (h : Env.WellFormed D Δ Γ Ω allowDead)
    {Γ' : LftCtx} (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ')
    {π_b : Path} {ℓ : LoanId} {α_b₀ : Lifetime} {α_b : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {v_cur : Value}
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α_b₀ α_b τ_p_0 τ_p v_cur)) :
    ∃ (π_l : Path) (vis : Bool) (α_l₀ α_l : Lifetime)
        (τ_f : BC.Ty) (τs : List BC.Ty),
        EnvRead Ω π_l (.mutLoan vis ℓ α_l₀ α_l τ_f τs) ∧
        relatedMutb D Δ Γ' α_l₀ α_b₀ τ_f τ_p := by
  obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hl, hrel⟩ := h.mbToMlH hr
  exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hl, hrel.1, hrel.2.mono hcl⟩

/-- `cmlToCmbH` in a context `Γ'` that `Env.hctx Γ Ω` derives. -/
theorem Env.WellFormed.cmlToCmb_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {allowDead : Bool} (h : Env.WellFormed D Δ Γ Ω allowDead)
    {Γ' : LftCtx} (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ')
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hr : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ∃ (π_b : Path) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Ty) (v_c : Value),
        EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) ∧
        HasType D Δ Γ' ∅ v_c τ_f := by
  obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, ht⟩ := h.cmlToCmbH hr
  exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, ht.mono hcl⟩

/-- `cmbToCmlH` in a context `Γ'` that `Env.hctx Γ Ω` derives. -/
theorem Env.WellFormed.cmbToCml_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {allowDead : Bool} (h : Env.WellFormed D Δ Γ Ω allowDead)
    {Γ' : LftCtx} (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ')
    {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ (π_l : Path) (vis : Bool) (α : Option Lifetime)
        (τ_f : BC.Ty) (τs : List BC.Ty),
        EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) ∧
        HasType D Δ Γ' ∅ v_c τ_f := by
  obtain ⟨π_l, vis, α, τ_f, τs, hl, ht⟩ := h.cmbToCmlH hr
  exact ⟨π_l, vis, α, τ_f, τs, hl, ht.mono hcl⟩

/-- `rlToRbH` in a context `Γ'` that `Env.hctx Γ Ω` derives. -/
theorem Env.WellFormed.rlToRb_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {allowDead : Bool} (h : Env.WellFormed D Δ Γ Ω allowDead)
    {Γ' : LftCtx} (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ')
    {π_l : Path} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime}
    {τ_p_l τ_f_l : BC.Ty} {τ_s_l : List BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l)) :
    ∃ (π_b : Path) (res_b : Bool) (α_b : Lifetime) (β_b : Option Lifetime)
        (τ_p_b τ_f_b_0 τ_f_b : BC.Ty) (τ_s_b : List BC.Ty),
        EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) ∧
        BC.Subtype D Δ.toBC Γ' ∅ τ_p_l τ_p_b ∧
        BC.Subtype D Δ.toBC Γ' ∅ τ_f_b τ_f_l := by
  obtain ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b_0, τ_f_b, τ_s_b, hb, hp, hf⟩ := h.rlToRbH hr
  exact ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b_0, τ_f_b, τ_s_b, hb,
    hp.mono hcl, hf.mono hcl⟩

/-- `rbToRlH` in a context `Γ'` that `Env.hctx Γ Ω` derives. -/
theorem Env.WellFormed.rbToRl_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {allowDead : Bool} (h : Env.WellFormed D Δ Γ Ω allowDead)
    {Γ' : LftCtx} (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ')
    {π_b : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime} {β_b : Option Lifetime}
    {τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_b : List BC.Ty}
    (hr : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b)) :
    ∃ (π_l : Path) (res vis : Bool) (α_l β_l : Option Lifetime)
        (τ_p_l τ_f_l : BC.Ty) (τ_s_l : List BC.Ty) (v_c : Value),
        EnvRead Ω π_l (.resLoan res ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) ∧
        BC.Subtype D Δ.toBC Γ' ∅ τ_p_l τ_p_b ∧
        BC.Subtype D Δ.toBC Γ' ∅ τ_f_b τ_f_l := by
  obtain ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v_c, hl, hp, hf⟩ := h.rbToRlH hr
  exact ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v_c, hl,
    hp.mono hcl, hf.mono hcl⟩

/-- `crlToCrbH` in a context `Γ'` that `Env.hctx Γ Ω` derives. -/
theorem Env.WellFormed.crlToCrb_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {allowDead : Bool} (h : Env.WellFormed D Δ Γ Ω allowDead)
    {Γ' : LftCtx} (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ')
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β_l : Lifetime}
    {τ_f_l : BC.Ty} {τ_s_l : List BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c)) :
    ∃ (π_b : Path) (β_b : Option Lifetime) (τ_f_b_0 τ_f_b τ_p : BC.Ty)
        (τ_s_b : List BC.Ty),
        EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b) ∧
        HasType D Δ Γ' ∅ v_c τ_p ∧
        BC.Subtype D Δ.toBC Γ' ∅ τ_f_b τ_f_l := by
  obtain ⟨π_b, β_b, τ_f_b_0, τ_f_b, τ_p, τ_s_b, hb, ht, hf⟩ := h.crlToCrbH hr
  exact ⟨π_b, β_b, τ_f_b_0, τ_f_b, τ_p, τ_s_b, hb,
    ht.mono hcl, hf.mono hcl⟩

/-- `crbToCrlH` in a context `Γ'` that `Env.hctx Γ Ω` derives. -/
theorem Env.WellFormed.crbToCrl_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {allowDead : Bool} (h : Env.WellFormed D Δ Γ Ω allowDead)
    {Γ' : LftCtx} (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ')
    {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β_b : Option Lifetime}
    {τ_f_b_0 τ_f_b τ_p : BC.Ty} {τ_s_b : List BC.Ty}
    (hr : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b)) :
    ∃ (π_l : Path) (vis : Bool) (β_l : Lifetime) (τ_f_l : BC.Ty)
        (τ_s_l : List BC.Ty) (v_c : Value),
        EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c) ∧
        HasType D Δ Γ' ∅ v_c τ_p ∧
        BC.Subtype D Δ.toBC Γ' ∅ τ_f_b τ_f_l := by
  obtain ⟨π_l, vis, β_l, τ_f_l, τ_s_l, v_c, hl, ht, hf⟩ := h.crbToCrlH hr
  exact ⟨π_l, vis, β_l, τ_f_l, τ_s_l, v_c, hl,
    ht.mono hcl, hf.mono hcl⟩

/-- `sbToSlH` in a context `Γ'` that `Env.hctx Γ Ω` derives. -/
theorem Env.WellFormed.sbToSl_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {allowDead : Bool} (h : Env.WellFormed D Δ Γ Ω allowDead)
    {Γ' : LftCtx} (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ')
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    (hr : EnvRead Ω π_b (.shrBorrow ℓ α₀ τ₀ α τ)) :
    ∃ (π_l : Path) (vis : Bool) (β : Option Lifetime) (v_l : Value),
        EnvRead Ω π_l (.shrLoan vis ℓ β v_l) ∧ LftLe Γ' (some α₀) β ∧
        SharedSubtypeVT D Δ Γ' v_l τ₀ := by
  obtain ⟨π_l, vis, β, v_l, hl, hle, hs⟩ := h.sbToSlH hr
  exact ⟨π_l, vis, β, v_l, hl, hcl.lftLe hle,
    hs.mono hcl⟩

/-- The hidden lifetimes of an environment with a new anonymous binding. -/
theorem Env.hidden_consAnon (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).hidden = v.hidden ++ Ω.hidden := by
  simp [Env.hidden, Env.consAnon, Env.bindings]

/-- The folds of an environment with a new anonymous binding. -/
theorem Env.folds_consAnon (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).folds = v.folds ++ Ω.folds := by
  simp [Env.folds, Env.consAnon, Env.bindings]

/-- A value without hidden lifetimes has no anchor pair. -/
theorem Value.foldAnchors_eq_nil_of_hidden_nil {v : Value} (h : v.hidden = []) :
    v.folds.flatMap foldAnchors = [] := by
  rw [Value.hidden_eq_folds, List.flatMap_eq_nil_iff] at h
  rw [List.flatMap_eq_nil_iff]
  intro f hf
  simp [foldAnchors, h f hf]

/-- `Γ ∪ {X, ∅}` only depends on the elements of `X`. -/
theorem BC.LftCtx.extend_nil_congr (Γ : LftCtx) {X Y : List Lifetime}
    (h : ∀ a, a ∈ X ↔ a ∈ Y) : Γ.extend X [] = Γ.extend Y [] := by
  have hXY : X.toFinset = Y.toFinset := by
    ext a
    simp only [List.mem_toFinset]
    exact h a
  simp only [BC.LftCtx.extend, hXY]

theorem Values.hidden_eq_flatMap (vs : List Value) :
    Values.hidden vs = vs.flatMap Value.hidden := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [Values.hidden, ih]

/-- The hidden lifetimes of an environment with new anonymous bindings. -/
theorem Env.hidden_consAnonList (vs : List Value) (Ω : Env) :
    (Env.consAnonList vs Ω).hidden = vs.flatMap Value.hidden ++ Ω.hidden := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [Env.consAnonList, Env.hidden_consAnon, ih]

/-- The folds of an environment with new anonymous bindings. -/
theorem Env.folds_consAnonList (vs : List Value) (Ω : Env) :
    (Env.consAnonList vs Ω).folds = vs.flatMap Value.folds ++ Ω.folds := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [Env.consAnonList, Env.folds_consAnon, ih]

theorem Values.mem_folds {vs : List Value} {f : List Lifetime × Option Lifetime} :
    f ∈ Values.folds vs ↔ ∃ v ∈ vs, f ∈ v.folds := by
  induction vs with
  | nil => simp [Values.folds]
  | cons v vs ih => simp [Values.folds, ih]

/-- `Γ^Ω` only depends on the set of folds of `Ω`. -/
theorem Env.hctx_eq_of_folds_mem {Γ : LftCtx} {Ω₁ Ω₂ : Env}
    (h : ∀ f, f ∈ Ω₁.folds ↔ f ∈ Ω₂.folds) : Env.hctx Γ Ω₁ = Env.hctx Γ Ω₂ :=
  Env.hctx_congr (fun x => by
      rw [Env.hidden_eq_folds, Env.hidden_eq_folds, List.mem_flatMap, List.mem_flatMap]
      exact ⟨fun ⟨f, hf, hx⟩ => ⟨f, (h f).mp hf, hx⟩,
        fun ⟨f, hf, hx⟩ => ⟨f, (h f).mpr hf, hx⟩⟩)
    (fun p => by
      simp only [Env.anchors, List.mem_flatMap]
      exact ⟨fun ⟨f, hf, hx⟩ => ⟨f, (h f).mp hf, hx⟩,
        fun ⟨f, hf, hx⟩ => ⟨f, (h f).mpr hf, hx⟩⟩)

/-- Pushing a tuple or its components, in reverse order, gives the same `Γ^Ω`. -/
theorem Env.hctx_consAnon_tuple (Γ : LftCtx) (vs : List Value) (Ω : Env) :
    Env.hctx Γ (Env.consAnon (.tuple vs) Ω) = Env.hctx Γ (Env.consAnonList vs.reverse Ω) :=
  Env.hctx_eq_of_folds_mem fun f => by
    simp [Env.folds_consAnon, Env.folds_consAnonList, Value.folds, Values.mem_folds]

/-- Pushing an ADT value with an empty hidden list, or its fields in reverse order, gives the same
    `Γ^Ω`. -/
theorem Env.hctx_consAnon_adt_nil (Γ : LftCtx) (T : String) (n : Nat) (c : Bool)
    (αs : Option AdtHeader) (τargs : List BC.Ty) (vs : List Value) (ζ : Option Lifetime)
    (φ : Bool) (Ω : Env) :
    Env.hctx Γ (Env.consAnon (.adt T n c αs τargs vs [] ζ φ) Ω) =
      Env.hctx Γ (Env.consAnonList vs.reverse Ω) :=
  Env.hctx_congr
    (fun x => by
      rw [Env.hidden_eq_folds, Env.hidden_eq_folds]
      simp [Env.folds_consAnon, Env.folds_consAnonList, Value.folds, Values.mem_folds])
    (fun p => by
      simp [Env.anchors, Env.folds_consAnon, Env.folds_consAnonList, Value.folds,
        Values.mem_folds, foldAnchors])

/-- Pushing an anonymous value without hidden lifetimes whose fold anchors are hidden keeps
    `hidden_wf`. -/
theorem Env.HiddenWf.consAnon {Γ : LftCtx} {Ω : Env} {v : Value} (h : Env.HiddenWf Γ Ω)
    (hv : v.hidden = []) (hanc : v.AnchorsHidden) : Env.HiddenWf Γ (Env.consAnon v Ω) := by
  have hhid : (Env.consAnon v Ω).hidden = Ω.hidden := by
    rw [Env.hidden_consAnon, hv, List.nil_append]
  obtain ⟨hnd, hdisj, hnamed, hanchors⟩ := h
  refine ⟨hhid ▸ hnd, hhid ▸ hdisj, ?_, ?_⟩
  · intro x w hw
    rw [hhid]
    simp only [Env.bindings_consAnon, List.mem_cons, Prod.mk.injEq, reduceCtorEq,
      false_and, false_or] at hw
    exact hnamed x w hw
  · intro b w hw
    simp only [Env.bindings_consAnon, List.mem_cons, Prod.mk.injEq] at hw
    rcases hw with ⟨-, rfl⟩ | hw
    · exact hanc
    · exact hanchors b w hw

/-- Outer frames are frozen when every live lifetime of `Γ` is frozen and the lifetimes that BC
    sees in the named outer bindings, and their initial lifetimes that BC sees, are live. -/
theorem Env.OuterFramesFrozen.of_allFrozen {Γ : LftCtx} {Ω : Env}
    (hfrozen : ∀ α, BC.LftLive Γ α → α ∈ Γ.frozen)
    (hlive : ∀ x v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings →
      ∀ α ∈ v.toBC.lifetimes ∪ v.initLfts, BC.LftLive Γ α) :
    Env.OuterFramesFrozen Γ Ω :=
  fun x v hp α hα => hfrozen α (hlive x v hp α hα)

/-- A lifetime live in `Γ` stays live in `Γ ∪ {X, ∅}`. -/
theorem BC.LftCtx.live_extend_nil {Γ : LftCtx} {X : List Lifetime} {α : Lifetime}
    (h : BC.LftLive Γ α) : BC.LftLive (Γ.extend X []) α :=
  (BC.LftCtx.extend_nil_live Γ X α).2 (Or.inl h)

/-- A live lifetime of `Γ` is live in `Γ^Ω`. -/
theorem Env.live_hctx {Γ : LftCtx} {Ω : Env} {α : Lifetime} (h : BC.LftLive Γ α) :
    BC.LftLive (Env.hctx Γ Ω) α :=
  (Env.hctx_live_iff Γ Ω α).mpr (BC.LftCtx.live_extend_nil h)

/-- A hidden lifetime of `Ω` is live in `Γ^Ω`. -/
theorem Env.live_hctx_of_hidden {Γ : LftCtx} {Ω : Env} {α : Lifetime} (h : α ∈ Ω.hidden) :
    BC.LftLive (Env.hctx Γ Ω) α := by
  rw [BC.LftLive, Env.hctx_live]
  exact Finset.mem_union_right _ (List.mem_toFinset.mpr h)

/-- In `Γ ∪ {X, ∅}`, a lifetime of `X` unknown to `Γ` is only below itself. -/
theorem BC.LftLe.extend_nil_of_mem {Γ : LftCtx} {X : List Lifetime} {β : Lifetime}
    {a b : Option Lifetime} (h : BC.LftLe (Γ.extend X []) a b) (hβ : β ∈ X)
    (hΓ : β ∉ Γ.live) (ha : a = some β) : b = some β := by
  induction h with
  | refl heq => exact heq ▸ ha
  | assum hc =>
      cases ha
      exact absurd (Γ.liveValid _ (BC.LftCtx.mem_extend_nil_constraints.mp hc)).1 hΓ
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ ha)
  | deadLe hd =>
      subst ha
      cases hd with
      | emptyDead hdeq => cases hdeq
      | dead hdeq hn => cases hdeq; exact absurd ((BC.LftCtx.extend_nil_live Γ X β).2 (Or.inr hβ)) hn

/-- Between lifetimes of `Γ`, inclusion in `Γ ∪ {X, ∅}` is inclusion in `Γ`, for lifetimes `X`
    unknown to `Γ`. -/
theorem BC.LftLe.extend_nil_iff {Γ : LftCtx} {X : List Lifetime} {β α : Lifetime}
    (hX : ∀ x ∈ X, x ∉ Γ.live) (hβ : β ∈ Γ.live) :
    BC.LftLe (Γ.extend X []) (some β) (some α) ↔ BC.LftLe Γ (some β) (some α) := by
  constructor
  · exact (BC.Ctx.Le.extend_nil Γ X).lftLe
  · intro h
    exact BC.LftLe.extend_nil hX h (fun a ha hm => by
      cases ha
      exact hX _ hm hβ)

/-- Killing commutes with adding the lifetimes `X` that `Γ` does not know and that are not
    killed. -/
theorem BC.LftCtx.killSet_extend_nil {Γ : LftCtx} {X : List Lifetime} {Alpha : Finset Lifetime}
    (hX : ∀ x ∈ X, x ∉ Γ.live) (hA : ∀ a ∈ Alpha, a ∉ X) :
    (Γ.extend X []).kill Alpha = (Γ.kill Alpha).extend X [] := by
  have hiff : ∀ β, β ∈ Γ.live → ((∃ α ∈ Alpha, BC.LftLe (Γ.extend X []) (some β) (some α)) ↔
      ∃ α ∈ Alpha, BC.LftLe Γ (some β) (some α)) := fun β hβ => by
    simp only [BC.LftLe.extend_nil_iff hX hβ]
  apply BorrowCheck.BC.LftCtx.ext
  · ext β
    simp only [LftCtx.kill, Finset.mem_filter]
    rw [BC.LftCtx.extend_nil_live, BC.LftCtx.extend_nil_live]
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hβ | hβ, hn⟩
      · exact Or.inl ⟨hβ, fun h => hn ((hiff β hβ).2 h)⟩
      · exact Or.inr hβ
    · rintro (⟨hβ, hn⟩ | hβ)
      · exact ⟨Or.inl hβ, fun h => hn ((hiff β hβ).1 h)⟩
      · refine ⟨Or.inr hβ, ?_⟩
        rintro ⟨α, hα, hle⟩
        have he := BC.LftLe.extend_nil_of_mem hle hβ (hX β hβ) rfl
        cases he
        exact hA _ hα hβ
  · rw [BC.LftCtx.extend_nil_frozen]
    simp only [LftCtx.kill, BC.LftCtx.extend_nil_frozen]
    ext β
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hβ, hn⟩
      exact ⟨hβ, fun h => hn ((hiff β (Γ.frozenLive hβ)).2 h)⟩
    · rintro ⟨hβ, hn⟩
      exact ⟨hβ, fun h => hn ((hiff β (Γ.frozenLive hβ)).1 h)⟩
  · ext c
    rw [BC.LftCtx.mem_extend_nil_constraints]
    simp only [LftCtx.kill, Finset.mem_filter, BC.LftCtx.mem_extend_nil_constraints]
    constructor
    · rintro ⟨hc, hn⟩
      refine ⟨hc, fun ⟨γ, hγ, h⟩ => hn ⟨γ, hγ, ?_⟩⟩
      rcases h with h | h
      · exact Or.inl ((BC.LftLe.extend_nil_iff hX (Γ.liveValid c hc).1).2 h)
      · exact Or.inr ((BC.LftLe.extend_nil_iff hX (Γ.liveValid c hc).2).2 h)
    · rintro ⟨hc, hn⟩
      refine ⟨hc, fun ⟨γ, hγ, h⟩ => hn ⟨γ, hγ, ?_⟩⟩
      rcases h with h | h
      · exact Or.inl ((BC.LftLe.extend_nil_iff hX (Γ.liveValid c hc).1).1 h)
      · exact Or.inr ((BC.LftLe.extend_nil_iff hX (Γ.liveValid c hc).2).1 h)

/-- Killing lifetimes that `Γ` does not know changes nothing. -/
theorem BC.LftCtx.killSet_filter_not_mem {Γ : LftCtx} {X : List Lifetime}
    {Alpha : Finset Lifetime} (hX : ∀ x ∈ X, x ∉ Γ.live) :
    Γ.kill (Alpha.filter (· ∉ X)) = Γ.kill Alpha := by
  have hiff : ∀ β, β ∈ Γ.live → ((∃ α, (α ∈ Alpha ∧ α ∉ X) ∧ BC.LftLe Γ (some β) (some α)) ↔
      ∃ α ∈ Alpha, BC.LftLe Γ (some β) (some α)) := by
    intro β hβ
    constructor
    · rintro ⟨α, hα, h⟩
      exact ⟨α, hα.1, h⟩
    · rintro ⟨α, hα, h⟩
      obtain ⟨α', he, hl⟩ := h.live_right β rfl hβ
      cases he
      exact ⟨_, ⟨hα, fun hm => hX _ hm hl⟩, h⟩
  apply BorrowCheck.BC.LftCtx.ext
  · ext β
    simp only [LftCtx.kill, Finset.mem_filter]
    constructor
    · rintro ⟨hβ, hn⟩
      exact ⟨hβ, fun h => hn ((hiff β hβ).2 h)⟩
    · rintro ⟨hβ, hn⟩
      exact ⟨hβ, fun h => hn ((hiff β hβ).1 h)⟩
  · ext β
    simp only [LftCtx.kill, Finset.mem_filter]
    constructor
    · rintro ⟨hβ, hn⟩
      exact ⟨hβ, fun h => hn ((hiff β (Γ.frozenLive hβ)).2 h)⟩
    · rintro ⟨hβ, hn⟩
      exact ⟨hβ, fun h => hn ((hiff β (Γ.frozenLive hβ)).1 h)⟩
  · ext c
    simp only [LftCtx.kill, Finset.mem_filter]
    have h₁ := hiff c.shorter
    have h₂ := hiff c.longer
    constructor
    · rintro ⟨hc, hn⟩
      refine ⟨hc, fun ⟨γ, hγ, h⟩ => hn ?_⟩
      rcases h with h | h
      · obtain ⟨α, hα, h'⟩ := (h₁ (Γ.liveValid c hc).1).2 ⟨γ, hγ, h⟩
        exact ⟨α, hα, Or.inl h'⟩
      · obtain ⟨α, hα, h'⟩ := (h₂ (Γ.liveValid c hc).2).2 ⟨γ, hγ, h⟩
        exact ⟨α, hα, Or.inr h'⟩
    · rintro ⟨hc, hn⟩
      refine ⟨hc, fun ⟨γ, hγ, h⟩ => hn ⟨γ, hγ.1, h⟩⟩

/-- Environment-level validity in `Γ ∪ {hidden(Ω), ∅}` from validity of every binding in
    `Γ`. -/
theorem Env.AllValidLifetimes.of_bindings {Γ : LftCtx} {Ω : Env}
    (h : ∀ p ∈ Ω.bindings, Value.AllValidLifetimes Γ p.2) : Env.AllValidLifetimes Γ Ω :=
  fun p hp => Value.AllValidLifetimes.hctx_iff.mpr
    ((h p hp).monoLive fun _ hα => BC.LftCtx.live_extend_nil hα)

/-- Local well-formedness of the bindings in `Γ ∪ {hidden(Ω), ∅}` from their
    well-formedness in `Γ`, for an environment without hidden lifetimes. -/
theorem Env.bindingsWf_of_hidden_nil {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {allowDead : Bool} (hh : Ω.hidden = [])
    (h : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅ allowDead) :
    ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Γ.extend Ω.hidden []) ∅ allowDead := by
  rw [hh, BC.LftCtx.extend_nil_nil]
  exact h

/-- Environment well-formedness together with the lifetime validity assumptions
    required by execution and simulation proofs. -/
structure Env.WellFormedAndLive (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (allowDead : Bool := false) : Prop
    extends Env.WellFormed D Δ Γ Ω allowDead where
  /-- All lifetimes stored in the environment are valid. -/
  allLive : Env.AllValidLifetimes Γ Ω

/-- **The permissive mode is weaker, environment-wide.** `allowDead` reaches
    `Env.WellFormed` only through `bindingsWf`, so this is
    `Value.WellFormed.mono_allowDead` applied binding by binding. It is the step
    taken on entry into `Reorg-EndLifetimes`, where `Env.ReorgInvariant`
    demands the permissive mode. -/
theorem Env.WellFormed.mono_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (h : Env.WellFormed D Δ Γ Ω false) :
    Env.WellFormed D Δ Γ Ω true where
  declsWf := h.declsWf
  tyVarsWf := h.tyVarsWf
  bindingsWf := fun p hp => (h.bindingsWf p hp).mono_allowDead h.declsWf
  mlToMbH := h.mlToMbH
  mbToMlH := h.mbToMlH
  cmlToCmbH := h.cmlToCmbH
  cmbToCmlH := h.cmbToCmlH
  rlToRbH := h.rlToRbH
  rbToRlH := h.rbToRlH
  crlToCrbH := h.crlToCrbH
  crbToCrlH := h.crbToCrlH
  loanUnique := h.loanUnique
  borrowUnique := h.borrowUnique
  sbToSlH := h.sbToSlH
  symbolicAgreement := h.symbolicAgreement
  symbolicConditionalAgreement := h.symbolicConditionalAgreement
  conditionalAgreement := h.conditionalAgreement

/-- The `Env.WellFormedAndLive` counterpart of `Env.WellFormed.mono_allowDead`. -/
theorem Env.WellFormedAndLive.mono_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (h : Env.WellFormedAndLive D Δ Γ Ω false) :
    Env.WellFormedAndLive D Δ Γ Ω true where
  toWellFormed := h.toWellFormed.mono_allowDead
  allLive := h.allLive

/-- Persistent anonymous bindings must be droppable. Held tuple intermediates are represented by
    a separate prefix and are intentionally excluded from this predicate. -/
def Env.AnonDroppable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {b : Binder} {v : Value}, (b, v) ∈ Ω.bindings → b = .anon →
    Forgettable D Δ Γ ∅ false v

/-- Anonymous droppability in `Γ ∪ {X, ∅}` only depends on the members of `X`. -/
theorem Env.AnonDroppable.congr_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {X Y : List Lifetime} (hXY : ∀ a, a ∈ Y ↔ a ∈ X)
    (h : Env.AnonDroppable D Δ (Γ.extend X []) Ω) :
    Env.AnonDroppable D Δ (Γ.extend Y []) Ω := by
  rw [BC.LftCtx.extend_nil_congr Γ hXY]
  exact h

private theorem Value.WellFormed.vmlLinked {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {v : Value} (hwf : v.WellFormed D Δ Γ Α) :
    ∀ {P : PathElems} {α₀ α : Lifetime} {w : Value}
      {τ_f : BC.Ty} {τs : List BC.Ty},
      Read v P (.virtualMutLoan α₀ α w τ_f τs) → D.WellFormed →
      BC.LftLe Γ (some α₀) (some α) ∧
        ∃ Α' : BC.LftSet, subtypeSequence D Δ Γ Α' τ_f τs := by
  intro P α₀ α w τ_f τs hread hD
  obtain ⟨Α', htarget⟩ := hwf.read hread
  exact ⟨htarget.2.1, Α', htarget.2.2.2.1⟩

private theorem Value.WellFormed.vmlTyped {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {v : Value} (hwf : v.WellFormed D Δ Γ Α)
    {P : PathElems} {α₀ α : Lifetime} {w : Value}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hread : Read v P (.virtualMutLoan α₀ α w τ_f τs)) (hD : D.WellFormed) :
    ∃ Α' : BC.LftSet, HasType D Δ (Γ.killOpt (some α₀)) Α' w τ_f := by
  obtain ⟨Α', htarget⟩ := hwf.read hread
  exact ⟨Α', htarget.2.2.1⟩

private theorem Env.WellFormed.vmlLinked {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (hwf : Ω.WellFormed D Δ Γ)
    {π : Path} {α₀ α : Lifetime} {v : Value}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hread : EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs)) :
    BC.LftLe (Env.hctx Γ Ω) (some α₀) (some α) ∧
      ∃ Α : BC.LftSet, subtypeSequence D Δ (Env.hctx Γ Ω) Α τ_f τs := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf.bindingsWf (b, _) hmem
      obtain ⟨hle, Α, hseq⟩ := hroot.vmlLinked hinner hwf.declsWf
      exact ⟨hle, Α, hseq⟩

private theorem Env.WellFormed.vmlTyped {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (hwf : Ω.WellFormed D Δ Γ)
    {π : Path} {α₀ α : Lifetime} {v : Value}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hread : EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs)) :
    ∃ Α : BC.LftSet, HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) Α v τ_f := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf.bindingsWf (b, _) hmem
      exact hroot.vmlTyped hinner hwf.declsWf

/-! ### UNICITY, derived per-kind forms

The merged `loanUnique`/`borrowUnique` fields imply the per-kind statements the
proofs use; a value has exactly one constructor, so two different kinds of loan
at the same path is already a contradiction. -/

namespace Env.WellFormed

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
  {allowDead : Bool}

/-- Mutable loans are unique per loan id, irrespective of visibility. -/
theorem mlUnique (h : Env.WellFormed D Δ Γ Ω allowDead) {π π' : Path} {vis vis' : Bool}
    {ℓ : LoanId} {α₀ α α'₀ α' : Lifetime} {τ_f τ'_f : BC.Ty}
    {τs τs' : List BC.Ty}
    (h₁ : EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs))
    (h₂ : EnvRead Ω π' (.mutLoan vis' ℓ α'₀ α' τ'_f τs')) : π' = π :=
  h.loanUnique h₁ h₂ rfl rfl

/-- Cyclic mutable loans are unique per loan id. -/
theorem cmlUnique (h : Env.WellFormed D Δ Γ Ω allowDead) {π π' : Path} {vis vis' : Bool}
    {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {α α' : Option Lifetime} {τ_f τ'_f : BC.Ty}
    {τs τs' : List BC.Ty}
    (h₁ : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (h₂ : EnvRead Ω π' (.cyclicMutLoan vis' ℓ Α'_c α' τ'_f τs')) : π' = π :=
  h.loanUnique h₁ h₂ rfl rfl

/-- Shared loans are unique per loan id. Shared borrows themselves need not be unique. -/
theorem slUnique (h : Env.WellFormed D Δ Γ Ω allowDead) {π π' : Path} {vis vis' : Bool}
    {ℓ : LoanId} {α α' : Option Lifetime} {v v' : Value}
    (h₁ : EnvRead Ω π (.shrLoan vis ℓ α v))
    (h₂ : EnvRead Ω π' (.shrLoan vis' ℓ α' v')) : π' = π :=
  h.loanUnique h₁ h₂ rfl rfl

/-- Mutable borrows are unique per loan id. -/
theorem mbUnique (h : Env.WellFormed D Δ Γ Ω allowDead) {π π' : Path} {ℓ : LoanId}
    {α₀ α'₀ : Lifetime} {α α' : Option Lifetime}
    {τ_p₀ τ_p τ_p₀' τ_p' : BC.Ty} {v v' : Value}
    (h₁ : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p₀ τ_p v))
    (h₂ : EnvRead Ω π' (.mutBorrow ℓ α'₀ α' τ_p₀' τ_p' v')) : π' = π :=
  h.borrowUnique h₁ h₂ rfl rfl

/-- Cyclic mutable borrows are unique per loan id. -/
theorem cmbUnique (h : Env.WellFormed D Δ Γ Ω allowDead) {π π' : Path} {ℓ : LoanId}
    {Α_c Α'_c : BC.LftSet} {β β' : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_p'_0 τ_p' τ_c'_0 τ_c' : BC.Ty}
    {v v' : Value}
    (h₁ : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v))
    (h₂ : EnvRead Ω π' (.cyclicMutBorrow ℓ Α'_c β' τ_p'_0 τ_p' τ_c'_0 τ_c' v')) : π' = π :=
  h.borrowUnique h₁ h₂ rfl rfl

end Env.WellFormed

/-! ### Shape inversion for the merged UNICITY fields

`loanUnique` and `borrowUnique` are stated over *arbitrary* values through
`Value.loanId` / `Value.mutBorrowId`. At an `Env.WellFormed` construction site
the surrounding proof usually knows how to relate reads of a *concrete* shape;
these two lemmas turn the merged hypothesis into exactly that case split, and
back. Discharging a merged field then reduces to the three (resp. two) old
per-kind arguments, with no new mathematics. -/

theorem Value.loanId_eq_some_iff {v : Value} {ℓ : LoanId} :
    v.loanId = some ℓ ↔
      (∃ vis α₀ α τ_f τs, v = .mutLoan vis ℓ α₀ α τ_f τs) ∨
      (∃ vis Α_c α τ_f τs, v = .cyclicMutLoan vis ℓ Α_c α τ_f τs) ∨
      (∃ vis α w, v = .shrLoan vis ℓ α w) ∨
      (∃ res α₀ α τ_p v_c vis β₀ β τ_f τs,
        v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) ∨
      (∃ vis Α_c β₀ β τ_f τs v_c,
        v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) := by
  cases v with
  | lit => simp [Value.loanId]
  | ifThenElse => simp [Value.loanId]
  | var => simp [Value.loanId]
  | tuple => simp [Value.loanId]
  | mutLoan => simp [Value.loanId, eq_comm]
  | mutBorrow => simp [Value.loanId]
  | deadMutBorrow => simp [Value.loanId]
  | cyclicMutLoan => simp [Value.loanId, eq_comm]
  | cyclicMutBorrow => simp [Value.loanId]
  | pinnedMutBorrow => simp [Value.loanId]
  | virtualMutLoan => simp [Value.loanId]
  | fakeMutLoan => simp [Value.loanId]
  | shrLoan => simp [Value.loanId, eq_comm]
  | shrBorrow => simp [Value.loanId]
  | deadShrBorrow => simp [Value.loanId]
  | box => simp [Value.loanId]
  | adt => simp [Value.loanId]
  | bot => simp [Value.loanId]
  | fnPtr => simp [Value.loanId]
  | resLoan => simp [Value.loanId, eq_comm]
  | cyclicResLoan => simp [Value.loanId, eq_comm]
  | resBorrow | activatedResLoan | activatedResBorrow | cyclicResBorrow =>
      simp [Value.loanId]

theorem Value.mutBorrowId_eq_some_iff {v : Value} {ℓ : LoanId} :
    v.mutBorrowId = some ℓ ↔
      (∃ α₀ α τ_p₀ τ_p w, v = .mutBorrow ℓ α₀ α τ_p₀ τ_p w) ∨
      (∃ Α_c β τ_p_0 τ_p τ_c_0 τ_c w, v = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w) ∨
      (∃ res_b α₀ α τ_p τs β₀ β τ_f₀ τ_f,
        v = .resBorrow res_b ℓ α₀ α τ_p τs β₀ β τ_f₀ τ_f) ∨
      (∃ Α_c β₀ β τ_f₀ τ_f τ_p τs, v = .cyclicResBorrow ℓ Α_c β₀ β τ_f₀ τ_f τ_p τs) ∨
      (∃ α₀ β_c τ_p₀ τ_p τ_c w, v = .pinnedMutBorrow ℓ α₀ β_c τ_p₀ τ_p τ_c w) := by
  cases v with
  | lit => simp [Value.mutBorrowId]
  | ifThenElse => simp [Value.mutBorrowId]
  | var => simp [Value.mutBorrowId]
  | tuple => simp [Value.mutBorrowId]
  | mutLoan => simp [Value.mutBorrowId]
  | mutBorrow => simp [Value.mutBorrowId, eq_comm]
  | deadMutBorrow => simp [Value.mutBorrowId]
  | cyclicMutLoan => simp [Value.mutBorrowId]
  | cyclicMutBorrow => simp [Value.mutBorrowId, eq_comm]
  | pinnedMutBorrow => simp [Value.mutBorrowId, eq_comm]
  | virtualMutLoan => simp [Value.mutBorrowId]
  | fakeMutLoan => simp [Value.mutBorrowId]
  | shrLoan => simp [Value.mutBorrowId]
  | shrBorrow => simp [Value.mutBorrowId]
  | deadShrBorrow => simp [Value.mutBorrowId]
  | box => simp [Value.mutBorrowId]
  | adt => simp [Value.mutBorrowId]
  | bot => simp [Value.mutBorrowId]
  | fnPtr => simp [Value.mutBorrowId]
  | resBorrow => simp [Value.mutBorrowId, eq_comm]
  | cyclicResBorrow => simp [Value.mutBorrowId, eq_comm]
  | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan =>
      simp [Value.mutBorrowId]

/-- `Value.mutBorrowId_eq_some_iff` for a value that is not a pinned mutable borrow. -/
theorem Value.mutBorrowId_eq_some_of_not_pinned {v : Value} {ℓ : LoanId}
    (h : v.mutBorrowId = some ℓ) (hn : ∀ α₀ β_c τ_p₀ τ_p τ_c w, v ≠ .pinnedMutBorrow ℓ α₀ β_c τ_p₀ τ_p τ_c w) :
      (∃ α₀ α τ_p₀ τ_p w, v = .mutBorrow ℓ α₀ α τ_p₀ τ_p w) ∨
      (∃ Α_c β τ_p_0 τ_p τ_c_0 τ_c w, v = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w) ∨
      (∃ res_b α₀ α τ_p τs β₀ β τ_f₀ τ_f,
        v = .resBorrow res_b ℓ α₀ α τ_p τs β₀ β τ_f₀ τ_f) ∨
      (∃ Α_c β₀ β τ_f₀ τ_f τ_p τs, v = .cyclicResBorrow ℓ Α_c β₀ β τ_f₀ τ_f τ_p τs) := by
  rcases Value.mutBorrowId_eq_some_iff.mp h with h1 | h2 | h3 | h4 | ⟨a, b, c, d, e, w, rfl⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))
  · exact (hn a b c d e w rfl).elim

/-- The structural simulation invariant, excluding cycle containment and
    counted acyclicity, carried as **named fields**. `held` is a distinguished prefix of
    intermediate operand results; only anonymous bindings in the persistent base
    `Ω` must be droppable. The last field is the *outer frames are frozen*
    invariant (`doc/Proofs/llbca.typ`, § Environments). -/
structure Env.CoreSimInvariant (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env) : Prop where
  /-- The environment, with the held prefix, is well-formed and live. -/
  wellFormedAndLive : Env.WellFormedAndLive D Δ Γ (Env.consAnonList held Ω)
  /-- Persistent anonymous bindings are droppable, in `Γ^Ω` (with the held
      prefix), as the bindings' well-formedness. -/
  anonDroppable : Env.AnonDroppable D Δ (Env.hctx Γ (Env.consAnonList held Ω)) Ω
  /-- The *outer frames are frozen* invariant `outer_frozen(Γ, Ω)`, in `Γ^Ω` (L9), up to the
      hidden lifetimes of the held values too: they are bindings of the reference's
      environment. -/
  outerFrozen : Env.OuterFrozen Γ (Env.consAnonList held Ω)

/-- Lean-only (owner decision H1): the live-form clause
    of `frozen_kill_steps` for a folded value lying in one of the `h` anonymous bindings on top of
    the environment, which hold the values of a step in flight (Eval-Assign, Eval-Call,
    returns). These bindings are counted as named: the value came from, or goes to, a position
    BC sees. -/
def Env.InsideFoldedNotHidingHeld (h : Nat) (Ω : Env) (π : Path) (α₀ : Lifetime) : Prop :=
  ∃ (π_f : Path) (k : Nat) (S : List PathElem) (Tau : String) (n : Nat)
    (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (υ : Value) (v : Value),
    π_f.pos = π.pos ∧ π.projs = π_f.projs ++ .field k :: S ∧ π_f.pos < h ∧
    Ω.bindings[π_f.pos]? = some (BC.Binder.anon, v) ∧ v.VisibleAlongUpToFolded π_f.projs ∧
    EnvRead Ω π_f (.adt Tau n false αs τs υs ηs ζ φ) ∧ α₀ ∉ ηs ∧ υs[k]? = some υ ∧
    υ.VisibleAlong S

/-- The internal form of `frozen_kill_steps`'s first conjunct (`Env.FrozenKillStepsV1`), plus its
    live-form clause for the folded values of the `h` held anonymous bindings
    (`Env.InsideFoldedNotHidingHeld`). With `h = 0` it is `Env.FrozenKillStepsV1`
    (`Env.frozenKillStepsHeld_zero`). -/
def Env.FrozenKillStepsHeld (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (h : Nat)
    (Ω : Env) : Prop :=
  Env.FrozenKillStepsV1 D Δ Γ Ω ∧
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) →
    ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    Ω.InsideFoldedNotHidingHeld h π_b α₀ → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p

theorem Env.frozenKillStepsHeld_zero {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} :
    Env.FrozenKillStepsHeld D Δ Γ 0 Ω ↔ Env.FrozenKillStepsV1 D Δ Γ Ω := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  intro π_b ℓ α₀ α τ_p_0 τ_p w _ _ _ hi
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt, _⟩ := hi
  exact absurd hlt (Nat.not_lt_zero _)

/-! ### FKS v2 (`reports/bc3-spec-fks-v2.md`)

The v2 body of `frozen_kill_steps` (§1.1): the live form also for a live borrow with a hidden
initial lifetime at a revealable path (`Env.RevealablePath`), and a second conjunct, the
kill-step at the current lifetime of a borrow outside the current frame whose initial lifetime
is not hidden and whose current lifetime or initial lifetime is not frozen. It is carried by
`sim_inv` through the alias `Env.FrozenKillSteps2W` (`Env.FrozenKillStepsHeld2`). -/

/-- The internal working form of `frozen_kill_steps` (`Env.FrozenKillSteps`): its first conjunct
    without header premises but with every borrow inside a folded value hiding its initial
    lifetime or a lifetime of its anchor chain exempt (dead ones included), and its second
    conjunct as in the reference. Under option (a) (R27.23 §1.1) it is the reference body
    (`Env.FrozenKillStepsHeldH.toInternal`, `Env.FrozenKillStepsHeld2.toH`). -/
def Env.FrozenKillStepsV2 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  (∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    (α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) ∧
    ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    (α = none ∨ Ω.InsideFoldedNotHiding π_b α₀ ∨
        (α₀ ∈ Ω.hidden.toFinset ∧ Ω.RevealablePath π_b) →
      HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w τ_p)) ∧
  (∀ (π_b : Path) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    Ω.OutsideCurFrame π_b ∧ α₀ ∉ Ω.hidden.toFinset ∧ (α ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some α)) ∅ w τ_p)

/-- The gate G₂ of the second conjunct of `frozen_kill_steps` (P2-K, `reports/bc3-inv-p2.md` §2 with
    amendment A2 of `reports/bc3-atk-p2.md`: no `¬ Env.InsideFoldedHidingChain` gate): a live
    mutable borrow outside the current frame, at a path that is not visible, whose initial
    lifetime `α₀` is hidden and stays protected when its view `a` is killed, the view being
    neither hidden nor frozen, keeps its kill-step at `a`. The reference's second conjunct of
    `frozen_kill_steps` is the second conjunct of `Env.FrozenKillStepsV2` (gate G₁) together with
    this predicate (gate G₂). -/
def Env.FksViewKillProt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    Ω.OutsideCurFrame π_b → α₀ ∈ Ω.hidden.toFinset → α₀ ∈ Env.prot (Γ.kill {a}) Ω →
    a ∉ Ω.hidden.toFinset → a ∉ Γ.frozen →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

/-- `fks_view_all(𝒟, Δ, Γ, Ω)` (FKS-VA, `reports/bc3-atk-fksp1.md` §5; truth argument for its
    lowering rows `reports/bc3-w2-m23.md` §2): a live mutable borrow at a path that is not visible,
    whose initial lifetime `α₀` is hidden and whose view `a` is another lifetime keeps its
    kill-step at `a`, unless it lies inside a folded value hiding `α₀` or a lifetime of its anchor
    chain. In any frame, protected or not, frozen view or not (round m25: the gate `a ∉ Γ.frozen`
    of atk §5 is dropped, `reports/bc3-w2-m25.md` §1.3).
    **No longer a conjunct of `Env.SimInvariant`** (round m114D): it is FALSE at BC-reachable
    states (crates PIN, VF2, MP of `reports/bc3-wB-m93.md`, `reports/bc3-wD-m108.md`); the conjunct
    is now `Env.FksViewHidUnprot_m112D`, which it implies (`Env.FksViewAll.hidUnprot_m114D`). Since
    round m119D the realization pass's EC structure carries F‴ₕ too (`HidingShapesReal.lean`); the
    definition stays for round m77B's and the view-fact rounds' lemmas, which take it as an
    explicit hypothesis. -/
def Env.FksViewAll (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    α₀ ∈ Ω.hidden.toFinset → a ≠ α₀ → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

/-- `fks_view_hid(𝒟, Δ, Γ, Ω)` (**F‴ₕ**, round m112D, `reports/bc3-wD-m112.md` §5; a conjunct of
    `Env.SimInvariant` since round m114D, replacing `Env.FksViewAll`; moved here from
    `ViewFact112.lean`, name and statement unchanged): **the gate of the first conjunct of
    `frozen_kill_steps`** (`α₀` hidden and not protected, off the folds hiding its chain, not
    visible), **concluded at the view** `a ≠ α₀` instead of at `α₀`. The view is then hidden and
    unprotected (`Env.WellFormedAndLive.view_unprot_m107B`). No frame premise and no frozen gate:
    it is moved by every context order that does not enlarge the protected set
    (`Env.FksViewHidUnprot_m112D.restore_m112D`), so call entry and return need no carry. Its new
    subjects appear only where an initial lifetime loses its protection or a borrow leaves a
    pinnable position (the producers of row `Env.SimKitOpen.fksVA`). Verdict (as an invariant):
    TRUE-argued (implied by every earlier candidate F′, F″, F‴; `reports/bc3-wD-m112.md`). -/
def Env.FksViewHidUnprot_m112D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    α₀ ∈ Ω.hidden.toFinset → α₀ ∉ Env.prot Γ Ω → a ≠ α₀ →
    ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

/-- The old clause implies the new conjunct (one more premise). -/
theorem Env.FksViewAll.hidUnprot_m114D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (h : Env.FksViewAll D Δ Γ Ω) : Env.FksViewHidUnprot_m112D D Δ Γ Ω :=
  fun π ℓ α₀ a τ_p_0 τ_p w hr hnv hh _ hne hex => h π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex

/-- The new conjunct of an environment with no mutable borrow. -/
theorem Env.FksViewHidUnprot_m112D.of_noMutBorrow_m114D {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (h : ∀ π ℓ α₀ α τ_p_0 τ_p w, ¬ EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω :=
  fun _ _ _ _ _ _ _ hr => absurd hr (h _ _ _ _ _ _ _)

/-- **The new conjunct along a context order with the same protected set (up to inclusion)**,
    pointwise at the borrows (the form of every transport that keeps the environment): a context
    order `Γ^Ω ≤ Γ'^Ω` (`hle`) and `prot(Γ, Ω) ⊆ prot(Γ', Ω)`. The twin `restore_m112D` of
    `ViewFact112.lean` sits downstream; this copy is the upstream one. -/
theorem Env.FksViewHidUnprot_m112D.ctxLe_m114D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ω : Env} (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω))
    (hprot : Env.prot Γ Ω ⊆ Env.prot Γ' Ω) (h : Env.FksViewHidUnprot_m112D D Δ Γ Ω) :
    Env.FksViewHidUnprot_m112D D Δ Γ' Ω := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hnp hne hex
  have hf := h π ℓ α₀ a τ_p_0 τ_p w hr hnv hh (fun hp => hnp (hprot hp)) hne hex
  unfold HasType at hf ⊢
  exact hf.mono (hle.kill (some a))

/-- A revealable position, not visible, of one of the `h` held anonymous bindings on top of the
    environment (the held form of `Env.RevealablePath`, Lean-only as
    `Env.InsideFoldedNotHidingHeld`). -/
def Env.RevealablePathHeld (h : Nat) (Ω : Env) (π : Path) : Prop :=
  ∃ v, π.pos < h ∧ Ω.bindings[π.pos]? = some (BC.Binder.anon, v) ∧ v.RevealableAlong π.projs ∧
    ¬ v.VisibleAlong π.projs

/-- `Env.FrozenKillStepsHeld` for the v2 body (internal form): the live-form clause of the held
    bindings also at their revealable positions, for a hidden initial lifetime. -/
def Env.FrozenKillStepsHeld2 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (h : Nat)
    (Ω : Env) : Prop :=
  Env.FrozenKillStepsV2 D Δ Γ Ω ∧
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) →
    ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    (Ω.InsideFoldedNotHidingHeld h π_b α₀ ∨
      (α₀ ∈ Ω.hidden.toFinset ∧ Env.RevealablePathHeld h Ω π_b)) →
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p

/-- The v2 body implies the v1 body. -/
theorem Env.FrozenKillStepsV2.v1 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (h : Env.FrozenKillStepsV2 D Δ Γ Ω) : Env.FrozenKillStepsV1 D Δ Γ Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hp
  obtain ⟨h₁, h₂⟩ := h.1 π_b ℓ α₀ α τ_p_0 τ_p w hp
  exact ⟨fun hc => h₁ (hc.imp_right .inl), h₂⟩

/-- The held v2 form implies the held v1 form. -/
theorem Env.FrozenKillStepsHeld2.v1 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {h : Nat}
    {Ω : Env} (H : Env.FrozenKillStepsHeld2 D Δ Γ h Ω) : Env.FrozenKillStepsHeld D Δ Γ h Ω :=
  ⟨H.1.v1, fun π ℓ α₀ α τ0 τp w hr hc hx hi => H.2 π ℓ α₀ α τ0 τp w hr hc hx (.inl hi)⟩

/-- The v1 body and the two v2 deltas give the v2 body: (R), the live form of a hidden-class
    borrow at a revealable path, and (O), the outer-view conjunct. -/
theorem Env.FrozenKillStepsV2.of_v1 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (h : Env.FrozenKillStepsV1 D Δ Γ Ω)
    (hR : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
      α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
      Ω.RevealablePath π_b → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p)
    (hO : ∀ (π_b : Path) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
      Ω.OutsideCurFrame π_b ∧ α₀ ∉ Ω.hidden.toFinset ∧ (α ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
      HasType D Δ ((Env.hctx Γ Ω).killOpt (some α)) ∅ w τ_p) :
    Env.FrozenKillStepsV2 D Δ Γ Ω := by
  refine ⟨?_, hO⟩
  rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hc, hx⟩
  obtain ⟨h₁, h₂⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hc, hx⟩
  refine ⟨fun hl => ?_, h₂⟩
  rcases hl with hl | hl | ⟨hh, hrv⟩
  · exact h₁ (.inl hl)
  · exact h₁ (.inr hl)
  · rcases hc with hc | ⟨-, hf⟩
    · exact hR π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hc hx hrv
    · exact absurd (Finset.mem_union_right _ hh) hf

/-- `frozen_kill_steps` (`Env.FrozenKillSteps`, reference body), plus the live-form clause of the
    `h` held anonymous bindings (Lean-only, owner decision H1). The `frozen_kill_steps` conjunct of
    `sim_inv` (`Env.SimInvariant.frozenKillStepsRef`). Under option (a) (R27.23 §1.1) it has the
    same body as `Env.FrozenKillStepsHeld2` (`Env.FrozenKillStepsHeldH.toInternal`,
    `Env.FrozenKillStepsHeld2.toH`). -/
def Env.FrozenKillStepsHeldH (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (h : Nat)
    (Ω : Env) : Prop :=
  Env.FrozenKillSteps D Δ Γ Ω ∧
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) →
    ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    (Ω.InsideFoldedNotHidingHeld h π_b α₀ ∨
      (α₀ ∈ Ω.hidden.toFinset ∧ Env.RevealablePathHeld h Ω π_b)) →
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p

/-- The subject class of `frozen_kill_steps` and the class condition of `unfit_frozen` are
    exclusive when no hidden lifetime is a lifetime of `Γ` (`hidden_wf`): a hidden unprotected `α₀`
    is neither visible nor protected in the current frame, nor frozen or frozen-reached
    (`frz ⊆ prot`) outside it; an outer-class `α₀` is neither frozen nor hidden (`frz ⊆ hidden`). -/
theorem Env.fksSubject_not_badHeaderClass {Γ : LftCtx} {Ω : Env} {π_b : Path} {α₀ : Lifetime}
    (hhid : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅)
    (hc : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset))
    (hb : Env.BadHeaderClass Γ Ω π_b α₀) : False := by
  obtain ⟨hout, hin⟩ := hb
  have hfrzh : ∀ {a}, a ∈ Env.frz Γ Ω → a ∈ Ω.hidden.toFinset := fun ha =>
    List.mem_toFinset.mpr (Env.mem_reach.mp ha).mem_hidden
  rcases hc with hc | ⟨ho, hn⟩
  · obtain ⟨hh, hp⟩ := Finset.mem_sdiff.mp hc
    by_cases ho : Ω.OutsideCurFrame π_b
    · rcases Finset.mem_union.mp (hout ho) with hf | hf
      · have hm : α₀ ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
          Finset.mem_inter.mpr ⟨hh, Finset.mem_union_right _ hf⟩
        rw [hhid] at hm
        exact absurd hm (Finset.notMem_empty _)
      · obtain ⟨ζ, hζ, hr⟩ := Env.mem_reach.mp hf
        exact hp (Env.mem_reach.mpr ⟨ζ, Γ.frozenLive hζ, hr⟩)
    · rcases hin ho with hn | hn
      · exact hn hh
      · exact hp hn
  · rcases Finset.mem_union.mp (hout ho) with hf | hf
    · exact hn (Finset.mem_union_left _ hf)
    · exact hn (Finset.mem_union_right _ (hfrzh hf))

/-- **Reference ⇒ internal** (consumers): under option (a) the reference `frozen_kill_steps`
    (held form) and its internal working form have the same body. -/
theorem Env.FrozenKillStepsHeldH.toInternal {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {h : Nat} {Ω : Env} (H : Env.FrozenKillStepsHeldH D Δ Γ h Ω) :
    Env.FrozenKillStepsHeld2 D Δ Γ h Ω :=
  H

/-- **Internal ⇒ reference** (producers): under option (a) the two forms have the same body; no
    header premise and no dead borrow inside a folded value hiding its chain is asked. -/
theorem Env.FrozenKillStepsHeld2.toH {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {h : Nat}
    {Ω : Env} (H : Env.FrozenKillStepsHeld2 D Δ Γ h Ω) : Env.FrozenKillStepsHeldH D Δ Γ h Ω :=
  H

/-- FKS v2 alias of `Env.FrozenKillStepsHeld2` (flipped). -/
@[reducible] def Env.FrozenKillSteps2W (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (h : Nat)
    (Ω : Env) : Prop :=
  Env.FrozenKillStepsHeld2 D Δ Γ h Ω

/-- Producers state FKS v2 on its real body (`Env.FrozenKillStepsHeld2`). -/
theorem Env.FrozenKillSteps2W.ofReal {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {h : Nat}
    {Ω : Env} (H : Env.FrozenKillStepsHeld2 D Δ Γ h Ω) : Env.FrozenKillSteps2W D Δ Γ h Ω :=
  H

/-- Consumers read FKS v2 on its real body. -/
theorem Env.FrozenKillSteps2W.real {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {h : Nat}
    {Ω : Env} (H : Env.FrozenKillSteps2W D Δ Γ h Ω) : Env.FrozenKillStepsHeld2 D Δ Γ h Ω :=
  H

/-- The child of a value at a path element that local well-formedness declares forgettable:
    the content of a bottom or of a dead borrow, of a cyclic reserved loan, of a virtual mutable
    loan, and of a reserved loan that is no longer reserved. -/
def Value.forgetSourceAt : Value → PathElem → Option Value
  | .bot (some v) _, .bot => some v
  | .deadMutBorrow _ _ _ _ _ (some v), .bot => some v
  | .deadShrBorrow _ _ _ (some v), .bot => some v
  | .cyclicResLoan _ _ _ _ _ _ _ v, .loan => some v
  | .virtualMutLoan _ _ v _ _, .loan => some v
  | .resLoan false _ _ _ _ v _ _ _ _ _, .loan => some v
  | _, _ => none

/-- The forgettability sources of a reserved loan depend only on its `res` flag. -/
theorem Value.resLoan_forgetSourceAt_none {res vis vis' : Bool} {ℓ ℓ' : LoanId}
    {α₀ β₀ α₀' β₀' : Lifetime} {α β α' β' : Option Lifetime} {p f p' f' : BC.Ty}
    {ts ts' : List BC.Ty} {v v' : Value} {e : PathElem}
    (h : (Value.resLoan res ℓ' α₀' α' p' v' vis' β₀' β' f' ts').forgetSourceAt e = none) :
    (Value.resLoan res ℓ α₀ α p v vis β₀ β f ts).forgetSourceAt e = none := by
  cases res with
  | true => cases e with
    | var | deref | loan | bot | cycle | field | ifThenElse => rfl
  | false =>
      cases e with
      | loan => nomatch h
      | var | deref | bot | cycle | field | ifThenElse => rfl

/-- `Q` crosses no forgettability source from `v` on. -/
def Value.ForgetFreeAlong : Value → PathElems → Prop
  | _, [] => True
  | v, e :: P => v.forgetSourceAt e = none ∧ ∀ c, v.childAt e = some c → c.ForgetFreeAlong P

/-- The hard initial lifetimes of a node: those whose liveness `Value.HardHeadLive` asks, and
    `α₀` of a virtual mutable loan (asked by `no_lifetime_for`). -/
def Value.hardInitLfts : Value → Finset Lifetime
  | .mutLoan _ _ α₀ _ _ _ => {α₀}
  | .virtualMutLoan α₀ _ _ _ _ => {α₀}
  | .resLoan res _ α₀ _ _ _ _ β₀ _ _ _ => if res then {α₀, β₀} else {β₀}
  | .resBorrow _ _ α₀ _ _ _ β₀ _ _ _ => {α₀, β₀}
  | .cyclicResLoan _ _ _ β₀ _ _ _ _ => {β₀}
  | .cyclicResBorrow _ _ β₀ _ _ _ _ _ => {β₀}
  | _ => ∅

/-- The typed containers whose content is typed against stored types: the pinned and cyclic
    mutable borrows, the activated reserved loans and borrows, and the folded ADT values. -/
def Value.IsContentContainer : Value → Prop
  | .pinnedMutBorrow .. | .cyclicMutBorrow .. | .activatedResLoan .. | .activatedResBorrow .. =>
      True
  | .adt _ _ false _ _ _ _ _ _ => True
  | _ => False

/-- `outer_revealed_covered(𝒟, Δ, Γ, Ω)` (`doc/Proofs/llbca.typ`, § Self-referential values):
    below a typed container `y` at a visible path of a named binding outside the current frame,
    a node `u` other than a mutable borrow, read along a path crossing no forgettability source,
    with a hard initial lifetime neither frozen nor hidden, has an ancestor-or-self `w` strictly
    below `y` whose BC view is forgettable in `Env.hctx Γ Ω`. Such a lifetime was hidden
    at the call and revealed by a callee (`reports/bc3-assess-outer-bot.md` §2). -/
def Env.OuterRevealedCovered (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ (x : String) (root : Value) (Q₀ : PathElems) (e : PathElem) (R : PathElems)
    (y c u : Value),
    (BC.Binder.named x, root) ∈ Ω.outFrames.bindings →
    root.VisibleAlong Q₀ → Read root Q₀ y → y.IsContentContainer → y.childAt e = some c →
    Read c R u → root.ForgetFreeAlong (Q₀ ++ e :: R) →
    (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (∃ a ∈ u.hardInitLfts, a ∉ Γ.frozen ∧ a ∉ Ω.hidden) →
    ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α inside w.toBC

/-- Contained fold anchors of an environment: `anchors_contained(Γ^Ω, v)` for every
    binding `(b, v)` of `Ω` (`doc/Proofs/llbca.typ`, § Self-referential values, *Contained fold
    anchors*). -/
def Env.AnchorsContained (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained (Env.hctx Γ Ω)

/-- `var_frozen(Γ, Ω)` (`doc/Proofs/llbca.typ`, § Self-referential values, *Frozen type-variable
    payloads*): the payloads of the type-variable values of `Ω` are frozen in the stored `Γ` (not
    only in the well-formedness context `Env.hctx Γ Ω`). -/
@[typst "pvarfrozen" [true, true] false]
def Env.VarPayloadsFrozen (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ b ∈ Ω.bindings, ∀ {P : PathElems} {name : String} {w : Value},
    Read b.2 P (.var name w) → w.Frozen Γ

/-- `pmb_anchors_hidden(Γ, Ω)` (`doc/Proofs/llbca.typ`, § Self-referential values, *Pinned
    contents*): the content of a pinned mutable borrow whose initial lifetime is live in `Γ^Ω` has
    dead fold anchors in `Γ^Ω`. -/
def Env.PmbAnchorsHidden (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (β : Option Lifetime) (τ_p_0 τ_p τ_c : BC.Ty)
    (v_c : Value), EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) →
    ¬ BC.LftDead (Env.hctx Γ Ω) (some α₀) → v_c.AnchorsDead (Env.hctx Γ Ω)

/-- `phi_fold_exists(Ω)` (`doc/Proofs/llbca.typ`, § Self-referential values, *Forget folds*):
    every Forget-MutableBorrow fold read in `Ω` hides a lifetime (`φ = true → η⃗ ≠ []`).
    Preservation [reasoned]: `FoldValue` under Reorg-Forget-MutableBorrow folds at `γ⃗_k ≠ []`;
    Reorg-Fold folds with `φ = false`; Subtype-Adt, `Value.EndLifetimes`
    (`Value.EndLifetimes.adt_keeps`) and renaming keep `η⃗` and do not turn `φ` on; Reorg-Unfold
    and Copy-Adt produce `φ = false`. -/
def Env.PhiFoldExists (Ω : Env) : Prop :=
  ∀ {π : Path} {T : String} {n : Nat} {cons : Bool} {hdr : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime},
    EnvRead Ω π (.adt T n cons hdr τs vs ηs ζ true) → ηs ≠ []

/-- The conjuncts of the invariant kit (`reports/bc3-hcs-design-v17.md` R27.13, R27.8.1, R27.22–R27.25,
    R27.32 §2.3), bundled for the producers of `Env.SimInvariant`, with the held values `held` of a
    step in flight: every conjunct is stated on `Env.consAnonList held Ω`. The kit stores the
    conjuncts `pmb_anchors_hidden`, `phi_fold_exists` and `outer_prot_forms`; `dead_forms_outer` is
    derived from it with FKS v1 and `outer_frozen` (`Env.SimKitH.deadFormsOuter`,
    `Env.SimInvariant.deadFormsOuter`, `E2OuterPerm.lean`), as are `dead_forms`,
    `pinned_dead_forms`, `dead_forms_anon` and `unfit_frozen` (`Env.SimInvariant.deadForms`,
    `E2Core.lean`; `Env.SimInvariant.pinnedDeadForms`, `PinnedFromFks.lean`;
    `Env.SimInvariant.deadFormsAnon`; `Env.SimInvariant.unfitFrozen`). -/
structure Env.SimKitH (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (held : List Value) (Ω : Env) :
    Prop where
  pmbAnchorsHidden : Env.PmbAnchorsHidden Γ (Env.consAnonList held Ω)
  phiFoldExists : Env.PhiFoldExists (Env.consAnonList held Ω)
  outerProtForms : Env.OuterProtForms D Δ Γ (Env.consAnonList held Ω)

/-- The conjuncts `pmb_anchors_hidden` and `phi_fold_exists` of the kit (proof-side bundle,
    without the E2 family). -/
structure Env.SimKitB (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop where
  pmbAnchorsHidden : Env.PmbAnchorsHidden Γ Ω
  phiFoldExists : Env.PhiFoldExists Ω

/-- The landing conjuncts `loans_landed` and `held_loans_landed` of `Env.SimInvariant` (design
    R27.36 §1.2 I2; `reports/bc3-inv-held.md`), bundled for the builders
    `Env.SimInvariant.Base.toSimH`, `…PreFlip.toSimH`, `…toSimB`, `…toSimO` and
    `Env.SimInvariantPending.toSimInvariantB`, whose argument `hp3` defaults to the temporary bridge `Env.CoreSimInvariant.p3FieldsTODO` until each
    producer supplies it. Round 50 (K11″ K-DEF): `tracked_uncrossable` is no longer a conjunct (it
    is FALSE, `reports/bc3-design-k11.md` K2); its replacement is the promise kit `Env.SimKitPL`. -/
structure Env.SimKitP3 (D : BC.DeclCtx) (Γ : LftCtx) (held : List Value) (Ω : Env) : Prop where
  loansLanded : Env.LoansLanded D Γ (Env.consAnonList held Ω)
  heldLoansLanded : Env.HeldLoansLanded D held Ω

/-- The promise conjuncts `promise_landed` and `held_promise_landed` of `Env.SimInvariant` (K11″,
    `reports/bc3-design-k11.md` §K″2 items 20, 27), bundled for the same builders (argument `hpl`,
    defaulting to the temporary bridge `Env.CoreSimInvariant.promiseFieldsTODO`). -/
structure Env.SimKitPL (D : BC.DeclCtx) (Γ : LftCtx) (held : List Value) (Ω : Env) : Prop where
  promiseLanded : Env.PromiseLandedInv D Γ (Env.consAnonList held Ω)
  heldPromiseLanded : Env.HeldPromiseLanded D held Ω

/-- The kill-step conjuncts added by F-OUT2 (`Env.OuterProtKillForms`, design R27.37 §5) and P2-K
    (`Env.FksViewKillProt`, `reports/bc3-inv-p2.md` with `reports/bc3-atk-p2.md` A1, A2), bundled
    for the same builders as `Env.SimKitP3` (argument `hks`, defaulting to the temporary bridge
    `Env.CoreSimInvariant.killStepFieldsTODO`). -/
structure Env.SimKitKS (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (held : List Value)
    (Ω : Env) : Prop where
  outerProtKillForms : Env.OuterProtKillForms D Δ Γ (Env.consAnonList held Ω)
  fksViewKillProt : Env.FksViewKillProt D Δ Γ (Env.consAnonList held Ω)

/-- Residue hypothesis of `loans_landed` at the plain unfold (`reports/bc3-inv-rvar.md` §3, own-view
    lemma OV with its residues U2, U3, R-RES, and the write-locality of the landing walk): every
    hard loan of hidden lifetime of the unfolded binding `i` of the target is landed. -/
def Env.UnfoldBindingLanded (D : BC.DeclCtx) (Ω' : Env) (i : Nat) : Prop :=
  ∀ (x : String) (root : Value) (P : PathElems) (α₀ : Lifetime),
    Ω'.bindings[i]? = some (.named x, root) → root.LandSubjectAt P α₀ → α₀ ∈ Ω'.hidden →
    root.LandedAt D Ω' P α₀


/-- Residue hypothesis of `promise_landed` at the plain unfold (K11″ K-KIT, the twin of
    `Env.UnfoldBindingLanded`: the own-view lemma OV of `reports/bc3-inv-rvar.md` §3 with its
    residues, for the exposed mutable borrows of the unfolded binding `i`): every promise subject of
    the unfolded binding of the target is promise-landed. TRUE-argued as `Env.UnfoldBindingLanded`
    (the unfold only reveals the content of `K`, whose borrows were not exposed before). -/
def Env.UnfoldBindingPromiseLanded (D : BC.DeclCtx) (Γ : LftCtx) (Ω' : Env) (i : Nat) : Prop :=
  ∀ (x : String) (root : Value) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
    Ω'.bindings[i]? = some (.named x, root) → Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Env.PromiseSubject Γ Ω' i α₀ α → root.ExposedMB D S → w.LandSubjectAt X a →
    (a ∈ Ω'.hidden ∨ (Ω'.curFrame.bindings.length ≤ i ∧ a ∉ Γ.frozen)) →
    Value.PromiseLanded D Ω' root S w τ_p X a


/-- The invariant kit with no held value. -/
abbrev Env.SimKit (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  Env.SimKitH D Δ Γ [] Ω

/-- The current frame of `Env.consAnonList held Ω` has `held.length` more bindings than that of
    `Ω` (moved here from `Call/Frame/CallerKillSteps.lean`, round 12). -/
theorem Env.consAnonList_curFrame_length (held : List Value) (Ω : Env) :
    (Env.consAnonList held Ω).curFrame.bindings.length =
      held.length + Ω.curFrame.bindings.length := by
  induction held with
  | nil => simp
  | cons v vs ih =>
      simp only [Env.consAnonList]
      rw [Env.curFrame_consAnon]
      simp only [Env.consAnon, Env.bindings_cons_binding, List.length_cons, ih]
      omega

/-- `hidden_wf`'s third conjunct holds vacuously for no held value. -/
theorem Env.HeldHiddenWf.nil (Ω : Env) : Env.HeldHiddenWf [] Ω :=
  fun _ hv => absurd hv List.not_mem_nil

/-- `hidden_wf`'s third conjunct for the held values, pointwise. -/
theorem Env.HeldHiddenWf.not_mem {held : List Value} {Ω : Env} (h : Env.HeldHiddenWf held Ω)
    {v : Value} (hv : v ∈ held) {z : Lifetime} (hz : z ∈ (Env.consAnonList held Ω).hidden) :
    z ∉ v.toBC.lifetimes := fun hl => by
  have hm : z ∈ (Env.consAnonList held Ω).hidden.toFinset ∩ v.toBC.lifetimes :=
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz, hl⟩
  rw [h v hv] at hm
  simp at hm

/-- **`Env.HeldHiddenWf.push`**: pushing a held value naming no hidden lifetime of the pre-state, at
    a step whose hidden lifetimes are among those of the pre-state, keeps `hidden_wf`'s third
    conjunct for the held values. -/
theorem Env.HeldHiddenWf.push {held : List Value} {Ω Ω' : Env} {v : Value}
    (h : Env.HeldHiddenWf held Ω)
    (hhid : ∀ a, a ∈ (Env.consAnonList (v :: held) Ω').hidden →
      a ∈ (Env.consAnonList held Ω).hidden)
    (hv : ∀ a ∈ v.toBC.lifetimes, a ∉ (Env.consAnonList held Ω).hidden) :
    Env.HeldHiddenWf (v :: held) Ω' := by
  intro u hu
  refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
  obtain ⟨haH, hal⟩ := Finset.mem_inter.mp ha
  have hpre := hhid a (List.mem_toFinset.mp haH)
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hv a hal hpre
  · exact h.not_mem hu hpre hal

/-- `hidden_wf`'s third conjunct for the held values only reads the hidden lifetimes of `Ω_H` and
    the lifetimes of the held values. -/
theorem Env.HeldHiddenWf.of_hidden {held held' : List Value} {Ω Ω' : Env}
    (h : Env.HeldHiddenWf held Ω)
    (hhid : ∀ a, a ∈ (Env.consAnonList held' Ω').hidden → a ∈ (Env.consAnonList held Ω).hidden)
    (hheld : ∀ v ∈ held', ∀ a ∈ v.toBC.lifetimes, ∃ u ∈ held, a ∈ u.toBC.lifetimes) :
    Env.HeldHiddenWf held' Ω' := by
  intro v hv
  refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
  obtain ⟨haH, hal⟩ := Finset.mem_inter.mp ha
  obtain ⟨u, hu, hau⟩ := hheld v hv a hal
  exact h.not_mem hu (hhid a (List.mem_toFinset.mp haH)) hau

/-- Pushing a held value with no hidden lifetime and no BC lifetime (a literal) keeps `hidden_wf`'s
    third conjunct for the held values. -/
theorem Env.HeldHiddenWf.consLit {held : List Value} {Ω : Env} (h : Env.HeldHiddenWf held Ω)
    {v : Value} (hv : v.hidden = []) (hl : v.toBC.lifetimes = ∅) :
    Env.HeldHiddenWf (v :: held) Ω :=
  h.push (fun a ha => by
      rwa [show Env.consAnonList (v :: held) Ω = Env.consAnon v (Env.consAnonList held Ω) from rfl,
        Env.hidden_consAnon, hv, List.nil_append] at ha)
    (fun a ha => by simp [hl] at ha)

/-- One held value pushed onto a state with no held value: `hidden_wf`'s third conjunct holds for it
    when its BC lifetimes are lifetimes of `Γ` (not hidden, `hidden_wf`'s second conjunct) or are not
    hidden in the pre-state, at a step whose hidden lifetimes are among those of the pre-state. -/
theorem Env.HeldHiddenWf.single {Γ : LftCtx} {Ω Ω' : Env} {v : Value} (hhw : Env.HiddenWf Γ Ω)
    (hhid : ∀ a, a ∈ (Env.consAnon v Ω').hidden → a ∈ Ω.hidden)
    (hv : ∀ a ∈ v.toBC.lifetimes, a ∈ Γ.lifetimes ∨ a ∉ Ω.hidden) :
    Env.HeldHiddenWf [v] Ω' :=
  (Env.HeldHiddenWf.nil Ω).push hhid fun a ha hm => by
    rcases hv a ha with hΓ | hn
    · have hm' : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hm, hΓ⟩
      rw [hhw.2.1] at hm'
      simp at hm'
    · exact hn hm

/-! ### The landing conjuncts in the LL-HS/EC form (round m90I, design `reports/bc3-wD-m65.md`)

`sim_inv` stores the landing conjuncts `loans_landed` and `promise_landed` for the **frames below
the current one** only (`Env.LoansLandedOuter`, `Env.PromiseLandedOuter`: today's clauses there).
Their current-frame clauses (LL-HS/EC: a hidden subject is landed or below a hiding shape of the
binding's BC view) are **not stored**: they are theorems of `Env.WellFormed` + `Env.HiddenWf` + the
stored outer clause (`Env.loansLandedHS_of_outer_m65D`, `Env.promiseLandedInvHS_of_outer_m67D`,
accessors `Env.SimInvariant.loansLandedEC_m90I` / `…promiseLandedEC_m90I` in
`Environment/HidingShapesWire90.lean`). The held clauses `held_loans_landed` /
`held_promise_landed` are current-frame clauses too and are likewise not stored (their LL-HS/EC
derivation for a non-empty held list is plan item H of `reports/bc3-wC-m79.md`, TRUE-argued, not
mechanized). The only consumer of the *old* current-frame clauses (`Env.LoansLanded`,
`Env.PromiseLandedInv`) is the call entry: they are established by the realization pass before a
call statement (row `Env.SimKitOpen.callRealize_m106I`, accessor
`Env.SimInvariant.callRealize_m106I`) and carried through the argument operands with their held
clauses (`Env.OldKits_m106I`, round m106I). Round m90I's temporary bridge (old clauses from
`sim_inv`) is deleted (round m106I). -/

/-- **`loans_landed`, the stored clause (LL-HS/EC)**: a landing subject of a named binding outside
    the current frame whose lifetime is hidden or not frozen is landed. This is the second conjunct
    of `Env.LoansLanded` (and the body of `Env.OuterLanded_m65D`). -/
def Env.LoansLandedOuter (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (α₀ : Lifetime),
    Ω.bindings[i]? = some (.named x, root) → root.LandSubjectAt P α₀ →
    Ω.curFrame.bindings.length ≤ i → (α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen) →
    root.LandedAt D Ω P α₀

/-- **`promise_landed`, the stored clause (LL-HS/EC)**: the clause of `Env.PromiseLandedInv` for
    the bindings outside the current frame (the body of `Env.OuterPromiseLanded_m68D`). -/
def Env.PromiseLandedOuter (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
    Ω.bindings[i]? = some (.named x, root) → Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Ω.curFrame.bindings.length ≤ i → Env.PromiseSubject Γ Ω i α₀ α → root.ExposedMB D S →
    w.LandSubjectAt X a → (a ∈ Ω.hidden ∨ a ∉ Γ.frozen) →
    Value.PromiseLanded D Ω root S w τ_p X a

/-- **The held landing clauses are not stored (LL-HS/EC).** A marker with no content, kept as the
    type of the two former held landing fields of `Env.SimInvariant` so that the positional
    constructor keeps its 25 arguments (`Env.SimInvariantEC_m68D.toSim_m68D` in
    `HidingShapesReal.lean` builds it positionally); to be removed with those fields once that
    file is updated. -/
structure Env.HeldLandingDerived (D : BC.DeclCtx) (Γ : BC.LftCtx) (held : List Value)
    (Ω : Env) : Prop

/-- The present `loans_landed` gives the stored clause. -/
theorem Env.LoansLanded.toOuter {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.LoansLanded D Γ Ω) : Env.LoansLandedOuter D Γ Ω :=
  fun i x root P α₀ hb hs ho hc => by
    rcases hc with hh | hf
    · exact h i x root P α₀ hb hs (.inl hh)
    · exact h i x root P α₀ hb hs (.inr ⟨ho, hf⟩)

/-- The present `promise_landed` gives the stored clause. -/
theorem Env.PromiseLandedInv.toOuter {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.PromiseLandedInv D Γ Ω) : Env.PromiseLandedOuter D Γ Ω :=
  fun i x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr ho hs hx hl ha => by
    rcases ha with hh | hf
    · exact h i x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr hs hx hl (.inl hh)
    · exact h i x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr hs hx hl (.inr ⟨ho, hf⟩)

/-- Compatibility coercions (round m90I) for positional producers of `Env.SimInvariant` written
    against the former field types (`HidingShapesReal.lean`, which this round does not edit). -/
instance {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} :
    Coe (Env.LoansLanded D Γ Ω) (Env.LoansLandedOuter D Γ Ω) :=
  ⟨Env.LoansLanded.toOuter⟩

instance {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} :
    Coe (Env.PromiseLandedInv D Γ Ω) (Env.PromiseLandedOuter D Γ Ω) :=
  ⟨Env.PromiseLandedInv.toOuter⟩

instance {D : BC.DeclCtx} {Γ : BC.LftCtx} {held : List Value} {Ω : Env} :
    Coe (Env.HeldLoansLanded D held Ω) (Env.HeldLandingDerived D Γ held Ω) :=
  ⟨fun _ => ⟨⟩⟩

instance {D : BC.DeclCtx} {Γ : BC.LftCtx} {held : List Value} {Ω : Env} :
    Coe (Env.HeldPromiseLanded D held Ω) (Env.HeldLandingDerived D Γ held Ω) :=
  ⟨fun _ => ⟨⟩⟩

/-- Full simulation invariant: the core invariant, WF-CYCLE
    (`Env.ClosedCycles`), and counted borrow-dependency acyclicity over the
    environment together with its held intermediate values. With no held
    values, this is the reference's `sim_inv` (`doc/Proofs/llbca.typ`,
    § Simulation of BC), which the reference names without stating. The reference's derived
    `dead_forms`, `pinned_dead_forms`, `dead_forms_anon` and `unfit_frozen` are no fields:
    `Env.SimInvariant.deadForms` (`E2Core.lean`), `Env.SimInvariant.pinnedDeadForms`
    (`PinnedFromFks.lean`), `Env.SimInvariant.deadFormsAnon`, `Env.SimInvariant.unfitFrozen`. -/
structure Env.SimInvariant (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env) : Prop where
  /-- The structural part of the invariant. -/
  core : Env.CoreSimInvariant D Δ Γ held Ω
  /-- WF-CYCLE: every cyclic mutable loan lies inside its partner borrow. -/
  closedCycles : Env.ClosedCycles (Env.consAnonList held Ω)
  /-- Every borrow-dependency cycle crosses a pointer indirection. -/
  borrowDepAcyclic : (Env.consAnonList held Ω).BorrowDepAcyclic
  /-- `hidden_wf(Γ, Ω)` (`doc/Proofs/llbca.typ`, § Self-referential values). -/
  hiddenWf : Env.HiddenWf Γ (Env.consAnonList held Ω)
  /-- `hidden_pinned(Ω)` (`doc/Proofs/llbca.typ`, § Self-referential values). -/
  hiddenPinned : Env.HiddenPinned Γ (Env.consAnonList held Ω)
  /-- `pinned_links(𝒟, Δ, Γ, Ω)` (`doc/Proofs/llbca.typ`, § Self-referential values). -/
  pinnedLinks : Env.PinnedLinks D Δ Γ (Env.consAnonList held Ω)
  /-- Lean-only working form: the internal v1 body (`Env.FrozenKillStepsV1`), with its live-form
      clause extended to the folded values of the held bindings (`Env.FrozenKillStepsHeld`).
      Implied by `frozenKillSteps2` (`Env.FrozenKillStepsHeld2.v1`): not a separate conjunct. -/
  frozenKillSteps : Env.FrozenKillStepsHeld D Δ Γ held.length (Env.consAnonList held Ω)
  /-- `outer_revealed_covered(𝒟, Δ, Γ, Ω)` (`doc/Proofs/llbca.typ`, § Self-referential
      values). -/
  outerRevealedCovered : Env.OuterRevealedCovered D Δ Γ (Env.consAnonList held Ω)
  /-- Contained fold anchors (`doc/Proofs/llbca.typ`, § Self-referential values, *Contained fold
      anchors*). -/
  anchorsContained : Env.AnchorsContained Γ (Env.consAnonList held Ω)
  /-- `var_frozen(Γ, Ω)` (`doc/Proofs/llbca.typ`, § Self-referential values, *Frozen type-variable
      payloads*), in the stored `Γ`. -/
  varFrozen : Env.VarPayloadsFrozen Γ (Env.consAnonList held Ω)
  /-- `hidden_pinned(Γ, Ω)`, conjunct 2 (L7.2): mutable borrows at positions pinnable for a hidden
      initial lifetime have it protected (alias `Env.HiddenPinned2W`, reducible to the body). -/
  hiddenPinned2 : Env.HiddenPinned2W Γ (Env.consAnonList held Ω)
  /-- `anchors_acyclic(Ω)` (L10). Behind the stage-7 alias until S7d. -/
  anchorsAcyclic : Env.AnchorsAcyclicW (Env.consAnonList held Ω)
  /-- Lean-only working form of `frozen_kill_steps` (`Env.FrozenKillStepsHeld2`): the same body as
      `frozenKillStepsRef` (`Env.FrozenKillStepsHeldH.toInternal`,
      `Env.FrozenKillStepsHeld2.toH`). It implies the field
      `frozenKillSteps` (`Env.FrozenKillStepsHeld2.v1`). -/
  frozenKillSteps2 : Env.FrozenKillSteps2W D Δ Γ held.length (Env.consAnonList held Ω)
  /-- `pmb_anchors_hidden(Γ, Ω)` (`doc/Proofs/llbca.typ`, § Self-referential values). -/
  pmbAnchorsHidden : Env.PmbAnchorsHidden Γ (Env.consAnonList held Ω)
  /-- `phi_fold_exists(Ω)` (`doc/Proofs/llbca.typ`, § Self-referential values). -/
  phiFoldExists : Env.PhiFoldExists (Env.consAnonList held Ω)
  /-- `outer_prot_forms(𝒟, Δ, Γ, Ω)` (`doc/Proofs/llbca.typ`, § Self-referential values): the stored
      restriction of `dead_forms_outer` (derived, `Env.SimInvariant.deadFormsOuter`, `E2OuterPerm.lean`;
      R27.31 (d), `reports/bc3-w2-r13.md`). -/
  outerProtForms : Env.OuterProtForms D Δ Γ (Env.consAnonList held Ω)
  /-- `frozen_kill_steps(𝒟, Δ, Γ, Ω)` (`doc/Proofs/llbca.typ`, § Self-referential values), held
      form (`Env.FrozenKillStepsHeldH`). The fields `frozenKillSteps` and `frozenKillSteps2` are
      its Lean-only working forms (`Env.FrozenKillStepsHeldH.toInternal`). -/
  frozenKillStepsRef : Env.FrozenKillStepsHeldH D Δ Γ held.length (Env.consAnonList held Ω)
  /-- The third conjunct of `hidden_wf(Γ, Ω_H)` for the held values (`doc/Proofs/llbca.typ`,
      § Simulation of BC); `hiddenWf` states it for the named bindings. -/
  hiddenWfHeld : Env.HeldHiddenWf held Ω
  /-- `promise_landed(𝒟, Γ, Ω)` (`doc/Proofs/llbca.typ`, § Self-referential values; K11″,
      `reports/bc3-design-k11.md` §K″2 item 20; replaces `tracked_uncrossable`, round 50), in the
      LL-HS/EC form (round m90I): only its clause for the frames below the current one is stored;
      the current-frame clause is derived (`Env.SimInvariant.promiseLandedEC_m90I`). -/
  promiseLandedOuter : Env.PromiseLandedOuter D Γ (Env.consAnonList held Ω)
  /-- `loans_landed(𝒟, Γ, Ω)` (`doc/Proofs/llbca.typ`, § Self-referential values; design R27.36
      §1.2 I2, corrected by R27.37 §2.4), in the LL-HS/EC form (round m90I): only its clause for
      the frames below the current one is stored; the current-frame clause is derived
      (`Env.SimInvariant.loansLandedEC_m90I`). -/
  loansLandedOuter : Env.LoansLandedOuter D Γ (Env.consAnonList held Ω)
  /-- The live half of `outer_prot_forms(𝒟, Δ, Γ, Ω)` (`doc/Proofs/llbca.typ`, § Self-referential
      values; F-OUT2, design R27.37 §5): kill-steps at the initial lifetime. -/
  outerProtKillForms : Env.OuterProtKillForms D Δ Γ (Env.consAnonList held Ω)
  /-- The gate G₂ of the second conjunct of `frozen_kill_steps(𝒟, Δ, Γ, Ω)` (`doc/Proofs/llbca.typ`,
      § Self-referential values; P2-K, `reports/bc3-inv-p2.md`, `reports/bc3-atk-p2.md` A2). -/
  fksViewKillProt : Env.FksViewKillProt D Δ Γ (Env.consAnonList held Ω)
  /-- Former `held_loans_landed(𝒟, H, Ω_H)`: a current-frame clause, not stored in the LL-HS/EC
      form (round m90I; `Env.HeldLandingDerived`). -/
  heldLoansLandedEC : Env.HeldLandingDerived D Γ held Ω
  /-- Former `held_promise_landed(𝒟, H, Ω_H)`: likewise not stored (round m90I). -/
  heldPromiseLandedEC : Env.HeldLandingDerived D Γ held Ω
  /-- `fks_view_hid(𝒟, Δ, Γ, Ω)` (`doc/Proofs/llbca.typ`, § Self-referential values; F‴ₕ,
      `reports/bc3-wD-m112.md` §5; round m114D, replacing `fks_view_all` = `Env.FksViewAll`,
      false at reachable states). -/
  fksViewHidUnprot : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList held Ω)

/-- Proof-only (round m20, moved here round m22): **the typing residue of Reorg-Fold**: no
    landing subject and no mutable borrow strictly inside a folded value of a named binding, on
    its folded spine and out of activated content, carries a lifetime of `γ⃗` as its initial
    lifetime or view (FALSE as stated; superseded by `Env.FoldedSubjectsAvoid_m59D`, itself no longer
    owed since round m90I). -/
def Env.FoldedSubjectsAvoid_m20 (γs : List Lifetime) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (Q : PathElems) (e : PathElem) (R : PathElems)
    (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (υs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    Ω.bindings[i]? = some (.named x, root) →
    Read root Q (.adt T n false hd τs υs ηs ζ φ) →
    (∀ a, root.LandSubjectAt (Q ++ e :: R) a → root.FoldedSpineAlong (Q ++ e :: R) →
      ¬ root.InArlArbContent (Q ++ e :: R) → a ∉ γs) ∧
    (∀ ℓ α₀ α τ_p_0 τ_p w, Read root (Q ++ e :: R) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      root.FoldedSpineAlong (Q ++ e :: R) → ¬ root.InArlArbContent (Q ++ e :: R) →
      α₀ ∉ γs ∧ ∀ b, α = some b → b ∉ γs)

/-- Proof-only (round m59, worker D; replaces `Env.FoldedLoansAvoid_m56D`, which is
    FALSE-as-stated, crate E of `reports/bc3-wD-m57.md`): **the loan clause of the typing residue
    of a hide, after P-WRAP-C**. A landing subject of lifetime `a ∈ γ⃗` strictly inside a folded
    value of a named binding of the **current frame**, outside the written node at `Q₀` of binding
    `i₀`, on its folded spine and out of activated content, is deep below `⊥` (the only landing a
    live loan of `γ⃗` can have there: it is on the spine, out of activated content, and no fold
    hides the live `a`). Before → after (round m59): the conclusion was `a ∉ γ⃗` at every binding
    (false: a loan of `γ` in the content of a borrow typed by Subtype-MutableBorrow-Dead-Right, or
    typed at a `⊥` of the declared field type); it is now `BelowBotD` at the current frame, the
    outer frames being covered by the source's `loans_landed` (a lifetime of `γ⃗` is not frozen).
    Verdict (round m60, `reports/bc3-wD-m60.md`): **FALSE-as-stated** even under the completion
    clause `Env.DeadRightDone_m59D`. Crate TA: Dead-Right inside the type-argument comparison of a
    nested fold, `w : W<&'p mut …>` in `z : Out<∅>`. Crate NS: Dead-Right below a shared loan.
    Both are kernel-checked on the BC side and for the LLBCα value (`Tests/FoldLoans{TA,NS}M60D*`).
    In both, `loans_landed` also fails after the hide, so the derivation must change (proposal
    P-WRAP-C2 in the report). -/
def Env.FoldedLoansBot_m59D (D : BC.DeclCtx) (γs : List Lifetime) (Ω : Env) (i₀ : Nat)
    (Q₀ : PathElems) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (Q : PathElems) (e : PathElem) (R : PathElems)
    (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (υs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
    Read root Q (.adt T n false hd τs υs ηs ζ φ) → (i ≠ i₀ ∨ ¬ Q₀ <+: Q) →
    ∀ a, root.LandSubjectAt (Q ++ e :: R) a → root.FoldedSpineAlong (Q ++ e :: R) →
      ¬ root.InArlArbContent (Q ++ e :: R) → a ∈ γs → root.BelowBotD D (Q ++ e :: R)

/-- Proof-only (round m59, worker D; generalizes `Env.FoldedPromiseAbove_m56D`): **the promise
    landing of a content subject below a `⊥` typed above its borrow, strictly inside a folded
    value**. An exposed mutable borrow of a named binding, strictly inside a folded value, that
    is newly made a subject by `γ⃗` or holds a content subject of `γ⃗` (round m59: the second
    case is new, it is what the promise kits need once `Env.FoldedLoansBot_m59D` puts such a
    subject below a `⊥` instead of excluding it), has the content subject of lifetime `a` at `X`
    (`a` hidden, unfrozen outside the current frame, or in `γ⃗`), deep below a `⊥` reached from an
    anchor above the borrow and not from one inside its content, promise-landed. Before → after:
    the borrow condition `α₀ ∈ γ⃗ ∨ α ∈ γ⃗` became `(α₀ ∈ γ⃗ ∨ α ∈ γ⃗) ∨ a ∈ γ⃗`, the subject
    condition gained `∨ a ∈ γ⃗`. -/
def Env.FoldedPromiseAbove_m59D (D : BC.DeclCtx) (Γ : BC.LftCtx) (γs : List Lifetime)
    (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (Q : PathElems) (e : PathElem) (R : PathElems)
    (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (υs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
    Ω.bindings[i]? = some (.named x, root) →
    Read root Q (.adt T n false hd τs υs ηs ζ φ) →
    Read root (Q ++ e :: R) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    root.ExposedMB D (Q ++ e :: R) →
    ((α₀ ∈ γs ∨ ∃ b, α = some b ∧ b ∈ γs) ∨ a ∈ γs) →
    w.LandSubjectAt X a →
    ((a ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ i ∧ a ∉ Γ.frozen)) ∨ a ∈ γs) →
    root.BelowBotD D ((Q ++ e :: R) ++ .deref :: X) → ¬ w.BelowBotD D X →
    Value.PromiseLanded D Ω root (Q ++ e :: R) w τ_p X a

/-- Proof-only (round m59, worker D; replaces `Env.FoldedSubjectsAvoid_m56D`): **the typing
    residue of Reorg-Fold and Reorg-Forget-MutableBorrow** at the written node `Q₀` of binding `i₀`
    (`Env.FoldedLoansBot_m59D` and `Env.FoldedPromiseAbove_m59D`; both FALSE as stated, crates TA,
    NS and PAB2). **No longer owed** since round m90I: the rows `Env.SimKitOpen.foldHide` and
    `Env.SimKitOpen.forgetMutBorrow` that owed it are deleted, the hides now transport only the
    stored outer clauses (`Reorg/OuterLandingHide.lean`) and the current-frame clauses are derived
    (LL-HS/EC). Kept as the hypothesis of the old-clause lemmas of `Reorg/FoldLandingKit.lean`
    (`Env.LoansLanded.fold_m20`, …), which nothing in the simulation uses any more. -/
def Env.FoldedSubjectsAvoid_m59D (D : BC.DeclCtx) (Γ : BC.LftCtx) (γs : List Lifetime)
    (Ω : Env) (i₀ : Nat) (Q₀ : PathElems) : Prop :=
  Env.FoldedLoansBot_m59D D γs Ω i₀ Q₀ ∧ Env.FoldedPromiseAbove_m59D D Γ γs Ω

/-- Proof-only (round m59, worker D; P-WRAP-C via DEAD-RIGHT-F, `reports/bc3-atk-wrapc.md`,
    `reports/bc3-wD-m59.md`): **the completion clause of policy P's DEAD-RIGHT-F selection before
    a hide of the lifetimes `H`**. No live mutable borrow `C = MB(ℓ, α₀, α, τ_p_0, τ_p, w)` read at
    a structural path `P` (`Value.StructAlong`) of the field `k` of a folded value `K` (anchor
    `none`, on a folded spine of a named binding of the current frame) is *selected*, i.e. has its
    initial lifetime or view in `H` or a landing subject of `H` in its content `w`, while the BC
    typing of `K`'s field crosses, at `C` or at a borrow above it on `P`, a mutable borrow related to
    the declared field type only by Subtype-MutableBorrow-Dead-Right
    (`BC.SubtypeTF.DeadRightAlong` at `toBCS P ++ [deref]`). Every such instance is what
    `Env.FoldDeadRightStep.of_deadRightAlong` rewrites into a dead borrow (`deadRight_step_m59D`),
    so the pass reaches a state where the clause holds (`fold_pass_aux`, `deadRight_pass_m59D`).
    Paths through conditional values or loans are not covered (no existence lemma there,
    `reports/bc3-wD-m59.md` checkpoint 1 (a)), nor are Dead-Right comparisons of a nested fold's
    type arguments. Round m60 (`reports/bc3-wD-m60.md`, crates NS and TA) shows both gaps are
    reachable and leave a hidden loan unlanded after the hide. -/
def Env.DeadRightDone_m59D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (H : Lifetime → Prop) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (P : PathElems)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
    (T_d : BC.TypeDecl) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
    i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
    root.FoldedSpineAlong Q → Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) →
    vs[k].StructAlong P → Read vs[k] P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    D.HasTypeDecl T T_d →
    (H α₀ ∨ (∃ b, α = some b ∧ H b) ∨ ∃ X a, w.LandSubjectAt X a ∧ H a) →
    ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P ++ [.deref])

/-- Proof-only (round m25): **a type read under conditional types**: the outermost conditional
    types `ws` (symbol, side, other branch) wrapped around `τ` (the own-view walk at the plain
    unfold, `Reorg/UnfoldOwnView.lean`: a conditional value's view is a conditional type whose
    branch is its content's view). -/
def BC.Ty.iteWrap_m25 : List (SymbolicId × Bool × BC.Ty) → BC.Ty → BC.Ty
  | [], τ => τ
  | (s, b, o) :: ws, τ =>
      if b then .ifThenElse s (BC.Ty.iteWrap_m25 ws τ) o
      else .ifThenElse s o (BC.Ty.iteWrap_m25 ws τ)

/-- Proof-only (round m25): a loan node (a mutable, virtual, fake, shared, reserved or cyclic
    reserved loan, of any visibility). -/
def Value.LoanNode_m25 : Value → Prop
  | .mutLoan .. => True
  | .cyclicMutLoan .. => True
  | .virtualMutLoan .. => True
  | .fakeMutLoan .. => True
  | .shrLoan .. => True
  | .resLoan .. => True
  | .cyclicResLoan .. => True
  | _ => False

/-- Proof-only (round m27): a wrapper of the own-view type. -/
inductive OwnWrap_m27
  | ite (s : SymbolicId) (b : Bool) (o : BC.Ty)
  | shrL (α : Option BC.LftVar)
  | mutL (α : Option BC.LftVar)

/-- The type `τ` under the wrappers `ls` (outermost first). -/
def OwnWrap_m27.apply : List OwnWrap_m27 → BC.Ty → BC.Ty
  | [], τ => τ
  | .ite s b o :: ls, τ =>
      if b then .ifThenElse s (OwnWrap_m27.apply ls τ) o
      else .ifThenElse s o (OwnWrap_m27.apply ls τ)
  | .shrL α :: ls, τ => .shrLoan α (OwnWrap_m27.apply ls τ)
  | .mutL α :: ls, τ => .mutLoan α (OwnWrap_m27.apply ls τ)

/-- Proof-only (round m27): a hard loan node: a mutable, cyclic mutable, virtual, reserved or
    cyclic reserved loan (a loan node other than a shared or fake mutable loan). -/
def Value.HardNode_m27 : Value → Prop
  | .mutLoan .. => True
  | .cyclicMutLoan .. => True
  | .virtualMutLoan .. => True
  | .resLoan .. => True
  | .cyclicResLoan .. => True
  | _ => False

/-- Proof-only (round m27): `n` is reached from `w` through shared loans, fake mutable loans and
    conditional values. -/
inductive Value.ChainTo_m27 : Value → Value → Prop
  | refl (w : Value) : Value.ChainTo_m27 w w
  | shr {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {m n : Value} :
      Value.ChainTo_m27 m n → Value.ChainTo_m27 (.shrLoan vis ℓ α m) n
  | fake {α : Option Lifetime} {m n : Value} :
      Value.ChainTo_m27 m n → Value.ChainTo_m27 (.fakeMutLoan α m) n
  | ite {s : SymbolicId} {b : Bool} {c : Value} {t0 t : BC.Ty} {n : Value} :
      Value.ChainTo_m27 c n → Value.ChainTo_m27 (.ifThenElse s b c t0 t) n

/-- Proof-only (round m16): **the open obligations of the invariant kits** (`hp3`, `hpl`, `hks`),
    each constructor a residue with its verdict in its docstring, all discharged by the single
    `Env.SimKitOpen.residue_TODO`. `bridge` is the former body of `simKitsTODO` (the generic bridge,
    below); the other constructors are precise transports a group of producers owes. -/
inductive Env.SimKitOpen : Prop → Prop where
  /-- The generic bridge `Env.CoreSimInvariant.simKitsTODO` (verdict there). -/
  | bridge {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value} {Ω : Env}
      (h : Env.CoreSimInvariant D Δ Γ held Ω) :
      Env.SimKitOpen (Env.SimKitP3 D Γ held Ω ∧ Env.SimKitPL D Γ held Ω ∧
        Env.SimKitKS D Δ Γ held Ω)
  /-- **Landing and promise landing across a retargeting by LLBCα subtyping** (round m16): every
      binding of `Ω'` is the binding of `Ω` at the same position or its `Subtype` retarget (at the
      index `∅`, any threaded loan set), the frame shape, the hidden lifetimes and the anchors are
      kept. Owed: `loans_landed` and `promise_landed` of `Ω'` from those of `Ω`. Producers: the
      root and named retargets (`DirectRefine.physical_preserves`, `Call.widen_named_root_resolved`,
      `EnvWrite.retarget_preservesOn`, `Env.SimInvariant.subtypeNamed_*`,
      `RetargetedBindings.simInvariant`). Verdict: UNKNOWN (TRUE-argued on reachable states). A
      leaf rule may create a landing subject: Subtype-VirtualMutableLoan-Right wraps a node in
      `VML(ρ, …)`, landed when `ρ` is hidden only if a fold enclosing it hides `ρ` (the
      WRAP-V-F scope, `Env.FoldPassOpen.vmlScope`). It may also move a borrow's content or a
      typing anchor (the ARL / reserved-loan rules), and the promise of a crossed borrow then
      changes. The structural rules keep the node positions and heads, so the landing walks carry
      over. A retarget at a named binding keeps its BC view free of hidden lifetimes (`hidden_wf`),
      which rules out a hidden `ρ` outside folds. Round m98I (LL-HS/EC): restated on the stored
      clauses `Env.LoansLandedOuter` / `Env.PromiseLandedOuter` (the frames below the current one;
      the current-frame clauses are derived, so a retarget of the current frame owes nothing here and
      the row is the same per-binding argument restricted to the outer frames). Verdict unchanged:
      UNKNOWN (TRUE-argued on reachable states). -/
  | subtypeRetarget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
      (hrel : ∀ j : Nat, Ω'.bindings[j]? = Ω.bindings[j]? ∨
        ∃ (b : Binder) (v v' : Value) (Λ : Finset LoanId), Ω.bindings[j]? = some (b, v) ∧
          Ω'.bindings[j]? = some (b, v') ∧ Subtype D Δ (Env.hctx Γ Ω) ∅ Λ v v')
      (hlen : Ω'.bindings.length = Ω.bindings.length)
      (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
      (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
      (hll : Env.LoansLandedOuter D Γ Ω) (hpl : Env.PromiseLandedOuter D Γ Ω) :
      Env.SimKitOpen (Env.LoansLandedOuter D Γ Ω' ∧ Env.PromiseLandedOuter D Γ Ω')
  /-- **The kill-step kit across a retargeting by LLBCα subtyping** (round m16; the bindings as in
      `subtypeRetarget`): `outer_prot_kill_forms` (F-OUT2) and `fks_view_kill_prot` (P2-K) of `Ω'`
      from those of `Ω`. Owed only at the retargeted bindings of the outer frames (a current-frame
      retarget keeps them, `Env.SimKitKS.of_outerSame`). Producers: the outer-frame retargets
      (`Env.RetargetFacts.simInvariantKept`'s outer branch, `Env.SimInvariant.subtypeNamed_resOnO`'s
      outer finisher, `RetargetedBindings.simInvariant`, `RetargetedBindings.simInvariant_of_sim_resOnO`).
      Verdict: UNKNOWN, the class of G-1 (`Env.FoldPassOpen.passCrossed`): the kill-step of a
      crossed outer borrow whose content the retarget changes asks `HasType` of the new content in
      the killed context, which the subtyping relates to the old content only up to the forgotten
      and retyped nodes. -/
  | subtypeRetargetKS {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
      (hrel : ∀ j : Nat, Ω'.bindings[j]? = Ω.bindings[j]? ∨
        ∃ (b : Binder) (v v' : Value) (Λ : Finset LoanId), Ω.bindings[j]? = some (b, v) ∧
          Ω'.bindings[j]? = some (b, v') ∧ Subtype D Δ (Env.hctx Γ Ω) ∅ Λ v v')
      (hlen : Ω'.bindings.length = Ω.bindings.length)
      (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
      (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
      (hks : Env.SimKitKS D Δ Γ [] Ω) :
      Env.SimKitOpen (Env.SimKitKS D Δ Γ [] Ω')
  /-- **The own-view exposure of a borrow below a hard loan node** (round m26, narrowed round
      m27; what remains of the round-m25 residue `ownViewExposed`, now `Value.ownViewExposed_m26`
      by the own-view walk through chains `Value.ownViewGenC_m27`): the own-view landing walk of a
      field of the unfolded value, at a node `w`, is read at the view of a hard loan node `n` (a
      mutable, cyclic mutable, virtual, reserved or cyclic reserved loan) reached from `w` through
      shared loans, fake mutable loans and conditional values (`Value.ChainTo_m27`, at `C`), under
      the wrappers `ls` left behind, and reaches `⊥`; a mutable borrow lies strictly below `n`.
      Owed: the borrow is off the folded spine, deep below `⊥`, or in activated content (so not
      exposed). Shared and fake loans are walked through (round m27), and a mutable or cyclic
      mutable loan is a leaf, so only virtual, reserved and cyclic reserved loans remain. Verdict:
      UNKNOWN (R-RES: such a loan's content is walked at its future type, or not at all, while its
      own view is the current type; `reports/bc3-w1-m27.md` §3). -/
  | ownViewExposedLoan {D : BC.DeclCtx} {w n : Value} {τ : BC.Ty} {S S₂ C Y : PathElems}
      {A : BC.Ty} {ls : List OwnWrap_m27} {e : PathElem} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {c : Value}
      (hwalk : Value.StructAtD D true w τ S (.bot A)) (hτ : τ = OwnWrap_m27.apply ls n.toBC)
      (hch : w.ChainTo_m27 n) (hn : n.HardNode_m27) (hC : Read w C n)
      (hP : S ++ S₂ = C ++ e :: Y) (hrd : Read n (e :: Y) (.mutBorrow ℓ α₀ α τ_p_0 τ_p c)) :
      Env.SimKitOpen (¬ w.FoldedSpineAlong (S ++ S₂) ∨ w.BelowBotD D (S ++ S₂) ∨
        w.InArlArbContent (S ++ S₂))
  /-- **`fks_view_hid` (F‴ₕ, `Env.FksViewHidUnprot_m112D`) at its producers** (round m114D;
      before, this row supplied `fks_view_all` = `Env.FksViewAll`, which is FALSE at reachable
      states — crates PIN, VF2, MP; that conjunct is gone). Every `sim_inv` producer that does not
      yet supply the conjunct gets it from here. The subjects of F‴ₕ are FKS's first-conjunct
      subjects (hidden `α₀`, not protected, off the folds hiding its chain, not visible) with a
      view `a ≠ α₀`; a step creates one only where an initial lifetime **loses its protection**,
      where a borrow **leaves the folds hiding its chain**, or where a borrow **becomes live**
      with such an `α₀`. The four named producers:
      (i) **hide with protection lost** (Fold / Forget-MB in the current frame, the site of
      `fold_hide_frozenKillSteps_new`, consumer C4): TRUE-argued from the hide's `Env.Endable` at
      the header (structural cover ⟹ live form ⟹ the kill-step at any view); inhabited (crate HVP
      of `reports/bc3-wB-m103.md`);
      (ii) **End exit with protection lost** (the TC-K exit, `ReorgEnd.frozenKillSteps`): TRUE-argued
      from `Endable(Γ.kill Α)` in the borrow's own frame (`reports/bc3-wD-m112.md` §5);
      (iii) **Unfold fold seal** (a borrow inside a fold hiding a chain element leaves the IFHC
      exemption when the fold is opened): TRUE-argued from the fold seal
      (`Env.foldSeal_killForm_read_m19`, read at the view);
      (iv) **ReservedBorrow-Activate** (a reserved borrow with a hidden unprotected `β₀` becomes a
      live mutable borrow): **inhabitation unknown** (no crate; `reports/bc3-wD-m112.md` cp. 6, the
      reserved companion), TRUE-argued from Endable-ReservedBorrow if inhabited; kept here as the
      named open producer `activate`, not as a conjunct.
      The other `sim_inv` producers move the conjunct (no new subject): call entry and return by
      `Env.FksViewHidUnprot_m112D.restore_m112D` (a context order not enlarging `prot`), `popFrame`,
      the current-frame writes, pushes, substitutions and expansions by the transports of round
      m114D; where a producer still defaults to this row it is listed in `reports/bc3-wD-m114.md`.
      Verdict: TRUE-argued on the reachable states (producers (i)–(iii) TRUE-argued, (iv)
      UNKNOWN inhabitation); as an implication from the core invariant alone FALSE-as-stated, like
      `bridge` (the row is the default source, not a lemma). -/
  | fksVA {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value} {Ω : Env}
      (h : Env.CoreSimInvariant D Δ Γ held Ω) :
      Env.SimKitOpen (Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList held Ω))
  /-- **The own-view walk at a hard loan node, the subject the node itself (U2)** (round m25,
      restated round m27; the own-view lemma OV at the plain unfold, `Value.ownView_m25`,
      `reports/bc3-inv-rvar.md` §3, `reports/bc3-w1-m24.md` §2): the landing walk at the own view
      of a field of the unfolded value, at a node `w`, is read at the view of a hard loan node `n`
      reached from `w` through shared loans, fake mutable loans and conditional values (at `C`),
      under the wrappers `ls`, and reaches `⊥` by type-level steps; the landing subject is `n`
      itself. Owed: it is landed. Verdict: UNKNOWN (claim U2: no hard loan is declared at a `⊥`
      content; `LandedAt` at the node's own position holds only vacuously, so the residue asks
      that the configuration not arise). -/
  | ownViewU2 {D : BC.DeclCtx} {E : Env} {w n : Value} {τ : BC.Ty} {S S₂ C : PathElems}
      {A : BC.Ty} {ls : List OwnWrap_m27} {a : Lifetime}
      (hwalk : Value.StructAtD D true w τ S (.bot A)) (hτ : τ = OwnWrap_m27.apply ls n.toBC)
      (hch : w.ChainTo_m27 n) (hn : n.HardNode_m27) (hC : Read w C n) (hP : S ++ S₂ = C)
      (hsub : n.LandSubjectAt [] a) :
      Env.SimKitOpen (w.LandedAt D E (S ++ S₂) a)
  /-- **The own-view walk at a hard loan node, the subject strictly below it (R-RES)** (round
      m25, narrowed round m27, `Value.ownView_m25`): as `ownViewU2`, with the landing subject
      strictly below the hard loan node `n` (so `n` is a virtual, reserved or cyclic reserved loan:
      mutable loans are leaves). Owed: the subject is landed. Shared and fake loans, the TRUE-argued
      part of the round-m25 residue, are now walked through (`Value.ownViewGenC_m27`). Verdict:
      UNKNOWN (R-RES of `reports/bc3-inv-rvar.md` §3: the content of a reserved or virtual loan
      is walked at its future type `τ_f`, or not at all, while its own view is its current type;
      basis in `reports/bc3-w1-m27.md` §3). -/
  | ownViewRRes {D : BC.DeclCtx} {E : Env} {w n : Value} {τ : BC.Ty} {S S₂ C Y : PathElems}
      {A : BC.Ty} {ls : List OwnWrap_m27} {e : PathElem} {a : Lifetime}
      (hwalk : Value.StructAtD D true w τ S (.bot A)) (hτ : τ = OwnWrap_m27.apply ls n.toBC)
      (hch : w.ChainTo_m27 n) (hn : n.HardNode_m27) (hC : Read w C n)
      (hP : S ++ S₂ = C ++ e :: Y) (hsub : n.LandSubjectAt (e :: Y) a) :
      Env.SimKitOpen (w.LandedAt D E (S ++ S₂) a)
  /-- **The hiding chain of a hidden subject at the plain unfold, per subject** (round m25 U3,
      restated round m27 as P-U3a, `reports/bc3-w1-m26.md` §2; producer
      `Env.unfoldBindingLanded_m25` via `Value.LandedAt.unfold_m25`): the folded value
      `K = adt(T, false, αs, τs, υs, γ⃗, ∅)` at the unfolded path `Q` of binding `i` is unfolded
      (`root'`); a landing subject of `a` at `X` in `K`, on the folded spine of `root` through
      `Q ++ X`, with `a` still hidden after the unfold, `a ∉ γ⃗`, and a chain element
      `η ∈ γ⃗ ∩ chain_Ω(a)` (so the source may have landed it only by `K`'s own hiding chain, which
      the unfold removes). Owed: it is landed in the unfolded value. Verdict: TRUE-argued (on
      reachable states): `η ∈ chain_Ω(a)` with `η ∈ γ⃗` arises only when `a` was hidden by a
      Reorg-Forget-MutableBorrow anchored at `η` before `K` was folded (the m26 self-referential
      pattern); at that forget step every subject of `a` got a witness not involving `K` (below
      the forgotten `⊥`, an inner typing anchor, activated content, or the anchored fold's own
      hiding), and those witnesses survive folding and unfolding `K`. Not derivable from `sim_inv`
      (`LandedAt` is a disjunction; the provenance conjunct P-U3b was not adopted). The former
      global statement (`η ∉ chain_Ω(a)` for every hidden `a`) was FALSE-leaning. -/
  | ownViewChain {D : BC.DeclCtx} {Ω : Env} {i : Nat} {b : BC.Binder} {root root' : Value}
      {Q X : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
      {τs : List BC.Ty} {υs : List Value} {γs : List Lifetime} {φ : Bool} {a η : Lifetime}
      (hget : Ω.bindings[i]? = some (b, root))
      (hr : Read root Q (.adt T n false (some (αs, θ₀)) τs υs γs none φ))
      (hw : Write root Q (.adt T n true none τs υs [] none false) root')
      (hsub : (Value.adt T n false (some (αs, θ₀)) τs υs γs none φ).LandSubjectAt X a)
      (hsp : root.FoldedSpineAlong (Q ++ X)) (ha : a ∈ (Ω.update i root').hidden)
      (haγ : a ∉ γs) (hη : η ∈ γs) (hch : η ∈ Env.chain Ω a) :
      Env.SimKitOpen ((Value.adt T n true none τs υs [] none false).LandedAt D Ω X a)
  /-- **The promise twin of `ownViewChain`** (round m27, P-U3a; producer
      `Env.unfoldBindingPromiseLanded_m25`): an exposed borrow of the unfolded binding `root'` at
      `S` (content `w`) whose subject of `a` at `X` lies inside or below `K` (`Q` a prefix of
      `S ++ deref :: X`), `a` still hidden, `a ∉ γ⃗`, `η ∈ γ⃗ ∩ chain_Ω(a)`, whose source promise
      landing was `K`'s own hiding chain. Owed: the subject is promise-landed. Verdict:
      TRUE-argued, as `ownViewChain` (the witness given when `a` was hidden survives). -/
  | ownViewChainPromise {D : BC.DeclCtx} {Ω : Env} {i : Nat} {b : BC.Binder} {root root' : Value}
      {Q S X Y : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
      {τs : List BC.Ty} {υs : List Value} {γs : List Lifetime} {φ : Bool} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {a η : Lifetime}
      (hget : Ω.bindings[i]? = some (b, root))
      (hr : Read root Q (.adt T n false (some (αs, θ₀)) τs υs γs none φ))
      (hw : Write root Q (.adt T n true none τs υs [] none false) root')
      (hrS : Read root' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hexp : root'.ExposedMB D S)
      (hsub : w.LandSubjectAt X a) (hQ : S ++ .deref :: X = Q ++ Y)
      (ha : a ∈ (Ω.update i root').hidden) (haγ : a ∉ γs) (hη : η ∈ γs)
      (hch : η ∈ Env.chain Ω a) :
      Env.SimKitOpen (Value.PromiseLanded D Ω root' S w τ_p X a)
  /-- **P3-X across the removal of a shared loan node, edge E1** (round m24, w1; the
      dead-hidden cleanup's P3 at exposed borrows, `Env.TrackedUncrossableX.dropDeadHidden_m24`):
      `x'` is `x` with the shared loan `SL(vis, ℓ, α, m)` inserted at `W` above the node `m`; a
      borrow exposed in `x` at `W ++ Y` (below `m`) is not deep below `⊥` in `x'` at
      `W ++ .loan :: Y`, when `m` is a conditional or a live reservation (the edge E1 of the
      shared-loan shift kit, `Value.BelowBotD.slBack_tuD`: the landing walk of `x'` may take a
      type-level conditional or reserved-loan step at the inserted node, which `m` itself does
      not allow). Off this edge it is proved (`Value.ExposedMB.slFwd_m24`). Verdict: UNKNOWN
      (TRUE-leaning: the walk's conditional step at the inserted node reaches `⊥` in both branches,
      one of which `m`'s own conditional step follows; not mechanized), the same edge as w3's
      `Env.P3DTransportOpen.slRemoveEdge` for P3D. -/
  | p3xSlEdge {D : BC.DeclCtx} {x x' m : Value} {W Y : PathElems} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime} (hr : Read x W m) (hw : Write x W (.shrLoan vis ℓ α m) x')
      (hE : ¬ (m.childAt .ifThenElse = none ∧ ¬ m.IsLiveRes))
      (hx : x.ExposedMB D (W ++ Y)) :
      Env.SimKitOpen (¬ x'.BelowBotD D (W ++ .loan :: Y))
  /-- **The realization pass before a call** (round m106I; design `reports/bc3-wD-m65.md`, REAL;
      round m90I's "Call entry" route). Used only at a `call` / `callPtr` statement, as the leading
      reorganization of `statement_sim` and of the source-level statement step (callee bodies):
      at a call the caller's current frame becomes an outer frame of the callee, so the call
      entry (`Call.callee_entry`, `Env.CallerLandedCarry.entry_m21w3`) needs the caller's **old**
      landing clauses, which `sim_inv` (LL-HS/EC) does not store. Owed: from `sim_inv` with no held
      value, a `Reorg` in the same context to a state `Ω'` with `sim_inv`, today's (pre-m90I)
      `Env.LoansLanded` and `Env.PromiseLandedInv` (current frame included), the same BC view
      (`Ω'.toBC = Ω.toBC`: the BC side does not move), the same hidden lifetimes, anchor pairs and
      frames below the current one, and the var payloads frozen in any base context in which
      those of `Ω` are. Verdict: **UNKNOWN (TRUE-argued; not false as stated)**. Kernel-checked
      reductions (`Environment/CallRealizeRow106.lean`, `Environment/HidingShapesDesign117.lean`,
      `Environment/HidingShapesActLift121.lean`) from the successive passes; the newest, with the
      shortest hypothesis list, is round m121D's: `Env.callRealize_m121D`
      (`Env.SimInvariant.callRealize_of_m121D_m121D`). **Its remaining open hypotheses, exactly**,
      with verdicts:
      * `Value.ActLiftContentKept_m121D` (value-level, state-independent): the content lift of
        ACT-LIFT can be chosen keeping the unreserved loans, the fold anchors, `openMbCount` and
        `rlTrueCount` not raised, every live mutable borrow / variable node of the relaxed content
        one of the content's (same header, content typings at `∅` transported, folds hiding a
        chain kept), and the LLBCα forgettability at `∅` from the BC one — TRUE-argued (the
        structural content construction VGE of round m117C; the generic backward transport does
        not control the counts, which are not monotone under LLBCα subtyping:
        `Tests/M121DCountScratch.lean`);
      * `Env.FoldOpenNA_m121D.hideNt` (`Env.HideNtUnc_m116C`): a nested folded structure on a
        descent state, uncovered by the derivation's index, with no covered visible loan in a
        field and a covered reader in a stored type or a nested fold of a field — TRUE-argued
        (UNFOLD-ERASE, round m117C); the covering and reader-free cases are proved;
      * `Env.FoldOpenNA_m121D.botStruct` (`Env.BotStructUnc_m116C`, both kinds): the same at a
        `⊥`-mode state — TRUE-argued (same); the covering and reader-free cases are proved.
      The two `Env.FoldOpenNA_m121D` parts are asked at the EC states of the run related to the
      start (`Env.RealRel_m68D`).
      No longer owed: `act` (`Env.ActRes_m116C`, both kinds) — closed by ACT-LIFT in round m121D
      (`Env.actRes_of_contentKept_m121D`, from the value-level hypothesis above); the two pure-BC
      replay hypotheses `BC.ForgetReplayStruct_m101C` and
      `BC.CoreReplayWF_m91D` — theorems since round m117C (`BC.forgetReplayStruct_m117C`,
      `BC.coreReplayWF_m117C`, guided erasure), wired into the pass in round m121D;
      `hkeep` (`Env.RealStepKeeps_m76D`) — a theorem since round m119D
      (`Env.realStepKeeps_m76D_m119D`: with the EC field F‴ₕ, every step class keeps the EC
      `sim_inv` with no residue; the rewrite classes carry the rider `Value.MbFoldBack_m119D`,
      relaxed to `Value.MbFoldBackLe_m121D` for `rewriteAt`); the side invariant `I`; `hvar` — a theorem since round m119D (every step keeps the variable
      nodes, `Env.RealStepClass_m75D.varBack_m119D`; `Env.VarBack_m119D.frozen`); round m102D's
      `botIdx` (FALSE as stated) and `contentFold`; round m91D's index hypotheses of `hideNt`
      (`Env.StoredUnc_m91D`, `Env.FoldTyUnc_m91D`: FALSE as stated). -/
  | callRealize_m106I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
      (h : Env.SimInvariant D Δ Γ [] Ω) :
      Env.SimKitOpen (∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
        Env.LoansLanded D Γ Ω' ∧ Env.PromiseLandedInv D Γ Ω' ∧
        Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
        Ω'.outFrames = Ω.outFrames ∧
        ∀ Γ₀ : LftCtx,
          (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
          ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)

/-- **The invariant-kit residues** (`Env.SimKitOpen`; verdicts in the constructors' docstrings). -/
theorem Env.SimKitOpen.residue_TODO {p : Prop} (h : Env.SimKitOpen p) : p := by
  -- TODO(selfref): the constructors of `Env.SimKitOpen`, verdicts in the docstrings.
  sorry

/-- **The realization pass before a call** (row `Env.SimKitOpen.callRealize_m106I`, UNKNOWN /
    TRUE-argued; reduced to `Env.callRealize_m121D` by
    `Env.SimInvariant.callRealize_of_m121D_m121D`: open are only the value-level
    `Value.ActLiftContentKept_m121D` and `Env.FoldOpenNA_m121D` — `hideNt`, `botStruct` —, see
    the row's docstring). -/
theorem Env.SimInvariant.callRealize_m106I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (h : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Env.LoansLanded D Γ Ω' ∧ Env.PromiseLandedInv D Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      Ω'.outFrames = Ω.outFrames ∧
      ∀ Γ₀ : LftCtx,
        (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀ :=
  Env.SimKitOpen.residue_TODO (.callRealize_m106I h)

/-- TODO(selfref): **the single temporary bridge for the P3D, promise and kill-step fields**
    (design R27.36 §4 R1(b), the landing order: fields first, producers next; round 50 merges the
    former `p3FieldsTODO` and `killStepFieldsTODO` bridges into this single bridge and adds the K11″
    promise fields). Every `sim_inv` producer that does not yet pass `hp3`, `hpl` or `hks` to its
    builder gets the fields from here, through the projections `Env.CoreSimInvariant.p3FieldsTODO`,
    `…promiseFieldsTODO` and `…killStepFieldsTODO`. Owed, per producer:
    * **landing** (`hp3`): the preservation of `Env.LoansLanded` (with the Z0 hiding-chain disjunct
      of `Value.LandedAt`, R27.37 §2.4, and the soft subjects of F-QF1) and of
      `Env.HeldLoansLanded` (`reports/bc3-inv-held.md` §A, with `reports/bc3-atk-held.md`; vacuous
      at `held = []`); TRUE-argued on the reachable states (R27.36 §3.1; crates InvFH8, AtkR37Hrf);
    * **promise** (`hpl`; K11″, `reports/bc3-design-k11.md` §K″2 and the §K″3 producer table, with
      `reports/bc3-atk-k11c.md`): `Env.PromiseLandedInv` (TCP-S, CK11-4 (b): TRUE on the crates
      InvK11, InvK11N, DesK11R; TRUE-argued modulo R-K11-LIVEHDR / -NOFORGET / -PEND, §3.2) and
      its held twin `Env.HeldPromiseLanded`;
    * **kill steps** (`hks`): F-OUT2 (R27.37 §5 source table) — Eval-Call vacuous (`prot ⊆ frz`
      after `freeze`), Reorg-Unfold rename (FKS clause 1's kill half before the rename), Forget-MB
      (FKS clause 2 at the view, then `LftLe α α₀`), give-back arrivals (`Env.killAtView_of_write`,
      not E2: atk-r2737 Y12), a give-back landing into the content of a member
      (`Env.KillFormsAt.write_giveBack`), the call carry `KillCarry.prot` at Return; P2-K
      (`reports/bc3-inv-p2.md` §2) — Eval-Call vacuous, Fold / Forget-MB vacuous, Unfold vacuous
      for new members, the End-phase O1 twins with the phase-start gate, landings by
      `Env.killAtView_of_write`, Return from the call carry (A1); TRUE-argued (atk-r2737
      "TRUE-expected"; atk-p2 "TRUE-leaning", crates AtkP2, AtkP2F, AtkP2R, AtkP2C).
    Verdict: as an implication from the core invariant alone FALSE-as-stated (an environment may
    satisfy `Env.CoreSimInvariant` with an unlanded hidden loan); its uses are TRUE-argued on the
    reachable states each producer reaches. Removed (−1) when the last producer supplies all three
    kits (grep `p3FieldsTODO`, `promiseFieldsTODO`, `killStepFieldsTODO`). -/
theorem Env.CoreSimInvariant.simKitsTODO {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.CoreSimInvariant D Δ Γ held Ω) :
    Env.SimKitP3 D Γ held Ω ∧ Env.SimKitPL D Γ held Ω ∧ Env.SimKitKS D Δ Γ held Ω :=
  Env.SimKitOpen.residue_TODO (.bridge h)

/-- The landing kit from the single bridge `Env.CoreSimInvariant.simKitsTODO`. -/
theorem Env.CoreSimInvariant.p3FieldsTODO {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.CoreSimInvariant D Δ Γ held Ω) :
    Env.SimKitP3 D Γ held Ω :=
  h.simKitsTODO.1

/-- The promise kit from the single bridge `Env.CoreSimInvariant.simKitsTODO`. -/
theorem Env.CoreSimInvariant.promiseFieldsTODO {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.CoreSimInvariant D Δ Γ held Ω) :
    Env.SimKitPL D Γ held Ω :=
  h.simKitsTODO.2.1

/-- The kill-step kit from the single bridge `Env.CoreSimInvariant.simKitsTODO`. -/
theorem Env.CoreSimInvariant.killStepFieldsTODO {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.CoreSimInvariant D Δ Γ held Ω) :
    Env.SimKitKS D Δ Γ held Ω :=
  h.simKitsTODO.2.2

/-- `fks_view_hid` (F‴ₕ) from the labelled residue `Env.SimKitOpen.fksVA` (the default of the
    builders' argument `hfva` until each producer supplies it; round m114D, formerly
    `Env.CoreSimInvariant.fksViewAllTODO` for `fks_view_all`). -/
theorem Env.CoreSimInvariant.fksViewHidUnprotTODO {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.CoreSimInvariant D Δ Γ held Ω) :
    Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList held Ω) :=
  Env.SimKitOpen.residue_TODO (.fksVA h)

/-- Proof-only (F6″ D6, `reports/bc3-design-f6b.md` §9.1, with C6 of `reports/bc3-atk-f6b.md`):
    `Env.SimInvariant` without `promise_landed`, `loans_landed`, the held landing fields and the
    two outer kill-step fields (`Env.SimKitP3`, `Env.SimKitPL`, `Env.SimKitKS`). The state of the
    landing realization pass. -/
structure Env.SimInvariantNoP3 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env) : Prop where
  core : Env.CoreSimInvariant D Δ Γ held Ω
  closedCycles : Env.ClosedCycles (Env.consAnonList held Ω)
  borrowDepAcyclic : (Env.consAnonList held Ω).BorrowDepAcyclic
  hiddenWf : Env.HiddenWf Γ (Env.consAnonList held Ω)
  hiddenPinned : Env.HiddenPinned Γ (Env.consAnonList held Ω)
  pinnedLinks : Env.PinnedLinks D Δ Γ (Env.consAnonList held Ω)
  frozenKillSteps : Env.FrozenKillStepsHeld D Δ Γ held.length (Env.consAnonList held Ω)
  outerRevealedCovered : Env.OuterRevealedCovered D Δ Γ (Env.consAnonList held Ω)
  anchorsContained : Env.AnchorsContained Γ (Env.consAnonList held Ω)
  varFrozen : Env.VarPayloadsFrozen Γ (Env.consAnonList held Ω)
  hiddenPinned2 : Env.HiddenPinned2W Γ (Env.consAnonList held Ω)
  anchorsAcyclic : Env.AnchorsAcyclicW (Env.consAnonList held Ω)
  frozenKillSteps2 : Env.FrozenKillSteps2W D Δ Γ held.length (Env.consAnonList held Ω)
  pmbAnchorsHidden : Env.PmbAnchorsHidden Γ (Env.consAnonList held Ω)
  phiFoldExists : Env.PhiFoldExists (Env.consAnonList held Ω)
  outerProtForms : Env.OuterProtForms D Δ Γ (Env.consAnonList held Ω)
  frozenKillStepsRef : Env.FrozenKillStepsHeldH D Δ Γ held.length (Env.consAnonList held Ω)
  hiddenWfHeld : Env.HeldHiddenWf held Ω

/-- The simulation invariant without its P3D and outer kill-step fields. -/
theorem Env.SimInvariant.toNoP3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω) : Env.SimInvariantNoP3 D Δ Γ held Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, h.hiddenPinned, h.pinnedLinks,
    h.frozenKillSteps, h.outerRevealedCovered, h.anchorsContained, h.varFrozen, h.hiddenPinned2,
    h.anchorsAcyclic, h.frozenKillSteps2, h.pmbAnchorsHidden, h.phiFoldExists, h.outerProtForms,
    h.frozenKillStepsRef, h.hiddenWfHeld⟩

/-- `Env.SimInvariantNoP3` with the P3D kit (`hp3`) and the outer kill-step kit (`hks`). -/
theorem Env.SimInvariantNoP3.toSim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariantNoP3 D Δ Γ held Ω)
    (hp3 : Env.SimKitP3 D Γ held Ω) (hks : Env.SimKitKS D Δ Γ held Ω)
    (hpl : Env.SimKitPL D Γ held Ω := Env.CoreSimInvariant.promiseFieldsTODO h.core)
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList held Ω) :=
      Env.CoreSimInvariant.fksViewHidUnprotTODO h.core) :
    Env.SimInvariant D Δ Γ held Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, h.hiddenPinned, h.pinnedLinks,
    h.frozenKillSteps, h.outerRevealedCovered, h.anchorsContained, h.varFrozen, h.hiddenPinned2,
    h.anchorsAcyclic, h.frozenKillSteps2, h.pmbAnchorsHidden, h.phiFoldExists, h.outerProtForms,
    h.frozenKillStepsRef, h.hiddenWfHeld, hpl.promiseLanded.toOuter, hp3.loansLanded.toOuter,
    hks.outerProtKillForms, hks.fksViewKillProt, ⟨⟩, ⟨⟩,
    hfva⟩

/-- `Env.SimInvariantNoP3.toSim` with the stored landing clauses supplied (round m98I): the clauses
    of the frames below the current one (`hlo`, `hplo`) instead of the old landing kits. -/
theorem Env.SimInvariantNoP3.toSimO_m98I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariantNoP3 D Δ Γ held Ω)
    (hlo : Env.LoansLandedOuter D Γ (Env.consAnonList held Ω))
    (hplo : Env.PromiseLandedOuter D Γ (Env.consAnonList held Ω))
    (hks : Env.SimKitKS D Δ Γ held Ω)
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList held Ω) :=
      Env.CoreSimInvariant.fksViewHidUnprotTODO h.core) :
    Env.SimInvariant D Δ Γ held Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, h.hiddenPinned, h.pinnedLinks,
    h.frozenKillSteps, h.outerRevealedCovered, h.anchorsContained, h.varFrozen, h.hiddenPinned2,
    h.anchorsAcyclic, h.frozenKillSteps2, h.pmbAnchorsHidden, h.phiFoldExists, h.outerProtForms,
    h.frozenKillStepsRef, h.hiddenWfHeld, hplo, hlo,
    hks.outerProtKillForms, hks.fksViewKillProt, ⟨⟩, ⟨⟩, hfva⟩

/-- `Env.SimInvariant` without the invariant kit (`Env.SimKitH`): the 13 fields its producers
    construct positionally. `Env.SimInvariant.Base.toSimH` adds the kit; `Env.SimInvariant.Base.toSimB`
    adds the conjuncts `Env.SimKitB` and the E2 family of a kit supplied by the producer. -/
structure Env.SimInvariant.Base (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env) : Prop where
  core : Env.CoreSimInvariant D Δ Γ held Ω
  closedCycles : Env.ClosedCycles (Env.consAnonList held Ω)
  borrowDepAcyclic : (Env.consAnonList held Ω).BorrowDepAcyclic
  hiddenWf : Env.HiddenWf Γ (Env.consAnonList held Ω)
  hiddenPinned : Env.HiddenPinned Γ (Env.consAnonList held Ω)
  pinnedLinks : Env.PinnedLinks D Δ Γ (Env.consAnonList held Ω)
  frozenKillSteps : Env.FrozenKillStepsHeld D Δ Γ held.length (Env.consAnonList held Ω)
  outerRevealedCovered : Env.OuterRevealedCovered D Δ Γ (Env.consAnonList held Ω)
  anchorsContained : Env.AnchorsContained Γ (Env.consAnonList held Ω)
  varFrozen : Env.VarPayloadsFrozen Γ (Env.consAnonList held Ω)
  hiddenPinned2 : Env.HiddenPinned2W Γ (Env.consAnonList held Ω)
  anchorsAcyclic : Env.AnchorsAcyclicW (Env.consAnonList held Ω)
  frozenKillSteps2 : Env.FrozenKillSteps2W D Δ Γ held.length (Env.consAnonList held Ω)

/-- `Env.SimInvariant` from its fields without the kit, and the whole invariant kit `Env.SimKitH`
    (route (K), R27.26 §4): no header-relative kit and no bridge. -/
theorem Env.SimInvariant.Base.toSimH {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant.Base D Δ Γ held Ω)
    (hkh : Env.SimKitH D Δ Γ held Ω)
    (hhh : Env.HeldHiddenWf held Ω := by exact BorrowCheck.LLBCA.Env.HeldHiddenWf.nil _)
    (hhl : Env.HeldLoansLanded D held Ω :=
      (Env.CoreSimInvariant.p3FieldsTODO h.core).heldLoansLanded)
    (hp3 : Env.SimKitP3 D Γ held Ω :=
      ⟨(Env.CoreSimInvariant.p3FieldsTODO h.core).loansLanded, hhl⟩)
    (hpl : Env.SimKitPL D Γ held Ω := Env.CoreSimInvariant.promiseFieldsTODO h.core)
    (hks : Env.SimKitKS D Δ Γ held Ω := Env.CoreSimInvariant.killStepFieldsTODO h.core)
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList held Ω) :=
      Env.CoreSimInvariant.fksViewHidUnprotTODO h.core) :
    Env.SimInvariant D Δ Γ held Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, h.hiddenPinned, h.pinnedLinks,
    h.frozenKillSteps, h.outerRevealedCovered, h.anchorsContained, h.varFrozen, h.hiddenPinned2,
    h.anchorsAcyclic, h.frozenKillSteps2, hkh.pmbAnchorsHidden, hkh.phiFoldExists,
    hkh.outerProtForms, h.frozenKillSteps2.toH, hhh, hpl.promiseLanded.toOuter, hp3.loansLanded.toOuter,
    hks.outerProtKillForms, hks.fksViewKillProt, ⟨⟩, ⟨⟩,
    hfva⟩

/-- `var_frozen` only reads the frozen lifetimes of the context. -/
theorem Env.VarPayloadsFrozen.mono {Γ Γ' : LftCtx} {Ω : Env} (h : Env.VarPayloadsFrozen Γ Ω)
    (hΓ : Γ.frozen ⊆ Γ'.frozen) : Env.VarPayloadsFrozen Γ' Ω :=
  fun b hb _ _ _ hr => Value.Frozen.mono hΓ (h b hb hr)

/-- `var_frozen` only reads the bindings. -/
theorem Env.VarPayloadsFrozen.of_bindings {Γ : LftCtx} {Ω Ω' : Env} (h : Env.VarPayloadsFrozen Γ Ω)
    (hb : Ω'.bindings = Ω.bindings) : Env.VarPayloadsFrozen Γ Ω' :=
  fun b hm => h b (hb ▸ hm)

/-- **Constructor of `Env.SimInvariant` without `var_frozen`**, which each producer supplies by its
    preservation (`Env.SimInvariant.PreFlip.toSimB`, `…toSimH`). -/
structure Env.SimInvariant.PreFlip (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env) : Prop where
  core : Env.CoreSimInvariant D Δ Γ held Ω
  closedCycles : Env.ClosedCycles (Env.consAnonList held Ω)
  borrowDepAcyclic : (Env.consAnonList held Ω).BorrowDepAcyclic
  hiddenWf : Env.HiddenWf Γ (Env.consAnonList held Ω)
  hiddenPinned : Env.HiddenPinned Γ (Env.consAnonList held Ω)
  pinnedLinks : Env.PinnedLinks D Δ Γ (Env.consAnonList held Ω)
  frozenKillSteps : Env.FrozenKillStepsHeld D Δ Γ held.length (Env.consAnonList held Ω)
  outerRevealedCovered : Env.OuterRevealedCovered D Δ Γ (Env.consAnonList held Ω)
  anchorsContained : Env.AnchorsContained Γ (Env.consAnonList held Ω)
  hiddenPinned2 : Env.HiddenPinned2W Γ (Env.consAnonList held Ω)
  anchorsAcyclic : Env.AnchorsAcyclicW (Env.consAnonList held Ω)
  frozenKillSteps2 : Env.FrozenKillSteps2W D Δ Γ held.length (Env.consAnonList held Ω)

/-- `outer_revealed_covered` only reads the named bindings of the outer frames: it survives a step
    that keeps them, does not unfreeze nor unhide a lifetime, and weakens `Env.hctx Γ Ω`. -/
theorem Env.OuterRevealedCovered.of_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ω Ω' : Env} (h : Env.OuterRevealedCovered D Δ Γ Ω)
    (hout : ∀ p ∈ Ω'.outFrames.bindings, p ∈ Ω.outFrames.bindings)
    (hfrozen : Γ.frozen ⊆ Γ'.frozen) (hhid : ∀ a ∈ Ω.hidden, a ∈ Ω'.hidden ∨ a ∈ Γ'.frozen)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω')) :
    Env.OuterRevealedCovered D Δ Γ' Ω' := by
  intro x root Q₀ e R y c u hmem hvis hy hyc hc hu hfree hmb ⟨a, ha, hfz, hh⟩
  obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ := h x root Q₀ e R y c u (hout _ hmem) hvis hy hyc hc
    hu hfree hmb ⟨a, ha, fun hfz' => hfz (hfrozen hfz'), fun hh' => by
      rcases hhid a hh' with h' | h'
      · exact hh h'
      · exact hfz h'⟩
  exact ⟨R₁, R₂, w, hR, hw, Α, inside, hf.mono hle⟩

/-- `Env.OuterRevealedCovered.of_outFrames` in the same context, with the same hidden
    lifetimes and the same `Env.hctx`. -/
theorem Env.OuterRevealedCovered.of_outFrames_hctx {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : Env.OuterRevealedCovered D Δ Γ Ω)
    (hout : ∀ p ∈ Ω'.outFrames.bindings, p ∈ Ω.outFrames.bindings)
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) :
    Env.OuterRevealedCovered D Δ Γ Ω' :=
  h.of_outFrames hout subset_rfl (fun a ha => .inl ((hhid a).mpr ha))
    (by rw [hW]; exact BC.Ctx.Le.refl _)

/-- `Env.OuterRevealedCovered.of_outFrames_hctx` with held values. -/
theorem Env.OuterRevealedCovered.consAnonList {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held held' : List Value} {Ω Ω' : Env}
    (h : Env.OuterRevealedCovered D Δ Γ (Env.consAnonList held Ω))
    (hout : ∀ p ∈ Ω'.outFrames.bindings, p ∈ Ω.outFrames.bindings)
    (hhid : ∀ a, a ∈ (Env.consAnonList held' Ω').hidden ↔ a ∈ (Env.consAnonList held Ω).hidden)
    (hW : Env.hctx Γ (Env.consAnonList held' Ω') = Env.hctx Γ (Env.consAnonList held Ω)) :
    Env.OuterRevealedCovered D Δ Γ (Env.consAnonList held' Ω') :=
  h.of_outFrames_hctx (fun q hq => by
    rw [Env.outFrames_consAnonList] at hq ⊢
    exact hout q hq) hhid hW

/-- A read inside a binding is an environment read. -/
theorem Env.envRead_of_mem_bindings {Ω : Env} {b : Binder} {root v : Value} {P : PathElems}
    (hmem : (b, root) ∈ Ω.bindings) (hr : Read root P v) : ∃ i, EnvRead Ω ⟨i, P⟩ v := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  exact ⟨i, .base (by simp [Env.lookup, hi]) hr⟩

/-- The covering read of `outer_revealed_covered` is an environment read. -/
theorem Env.OuterRevealedCovered.envRead {Ω : Env} {x : String} {root y c w : Value}
    {Q₀ R₁ : PathElems} {e : PathElem}
    (hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings) (hy : Read root Q₀ y)
    (hyc : y.childAt e = some c) (hw : Read c R₁ w) :
    ∃ i, EnvRead Ω ⟨i, Q₀ ++ e :: R₁⟩ w :=
  Env.envRead_of_mem_bindings (Env.mem_bindings_of_mem_outFrames hmem)
    (hy.append (Read.cons_iff.mpr ⟨c, hyc, hw⟩))

/-- `outer_revealed_covered` survives a write in the current frame that keeps the hidden
    lifetimes and `Env.hctx`. -/
theorem Env.OuterRevealedCovered.envWrite_of_lt_hctx {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {v : Value} (h : Env.OuterRevealedCovered D Δ Γ Ω)
    (hw : EnvWrite Ω π v Ω') (hlt : π.pos < Ω.curFrame.bindings.length)
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) :
    Env.OuterRevealedCovered D Δ Γ Ω' := by
  obtain ⟨-, -, rfl⟩ := hw
  exact h.of_outFrames_hctx (fun p hp => by
    rwa [Env.outFrames_bindings_update_of_lt _ _ _ hlt] at hp) hhid hW

/-- **A cyclic mutable borrow and its matching cyclic mutable loan always live
    in the same frame.**

    `Env.ClosedCycles` puts the loan *inside* its borrow, hence in the same
    *binding*, so this holds at the entry of `Reorg-EndLifetimes`
    (`Env.SimInvariant.toReorgInvariant`). The phase deliberately drops
    `Env.ClosedCycles` — breaking a cycle is what moves the loan out of its
    borrow — but every step that moves a value is an environment write, and
    `Env.CyclicPairsSameFrame.envWrite` shows that a write can never separate a
    pair: loan and borrow identifiers are unique, so the partner found on the
    untouched side of the written binding is *the* partner.

    Only the current-frame/outer-frames dichotomy is recorded, which is what
    the *outer frames are frozen* invariant needs
    (`doc/Proofs/llbca.typ`, § Environments): it is what lets
    `ReorgEnd-CyclicMutableBorrow` conclude that when the loan's place lies
    outside the current frame the borrow's retained value is frozen. -/
def Env.CyclicPairsSameFrame (Ω : Env) : Prop :=
  (∀ ⦃π_l π_b : Path⦄ {vis : Bool} {ℓ : LoanId} {Α_l Α_b : BC.LftSet}
    {α β : Option Lifetime} {τ_f τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {τs : List BC.Ty}
    {v_c : Value},
    EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_l α τ_f τs) →
    EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_b β τ_p_0 τ_p τ_c_0 τ_c v_c) →
    (π_l.pos < Ω.curFrame.bindings.length ↔
      π_b.pos < Ω.curFrame.bindings.length)) ∧
  (∀ ⦃π_l π_b : Path⦄ {vis : Bool} {ℓ : LoanId} {Α_l Α_b : BC.LftSet}
    {β_l₀ β_l β_b₀ : Lifetime} {β_b : Option Lifetime}
    {τ_f_l τ_f_b₀ τ_f_b τ_p : BC.Ty} {τ_s_l τ_s_b : List BC.Ty} {v_c : Value},
    EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_l β_l₀ β_l τ_f_l τ_s_l v_c) →
    EnvRead Ω π_b (.cyclicResBorrow ℓ Α_b β_b₀ β_b τ_f_b₀ τ_f_b τ_p τ_s_b) →
    (π_l.pos < Ω.curFrame.bindings.length ↔
      π_b.pos < Ω.curFrame.bindings.length))

/-- Actual cyclic reserved partners agree on whether their physical read paths
    enter a type-variable wrapper, independently of frame membership. -/
def Env.CyclicResPairsUnderVar (Ω : Env) : Prop :=
  ∀ {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {Α_l Α_b : BC.LftSet}
    {β₀ β_l : Lifetime} {β_b : Option Lifetime}
    {τ_f_l τ_f_b₀ τ_f_b τ_p : BC.Ty} {τ_s_l τ_s_b : List BC.Ty} {v_c : Value},
    EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_l β₀ β_l τ_f_l τ_s_l v_c) →
    EnvRead Ω π_b (.cyclicResBorrow ℓ Α_b β₀ β_b τ_f_b₀ τ_f_b τ_p τ_s_b) →
    (PathElem.var ∈ π_l.projs ↔ PathElem.var ∈ π_b.projs)

/-- **A step that leaves one side of the frame boundary untouched cannot
    separate a cyclic pair.**

    “Untouched side” is a predicate `S` on binding positions that respects the
    boundary and along which reads transfer both ways. Take the member of the
    pair that lies on that side: its read transfers back to the source
    environment, its partner *there* is on the same side by the incoming
    invariant, so that partner's read transfers forward — and UNICITY of cyclic
    mutable loans and borrows in the target environment identifies it with the
    partner we were given. -/
private theorem Env.cyclicPairsSameFrame_side {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {allowDead : Bool} {S : Nat → Prop}
    (h : Env.CyclicPairsSameFrame Ω)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hwf' : Env.WellFormed D Δ Γ Ω' allowDead)
    (hresp : ∀ {i j : Nat},
      (i < Ω.curFrame.bindings.length ↔
        j < Ω.curFrame.bindings.length) → (S i ↔ S j))
    (htransfer : ∀ {π : Path} {v : Value},
      S π.pos → (EnvRead Ω' π v ↔ EnvRead Ω π v))
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {Α_l Α_b : BC.LftSet}
    {α β : Option Lifetime} {τ_f τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {τs : List BC.Ty} {v_c : Value}
    (hloan' : EnvRead Ω' π_l (.cyclicMutLoan vis ℓ Α_l α τ_f τs))
    (hborrow' : EnvRead Ω' π_b (.cyclicMutBorrow ℓ Α_b β τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    (S π_l.pos → S π_b.pos) ∧ (S π_b.pos → S π_l.pos) := by
  constructor
  · intro hπ_l
    obtain ⟨π_b₀, β₀, τ_p₀_0, τ_p₀, τ_c₀_0, τ_c₀, v_c₀, hborrow₀, _⟩ :=
      hwf.cmlToCmbH ((htransfer hπ_l).mp hloan')
    have hπ_b₀ : S π_b₀.pos :=
      (hresp (h.1 ((htransfer hπ_l).mp hloan') hborrow₀)).mp hπ_l
    have hpath : π_b₀ = π_b :=
      hwf'.cmbUnique hborrow' ((htransfer hπ_b₀).mpr hborrow₀)
    exact hpath ▸ hπ_b₀
  · intro hπ_b
    obtain ⟨π_l₀, vis₀, α₀, τ_f₀, τs₀, hloan₀, _⟩ :=
      hwf.cmbToCmlH ((htransfer hπ_b).mp hborrow')
    have hπ_l₀ : S π_l₀.pos :=
      (hresp (h.1 hloan₀ ((htransfer hπ_b).mp hborrow'))).mpr hπ_b
    have hpath : π_l₀ = π_l :=
      hwf'.cmlUnique hloan' ((htransfer hπ_l₀).mpr hloan₀)
    exact hpath ▸ hπ_l₀

private theorem Env.cyclicReservedPairsSameFrame_side {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {allowDead : Bool} {S : Nat → Prop}
    (h : Env.CyclicPairsSameFrame Ω)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hwf' : Env.WellFormed D Δ Γ Ω' allowDead)
    (hresp : ∀ {i j : Nat},
      (i < Ω.curFrame.bindings.length ↔ j < Ω.curFrame.bindings.length) → (S i ↔ S j))
    (htransfer : ∀ {π : Path} {v : Value},
      S π.pos → (EnvRead Ω' π v ↔ EnvRead Ω π v))
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {Α_l Α_b : BC.LftSet}
    {β_l₀ β_l β_b₀ : Lifetime} {β_b : Option Lifetime}
    {τ_f_l τ_f_b₀ τ_f_b τ_p : BC.Ty} {τ_s_l τ_s_b : List BC.Ty} {v_c : Value}
    (hloan' : EnvRead Ω' π_l (.cyclicResLoan vis ℓ Α_l β_l₀ β_l τ_f_l τ_s_l v_c))
    (hborrow' : EnvRead Ω' π_b (.cyclicResBorrow ℓ Α_b β_b₀ β_b τ_f_b₀ τ_f_b τ_p τ_s_b)) :
    (S π_l.pos → S π_b.pos) ∧ (S π_b.pos → S π_l.pos) := by
  constructor
  · intro hπ_l
    obtain ⟨π_b₀, β₀, τ_f₀₀, τ_f₀, τ_p₀, τs₀, hborrow₀, _⟩ :=
      hwf.crlToCrbH ((htransfer hπ_l).mp hloan')
    have hπ_b₀ : S π_b₀.pos :=
      (hresp (h.2 ((htransfer hπ_l).mp hloan') hborrow₀)).mp hπ_l
    have hpath : π_b₀ = π_b :=
      hwf'.borrowUnique hborrow' ((htransfer hπ_b₀).mpr hborrow₀) rfl rfl
    exact hpath ▸ hπ_b₀
  · intro hπ_b
    obtain ⟨π_l₀, vis₀, β₀, τ_f₀, τs₀, v₀, hloan₀, _⟩ :=
      hwf.crbToCrlH ((htransfer hπ_b).mp hborrow')
    have hπ_l₀ : S π_l₀.pos :=
      (hresp (h.2 hloan₀ ((htransfer hπ_b).mp hborrow'))).mpr hπ_b
    have hpath : π_l₀ = π_l :=
      hwf'.loanUnique hloan' ((htransfer hπ_l₀).mpr hloan₀) rfl rfl
    exact hpath ▸ hπ_l₀

/-- **A step that rewrites only one side of the frame boundary preserves
    `Env.CyclicPairsSameFrame`.**

    When the rewritten bindings all lie on the same side of the boundary, reads on
    the other side are untouched, which is all `Env.cyclicPairsSameFrame_side` needs. -/
theorem Env.CyclicPairsSameFrame.of_untouchedSide {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {allowDead : Bool}
    (h : Env.CyclicPairsSameFrame Ω)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hwf' : Env.WellFormed D Δ Γ Ω' allowDead)
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (huntouched :
      (∀ {π : Path} {v : Value},
        ¬ π.pos < Ω.curFrame.bindings.length →
        (EnvRead Ω' π v ↔ EnvRead Ω π v)) ∨
      (∀ {π : Path} {v : Value},
        π.pos < Ω.curFrame.bindings.length →
        (EnvRead Ω' π v ↔ EnvRead Ω π v))) :
    Env.CyclicPairsSameFrame Ω' := by
  constructor
  · intro π_l π_b vis ℓ Α_l Α_b α β τ_f τ_p_0 τ_p τ_c_0 τ_c τs v_c hloan' hborrow'
    rw [hlen]
    rcases huntouched with htransfer | htransfer
    case inl =>
      obtain ⟨hfwd, hbwd⟩ :=
        Env.cyclicPairsSameFrame_side
          (S := fun i => ¬ i < Ω.curFrame.bindings.length)
          h hwf hwf' (fun hiff => not_congr hiff) htransfer hloan' hborrow'
      exact not_iff_not.mp ⟨hfwd, hbwd⟩
    case inr =>
      obtain ⟨hfwd, hbwd⟩ :=
        Env.cyclicPairsSameFrame_side
          (S := fun i => i < Ω.curFrame.bindings.length)
          h hwf hwf' (fun hiff => hiff) htransfer hloan' hborrow'
      exact ⟨hfwd, hbwd⟩
  · intro π_l π_b vis ℓ Α_l Α_b β_l₀ β_l β_b₀ β_b τ_f_l τ_f_b₀ τ_f_b τ_p τ_s_l τ_s_b v_c
      hloan' hborrow'
    rw [hlen]
    rcases huntouched with htransfer | htransfer
    case inl =>
      obtain ⟨hfwd, hbwd⟩ :=
        Env.cyclicReservedPairsSameFrame_side
          (S := fun i => ¬ i < Ω.curFrame.bindings.length)
          h hwf hwf' (fun hiff => not_congr hiff) htransfer hloan' hborrow'
      exact not_iff_not.mp ⟨hfwd, hbwd⟩
    case inr =>
      obtain ⟨hfwd, hbwd⟩ :=
        Env.cyclicReservedPairsSameFrame_side
          (S := fun i => i < Ω.curFrame.bindings.length)
          h hwf hwf' (fun hiff => hiff) htransfer hloan' hborrow'
      exact ⟨hfwd, hbwd⟩

/-- **No environment write can separate a cyclic pair.** The written binding
    lies on one side of the frame boundary; reads on the other side survive the
    write in both directions. -/
theorem Env.CyclicPairsSameFrame.envWrite {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {allowDead : Bool} {π : Path} {new : Value}
    (h : Env.CyclicPairsSameFrame Ω)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hwf' : Env.WellFormed D Δ Γ Ω' allowDead)
    (hwrite : EnvWrite Ω π new Ω') :
    Env.CyclicPairsSameFrame Ω' := by
  have hlen := hwrite.curFrame_bindings_length
  have huntouched :
      (∀ {ρ : Path} {w : Value},
        ¬ ρ.pos < Ω.curFrame.bindings.length →
        (EnvRead Ω' ρ w ↔ EnvRead Ω ρ w)) ∨
      (∀ {ρ : Path} {w : Value},
        ρ.pos < Ω.curFrame.bindings.length →
        (EnvRead Ω' ρ w ↔ EnvRead Ω ρ w)) := by
    by_cases hπ : π.pos < Ω.curFrame.bindings.length
    case pos =>
      exact Or.inl (fun {ρ _} hρ =>
        hwrite.read_disjoint
          (Path.disjoint_of_pos_ne (fun heq => hρ (heq ▸ hπ))))
    case neg =>
      exact Or.inr (fun {ρ _} hρ =>
        hwrite.read_disjoint
          (Path.disjoint_of_pos_ne (fun heq => hπ (heq ▸ hρ))))
  exact Env.CyclicPairsSameFrame.of_untouchedSide h hwf hwf' hlen huntouched

/-- **The two-write form.** `ReorgEnd-MutableBorrow-Kill` and
    `ReorgEnd-CyclicMutableBorrow` rewrite a borrow and its loan; the hypothesis
    records that the two places lie on the same side of the frame boundary —
    for the give-back because both carry a pending lifetime of `Α` and the frame
    dichotomy applies, for the dissolve because that is exactly what
    `Env.CyclicPairsSameFrame` says of the pair being dissolved. -/
theorem Env.CyclicPairsSameFrame.envWrite₂ {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω₁ Ω₂ : Env} {allowDead : Bool}
    {π₀ π₁ : Path} {new₀ new₁ : Value}
    (h : Env.CyclicPairsSameFrame Ω)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hwf₂ : Env.WellFormed D Δ Γ Ω₂ allowDead)
    (hwrite₀ : EnvWrite Ω π₀ new₀ Ω₁)
    (hwrite₁ : EnvWrite Ω₁ π₁ new₁ Ω₂)
    (hside :
      (π₀.pos < Ω.curFrame.bindings.length ∧
        π₁.pos < Ω.curFrame.bindings.length) ∨
      (¬ π₀.pos < Ω.curFrame.bindings.length ∧
        ¬ π₁.pos < Ω.curFrame.bindings.length)) :
    Env.CyclicPairsSameFrame Ω₂ := by
  have hlen₁ := hwrite₀.curFrame_bindings_length
  have hlen₂ := hwrite₁.curFrame_bindings_length
  have huntouched :
      (∀ {ρ : Path} {w : Value},
        ¬ ρ.pos < Ω.curFrame.bindings.length →
        (EnvRead Ω₂ ρ w ↔ EnvRead Ω ρ w)) ∨
      (∀ {ρ : Path} {w : Value},
        ρ.pos < Ω.curFrame.bindings.length →
        (EnvRead Ω₂ ρ w ↔ EnvRead Ω ρ w)) := by
    rcases hside with ⟨hπ₀, hπ₁⟩ | ⟨hπ₀, hπ₁⟩
    case inl =>
      exact Or.inl (fun {ρ _} hρ =>
        Iff.trans
          (hwrite₁.read_disjoint
            (Path.disjoint_of_pos_ne
              (fun heq => hρ (heq ▸ hπ₁))))
          (hwrite₀.read_disjoint
            (Path.disjoint_of_pos_ne (fun heq => hρ (heq ▸ hπ₀)))))
    case inr =>
      exact Or.inr (fun {ρ _} hρ =>
        Iff.trans
          (hwrite₁.read_disjoint
            (Path.disjoint_of_pos_ne
              (fun heq => hπ₁ (heq ▸ hρ))))
          (hwrite₀.read_disjoint
            (Path.disjoint_of_pos_ne (fun heq => hπ₀ (heq ▸ hρ)))))
  exact Env.CyclicPairsSameFrame.of_untouchedSide h hwf hwf₂
    (hlen₂.trans hlen₁) huntouched

/-- The head of `v` has no hard lifetime dead in `Γ`: the lifetimes of the node itself, without
    its children, whose death `endable_dying` (`Value.EndableDying`) asks a give-back fact for.
    The other lifetimes of a head (the current lifetime of a borrow or loan, the lifetimes of a
    shared borrow, of a virtual or cyclic mutable loan, and the initial lifetime of a reserved
    loan that is no longer reserved) may die without one. -/
def Value.HardHeadLive (Γ : LftCtx) : Value → Prop
  | .mutLoan _ _ α₀ _ _ _ => BC.LftLive Γ α₀
  | .mutBorrow _ α₀ _ _ _ _ => BC.LftLive Γ α₀
  | .resLoan res _ α₀ _ _ _ _ β₀ _ _ _ => (res = true → BC.LftLive Γ α₀) ∧ BC.LftLive Γ β₀
  | .resBorrow _ _ α₀ _ _ _ β₀ _ _ _ => BC.LftLive Γ α₀ ∧ BC.LftLive Γ β₀
  | .cyclicResLoan _ _ _ β₀ _ _ _ _ => BC.LftLive Γ β₀
  | .cyclicResBorrow _ _ β₀ _ _ _ _ _ => BC.LftLive Γ β₀
  | _ => True

/-- Every node of `v` whose head has a hard lifetime dead in `Γh` lies below a node
    whose BC view is a subtype, in `Γh`, of an endable type with valid lifetimes (an endable
    source). The value written at the destination of `Eval-CallPtr-Body-Return`
    has this shape: it is below the visible output type, all of whose lifetimes
    are live. The heads and the covers are stated in `Γh`, which is
    `kill(Γ, Α) ∪ {hidden(Ω), ∅}` during lifetime ending, where `endable_dying` is checked and
    the hidden lifetimes never die (a Lean-only proof device). -/
inductive Value.HardCovered (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : LftCtx) : Value → Prop
  | source : ∀ {v : Value} {T : BC.Ty},
      BC.Subtype D Δ.toBC Γh ∅ v.toBC T →
      T.Endable D Δ.toBC Γh →
      T.ValidLifetimes Γh →
      HardCovered D Δ Γh v
  /- The contents of a forgettability source (`Value.forgetSourceAt`) need no cover: their
     `endable_dying` evidence is their local well-formedness (LLBCα forgettability). -/
  | node : ∀ {v : Value},
      v.HardHeadLive Γh →
      (∀ e c, v.childAt e = some c → v.forgetSourceAt e = none → HardCovered D Δ Γh c) →
      HardCovered D Δ Γh v
  /- A value whose BC view is forgettable in `Γh` (the contents of a `⊥`, of a hidden loan,
     reached by forgettability, `Reorg/ForgetReach.lean`): `endable_dying` holds of it by
     forgettability, through the `forgettable` case of the endable sources. -/
  | forgettable : ∀ {v : Value} {Α : BC.LftSet} {inside : Bool},
      BC.Forgettable D Δ.toBC Γh Α inside v.toBC →
      HardCovered D Δ Γh v
  /- A mutable borrow covered by its kill-step (`frozen_kill_steps`, or the decomposition of an
     enclosing forgettability, `Forgettable.killSteps`): `endable_dying` asks exactly that of it
     when its initial lifetime dies; its content is covered on its own. -/
  | killStep : ∀ {v w : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      BC.Subtype D Δ.toBC (Γh.killOpt (some α₀)) ∅ w.toBC τ_p →
      HardCovered D Δ Γh w →
      HardCovered D Δ Γh v
  /- A reserved borrow covered by its kill-step and the forgettability of its latest promise
     (`reports/bc3-assess-res-fks.md`, `Forgettable.forgetAlong_resBorrow`): the two facts
     `endable_dying` asks of it when its initial lifetimes die. -/
  | resKillStep : ∀ {v : Value} {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
      {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Ty} {τs : List BC.Ty} {Α : BC.LftSet},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      BC.Subtype D Δ.toBC (Γh.killOpt (some β₀)) ∅ (latestFuture τ_p τs) τ_f →
      BC.Forgettable D Δ.toBC Γh Α true (latestFuture τ_p τs) →
      HardCovered D Δ Γh v
  /- The same for a cyclic reserved borrow (`Forgettable.forgetAlong_cyclicResBorrow`). -/
  | cyclicResKillStep : ∀ {v : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Ty} {τs : List BC.Ty} {Α : BC.LftSet},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      BC.Subtype D Δ.toBC (Γh.killOpt (some β₀)) ∅ (latestFuture τ_p τs) τ_f →
      BC.Forgettable D Δ.toBC Γh Α true (latestFuture τ_p τs) →
      HardCovered D Δ Γh v

/-- The values a kill-step can cover: mutable, reserved and cyclic reserved borrows. -/
def Value.isKillShape : Value → Bool
  | .mutBorrow .. | .resBorrow .. | .cyclicResBorrow .. => true
  | _ => false

/-- The coverage of a node by its own kill-step: the `killStep`, `resKillStep` and
    `cyclicResKillStep` cases of `Value.HardCovered`. -/
def Value.KillStepCovered (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : LftCtx) (v : Value) : Prop :=
  (∃ (w : Value) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty),
    v = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∧
    BC.Subtype D Δ.toBC (Γh.killOpt (some α₀)) ∅ w.toBC τ_p ∧ w.HardCovered D Δ Γh) ∨
  (∃ (res : Bool) (ℓ : LoanId) (α₀ α β₀ : Lifetime) (β : Option Lifetime)
    (τ_p τ_f_0 τ_f : BC.Ty) (τs : List BC.Ty) (Α : BC.LftSet),
    v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f ∧
    BC.Subtype D Δ.toBC (Γh.killOpt (some β₀)) ∅ (latestFuture τ_p τs) τ_f ∧
    BC.Forgettable D Δ.toBC Γh Α true (latestFuture τ_p τs)) ∨
  (∃ (ℓ : LoanId) (Α_c : BC.LftSet) (β₀ : Lifetime) (β : Option Lifetime)
    (τ_f_0 τ_f τ_p : BC.Ty) (τs : List BC.Ty) (Α : BC.LftSet),
    v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs ∧
    BC.Subtype D Δ.toBC (Γh.killOpt (some β₀)) ∅ (latestFuture τ_p τs) τ_f ∧
    BC.Forgettable D Δ.toBC Γh Α true (latestFuture τ_p τs))

theorem Value.KillStepCovered.isKillShape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : LftCtx}
    {v : Value} (h : v.KillStepCovered D Δ Γh) : v.isKillShape = true := by
  rcases h with ⟨_, _, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩
  · rfl
  · rfl
  · rfl

/-- A value that no kill-step covers. -/
theorem Value.KillStepCovered.elim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : LftCtx}
    {v : Value} (hs : v.isKillShape = false) (h : v.KillStepCovered D Δ Γh) : False := by
  rw [h.isKillShape] at hs
  cases hs

theorem Value.NoHardPendingIn.hardHeadLive {Γ : LftCtx} {v : Value}
    (h : v.NoHardPendingIn Γ) : v.HardHeadLive Γ := by
  cases v with
  | mutLoan | mutBorrow =>
      simp only [Value.NoHardPendingIn] at h
      exact h.1
  | cyclicResBorrow =>
      simpa only [Value.NoHardPendingIn, Value.HardHeadLive] using h
  | resBorrow =>
      simp only [Value.NoHardPendingIn] at h
      exact ⟨h.1, h.2.2⟩
  | resLoan =>
      simp only [Value.NoHardPendingIn] at h
      exact ⟨fun _ => h.1, h.2.1⟩
  | cyclicResLoan =>
      simp only [Value.NoHardPendingIn] at h
      exact h.1
  | lit | var | tuple | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan | shrLoan
  | deadShrBorrow | activatedResLoan | activatedResBorrow | box | adt | bot | fnPtr
  | ifThenElse | cyclicMutLoan | virtualMutLoan | shrBorrow =>
      trivial

theorem Value.NoHardPendingIn.childAt {Γ : LftCtx} {v c : Value} {e : PathElem}
    (h : v.NoHardPendingIn Γ) (hc : v.childAt e = some c) : c.NoHardPendingIn Γ :=
  h.read (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)

theorem Value.NoHardPendingIn.hardCovered {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : LftCtx}
    {v : Value} (h : v.NoHardPendingIn Γh) : v.HardCovered D Δ Γh := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      subst hsize
      exact .node h.hardHeadLive fun e c hc _ =>
        ih (sizeOf c) (Value.sizeOf_childAt hc) (h.childAt hc) rfl

/-- A rewrite of the head of a node that keeps its children and the liveness of its
    hard lifetimes keeps it covered through its children. -/
theorem Value.HardCovered.of_head {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : LftCtx}
    {old new : Value} (hhead : old.HardHeadLive Γh → new.HardHeadLive Γh)
    (hch : ∀ e c, new.childAt e = some c → old.childAt e = some c)
    (hsrc : ∀ e, new.forgetSourceAt e = none → old.forgetSourceAt e = none := by
      intro e h
      cases e with
      | var => first | rfl | nomatch h
      | deref => first | rfl | nomatch h
      | loan => first | rfl | nomatch h
      | bot => first | rfl | nomatch h
      | cycle => first | rfl | nomatch h
      | field => first | rfl | nomatch h
      | ifThenElse => first | rfl | nomatch h) :
    old.HardHeadLive Γh →
      (∀ e c, old.childAt e = some c → old.forgetSourceAt e = none → c.HardCovered D Δ Γh) →
      new.HardCovered D Δ Γh :=
  fun hh hc => .node (hhead hh) fun e c h hs => hc e c (hch e c h) (hsrc e hs)

/-- The relaxed endability of the lifetime-ending pipeline: every named binding
    of the current frame is either endable (the reference's `endable`, which is
    what a BC ending provides), or has no *hard* head at all (no borrow or loan
    whose concrete lifetime dies), so that the ending never needs a give-back
    fact inside it, or has each dying hard head below an endable source
    (`Value.HardCovered`). The last two options are used when ending the fresh
    lifetime of `Eval-CallPtr-Body-Return`, where caller memory need not be
    endable: the binding receiving the output is covered by the output's BC
    supertype, the visible output type. The hard heads and their covers are stated in `Γh`,
    which is `Γ ∪ {hidden(Ω), ∅}` in the lifetime-ending pipeline. -/
def Env.EndableOrNoHard (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γh : LftCtx) (Ω : Env) : Prop :=
  ∀ {x : String} {v : Value},
    (.named x, v) ∈ Ω.curFrame.bindings →
      v.Endable D Δ Γ ∨ v.NoHardPendingIn Γh ∨ v.HardCovered D Δ Γh

theorem Endable.endableOrNoHard {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γh : LftCtx} {Ω : Env}
    (h : Endable D Δ Γ Ω) : Env.EndableOrNoHard D Δ Γ Γh Ω :=
  fun hmem => Or.inl (h hmem)

/-- Every pinned mutable borrow has a mutable loan of the same identifier: the link part of
    `pinned_links` (`doc/Proofs/llbca.typ`, § Self-referential values), without its typing (the
    loan's well-formedness link `mlToMbH` then relates the two). Proof-side: it is what
    `Env.ReorgInvariant.pinnedLinks` gives through `Reorg-EndLifetimes`, where
    `ReorgEnd-PinnedMutableBorrow-Kill` consumes the loan. -/
def Env.PinnedLoans (Ω : Env) : Prop :=
  ∀ {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value},
    EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) →
    ∃ (π_l : Path) (vis : Bool) (α_l₀ α_l : Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty),
      EnvRead Ω π_l (.mutLoan vis ℓ α_l₀ α_l τ_f τs)

/-- `pinned_links` with its typings stated in a fixed context `Ξ`: `Env.PinnedLinks D Δ Γ Ω` is
    `Env.PinnedLinksAt D Δ (Γ ∪ {hidden(Ω), ∅}) Ω`. -/
def Env.PinnedLinksAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : LftCtx) (Ω : Env) : Prop :=
  ∀ ⦃π_b : Path⦄ ⦃ℓ : LoanId⦄ ⦃α₀ : Lifetime⦄ ⦃β_c : Option Lifetime⦄ ⦃τ_p_0 τ_p τ_c : BC.Ty⦄
    ⦃v_c : Value⦄,
    EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) →
    ∃ (π_l : Path) (vis : Bool) (α_l : Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty),
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) ∧
      BC.Subtype D Δ.toBC Ξ ∅ τ_p τ_f ∧
      HasType D Δ Ξ ∅ v_c τ_f

theorem Env.PinnedLinks.at_hctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (h : Env.PinnedLinks D Δ Γ Ω) : Env.PinnedLinksAt D Δ (Env.hctx Γ Ω) Ω :=
  fun _ _ _ _ _ _ _ _ hr => h _ _ _ _ _ _ _ _ hr

theorem Env.PinnedLinksAt.toPinnedLinks_hctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (h : Env.PinnedLinksAt D Δ (Env.hctx Γ Ω) Ω) :
    Env.PinnedLinks D Δ Γ Ω :=
  fun _ _ _ _ _ _ _ _ hr => h hr

theorem Env.PinnedLinksAt.pinnedLoans {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : LftCtx}
    {Ω : Env} (h : Env.PinnedLinksAt D Δ Ξ Ω) : Env.PinnedLoans Ω := by
  intro π_b ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
  obtain ⟨π_l, vis, α_l, τ_f, τs, hl, -, -⟩ := h hr
  exact ⟨π_l, vis, α₀, α_l, τ_f, τs, hl⟩

/-- Transport of `pinned_links` along a step, from an origin map for the pinned mutable borrows
    (same loan, initial lifetime and initial view; promised view and content's BC image below
    the origin's) and a target map for the loans of the pinned borrows that survive. -/
theorem Env.PinnedLinksAt.transport {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : LftCtx}
    {Ω Ω' : Env} (h : Env.PinnedLinksAt D Δ Ξ Ω)
    (horigin : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty}
      {v_c : Value},
      EnvRead Ω' π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) →
      ∃ (π₀ : Path) (β'_c : Option Lifetime) (σ_p σ_c : BC.Ty) (w_c : Value),
        EnvRead Ω π₀ (.pinnedMutBorrow ℓ α₀ β'_c τ_p_0 σ_p σ_c w_c) ∧
        BC.Subtype D Δ.toBC Ξ ∅ τ_p σ_p ∧ BC.Subtype D Δ.toBC Ξ ∅ v_c.toBC w_c.toBC)
    (hloan : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty}
      {v_c : Value} {π_l : Path} {vis : Bool} {α_l : Lifetime} {τ_f : BC.Ty}
      {τs : List BC.Ty},
      EnvRead Ω' π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) →
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      ∃ (π_l' : Path) (vis' : Bool) (α_l' : Lifetime) (τs' : List BC.Ty),
        EnvRead Ω' π_l' (.mutLoan vis' ℓ α₀ α_l' τ_f τs')) :
    Env.PinnedLinksAt D Δ Ξ Ω' := by
  intro π ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
  obtain ⟨π₀, β'_c, σ_p, σ_c, w_c, hr₀, hp, hv⟩ := horigin hr
  obtain ⟨π_l, vis, α_l, τ_f, τs, hl, hpf, ht⟩ := h hr₀
  obtain ⟨π_l', vis', α_l', τs', hl'⟩ := hloan hr hl
  exact ⟨π_l', vis', α_l', τ_f, τs', hl', BC.Subtype.trans hp hpf, BC.Subtype.trans hv ht⟩

/-- An origin map with content follows from a plain origin map, a target map with content, and
    the unicity of borrows after the step. -/
theorem Env.pinnedOrigin_of_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : LftCtx}
    {Ω Ω' : Env}
    (hback : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty}
      {v_c : Value},
      EnvRead Ω' π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) →
      ∃ (π₀ : Path) (β₀ : Lifetime) (β'_c : Option Lifetime) (σ_p σ_c : BC.Ty) (w_c : Value),
        EnvRead Ω π₀ (.pinnedMutBorrow ℓ β₀ β'_c τ_p_0 σ_p σ_c w_c))
    (hfwd : ∀ {π₀ : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty}
      {v_c : Value},
      EnvRead Ω π₀ (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) →
      ∃ (π' : Path) (β'_c : Option Lifetime) (τ'_p τ'_c : BC.Ty) (v'_c : Value),
        EnvRead Ω' π' (.pinnedMutBorrow ℓ α₀ β'_c τ_p_0 τ'_p τ'_c v'_c) ∧
        BC.Subtype D Δ.toBC Ξ ∅ τ'_p τ_p ∧ BC.Subtype D Δ.toBC Ξ ∅ v'_c.toBC v_c.toBC)
    (huniq : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω' π v → EnvRead Ω' π' v' →
      v.mutBorrowId = some ℓ → v'.mutBorrowId = some ℓ → π' = π) :
    ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value},
      EnvRead Ω' π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) →
      ∃ (π₀ : Path) (β'_c : Option Lifetime) (σ_p σ_c : BC.Ty) (w_c : Value),
        EnvRead Ω π₀ (.pinnedMutBorrow ℓ α₀ β'_c τ_p_0 σ_p σ_c w_c) ∧
        BC.Subtype D Δ.toBC Ξ ∅ τ_p σ_p ∧ BC.Subtype D Δ.toBC Ξ ∅ v_c.toBC w_c.toBC := by
  intro π ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
  obtain ⟨π₀, β₀, β'_c, σ_p, σ_c, w_c, hr₀⟩ := hback hr
  obtain ⟨π', β''_c, τ'_p, τ'_c, v'_c, hr', hp, hv⟩ := hfwd hr₀
  have hπ : π' = π := huniq hr hr' rfl rfl
  subst hπ
  have hval := EnvRead.det hr hr'
  injection hval with _ hα _ _ hτp _ hvc
  subst hα hτp hvc
  exact ⟨π₀, β'_c, σ_p, σ_c, w_c, hr₀, hp, hv⟩

/-- Invariant maintained while simulating `Reorg-EndLifetimes`.
    `Ω'_r` is the final BC environment fixed by the source derivation.

    The conditions are carried as **named fields**, in the order below.

    `endable` is the reference's own `endable(D, Δ, Γ.kill Α, Ω)`
    (`doc/Proofs/llbca.typ`, § Reorganizations), relaxed root by root to
    `NoHardPendingIn` (`Env.EndableOrNoHard`), and looks at the named
    bindings of the *current frame* only.

    `outer_frozen` is **not** carried as a field: it follows, after any run of runtime steps,
    from its value at phase entry and `closed_cycles` there (`Env.OuterFramesFrozen.reorgEnd_exit`,
    with the step lemma `DirectReorgEnd.outerFramesFrozen`).

    `Env.CyclicPairsSameFrame` is **not** carried either: a give-back whose borrow and loan sit
    on opposite sides of the frame boundary (a callee ending a revealed lifetime whose loan lies
    in a caller binding) may separate a cyclic pair whose cycle was broken earlier in the phase.
    Where needed it is derived from `Env.ClosedCycles` (`Env.CyclicPairsSameFrame.of_closedCycles`). -/
structure Env.ReorgInvariant (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Alpha : Finset Lifetime) (Ω'_r : BC.Env) (Ω : Env) : Prop where
  /-- Killing the predecessors of `Α` preserves every frozen lifetime of `Γ`. -/
  group : BC.NoOutliveFrozen Γ Alpha
  /-- Endability of the named current-frame bindings, relaxed root by root
      (`Env.EndableOrNoHard`), in `kill(Γ, Α)^Ω` (`Env.hctx (kill(Γ, Α)) Ω`), the context of the
      `endable_dying` premise of `Reorg-EndLifetimes` (`doc/Proofs/llbca.typ`, § Reorganizations).
      Proof-side: BC's `endable(kill(Γ, Α), toBC Ω)` gives it at entry, since the views are
      hidden-free. -/
  endable :
    Env.EndableOrNoHard D Δ (Env.hctx (Γ.kill Alpha) Ω) (Env.hctx (Γ.kill Alpha) Ω) Ω
  /-- Every lifetime stored in the environment is valid. -/
  allValid : Env.AllValidLifetimes Γ Ω
  /-- The BC image of `Ω` still ends `Α` into the pinned `Ω'_r`. -/
  bcEnd : ∃ Ω' : BC.Env,
    Ω.toBC = Ω' ∧ BC.Env.EndLifetimes D (Γ.kill Alpha) Ω' Ω'_r
  /-- Environment well-formedness, at the permissive mode, under `Γ.killSet Α`. -/
  wellFormed : Env.WellFormed D Δ (Γ.kill Alpha) Ω true
  /-- Persistent anonymous bindings are droppable, in `kill(Γ, Α) ∪ {hidden(Ω), ∅}`. -/
  anonDroppable : Env.AnonDroppable D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω
  /-- Matching CRL and CRB reads agree on whether they are under a variable
      wrapper, separately from their current-frame/outer-frame parity. -/
  cyclicResPairsUnderVar : Env.CyclicResPairsUnderVar Ω
  /-- Every borrow-dependency cycle crosses a pointer indirection. -/
  borrowDepAcyclic : Ω.BorrowDepAcyclic
  /-- `hidden_wf_end(Γ, Α, Ω)` (`doc/Proofs/llbca.typ`, § Self-referential values, *During
      lifetime ending*), checked against the context `Γ` the phase starts from: a give-back may
      expose the content of a bottom, whose anchors are dead until the closing End. -/
  hiddenWf : Env.HiddenWfEnd Γ Alpha Ω
  /-- `pinned_links(D, Δ, kill(Γ, Α), Ω)`: every pinned mutable borrow has its mutable loan, its
      promised view is below the loan's base future type and its content is typed at it, in
      `kill(Γ, Α) ∪ {hidden(Ω), ∅}`. It is what `ReorgEnd-PinnedMutableBorrow-Kill` consumes. -/
  pinnedLinks : Env.PinnedLinks D Δ (Γ.kill Alpha) Ω
  /-- `var_frozen(Γ, Ω)` (`doc/Proofs/llbca.typ`, § Self-referential values, *Frozen type-variable
      payloads*), in the context `Γ` the phase starts from. -/
  varFrozen : Env.VarPayloadsFrozen Γ Ω
  /-- `anchors_acyclic(Ω)` (L10). Behind the stage-7 alias until S7d. -/
  anchorsAcyclic : Env.AnchorsAcyclicW Ω

/-- **Constructor of `Env.ReorgInvariant` without `var_frozen`**, which each producer supplies by
    its preservation (`Env.ReorgInvariant.PreFlip.toReorgV`). -/
structure Env.ReorgInvariant.PreFlip (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Alpha : Finset Lifetime) (Ω'_r : BC.Env) (Ω : Env) : Prop where
  group : BC.NoOutliveFrozen Γ Alpha
  endable :
    Env.EndableOrNoHard D Δ (Env.hctx (Γ.kill Alpha) Ω) (Env.hctx (Γ.kill Alpha) Ω) Ω
  allValid : Env.AllValidLifetimes Γ Ω
  bcEnd : ∃ Ω' : BC.Env,
    Ω.toBC = Ω' ∧ BC.Env.EndLifetimes D (Γ.kill Alpha) Ω' Ω'_r
  wellFormed : Env.WellFormed D Δ (Γ.kill Alpha) Ω true
  anonDroppable : Env.AnonDroppable D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω
  cyclicResPairsUnderVar : Env.CyclicResPairsUnderVar Ω
  borrowDepAcyclic : Ω.BorrowDepAcyclic
  hiddenWf : Env.HiddenWfEnd Γ Alpha Ω
  pinnedLinks : Env.PinnedLinks D Δ (Γ.kill Alpha) Ω
  anchorsAcyclic : Env.AnchorsAcyclicW Ω

/-- Every pinned mutable borrow has its mutable loan (`Env.PinnedLoans`). -/
theorem Env.ReorgInvariant.pinnedLoans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω'_r : BC.Env} {Ω : Env}
    (h : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) : Env.PinnedLoans Ω :=
  h.pinnedLinks.at_hctx.pinnedLoans

/-- Every value reachable in a well-formed environment is well-formed, in `Env.hctx Γ Ω`. -/
theorem Env.WellFormed.readValue_hctx {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    ∃ Α : BC.LftSet, v.WellFormed D Δ (Env.hctx Γ Ω) Α true := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf.bindingsWf (b, _) hmem
      exact hroot.read hinner hwf.declsWf

/-- The retained content of a cyclic reserved loan is forgettable, in `Env.hctx Γ Ω`. -/
theorem Env.WellFormed.crlCurrentForgettable_hctx
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
    {τ_f : BC.Ty} {τ_s : List BC.Ty} {v_c : Value}
    (hread : EnvRead Ω π (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c)) :
    Forgettable D Δ (Env.hctx Γ Ω) ∅ true v_c := by
  obtain ⟨Α, hw⟩ := hwf.readValue_hctx hread
  exact hw.2.2.2.2.1

theorem Env.WellFormedAndLive.wellFormed_of_envRead_hctx {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {ρ : Path} {v : Value} {allowDead : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (hread : EnvRead Ω ρ v) :
    ∃ Α : BC.LftSet, v.WellFormed D Δ (Env.hctx Γ Ω) Α true :=
  hwf.toWellFormed.readValue_hctx hread

theorem Env.WellFormed.wellFormed_read_hctx {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    ∃ Α : BC.LftSet, v.WellFormed D Δ (Env.hctx Γ Ω) Α true :=
  hwf.readValue_hctx hread

/-- `Env.WellFormed.wellFormed_read_hctx` in `Γ`, when `Env.hctx Γ Ω = Γ`. -/
theorem Env.WellFormed.wellFormed_read_of_hctx_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) (hcl : Env.hctx Γ Ω = Γ)
    {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    ∃ Α : BC.LftSet, v.WellFormed D Δ Γ Α true := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf.bindingsWf (b, _) hmem
      rw [hcl] at hroot
      exact hroot.read hinner hwf.declsWf

/-- `Env.WellFormed.bindingsWf` in `Γ`, when `Env.hctx Γ Ω = Γ`. -/
theorem Env.WellFormed.bindingsWf_of_hctx_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) (hcl : Env.hctx Γ Ω = Γ) :
    ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅ allowDead := by
  have h := hwf.bindingsWf
  rw [hcl] at h
  exact h

theorem Env.AllValidLifetimes.read
    {Γ : LftCtx} {Ω : Env}
    (h : Env.AllValidLifetimes Γ Ω)
    {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    v.AllValidLifetimes (Γ.extend Ω.hidden []) := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨b_mem, h_mem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := h (b_mem, _) h_mem
      exact Value.AllValidLifetimes.hctx_iff.mp (hroot.read hinner)

theorem Env.WellFormedAndLive.allLive_read {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {π : Path} {v : Value} {allowDead : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead) (hread : EnvRead Ω π v) :
    Value.AllValidLifetimes (Γ.extend Ω.hidden []) v := by
  cases hread with
  | base hlook hr =>
      obtain ⟨b_mem, h_mem⟩ := Env.mem_bindings_of_lookup hlook
      have hal := hwf.allLive (b_mem, _) h_mem
      exact Value.AllValidLifetimes.hctx_iff.mp (hal.read hr)

/-! ### Well-formedness of a value paired with an environment

`(v, Ω)` is well-formed iff the environment extended with an anonymous binding `_ ↦ v` is
well-formed (`Env.consAnon`, defined in `Env.lean`). The anonymous binder's type annotation is
immaterial to `Env.WellFormed` (whose conditions read binding *values*, not their annotations). -/

/-- `Γ ⊢ wellFormed (v, Ω)`. -/
def WellFormedVal (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (v : Value) (Ω : Env) : Prop :=
  Env.WellFormedAndLive D Δ Γ (Env.consAnon v Ω)

/-- Strong lifetime validity forbids an SB for a shared loan at the empty lifetime. -/
theorem Env.WellFormedAndLive.no_sharedBorrow_for_emptyLoan
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {v : Value}
    (hinv : Env.WellFormedAndLive D Δ Γ Ω) (hl : EnvRead Ω π_l (.shrLoan vis ℓ none v)) :
    ∀ {π_b : Path} {α₀ : Lifetime} {τ₀ : BC.Ty}
      {α : Option Lifetime} {τ : BC.Ty},
      ¬ EnvRead Ω π_b (.shrBorrow ℓ α₀ τ₀ α τ) := by
  intro π_b α₀ τ₀ α τ hb
  obtain ⟨π_l', vis', β, v_l, hloan, hle, htype⟩ := hinv.sbToSlH hb
  have hpos : π_l' = π_l := hinv.loanUnique hl hloan rfl rfl
  subst π_l'
  have heq := EnvRead.det hloan hl
  have hβ : β = none := by
    have he := congrArg (fun v : Value =>
      match v with | .shrLoan _ _ a _ => a | _ => none) heq
    exact he
  rw [hβ] at hle
  exact BC.LftLe.not_le_none (Value.AllValidLifetimes.hctx_iff.mpr (hinv.allLive.read hb)).1 hle

end BorrowCheck.LLBCA

end
