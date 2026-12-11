module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapViaMB362

/-!
# A Dead-Right node judgement below hidden shared loans (round m398A)

`reports/bc3-wA-m398.md`. The field descent `Value.fieldDesc_of_wf_fwv` runs along a
`Value.SLPathFP` path of a folded field; one of its node outcomes is Subtype-MutableBorrow- or
Subtype-SharedBorrow-Dead-Right at a BC prefix (`BC.SubtypeTF.ArlPreJ`'s third disjunct). The LLBCα
node at that BC prefix need not be a mutable borrow: a hidden shared loan is transparent to `toBC`
(and its `.loan` has no BC counterpart), and `BC.Compat` / `BC.Ty.shape` are transparent through
loan types. This file:

* `Value.SLPathFP.peelHid_m398A`: peeling the hidden shared loans at the head of an `SLPathFP` path
  (same BC view, same BC position);
* `Value.DRWrapNode_m398A`: the loan / conditional wrappers of an `SLPathFP` path (fake mutable
  loan, visible shared loan, if-then-else value);
* `Value.SLPathFP.drNode_mb_m398A`: a node of the subject's `SLPathFP` path that is neither a
  hidden shared loan nor a wrapper, whose BC view is compatible with a borrow type, is a MUTABLE
  BORROW and the borrow type is a mutable-borrow type.

Read by the End exit's residue (`Env.FoldDescDRN_m398A`, `ExitLive.lean`) and the fold pass's
(`Env.FoldDescDRNP_m398A`, `FoldPassRun.lean`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **Peeling hidden shared loans at the head of an `SLPathFP` path** (round m398A): the first node
    `C` below the hidden shared loans at the head of the path has the BC view and the BC position
    of the path's source. -/
theorem Value.SLPathFP.peelHid_m398A {N : Value} {R : PathElems} {P : BC.PathElems}
    (h : N.SLPathFP R P) : ∀ {M : Value}, Read N R M →
      (∀ (ℓ : LoanId) (α : Option Lifetime) (v : Value), M ≠ .shrLoan false ℓ α v) →
      ∃ (R₀ R₃ : PathElems) (C : Value), R = R₀ ++ R₃ ∧ N.SLPathFP R₀ [] ∧ Read N R₀ C ∧
        C.toBC = N.toBC ∧ C.SLPathFP R₃ P ∧ Read C R₃ M ∧
        ∀ (ℓ : LoanId) (α : Option Lifetime) (v : Value), C ≠ .shrLoan false ℓ α v := by
  induction h with
  | nil =>
      intro M hr hM
      cases Read.det hr (.base rfl rfl)
      exact ⟨[], [], _, rfl, .nil, .base rfl rfl, rfl, .nil, .base rfl rfl, hM⟩
  | @shrLoanHid ℓ α v P₀ P' h' ih =>
      intro M hr hM
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc'
      subst hc'
      obtain ⟨R₀, R₃, C, rfl, hs₀, hr₀, hto, hs₃, hr₃, hC⟩ := ih hr' hM
      refine ⟨.loan :: R₀, R₃, C, rfl, .shrLoanHid hs₀,
        Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hr₀⟩, ?_, hs₃, hr₃, hC⟩
      rw [hto]
      simp [Value.toBC]
  | box h' _ =>
      intro M hr _
      exact ⟨[], _, _, rfl, .nil, .base rfl rfl, rfl, .box h', hr, fun _ _ _ h => by cases h⟩
  | mutBorrow h' _ =>
      intro M hr _
      exact ⟨[], _, _, rfl, .nil, .base rfl rfl, rfl, .mutBorrow h', hr,
        fun _ _ _ h => by cases h⟩
  | tuple hg h' _ =>
      intro M hr _
      exact ⟨[], _, _, rfl, .nil, .base rfl rfl, rfl, .tuple hg h', hr,
        fun _ _ _ h => by cases h⟩
  | adt hg h' _ =>
      intro M hr _
      exact ⟨[], _, _, rfl, .nil, .base rfl rfl, rfl, .adt hg h', hr, fun _ _ _ h => by cases h⟩
  | variants hn hg h' _ =>
      intro M hr _
      exact ⟨[], _, _, rfl, .nil, .base rfl rfl, rfl, .variants hn hg h', hr,
        fun _ _ _ h => by cases h⟩
  | fakeMutLoan h' _ =>
      intro M hr _
      exact ⟨[], _, _, rfl, .nil, .base rfl rfl, rfl, .fakeMutLoan h', hr,
        fun _ _ _ h => by cases h⟩
  | shrLoanVis h' _ =>
      intro M hr _
      exact ⟨[], _, _, rfl, .nil, .base rfl rfl, rfl, .shrLoanVis h', hr,
        fun _ _ _ h => by cases h⟩
  | iteT h' _ =>
      intro M hr _
      exact ⟨[], _, _, rfl, .nil, .base rfl rfl, rfl, .iteT h', hr, fun _ _ _ h => by cases h⟩
  | iteF h' _ =>
      intro M hr _
      exact ⟨[], _, _, rfl, .nil, .base rfl rfl, rfl, .iteF h', hr, fun _ _ _ h => by cases h⟩

/-- Proof-only (round m398A): **the loan / conditional wrappers of the (SL) path** — a fake
    mutable loan, a visible shared loan, or an if-then-else value: the `SLPathFP` nodes whose BC
    view (a loan type, a conditional type) may be compatible with a borrow type while the node is
    not a mutable borrow (`BC.Compat` and `BC.Ty.shape` are transparent through loans). -/
def Value.DRWrapNode_m398A (C : Value) : Prop :=
  (∃ (α : Option Lifetime) (v : Value), C = .fakeMutLoan α v) ∨
    (∃ (ℓ : LoanId) (α : Option Lifetime) (v : Value), C = .shrLoan true ℓ α v) ∨
    ∃ (s : SymbolicId) (b : Bool) (v : Value) (τ_i_0 τ : BC.Ty), C = .ifThenElse s b v τ_i_0 τ

/-- **A Dead-Right node of the subject's path that is neither a hidden shared loan nor a wrapper is
    a mutable borrow** (round m398A): on the subject's `SLPathFP` path, the node `C` read at the
    prefix `R₁` with a BC view `u₁` compatible with a dead borrow type `t` is a mutable borrow
    (box / tuple / constructed-ADT nodes have a BC view of another shape, `BC.Compat.toShape`; the
    end node is the subject, a mutable borrow), so `t` is a mutable-borrow type (a mutable-borrow
    type has no shared-borrow shape). -/
theorem Value.SLPathFP.drNode_mb_m398A {D : BC.DeclCtx} {G : BC.LftCtx} {f C : Value}
    {R₁ R₂ : PathElems} {P₁ Q' : BC.PathElems} {u₁ t : BC.Ty} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hs₁ : f.SLPathFP R₁ P₁) (hsQ : f.SLPathFP (R₁ ++ R₂) Q') (hrC : Read f R₁ C)
    (hrM : Read f (R₁ ++ R₂) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hto : C.toBC = u₁)
    (hnh : ∀ (ℓ : LoanId) (α : Option Lifetime) (v : Value), C ≠ .shrLoan false ℓ α v)
    (hnw : ¬ C.DRWrapNode_m398A)
    (hdead : (∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty), t = .mutBorrow β τ'_p τ'_c ∧
          BC.LftDead G β) ∨
        (∃ (β : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow β τ' ∧ BC.LftDead G β))
    (hcomp : BC.Compat D u₁ t) :
    ∃ (ℓc : LoanId) (αc₀ : Lifetime) (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value)
      (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
      C = .mutBorrow ℓc αc₀ αc τc_0 τc wc ∧ u₁ = .mutBorrow αc τc wc.toBC ∧
      t = .mutBorrow β τ'_p τ'_c ∧ BC.LftDead G β := by
  obtain ⟨P₂, -, hsC⟩ := hs₁.drop_m362B hsQ hrC
  obtain ⟨M', hrM', hR₂⟩ := hrM.split
  cases Read.det hrM' hrC
  /- the shape of the node's BC view is that of the dead borrow type -/
  have hts : ∀ X, C.toBC.shape = X → (∃ a b, X = .mutBorrow a b) ∨ (∃ a, X = .shrBorrow a) := by
    intro X hX
    rw [hto, hcomp.toShape] at hX
    subst hX
    rcases hdead with ⟨β, τ'_p, τ'_c, rfl, -⟩ | ⟨β, τ', rfl, -⟩
    · exact .inl ⟨τ'_p.shape, τ'_c.shape, by simp only [BC.Ty.shape]⟩
    · exact .inr ⟨τ'.shape, by simp only [BC.Ty.shape]⟩
  /- at a mutable borrow: the borrow type is a mutable-borrow type -/
  have hfin : ∀ (ℓc : LoanId) (αc₀ : Lifetime) (αc : Option Lifetime) (τc_0 τc : BC.Ty)
      (wc : Value), C = .mutBorrow ℓc αc₀ αc τc_0 τc wc →
      ∃ (ℓc : LoanId) (αc₀ : Lifetime) (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value)
        (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
        C = .mutBorrow ℓc αc₀ αc τc_0 τc wc ∧ u₁ = .mutBorrow αc τc wc.toBC ∧
        t = .mutBorrow β τ'_p τ'_c ∧ BC.LftDead G β := by
    rintro ℓc αc₀ αc τc_0 τc wc rfl
    have hCto : (Value.mutBorrow ℓc αc₀ αc τc_0 τc wc).toBC = .mutBorrow αc τc wc.toBC := by
      rw [Value.toBC]
    rw [hCto] at hto
    subst hto
    rcases hdead with ⟨β, τ'_p, τ'_c, rfl, hβ⟩ | ⟨β, τ', rfl, -⟩
    · exact ⟨ℓc, αc₀, αc, τc_0, τc, wc, β, τ'_p, τ'_c, rfl, rfl, rfl, hβ⟩
    · have hsh := hcomp.toShape
      simp [BC.Ty.shape] at hsh
  cases hsC with
  | nil =>
      cases Read.det hR₂ (.base rfl rfl)
      exact hfin _ _ _ _ _ _ rfl
  | mutBorrow _ => exact hfin _ _ _ _ _ _ rfl
  | box _ =>
      rcases hts _ rfl with ⟨a, b, hX⟩ | ⟨a, hX⟩
      · simp [Value.toBC, BC.Ty.shape] at hX
      · simp [Value.toBC, BC.Ty.shape] at hX
  | tuple _ _ =>
      rcases hts _ rfl with ⟨a, b, hX⟩ | ⟨a, hX⟩
      · simp [Value.toBC, BC.Ty.shape] at hX
      · simp [Value.toBC, BC.Ty.shape] at hX
  | adt _ _ =>
      rcases hts _ rfl with ⟨a, b, hX⟩ | ⟨a, hX⟩
      · simp [Value.toBC, BC.Ty.shape] at hX
      · simp [Value.toBC, BC.Ty.shape] at hX
  | variants _ _ _ =>
      rcases hts _ rfl with ⟨a, b, hX⟩ | ⟨a, hX⟩
      · simp [Value.toBC, BC.Ty.shape] at hX
      · simp [Value.toBC, BC.Ty.shape] at hX
  | fakeMutLoan _ => exact absurd (.inl ⟨_, _, rfl⟩) hnw
  | shrLoanVis _ => exact absurd (.inr (.inl ⟨_, _, _, rfl⟩)) hnw
  | shrLoanHid _ => exact absurd rfl (hnh _ _ _)
  | iteT _ => exact absurd (.inr (.inr ⟨_, _, _, _, _, rfl⟩)) hnw
  | iteF _ => exact absurd (.inr (.inr ⟨_, _, _, _, _, rfl⟩)) hnw

end BorrowCheck.LLBCA

end
