module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.Wrap

/-!
# The stack of materialized shared loans (`Value.shrWrap_m117C`)

Proof-only. Round m141A (W4a of `reports/bc3-wD-m140.md`): the wraps of ACT-LIFT (round m117C)
and of the walk's ARL-LIFT (`Env.PostWalkStepAL_m140D`, `Cleanup/PostWalk.lean`), MOVED here
unchanged (names and statements) from `Environment/HidingShapesDesign117.lean` (the BC block
`BC.Subtype.shrWrapSubsumed_m117C` … `BC.AlphaRetarget.insertMembers_m117C` and the section "The
stack of materialized loans") and `Environment/HidingShapesActLift121.lean` (the wraps' facts
`Value.shrWrap_*_m121D` but `rlTrueCount`, `exists_shrWrapFresh_m121D`,
`shrWrapLoans_sub_m121D`), so that the post-phase walk, upstream of the realization pass, can use
them.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- **A shared-loan type wrapped around the source is absorbed by the index** (round m117C):
    if `w ≤ t` at `Α` and `γ` is below a member of `Α`, then `shared_loan γ w ≤ t` at `Α`
    (Subtype-SharedLoan-Subsumed). This is the field re-check of a shared loan materialized
    around a node of a descent state, from the state's own relation. -/
theorem Subtype.shrWrapSubsumed_m117C {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {γ δ : Option Lifetime} {w t : Ty} (hδ : δ ∈ Α) (hle : LftLe Γ γ δ)
    (h : Subtype D Δ Γ Α w t) : Subtype D Δ Γ Α (.shrLoan γ w) t :=
  SubtypeM.shrLoanSubsumed rfl (by simp) hδ hle h

/-- The trans-free form of `BC.Subtype.shrWrapSubsumed_m117C` (the form of a descent state's
    relation and rebuild). -/
theorem SubtypeTF.shrWrapSubsumed_m117C {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {γ δ : Option Lifetime} {w t : Ty} (hδ : δ ∈ Α) (hle : LftLe Γ γ δ)
    (h : SubtypeTF D Δ Γ Α w t) : SubtypeTF D Δ Γ Α (.shrLoan γ w) t :=
  .shrLoanSubsumed rfl rfl hδ hle h

/-- **A type is below itself under a shared loan, at every index** (Subtype-SharedLoan-Right):
    erasing a shared-loan type gives a subtype. -/
theorem Subtype.shrIntro_m117C {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (Α : LftSet)
    (β : Option Lifetime) (X : Ty) : Subtype D Δ Γ Α X (.shrLoan β X) :=
  SubtypeM.shrLoanRight rfl .refl

/-- **The type-level hide in the future of a mutable loan lowers the view, at every index**: the
    view with the stored future `X` is below the view with the stored future `shared_loan β X`. -/
theorem Subtype.mutLoanFutureErase_m117C {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (Α : LftSet)
    (α β : Option Lifetime) (X : Ty) :
    Subtype D Δ Γ Α (.mutLoan α X) (.mutLoan α (.shrLoan β X)) :=
  SubtypeM.mutLoan rfl rfl .refl (Subtype.shrIntro_m117C Α β X)

/-- **The indices stay aligned below a borrow or a reservation**: if every member of the
    derivation's index `Α` is dead or below a member of the value index `V`, and the current
    lifetime `α` is below the initial one `α₀`, the derivation's filtered index (at the current
    lifetime) retargets to the value's (at the initial lifetime). -/
theorem AlphaRetarget.filterLe_m117C {Γ : LftCtx} {Α V : LftSet} {α : Option Lifetime}
    {α₀ : Lifetime} (h : AlphaRetarget Γ Α V) (hle : LftLe Γ α (some α₀)) :
    AlphaRetarget Γ (LftSet.filterLe Γ α Α) (LftSet.filterLe Γ (some α₀) V) := by
  intro β hβ
  obtain ⟨hlive, hβα, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ
  rcases h γ hγ with hd | ⟨δ, hδ, hγδ⟩
  · exact Or.inl (hd.leDead hβγ)
  · exact Or.inr ⟨β, LftSet.mem_filterLe.mpr ⟨hlive, hβα.trans hle, δ, hδ, hβγ.trans hγδ⟩,
      LftLe.refl⟩

/-- **Materializing the members aligns the indices**: once every non-dead member of the
    derivation's index `Α` is a member of the extended value index `V'`, `Α` retargets to it. -/
theorem AlphaRetarget.insertMembers_m117C {Γ : LftCtx} {Α V' : LftSet}
    (h : ∀ γ ∈ Α, LftDead Γ γ ∨ γ ∈ V') : AlphaRetarget Γ Α V' :=
  AlphaRetarget.of_mem_or_dead fun γ hγ => (h γ hγ).symm

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ## The stack of materialized loans

The wraps of ACT-LIFT for a list `L` of (fresh loan id, lifetime) pairs: the value, its view, the
value index below, the LLBCα subtyping, the BC re-check and the alignment. -/

/-- Proof-only (round m117C): the node wrapped in the visible shared loans of `L`, outermost
    first. -/
def Value.shrWrap_m117C : List (LoanId × Option Lifetime) → Value → Value
  | [], w => w
  | (ℓ, γ) :: L, w => .shrLoan true ℓ γ (Value.shrWrap_m117C L w)

/-- Proof-only (round m117C): the view of the wrapped node. -/
def shrWrapTy_m117C : List (LoanId × Option Lifetime) → BC.Ty → BC.Ty
  | [], τ => τ
  | (_, γ) :: L, τ => .shrLoan γ (shrWrapTy_m117C L τ)

/-- Proof-only (round m117C): the value index below the wraps. -/
def shrWrapIdx_m117C : List (LoanId × Option Lifetime) → BC.LftSet → BC.LftSet
  | [], Α => Α
  | (_, γ) :: L, Α => shrWrapIdx_m117C L (insert γ Α)

/-- Proof-only (round m117C): the loan set below the wraps. -/
def shrWrapLoans_m117C : List (LoanId × Option Lifetime) → Finset LoanId → Finset LoanId
  | [], Λ => Λ
  | (ℓ, _) :: L, Λ => shrWrapLoans_m117C L (insert ℓ Λ)

/-- Proof-only (round m117C): the ids of `L` are pairwise distinct and fresh for `Λ`. -/
def shrWrapFresh_m117C : List (LoanId × Option Lifetime) → Finset LoanId → Prop
  | [], _ => True
  | (ℓ, _) :: L, Λ => ℓ ∉ Λ ∧ shrWrapFresh_m117C L (insert ℓ Λ)

theorem Value.shrWrap_toBC_m117C : ∀ (L : List (LoanId × Option Lifetime)) (w : Value),
    (Value.shrWrap_m117C L w).toBC = shrWrapTy_m117C L w.toBC
  | [], _ => rfl
  | (ℓ, γ) :: L, w => by
      simp only [Value.shrWrap_m117C, shrWrapTy_m117C, Value.toBC, Value.shrWrap_toBC_m117C L w]

/-- The index below the wraps holds the index above and every lifetime of `L`. -/
theorem mem_shrWrapIdx_m117C : ∀ (L : List (LoanId × Option Lifetime)) (Α : BC.LftSet)
    (γ : Option Lifetime), (γ ∈ Α ∨ ∃ p ∈ L, p.2 = γ) → γ ∈ shrWrapIdx_m117C L Α
  | [], _, _, h => by
      rcases h with h | ⟨p, hp, -⟩
      · exact h
      · cases hp
  | (ℓ, γ') :: L, Α, γ, h => by
      refine mem_shrWrapIdx_m117C L (insert γ' Α) γ ?_
      rcases h with h | ⟨p, hp, rfl⟩
      · exact .inl (Finset.mem_insert_of_mem h)
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact .inl (Finset.mem_insert_self _ _)
        · exact .inr ⟨p, hp, rfl⟩

/-- **The wraps are one LLBCα subtyping** (round m117C): if the node is a subtype of `w` at the
    index and loan set below the wraps, it is a subtype of the wrapped `w` above them
    (Subtype-SharedLoan-Right at each loan; the ids fresh and not loans of the node). -/
theorem Subtype.shrWrap_m117C {Δ : TyVarCtx} {Γ : BC.LftCtx} {N w : Value} :
    ∀ (L : List (LoanId × Option Lifetime)) (Α : BC.LftSet) (Λ : Finset LoanId),
      shrWrapFresh_m117C L Λ → (∀ p ∈ L, p.1 ∉ N.loanSet) →
      Subtype D Δ Γ (shrWrapIdx_m117C L Α) (shrWrapLoans_m117C L Λ) N w →
      Subtype D Δ Γ Α Λ N (Value.shrWrap_m117C L w)
  | [], _, _, _, _, h => h
  | (ℓ, γ) :: L, Α, Λ, hf, hn, h =>
      Subtype.shrLoanRight rfl rfl hf.1 (hn (ℓ, γ) List.mem_cons_self) (fun hv => by cases hv)
        (by
          simp only [if_true]
          exact Subtype.shrWrap_m117C L (insert γ Α) (insert ℓ Λ) hf.2
            (fun p hp => hn p (List.mem_cons_of_mem _ hp)) h)

/-- **The re-check of the wraps from the state's relation** (round m117C): if `τ ≤ t`
    (trans-free) at `Α` and every lifetime of `L` is below a member of `Α`, the wrapped view is
    below `t` at `Α` (Subtype-SharedLoan-Subsumed at each loan). -/
theorem shrWrapTy_subtypeTF_m117C {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {τ t : BC.Ty} (h : BC.SubtypeTF D Δ Γ Α τ t) :
    ∀ (L : List (LoanId × Option Lifetime)),
      (∀ p ∈ L, ∃ δ ∈ Α, BC.LftLe Γ p.2 δ) → BC.SubtypeTF D Δ Γ Α (shrWrapTy_m117C L τ) t
  | [], _ => h
  | (ℓ, γ) :: L, hL => by
      obtain ⟨δ, hδ, hle⟩ := hL (ℓ, γ) List.mem_cons_self
      exact BC.SubtypeTF.shrWrapSubsumed_m117C hδ hle
        (shrWrapTy_subtypeTF_m117C h L fun p hp => hL p (List.mem_cons_of_mem _ hp))

/-- **After the wraps the content's value index covers the derivation's filtered index** (round
    m117C): if every non-dead member of the derivation's index `Αn` is a lifetime of `L` and the
    current lifetime is below the initial one, `filterLe α Αn` retargets to the content's value
    index below the wraps. -/
theorem shrWrapIdx_align_m117C {Γ : BC.LftCtx} {Αn V : BC.LftSet} {α : Option Lifetime}
    {α₀ : Lifetime} (L : List (LoanId × Option Lifetime))
    (hL : ∀ γ ∈ Αn, BC.LftDead Γ γ ∨ ∃ p ∈ L, p.2 = γ) (hle : BC.LftLe Γ α (some α₀)) :
    BC.AlphaRetarget Γ (BC.LftSet.filterLe Γ α Αn)
      (BC.LftSet.filterLe Γ (some α₀) (shrWrapIdx_m117C L V)) :=
  BC.AlphaRetarget.filterLe_m117C
    (BC.AlphaRetarget.insertMembers_m117C fun γ hγ =>
      (hL γ hγ).imp id fun hp => mem_shrWrapIdx_m117C L V γ (.inr hp)) hle

/-! ## Unreserved loans, anchors, counts, freshness and well-formedness of the wraps (round m121D) -/

theorem Value.shrWrap_resFalseLoans_m121D (w : Value) :
    ∀ L : List (LoanId × Option Lifetime),
      (Value.shrWrap_m117C L w).resFalseLoans = w.resFalseLoans
  | [] => rfl
  | (ℓ, γ) :: L => by
      simp only [Value.shrWrap_m117C, Value.resFalseLoans]
      exact Value.shrWrap_resFalseLoans_m121D w L

theorem Value.shrWrap_anchorsDead_m121D (Γa : BC.LftCtx) (w : Value) :
    ∀ L : List (LoanId × Option Lifetime),
      (Value.shrWrap_m117C L w).AnchorsDead Γa ↔ w.AnchorsDead Γa
  | [] => Iff.rfl
  | (ℓ, γ) :: L => by
      simp only [Value.shrWrap_m117C, Value.AnchorsDead]
      exact Value.shrWrap_anchorsDead_m121D Γa w L

theorem Value.shrWrap_anchorsContained_m121D (Γa : BC.LftCtx) (w : Value) :
    ∀ L : List (LoanId × Option Lifetime),
      (Value.shrWrap_m117C L w).AnchorsContained Γa ↔ w.AnchorsContained Γa
  | [] => Iff.rfl
  | (ℓ, γ) :: L => by
      simp only [Value.shrWrap_m117C, Value.AnchorsContained]
      exact Value.shrWrap_anchorsContained_m121D Γa w L

theorem Value.shrWrap_openMbCount_m121D (w : Value) :
    ∀ L : List (LoanId × Option Lifetime),
      (Value.shrWrap_m117C L w).openMbCount = w.openMbCount
  | [] => rfl
  | (ℓ, γ) :: L => by
      simp only [Value.shrWrap_m117C, Value.openMbCount]
      exact Value.shrWrap_openMbCount_m121D w L

/-- Fresh, pairwise distinct loan ids for a list of lifetimes. -/
theorem exists_shrWrapFresh_m121D :
    ∀ (γs : List (Option Lifetime)) (Λ : Finset LoanId),
      ∃ L : List (LoanId × Option Lifetime), shrWrapFresh_m117C L Λ ∧ L.map Prod.snd = γs ∧
        ∀ p ∈ L, p.1 ∉ Λ
  | [], _ => ⟨[], trivial, rfl, fun p hp => by cases hp⟩
  | γ :: γs, Λ => by
      obtain ⟨ℓ, hℓ⟩ := exists_freshLoanSet Λ
      obtain ⟨L, hf, hmap, hout⟩ := exists_shrWrapFresh_m121D γs (insert ℓ Λ)
      refine ⟨(ℓ, γ) :: L, ⟨hℓ, hf⟩, by simp [hmap], fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hℓ
      · exact fun h => hout p hp (Finset.mem_insert_of_mem h)

theorem shrWrapLoans_sub_m121D :
    ∀ (L : List (LoanId × Option Lifetime)) (Λ : Finset LoanId), Λ ⊆ shrWrapLoans_m117C L Λ
  | [], _ => fun _ h => h
  | (ℓ, _) :: L, Λ =>
      (Finset.subset_insert ℓ Λ).trans (shrWrapLoans_sub_m121D L (insert ℓ Λ))

/-- **The wraps of a well-formed node are well formed** (visible loans). -/
theorem Value.shrWrap_wf_m121D {Δ : TyVarCtx} {Γ : BC.LftCtx} {w : Value} :
    ∀ (L : List (LoanId × Option Lifetime)) (V : BC.LftSet),
      w.WellFormed D Δ Γ (shrWrapIdx_m117C L V) → (Value.shrWrap_m117C L w).WellFormed D Δ Γ V
  | [], _, h => h
  | (ℓ, γ) :: L, V, h => by
      refine ⟨fun hf => Bool.noConfusion hf, ?_⟩
      simpa only [if_true] using Value.shrWrap_wf_m121D L (insert γ V) h

/-- **The wraps of a valid node are valid** when their lifetimes are. -/
theorem Value.shrWrap_valid_m121D {Γ : BC.LftCtx} {w : Value} :
    ∀ (L : List (LoanId × Option Lifetime)), (∀ p ∈ L, BC.LftValid Γ p.2) →
      w.AllValidLifetimes Γ → (Value.shrWrap_m117C L w).AllValidLifetimes Γ
  | [], _, h => h
  | (ℓ, γ) :: L, hL, h =>
      ⟨hL (ℓ, γ) List.mem_cons_self,
        Value.shrWrap_valid_m121D L (fun p hp => hL p (List.mem_cons_of_mem _ hp)) h⟩

end BorrowCheck.LLBCA

end
