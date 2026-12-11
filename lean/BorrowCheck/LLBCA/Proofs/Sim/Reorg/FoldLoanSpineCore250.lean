module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldHval
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldRelax
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRight
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldAnchorPath
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.PathInversion
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.LoanSpineCross
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActNorm
public import BorrowCheck.BC.Proofs.EndableFolded

/-!
# Loan paths of a folded value's field: the low kit (round m250A, moved unchanged)

Moved (names, namespaces, statements and proofs unchanged) from `Reorg/FoldPassLoanSpine.lean`
(the BC side: `BC.Ty.LoanAtFP`, `BC.Ty.LoanReplaceFP`, `BC.LoanCongrFP`,
`BC.SubtypeTF.loanPath_inv_FP`, …; the LLBCα side: `Value.SLPathFP` with `loanSpine`, `read_toBC`,
`write_toBC`, …) and from `Reorg/FoldPassNormLoan.lean` (`Value.SLPathFP.hardInit_strict`), so that
the field descent (`Reorg/FoldFieldDesc.lean`) and DEAD-RIGHT-F along it lie BELOW the End exit's
walk (`Reorg/EndLifetimes/ExitLive.lean`), which restates its residue old #13 on the descent's
outcome (m246C's plan X0). The two source files import this one; nothing else changed.

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- `τ` reads `u` at the path `P` through boxes, tuples, constructor values, mutable-borrow
    currents, and the contents of mutable and shared loans. -/
inductive Ty.LoanAtFP : Ty → PathElems → Ty → Prop
  | nil {τ : Ty} : Ty.LoanAtFP τ [] τ
  | box {τ u : Ty} {P : PathElems} :
      Ty.LoanAtFP τ P u → Ty.LoanAtFP (.box τ) (.deref :: P) u
  | tuple {τs : List Ty} {i : Nat} {τ u : Ty} {P : PathElems} :
      τs[i]? = some τ → Ty.LoanAtFP τ P u → Ty.LoanAtFP (.tuple τs) (.field i :: P) u
  | cons {T : String} {n : Nat} {τs υs : List Ty} {k : Nat} {υ u : Ty} {P : PathElems} :
      υs[k]? = some υ → Ty.LoanAtFP υ P u →
      Ty.LoanAtFP (.cons T n τs υs) (.field k :: P) u
  | mutBorrow {α : Option LftVar} {τ_p τ_c u : Ty} {P : PathElems} :
      Ty.LoanAtFP τ_c P u → Ty.LoanAtFP (.mutBorrow α τ_p τ_c) (.deref :: P) u
  | mutLoan {α : Option LftVar} {τ u : Ty} {P : PathElems} :
      Ty.LoanAtFP τ P u → Ty.LoanAtFP (.mutLoan α τ) (.loan :: P) u
  | shrLoan {α : Option LftVar} {τ u : Ty} {P : PathElems} :
      Ty.LoanAtFP τ P u → Ty.LoanAtFP (.shrLoan α τ) (.loan :: P) u
  /-- The first branch of an if-then-else type, encoded as its field `0`. -/
  | ite0 {s : SymbolicId} {τ₀ τ₁ u : Ty} {P : PathElems} :
      Ty.LoanAtFP τ₀ P u → Ty.LoanAtFP (.ifThenElse s τ₀ τ₁) (.field 0 :: P) u
  /-- The second branch of an if-then-else type, encoded as its field `1`. -/
  | ite1 {s : SymbolicId} {τ₀ τ₁ u : Ty} {P : PathElems} :
      Ty.LoanAtFP τ₁ P u → Ty.LoanAtFP (.ifThenElse s τ₀ τ₁) (.field 1 :: P) u
  /-- Merge m638: the field `k` of the variant `n` of a set of variants, encoded as the fields
      `n` then `k` (the variant is named, so the read stays deterministic). -/
  | variants {T : String} {τs : List Ty} {V : List (Option (List Ty))} {n : Nat}
      {υs : List Ty} {k : Nat} {υ u : Ty} {P : PathElems} :
      Variants.lookup V n = some υs → υs[k]? = some υ → Ty.LoanAtFP υ P u →
      Ty.LoanAtFP (.variants T τs V) (.field n :: .field k :: P) u

/-- `σ'` is `σ` with its node `u` at the path `P` (`Ty.LoanAtFP`) replaced by `w`. -/
inductive Ty.LoanReplaceFP : Ty → PathElems → Ty → Ty → Ty → Prop
  | nil {σ w : Ty} : Ty.LoanReplaceFP σ [] σ w w
  | box {τ τ' u w : Ty} {P : PathElems} :
      Ty.LoanReplaceFP τ P u w τ' → Ty.LoanReplaceFP (.box τ) (.deref :: P) u w (.box τ')
  | tuple {τs : List Ty} {i : Nat} {τ τ' u w : Ty} {P : PathElems} :
      τs[i]? = some τ → Ty.LoanReplaceFP τ P u w τ' →
      Ty.LoanReplaceFP (.tuple τs) (.field i :: P) u w (.tuple (τs.set i τ'))
  | cons {T : String} {n : Nat} {τs υs : List Ty} {k : Nat} {υ υ' u w : Ty}
      {P : PathElems} :
      υs[k]? = some υ → Ty.LoanReplaceFP υ P u w υ' →
      Ty.LoanReplaceFP (.cons T n τs υs) (.field k :: P) u w (.cons T n τs (υs.set k υ'))
  | mutBorrow {α : Option LftVar} {τ_p τ_c τ'_c u w : Ty} {P : PathElems} :
      Ty.LoanReplaceFP τ_c P u w τ'_c →
      Ty.LoanReplaceFP (.mutBorrow α τ_p τ_c) (.deref :: P) u w (.mutBorrow α τ_p τ'_c)
  | mutLoan {α : Option LftVar} {τ τ' u w : Ty} {P : PathElems} :
      Ty.LoanReplaceFP τ P u w τ' →
      Ty.LoanReplaceFP (.mutLoan α τ) (.loan :: P) u w (.mutLoan α τ')
  | shrLoan {α : Option LftVar} {τ τ' u w : Ty} {P : PathElems} :
      Ty.LoanReplaceFP τ P u w τ' →
      Ty.LoanReplaceFP (.shrLoan α τ) (.loan :: P) u w (.shrLoan α τ')
  | ite0 {s : SymbolicId} {τ₀ τ₀' τ₁ u w : Ty} {P : PathElems} :
      Ty.LoanReplaceFP τ₀ P u w τ₀' →
      Ty.LoanReplaceFP (.ifThenElse s τ₀ τ₁) (.field 0 :: P) u w (.ifThenElse s τ₀' τ₁)
  | ite1 {s : SymbolicId} {τ₀ τ₁ τ₁' u w : Ty} {P : PathElems} :
      Ty.LoanReplaceFP τ₁ P u w τ₁' →
      Ty.LoanReplaceFP (.ifThenElse s τ₀ τ₁) (.field 1 :: P) u w (.ifThenElse s τ₀ τ₁')
  /-- Merge m638: the field `k` of the variant `n` of a set of variants (`Ty.LoanAtFP.variants`). -/
  | variants {T : String} {τs : List Ty} {V : List (Option (List Ty))} {n : Nat}
      {υs : List Ty} {k : Nat} {υ υ' u w : Ty} {P : PathElems} :
      Variants.lookup V n = some υs → υs[k]? = some υ → Ty.LoanReplaceFP υ P u w υ' →
      Ty.LoanReplaceFP (.variants T τs V) (.field n :: .field k :: P) u w
        (.variants T τs (V.set n (some (υs.set k υ'))))

/-- The empty path reads the value itself. -/
theorem Ty.LoanAtFP.nil_inv {τ m : Ty} (h : Ty.LoanAtFP τ [] m) : m = τ := by
  cases h
  rfl

/-- A path through loans reads a type whose lifetimes are lifetimes of its source. -/
theorem Ty.LoanAtFP.lifetimes_subset : ∀ {τ R m}, Ty.LoanAtFP τ R m →
    m.lifetimes ⊆ τ.lifetimes := by
  intro τ R m h
  induction h with
  | nil => exact Finset.Subset.refl _
  | box _ ih => simpa only [Ty.lifetimes] using ih
  | @tuple τs i τ u P hget _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes]
      exact (mem_foldl_union _ _ _ _).mpr (.inr ⟨τ, List.mem_of_getElem? hget, hx⟩)
  | @cons T n τs υs k υ u P hget _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes]
      exact (mem_foldl_union _ _ _ _).mpr (.inr ⟨υ, List.mem_of_getElem? hget, hx⟩)
  | mutBorrow _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | mutLoan _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | shrLoan _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | ite0 _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inl hx
  | ite1 _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | variants hl hk _ ih =>
      exact ih.trans fun x hx => Ty.mem_lifetimes_variants.mpr
        ⟨_, Variants.lookup_mem hl, _, List.mem_of_getElem? hk, hx⟩

/-- Validity descends along a path through loans. -/
theorem Ty.LoanAtFP.allValid {Γ : LftCtx} {τ u : Ty} {R : PathElems}
    (h : Ty.LoanAtFP τ R u) (hv : Ty.ValidLifetimes Γ τ) :
    Ty.ValidLifetimes Γ u := by
  induction h with
  | nil => exact hv
  | box _ ih => exact ih (Ty.ValidLifetimes_box.mp hv)
  | tuple hget _ ih =>
      exact ih (Ty.ValidLifetimes_tuple.mp hv _ (List.mem_of_getElem? hget))
  | cons hget _ ih =>
      exact ih (Ty.ValidLifetimes_cons.mp hv _ (List.mem_of_getElem? hget))
  | mutBorrow _ ih => exact ih (Ty.ValidLifetimes_mutBorrow.mp hv).2.2
  | mutLoan _ ih => exact ih (Ty.ValidLifetimes_mutLoan.mp hv).2
  | shrLoan _ ih => exact ih (Ty.ValidLifetimes_shrLoan.mp hv).2
  | ite0 _ ih => exact ih (Ty.ValidLifetimes_ifThenElse.mp hv).1
  | ite1 _ ih => exact ih (Ty.ValidLifetimes_ifThenElse.mp hv).2
  | variants hl hk _ ih =>
      exact ih (Ty.ValidLifetimes_variants.mp hv _ (Variants.lookup_mem hl) _
        (List.mem_of_getElem? hk))

/-- Well-formedness descends along a path through loans. -/
theorem Ty.LoanAtFP.wellFormed {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {u R m}, Ty.LoanAtFP u R m → u.WellFormed D Δ → m.WellFormed D Δ := by
  intro u R m h
  induction h with
  | nil => exact id
  | box _ ih => exact fun hw => ih (Ty.WellFormed.box_iff.mp hw)
  | tuple hget _ ih =>
      exact fun hw => ih (Ty.WellFormed.tuple_iff.mp hw _ (List.mem_of_getElem? hget))
  | cons hget _ ih =>
      exact fun hw => ih ((Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.mem_of_getElem? hget))
  | mutBorrow _ ih => exact fun hw => ih (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1
  | mutLoan _ ih => exact fun hw => ih (Ty.WellFormed.mutLoan_iff.mp hw).1
  | shrLoan _ ih => exact fun hw => ih (Ty.WellFormed.shrLoan_iff.mp hw).1
  | ite0 _ ih => exact fun hw => ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.1
  | ite1 _ ih => exact fun hw => ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.2
  | variants hl hk _ ih =>
      exact fun hw => by
        obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hk
        exact ih ((Ty.WellFormed.variants_inv hw).2 _ _ hl _ hk')

/-- **A trans-free subtyping decomposed by congruences along a path through loans**:
    `LoanCongrFP Γ Α σ τ P u t Α'` — `σ` and `τ` follow `P` to `u` and `t`, every node strictly
    above is related by its congruence rule (Subtype-Box, -MutableBorrow, -Tuple, -Cons,
    -MutableLoan, -SharedLoan; siblings related at the node's index), and `u ≤ t` at the index
    `Α'` reached (filtered at a borrow by the source's view, grown at a shared loan by the target's
    lifetime). -/
inductive LoanCongrFP (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    LftSet → Ty → Ty → PathElems → Ty → Ty → LftSet → Prop
  | nil {Α : LftSet} {σ τ : Ty} :
      SubtypeTF D Δ Γ Α σ τ → LoanCongrFP D Δ Γ Α σ τ [] σ τ Α
  | box {Α Α' : LftSet} {σ τ u t : Ty} {P : PathElems} :
      LoanCongrFP D Δ Γ Α σ τ P u t Α' →
      LoanCongrFP D Δ Γ Α (.box σ) (.box τ) (.deref :: P) u t Α'
  | mutBorrow {Α Α' : LftSet} {α β : Option Lifetime} {τ_p τ'_p σ τ u t : Ty}
      {P : PathElems} :
      LftGe Γ α β → SubtypeTF D Δ Γ ∅ τ'_p τ_p → Ty.WellFormed D Δ τ'_p →
      LoanCongrFP D Δ Γ (LftSet.filterLe Γ α Α) σ τ P u t Α' →
      LoanCongrFP D Δ Γ Α (.mutBorrow α τ_p σ) (.mutBorrow β τ'_p τ) (.deref :: P) u t Α'
  | tuple {Α Α' : LftSet} {τs τs' : List Ty} {i : Nat} {σ τ u t : Ty} {P : PathElems} :
      τs[i]? = some σ → τs'[i]? = some τ → (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), SubtypeTF D Δ Γ Α τs[j] τs'[j]) →
      LoanCongrFP D Δ Γ Α σ τ P u t Α' →
      LoanCongrFP D Δ Γ Α (.tuple τs) (.tuple τs') (.field i :: P) u t Α'
  | cons {Α Α' : LftSet} {T : String} {n : Nat} {τs τs' υs υs' : List Ty} {k : Nat}
      {σ τ u t : Ty} {P : PathElems} :
      υs[k]? = some σ → υs'[k]? = some τ → (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlen : υs.length = υs'.length) →
      (∀ j (hj : j < υs.length), SubtypeTF D Δ Γ Α υs[j] υs'[j]) →
      (∀ j (hj : j < τs'.length), Ty.WellFormed D Δ τs'[j]) →
      LoanCongrFP D Δ Γ Α σ τ P u t Α' →
      LoanCongrFP D Δ Γ Α (.cons T n τs υs) (.cons T n τs' υs') (.field k :: P) u t Α'
  | mutLoan {Α Α' : LftSet} {α β : Option Lifetime} {σ τ u t : Ty} {P : PathElems} :
      LftLe Γ α β → LoanCongrFP D Δ Γ Α σ τ P u t Α' →
      LoanCongrFP D Δ Γ Α (.mutLoan α σ) (.mutLoan β τ) (.loan :: P) u t Α'
  | shrLoan {Α Α' : LftSet} {α β : Option Lifetime} {σ τ u t : Ty} {P : PathElems} :
      LftLe Γ α β → LoanCongrFP D Δ Γ (insert β Α) σ τ P u t Α' →
      LoanCongrFP D Δ Γ Α (.shrLoan α σ) (.shrLoan β τ) (.loan :: P) u t Α'
  | ite0 {Α Α' : LftSet} {s : SymbolicId} {σ₀ σ₁ τ₀ τ₁ u t : Ty} {P : PathElems} :
      SubtypeTF D Δ Γ Α σ₁ τ₁ → LoanCongrFP D Δ Γ Α σ₀ τ₀ P u t Α' →
      LoanCongrFP D Δ Γ Α (.ifThenElse s σ₀ σ₁) (.ifThenElse s τ₀ τ₁) (.field 0 :: P) u t Α'
  | ite1 {Α Α' : LftSet} {s : SymbolicId} {σ₀ σ₁ τ₀ τ₁ u t : Ty} {P : PathElems} :
      SubtypeTF D Δ Γ Α σ₀ τ₀ → LoanCongrFP D Δ Γ Α σ₁ τ₁ P u t Α' →
      LoanCongrFP D Δ Γ Α (.ifThenElse s σ₀ σ₁) (.ifThenElse s τ₀ τ₁) (.field 1 :: P) u t Α'
  /-- Merge m638: Subtype-Variants at a field of a present variant; the rebuild of the set of
      variants from any field below the target's field is recorded. -/
  | variants {Α Α' : LftSet} {T : String} {τs τs' : List Ty} {V V' : List (Option (List Ty))}
      {n : Nat} {υs υs' : List Ty} {k : Nat} {σ τ u t : Ty} {P : PathElems} :
      (Ty.variants T τs V).WellFormed D Δ →
      SubtypeTF D Δ Γ Α (.variants T τs V) (.variants T τs' V') →
      Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
      υs[k]? = some σ → υs'[k]? = some τ →
      (∀ σ', SubtypeTF D Δ Γ Α σ' τ →
        SubtypeTF D Δ Γ Α (.variants T τs (V.set n (some (υs.set k σ')))) (.variants T τs' V')) →
      LoanCongrFP D Δ Γ Α σ τ P u t Α' →
      LoanCongrFP D Δ Γ Α (.variants T τs V) (.variants T τs' V') (.field n :: .field k :: P) u t
        Α'

/-- The congruence premises at a loan node (Subtype-MutableLoan, Subtype-SharedLoan). -/
def LoanNodeCongrFP (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (σ τ : Ty) :
    Prop :=
  (∃ (α β : Option Lifetime) (σ₂ τ₂ : Ty), σ = .mutLoan α σ₂ ∧ τ = .mutLoan β τ₂ ∧
    LftLe Γ α β ∧ SubtypeTF D Δ Γ Α σ₂ τ₂) ∨
  (∃ (α β : Option Lifetime) (σ₂ τ₂ : Ty), σ = .shrLoan α σ₂ ∧ τ = .shrLoan β τ₂ ∧
    LftLe Γ α β ∧ SubtypeTF D Δ Γ (insert β Α) σ₂ τ₂)

/-- **The one-sided residue**: below a congruent prefix `P₁` of `P`, the two loan nodes at `P₁`
    are related (`LoanCongrFP` at `P₁` ends with their subtyping) but not by their congruence
    premises: only by Subtype-SharedLoan-Subsumed, Subtype-*Loan-Dead-Left, Subtype-*Loan-Right
    or Subtype-MutableLoan-RightForget; or (merge with `main`) the two mutable borrows at `P₁`
    are related only by Subtype-MutableBorrow-Dead-Right (`SubtypeTF.OnlyDeadRight`). -/
def LoanOneSidedFP (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (σ τ : Ty)
    (P : PathElems) : Prop :=
  ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (Α₁ : LftSet) (σ₁ τ₁ : Ty),
    P = P₁ ++ e :: P₂ ∧ LoanCongrFP D Δ Γ Α σ τ P₁ σ₁ τ₁ Α₁ ∧
    ((e = .loan ∧ ¬ LoanNodeCongrFP D Δ Γ Α₁ σ₁ τ₁) ∨
      (e = .deref ∧ ∃ (α β : Option Lifetime) (τ_p τ_c τ'_p τ'_c : Ty),
        σ₁ = .mutBorrow α τ_p τ_c ∧ τ₁ = .mutBorrow β τ'_p τ'_c ∧
        SubtypeTF.OnlyDeadRight D Δ Γ Α₁ α β τ_p τ_c τ'_p τ'_c) ∨
      ((∃ m, e = .field m) ∧
        (((∃ T τs V, σ₁ = .variants T τs V) ∧ ∀ T τs V, τ₁ ≠ .variants T τs V) ∨
          ((∀ T τs V, σ₁ ≠ .variants T τs V) ∧ ∃ T τs V, τ₁ = .variants T τs V))))

namespace LoanCongrFP

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- The leaf of a congruent decomposition. -/
theorem leaf {Α Α' : LftSet} {σ τ u t : Ty} {P : PathElems}
    (h : LoanCongrFP D Δ Γ Α σ τ P u t Α') : SubtypeTF D Δ Γ Α' u t := by
  induction h with
  | nil h => exact h
  | box _ ih => exact ih
  | mutBorrow _ _ _ _ ih => exact ih
  | tuple _ _ _ _ _ ih => exact ih
  | cons _ _ _ _ _ _ _ _ ih => exact ih
  | mutLoan _ _ ih => exact ih
  | shrLoan _ _ ih => exact ih
  | ite0 _ _ ih => exact ih
  | ite1 _ _ ih => exact ih
  | variants _ _ _ _ _ _ _ _ ih => exact ih

/-- The target follows the path. -/
theorem tgt {Α Α' : LftSet} {σ τ u t : Ty} {P : PathElems}
    (h : LoanCongrFP D Δ Γ Α σ τ P u t Α') : Ty.LoanAtFP τ P t := by
  induction h with
  | nil _ => exact .nil
  | box _ ih => exact .box ih
  | mutBorrow _ _ _ _ ih => exact .mutBorrow ih
  | tuple _ hget' _ _ _ ih => exact .tuple hget' ih
  | cons _ hget' _ _ _ _ _ _ ih => exact .cons hget' ih
  | mutLoan _ _ ih => exact .mutLoan ih
  | shrLoan _ _ ih => exact .shrLoan ih
  | ite0 _ _ ih => exact .ite0 ih
  | ite1 _ _ ih => exact .ite1 ih
  | variants _ _ _ hl' _ hk' _ _ ih => exact .variants hl' hk' ih

/-- **The replacement congruence**: replacing the source's leaf by any subtype of the target's
    leaf at the reached index keeps the subtyping. -/
theorem replace {Α Α' : LftSet} {σ τ u t : Ty} {P : PathElems}
    (h : LoanCongrFP D Δ Γ Α σ τ P u t Α') :
    ∀ {w σ'}, Ty.LoanReplaceFP σ P u w σ' → SubtypeTF D Δ Γ Α' w t →
      SubtypeTF D Δ Γ Α σ' τ := by
  induction h with
  | nil _ =>
      intro w σ' hr hw
      cases hr
      exact hw
  | box _ ih =>
      intro w σ' hr hw
      cases hr with
      | box hr' => exact .box rfl rfl (ih hr' hw)
  | mutBorrow hge hp hwf _ ih =>
      intro w σ' hr hw
      cases hr with
      | mutBorrow hr' => exact .mutBorrow rfl rfl hge hp (ih hr' hw) hwf
  | @tuple Α Α' τs τs' i σ₀ τ₀ u t P hget hget' hlen hall _ ih =>
      intro w σ' hr hw
      cases hr with
      | @tuple _ _ σ₁ σ₁' _ _ _ hg hr' =>
          rw [hget] at hg
          cases hg
          refine .tuple rfl rfl (by simpa using hlen) fun j hj => ?_
          have hj' : j < τs.length := by simpa using hj
          by_cases hji : j = i
          · subst hji
            have e₁ : τs'[j]'(hlen ▸ hj') = τ₀ := (List.getElem?_eq_some_iff.mp hget').2
            simp only [List.getElem_set_self, e₁]
            exact ih hr' hw
          · simp only [List.getElem_set_ne (Ne.symm hji)]
            exact hall j hj'
  | @cons Α Α' T n τs τs' υs υs' k σ₀ τ₀ u t P hget hget' hlenτ hcomp hlen hall hwf _ ih =>
      intro w σ' hr hw
      cases hr with
      | @cons _ _ _ _ _ σ₁ σ₁' _ _ _ hg hr' =>
          rw [hget] at hg
          cases hg
          refine .cons rfl rfl hlenτ hcomp (by simpa using hlen) (fun j hj => ?_) hwf
          have hj' : j < υs.length := by simpa using hj
          by_cases hjk : j = k
          · subst hjk
            have e₁ : υs'[j]'(hlen ▸ hj') = τ₀ := (List.getElem?_eq_some_iff.mp hget').2
            simp only [List.getElem_set_self, e₁]
            exact ih hr' hw
          · simp only [List.getElem_set_ne (Ne.symm hjk)]
            exact hall j hj'
  | mutLoan hle _ ih =>
      intro w σ' hr hw
      cases hr with
      | mutLoan hr' => exact .mutLoan rfl rfl hle (ih hr' hw)
  | shrLoan hle _ ih =>
      intro w σ' hr hw
      cases hr with
      | shrLoan hr' => exact .shrLoan rfl rfl hle (ih hr' hw)
  | ite0 h₁ _ ih =>
      intro w σ' hr hw
      cases hr with
      | ite0 hr' => exact .ifThenElse rfl rfl (ih hr' hw) h₁
  | ite1 h₀ _ ih =>
      intro w σ' hr hw
      cases hr with
      | ite1 hr' => exact .ifThenElse rfl rfl h₀ (ih hr' hw)
  | variants _ _ hl _ hk _ hreb _ ih =>
      intro w σ' hr hw
      cases hr with
      | variants hl₀ hk₀ hr' =>
          rw [hl] at hl₀
          cases hl₀
          rw [hk] at hk₀
          cases hk₀
          exact hreb _ (ih hr' hw)

/-- **A shared loan of the source crossed by a congruent decomposition is below the target's**
    shared loan at the same position (Subtype-SharedLoan: `α ≤ β`). -/
theorem shrLoan_upper {Α Α' : LftSet} {σ τ u t : Ty} {P : PathElems}
    (h : LoanCongrFP D Δ Γ Α σ τ P u t Α') :
    ∀ (P₁ P₂ : PathElems) (α : Option Lifetime) (σ₂ : Ty), P = P₁ ++ .loan :: P₂ →
      Ty.LoanAtFP σ P₁ (.shrLoan α σ₂) →
      ∃ (β : Option Lifetime) (τ₂ : Ty), LftLe Γ α β ∧ Ty.LoanAtFP τ P₁ (.shrLoan β τ₂) := by
  induction h with
  | nil _ =>
      intro P₁ P₂ α σ₂ hP _
      simp at hP
  | box _ ih =>
      intro P₁ P₂ α σ₂ hP hr
      cases P₁ with
      | nil => cases hr
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hr with
          | box hr' =>
              obtain ⟨β, τ₂, hle, ht⟩ := ih P₁ P₂ α σ₂ hP hr'
              exact ⟨β, τ₂, hle, .box ht⟩
  | mutBorrow _ _ _ _ ih =>
      intro P₁ P₂ α σ₂ hP hr
      cases P₁ with
      | nil => cases hr
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hr with
          | mutBorrow hr' =>
              obtain ⟨β, τ₂, hle, ht⟩ := ih P₁ P₂ α σ₂ hP hr'
              exact ⟨β, τ₂, hle, .mutBorrow ht⟩
  | tuple hget hget' _ _ _ ih =>
      intro P₁ P₂ α σ₂ hP hr
      cases P₁ with
      | nil => cases hr
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hr with
          | tuple hg hr' =>
              rw [hget] at hg
              cases hg
              obtain ⟨β, τ₂, hle, ht⟩ := ih P₁ P₂ α σ₂ hP hr'
              exact ⟨β, τ₂, hle, .tuple hget' ht⟩
  | cons hget hget' _ _ _ _ _ _ ih =>
      intro P₁ P₂ α σ₂ hP hr
      cases P₁ with
      | nil => cases hr
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hr with
          | cons hg hr' =>
              rw [hget] at hg
              cases hg
              obtain ⟨β, τ₂, hle, ht⟩ := ih P₁ P₂ α σ₂ hP hr'
              exact ⟨β, τ₂, hle, .cons hget' ht⟩
  | mutLoan _ _ ih =>
      intro P₁ P₂ α σ₂ hP hr
      cases P₁ with
      | nil => cases hr
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hr with
          | mutLoan hr' =>
              obtain ⟨β, τ₂, hle, ht⟩ := ih P₁ P₂ α σ₂ hP hr'
              exact ⟨β, τ₂, hle, .mutLoan ht⟩
  | ite0 _ _ ih =>
      intro P₁ P₂ α σ₂ hP hr
      cases P₁ with
      | nil => cases hr
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hr with
          | ite0 hr' =>
              obtain ⟨β, τ₂, hle, ht⟩ := ih P₁ P₂ α σ₂ hP hr'
              exact ⟨β, τ₂, hle, .ite0 ht⟩
  | ite1 _ _ ih =>
      intro P₁ P₂ α σ₂ hP hr
      cases P₁ with
      | nil => cases hr
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hr with
          | ite1 hr' =>
              obtain ⟨β, τ₂, hle, ht⟩ := ih P₁ P₂ α σ₂ hP hr'
              exact ⟨β, τ₂, hle, .ite1 ht⟩
  | variants _ _ hl hl' hk hk' _ _ ih =>
      intro P₁ P₂ α σ₂ hP hr
      cases P₁ with
      | nil => cases hr
      | cons e₁ P₁ =>
          cases P₁ with
          | nil => cases hr
          | cons e₂ P₁ =>
              simp only [List.cons_append, List.cons.injEq] at hP
              obtain ⟨rfl, rfl, hP⟩ := hP
              cases hr with
              | variants hg hgk hr' =>
                  rw [hl] at hg
                  cases hg
                  rw [hk] at hgk
                  cases hgk
                  obtain ⟨β, τ₂, hle, ht⟩ := ih P₁ P₂ α σ₂ hP hr'
                  exact ⟨β, τ₂, hle, .variants hl' hk' ht⟩
  | @shrLoan Α Α' α' β' σ₀ τ₀ u t P hle _ ih =>
      intro P₁ P₂ α σ₂ hP hr
      cases P₁ with
      | nil =>
          simp only [List.nil_append, List.cons.injEq, true_and] at hP
          subst hP
          have he := hr.nil_inv
          simp only [Ty.shrLoan.injEq] at he
          obtain ⟨e0, rfl⟩ := he
          have e0' := congrArg LftVar.toFree? e0
          simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
          subst e0'
          exact ⟨β', τ₀, hle, .nil⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hr with
          | shrLoan hr' =>
              obtain ⟨β, τ₂, hle, ht⟩ := ih P₁ P₂ α σ₂ hP hr'
              exact ⟨β, τ₂, hle, .shrLoan ht⟩

end LoanCongrFP

/-! ### Merge m638: a set of variants with one field of a present variant replaced -/

/-- **Subtype-Variants after a field replacement** (trans-free, round m638A): a set of variants
    below a set of variants stays below it when a field of a present variant is replaced by a
    type below the target's field. -/
theorem SubtypeTF.variants_setField_m638 {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    (hD : D.WellFormed) {T : String} {τs τs' : List Ty} {V V' : List (Option (List Ty))}
    {n : Nat} {υs υs' : List Ty} {k : Nat} {σ' : Ty}
    (hwf : (Ty.variants T τs V).WellFormed D Δ)
    (h : SubtypeTF D Δ Γ Α (.variants T τs V) (.variants T τs' V'))
    (hl : Variants.lookup V n = some υs) (hl' : Variants.lookup V' n = some υs')
    (hk : k < υs.length) (hσ : ∀ hk' : k < υs'.length, SubtypeTF D Δ Γ Α σ' υs'[k]) :
    SubtypeTF D Δ Γ Α (.variants T τs (V.set n (some (υs.set k σ')))) (.variants T τs' V') := by
  obtain ⟨hcore, hnone, hlen, hall⟩ : Subtype D Δ Γ Α (.variants T τs V) (.variants T τs' V') ∧
      (∀ m, Variants.lookup V m ≠ none → Variants.lookup V' m ≠ none) ∧
      (∀ m μs μs', Variants.lookup V m = some μs ∧ Variants.lookup V' m = some μs' →
        μs.length = μs'.length) ∧
      (∀ m μs μs', Variants.lookup V m = some μs ∧ Variants.lookup V' m = some μs' →
        ∀ j (hj : j < μs.length) (hj' : j < μs'.length), SubtypeTF D Δ Γ Α μs[j] μs'[j]) := by
    cases h with
    | refl he =>
        simp only [Ty.variants.injEq, true_and] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨.refl, fun _ hm => hm, fun m μs μs' ⟨h1, h2⟩ => ?_,
          fun m μs μs' ⟨h1, h2⟩ j _ _ => ?_⟩
        · rw [h1] at h2
          cases h2
          rfl
        · rw [h1] at h2
          cases h2
          exact .refl rfl
    | variants h0 h1 hc hn hle hf =>
        cases h0
        cases h1
        exact ⟨hc, hn, hle, hf⟩
    | _ =>
        subst_vars
        simp only [reduceCtorEq] at *
  have hnV : n < V.length := Variants.lt_length_of_lookup hl
  have hlen₀ := hlen n υs υs' ⟨hl, hl'⟩
  have hnone' : ∀ m, Variants.lookup (V.set n (some (υs.set k σ'))) m ≠ none →
      Variants.lookup V' m ≠ none := by
    intro m hm
    by_cases hmn : m = n
    · subst hmn
      rw [hl']
      exact Option.some_ne_none _
    · rw [Variants.lookup_set_ne hmn] at hm
      exact hnone m hm
  have hlen' : ∀ m μs μs', Variants.lookup (V.set n (some (υs.set k σ'))) m = some μs ∧
      Variants.lookup V' m = some μs' → μs.length = μs'.length := by
    rintro m μs μs' ⟨h1, h2⟩
    by_cases hmn : m = n
    · subst hmn
      rw [Variants.lookup_set_self hnV] at h1
      rw [hl'] at h2
      cases h1
      cases h2
      simpa using hlen₀
    · rw [Variants.lookup_set_ne hmn] at h1
      exact hlen m μs μs' ⟨h1, h2⟩
  have hall' : ∀ m μs μs', Variants.lookup (V.set n (some (υs.set k σ'))) m = some μs ∧
      Variants.lookup V' m = some μs' →
        ∀ j (hj : j < μs.length) (hj' : j < μs'.length), SubtypeTF D Δ Γ Α μs[j] μs'[j] := by
    rintro m μs μs' ⟨h1, h2⟩ j hj hj'
    by_cases hmn : m = n
    · subst hmn
      rw [Variants.lookup_set_self hnV] at h1
      rw [hl'] at h2
      cases h1
      cases h2
      by_cases hjk : j = k
      · subst hjk
        simp only [List.getElem_set_self]
        exact hσ hj'
      · simp only [List.getElem_set_ne (Ne.symm hjk)]
        exact hall m υs υs' ⟨hl, hl'⟩ j (by simpa using hj) hj'
    · rw [Variants.lookup_set_ne hmn] at h1
      exact hall m μs μs' ⟨h1, h2⟩ j hj hj'
  have hw' := hcore.wf_fwd hD hwf
  obtain ⟨-, ⟨T_d, hd, hτlen, hVlen', hflen, hfcompat⟩, -⟩ :=
    Ty.WellFormedL.variants_iff.mp hw'.toL
  obtain ⟨-, ⟨T_d₀, hd₀, -, hVlen₀, -, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hwf.toL
  obtain rfl := hd₀.unique hd
  obtain ⟨hτs', -⟩ := Ty.WellFormed.variants_inv hw'
  obtain ⟨hτs, -⟩ := Ty.WellFormed.variants_inv hwf
  have hshape := (hcore.toCompat hD hwf).toShape
  simp only [Ty.shape, Shape.adt.injEq, true_and] at hshape
  have hlenτ : τs.length = τs'.length := by simpa using congrArg List.length hshape
  refine .variants rfl rfl (.variants rfl rfl hd hlenτ hτlen.symm (fun j hj => ?_)
    (by simp; omega) hVlen'.symm hnone' hlen'
    (fun m μs μs' hm j hj hj' => (hall' m μs μs' hm j hj hj').toSubtype) rfl
    (fun m μs' hm => (hflen m μs' hm.2).symm)
    (fun m μs' hm j hj hj' => hfcompat m μs' hm.2 j hj hj')) hnone' hlen' hall'
  refine Compat.ofShape (hτs _ (List.getElem_mem hj)) (hτs' _ (List.getElem_mem (hlenτ ▸ hj))) ?_
  have := congrArg (fun l => l[j]?) hshape
  simpa [List.getElem?_map, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem (hlenτ ▸ hj)] using this

/-- **Inversion of a trans-free subtyping along a path through loans** (`SubtypeTF.structPath_inv`
    extended by mutable and shared loans): if the source and the target both follow `P`, the
    derivation decomposes by congruences down to the two nodes at `P`, or at some loan node the
    congruence premises fail (`LoanOneSidedFP`). At a structural node only the congruence (or
    Subtype-Refl) relates two structural heads; at a loan node the premises are tested. -/
theorem SubtypeTF.loanPath_inv_FP {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) : ∀ {σ P u}, Ty.LoanAtFP σ P u → ∀ {Α : LftSet} {τ t : Ty}, σ.WellFormed D Δ →
      SubtypeTF D Δ Γ Α σ τ → Ty.LoanAtFP τ P t →
      (∃ Α', LoanCongrFP D Δ Γ Α σ τ P u t Α') ∨ LoanOneSidedFP D Δ Γ Α σ τ P := by
  intro σ P u hσ
  induction hσ with
  | nil =>
      intro Α τ t _ h ht
      cases ht
      exact .inl ⟨Α, .nil h⟩
  | @box σ₀ u P _ ih =>
      intro Α τ t hwf h ht
      cases ht with
      | @box τ₀ _ _ ht' =>
          have hwf₀ := Ty.WellFormed.box_iff.mp hwf
          have hc : SubtypeTF D Δ Γ Α σ₀ τ₀ := by
            cases h with
            | refl he =>
                cases he
                exact .refl rfl
            | box h0 h1 hc =>
                cases h0
                cases h1
                exact hc
            | _ =>
                subst_vars
                simp only [reduceCtorEq] at *
          rcases ih hwf₀ hc ht' with ⟨Α', hcg⟩ | ⟨P₁, e₁, P₂, Α₁, σ₁, τ₁, hP, hcg, hn⟩
          · exact .inl ⟨Α', .box hcg⟩
          · exact .inr ⟨.deref :: P₁, e₁, P₂, Α₁, σ₁, τ₁, by simp [hP], .box hcg, hn⟩
      | mutBorrow _ =>
          exfalso
          cases h with
          | mutBorrowDeadRight _ _ _ _ hc => exact absurd hc.toShape (by simp [Ty.shape])
          | _ =>
              subst_vars
              simp only [reduceCtorEq] at *
  | @mutBorrow α τ_p σ₀ u P _ ih =>
      intro Α τ t hwf h ht
      obtain ⟨-, hwfp, hwf₀, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hwf
      obtain ⟨a, rfl⟩ : ∃ a : Option Lifetime, (a : Option LftVar) = α := by
        rcases α with _ | (x | ⟨d, i⟩)
        · exact ⟨none, rfl⟩
        · exact ⟨some x, rfl⟩
        · simp [LftVar.ClosedIn] at hcl
      cases ht with
      | @mutBorrow β' τ'_p τ₀ _ _ ht' =>
          by_cases hcon : ∃ b : Option Lifetime, (b : Option LftVar) = β' ∧
              LftGe Γ a b ∧ SubtypeTF D Δ Γ ∅ τ'_p τ_p ∧ Ty.WellFormed D Δ τ'_p ∧
              SubtypeTF D Δ Γ (LftSet.filterLe Γ a Α) σ₀ τ₀
          · obtain ⟨b, rfl, hge, hp, hwfp', hc⟩ := hcon
            rcases ih hwf₀ hc ht' with ⟨Α', hcg⟩ | ⟨P₁, e₁, P₂, Α₁, σ₁, τ₁, hP, hcg, hn⟩
            · exact .inl ⟨Α', .mutBorrow hge hp hwfp' hcg⟩
            · exact .inr ⟨.deref :: P₁, e₁, P₂, Α₁, σ₁, τ₁, by simp [hP],
                .mutBorrow hge hp hwfp' hcg, hn⟩
          · have h₀ := h
            cases h with
            | refl he =>
                simp only [Ty.mutBorrow.injEq] at he
                obtain ⟨rfl, rfl, rfl⟩ := he
                exact absurd ⟨a, rfl, BC.LftLe.reflOld rfl, .refl rfl, hwfp, .refl rfl⟩ hcon
            | mutBorrow h0 h1 hge hp hc hwfp' =>
                simp only [Ty.mutBorrow.injEq] at h0 h1
                obtain ⟨e0, rfl, rfl⟩ := h0
                obtain ⟨rfl, rfl, rfl⟩ := h1
                have e0' := congrArg LftVar.toFree? e0
                simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
                subst e0'
                exact absurd ⟨_, rfl, hge, hp, hwfp', hc⟩ hcon
            | mutBorrowDeadRight h1 hd _ _ _ =>
                simp only [Ty.mutBorrow.injEq] at h1
                obtain ⟨rfl, rfl, rfl⟩ := h1
                exact .inr ⟨[], .deref, P, Α, _, _, by simp, .nil h₀,
                  .inr (.inl ⟨rfl, a, _, τ_p, σ₀, τ'_p, τ₀, rfl, rfl, hd,
                    fun ⟨hge, hp, hc, hwfp'⟩ => hcon ⟨_, rfl, hge, hp, hwfp', hc⟩⟩)⟩
            | _ =>
                subst_vars
                simp only [reduceCtorEq] at *
      | box _ =>
          exfalso
          cases h with
          | _ =>
              subst_vars
              simp only [reduceCtorEq] at *
  | @tuple τs i σ₀ u P hget _ ih =>
      intro Α τ t hwf h ht
      have hwf₀ : σ₀.WellFormed D Δ :=
        Ty.WellFormed.tuple_iff.mp hwf σ₀ (List.mem_of_getElem? hget)
      cases ht with
      | variants _ _ _ =>
          exact .inr ⟨[], _, _, Α, _, _, rfl, .nil h,
            .inr (.inr ⟨⟨_, rfl⟩, .inr ⟨(fun _ _ _ he => by cases he), _, _, _, rfl⟩⟩)⟩
      | @tuple τs' _ τ₀ _ _ hget' ht' =>
          obtain ⟨hlen, hall⟩ : ∃ hlen : τs.length = τs'.length,
              ∀ j (hj : j < τs.length), SubtypeTF D Δ Γ Α τs[j] τs'[j] := by
            cases h with
            | refl he =>
                cases he
                exact ⟨rfl, fun _ _ => .refl rfl⟩
            | tuple h0 h1 hlen hall =>
                cases h0
                cases h1
                exact ⟨hlen, hall⟩
            | _ =>
                subst_vars
                simp only [reduceCtorEq] at *
          have hi : i < τs.length := (List.getElem?_eq_some_iff.mp hget).1
          have hc : SubtypeTF D Δ Γ Α σ₀ τ₀ := by
            have h₁ := hall i hi
            have e₀ : τs[i] = σ₀ := (List.getElem?_eq_some_iff.mp hget).2
            have e₁ : τs'[i] = τ₀ := (List.getElem?_eq_some_iff.mp hget').2
            rw [e₀, e₁] at h₁
            exact h₁
          rcases ih hwf₀ hc ht' with ⟨Α', hcg⟩ | ⟨P₁, e₁, P₂, Α₁, σ₁, τ₁, hP, hcg, hn⟩
          · exact .inl ⟨Α', .tuple hget hget' hlen hall hcg⟩
          · exact .inr ⟨.field i :: P₁, e₁, P₂, Α₁, σ₁, τ₁, by simp [hP],
              .tuple hget hget' hlen hall hcg, hn⟩
      | cons _ _ =>
          exfalso
          cases h with
          | _ =>
              subst_vars
              simp only [reduceCtorEq] at *
      | ite0 _ =>
          exfalso
          cases h with
          | _ =>
              subst_vars
              simp only [reduceCtorEq] at *
      | ite1 _ =>
          exfalso
          cases h with
          | _ =>
              subst_vars
              simp only [reduceCtorEq] at *
  | @cons T n τs υs k σ₀ u P hget _ ih =>
      intro Α τ t hwf h ht
      obtain ⟨hwfτs, -, hwfυs⟩ := Ty.WellFormed.cons_iff.mp hwf
      have hwf₀ : σ₀.WellFormed D Δ := hwfυs σ₀ (List.mem_of_getElem? hget)
      cases ht with
      | variants _ _ _ =>
          exact .inr ⟨[], _, _, Α, _, _, rfl, .nil h,
            .inr (.inr ⟨⟨_, rfl⟩, .inr ⟨(fun _ _ _ he => by cases he), _, _, _, rfl⟩⟩)⟩
      | @cons T' n' τs' υs' _ τ₀ _ _ hget' ht' =>
          obtain ⟨rfl, rfl, hlenτ, hcomp, hlen, hall, hwf'⟩ : T' = T ∧ n' = n ∧
              ∃ hlenτ : τs.length = τs'.length,
              (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) ∧
              ∃ hlen : υs.length = υs'.length,
              (∀ j (hj : j < υs.length), SubtypeTF D Δ Γ Α υs[j] υs'[j]) ∧
              (∀ j (hj : j < τs'.length), Ty.WellFormed D Δ τs'[j]) := by
            cases h with
            | refl he =>
                cases he
                exact ⟨rfl, rfl, rfl, fun _ _ => Compat.reflOld rfl, rfl, fun _ _ => .refl rfl,
                  fun j hj => hwfτs _ (List.getElem_mem hj)⟩
            | cons h0 h1 hlenτ hcomp hlen hall hwf' =>
                simp only [Ty.cons.injEq] at h0 h1
                obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
                obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
                exact ⟨rfl, rfl, hlenτ, hcomp, hlen, hall, hwf'⟩
            | _ =>
                subst_vars
                simp only [reduceCtorEq] at *
          have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
          have hc : SubtypeTF D Δ Γ Α σ₀ τ₀ := by
            have h₁ := hall k hk
            have e₀ : υs[k] = σ₀ := (List.getElem?_eq_some_iff.mp hget).2
            have e₁ : υs'[k] = τ₀ := (List.getElem?_eq_some_iff.mp hget').2
            rw [e₀, e₁] at h₁
            exact h₁
          rcases ih hwf₀ hc ht' with ⟨Α', hcg⟩ | ⟨P₁, e₁, P₂, Α₁, σ₁, τ₁, hP, hcg, hn⟩
          · exact .inl ⟨Α', .cons hget hget' hlenτ hcomp hlen hall hwf' hcg⟩
          · exact .inr ⟨.field k :: P₁, e₁, P₂, Α₁, σ₁, τ₁, by simp [hP],
              .cons hget hget' hlenτ hcomp hlen hall hwf' hcg, hn⟩
      | tuple _ _ =>
          exfalso
          cases h with
          | _ =>
              subst_vars
              simp only [reduceCtorEq] at *
      | ite0 _ =>
          exfalso
          cases h with
          | _ =>
              subst_vars
              simp only [reduceCtorEq] at *
      | ite1 _ =>
          exfalso
          cases h with
          | _ =>
              subst_vars
              simp only [reduceCtorEq] at *
  | @ite0 s σ₀ σ₁ u P _ ih =>
      intro Α τ t hwf h ht
      have hwf₀ := (Ty.WellFormed.ifThenElse_iff.mp hwf).2.1
      cases ht with
      | variants _ _ _ =>
          exact .inr ⟨[], _, _, Α, _, _, rfl, .nil h,
            .inr (.inr ⟨⟨_, rfl⟩, .inr ⟨(fun _ _ _ he => by cases he), _, _, _, rfl⟩⟩)⟩
      | @ite0 s' τ₀ τ₁ _ _ ht' =>
          obtain ⟨hc₀, hc₁⟩ : SubtypeTF D Δ Γ Α σ₀ τ₀ ∧ SubtypeTF D Δ Γ Α σ₁ τ₁ := by
            cases h with
            | refl he =>
                simp only [Ty.ifThenElse.injEq] at he
                obtain ⟨rfl, rfl, rfl⟩ := he
                exact ⟨.refl rfl, .refl rfl⟩
            | ifThenElse h0 h1 hc₀ hc₁ =>
                simp only [Ty.ifThenElse.injEq] at h0 h1
                obtain ⟨rfl, rfl, rfl⟩ := h0
                obtain ⟨rfl, rfl, rfl⟩ := h1
                exact ⟨hc₀, hc₁⟩
            | _ =>
                subst_vars
                simp only [reduceCtorEq] at *
          have hs : s' = s := by
            cases h with
            | refl he =>
                simp only [Ty.ifThenElse.injEq] at he
                exact he.1.symm
            | ifThenElse h0 h1 =>
                simp only [Ty.ifThenElse.injEq] at h0 h1
                obtain ⟨rfl, -, -⟩ := h0
                exact h1.1
            | _ =>
                subst_vars
                simp only [reduceCtorEq] at *
          subst hs
          rcases ih hwf₀ hc₀ ht' with ⟨Α', hcg⟩ | ⟨P₁, e₁, P₂, Α₁, σ₁', τ₁', hP, hcg, hn⟩
          · exact .inl ⟨Α', .ite0 hc₁ hcg⟩
          · exact .inr ⟨.field 0 :: P₁, e₁, P₂, Α₁, σ₁', τ₁', by simp [hP], .ite0 hc₁ hcg, hn⟩
      | tuple _ _ =>
          exfalso
          cases h with
          | _ =>
              subst_vars
              simp only [reduceCtorEq] at *
      | cons _ _ =>
          exfalso
          cases h with
          | _ =>
              subst_vars
              simp only [reduceCtorEq] at *
  | @ite1 s σ₀ σ₁ u P _ ih =>
      intro Α τ t hwf h ht
      have hwf₀ := (Ty.WellFormed.ifThenElse_iff.mp hwf).2.2
      cases ht with
      | variants _ _ _ =>
          exact .inr ⟨[], _, _, Α, _, _, rfl, .nil h,
            .inr (.inr ⟨⟨_, rfl⟩, .inr ⟨(fun _ _ _ he => by cases he), _, _, _, rfl⟩⟩)⟩
      | @ite1 s' τ₀ τ₁ _ _ ht' =>
          obtain ⟨hc₀, hc₁⟩ : SubtypeTF D Δ Γ Α σ₀ τ₀ ∧ SubtypeTF D Δ Γ Α σ₁ τ₁ := by
            cases h with
            | refl he =>
                simp only [Ty.ifThenElse.injEq] at he
                obtain ⟨rfl, rfl, rfl⟩ := he
                exact ⟨.refl rfl, .refl rfl⟩
            | ifThenElse h0 h1 hc₀ hc₁ =>
                simp only [Ty.ifThenElse.injEq] at h0 h1
                obtain ⟨rfl, rfl, rfl⟩ := h0
                obtain ⟨rfl, rfl, rfl⟩ := h1
                exact ⟨hc₀, hc₁⟩
            | _ =>
                subst_vars
                simp only [reduceCtorEq] at *
          have hs : s' = s := by
            cases h with
            | refl he =>
                simp only [Ty.ifThenElse.injEq] at he
                exact he.1.symm
            | ifThenElse h0 h1 =>
                simp only [Ty.ifThenElse.injEq] at h0 h1
                obtain ⟨rfl, -, -⟩ := h0
                exact h1.1
            | _ =>
                subst_vars
                simp only [reduceCtorEq] at *
          subst hs
          rcases ih hwf₀ hc₁ ht' with ⟨Α', hcg⟩ | ⟨P₁, e₁, P₂, Α₁, σ₁', τ₁', hP, hcg, hn⟩
          · exact .inl ⟨Α', .ite1 hc₀ hcg⟩
          · exact .inr ⟨.field 1 :: P₁, e₁, P₂, Α₁, σ₁', τ₁', by simp [hP], .ite1 hc₀ hcg, hn⟩
      | tuple _ _ =>
          exfalso
          cases h with
          | _ =>
              subst_vars
              simp only [reduceCtorEq] at *
      | cons _ _ =>
          exfalso
          cases h with
          | _ =>
              subst_vars
              simp only [reduceCtorEq] at *
  | @variants T τs V n υs k σ₀ u P hl hk _ ih =>
      intro Α τ t hwf h ht
      obtain ⟨hkl, e₀⟩ := List.getElem?_eq_some_iff.mp hk
      have hwf₀ : σ₀.WellFormed D Δ := by
        rw [← e₀]
        exact (Ty.WellFormed.variants_inv hwf).2 _ _ hl _ hkl
      by_cases hτv : ∃ T' τs' V', τ = .variants T' τs' V'
      · obtain ⟨T', τs', V', rfl⟩ := hτv
        cases ht with
        | @variants _ _ _ _ υs' _ τ₀ _ _ hl' hk' ht' =>
            obtain ⟨hkl', e₁⟩ := List.getElem?_eq_some_iff.mp hk'
            obtain ⟨rfl, hc⟩ : T' = T ∧ SubtypeTF D Δ Γ Α σ₀ τ₀ := by
              cases h with
              | refl he =>
                  simp only [Ty.variants.injEq] at he
                  obtain ⟨rfl, rfl, rfl⟩ := he
                  rw [hl] at hl'
                  cases hl'
                  rw [hk] at hk'
                  cases hk'
                  exact ⟨rfl, .refl rfl⟩
              | variants h0 h1 _ _ _ hall =>
                  simp only [Ty.variants.injEq] at h0 h1
                  obtain ⟨rfl, rfl, rfl⟩ := h0
                  obtain ⟨rfl, rfl, rfl⟩ := h1
                  have := hall n υs υs' ⟨hl, hl'⟩ k hkl hkl'
                  rw [e₀, e₁] at this
                  exact ⟨rfl, this⟩
              | _ =>
                  subst_vars
                  simp only [reduceCtorEq] at *
            have hreb : ∀ σ', SubtypeTF D Δ Γ Α σ' τ₀ →
                SubtypeTF D Δ Γ Α (.variants T' τs (V.set n (some (υs.set k σ'))))
                  (.variants T' τs' V') := fun σ' hσ' =>
              SubtypeTF.variants_setField_m638 hD hwf h hl hl' hkl fun _ => by
                rw [e₁]
                exact hσ'
            rcases ih hwf₀ hc ht' with ⟨Α', hcg⟩ | ⟨P₁, e₁', P₂, Α₁, σ₁, τ₁, hP, hcg, hn⟩
            · exact .inl ⟨Α', .variants hwf h hl hl' hk hk' hreb hcg⟩
            · exact .inr ⟨.field n :: .field k :: P₁, e₁', P₂, Α₁, σ₁, τ₁, by simp [hP],
                .variants hwf h hl hl' hk hk' hreb hcg, hn⟩
      · exact .inr ⟨[], _, _, Α, _, _, rfl, .nil h,
          .inr (.inr ⟨⟨_, rfl⟩, .inl ⟨⟨_, _, _, rfl⟩, fun T' τs' V' he => hτv ⟨T', τs', V', he⟩⟩⟩)⟩
  | @mutLoan α σ₀ u P _ ih =>
      intro Α τ t hwf h ht
      have hwf₀ := (Ty.WellFormed.mutLoan_iff.mp hwf).1
      by_cases hc : LoanNodeCongrFP D Δ Γ Α (.mutLoan α σ₀) τ
      · rcases hc with ⟨a, b, σ₂, τ₂, h0, h1, hle, hsub⟩ | ⟨a, b, σ₂, τ₂, h0, -, -, -⟩
        · simp only [Ty.mutLoan.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          cases ht with
          | mutLoan ht' =>
              rcases ih hwf₀ hsub ht' with ⟨Α', hcg⟩ | ⟨P₁, e₁, P₂, Α₁, σ₁, τ₁, hP, hcg, hn⟩
              · exact .inl ⟨Α', .mutLoan hle hcg⟩
              · exact .inr ⟨.loan :: P₁, e₁, P₂, Α₁, σ₁, τ₁, by simp [hP], .mutLoan hle hcg, hn⟩
        · simp only [reduceCtorEq] at h0
      · exact .inr ⟨[], .loan, P, Α, _, τ, by simp, .nil h, .inl ⟨rfl, hc⟩⟩
  | @shrLoan α σ₀ u P _ ih =>
      intro Α τ t hwf h ht
      have hwf₀ := (Ty.WellFormed.shrLoan_iff.mp hwf).1
      by_cases hc : LoanNodeCongrFP D Δ Γ Α (.shrLoan α σ₀) τ
      · rcases hc with ⟨a, b, σ₂, τ₂, h0, -, -, -⟩ | ⟨a, b, σ₂, τ₂, h0, h1, hle, hsub⟩
        · simp only [reduceCtorEq] at h0
        · simp only [Ty.shrLoan.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          cases ht with
          | shrLoan ht' =>
              rcases ih hwf₀ hsub ht' with ⟨Α', hcg⟩ | ⟨P₁, e₁, P₂, Α₁, σ₁, τ₁, hP, hcg, hn⟩
              · exact .inl ⟨Α', .shrLoan hle hcg⟩
              · exact .inr ⟨.loan :: P₁, e₁, P₂, Α₁, σ₁, τ₁, by simp [hP], .shrLoan hle hcg, hn⟩
      · exact .inr ⟨[], .loan, P, Α, _, τ, by simp, .nil h, .inl ⟨rfl, hc⟩⟩

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- Proof-only: **a path through structural heads, fake mutable loans and shared loans** of an
    LLBCα value, with the corresponding path `P'` of its BC view (a hidden shared loan is
    transparent to `toBC`, so its `.loan` has no counterpart). -/
inductive Value.SLPathFP : Value → PathElems → BC.PathElems → Prop
  | nil {v : Value} : Value.SLPathFP v [] []
  | box {v : Value} {P : PathElems} {P' : BC.PathElems} :
      Value.SLPathFP v P P' → Value.SLPathFP (.box v) (.deref :: P) (.deref :: P')
  | mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {v : Value} {P : PathElems} {P' : BC.PathElems} :
      Value.SLPathFP v P P' →
      Value.SLPathFP (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) (.deref :: P) (.deref :: P')
  | tuple {vs : List Value} {i : Nat} {v : Value} {P : PathElems} {P' : BC.PathElems} :
      vs[i]? = some v → Value.SLPathFP v P P' →
      Value.SLPathFP (.tuple vs) (.field i :: P) (.field i :: P')
  | adt {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {i : Nat} {v : Value}
      {P : PathElems} {P' : BC.PathElems} :
      vs[i]? = some v → Value.SLPathFP v P P' →
      Value.SLPathFP (.adt T n true hdr τs vs ηs ζ φ) (.field i :: P) (.field i :: P')
  | fakeMutLoan {α : Option Lifetime} {v : Value} {P : PathElems} {P' : BC.PathElems} :
      Value.SLPathFP v P P' → Value.SLPathFP (.fakeMutLoan α v) (.loan :: P) (.loan :: P')
  | shrLoanVis {ℓ : LoanId} {α : Option Lifetime} {v : Value} {P : PathElems}
      {P' : BC.PathElems} :
      Value.SLPathFP v P P' → Value.SLPathFP (.shrLoan true ℓ α v) (.loan :: P) (.loan :: P')
  | shrLoanHid {ℓ : LoanId} {α : Option Lifetime} {v : Value} {P : PathElems}
      {P' : BC.PathElems} :
      Value.SLPathFP v P P' → Value.SLPathFP (.shrLoan false ℓ α v) (.loan :: P) P'
  /-- The live branch of an if-then-else value: the first branch of its BC view when `b`. -/
  | iteT {s : SymbolicId} {v : Value} {τ_i_0 τ : BC.Ty} {P : PathElems} {P' : BC.PathElems} :
      Value.SLPathFP v P P' →
      Value.SLPathFP (.ifThenElse s true v τ_i_0 τ) (.ifThenElse :: P) (.field 0 :: P')
  /-- The live branch of an if-then-else value: the second branch of its BC view when `¬ b`. -/
  | iteF {s : SymbolicId} {v : Value} {τ_i_0 τ : BC.Ty} {P : PathElems} {P' : BC.PathElems} :
      Value.SLPathFP v P P' →
      Value.SLPathFP (.ifThenElse s false v τ_i_0 τ) (.ifThenElse :: P) (.field 1 :: P')
  /-- Merge m638: a field of a set of variants whose actual constructor has an entry: the field
      `i` of the variant `n` of its BC view (`BC.Ty.LoanAtFP.variants`). -/
  | variants {T : String} {n : Nat} {τs : List BC.Ty} {vs : List Value}
      {V : List (Option (List BC.Ty))} {i : Nat} {v : Value} {P : PathElems}
      {P' : BC.PathElems} :
      n < V.length → vs[i]? = some v → Value.SLPathFP v P P' →
      Value.SLPathFP (.variants T n τs vs V) (.field i :: P) (.field n :: .field i :: P')

namespace Value.SLPathFP

/-- The path is a loan spine (`Env.RelaxStepAtDepthF`'s premise). -/
theorem loanSpine {v : Value} {P : PathElems} {P' : BC.PathElems} (h : v.SLPathFP P P') :
    v.LoanSpineAlong false P := by
  induction h with
  | nil => trivial
  | box _ ih => exact ih
  | mutBorrow _ ih => exact ih
  | tuple hget _ ih => exact ⟨_, hget, ih⟩
  | adt hget _ ih => exact ⟨_, hget, ih⟩
  | variants _ hget _ ih => exact ⟨_, hget, ih⟩
  | fakeMutLoan _ ih => exact ih
  | shrLoanVis _ ih => exact ih
  | shrLoanHid _ ih => exact ih
  | iteT _ ih => exact ih
  | iteF _ ih => exact ih

/-- A read along the path is a read of the BC view along `P'`. -/
theorem read_toBC {v : Value} {P : PathElems} {P' : BC.PathElems} (h : v.SLPathFP P P') :
    ∀ {r : Value}, Read v P r → BC.Ty.LoanAtFP v.toBC P' r.toBC := by
  induction h with
  | nil =>
      intro r hr
      cases Read.det hr (.base rfl rfl)
      exact .nil
  | box _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC]
      exact .box (ih hcr)
  | mutBorrow _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC]
      exact .mutBorrow (ih hcr)
  | tuple hget _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC]
      exact .tuple (by rw [List.getElem?_map, hget]; rfl) (ih hcr)
  | adt hget _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC]
      exact .cons (by rw [List.getElem?_map, hget]; rfl) (ih hcr)
  | variants hn hget _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC]
      exact .variants (BC.Variants.lookup_set_self hn) (by rw [List.getElem?_map, hget]; rfl)
        (ih hcr)
  | fakeMutLoan _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC]
      exact .mutLoan (ih hcr)
  | shrLoanVis _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC]
      exact .shrLoan (ih hcr)
  | shrLoanHid _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC]
      exact ih hcr
  | iteT _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC, if_true]
      exact .ite0 (ih hcr)
  | iteF _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC, Bool.false_eq_true, if_false]
      exact .ite1 (ih hcr)

/-- A write along the path is a replacement of the BC view along `P'`. -/
theorem write_toBC {v : Value} {P : PathElems} {P' : BC.PathElems} (h : v.SLPathFP P P') :
    ∀ {old new out : Value}, Read v P old → Write v P new out →
      BC.Ty.LoanReplaceFP v.toBC P' old.toBC new.toBC out.toBC := by
  induction h with
  | nil =>
      intro old new out hr hw
      cases Read.det hr (.base rfl rfl)
      cases hw with
      | base _ ho =>
          subst ho
          exact .nil
      | _ => simp_all
  | box _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases hw with
      | derefBox hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC]
          exact .box (ih hcr hin)
      | _ => simp_all
  | mutBorrow _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases hw with
      | derefMutBorrow hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC]
          exact .mutBorrow (ih hcr hin)
      | _ => simp_all
  | tuple hget _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      cases hw with
      | fieldTuple hvs hg hp ho hin =>
          cases hvs; cases hp; subst ho
          rw [hget] at hg; cases hg
          simp only [Value.toBC, List.map_set]
          exact .tuple (by rw [List.getElem?_map, hget]; rfl) (ih hcr hin)
      | _ => simp_all
  | adt hget _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      cases hw with
      | fieldAdt hvs hg hp ho hin =>
          cases hvs; cases hp; subst ho
          rw [hget] at hg; cases hg
          simp only [Value.toBC, List.map_set]
          exact .cons (by rw [List.getElem?_map, hget]; rfl) (ih hcr hin)
      | _ => simp_all
  | @variants T n τs vs V i v P P' hn hget _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      cases hw with
      | fieldVariants hvs hg hp ho hin =>
          cases hvs; cases hp; subst ho
          rw [hget] at hg; cases hg
          have h' := BC.Ty.LoanReplaceFP.variants (T := T) (τs := τs)
            (BC.Variants.lookup_set_self hn)
            (by rw [List.getElem?_map, hget]; rfl) (ih hcr hin)
          rw [List.set_set, ← List.map_set] at h'
          simpa only [Value.toBC] using h'
      | _ => simp_all
  | fakeMutLoan _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases hw with
      | fakeMutLoan hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC]
          exact .mutLoan (ih hcr hin)
      | _ => simp_all
  | shrLoanVis _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases hw with
      | shrLoan hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC]
          exact .shrLoan (ih hcr hin)
      | _ => simp_all
  | shrLoanHid _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases hw with
      | shrLoan hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC]
          exact ih hcr hin
      | _ => simp_all
  | iteT _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases hw with
      | ifThenElse hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC, if_true]
          exact .ite0 (ih hcr hin)
      | _ => simp_all
  | iteF _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases hw with
      | ifThenElse hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC, Bool.false_eq_true, if_false]
          exact .ite1 (ih hcr hin)
      | _ => simp_all

end Value.SLPathFP

/-- The nodes strictly above the end of a `Value.SLPathFP` path have no hard initial lifetime
    (structural heads, fake mutable loans, shared loans). -/
theorem Value.SLPathFP.hardInit_strict {v : Value} {P : PathElems} {P' : BC.PathElems}
    (h : v.SLPathFP P P') :
    ∀ (P₁ S : PathElems) {x : Value}, P = P₁ ++ S → S ≠ [] → Read v P₁ x → x.hardInitLfts = ∅ := by
  induction h with
  | nil =>
      intro P₁ S x hP hS _
      exact absurd (List.append_eq_nil_iff.mp hP.symm).2 hS
  | box _ ih =>
      intro P₁ S x hP hS hr
      cases P₁ with
      | nil => cases Read.det hr (.base rfl rfl); rfl
      | cons e P₁ =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih P₁ S hP hS hrc
  | mutBorrow _ ih =>
      intro P₁ S x hP hS hr
      cases P₁ with
      | nil => cases Read.det hr (.base rfl rfl); rfl
      | cons e P₁ =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih P₁ S hP hS hrc
  | tuple hget _ ih =>
      intro P₁ S x hP hS hr
      cases P₁ with
      | nil => cases Read.det hr (.base rfl rfl); rfl
      | cons e P₁ =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          simp only [Value.childAt] at hc
          rw [hget] at hc
          cases hc
          exact ih P₁ S hP hS hrc
  | adt hget _ ih =>
      intro P₁ S x hP hS hr
      cases P₁ with
      | nil => cases Read.det hr (.base rfl rfl); rfl
      | cons e P₁ =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          simp only [Value.childAt] at hc
          rw [hget] at hc
          cases hc
          exact ih P₁ S hP hS hrc
  | variants _ hget _ ih =>
      intro P₁ S x hP hS hr
      cases P₁ with
      | nil => cases Read.det hr (.base rfl rfl); rfl
      | cons e P₁ =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          simp only [Value.childAt] at hc
          rw [hget] at hc
          cases hc
          exact ih P₁ S hP hS hrc
  | fakeMutLoan _ ih =>
      intro P₁ S x hP hS hr
      cases P₁ with
      | nil => cases Read.det hr (.base rfl rfl); rfl
      | cons e P₁ =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih P₁ S hP hS hrc
  | shrLoanVis _ ih =>
      intro P₁ S x hP hS hr
      cases P₁ with
      | nil => cases Read.det hr (.base rfl rfl); rfl
      | cons e P₁ =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih P₁ S hP hS hrc
  | shrLoanHid _ ih =>
      intro P₁ S x hP hS hr
      cases P₁ with
      | nil => cases Read.det hr (.base rfl rfl); rfl
      | cons e P₁ =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih P₁ S hP hS hrc
  | iteT _ ih =>
      intro P₁ S x hP hS hr
      cases P₁ with
      | nil => cases Read.det hr (.base rfl rfl); rfl
      | cons e P₁ =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih P₁ S hP hS hrc
  | iteF _ ih =>
      intro P₁ S x hP hS hr
      cases P₁ with
      | nil => cases Read.det hr (.base rfl rfl); rfl
      | cons e P₁ =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih P₁ S hP hS hrc

end BorrowCheck.LLBCA

end
