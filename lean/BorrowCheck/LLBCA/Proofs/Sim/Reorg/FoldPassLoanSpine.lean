module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassInvisible

/-!
# #15 (b′-deep), the loan-spine case: the invisible fold reached through loans (proof layer)

`reports/bc3-w2-kc2.md` Checkpoint 5, `reports/bc3-w2-r3.md`. As `FoldPassInvisible.lean`, but the
path `R` from the field of the BC-visible folded value `K₀` to the invisible folded value `K`
crosses, besides structural heads, fake mutable loans and shared loans (visible or hidden).

* **BC side.** `BC.Ty.LoanAtFP` (a path through structural heads and mutable / shared loans),
  `BC.Ty.LoanReplaceFP` (the replacement along it), and `BC.LoanCongrFP` (a trans-free subtyping
  decomposed by congruences along such a path, down to the leaf `u ≤ t` at the tracked index).
  `BC.SubtypeTF.loanPath_inv_FP`: a trans-free subtyping whose source and target both follow the
  path decomposes by congruences, or at some loan node of the path the congruence premises
  (Subtype-MutableLoan / Subtype-SharedLoan) fail (`BC.LoanOneSidedFP`: the node is related only
  by a one-sided rule, Subtype-SharedLoan-Subsumed, `*-Dead-Left`, `*-Right`, `*-RightForget`).
* **LLBCα side.** `Value.SLPathFP v R R'`: `R` crosses structural heads, fake mutable loans and
  shared loans of `v`, and `R'` is the corresponding path of `v.toBC` (a hidden shared loan is
  transparent). Reads and writes along `R` are reads and replacements of `v.toBC` along `R'`, and
  the index `Value.alphaAt` along `R` stays `NormIdxOK` when every visible shared loan crossed is.
* **The steps.** `fold_pass_relax_level`: one P-RELAX of `K`'s header (any enclosing fold);
  `Env.FoldChainFP` / `Env.FoldPassInvisibleFoldDeep`: the chain of invisible folds below a
  BC-visible fold, consumed by `fold_pass_chain` (`FoldPassRun.lean`);
  `Env.foldPass_fieldType_not_normBad`: no lifetime of a fold's field type is bad.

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
        SubtypeTF.OnlyDeadRight D Δ Γ Α₁ α β τ_p τ_c τ'_p τ'_c))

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

/-- **Inversion of a trans-free subtyping along a path through loans** (`SubtypeTF.structPath_inv`
    extended by mutable and shared loans): if the source and the target both follow `P`, the
    derivation decomposes by congruences down to the two nodes at `P`, or at some loan node the
    congruence premises fail (`LoanOneSidedFP`). At a structural node only the congruence (or
    Subtype-Refl) relates two structural heads; at a loan node the premises are tested. -/
theorem SubtypeTF.loanPath_inv_FP {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {σ P u}, Ty.LoanAtFP σ P u → ∀ {Α : LftSet} {τ t : Ty}, σ.WellFormed D Δ →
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
                  .inr ⟨rfl, a, _, τ_p, σ₀, τ'_p, τ₀, rfl, rfl, hd,
                    fun ⟨hge, hp, hc, hwfp'⟩ => hcon ⟨_, rfl, hge, hp, hwfp', hc⟩⟩⟩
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

/-- A `NormBad` lifetime keeps being bad above. -/
theorem _root_.BorrowCheck.BC.NormBad.mono_foldPassL {Θ₀ : BC.LftCtx} {a : Lifetime}
    {α β : Option Lifetime} (h : BC.NormBad Θ₀ a α) (hle : BC.LftLe Θ₀ α β) :
    BC.NormBad Θ₀ a β := by
  obtain ⟨γ, hγ, hγa, hγα⟩ := h
  exact ⟨γ, hγ, hγa, .trans hγα hle⟩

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

/-- **`NormIdxOK` along the path**: the index grows only at the visible shared loans (the shared
    loans of the BC view along `P'`), and shrinks at the borrows; so it stays safe when each of
    those loans' lifetimes is not `NormBad`. -/
theorem alphaAt_normIdxOK {Θ₀ : BC.LftCtx} {a : Lifetime} {v : Value} {P : PathElems}
    {P' : BC.PathElems} (h : v.SLPathFP P P') :
    (∀ (P₁ P₂ : BC.PathElems) (α : Option Lifetime) (σ₂ : BC.Ty), P' = P₁ ++ .loan :: P₂ →
      BC.Ty.LoanAtFP v.toBC P₁ (.shrLoan α σ₂) → ¬ BC.NormBad Θ₀ a α) →
    ∀ {Α : BC.LftSet}, BC.NormIdxOK Θ₀ a Α → BC.NormIdxOK Θ₀ a (Value.alphaAt Θ₀ Α v P) := by
  induction h with
  | @nil v =>
      intro _ Α hA
      cases v with
      | _ => simpa only [Value.alphaAt] using hA
  | box _ ih =>
      intro hs Α hA
      simp only [Value.alphaAt]
      refine ih (fun P₁ P₂ α σ₂ hP hr => hs (.deref :: P₁) P₂ α σ₂ (by simp [hP]) ?_) hA
      simp only [Value.toBC]
      exact .box hr
  | mutBorrow _ ih =>
      intro hs Α hA
      simp only [Value.alphaAt]
      refine ih (fun P₁ P₂ α σ₂ hP hr => hs (.deref :: P₁) P₂ α σ₂ (by simp [hP]) ?_)
        (hA.filterLe (BC.CtxBelow.refl Θ₀) _)
      simp only [Value.toBC]
      exact .mutBorrow hr
  | @tuple vs i v P P' hget _ ih =>
      intro hs Α hA
      simp only [Value.alphaAt, hget]
      refine ih (fun P₁ P₂ α σ₂ hP hr => hs (.field i :: P₁) P₂ α σ₂ (by simp [hP]) ?_) hA
      simp only [Value.toBC]
      exact .tuple (by rw [List.getElem?_map, hget]; rfl) hr
  | @adt T n hdr τs vs ηs ζ φ i v P P' hget _ ih =>
      intro hs Α hA
      simp only [Value.alphaAt, hget]
      refine ih (fun P₁ P₂ α σ₂ hP hr => hs (.field i :: P₁) P₂ α σ₂ (by simp [hP]) ?_) hA
      simp only [Value.toBC]
      exact .cons (by rw [List.getElem?_map, hget]; rfl) hr
  | fakeMutLoan _ ih =>
      intro hs Α hA
      simp only [Value.alphaAt]
      refine ih (fun P₁ P₂ α σ₂ hP hr => hs (.loan :: P₁) P₂ α σ₂ (by simp [hP]) ?_) hA
      simp only [Value.toBC]
      exact .mutLoan hr
  | @shrLoanVis ℓ α v P P' _ ih =>
      intro hs Α hA
      simp only [Value.alphaAt, if_true]
      have hα : ¬ BC.NormBad Θ₀ a α :=
        hs [] P' α v.toBC (by simp) (by simp only [Value.toBC]; exact .nil)
      refine ih (fun P₁ P₂ α' σ₂ hP hr => hs (.loan :: P₁) P₂ α' σ₂ (by simp [hP]) ?_)
        (hA.insert hα)
      simp only [Value.toBC]
      exact .shrLoan hr
  | shrLoanHid _ ih =>
      intro hs Α hA
      simp only [Value.alphaAt, Bool.false_eq_true, if_false]
      exact ih (fun P₁ P₂ α σ₂ hP hr => hs P₁ P₂ α σ₂ hP (by simpa only [Value.toBC] using hr)) hA
  | iteT _ ih =>
      intro hs Α hA
      simp only [Value.alphaAt]
      refine ih (fun P₁ P₂ α σ₂ hP hr => hs (.field 0 :: P₁) P₂ α σ₂ (by simp [hP]) ?_) hA
      simp only [Value.toBC, if_true]
      exact .ite0 hr
  | iteF _ ih =>
      intro hs Α hA
      simp only [Value.alphaAt]
      refine ih (fun P₁ P₂ α σ₂ hP hr => hs (.field 1 :: P₁) P₂ α σ₂ (by simp [hP]) ?_) hA
      simp only [Value.toBC, Bool.false_eq_true, if_false]
      exact .ite1 hr

end Value.SLPathFP

/-! ### The invisible folds through loans -/

/-- **One level of P-RELAX below a folded value, through loans** (the recursion step of #15
    (b′-deep)): in a current-frame binding, a folded value `K₀` (any visibility) read at `P`, an
    unanchored folded value `K` read in its field `k₀` along `R` (`Value.SLPathFP`), `K₀`'s
    declared field type following `R'` to the instance `K'` of `K`'s ADT, congruently, `K`'s ADT
    not a single-constructor existential-free structure: P-RELAX of `K`'s header to `K'` is a step
    keeping the pass's borrow (read, pin path, pinnability) and the index along the path, and the
    index at `K'` stays safe when `K₀`'s is and no lifetime of `K₀`'s field type is bad. -/
theorem fold_pass_relax_level_of {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b) {P R Q : PathElems} {R' : BC.PathElems} {k₀ k : Nat}
    {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty}
    {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hP : π_b.projs = P ++ .field k₀ :: (R ++ .field k :: Q))
    (hK₀ : Read root P (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hk₀ : k₀ < vs₀.length) (hR : vs₀[k₀].SLPathFP R R')
    (hK : Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    {T_d₀ : BC.TypeDecl} (hT₀ : D.HasTypeDecl T₀ T_d₀)
    (hk₀' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length) {Α' : BC.LftSet}
    (hcg : BC.LoanCongrFP D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P)
      vs₀[k₀].toBC (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] R'
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC
      (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC Α')
    (hcov : (∀ T_d, D.HasTypeDecl T T_d → ¬ (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = [])) ∨
      BC.AlphaRetarget (Env.hctx Γ₀ Ω) Α'
        (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀] R))
    (hτok : ∀ y ∈ (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀].lifetimes,
      ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y))
    (hΑ : BC.NormIdxOK (Env.hctx Γ₀ Ω) a (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P)) :
    ∃ out, Env.RelaxStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      Read out π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ out.PinAlong π_b.projs ∧
      (Ω.update π_b.pos out).PinnablePath α₀ π_b ∧
      Read out (P ++ .field k₀ :: R) (.adt T n false (some (αs', θ)) τs' vs ηs none φ) ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (P ++ .field k₀ :: R) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀] R ∧
      BC.NormIdxOK (Env.hctx Γ₀ Ω) a (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (P ++ .field k₀ :: R)) := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hwfR := hwf.bindingsWf _ hmemΩ
  have hP' : π_b.projs = (P ++ .field k₀ :: R) ++ (.field k :: Q) := by simp [hP]
  have hrK : Read root (P ++ .field k₀ :: R) (.adt T n false (some (αs, θ)) τs vs ηs none φ) :=
    hK₀.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hK)
  have hpa' := hpa
  rw [hP'] at hpa'
  have hspK := Value.PinAlong.foldedSpine _ (Value.PinAlong.prefix_of_append _ hpa')
  have hspK₀ : root.FoldedSpineAlong P := by
    have hpa₀ := hpa
    rw [hP] at hpa₀
    exact Value.PinAlong.foldedSpine P (Value.PinAlong.prefix_of_append P hpa₀)
  have hwfK₀ := Value.WellFormed.read_at_spine hK₀ hwfR hspK₀
  have hwfK := Value.WellFormed.read_at_spine hrK hwfR hspK
  obtain ⟨T_d, hT, -, -, -, hn, -, hηs, -, -, -, -, hτwf⟩ := id hwfK
  set Γh := Env.hctx Γ₀ Ω with hΓh
  have hkill : Γh.killOpt none = Γh := BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  have hst' := hcg.tgt
  have hsub := hcg.leaf
  simp only [Value.toBC, List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap] at hsub
  have hdata : Env.RelaxHeaderData D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root P) vs₀[k₀] R)
      T T_d n αs αs' τs τs' ηs := by
    rcases BC.SubtypeTF.relaxData_foldPass hT hτwf hsub with
      ⟨hlen, hlenτ, hαc, hMV, hcτ, hτ'wf⟩ | ⟨hone, hex, hlen, hlenτ, hcτ, hτ'wf, hfs⟩
    · exact .inl ⟨hlen, hlenτ, hαc, hMV, hcτ, hτ'wf⟩
    · rcases hcov with hns | hAR
      · exact absurd ⟨hone, hex⟩ (hns T_d hT)
      · replace hηs := hηs rfl
        have hn0 : n = 0 := by omega
        subst hn0
        have hηs0 : ηs = [] := List.eq_nil_of_length_eq_zero (by rw [hηs.1, hex]; rfl)
        subst hηs0
        exact .inr ⟨hlen, hlenτ, hcτ, hτ'wf, (hsub.retarget_alpha hAR).toSubtype,
          fun k hk => by
            have he := BC.TypeDecl.fieldTypesExists_replicate_none T_d 0 αs τs 0
            have he' := BC.TypeDecl.fieldTypesExists_replicate_none T_d 0 αs' τs' 0
            simp only [List.replicate_zero] at he he'
            simp only [List.map_nil, he, he']
            exact ((hfs k (he ▸ hk)).retarget_alpha hAR).toSubtype⟩
  obtain ⟨f₀', hwP⟩ := read_write_exists hK (.adt T n false (some (αs', θ)) τs' vs ηs none φ)
  obtain ⟨out, hwK⟩ := read_write_exists hK₀
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀)
  have hwAll : Write root (P ++ .field k₀ :: R)
      (.adt T n false (some (αs', θ)) τs' vs ηs none φ) out :=
    Write.append hK₀ (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl rfl hwP) hwK
  have hal₀ : Value.AllValidLifetimes Γh (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀) :=
    hwf.allLive_read_hctx (.base (π := ⟨π_b.pos, P⟩) hl hK₀)
  obtain ⟨hαs₀, hτs₀, -, -, -⟩ := hal₀
  have hηs₀ : ∀ γ ∈ ηs₀.map some, BC.LftLiveOpt Γh γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨π_b.pos, P⟩) hl hK₀).hidden_subset η (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs₀ hτs₀ n₀
    (fun γ hγ => (hηs₀ γ hγ).valid) (List.getElem_mem hk₀')
  have hK'v := hst'.allValid hτf
  simp only [Value.toBC, List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap] at hK'v
  obtain ⟨hα'v, hτ'v⟩ := BC.Ty.ValidLifetimes_adt.mp hK'v
  have hlive' : ∀ a ∈ αs', BC.LftValid Γh a := by
    intro a' ha'
    exact BC.LftValidV_ofOpt.mp (hα'v _ (List.mem_map_of_mem ha'))
  have hrelax : Env.RelaxStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) := by
    refine ⟨x, root, out, P, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, R, T, n, αs, αs',
      θ, τs, τs', vs, ηs, φ, T_d, f₀', hget, hspK₀, hK₀, hwK, hwfK₀,
      hR.loanSpine, hK, hwP, hT, hdata, hlive', hτ'v,
      fun h => absurd h (Nat.not_le.mpr hcur), ?_, ?_, rfl⟩
    · rw [Value.alphaAt_append hK₀] at hwfK
      simpa only [Value.alphaAt, List.getElem?_eq_getElem hk₀] using hwfK
    · intro T_d' hT' hk'
      cases hT'.unique hT₀
      have hrep := hR.write_toBC hK hwP
      rw [hkill]
      exact (hcg.replace hrep (.refl rfl)).toSubtype
  obtain ⟨-, -, -, hhid₁, hanc₁⟩ := (hrelax.toLeaf hD).simInvariant_cur hinv hcur
  obtain ⟨-, hchain⟩ := Env.FoldPassCarry.hctx_chain_eq (Γ₀ := Γ₀) hhid₁ (fun q => by rw [hanc₁])
  have hget₁ : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    simp [(List.getElem?_eq_some_iff.mp hget).1]
  have hch : ∀ e, (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).childAt e =
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).childAt e := fun e => by
    cases e with
    | _ => rfl
  have hrr₁ : Read out π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    rw [hP'] at hrr ⊢
    exact Write.read_below_foldPass hrK hwAll hch (by simp) hrr
  have hpin₁ : (Ω.update π_b.pos out).PinnablePath α₀ π_b := by
    obtain ⟨x', root', hget', hpa₀⟩ := hpin
    rw [hget] at hget'
    cases hget'
    refine ⟨x, out, hget₁, ?_⟩
    have hpa₀' : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π_b.projs := hpa₀
    rw [hP'] at hpa₀' ⊢
    have h := Write.pinnableAlong_header_foldPass hrK hwAll hch id hpa₀'
    intro P₁ e P₂ y hs hy hb
    refine h P₁ e P₂ y hs hy ?_
    simpa only [hchain] using hb
  have hpa₁ : out.PinAlong π_b.projs := by
    obtain ⟨_, _, hg, hpp⟩ := hpin₁
    rw [hget₁] at hg
    cases hg
    exact Value.PinnableAlong.pinAlong hrr₁ hpp hpa.var_not_mem
  have hrK₀₁ : Read out P (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀) :=
    hwK.readback
  have hidx : Value.alphaAt Γh ∅ out (P ++ .field k₀ :: R) =
      Value.alphaAt Γh (Value.alphaAt Γh ∅ root P) vs₀[k₀] R := by
    rw [Value.alphaAt_append hrK₀₁]
    simp only [Value.alphaAt, List.getElem?_set_self hk₀]
    rw [Value.alphaAt_write_self hwP]
    have hnp' : ¬ (P ++ .field k₀ :: R) <+: P := fun h => by
      have := h.length_le
      simp only [List.length_append, List.length_cons] at this
      omega
    rw [Value.alphaAt_write hwAll hnp']
  have hsl : ∀ (P₁ P₂ : BC.PathElems) (α' : Option Lifetime) (σ₂ : BC.Ty),
      R' = P₁ ++ .loan :: P₂ → BC.Ty.LoanAtFP vs₀[k₀].toBC P₁ (.shrLoan α' σ₂) →
      ¬ BC.NormBad Γh a α' := by
    intro P₁ P₂ α' σ₂ hR' hr hbad
    obtain ⟨β, τ₂, hle, ht⟩ := hcg.shrLoan_upper P₁ P₂ α' σ₂ hR' hr
    have hbβ := hbad.mono_foldPassL hle
    cases β with
    | none => exact BC.NormBad.not_none hbβ
    | some y =>
        refine hτok y (ht.lifetimes_subset ?_) hbβ
        simp only [BC.Ty.lifetimes]
        exact Finset.mem_union_left _ BC.mem_freeLifetimes_some
  refine ⟨out, hrelax, hget₁, hrr₁, hpa₁, hpin₁, hwAll.readback, hidx, ?_⟩
  rw [hidx]
  exact hR.alphaAt_normIdxOK hsl hΑ

/-- **One level of P-RELAX** (`fold_pass_relax_level_of`), the decomposition derived from the
    field typing and the round-trip shapes excluded. -/
theorem fold_pass_relax_level {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b) {P R Q : PathElems} {R' : BC.PathElems} {k₀ k : Nat}
    {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty}
    {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hP : π_b.projs = P ++ .field k₀ :: (R ++ .field k :: Q))
    (hK₀ : Read root P (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hk₀ : k₀ < vs₀.length) (hR : vs₀[k₀].SLPathFP R R')
    (hK : Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    (hns : ∀ T_d, D.HasTypeDecl T T_d → ¬ (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = []))
    {T_d₀ : BC.TypeDecl} (hT₀ : D.HasTypeDecl T₀ T_d₀)
    (hk₀' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length)
    (hst' : BC.Ty.LoanAtFP (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] R'
      (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC)
    (hnos : ¬ BC.LoanOneSidedFP D Δ.toBC (Env.hctx Γ₀ Ω)
      (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀].toBC
      (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] R')
    (hτok : ∀ y ∈ (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀].lifetimes,
      ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y))
    (hΑ : BC.NormIdxOK (Env.hctx Γ₀ Ω) a (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P)) :
    ∃ out, Env.RelaxStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      Read out π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ out.PinAlong π_b.projs ∧
      (Ω.update π_b.pos out).PinnablePath α₀ π_b ∧
      Read out (P ++ .field k₀ :: R) (.adt T n false (some (αs', θ)) τs' vs ηs none φ) ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (P ++ .field k₀ :: R) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀] R ∧
      BC.NormIdxOK (Env.hctx Γ₀ Ω) a (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (P ++ .field k₀ :: R)) := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hspK₀ : root.FoldedSpineAlong P := by
    have hpa₀ := hpa
    rw [hP] at hpa₀
    exact Value.PinAlong.foldedSpine P (Value.PinAlong.prefix_of_append P hpa₀)
  have hwfK₀ := Value.WellFormed.read_at_spine hK₀ (hwf.bindingsWf _ hmemΩ) hspK₀
  have hkill : (Env.hctx Γ₀ Ω).killOpt none = Env.hctx Γ₀ Ω := BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  obtain ⟨hwff, hfield⟩ := hwfK₀.foldedField hk₀
  obtain ⟨-, hty⟩ := hfield T_d₀ hT₀ hk₀'
  have hwfσ : vs₀[k₀].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  have htf := hty.toTransFree hD hwfσ
  rw [hkill] at htf
  rcases BC.SubtypeTF.loanPath_inv_FP (hR.read_toBC hK) hwfσ htf hst' with ⟨Α', hcg⟩ | h
  · exact fold_pass_relax_level_of hinv hcur hget hrr hpa hpin hP hK₀ hk₀ hR hK hT₀ hk₀' hcg
      (.inl hns) hτok hΑ
  · exact absurd h hnos

/-- Proof-only: **the chain of invisible folds below a folded value's field** (#15 (b′-deep)):
    `FoldChainFP Θ Α f τ rest` — `f` is a field typed against `τ` at the index `Α`, and `rest`
    reaches the pass's borrow: either structurally, `τ` having a mutable borrow there (`leaf`), or
    through a path `R` (`Value.SLPathFP`) to an unanchored folded value `K` whose header `τ`
    instantiates to `K'` at `R'`, congruently (`¬ BC.LoanOneSidedFP`), `K`'s ADT not a
    single-constructor existential-free structure, and the chain continues in `K`'s field `k`,
    typed against `K'`'s field type (`step`); or, at the last fold, any ADT with the borrow
    reached structurally in its field (`stepRT`). -/
inductive Env.FoldChainFP (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx) :
    BC.LftSet → Value → BC.Ty → PathElems → Prop
  | leaf {Α : BC.LftSet} {f : Value} {τ : BC.Ty} {Q : PathElems} {β : Option Lifetime}
      {τ'_p τ'_c : BC.Ty} :
      f.StructAlong Q → BC.Ty.StructAt τ (PathElems.toBCS Q) (.mutBorrow β τ'_p τ'_c) →
      Env.FoldChainFP D Δ Θ Α f τ Q
  | step {Α : BC.LftSet} {f : Value} {τ : BC.Ty} {R Q : PathElems} {R' : BC.PathElems}
      {T : String} {n : Nat} {αs αs' : List (Option Lifetime)} {θ : BC.Ty}
      {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
      {f' : Value} :
      f.SLPathFP R R' → Read f R (.adt T n false (some (αs, θ)) τs vs ηs none φ) →
      vs[k]? = some f' →
      (∀ T_d, D.HasTypeDecl T T_d → ¬ (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = [])) →
      BC.Ty.LoanAtFP τ R' (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC →
      ¬ BC.LoanOneSidedFP D Δ.toBC Θ Α f.toBC τ R' →
      (∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length),
          Env.FoldChainFP D Δ Θ (Value.alphaAt Θ Α f R) f'
            (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k] Q) →
      Env.FoldChainFP D Δ Θ Α f τ (R ++ .field k :: Q)
  /-- The last fold of the chain, any ADT (structure round trip included, #15 (b′-loan-rt)),
      with the pass's borrow reached structurally in its field: P-RETYPE
      (`fold_pass_retype_level`) then NORM. -/
  | stepRT {Α : BC.LftSet} {f : Value} {τ : BC.Ty} {R Q : PathElems} {R' : BC.PathElems}
      {T : String} {n : Nat} {αs αs' : List (Option Lifetime)} {θ : BC.Ty}
      {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
      {f' : Value} :
      f.SLPathFP R R' → Read f R (.adt T n false (some (αs, θ)) τs vs ηs none φ) →
      vs[k]? = some f' →
      BC.Ty.LoanAtFP τ R' (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC →
      ¬ BC.LoanOneSidedFP D Δ.toBC Θ Α f.toBC τ R' → f'.StructAlong Q →
      (∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length),
          ∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
            BC.Ty.StructAt (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k] (PathElems.toBCS Q)
              (.mutBorrow β τ'_p τ'_c)) →
      Env.FoldChainFP D Δ Θ Α f τ (R ++ .field k :: Q)
  /-- A round-trip fold at an **intermediate** level of the chain (census C1 (b′-loan-rt), round
      m6): P-RETYPE (`fold_pass_retype_level`, any ADT) then the rest of the chain, at the index
      the raise produces; the raise is not known when the chain is stated, so the rest of the chain
      is asked at every index. -/
  | stepRTMid {Α : BC.LftSet} {f : Value} {τ : BC.Ty} {R Q : PathElems} {R' : BC.PathElems}
      {T : String} {n : Nat} {αs αs' : List (Option Lifetime)} {θ : BC.Ty}
      {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
      {f' : Value} :
      f.SLPathFP R R' → Read f R (.adt T n false (some (αs, θ)) τs vs ηs none φ) →
      vs[k]? = some f' →
      BC.Ty.LoanAtFP τ R' (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC →
      ¬ BC.LoanOneSidedFP D Δ.toBC Θ Α f.toBC τ R' →
      (∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length) (Α'' : BC.LftSet),
          Env.FoldChainFP D Δ Θ Α'' f' (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k] Q) →
      Env.FoldChainFP D Δ Θ Α f τ (R ++ .field k :: Q)

/-- Proof-only: **the shape of #15 (b′-deep)** (current frame, binding not written by the Fold):
    the pass's borrow lies in the field `k₀` of a BC-visible folded value `K₀`, along a chain of
    invisible folds (`Env.FoldChainFP`, any depth). -/
def Env.FoldPassInvisibleFoldDeep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Ω : Env)
    (π : BC.Path) (x : String) (root : Value) (π_b : Path) : Prop :=
  π_b.pos < Ω.curFrame.bindings.length ∧ (∀ τ₀, Ω.toBC.bindings[π.pos]? ≠ some (x, τ₀)) ∧
  ∃ (Q₀ rest : PathElems) (k₀ : Nat) (T₀ : String) (n₀ : Nat) (αs₀ : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs₀ : List BC.Ty) (vs₀ : List Value) (ηs₀ : List Lifetime) (φ₀ : Bool)
    (f₀ : Value),
    π_b.projs = Q₀ ++ .field k₀ :: rest ∧
    Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀) ∧ root.VisibleAlong Q₀ ∧
    vs₀[k₀]? = some f₀ ∧
    ∀ T_d₀, D.HasTypeDecl T₀ T_d₀ →
      ∀ (hk₀ : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        Env.FoldChainFP D Δ (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f₀
          (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] rest

end BorrowCheck.LLBCA

end
