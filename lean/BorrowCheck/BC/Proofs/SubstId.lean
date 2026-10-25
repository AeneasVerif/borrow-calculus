module

public import BorrowCheck.BC.Proofs.Binders
public import BorrowCheck.BC.Proofs.Rename
public import BorrowCheck.BC.Proofs.StatementRank

@[expose] public section

namespace BorrowCheck.BC

/-! ### The identity substitution

The substitution `⟨id, var⟩` renames no lifetime and instantiates no type
variable: it leaves every type, operand, rvalue, statement and block unchanged.
It is the substitution of a call to a function without lifetime or type
parameters (`Subst.ofParams_nil`). -/

theorem Subst.ofParams_nil : Subst.ofParams [] [] [] [] = ⟨id, Value.var⟩ := by
  simp only [Subst.ofParams, List.findIdx?_nil, Subst.mk.injEq]
  exact ⟨rfl, trivial⟩

theorem Subst.shift_id : Subst.shift ⟨id, Value.var⟩ = ⟨id, Value.var⟩ := by
  simp only [Subst.shift, Value.shiftLft]

theorem Value.subst_id : ∀ τ : Value, τ.subst ⟨id, Value.var⟩ = τ := by
  apply Value.induct_open
  case lit => intro l; simp only [Value.subst]
  case var => intro a; simp only [Value.subst]
  case symbolic => intro s l; simp only [Value.subst]
  case tuple =>
    intro τs ih
    simp only [Value.subst, Value.tuple.injEq]
    exact (List.map_congr_left fun τ hτ => ih τ hτ).trans (List.map_id' τs)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc
    simp only [Value.subst, ihp, ihc, LftVar.rename_id_fun, Option.map_id, id_eq]
  case shrBorrow =>
    intro α τ ih
    simp only [Value.subst, ih, LftVar.rename_id_fun, Option.map_id, id_eq]
  case mutLoan =>
    intro α τ ih
    simp only [Value.subst, ih, LftVar.rename_id_fun, Option.map_id, id_eq]
  case shrLoan =>
    intro α τ ih
    simp only [Value.subst, ih, LftVar.rename_id_fun, Option.map_id, id_eq]
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf
    simp only [Value.subst, ihp, ihc, ihf, LftVar.rename_id_fun, Option.map_id, id_eq]
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf
    simp only [Value.subst, ihp, ihf, LftVar.rename_id_fun, Option.map_id, id_eq]
  case box =>
    intro τ ih
    simp only [Value.subst, ih]
  case adt =>
    intro T αs τs ih
    simp only [Value.subst, LftVar.rename_id_fun, Option.map_id, Value.adt.injEq, true_and]
    exact ⟨List.map_id αs, (List.map_congr_left fun τ hτ => ih τ hτ).trans (List.map_id' τs)⟩
  case cons =>
    intro T n τs υs ihτ ihυ
    simp only [Value.subst, Value.cons.injEq, true_and]
    exact ⟨(List.map_congr_left fun τ hτ => ihτ τ hτ).trans (List.map_id' τs),
      (List.map_congr_left fun υ hυ => ihυ υ hυ).trans (List.map_id' υs)⟩
  case bot =>
    intro τ ih
    simp only [Value.subst, ih]
  case fnPtr =>
    intro n C τs τ ihs ih _
    simp only [Value.subst, Subst.shift_id, ih, LftVar.rename_id_fun, Option.map_id, id_eq,
      Value.fnPtr.injEq, true_and, and_true]
    exact ⟨List.map_id' C,
      (List.map_congr_left fun τ' hτ' => ihs τ' hτ').trans (List.map_id' τs)⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    simp only [Value.subst, ih₀, ih₁]

theorem Operand.subst_id (op : Operand) : op.subst ⟨id, Value.var⟩ = op := by
  apply Operand.rec
    (motive_1 := fun op => op.subst ⟨id, Value.var⟩ = op)
    (motive_2 := fun ops => ops.map (Operand.subst ⟨id, Value.var⟩) = ops)
    (t := op)
  case move => intro p; simp only [Operand.subst]
  case copy => intro p; simp only [Operand.subst]
  case lit => intro lv; simp only [Operand.subst]
  case tuple =>
    intro ops ih
    simp only [Operand.subst, ih]
  case cons =>
    intro T c αs τs ops ih
    simp only [Operand.subst, ih, List.map_id, Operand.cons.injEq, true_and, and_true]
    exact (List.map_congr_left fun τ _ => Value.subst_id τ).trans (List.map_id' τs)
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simp only [List.map_cons, ih, ihs]

theorem Rvalue.subst_id (rv : Rvalue) : rv.subst ⟨id, Value.var⟩ = rv := by
  cases rv with
  | op op => simp only [Rvalue.subst, Operand.subst_id]
  | new op => simp only [Rvalue.subst, Operand.subst_id]
  | unOp u op => simp only [Rvalue.subst, Operand.subst_id]
  | cast op τ_int => simp only [Rvalue.subst, Operand.subst_id]
  | binOp b op₀ op₁ => simp only [Rvalue.subst, Operand.subst_id]
  | mutBorrow p => rfl
  | shrBorrow p => rfl
  | resBorrow p => rfl
  | fnPtr f n ℓs τs =>
    simp only [Rvalue.subst, LftVar.rename_id_fun, List.map_id, Rvalue.fnPtr.injEq, true_and]
    exact (List.map_congr_left fun τ _ => Value.subst_id τ).trans (List.map_id' τs)

mutual
theorem Statement.subst_id (s : Statement) : s.subst ⟨id, Value.var⟩ = s := by
  cases s with
  | assign p rv => simp only [Statement.subst, Rvalue.subst_id]
  | abort => simp only [Statement.subst]
  | free p => simp only [Statement.subst]
  | «return» => simp only [Statement.subst]
  | «break» m => simp only [Statement.subst]
  | «continue» m => simp only [Statement.subst]
  | nop => simp only [Statement.subst]
  | call p f αs τs ops =>
    have hτ : Value.subst ⟨id, Value.var⟩ = id := funext Value.subst_id
    have hop : Operand.subst ⟨id, Value.var⟩ = id := funext Operand.subst_id
    simp only [Statement.subst, hτ, hop, List.map_id]
  | callPtr p op αs ops =>
    have hop : Operand.subst ⟨id, Value.var⟩ = id := funext Operand.subst_id
    simp only [Statement.subst, hop, List.map_id, id]
  | switch p bs fallback =>
    rw [Statement.subst, litBranches_subst_id bs, fallback_subst_id fallback]
  | «match» p bs =>
    rw [Statement.subst, ctorBranches_subst_id bs]
  | loop b => rw [Statement.subst, Block.subst_id b]
termination_by Statement.rank s
decreasing_by
  all_goals statement_rank_decreasing

theorem Block.subst_id (b : Block) : Block.subst ⟨id, Value.var⟩ b = b := by
  cases b with
  | nil => rfl
  | cons s b =>
    rw [Block.subst, Statement.subst_id s, Block.subst_id b]
termination_by Statement.blockRank b
decreasing_by
  all_goals statement_rank_decreasing

private theorem litBranches_subst_id (bs : PartialMap Literal.Val Block) :
    Statement.substLitBranches ⟨id, Value.var⟩ bs = bs := by
  cases bs with
  | mk dom get =>
    rw [Statement.substLitBranches]
    congr
    funext k hk
    exact Block.subst_id (get k hk)
termination_by Statement.litBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem ctorBranches_subst_id (bs : PartialMap Nat Block) :
    Statement.substCtorBranches ⟨id, Value.var⟩ bs = bs := by
  cases bs with
  | mk dom get =>
    rw [Statement.substCtorBranches]
    congr
    funext k hk
    exact Block.subst_id (get k hk)
termination_by Statement.ctorBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem fallback_subst_id (fallback : Option Block) :
    Statement.substFallback ⟨id, Value.var⟩ fallback = fallback := by
  cases fallback with
  | none => rfl
  | some b => rw [Statement.substFallback, Block.subst_id b]
termination_by Statement.fallbackRank fallback
decreasing_by statement_rank_decreasing
end

end BorrowCheck.BC

end
