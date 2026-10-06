module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Substitution

@[expose] public section

namespace BorrowCheck.BC

theorem Value.symbols_subst_of_symbolFree (σ : Subst)
    (hσ : ∀ a, (σ.applyTy a).symbols = ∅) (v : Value) :
    (v.subst σ).symbols = v.symbols := by
  apply Value.rec
    (motive_1 := fun v => (v.subst σ).symbols = v.symbols)
    (motive_2 := fun vs =>
      (vs.map (Value.subst σ)).foldl (fun acc v => acc ∪ v.symbols) ∅ =
        vs.foldl (fun acc v => acc ∪ v.symbols) ∅)
    (t := v)
  case lit =>
    intro l
    simp only [Value.subst, Value.symbols]
  case var =>
    intro a
    simpa only [Value.subst, Value.symbols, Subst.applyTy] using hσ a
  case tuple =>
    intro vs ih
    simpa only [Value.subst, Value.symbols] using ih
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [Value.subst, Value.symbols, ihp, ihc]
  case shrBorrow =>
    intro α v ih
    simpa only [Value.subst, Value.symbols] using ih
  case mutLoan =>
    intro α v ih
    simpa only [Value.subst, Value.symbols] using ih
  case shrLoan =>
    intro α v ih
    simpa only [Value.subst, Value.symbols] using ih
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Value.subst, Value.symbols, ihp, ihf]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Value.subst, Value.symbols, ihp, ihc, ihf]
  case box =>
    intro v ih
    simpa only [Value.subst, Value.symbols] using ih
  case adt =>
    intro T αs vs ih
    simpa only [Value.subst, Value.symbols] using ih
  case cons =>
    intro T n ts vs iht ihv
    simpa only [Value.subst, Value.symbols] using ihv
  case bot =>
    intro v ih
    simp only [Value.subst, Value.symbols]
  case symbolic =>
    intro s l
    simp only [Value.subst, Value.symbols]
  case ifThenElse =>
    intro s a b iha ihb
    simp only [Value.subst, Value.symbols, iha, ihb]
  case nil =>
    rfl
  case cons =>
    intro v vs ih iht
    simp only [List.map_cons, foldl_union_cons, ih, iht]

end BorrowCheck.BC

end
