module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Moveable

@[expose] public section

namespace BorrowCheck.BC

theorem Value.isMoveable_substSymbols {D : DeclCtx} {Δ : TyVarCtx}
    (v : Value) (σ : SymbolId → SymbolId) :
    (v.substSymbols σ).isMoveable D Δ ↔ v.isMoveable D Δ := by
  apply Value.rec
    (motive_1 := fun v =>
      (v.substSymbols σ).isMoveable D Δ ↔ v.isMoveable D Δ)
    (motive_2 := fun vs =>
      (Values.isMoveable D Δ (vs.map (Value.substSymbols σ)) ↔
        Values.isMoveable D Δ vs) ∧
      ∀ C, Values.isMoveableSel D Δ (vs.map (Value.substSymbols σ)) C ↔
        Values.isMoveableSel D Δ vs C)
    (t := v)
  case lit =>
    intro l
    simp only [Value.substSymbols]
  case var =>
    intro a
    simp only [Value.substSymbols]
  case tuple =>
    intro vs ih
    simp only [Value.substSymbols, Value.isMoveable]
    exact ih.1
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [Value.substSymbols, Value.isMoveable]
  case shrBorrow =>
    intro α v ih
    simp only [Value.substSymbols, Value.isMoveable]
  case mutLoan =>
    intro α v ih
    simp only [Value.substSymbols, Value.isMoveable]
    exact and_congr Iff.rfl ih
  case shrLoan =>
    intro α v ih
    simp only [Value.substSymbols, Value.isMoveable]
    exact and_congr Iff.rfl ih
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Value.substSymbols, Value.isMoveable]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Value.substSymbols, Value.isMoveable]
    exact and_congr Iff.rfl (and_congr Iff.rfl ihf)
  case box =>
    intro v ih
    simp only [Value.substSymbols, Value.isMoveable]
  case adt =>
    intro T αs vs ih
    simp only [Value.substSymbols, Value.isMoveable, ih.2]
  case cons =>
    intro T n τ vs ihτ ih
    simp only [Value.substSymbols, Value.isMoveable]
    exact ih.1
  case bot =>
    intro τ ih
    simp only [Value.substSymbols]
  case fnPtr =>
    intro n C τs τ ihs ih
    simp only [Value.substSymbols, Value.isMoveable]
  case symbolic =>
    intro s t
    simp only [Value.substSymbols, Value.isMoveable]
  case ifThenElse =>
    intro s v₀ v₁ ih₀ ih₁
    simp only [Value.substSymbols, Value.isMoveable]
    exact and_congr ih₀ ih₁
  case nil =>
    exact ⟨Iff.rfl, fun C => Iff.rfl⟩
  case cons =>
    intro v vs ihv ihvs
    refine ⟨and_congr ihv ihvs.1, ?_⟩
    intro C
    cases C with
    | nil => rfl
    | cons b bs =>
        exact and_congr (imp_congr_right fun hb => ihv) (ihvs.2 bs)

end BorrowCheck.BC
