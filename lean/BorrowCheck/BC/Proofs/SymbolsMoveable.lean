module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.Moveable

@[expose] public section

namespace BorrowCheck.BC

theorem Value.isMoveable_substSymbols {D : DeclCtx} {Δ : TyVarCtx}
    (v : Value) (σ : SymbolId → SymbolId) :
    (v.substSymbols σ).isMoveable D Δ ↔ v.isMoveable D Δ := by
  apply Value.rec
    (motive_1 := fun v =>
      (v.substSymbols σ).isMoveable D Δ ↔ v.isMoveable D Δ)
    (motive_2 := fun vs =>
      ∀ v ∈ vs, (v.substSymbols σ).isMoveable D Δ ↔ v.isMoveable D Δ)
    (t := v)
  case lit =>
    intro l
    simp only [Value.substSymbols]
  case var =>
    intro a
    simp only [Value.substSymbols]
  case tuple =>
    intro vs ih
    simp only [Value.substSymbols, Value.isMoveable_tuple, List.forall_mem_map]
    exact forall₂_congr ih
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [Value.substSymbols, Value.isMoveable_mutBorrow]
  case shrBorrow =>
    intro α v ih
    simp only [Value.substSymbols, Value.isMoveable_shrBorrow]
  case mutLoan =>
    intro α v ih
    simp only [Value.substSymbols, Value.isMoveable_mutLoan]
    exact and_congr Iff.rfl ih
  case shrLoan =>
    intro α v ih
    simp only [Value.substSymbols, Value.isMoveable_shrLoan]
    exact and_congr Iff.rfl ih
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Value.substSymbols, Value.isMoveable_resBorrow]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Value.substSymbols, Value.isMoveable_resLoan]
    exact and_congr Iff.rfl (and_congr Iff.rfl ihf)
  case box =>
    intro v ih
    simp only [Value.substSymbols, Value.isMoveable_box]
  case adt =>
    intro T αs vs ih
    simp only [Value.substSymbols, Value.isMoveable_adt, List.length_map, List.getElem_map]
    refine and_congr Iff.rfl (exists_congr fun T_d => exists_congr fun C =>
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun j => ?_))))
    exact forall_congr' fun hj => imp_congr_right fun _ => ih _ (List.getElem_mem hj)
  case cons =>
    intro T n τ vs ihτ ih
    simp only [Value.substSymbols, Value.isMoveable_cons, List.forall_mem_map]
    exact forall₂_congr ih
  case bot =>
    intro τ ih
    simp only [Value.substSymbols]
  case fnPtr =>
    intro n C τs τ ihs ih
    simp only [Value.substSymbols, Value.isMoveable_fnPtr]
  case symbolic =>
    intro s t
    simp only [Value.substSymbols, Value.isMoveable_symbolic]
  case ifThenElse =>
    intro s v₀ v₁ ih₀ ih₁
    simp only [Value.substSymbols, Value.isMoveable_ifThenElse]
    exact and_congr ih₀ ih₁
  case nil =>
    intro v hv
    cases hv
  case cons =>
    intro v vs ihv ihvs w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ihv
    · exact ihvs w hw

end BorrowCheck.BC
