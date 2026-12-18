module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.Moveable
public import BorrowCheck.BC.Proofs.LifetimeMaps

@[expose] public section

namespace BorrowCheck.BC

theorem Ty.isMoveable_substSymbolicIds {D : DeclCtx} {Δ : TyVarCtx}
    (v : Ty) (σ : SymbolicId → SymbolicId) :
    (v.substSymbolicIds σ).Moveable D Δ ↔ v.Moveable D Δ := by
  apply Ty.rec
    (motive_1 := fun v =>
      (v.substSymbolicIds σ).Moveable D Δ ↔ v.Moveable D Δ)
    (motive_2 := fun vs =>
      ∀ v ∈ vs, (v.substSymbolicIds σ).Moveable D Δ ↔ v.Moveable D Δ)
    (motive_3 := fun V => ∀ υs, some υs ∈ V →
      ∀ v ∈ υs, (v.substSymbolicIds σ).Moveable D Δ ↔ v.Moveable D Δ)
    (motive_4 := fun υs? => ∀ υs, υs? = some υs →
      ∀ v ∈ υs, (v.substSymbolicIds σ).Moveable D Δ ↔ v.Moveable D Δ)
    (t := v)
  case lit =>
    intro l
    simp only [Ty.substSymbolicIds]
  case var =>
    intro a
    simp only [Ty.substSymbolicIds]
  case tuple =>
    intro vs ih
    simp only [Ty.substSymbolicIds, Ty.isMoveable_tuple, List.forall_mem_map]
    exact forall₂_congr ih
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [Ty.substSymbolicIds, Ty.isMoveable_mutBorrow]
  case shrBorrow =>
    intro α v ih
    simp only [Ty.substSymbolicIds, Ty.isMoveable_shrBorrow]
  case mutLoan =>
    intro α v ih
    simp only [Ty.substSymbolicIds, Ty.isMoveable_mutLoan]
    exact and_congr Iff.rfl ih
  case shrLoan =>
    intro α v ih
    simp only [Ty.substSymbolicIds, Ty.isMoveable_shrLoan]
    exact and_congr Iff.rfl ih
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Ty.substSymbolicIds, Ty.isMoveable_resBorrow]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Ty.substSymbolicIds, Ty.isMoveable_resLoan]
    exact and_congr Iff.rfl (and_congr Iff.rfl ihf)
  case box =>
    intro v ih
    simp only [Ty.substSymbolicIds, Ty.isMoveable_box]
  case adt =>
    intro T αs vs ih
    simp only [Ty.substSymbolicIds, Ty.isMoveable_adt, List.length_map, List.getElem_map]
    refine and_congr Iff.rfl (exists_congr fun T_d => exists_congr fun C =>
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun j => ?_))))
    exact forall_congr' fun hj => imp_congr_right fun _ => ih _ (List.getElem_mem hj)
  case cons =>
    intro T n τ vs ihτ ih
    simp only [Ty.substSymbolicIds, Ty.isMoveable_cons, List.forall_mem_map]
    exact forall₂_congr ih
  case bot =>
    intro τ ih
    simp only [Ty.substSymbolicIds]
  case fnPtr =>
    intro n C τs τ ihs ih
    simp only [Ty.substSymbolicIds, Ty.isMoveable_fnPtr]
  case symbolic =>
    intro s t
    simp only [Ty.substSymbolicIds, Ty.isMoveable_symbolic]
  case ifThenElse =>
    intro s v₀ v₁ ih₀ ih₁
    simp only [Ty.substSymbolicIds, Ty.isMoveable_ifThenElse]
    exact and_congr ih₀ ih₁
  case nil =>
    intro v hv
    cases hv
  case cons =>
    intro v vs ihv ihvs w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ihv
    · exact ihvs w hw
  case variants =>
    intro T τs V _ ihV
    rw [Ty.substSymbolicIds_variants, Ty.isMoveable_variants, Ty.isMoveable_variants,
      Variants.forall_mem_map_optMap]
    exact forall₂_congr fun υs hυs => forall₂_congr fun υ hυ => ihV υs hυs υ hυ
  case nil => exact Variants.forall_nil
  case cons => intro υs? V h₀ h; exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some => intro υs h; exact OptTys.forall_some h

end BorrowCheck.BC
