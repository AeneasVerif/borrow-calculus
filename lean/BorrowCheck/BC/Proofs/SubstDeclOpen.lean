/-
  BorrowCheck.BC.Proofs.SubstDeclOpen — instantiating a declaration commutes with
  opening a binder at fresh lifetimes, and the side conditions `SubstWfOkC` of the
  variance-soundness inductions. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.OpenMap
public import BorrowCheck.BC.Proofs.HR.DeclExtend
public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.BC

/-! ### Outermost occurrences -/

/-- The components of a type that are not under a function-pointer binder nor in
    a type annotation: all its immediate subterms, except for a function pointer,
    which has none, and for the annotations of `⊥`, of a constructor and of a set
    of variants, which are only constrained up to layout (`well_formed_layout`). The
    components of a set of variants are the field types of its variants. -/
def Ty.outermostChildren : Ty → List Ty
  | .lit _ => []
  | .var _ => []
  | .tuple τs => τs
  | .mutBorrow _ τ_p τ_c => [τ_p, τ_c]
  | .shrBorrow _ τ => [τ]
  | .mutLoan _ τ => [τ]
  | .shrLoan _ τ => [τ]
  | .resBorrow _ τ_p _ τ_f => [τ_p, τ_f]
  | .resLoan _ τ_p τ_c _ τ_f => [τ_p, τ_c, τ_f]
  | .box τ => [τ]
  | .adt _ _ τs => τs
  | .cons _ _ _ υs => υs
  | .bot _ => []
  | .fnPtr _ _ _ _ => []
  | .symbolic _ _ => []
  | .ifThenElse _ τ₀ τ₁ => [τ₀, τ₁]
  | .variants _ _ V => V.flatMap fun υs? => υs?.getD []

/-- `σ` occurs outermost in `τ`, i.e. not under a function-pointer binder: `σ` is
    `τ`, or occurs outermost in a component of `τ` (`Ty.outermostChildren`). -/
inductive Ty.OccursOutermost (σ : Ty) : Ty → Prop where
  | refl : ∀ {τ : Ty}, τ = σ → OccursOutermost σ τ
  | child : ∀ {τ τ' : Ty}, τ' ∈ τ.outermostChildren → OccursOutermost σ τ' →
      OccursOutermost σ τ

/-! ### Instantiating under a function-pointer binder

Helpers for the function-pointer cases of the substitution lemmas producing a
layout equivalence: the components are opened at lifetimes fresh for the
declaration, which become extra binders of the declaration instantiated by
themselves (`Ty.substDecl_openLft_extend`). -/

/-- Shifting does not change optional free lifetimes. -/
theorem LftVar.map_map_shift_ofOpt (k : Nat) (αs : List (Option Lifetime)) :
    (αs.map LftVar.ofOpt).map (·.map (LftVar.shift k)) = αs.map LftVar.ofOpt := by
  simp only [List.map_map]
  refine List.map_congr_left (fun a _ => ?_)
  cases a with
  | none => rfl
  | some a => rfl

/-- Shifting does not change closed values. -/
theorem Tys.shiftLft_of_closed {τs : List Ty} (h : ∀ τ ∈ τs, τ.Closed) (k : Nat) :
    τs.map (Ty.shiftLft k) = τs := by
  conv_rhs => rw [← List.map_id τs]
  exact List.map_congr_left (fun τ hτ => Ty.shiftLft_of_LC τ [] k (h τ hτ) (Nat.zero_le _))

/-- The padded arguments of a declaration followed by fresh lifetimes, as optional
    free lifetimes. -/
def TypeDecl.padArgs (T_d : TypeDecl) (αs : List (Option Lifetime)) (βs : List Lifetime) :
    List (Option Lifetime) :=
  (List.range T_d.lifetimes.length).map (fun i => (αs[i]?).getD none) ++ βs.map some

theorem TypeDecl.extendArgs_ofOpt (T_d : TypeDecl) (αs : List (Option Lifetime))
    (βs : List Lifetime) :
    T_d.extendArgs (αs.map LftVar.ofOpt) βs = (T_d.padArgs αs βs).map LftVar.ofOpt := by
  simp only [TypeDecl.extendArgs, TypeDecl.padArgs, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left (fun i _ => ?_)
    simp only [Function.comp_apply, List.getElem?_map]
    cases αs[i]? with
    | none => rfl
    | some a => rfl

/-- Opening the instantiation of a component of a function pointer at lifetimes fresh
    for the declaration and the component is instantiating its opening at the
    extended declaration. -/
theorem Ty.substDecl_openBody_fresh {T_d : TypeDecl} {βs : List Lifetime}
    (hT : ∀ β ∈ βs, β ∉ T_d.boundLifetimes) {x : Ty}
    (hx : ∀ β ∈ βs, β ∉ x.fullLifetimes) (αs : List (Option Lifetime)) {τs : List Ty}
    (hτs : ∀ τ ∈ τs, τ.Closed) :
    (x.substDecl T_d ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
        (τs.map (Ty.shiftLft 0))).open (βs.map some) =
      (x.open (βs.map some)).substDecl (T_d.extendLfts βs)
        ((T_d.padArgs αs βs).map LftVar.ofOpt) τs := by
  have h := Ty.substDecl_openLft_extend hT x 0 (αs.map LftVar.ofOpt) τs hx
  rw [LftVar.map_map_shift_ofOpt, Tys.shiftLft_of_closed hτs, TypeDecl.extendArgs_ofOpt] at h
  rw [LftVar.map_map_shift_ofOpt, Tys.shiftLft_of_closed hτs]
  exact h

/-- `SubstWfOk` together with the well-formedness of both argument lists: the side
    conditions of the variance-soundness inductions (proof-only). -/
structure SubstWfOkC (D : DeclCtx) (T_d : TypeDecl) (Δ : TyVarCtx)
    (τs τs' : List Ty) : Prop extends SubstWfOk D T_d Δ τs τs' where
  /-- the first argument list is well formed in the ambient context -/
  argsWF : ∀ v ∈ τs, v.WellFormed D Δ
  /-- … -/
  argsWF' : ∀ v ∈ τs', v.WellFormed D Δ
  /-- the type variables of the declaration have pairwise distinct names
      (`TypeDecl.Consistent`) -/
  nodup : (T_d.typeVars.map TyVarBinder.name).Nodup

/-- Instantiating a type well formed in the type-variable context of the
    declaration at the first argument list of a `SubstWfOkC` yields a well-formed
    type. -/
theorem SubstWfOkC.wfInst {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {τs τs' : List Ty} (hok : SubstWfOkC D T_d Δ τs τs') {αs : List (Option Lifetime)}
    {σ : Ty} (h : σ.WellFormed D T_d.tyVarCtx) :
    (σ.substDecl T_d (αs.map LftVar.ofOpt) τs).WellFormed D Δ :=
  (Ty.WellFormed.substTy_of hok.decls (le_of_eq hok.len) hok.argsWF
    (fun a ha => Or.inl (by simpa [TypeDecl.tyVarCtx] using ha)) σ h).of_eraseFree
    hok.decls (Ty.eraseFree_substDecl (fun v hv => (hok.argsWF v hv).closed) σ _
      (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα))

/-- `SubstWfOkC.wfInst` at the second argument list. -/
theorem SubstWfOkC.wfInst' {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {τs τs' : List Ty} (hok : SubstWfOkC D T_d Δ τs τs') {αs : List (Option Lifetime)}
    {σ : Ty} (h : σ.WellFormed D T_d.tyVarCtx) :
    (σ.substDecl T_d (αs.map LftVar.ofOpt) τs').WellFormed D Δ :=
  (Ty.WellFormed.substTy_of hok.decls (le_of_eq hok.len') hok.argsWF'
    (fun a ha => Or.inl (by simpa [TypeDecl.tyVarCtx] using ha)) σ h).of_eraseFree
    hok.decls (Ty.eraseFree_substDecl (fun v hv => (hok.argsWF' v hv).closed) σ _
      (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα))

end BorrowCheck.BC

end
