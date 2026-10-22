/-
  BorrowCheck.BC.Proofs.CallableShapeSubst — `callable` (`Value.Callable`)
  is stable under the instantiation of a declaration (`Value.substDecl`), given
  `callable` type arguments at the `Callable`-marked type variables
  (`reports/gamma-callable.md`, § 4).
-/
module

public import BorrowCheck.BC.Proofs.CallableShape
public import BorrowCheck.BC.Proofs.HR.DeclExtend
public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.BC

/-! ### Outermost occurrences

Moved from the definition layer (`BC/DeclWellFormed.lean`) when the condition (i′)
of the well-formed callability conditions, their only definition-layer user, was
removed from `doc/BC/14-adt.typ`. -/

/-- The components of a type that are not under a function-pointer binder nor in
    a type annotation: all its immediate subterms, except for a function pointer,
    which has none, and for the annotations of `⊥` and of a constructor, which are
    only constrained up to layout (`well_formed_layout`). -/
def Value.outermostChildren : Value → List Value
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

/-- `σ` occurs outermost in `τ`, i.e. not under a function-pointer binder
    (the former condition (i′) of `doc/BC/14-adt.typ`, § Well-formed callability
    conditions): `σ` is `τ`, or
    occurs outermost in a component of `τ` (`Value.outermostChildren`). -/
inductive Value.OccursOutermost (σ : Value) : Value → Prop where
  | refl : ∀ {τ : Value}, τ = σ → OccursOutermost σ τ
  | child : ∀ {τ τ' : Value}, τ' ∈ τ.outermostChildren → OccursOutermost σ τ' →
      OccursOutermost σ τ

/-! ### Instantiating under a function-pointer binder

Helpers for the function-pointer cases of the substitution lemmas producing a
layout equivalence: the components are opened at lifetimes fresh for the
declaration, which become extra binders of the declaration instantiated by
themselves (`Value.substDecl_openLft_extend`). -/

/-- Shifting does not change optional free lifetimes. -/
theorem LftVar.map_map_shift_ofOpt (k : Nat) (αs : List (Option Lifetime)) :
    (αs.map LftVar.ofOpt).map (·.map (LftVar.shift k)) = αs.map LftVar.ofOpt := by
  simp only [List.map_map]
  refine List.map_congr_left (fun a _ => ?_)
  cases a with
  | none => rfl
  | some a => rfl

/-- Shifting does not change closed values. -/
theorem Values.shiftLft_of_closed {τs : List Value} (h : ∀ τ ∈ τs, τ.Closed) (k : Nat) :
    τs.map (Value.shiftLft k) = τs := by
  conv_rhs => rw [← List.map_id τs]
  exact List.map_congr_left (fun τ hτ => Value.shiftLft_of_LC τ [] k (h τ hτ) (Nat.zero_le _))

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
theorem Value.substDecl_openBody_fresh {T_d : TypeDecl} {βs : List Lifetime}
    (hT : ∀ β ∈ βs, β ∉ T_d.boundLifetimes) {x : Value}
    (hx : ∀ β ∈ βs, β ∉ x.allLifetimes) (αs : List (Option Lifetime)) {τs : List Value}
    (hτs : ∀ τ ∈ τs, τ.Closed) :
    (x.substDecl T_d ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
        (τs.map (Value.shiftLft 0))).openBody (βs.map some) =
      (x.openBody (βs.map some)).substDecl (T_d.extendLfts βs)
        ((T_d.padArgs αs βs).map LftVar.ofOpt) τs := by
  have h := Value.substDecl_openLft_extend hT x 0 (αs.map LftVar.ofOpt) τs hx
  rw [LftVar.map_map_shift_ofOpt, Values.shiftLft_of_closed hτs, TypeDecl.extendArgs_ofOpt] at h
  rw [LftVar.map_map_shift_ofOpt, Values.shiftLft_of_closed hτs]
  exact h

/-- `callable` is stable under instantiation, by induction on the size of the
    instantiated type (a function-pointer component is instantiated after opening
    it at lifetimes fresh for the declaration, `Value.substDecl_openBody_fresh`). -/
private theorem Value.Callable.substDecl_size {D : DeclCtx} {Δ_d Δ : TyVarCtx} :
    ∀ (N : Nat) (x : Value), x.size < N → x.Callable D Δ_d →
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (τs : List Value),
        (∀ τ ∈ τs, τ.Closed) →
        (∀ a, TyVarCallable Δ_d a → ((T_d.tyArg τs a).getD (.var a)).Callable D Δ) →
        (x.substDecl T_d (αs.map LftVar.ofOpt) τs).Callable D Δ
  | 0, _, hN => absurd hN (Nat.not_lt_zero _)
  | N + 1, x, hN => fun h T_d αs τs hτs hargs => by
    have h₀ := h
    cases h with
    | lit he =>
      subst he
      simp only [Value.substDecl]
      exact .lit rfl
    | var he hv =>
      subst he
      simp only [Value.substDecl]
      exact hargs _ hv
    | @tuple _ υs he hs =>
      subst he
      simp only [Value.size] at hN
      simp only [Value.substDecl]
      refine .tuple rfl (fun i hi => ?_)
      have hi' : i < υs.length := by simpa using hi
      simp only [List.getElem_map]
      exact Value.Callable.substDecl_size N _
        (by have := Values.size_getElem_lt hi'; omega) (hs i hi') T_d αs τs hτs hargs
    | @mutBorrow _ α τ_p τ_c he hp hc =>
      subst he
      simp only [Value.size] at hN
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact .mutBorrow rfl
        (Value.Callable.substDecl_size N _ (by omega) hp T_d αs τs hτs hargs)
        (Value.Callable.substDecl_size N _ (by omega) hc T_d αs τs hτs hargs)
    | @shrBorrow _ α τ he ht =>
      subst he
      simp only [Value.size] at hN
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact .shrBorrow rfl
        (Value.Callable.substDecl_size N _ (by omega) ht T_d αs τs hτs hargs)
    | box he ht =>
      subst he
      simp only [Value.size] at hN
      simp only [Value.substDecl]
      exact .box rfl (Value.Callable.substDecl_size N _ (by omega) ht T_d αs τs hτs hargs)
    | @adt _ U U_d βs υs he hd hc hυs =>
      subst he
      simp only [Value.size] at hN
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine .adt rfl hd hc (fun j hj => ?_)
      have hj' : j < υs.length := by simpa using hj
      simp only [List.getElem_map]
      exact Value.Callable.substDecl_size N _
        (by have := Values.size_getElem_lt hj'; omega) (hυs j hj') T_d αs τs hτs hargs
    | @cons _ U n τs₀ υs he hυs =>
      subst he
      simp only [Value.size] at hN
      simp only [Value.substDecl]
      refine .cons rfl (fun k hk => ?_)
      have hk' : k < υs.length := by simpa using hk
      simp only [List.getElem_map]
      exact Value.Callable.substDecl_size N _
        (by have := Values.size_getElem_lt hk'; omega) (hυs k hk') T_d αs τs hτs hargs
    | @fnPtr _ n C υs υ βs₀ he _ _ _ =>
      subst he
      simp only [Value.size] at hN
      obtain ⟨βs, hfr⟩ := Fresh.exists (
        ((Value.fnPtr n C υs υ).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
        (T_d.boundLifetimes ∪ (Value.fnPtr n C υs υ).allLifetimes)) n
      have hT : ∀ β ∈ βs, β ∉ T_d.boundLifetimes := fun β hβ hm =>
        hfr.not_mem_right hβ (Finset.mem_union_left _ hm)
      have hx : ∀ y : Value,
          (∀ a ∈ y.allLifetimes, a ∈ (Value.fnPtr n C υs υ).allLifetimes) →
          ∀ β ∈ βs, β ∉ y.allLifetimes := fun y hy β hβ hm =>
        hfr.not_mem_right hβ (Finset.mem_union_right _ (hy β hm))
      have hopen := h₀.fnPtr_open hfr.1
      have hfr' : Fresh n βs
          ((Value.fnPtr n C υs υ).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes :=
        hfr.mono Finset.subset_union_left
      simp only [Value.substDecl] at hfr' ⊢
      refine .fnPtr rfl hfr' (fun k hk => ?_) ?_
      · have hk' : k < υs.length := by simpa using hk
        simp only [List.getElem_map]
        rw [Value.substDecl_openBody_fresh hT (hx _ (fun a ha => by
          simp only [Value.allLifetimes, Finset.mem_union]
          exact Or.inl (Or.inr (Values.mem_foldl_allLifetimes (List.getElem_mem hk') ha))))
          αs hτs]
        exact (Value.Callable.substDecl_size N _
          (by rw [Value.size_openBody]; have := Values.size_getElem_lt hk'; omega)
          (hopen.1 k hk') (T_d.extendLfts βs) (T_d.padArgs αs βs) τs hτs hargs)
      · rw [Value.substDecl_openBody_fresh hT (hx _ (fun a ha => by
          simp only [Value.allLifetimes, Finset.mem_union]
          exact Or.inr ha)) αs hτs]
        exact (Value.Callable.substDecl_size N _
          (by rw [Value.size_openBody]; omega)
          hopen.2 (T_d.extendLfts βs) (T_d.padArgs αs βs) τs hτs hargs)

/-- **`callable` is stable under instantiation**: instantiating a
    `callable` type at free lifetime arguments and at closed type arguments that
    are `callable` at the `Callable` type variables of its context yields a
    `callable` type. -/
theorem Value.Callable.substDecl {D : DeclCtx} {Δ_d Δ : TyVarCtx}
    {x : Value} (h : x.Callable D Δ_d) {T_d : TypeDecl}
    (αs : List (Option Lifetime)) {τs : List Value} (hτs : ∀ τ ∈ τs, τ.Closed)
    (hargs : ∀ a, TyVarCallable Δ_d a →
      ((T_d.tyArg τs a).getD (.var a)).Callable D Δ) :
    (x.substDecl T_d (αs.map LftVar.ofOpt) τs).Callable D Δ :=
  Value.Callable.substDecl_size _ x (Nat.lt_succ_self _) h T_d αs τs hτs hargs

/-! ### The outermost `callable` facts of the declared field types

Proof-only predicates (`reports/gamma-wp3.md`, Sessions 11 and 30): the `callable`
facts that the well-formed constructors (`TypeDecl.WellFormedCtors`, fields well
formed in `Δ(T_d)` = `TypeDecl.tyVarCtx`) give about a declared field type and its
outermost subterms, and the hypothesis on the type arguments of an instantiation at
the `Callable`-marked parameters of a declaration. -/

/-- The local `callable` facts at a type: a function pointer is
    `callable`, and so are the arguments of an ADT at its `Callable`-marked
    parameters. -/
def Value.LocalCS (D : DeclCtx) (Δ : TyVarCtx) (τ : Value) : Prop :=
  (∀ (n : Nat) (C : List LftVarConstraint) (τs : List Value) (τ' : Value),
    τ = .fnPtr n C τs τ' → τ.Callable D Δ) ∧
  (∀ (T' : String) (T'_d : TypeDecl) (αs : List (Option Lifetime)) (τs' : List Value),
    τ = .adt T' (αs.map LftVar.ofOpt) τs' → D.HasTypeDecl T' T'_d →
    ∀ l (hl : l < τs'.length), T'_d.callable[l]? = some true →
      τs'[l].Callable D Δ)

/-- The local `callable` facts at every type occurring outermost: what the
    well-formed constructors say about a declared field type, in the context
    `Δ(T_d)` (`TypeDecl.tyVarCtx`, which carries the `Callable` constraints of the
    callability clause; see `Value.WellFormedCS.outermostCS`). -/
def Value.OutermostCS (D : DeclCtx) (Δ : TyVarCtx) (τ : Value) : Prop :=
  ∀ σ : Value, Value.OccursOutermost σ τ → Value.LocalCS D Δ σ

/-- The instantiations of the `Callable` type variables of `T_d` are
    `callable`. -/
def VarCallableHyp (D : DeclCtx) (Δ : TyVarCtx) (T_d : TypeDecl) (τs : List Value) : Prop :=
  ∀ a, TyVarCallable T_d.tyVarCtx a →
    ((T_d.tyArg τs a).getD (.var a)).Callable D Δ

theorem Value.OutermostCS.local {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.OutermostCS D Δ) : τ.LocalCS D Δ :=
  h τ (.refl rfl)

theorem Value.OutermostCS.child {D : DeclCtx} {Δ : TyVarCtx} {τ τ' : Value}
    (h : τ.OutermostCS D Δ) (hc : τ' ∈ τ.outermostChildren) : τ'.OutermostCS D Δ :=
  fun σ hσ => h σ (.child hc hσ)

theorem Value.OutermostCS.of_children {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (hl : τ.LocalCS D Δ) (hc : ∀ c ∈ τ.outermostChildren, c.OutermostCS D Δ) :
    τ.OutermostCS D Δ := by
  intro σ hσ
  cases hσ with
  | refl he =>
    subst he
    exact hl
  | child hm h' => exact hc _ hm σ h'

theorem Value.OutermostCS.fnPtr {D : DeclCtx} {Δ : TyVarCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ' : Value}
    (h : (Value.fnPtr n C τs τ').OutermostCS D Δ) :
    (Value.fnPtr n C τs τ').Callable D Δ :=
  h.local.1 n C τs τ' rfl

theorem Value.OutermostCS.adt {D : DeclCtx} {Δ : TyVarCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (h : (Value.adt T (αs.map LftVar.ofOpt) τs).OutermostCS D Δ) (hd : D.HasTypeDecl T T_d)
    {l : Nat} (hl : l < τs.length) (hc : T_d.callable[l]? = some true) :
    τs[l].Callable D Δ :=
  h.local.2 T T_d αs τs rfl hd l hl hc

/-- The `callable` part of well-formedness holds at the components occurring
    outermost. -/
theorem Value.WellFormedCS.outermostChild {D : DeclCtx} {Δ : TyVarCtx} {τ c : Value}
    (h : τ.WellFormedCS D Δ) (hc : c ∈ τ.outermostChildren) : c.WellFormedCS D Δ := by
  cases τ with
  | lit => simp [Value.outermostChildren] at hc
  | var => simp [Value.outermostChildren] at hc
  | symbolic => simp [Value.outermostChildren] at hc
  | fnPtr => simp [Value.outermostChildren] at hc
  | bot => simp [Value.outermostChildren] at hc
  | tuple vs =>
    rw [Value.WellFormedCS.tuple_iff] at h
    exact h c hc
  | adt T αs vs =>
    rw [Value.WellFormedCS.adt_iff] at h
    exact h.2 c hc
  | cons T n vs us =>
    rw [Value.WellFormedCS.cons_iff] at h
    exact h.2 c hc
  | box v =>
    simp only [Value.outermostChildren, List.mem_singleton] at hc
    subst hc
    exact Value.WellFormedCS.box_iff.mp h
  | mutBorrow α p q =>
    rw [Value.WellFormedCS.mutBorrow_iff] at h
    simp only [Value.outermostChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h.1
    · exact h.2
  | shrBorrow α v =>
    simp only [Value.outermostChildren, List.mem_singleton] at hc
    subst hc
    exact Value.WellFormedCS.shrBorrow_iff.mp h
  | mutLoan α v =>
    simp only [Value.outermostChildren, List.mem_singleton] at hc
    subst hc
    exact Value.WellFormedCS.mutLoan_iff.mp h
  | shrLoan α v =>
    simp only [Value.outermostChildren, List.mem_singleton] at hc
    subst hc
    exact Value.WellFormedCS.shrLoan_iff.mp h
  | resBorrow α p β f =>
    rw [Value.WellFormedCS.resBorrow_iff] at h
    simp only [Value.outermostChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h.1
    · exact h.2
  | resLoan α p q β f =>
    rw [Value.WellFormedCS.resLoan_iff] at h
    simp only [Value.outermostChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  | ifThenElse s a b =>
    rw [Value.WellFormedCS.ifThenElse_iff] at h
    simp only [Value.outermostChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h.1
    · exact h.2

/-- The `callable` part of well-formedness holds locally. -/
theorem Value.WellFormedCS.localCS {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormedCS D Δ) : τ.LocalCS D Δ := by
  refine ⟨fun n C τs τ' he => ?_, fun T' T'_d αs τs' he hd l hl hc => ?_⟩
  · subst he
    exact (Value.WellFormedCS.fnPtr_iff.mp h).1
  · subst he
    exact ((Value.WellFormedCS.adt_iff.mp h).1 T'_d hd l hl hc)

/-- **The `callable` part of well-formedness gives `Value.OutermostCS`**; in
    particular every declared field type, well formed at `Δ(T_d)`, satisfies it
    (this replaces the former condition (i′)). -/
theorem Value.WellFormedCS.outermostCS {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormedCS D Δ) : τ.OutermostCS D Δ := by
  intro σ hσ
  induction hσ with
  | refl he =>
    subst he
    exact h.localCS
  | child hm _ ih => exact ih (h.outermostChild hm)

/-- `callable` of an instantiation, from `VarCallableHyp`. -/
theorem Value.Callable.substDeclHyp {D : DeclCtx} {Δ : TyVarCtx}
    {T_d : TypeDecl} {x : Value} (h : x.Callable D T_d.tyVarCtx)
    (αs : List (Option Lifetime)) {τs : List Value} (hτs : ∀ τ ∈ τs, τ.Closed)
    (hargs : VarCallableHyp D Δ T_d τs) :
    (x.substDecl T_d (αs.map LftVar.ofOpt) τs).Callable D Δ :=
  h.substDecl αs hτs hargs

/-- `SubstWfOk` together with `VarCallableHyp` for both argument lists: the side
    conditions of the variance-soundness inductions (proof-only). -/
structure SubstWfOkC (D : DeclCtx) (T_d : TypeDecl) (Δ : TyVarCtx)
    (τs τs' : List Value) : Prop extends SubstWfOk D T_d Δ τs τs' where
  /-- the first instantiation is `callable` at the `Callable` variables -/
  callable : VarCallableHyp D Δ T_d τs
  /-- … -/
  callable' : VarCallableHyp D Δ T_d τs'
  /-- the first argument list is well formed in the ambient context -/
  argsWF : ∀ v ∈ τs, v.WellFormed D Δ
  /-- … -/
  argsWF' : ∀ v ∈ τs', v.WellFormed D Δ

/-- Instantiating a type well formed in the `Callable`-annotated context of the
    declaration at the first argument list of a `SubstWfOkC` yields a well-formed
    type. -/
theorem SubstWfOkC.wfInst {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {τs τs' : List Value} (hok : SubstWfOkC D T_d Δ τs τs') {αs : List (Option Lifetime)}
    {σ : Value} (h : σ.WellFormed D T_d.tyVarCtx) :
    (σ.substDecl T_d (αs.map LftVar.ofOpt) τs).WellFormed D Δ :=
  (Value.WellFormed.substTy_of hok.decls (le_of_eq hok.len) hok.argsWF
    (fun a ha => Or.inl (by simpa [TypeDecl.tyVarCtx] using ha)) hok.callable σ h).of_eraseFree
    hok.decls (Value.eraseFree_substDecl (fun v hv => (hok.argsWF v hv).closed) σ _
      (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα))

/-- `SubstWfOkC.wfInst` at the second argument list. -/
theorem SubstWfOkC.wfInst' {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {τs τs' : List Value} (hok : SubstWfOkC D T_d Δ τs τs') {αs : List (Option Lifetime)}
    {σ : Value} (h : σ.WellFormed D T_d.tyVarCtx) :
    (σ.substDecl T_d (αs.map LftVar.ofOpt) τs').WellFormed D Δ :=
  (Value.WellFormed.substTy_of hok.decls (le_of_eq hok.len') hok.argsWF'
    (fun a ha => Or.inl (by simpa [TypeDecl.tyVarCtx] using ha)) hok.callable' σ h).of_eraseFree
    hok.decls (Value.eraseFree_substDecl (fun v hv => (hok.argsWF' v hv).closed) σ _
      (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα))

theorem Value.OutermostCS.mutBorrow_of {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {gp gc : Value} (hp : gp.OutermostCS D Δ) (hc : gc.OutermostCS D Δ) :
    (Value.mutBorrow α gp gc).OutermostCS D Δ := by
  refine Value.OutermostCS.of_children ⟨fun _ _ _ _ he => ?_, fun _ _ _ _ he => ?_⟩
    (fun c hm => ?_)
  · cases he
  · cases he
  · simp only [Value.outermostChildren, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact hp
    · exact hc

theorem Value.OutermostCS.mutLoan_of {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {g : Value} (h : g.OutermostCS D Δ) : (Value.mutLoan α g).OutermostCS D Δ := by
  refine Value.OutermostCS.of_children ⟨fun _ _ _ _ he => ?_, fun _ _ _ _ he => ?_⟩
    (fun c hm => ?_)
  · cases he
  · cases he
  · simp only [Value.outermostChildren, List.mem_singleton] at hm
    subst hm
    exact h

end BorrowCheck.BC

end
