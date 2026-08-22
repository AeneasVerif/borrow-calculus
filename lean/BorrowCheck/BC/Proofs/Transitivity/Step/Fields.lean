/-
  BorrowCheck.BC.Proofs.Transitivity.Step.Fields — the ADT field premises.

  The field half of the ADT descent: the field list a value presents, promotion,
  the forgettability of an ADT, and the forgettability block.  This is where a
  `Subtype-Adt` element becomes a substitution block, and where `comp₁` is
  strictly paid.
-/
import BorrowCheck.BC.Proofs.Transitivity.Step.Loans

namespace BorrowCheck.BC

/-! ### The field premises of an ADT element

`_field` in the model.  The three *unfolding* rules — `Subtype-Cons`,
`Subtype-Cons-Adt`, `Subtype-Adt-Struct` — each carry one derivation per field,
positioned left-to-right exactly as the chain needs them.  `Subtype-Adt` carries
none: between two *folded* ADTs there is nothing to compare field-wise, and that
is where `Gen.fieldBlock` puts a block instead. -/

/-! ### The field list a value presents

The header chain is glued by `Value.HasAdtArgs.args_eq`: adjacent elements agree
on the value between them, so they agree on its ADT *arguments*.  The field chain
needs the same for the value's *fields*, and there the constructor index matters:
a constructor value presents its own fields `υ⃗`, while a folded ADT presents the
declared field types instantiated at its arguments — for whichever constructor
the chain ends at.

`HasAdtFields` says that, and `eq` is the gluing lemma.  Note that when the value
is a constructor the index is *determined* — the two views' `injection` gives
`n = n'` for free — and only when both views see a folded ADT does the index have
to be supplied. -/

/-- The value presents `fs` as the fields of its `n`-th constructor. -/
def Value.HasAdtFields (D : DeclCtx) (v : Value) (T : String)
    (αs : List (Option Lifetime)) (τs : List Value) (n : Nat)
    (fs : List Value) : Prop :=
  (v = .adt T αs τs ∧ fs = (D.lookup T).fieldTypes n αs τs) ∨
  (∃ υs, v = .cons T n αs τs υs ∧ fs = υs)

/-- **A value determines its field presentation**, given the constructor index —
    the declaration, both argument lists and the field list. -/
theorem Value.HasAdtFields.eq {D : DeclCtx} {v : Value} {T T' : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {n n' : Nat}
    {fs fs' : List Value} (h : v.HasAdtFields D T αs τs n fs)
    (h' : v.HasAdtFields D T' αs' τs' n' fs') (hn : n = n') :
    T = T' ∧ αs = αs' ∧ τs = τs' ∧ fs = fs' := by
  subst hn
  rcases h with ⟨hv, hfs⟩ | ⟨υs, hv, hfs⟩
  · rcases h' with ⟨hv', hfs'⟩ | ⟨υs', hv', hfs'⟩
    · rw [hv] at hv'
      injection hv' with h₁ h₂ h₃
      exact ⟨h₁, h₂, h₃, by rw [hfs, hfs', h₁, h₂, h₃]⟩
    · rw [hv] at hv'
      simp at hv'
  · rcases h' with ⟨hv', hfs'⟩ | ⟨υs', hv', hfs'⟩
    · rw [hv] at hv'
      simp at hv'
    · rw [hv] at hv'
      injection hv' with h₁ _ h₃ h₄ h₅
      exact ⟨h₁, h₃, h₄, by rw [hfs, hfs', h₅]⟩

/-- A constructor value presents its own fields. -/
theorem Value.HasAdtFields.cons {D : DeclCtx} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs υs : List Value} :
    (Value.cons T n αs τs υs).HasAdtFields D T αs τs n υs :=
  Or.inr ⟨υs, rfl, rfl⟩

/-- A folded ADT presents the instantiated declared field types. -/
theorem Value.HasAdtFields.adt {D : DeclCtx} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Value} :
    (Value.adt T αs τs).HasAdtFields D T αs τs n
      ((D.lookup T).fieldTypes n αs τs) :=
  Or.inl ⟨rfl, rfl⟩

/-- The field premises an ADT element carries, with the two field lists it
    relates — each tied to its endpoint by `Value.HasAdtFields`, so that adjacent
    elements can be glued — bounded by the element's own measure. -/
structure AdtFieldsT (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (a b : Value)
    (n s : Nat) (rs : List (Root D Δ)) : Type where
  T : String
  αs : List (Option Lifetime)
  τs : List Value
  αs' : List (Option Lifetime)
  τs' : List Value
  ctor : Nat
  left : List Value
  right : List Value
  ha : a.HasAdtFields D T αs τs ctor left
  hb : b.HasAdtFields D T αs' τs' ctor right
  hlen : left.length = right.length
  fs : ∀ k (hk : k < left.length) (hk' : k < right.length),
    SubtypeT D Δ Γ left[k] right[k]
  hnpromo : ∀ k (hk : k < left.length) (hk' : k < right.length),
    (fs k hk hk').npromo ≤ n
  hsize : ∀ k (hk : k < left.length) (hk' : k < right.length),
    (fs k hk hk').size < s
  /-- **The roots obligation.**  Every field premise is a *child* of the rule it
      came from — all three accepted rules state their fields as premises — so
      the root list the element was read against still covers it. -/
  hroots : ∀ k (hk : k < left.length) (hk' : k < right.length),
    Roots.Covers rs (Root.sub (fs k hk hk'))

/-- **The field premises of an unfolding element.**  `none` for `Subtype-Adt`,
    which is folded on both sides and has none — there `Gen.fieldBlock` supplies
    a block instead. -/
def SubtypeT.adtFields? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (h : SubtypeT D Δ Γ a b) :
    Option (AdtFieldsT D Δ Γ a b h.npromo h.size [Root.sub h]) :=
  match h with
  | .cons hv hv' hadt hlenυ hf =>
      some ⟨_, _, _, _, _, _, _, _, hv ▸ Value.HasAdtFields.cons,
        hv' ▸ Value.HasAdtFields.cons, hlenυ, fun k hk _ => hf k hk,
        fun k hk _ => by
          have := le_sumUpTo (fun j hj => (hf j hj).npromo) k hk
          simp only [SubtypeT.npromo]
          omega,
        fun k hk _ => by
          have := le_sumUpTo (fun j hj => (hf j hj).size) k hk
          simp only [SubtypeT.size]
          omega,
        fun k hk _ => by
          have hs : Roots.Covers [Root.sub (SubtypeT.cons hv hv' hadt hlenυ hf)]
              (Root.sub (SubtypeT.cons hv hv' hadt hlenυ hf)) :=
            Roots.Covers.refl (by simp)
          refine hs.child ?_
          simp only [Root.children]
          exact List.mem_cons_of_mem _ (Roots.mem_ofFam _ _ k hk)⟩
  | .consAdt st hv hv' hadt hn hft hlenυ hf =>
      some ⟨_, _, _, _, _, _, _, _, hv ▸ Value.HasAdtFields.cons,
        Or.inl ⟨hv', hft.symm⟩, hlenυ, fun k hk _ => hf k hk,
        fun k hk _ => by
          have := le_sumUpTo (fun j hj => (hf j hj).npromo) k hk
          simp only [SubtypeT.npromo]
          omega,
        fun k hk _ => by
          have := le_sumUpTo (fun j hj => (hf j hj).size) k hk
          simp only [SubtypeT.size]
          omega,
        fun k hk _ => by
          have hs : Roots.Covers
              [Root.sub (SubtypeT.consAdt st hv hv' hadt hn hft hlenυ hf)]
              (Root.sub (SubtypeT.consAdt st hv hv' hadt hn hft hlenυ hf)) :=
            Roots.Covers.refl (by simp)
          refine hs.child ?_
          simp only [Root.children]
          exact List.mem_cons_of_mem _ (Roots.mem_ofFam _ _ k hk)⟩
  | .adtStruct st hv hv' hone hadt hft hlenυ hf =>
      some ⟨_, _, _, _, _, 0, _, _, Or.inl ⟨hv, hft.symm⟩,
        hv' ▸ Value.HasAdtFields.cons, hlenυ, fun k hk _ => hf k hk,
        fun k hk _ => by
          have := le_sumUpTo (fun j hj => (hf j hj).npromo) k hk
          simp only [SubtypeT.npromo]
          omega,
        fun k hk _ => by
          have := le_sumUpTo (fun j hj => (hf j hj).size) k hk
          simp only [SubtypeT.size]
          omega,
        fun k hk _ => by
          have hs : Roots.Covers
              [Root.sub (SubtypeT.adtStruct st hv hv' hone hadt hft hlenυ hf)]
              (Root.sub (SubtypeT.adtStruct st hv hv' hone hadt hft hlenυ hf)) :=
            Roots.Covers.refl (by simp)
          refine hs.child ?_
          simp only [Root.children]
          exact List.mem_cons_of_mem _ (Roots.mem_ofFam _ _ k hk)⟩
  | _ => none

/-! ### Promotion

The other step that inflates `comp₂` and `comp₃`, and the second of the two that
`comp₁` has to pay for.

A `subst` element whose declared type is a *folded* ADT `U⟨β⃗, σ⃗⟩` has no fields
to descend into — but the chain it belongs to may unfold `U` further along, and
then this element has to supply a comparison of `U`'s `k`-th field.  That field
is `U`'s declared field type instantiated at *this block's own* arguments, which
is again a declared type over `T_d`'s binders: substitution composes
(`Value.substDecl_substDecl`).  So the element is *promoted* to a block over that
larger declared type, with the **same** premise family.

`comp₁` is therefore unchanged — the premises are literally the same `ps` — while
`comp₂` and `comp₃` grow.  That is exactly the trade the measure is built to
pay. -/

/-- **Promotion.**  A block over a folded ADT becomes a block over the ADT's
    `k`-th declared field type, instantiated at the block's own arguments.

    The well-formedness side conditions are `WfVariance.fieldType_wf_false` and
    `TypeDecl.fieldTypes_wellFormed`, both already in
    `BC/Proofs/VarianceTransport.lean`; note the first delivers the variance
    condition at the element's *own* polarity `p`, because
    `p.compose .covariant = p` — so promotion, unlike block birth, needs no
    `Gen.flip`. -/
noncomputable def Gen.fieldPromote {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T_d : TypeDecl} {U : String}
    {βs : List (Option Lifetime)} {σs : List Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hD : D.WellFormed)
    (hv : WfVariance D false p T_d (.adt U βs σs))
    (hwf : (Value.adt U βs σs).WellFormed D T_d.boundTyVarCtx)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
    (n k : Nat) (hk : k < ((D.lookup U).fieldTypes n βs σs).length) :
    { g : Gen D Δ Γ p
        ((((D.lookup U).fieldTypes n βs σs)[k]).substDecl T_d αs τs)
        ((((D.lookup U).fieldTypes n βs σs)[k]).substDecl T_d αs' τs') //
      (g.npromoAt = sumUpTo T_d.typeVars.length
        fun i hi => (ps i hi).npromoAt p) ∧
      g.roots = Roots.ofFamL T_d.typeVars.length
        fun i hi => Root.ofV (ps i hi) } := by
  have hwff := TypeDecl.fieldTypes_wellFormed hD hwf k hk
  exact ⟨.subst T_d (((D.lookup U).fieldTypes n βs σs)[k]) αs αs' τs τs'
    (WfVariance.fieldType_wf_false hD hv hk) hwff
    (Value.WellFormed.arityOk hwff) hα hτsh hok ps, rfl, rfl⟩

/-! ### Forgettability of an ADT

Two rules conclude forgettability of a folded ADT: `Forgettable-Adt`, which asks
the type arguments the *forget clause* selects to be forgettable, and
`Forgettable-Struct`, which asks the fields of the unique constructor to be.  The
view is total.

`Forgettable-Adt`'s premises are indexed by the clause rather than by position,
so bounding one of them against the node means resolving the dependent match in
`ForgettableT.npromo`; `npromo_adt_premise_le` and `size_adt_premise_lt` do that
once. -/

/-- **Every way a folded ADT can be forgettable.**  Total; two rules.
    `Forgettable-Adt` asks the type arguments the forget clause selects to be
    forgettable, `Forgettable-Struct` the fields of the unique constructor. -/
inductive ForgettableT.AdtView (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (ins : Bool) (T : String) (αs : List (Option Lifetime)) (τs : List Value)
    (n s : Nat) (ns : List DerivSkel) : Type where
  | adt (C : ForgetClause)
      (hlenα : (D.lookup T).lifetimes.length = αs.length)
      (hlenτ : (D.lookup T).typeVars.length = τs.length)
      (hC : (D.lookup T).forget = some C)
      (hins : C.inside = true → ins = true)
      (hlft : AdtLftForgettable D Γ T αs)
      (qs : ∀ j (hj : j < τs.length) (ij : Bool),
        C.vars[j]? = some (some ij) → ForgettableT D Δ Γ ij τs[j])
      (hn : ∀ j (hj : j < τs.length) (ij : Bool)
        (hij : C.vars[j]? = some (some ij)), (qs j hj ij hij).npromo ≤ n)
      (hsz : ∀ j (hj : j < τs.length) (ij : Bool)
        (hij : C.vars[j]? = some (some ij)), (qs j hj ij hij).size < s)
      (hnd : ∀ j (hj : j < τs.length) (ij : Bool)
        (hij : C.vars[j]? = some (some ij)),
        (qs j hj ij hij).nodes.Sublist ns) :
      AdtView D Δ Γ ins T αs τs n s ns
  | struct (τf : List Value)
      (hlenα : (D.lookup T).lifetimes.length = αs.length)
      (hlenτ : (D.lookup T).typeVars.length = τs.length)
      (hone : (D.lookup T).constructors.length = 1)
      (hft : (D.lookup T).fieldTypes 0 αs τs = τf)
      (fs : ∀ k (hk : k < τf.length), ForgettableT D Δ Γ ins τf[k])
      (hn : ∀ k (hk : k < τf.length), (fs k hk).npromo ≤ n)
      (hsz : ∀ k (hk : k < τf.length), (fs k hk).size < s)
      (hnd : ∀ k (hk : k < τf.length), (fs k hk).nodes.Sublist ns) :
      AdtView D Δ Γ ins T αs τs n s ns

/-- The ADT forgettability analysis is total. -/
def ForgettableT.adtView {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool}
    {T : String} {αs : List (Option Lifetime)} {τs : List Value}
    (h : ForgettableT D Δ Γ ins (.adt T αs τs)) :
    ForgettableT.AdtView D Δ Γ ins T αs τs h.npromo h.size h.nodes := by
  cases h with
  | adt hv hlenα hlenτ hC hins hlft hs =>
      injection hv with hT hα hτ
      subst hT; subst hα; subst hτ
      refine .adt _ hlenα hlenτ hC hins hlft hs (fun j hj ij hij => ?_)
        (fun j hj ij hij => ?_) (fun j hj ij hij => ?_)
      · simp only [ForgettableT.npromo]
        refine le_trans ?_ (le_sumUpTo _ j hj)
        split
        · rename_i i heq
          have hii : i = ij := by
            rw [hij] at heq
            injection heq with h₁
            injection h₁ with h₂
            exact h₂.symm
          subst hii
          exact Nat.le_refl _
        · rename_i hno
          exact absurd hij (hno ij)
      · have key : ∀ m : Nat, (hs j hj ij hij).size ≤ m →
            (hs j hj ij hij).size < 1 + m := by
          intro m hm; omega
        simp only [ForgettableT.size]
        refine key _ (le_trans ?_ (le_sumUpTo _ j hj))
        split
        · rename_i i heq
          have hii : i = ij := by
            rw [hij] at heq
            injection heq with h₁
            injection h₁ with h₂
            exact h₂.symm
          subst hii
          exact Nat.le_refl _
        · rename_i hno
          exact absurd hij (hno ij)
      · simp only [ForgettableT.nodes, ForgettableT.skel, DerivSkel.nodes,
          map_listUpTo]
        refine List.Sublist.trans ?_ (sublist_flatten_listUpTo _ j hj)
        split
        · rename_i i heq
          have hii : i = ij := by
            rw [hij] at heq
            injection heq with h₁
            injection h₁ with h₂
            exact h₂.symm
          subst hii
          exact List.Sublist.refl _
        · rename_i hno
          exact absurd hij (hno ij)
  | struct hv hlenα hlenτ hone hft fs =>
      injection hv with hT hα hτ
      subst hT; subst hα; subst hτ
      refine .struct _ hlenα hlenτ hone hft fs (fun k hk => ?_) (fun k hk => ?_)
        (fun k hk => ?_)
      · simp only [ForgettableT.npromo]
        exact le_sumUpTo (fun j hj => (fs j hj).npromo) k hk
      · have := le_sumUpTo (fun j hj => (fs j hj).size) k hk
        simp only [ForgettableT.size]
        omega
      · simp only [ForgettableT.nodes, ForgettableT.skel, DerivSkel.nodes,
          map_listUpTo]
        exact sublist_flatten_listUpTo (fun j hj => (fs j hj).skel.nodes) k hk
  | _ => exfalso; simp_all

/-- Swapping the two argument lists of a substitution's well-formedness. -/
theorem SubstWfOk.symm {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {τs τs' : List Value} (h : SubstWfOk D T_d Δ τs τs') :
    SubstWfOk D T_d Δ τs' τs :=
  ⟨h.decls, h.len', h.len, h.args', h.args, h.shape.symm⟩

/-- **Block birth inside a contravariant chain.**  A declared field type is only
    ever checked at `covariant` (`TypeDecl.WfVarianceCond`), so the block is built
    at `covariant` with the two instantiations *swapped* — which is exactly the
    direction a contravariant element's premises run — and read back with
    `Gen.flip`.

    Its charge is unchanged, so `comp₁` is preserved here too.  See §43 of
    `reports/report-main-subtype-trans-height-bound.md`. -/
noncomputable def Gen.fieldBlockContra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hvar : T_d.WfVarianceCond D) (hctors : T_d.WellFormedCtors D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)
        (T_d.lftArg αs (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs' τs)
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
    (n k : Nat) (hn : n < T_d.constructors.length)
    (hk : k < (T_d.ctor n).fields.length) :
    { g : Gen D Δ Γ .contravariant
        (((T_d.ctor n).fields[k]).substDecl T_d αs τs)
        (((T_d.ctor n).fields[k]).substDecl T_d αs' τs') //
      g.npromoAt = sumUpTo T_d.typeVars.length
        fun i hi => (ps i hi).npromoAt .covariant } := by
  have w := Gen.fieldBlock (αs := αs') (αs' := αs) (τs := τs') (τs' := τs)
    hvar hctors hα hτsh hok ps n k hn hk
  exact ⟨.flip w.1, w.2⟩

/-- **Block birth inside an invariant chain.**  An invariant element compares the
    two instantiations in both directions, so it yields two covariant blocks —
    one per direction — combined by `Gen.both`.

    The two blocks charge the two *disjoint halves* of the shared premise family
    (`SubtypeVT.npromoAt_add_reverse`), which is the sandwich the measure was
    designed for; their charges therefore add to exactly the parent's. -/
noncomputable def Gen.fieldBlockInv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hvar : T_d.WfVarianceCond D) (hctors : T_d.WellFormedCtors D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hα' : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)
        (T_d.lftArg αs (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hτsh' : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
    (ps' : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
    (n k : Nat) (hn : n < T_d.constructors.length)
    (hk : k < (T_d.ctor n).fields.length) :
    { g : Gen D Δ Γ .invariant
        (((T_d.ctor n).fields[k]).substDecl T_d αs τs)
        (((T_d.ctor n).fields[k]).substDecl T_d αs' τs') //
      g.npromoAt =
        (sumUpTo T_d.typeVars.length fun i hi => (ps i hi).npromoAt .covariant) +
        (sumUpTo T_d.typeVars.length fun i hi => (ps' i hi).npromoAt .covariant) } := by
  have w := Gen.fieldBlock (αs := αs) (αs' := αs') (τs := τs) (τs' := τs')
    hvar hctors hα hτsh hok ps n k hn hk
  have v := Gen.fieldBlock (αs := αs') (αs' := αs) (τs := τs') (τs' := τs)
    hvar hctors hα' hτsh' hok.symm ps' n k hn hk
  refine ⟨.both w.1 v.1, ?_⟩
  simp only [Gen.npromoAt, w.2, v.2]

/-- **The field of a block over a constructor-valued declared type.**  A `subst`
    element whose declared type is `U.C_n⟨β⃗, σ⃗⟩ υ⃗` already *has* its fields: the
    `k`-th is the block over `υs[k]`.

    Like promotion and unlike block birth, this needs no `Gen.flip`:
    `WfVariance-Cons` checks the declared current field types at the element's own
    polarity, and `WfVariance.cons_inv` hands that back directly. -/
noncomputable def Gen.fieldCurrent {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T_d : TypeDecl} {U : String} {nn : Nat}
    {βs : List (Option Lifetime)} {σs υs : List Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv : WfVariance D false p T_d (.cons U nn βs σs υs))
    (hwf : (Value.cons U nn βs σs υs).WellFormed D T_d.boundTyVarCtx)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
    (k : Nat) (hk : k < υs.length) :
    { g : Gen D Δ Γ p ((υs[k]).substDecl T_d αs τs)
        ((υs[k]).substDecl T_d αs' τs') //
      (g.npromoAt = sumUpTo T_d.typeVars.length
        fun i hi => (ps i hi).npromoAt p) ∧
      g.roots = Roots.ofFamL T_d.typeVars.length
        fun i hi => Root.ofV (ps i hi) } := by
  have hwfk := (Value.WellFormed.cons_iff.mp hwf).2.2 υs[k] (List.getElem_mem hk)
  exact ⟨.subst T_d υs[k] αs αs' τs τs' (hv.cons_inv.2 k hk) hwfk
    (Value.WellFormed.arityOk hwfk) hα hτsh hok ps, rfl, rfl⟩

/-! ### Fields of two *folded* ADTs

The `declSub` field case, and the one sub-case with content: between two folded
ADTs there are **no** field premises to take, so the comparison has to be
*produced* — by variance soundness at the declaration, `TypeDecl.fieldTypes_subtype`.
This is block birth again, one level down, inside the declaration's own context.

Everything it needs comes from `D.WellFormed` and the header: `Consistent`,
`WfVarianceCond` and `WellFormedCtors` by the accessors, and `SubstWfOk` from the
two ADTs' well-formedness plus the shape equality that the header's own argument
premises imply (`SubtypeV.toShape`). -/

/-- **The field comparisons two folded ADTs induce.** -/
theorem Subtype.adtFields_of {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {U : String} {βs βs' : List (Option Lifetime)}
    {σs σs' : List Value}
    (h : Subtype D Δ Γ (.adt U βs σs) (.adt U βs' σs'))
    (hwf : (Value.adt U βs σs).WellFormed D Δ)
    (hwf' : (Value.adt U βs' σs').WellFormed D Δ) (n : Nat) :
    ∀ k (hk : k < ((D.lookup U).fieldTypes n βs σs).length),
      Subtype D Δ Γ ((D.lookup U).fieldTypes n βs σs)[k]
        (((D.lookup U).fieldTypes n βs' σs')[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  obtain ⟨hlenα, hlenτ, hα, hτ⟩ := h.adt_inv_and
  have hwfa := Value.WellFormed.adt_iff.mp hwf
  have hwfa' := Value.WellFormed.adt_iff.mp hwf'
  have hshape : σs.map Value.shape = σs'.map Value.shape := by
    refine List.ext_getElem (by simpa using hlenτ) fun j hj hj' => ?_
    simp only [List.getElem_map]
    exact (hτ j (by simpa using hj) (by simpa using hj')).toShape
  exact TypeDecl.fieldTypes_subtype (hD.consistent U) (hD.wfVarianceCond U)
    (hD.wellFormedCtors U)
    ⟨hD, hwfa.1.2.2, hwfa'.1.2.2, hwfa.2, hwfa'.2, hshape⟩
    hlenα (fun i hi => hα i hi (by omega)) hlenτ
    (fun j hj => hτ j hj (by omega))

/-! ### Forgettability block birth

The forgettability analogue of `Gen.fieldBlock`, and the `FG` state of
`children_FG` in `reports/genchain_model.py`.

`Forgettable-Adt` on a folded ADT gives only the *type arguments* the forget
clause selects; `Forgettable-Cons` on a constructor value needs its **fields**.
Bridging them goes through the declaration, and the declaration-level fact is
literally the first conjunct of `TypeDecl.WfForgettable`
(`BC/DeclWellFormed.lean:248`): every declared field of every constructor is
forgettable at `C.inside` in the declaration's own contexts.

`FGen` keeps that justification in `Prop` and the clause premises as data, so the
block's charge is exactly the premises it carries — the same design, and the same
`rfl` charge equation, as `Gen.subst`. -/

/-- **Forgettability block birth.**  The `k`-th field of the `n`-th constructor is
    forgettable at `C.inside`, symbolically, from the clause premises. -/
noncomputable def FGen.fieldBlock {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {C : ForgetClause} {αs : List (Option Lifetime)}
    {τs : List Value}
    (hD : D.WellFormed) (hwff : T_d.WfForgettable D)
    (hctors : T_d.WellFormedCtors D) (hC : T_d.forget = some C)
    (hlft : LftSubstOk T_d αs T_d.lftCtx Γ)
    (qs : ∀ i (hi : i < T_d.typeVars.length) (ins_i : Bool),
      C.vars[i]? = some (some ins_i) →
      ForgettableT D Δ Γ ins_i
        ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
          (.var (T_d.typeVars[i]).name)))
    (n k : Nat) (hn : n < T_d.constructors.length)
    (hk : k < (T_d.ctor n).fields.length) :
    { f : FGen D Δ Γ C.inside
        (((T_d.ctor n).fields[k]).substDecl T_d αs τs) //
      f.npromo = sumUpTo T_d.typeVars.length fun i hi =>
        match hc : C.vars[i]? with
        | some (some b) => (qs i hi b hc).npromo
        | _ => 0 } := by
  have hmem := TypeDecl.ctor_mem hn
  have hwf := hctors _ hmem k hk
  exact ⟨.subst T_d ((T_d.ctor n).fields[k]) T_d.lftCtx αs τs C hD hC
    (hwff.1 C hC _ hmem _ (List.getElem_mem hk)) hlft qs
    (Value.WellFormed.arityOk hwf), rfl⟩

/-! ### Descending a forgettability block

A `FGen.subst` block is descended along its declared type exactly as a `Gen.subst`
block is: the justification it keeps in `Prop` is inverted structurally, the
clause premises are carried through unchanged, and the declared type shrinks.  So
`comp₁` is preserved and `comp₂` drops, as for subtyping blocks. -/

/-- **Inverting `Forgettable-Box`.** -/
theorem Forgettable.box_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {τ : Value} (h : Forgettable D Δ Γ ins (.box τ)) :
    Forgettable D Δ Γ ins τ := by
  cases h with
  | box hv h' =>
      injection hv with hτ
      subst hτ
      exact h'
  | _ => simp_all

/-- **Inverting `Forgettable-Tuple`.** -/
theorem Forgettable.tuple_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {τs : List Value} (h : Forgettable D Δ Γ ins (.tuple τs)) :
    ∀ i (hi : i < τs.length), Forgettable D Δ Γ ins τs[i] := by
  cases h with
  | tuple hv hs =>
      injection hv with hτ
      subst hτ
      exact hs
  | _ => simp_all

/-- **Descending a forgettability block into a box.**  The clause premises are
    carried through unchanged, so the charge is unchanged and `comp₂` drops. -/
noncomputable def FGen.descBox {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {T_d : TypeDecl} {σ₀ : Value} {Γ_d : LftCtx}
    {αs : List (Option Lifetime)} {τs : List Value} {C : ForgetClause}
    (hD : D.WellFormed) (hC : T_d.forget = some C)
    (hf : Forgettable D T_d.tyVarCtx Γ_d ins (.box σ₀))
    (hlft : LftSubstOk T_d αs Γ_d Γ)
    (qs : ∀ i (hi : i < T_d.typeVars.length) (ins_i : Bool),
      C.vars[i]? = some (some ins_i) →
      ForgettableT D Δ Γ ins_i
        ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
          (.var (T_d.typeVars[i]).name)))
    (har : (Value.box σ₀).ArityOk D) :
    { f : FGen D Δ Γ ins (σ₀.substDecl T_d αs τs) //
      f.npromo = sumUpTo T_d.typeVars.length fun i hi =>
        match hc : C.vars[i]? with
        | some (some b) => (qs i hi b hc).npromo
        | _ => 0 } :=
  ⟨.subst T_d σ₀ Γ_d αs τs C hD hC hf.box_inv hlft qs har, rfl⟩

/-- **Inverting `Forgettable-MutableLoan`**, side condition included. -/
theorem Forgettable.mutLoan_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {α : Option Lifetime} {τ : Value}
    (h : Forgettable D Δ Γ ins (.mutLoan α τ)) :
    Forgettable D Δ Γ ins τ ∧ (ins = true ∨ LftDead Γ α) := by
  cases h with
  | mutLoan hv h' hor =>
      injection hv with hα hτ
      subst hα; subst hτ
      exact ⟨h', hor⟩
  | _ => simp_all

/-- **Inverting `Forgettable-SharedLoan`**, side condition included. -/
theorem Forgettable.shrLoan_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {α : Option Lifetime} {τ : Value}
    (h : Forgettable D Δ Γ ins (.shrLoan α τ)) :
    Forgettable D Δ Γ ins τ ∧ (ins = true ∨ LftDead Γ α) := by
  cases h with
  | shrLoan hv h' hor =>
      injection hv with hα hτ
      subst hα; subst hτ
      exact ⟨h', hor⟩
  | _ => simp_all

/-- **Descending a forgettability block into a tuple component.** -/
noncomputable def FGen.descTuple {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {T_d : TypeDecl} {σs : List Value} {Γ_d : LftCtx}
    {αs : List (Option Lifetime)} {τs : List Value} {C : ForgetClause}
    (hD : D.WellFormed) (hC : T_d.forget = some C)
    (hf : Forgettable D T_d.tyVarCtx Γ_d ins (.tuple σs))
    (hlft : LftSubstOk T_d αs Γ_d Γ)
    (qs : ∀ i (hi : i < T_d.typeVars.length) (ins_i : Bool),
      C.vars[i]? = some (some ins_i) →
      ForgettableT D Δ Γ ins_i
        ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
          (.var (T_d.typeVars[i]).name)))
    (har : (Value.tuple σs).ArityOk D) (i : Nat) (hi : i < σs.length) :
    { f : FGen D Δ Γ ins ((σs[i]).substDecl T_d αs τs) //
      f.npromo = sumUpTo T_d.typeVars.length fun i hi =>
        match hc : C.vars[i]? with
        | some (some b) => (qs i hi b hc).npromo
        | _ => 0 } := by
  simp only [Value.ArityOk] at har
  exact ⟨.subst T_d σs[i] Γ_d αs τs C hD hC (hf.tuple_inv i hi) hlft qs
    (har.get i hi), rfl⟩

/-- **Descending a forgettability block into a mutable loan.**  The side
    condition travels with it: `LftSubstOk` maps a dead lifetime of the
    declaration's context to a dead lifetime of the ambient one. -/
noncomputable def FGen.descMutLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {T_d : TypeDecl} {α : Option Lifetime} {σ₀ : Value}
    {Γ_d : LftCtx} {αs : List (Option Lifetime)} {τs : List Value}
    {C : ForgetClause}
    (hD : D.WellFormed) (hC : T_d.forget = some C)
    (hf : Forgettable D T_d.tyVarCtx Γ_d ins (.mutLoan α σ₀))
    (hlft : LftSubstOk T_d αs Γ_d Γ)
    (qs : ∀ i (hi : i < T_d.typeVars.length) (ins_i : Bool),
      C.vars[i]? = some (some ins_i) →
      ForgettableT D Δ Γ ins_i
        ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
          (.var (T_d.typeVars[i]).name)))
    (har : (Value.mutLoan α σ₀).ArityOk D) :
    { f : FGen D Δ Γ ins (σ₀.substDecl T_d αs τs) //
      f.npromo = sumUpTo T_d.typeVars.length fun i hi =>
        match hc : C.vars[i]? with
        | some (some b) => (qs i hi b hc).npromo
        | _ => 0 } ×'
    PLift (ins = true ∨ LftDead Γ (α.bind (T_d.lftArg αs))) :=
  ⟨⟨.subst T_d σ₀ Γ_d αs τs C hD hC hf.mutLoan_inv.1 hlft qs har, rfl⟩,
    ⟨hf.mutLoan_inv.2.imp_right hlft.2⟩⟩

/-- **Descending a forgettability block into a shared loan.** -/
noncomputable def FGen.descShrLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {T_d : TypeDecl} {α : Option Lifetime} {σ₀ : Value}
    {Γ_d : LftCtx} {αs : List (Option Lifetime)} {τs : List Value}
    {C : ForgetClause}
    (hD : D.WellFormed) (hC : T_d.forget = some C)
    (hf : Forgettable D T_d.tyVarCtx Γ_d ins (.shrLoan α σ₀))
    (hlft : LftSubstOk T_d αs Γ_d Γ)
    (qs : ∀ i (hi : i < T_d.typeVars.length) (ins_i : Bool),
      C.vars[i]? = some (some ins_i) →
      ForgettableT D Δ Γ ins_i
        ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
          (.var (T_d.typeVars[i]).name)))
    (har : (Value.shrLoan α σ₀).ArityOk D) :
    { f : FGen D Δ Γ ins (σ₀.substDecl T_d αs τs) //
      f.npromo = sumUpTo T_d.typeVars.length fun i hi =>
        match hc : C.vars[i]? with
        | some (some b) => (qs i hi b hc).npromo
        | _ => 0 } ×'
    PLift (ins = true ∨ LftDead Γ (α.bind (T_d.lftArg αs))) :=
  ⟨⟨.subst T_d σ₀ Γ_d αs τs C hD hC hf.shrLoan_inv.1 hlft qs har, rfl⟩,
    ⟨hf.shrLoan_inv.2.imp_right hlft.2⟩⟩

/-- **Inverting `Forgettable-Cons`.** -/
theorem Forgettable.cons_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {τs υs : List Value} (h : Forgettable D Δ Γ ins (.cons T n αs τs υs)) :
    ∀ k (hk : k < υs.length), Forgettable D Δ Γ ins υs[k] := by
  cases h with
  | cons hv _ _ _ _ hs =>
      injection hv with hT hn hα hτ hυ
      subst hT; subst hn; subst hα; subst hτ; subst hυ
      exact hs
  | _ => simp_all

/-- **Descending a forgettability block into a constructor's field.** -/
noncomputable def FGen.descCons {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {T_d : TypeDecl} {U : String} {nn : Nat}
    {βs : List (Option Lifetime)} {σs υs : List Value} {Γ_d : LftCtx}
    {αs : List (Option Lifetime)} {τs : List Value} {C : ForgetClause}
    (hD : D.WellFormed) (hC : T_d.forget = some C)
    (hf : Forgettable D T_d.tyVarCtx Γ_d ins (.cons U nn βs σs υs))
    (hlft : LftSubstOk T_d αs Γ_d Γ)
    (qs : ∀ i (hi : i < T_d.typeVars.length) (ins_i : Bool),
      C.vars[i]? = some (some ins_i) →
      ForgettableT D Δ Γ ins_i
        ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
          (.var (T_d.typeVars[i]).name)))
    (har : (Value.cons U nn βs σs υs).ArityOk D) (k : Nat) (hk : k < υs.length) :
    { f : FGen D Δ Γ ins ((υs[k]).substDecl T_d αs τs) //
      f.npromo = sumUpTo T_d.typeVars.length fun i hi =>
        match hc : C.vars[i]? with
        | some (some b) => (qs i hi b hc).npromo
        | _ => 0 } := by
  simp only [Value.ArityOk] at har
  exact ⟨.subst T_d υs[k] Γ_d αs τs C hD hC (hf.cons_inv k hk) hlft qs
    (har.2.2.get k hk), rfl⟩

/-- **A forgettability block over a literal is `Forgettable-Literal`.**  It
    carries no premise, so it can be materialised: its charge is `0`. -/
def FGen.litTrivial {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Value}
    (l : Literal.Ty) :
    { f : FGen D Δ Γ ins ((Value.lit l).substDecl T_d αs τs) //
      f.npromo = 0 ∧ f.declSize = 0 ∧ f.nodes = [] } := by
  rw [Value.substDecl]
  refine ⟨.base (.lit rfl), rfl, rfl, ?_⟩
  simp only [FGen.nodes, ForgettableT.nodes, ForgettableT.skel,
    DerivSkel.nodes, List.map_nil, List.flatten_nil]

/-- **A forgettability block over `⊥` is `Forgettable-Bot`.** -/
def FGen.botTrivial {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Value}
    (σ₀ : Value) :
    { f : FGen D Δ Γ ins ((Value.bot σ₀).substDecl T_d αs τs) //
      f.npromo = 0 ∧ f.declSize = 0 ∧ f.nodes = [] } := by
  rw [Value.substDecl]
  refine ⟨.base (.bot rfl), rfl, rfl, ?_⟩
  simp only [FGen.nodes, ForgettableT.nodes, ForgettableT.skel,
    DerivSkel.nodes, List.map_nil, List.flatten_nil]

/-! ### Weakening the `inside` flag

`Forgettable-Var` and `Forgettable-Adt` state their flag as an implication, and a
forgettability block over a type *variable* hands out a clause premise whose flag
is the clause's, not the block's.  `mono_inside` bridges the two, and — as with
`mono` — it rebuilds the derivation constructor for constructor, so the measure
does not move. -/

/-- **Weakening the `inside` flag.**  `false` is the stronger requirement, so a
    derivation at `inside` transfers to any `inside'` that `inside` forces. -/
def ForgettableT.mono_inside {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins ins' : Bool} {v : Value} :
    ForgettableT D Δ Γ ins v → (ins = true → ins' = true) →
    ForgettableT D Δ Γ ins' v
  | .var h ht himp, hle => .var h ht fun h' => hle (himp h')
  | .box h hf, hle => .box h (hf.mono_inside hle)
  | .tuple h hs, hle => .tuple h fun i hi => (hs i hi).mono_inside hle
  | .lit h, _ => .lit h
  | .mutBorrow h hsub hf, _ => .mutBorrow h hsub hf
  | .mutBorrowEndable h hsub, _ => .mutBorrowEndable h hsub
  | .shrBorrow h, _ => .shrBorrow h
  | .mutLoan h hf hor, hle => .mutLoan h (hf.mono_inside hle) (hor.imp_left hle)
  | .shrLoan h hf hor, hle => .shrLoan h (hf.mono_inside hle) (hor.imp_left hle)
  | .adt h hlenα hlenτ hforget hins hlft hs, hle =>
      .adt h hlenα hlenτ hforget (fun h' => hle (hins h')) hlft hs
  | .cons h hlenα hlenτ hn hlenυ hs, hle =>
      .cons h hlenα hlenτ hn hlenυ fun k hk => (hs k hk).mono_inside hle
  | .struct h hlenα hlenτ hone hft hs, hle =>
      .struct h hlenα hlenτ hone hft fun k hk => (hs k hk).mono_inside hle
  | .bot h, _ => .bot h

theorem ForgettableT.npromo_mono_inside {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins ins' : Bool} {v : Value} :
    ∀ (h : ForgettableT D Δ Γ ins v) (hle : ins = true → ins' = true),
      (h.mono_inside hle).npromo = h.npromo
  | .var _ _ _, _ => rfl
  | .box _ hf, hle => by
      simp only [ForgettableT.mono_inside, ForgettableT.npromo,
        ForgettableT.npromo_mono_inside hf hle]
  | .tuple _ hs, hle => by
      simp only [ForgettableT.mono_inside, ForgettableT.npromo]
      exact sumUpTo_congr fun i hi => ForgettableT.npromo_mono_inside (hs i hi) hle
  | .lit _, _ => rfl
  | .mutBorrow _ _ _, _ => rfl
  | .mutBorrowEndable _ _, _ => rfl
  | .shrBorrow _, _ => rfl
  | .mutLoan _ hf _, hle => by
      simp only [ForgettableT.mono_inside, ForgettableT.npromo,
        ForgettableT.npromo_mono_inside hf hle]
  | .shrLoan _ hf _, hle => by
      simp only [ForgettableT.mono_inside, ForgettableT.npromo,
        ForgettableT.npromo_mono_inside hf hle]
  | .adt _ _ _ _ _ _ _, _ => by
      simp only [ForgettableT.mono_inside, ForgettableT.npromo]
  | .cons _ _ _ _ _ hs, hle => by
      simp only [ForgettableT.mono_inside, ForgettableT.npromo]
      exact sumUpTo_congr fun k hk => ForgettableT.npromo_mono_inside (hs k hk) hle
  | .struct _ _ _ _ _ hs, hle => by
      simp only [ForgettableT.mono_inside, ForgettableT.npromo]
      exact sumUpTo_congr fun k hk => ForgettableT.npromo_mono_inside (hs k hk) hle
  | .bot _, _ => rfl

theorem ForgettableT.size_mono_inside {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins ins' : Bool} {v : Value} :
    ∀ (h : ForgettableT D Δ Γ ins v) (hle : ins = true → ins' = true),
      (h.mono_inside hle).size = h.size
  | .var _ _ _, _ => rfl
  | .box _ hf, hle => by
      simp only [ForgettableT.mono_inside, ForgettableT.size,
        ForgettableT.size_mono_inside hf hle]
  | .tuple _ hs, hle => by
      simp only [ForgettableT.mono_inside, ForgettableT.size]
      exact congrArg _ (sumUpTo_congr fun i hi =>
        ForgettableT.size_mono_inside (hs i hi) hle)
  | .lit _, _ => rfl
  | .mutBorrow _ _ _, _ => rfl
  | .mutBorrowEndable _ _, _ => rfl
  | .shrBorrow _, _ => rfl
  | .mutLoan _ hf _, hle => by
      simp only [ForgettableT.mono_inside, ForgettableT.size,
        ForgettableT.size_mono_inside hf hle]
  | .shrLoan _ hf _, hle => by
      simp only [ForgettableT.mono_inside, ForgettableT.size,
        ForgettableT.size_mono_inside hf hle]
  | .adt _ _ _ _ _ _ _, _ => by
      simp only [ForgettableT.mono_inside, ForgettableT.size]
  | .cons _ _ _ _ _ hs, hle => by
      simp only [ForgettableT.mono_inside, ForgettableT.size]
      exact congrArg _ (sumUpTo_congr fun k hk =>
        ForgettableT.size_mono_inside (hs k hk) hle)
  | .struct _ _ _ _ _ hs, hle => by
      simp only [ForgettableT.mono_inside, ForgettableT.size]
      exact congrArg _ (sumUpTo_congr fun k hk =>
        ForgettableT.size_mono_inside (hs k hk) hle)
  | .bot _, _ => rfl

/-- **Weakening a forgettability derivation's `inside` flag leaves its node set
    unchanged.**  Proved **directly by structural recursion**, not via `skel`:
    `mono_inside` flips the `inside` flag, so `(h.mono_inside hle).skel ≠ h.skel`
    in general, but `DerivSkel.nodes` ignores the flag (and the tag and value —
    it recurses only into children), so the node lists still agree. -/
theorem ForgettableT.nodes_mono_inside {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins ins' : Bool} {v : Value} :
    ∀ (h : ForgettableT D Δ Γ ins v) (hle : ins = true → ins' = true),
      (h.mono_inside hle).nodes = h.nodes
  | .var _ _ _, _ => by
      simp only [ForgettableT.mono_inside, ForgettableT.nodes, ForgettableT.skel,
        DerivSkel.nodes, List.map_nil, List.flatten_nil]
  | .box _ hf, hle => by
      simp only [ForgettableT.mono_inside, ForgettableT.nodes, ForgettableT.skel,
        DerivSkel.nodes, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil]
      exact ForgettableT.nodes_mono_inside hf hle
  | .tuple _ hs, hle => by
      simp only [ForgettableT.mono_inside, ForgettableT.nodes, ForgettableT.skel,
        DerivSkel.nodes]
      exact flatten_map_nodes_listUpTo_congr fun i hi =>
        ForgettableT.nodes_mono_inside (hs i hi) hle
  | .lit _, _ => by
      simp only [ForgettableT.mono_inside, ForgettableT.nodes, ForgettableT.skel,
        DerivSkel.nodes, List.map_nil, List.flatten_nil]
  | .mutBorrow _ _ _, _ => by
      simp only [ForgettableT.mono_inside, ForgettableT.nodes, ForgettableT.skel,
        DerivSkel.nodes, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil]
  | .mutBorrowEndable _ _, _ => by
      simp only [ForgettableT.mono_inside, ForgettableT.nodes, ForgettableT.skel,
        DerivSkel.nodes, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil]
  | .shrBorrow _, _ => by
      simp only [ForgettableT.mono_inside, ForgettableT.nodes, ForgettableT.skel,
        DerivSkel.nodes, List.map_nil, List.flatten_nil]
  | .mutLoan _ hf _, hle => by
      simp only [ForgettableT.mono_inside, ForgettableT.nodes, ForgettableT.skel,
        DerivSkel.nodes, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil]
      exact ForgettableT.nodes_mono_inside hf hle
  | .shrLoan _ hf _, hle => by
      simp only [ForgettableT.mono_inside, ForgettableT.nodes, ForgettableT.skel,
        DerivSkel.nodes, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil]
      exact ForgettableT.nodes_mono_inside hf hle
  | .adt _ _ _ _ _ _ _, _ => by
      simp only [ForgettableT.mono_inside, ForgettableT.nodes, ForgettableT.skel,
        DerivSkel.nodes]
  | .cons _ _ _ _ _ hs, hle => by
      simp only [ForgettableT.mono_inside, ForgettableT.nodes, ForgettableT.skel,
        DerivSkel.nodes]
      exact flatten_map_nodes_listUpTo_congr fun k hk =>
        ForgettableT.nodes_mono_inside (hs k hk) hle
  | .struct _ _ _ _ _ hs, hle => by
      simp only [ForgettableT.mono_inside, ForgettableT.nodes, ForgettableT.skel,
        DerivSkel.nodes]
      exact flatten_map_nodes_listUpTo_congr fun k hk =>
        ForgettableT.nodes_mono_inside (hs k hk) hle
  | .bot _, _ => by
      simp only [ForgettableT.mono_inside, ForgettableT.nodes, ForgettableT.skel,
        DerivSkel.nodes, List.map_nil, List.flatten_nil]

/-- **Inverting `Forgettable-Var`.** -/
theorem Forgettable.var_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {x : String} (h : Forgettable D Δ Γ ins (.var x)) :
    ∃ ins' : Bool, TyVarForget Δ x ins' ∧ (ins' = true → ins = true) := by
  cases h with
  | var hv ht himp =>
      injection hv with hx
      subst hx
      exact ⟨_, ht, himp⟩
  | _ => simp_all

/-- **Handing out a clause premise from a forgettability block.**  A block whose
    declared type is a type *variable* is not symbolic: `Value.substDecl` on
    `.var x` is a lookup, and the block simply *is* the clause premise for that
    parameter, weakened to the block's own `inside` flag.

    The flag weakening is exactly what `Forgettable-Var`'s implication provides,
    and `ForgettableT.npromo_mono_inside` says it costs nothing — so the step is
    `comp₁`-neutral, as its subtyping counterpart `Gen.handOutVar` is.

    The index and the name are passed as bound variables so that `subst` applies;
    the equations coming out of `TypeDecl.tyVarForget_inv` mention the derivation
    they came from (§42.4.2). -/
def FGen.handOutVar {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins ins' : Bool} {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {τs : List Value} {C : ForgetClause}
    (i : Nat) (hi : i < T_d.typeVars.length) (x : String)
    (hname : (T_d.typeVars[i]).name = x)
    (hij : C.vars[i]? = some (some ins'))
    (himp : ins' = true → ins = true)
    (qs : ∀ i (hi : i < T_d.typeVars.length) (b : Bool),
      C.vars[i]? = some (some b) →
      ForgettableT D Δ Γ b
        ((T_d.tyArg τs (T_d.typeVars[i]).name).getD
          (.var (T_d.typeVars[i]).name))) :
    { f : ForgettableT D Δ Γ ins ((Value.var x).substDecl T_d αs τs) //
      f.npromo = (qs i hi ins' hij).npromo ∧
        f.nodes = (qs i hi ins' hij).nodes } := by
  subst hname
  rw [Value.substDecl]
  exact ⟨(qs i hi ins' hij).mono_inside himp,
    ForgettableT.npromo_mono_inside _ himp,
    ForgettableT.nodes_mono_inside _ himp⟩

/-- **Normalising a forgettability block.**  The `FGen` counterpart of
    `Gen.handOut?`: a block over a type variable *is* a clause premise, and one
    over a literal or `⊥` is premise-free.  `comp₁` does not rise and `comp₂`
    strictly drops.

    ⚠ The **`nodes` clause** is the one §99.4 of
    `reports/report-main-subtype-trans-height-bound.md` recorded as missing, and
    it is what an `F`-side node invariant needs: `npromo ≤` is a bound on a
    *count*, which does not transport `Nodup`, whereas `Sublist` does.  The
    `.var` arm is the only one that moves anything, and it moves the clause
    premise out of the family, so `sublist_flatMapUpTo` supplies it; the
    `.lit` / `.bot` arms are premise-free on both sides.

    ⚠ Note the **two matchers over one discriminant**: `FGen.nodes` and
    `FGen.npromo` each match on `C.vars[i]?`, so the two obligations each need
    their own `split`. -/
noncomputable def FGen.handOut? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ins : Bool} {v : Value} (f : FGen D Δ Γ ins v) :
    Option { f' : FGen D Δ Γ ins v //
      f'.npromo ≤ f.npromo ∧ f'.declSize < f.declSize ∧
        f'.nodes.Sublist f.nodes } :=
  match f with
  | .subst T_d (.var x) _ αs τs C _ hC hf _ qs _ => by
      have hv := hf.var_inv
      have hti := TypeDecl.tyVarForget_inv hC hv.choose_spec.1
      have w := FGen.handOutVar (αs := αs) (τs := τs) (C := C) hti.choose
        hti.choose_spec.choose x hti.choose_spec.choose_spec.1
        hti.choose_spec.choose_spec.2 hv.choose_spec.2 qs
      refine some ⟨.base w.1, ?_, ?_, ?_⟩
      · simp only [FGen.npromo, w.2.1]
        refine le_trans ?_ (le_sumUpTo _ _ hti.choose_spec.choose)
        split
        · rename_i b heq
          have hb : b = hv.choose := by
            rw [hti.choose_spec.choose_spec.2] at heq
            injection heq with h₁
            injection h₁ with h₂
            exact h₂.symm
          subst hb
          exact Nat.le_refl _
        · rename_i hno
          exact absurd hti.choose_spec.choose_spec.2 (hno hv.choose)
      · simp only [FGen.declSize, Value.var.sizeOf_spec]
        omega
      · simp only [FGen.nodes, w.2.2]
        refine List.Sublist.trans ?_
          (sublist_flatMapUpTo _ _ hti.choose_spec.choose)
        split
        · rename_i b heq
          have hb : b = hv.choose := by
            rw [hti.choose_spec.choose_spec.2] at heq
            injection heq with h₁
            injection h₁ with h₂
            exact h₂.symm
          subst hb
          exact List.Sublist.refl _
        · rename_i hno
          exact absurd hti.choose_spec.choose_spec.2 (hno hv.choose)
  | .subst T_d (.lit l) _ αs αs' _ _ _ _ _ _ _ => by
      have w := FGen.litTrivial (D := D) (Δ := Δ) (Γ := Γ) (ins := ins)
        (T_d := T_d) (αs := αs) (τs := αs') l
      refine some ⟨w.1, ?_, ?_, ?_⟩
      · rw [w.2.1]
        exact Nat.zero_le _
      · rw [w.2.2.1]
        simp only [FGen.declSize, Value.lit.sizeOf_spec]
        omega
      · rw [w.2.2.2]
        exact List.nil_sublist _
  | .subst T_d (.bot σ₀) _ αs τs _ _ _ _ _ _ _ => by
      have w := FGen.botTrivial (D := D) (Δ := Δ) (Γ := Γ) (ins := ins)
        (T_d := T_d) (αs := αs) (τs := τs) σ₀
      refine some ⟨w.1, ?_, ?_, ?_⟩
      · rw [w.2.1]
        exact Nat.zero_le _
      · rw [w.2.2.1]
        simp only [FGen.declSize, Value.bot.sizeOf_spec]
        omega
      · rw [w.2.2.2]
        exact List.nil_sublist _
  | _ => none

/-- Moving a derivation's endpoints along equations, keeping its measure. -/
def SubtypeT.castEnds {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {x x' y y' : Value} (hx : x = x') (hy : y = y') (h : SubtypeT D Δ Γ x y) :
    { h' : SubtypeT D Δ Γ x' y' //
      h'.npromo = h.npromo ∧ h'.size = h.size ∧ Root.sub h' = Root.sub h } := by
  subst hx; subst hy; exact ⟨h, rfl, rfl, rfl⟩

/-- The field premises of an ADT element **at a variance**.  At `contravariant`
    the underlying derivation runs the other way, so the two field lists come back
    swapped; at `invariant` the two directions produce their lists independently
    and `Value.HasAdtFields.eq` identifies them.

    The constructor index is compared explicitly: in practice the two directions
    always agree (if either endpoint is a constructor value the index is forced,
    and if both are folded then `adtFields?` answers `none` on both), but nothing
    in the types says so, and answering `none` on a mismatch costs nothing. -/
structure AdtFieldsV (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (a b : Value) (n s : Nat) (rs : List (Root D Δ)) : Type where
  T : String
  αs : List (Option Lifetime)
  τs : List Value
  αs' : List (Option Lifetime)
  τs' : List Value
  ctor : Nat
  left : List Value
  right : List Value
  ha : a.HasAdtFields D T αs τs ctor left
  hb : b.HasAdtFields D T αs' τs' ctor right
  hlen : left.length = right.length
  fs : ∀ k (hk : k < left.length) (hk' : k < right.length),
    SubtypeVT D Δ Γ p left[k] right[k]
  hnpromo : ∀ k (hk : k < left.length) (hk' : k < right.length),
    (fs k hk hk').npromo ≤ n
  hsize : ∀ k (hk : k < left.length) (hk' : k < right.length),
    (fs k hk hk').size < s
  /-- **The roots obligation**, variance-indexed. -/
  hroots : ∀ k (hk : k < left.length) (hk' : k < right.length),
    ∀ x ∈ Root.ofV (fs k hk hk'), Roots.Covers rs x

/-- **The field premises of an ADT element, at a variance.** -/
noncomputable def SubtypeVT.adtFields? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Option (AdtFieldsV D Δ Γ p a b h.npromo h.size (Root.ofV h)) :=
  match p, h with
  | _, .covariant h₀ =>
      match h₀.adtFields? with
      | none => none
      | some w =>
          some ⟨w.T, w.αs, w.τs, w.αs', w.τs', w.ctor, w.left, w.right, w.ha,
            w.hb, w.hlen, fun k hk hk' => .covariant (w.fs k hk hk'),
            fun k hk hk' => w.hnpromo k hk hk',
            fun k hk hk' => by
              have := w.hsize k hk hk'
              simp only [SubtypeVT.size]
              omega,
            fun k hk hk' x hx => by
              simp only [Root.ofV, List.mem_cons, List.not_mem_nil,
                or_false] at hx
              subst hx
              simpa only [Root.ofV] using w.hroots k hk hk'⟩
  | _, .contravariant h₀ =>
      match h₀.adtFields? with
      | none => none
      | some w =>
          some ⟨w.T, w.αs', w.τs', w.αs, w.τs, w.ctor, w.right, w.left, w.hb,
            w.ha, w.hlen.symm, fun k hk hk' => .contravariant (w.fs k hk' hk),
            fun k hk hk' => w.hnpromo k hk' hk,
            fun k hk hk' => by
              have := w.hsize k hk' hk
              simp only [SubtypeVT.size]
              omega,
            fun k hk hk' x hx => by
              simp only [Root.ofV, List.mem_cons, List.not_mem_nil,
                or_false] at hx
              subst hx
              simpa only [Root.ofV] using w.hroots k hk' hk⟩
  | _, .invariant h₀ h₁ =>
      match h₀.adtFields?, h₁.adtFields? with
      | some w, some v => by
          exact
            if hc : v.ctor = w.ctor then by
              have hl : v.left = w.right := (v.ha.eq w.hb hc).2.2.2
              have hr : v.right = w.left := (v.hb.eq w.ha hc).2.2.2
              refine some ⟨w.T, w.αs, w.τs, w.αs', w.τs', w.ctor, w.left,
                w.right, w.ha, w.hb, w.hlen,
                fun k hk hk' => .invariant (w.fs k hk hk')
                  (SubtypeT.castEnds (by simp only [hl]) (by simp only [hr])
                    (v.fs k (by rw [hl]; exact hk') (by rw [hr]; exact hk))).1,
                fun k hk hk' => ?_, fun k hk hk' => ?_,
                fun k hk hk' x hx => ?_⟩
              · have h₂ := w.hnpromo k hk hk'
                have h₃ := v.hnpromo k (by rw [hl]; exact hk') (by rw [hr]; exact hk)
                have h₄ := (SubtypeT.castEnds (x' := w.right[k]) (y' := w.left[k])
                  (by simp only [hl]) (by simp only [hr])
                  (v.fs k (by rw [hl]; exact hk') (by rw [hr]; exact hk))).2.1
                simp only [SubtypeVT.npromo]
                omega
              · have h₂ := w.hsize k hk hk'
                have h₃ := v.hsize k (by rw [hl]; exact hk') (by rw [hr]; exact hk)
                have h₄ := (SubtypeT.castEnds (x' := w.right[k]) (y' := w.left[k])
                  (by simp only [hl]) (by simp only [hr])
                  (v.fs k (by rw [hl]; exact hk') (by rw [hr]; exact hk))).2.2.1
                simp only [SubtypeVT.size]
                omega
              · simp only [Root.ofV, List.mem_cons, List.not_mem_nil,
                  or_false] at hx
                have h₄ := (SubtypeT.castEnds (x' := w.right[k]) (y' := w.left[k])
                  (by simp only [hl]) (by simp only [hr])
                  (v.fs k (by rw [hl]; exact hk') (by rw [hr]; exact hk))).2.2.2
                rcases hx with hx | hx
                · subst hx
                  refine (w.hroots k hk hk').mono ?_
                  intro z hz
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                  simp only [Root.ofV, List.mem_cons, List.not_mem_nil, or_false]
                  exact Or.inl hz
                · subst hx
                  rw [h₄]
                  refine (v.hroots k (by rw [hl]; exact hk')
                    (by rw [hr]; exact hk)).mono ?_
                  intro z hz
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                  simp only [Root.ofV, List.mem_cons, List.not_mem_nil, or_false]
                  exact Or.inr hz
            else none
      | _, _ => none

/-- **The general field inversion.**  Whatever rule relates two values that
    present fields for the same constructor, it yields a comparison of those
    fields: the three unfolding rules carry them as premises, `Subtype-Adt`
    produces them by variance soundness at the declaration
    (`Subtype.adtFields_of`), and `Subtype-Refl` gives them by reflexivity.

    This is what a `declSub` element needs, its justification living in
    `Prop`. -/
theorem Subtype.fields_of {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {x y : Value} (h : Subtype D Δ Γ x y) {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {n : Nat}
    {fsx fsy : List Value}
    (hx : x.HasAdtFields D T αs τs n fsx)
    (hy : y.HasAdtFields D T αs' τs' n fsy)
    (hwf : x.WellFormed D Δ) (hwf' : y.WellFormed D Δ) :
    ∀ k (hk : k < fsx.length) (hk' : k < fsy.length),
      Subtype D Δ Γ fsx[k] fsy[k] := by
  cases h with
  | refl heq =>
      subst heq
      have hfe : fsx = fsy := (hx.eq hy rfl).2.2.2
      subst hfe
      exact fun _ _ _ => .refl rfl
  | adt hv hv' hlenα hα hlenτ hτ =>
      subst hv; subst hv'
      rcases hx with ⟨hxv, hfx⟩ | ⟨_, hxv, _⟩
      · rcases hy with ⟨hyv, hfy⟩ | ⟨_, hyv, _⟩
        · injection hxv with h₁ h₂ h₃
          injection hyv with _ h₅ h₆
          subst h₁; subst h₂; subst h₃; subst h₅; subst h₆
          subst hfx; subst hfy
          intro k hk _
          exact Subtype.adtFields_of hD (.adt rfl rfl hlenα hα hlenτ hτ) hwf hwf'
            n k hk
        · simp at hyv
      · simp at hxv
  | cons hv hv' hadt hlenυ hf =>
      subst hv; subst hv'
      rcases hx with ⟨hxv, _⟩ | ⟨υx, hxv, hfx⟩
      · simp at hxv
      · rcases hy with ⟨hyv, _⟩ | ⟨υy, hyv, hfy⟩
        · simp at hyv
        · injection hxv with _ _ _ _ h₅
          injection hyv with _ _ _ _ h₅'
          subst h₅; subst h₅'; subst hfx; subst hfy
          exact fun k hk _ => hf k hk
  | consAdt hv hv' hadt hn hft hlenυ hf =>
      subst hv; subst hv'
      rcases hx with ⟨hxv, _⟩ | ⟨υx, hxv, hfx⟩
      · simp at hxv
      · rcases hy with ⟨hyv, hfy⟩ | ⟨_, hyv, _⟩
        · injection hxv with h₁ h₂ _ _ h₅
          injection hyv with _ h₅' h₆'
          subst h₁; subst h₂; subst h₅; subst h₅'; subst h₆'; subst hfx
          subst hft; subst hfy
          exact fun k hk _ => hf k hk
        · simp at hyv
  | adtStruct hv hv' hone hadt hft hlenυ hf =>
      subst hv; subst hv'
      rcases hx with ⟨hxv, hfx⟩ | ⟨_, hxv, _⟩
      · rcases hy with ⟨hyv, _⟩ | ⟨υy, hyv, hfy⟩
        · simp at hyv
        · injection hxv with h₁ h₂ h₃
          injection hyv with _ h₅' _ _ h₈'
          subst h₁; subst h₂; subst h₃; subst h₅'; subst h₈'
          subst hft; subst hfx; subst hfy
          exact fun k hk _ => hf k hk
      · simp at hxv
  | _ => exfalso; simp_all [Value.HasAdtFields]

/-- The variance-indexed companion of `Subtype.fields_of`. -/
theorem SubtypeV.fields_of {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {x y : Value} (h : SubtypeV D Δ Γ p x y)
    {T : String} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    {n : Nat} {fsx fsy : List Value}
    (hx : x.HasAdtFields D T αs τs n fsx)
    (hy : y.HasAdtFields D T αs' τs' n fsy)
    (hwf : x.WellFormed D Δ) (hwf' : y.WellFormed D Δ) :
    ∀ k (hk : k < fsx.length) (hk' : k < fsy.length),
      SubtypeV D Δ Γ p fsx[k] fsy[k] := by
  cases h with
  | covariant h =>
      exact fun k hk hk' => .covariant (h.fields_of hD hx hy hwf hwf' k hk hk')
  | contravariant h =>
      exact fun k hk hk' =>
        .contravariant (h.fields_of hD hy hx hwf' hwf k hk' hk)
  | invariant h h' =>
      exact fun k hk hk' =>
        .invariant (h.fields_of hD hx hy hwf hwf' k hk hk')
          (h'.fields_of hD hy hx hwf' hwf k hk' hk)

/-- The fields a well-formed value presents are well formed. -/
theorem Value.HasAdtFields.wellFormed {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {v : Value} {T : String} {βs : List (Option Lifetime)}
    {σs : List Value} {ctor : Nat} {fs : List Value}
    (h : v.HasAdtFields D T βs σs ctor fs) (hwf : v.WellFormed D Δ)
    (k : Nat) (hk : k < fs.length) : (fs[k]).WellFormed D Δ := by
  rcases h with ⟨hv, hfs⟩ | ⟨υs, hv, hfs⟩
  · subst hv; subst hfs
    exact TypeDecl.fieldTypes_wellFormed hD hwf k hk
  · subst hv; subst hfs
    exact (Value.WellFormed.cons_iff.mp hwf).2.2 _ (List.getElem_mem hk)

/-- **The field of a `declSub` element.**  The declaration's own comparison is
    descended along its two declared types by `SubtypeV.fields_of`, and the result
    is again a `declSub`: nothing is materialised, so the element still costs
    nothing in `comp₁` or `comp₃`, and `comp₂` drops because the declared types
    shrink to a field each. -/
noncomputable def Gen.fieldDeclSub {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T_d : TypeDecl} {σ_c σ_p : Value} {Γ_d : LftCtx}
    {αs : List (Option Lifetime)} {τs : List Value} {T : String}
    {βs βs' : List (Option Lifetime)} {σs σs' : List Value} {n : Nat}
    {fc fp : List Value}
    (hD : D.WellFormed)
    (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (hc : σ_c.HasAdtFields D T βs σs n fc)
    (hp : σ_p.HasAdtFields D T βs' σs' n fp)
    (hwfc : σ_c.WellFormed D T_d.tyVarCtx)
    (hwfp : σ_p.WellFormed D T_d.tyVarCtx)
    (harc : ∀ k (hk : k < fc.length), (fc[k]).ArityOk D)
    (harp : ∀ k (hk : k < fp.length), (fp[k]).ArityOk D)
    (k : Nat) (hk : k < fc.length) (hk' : k < fp.length) :
    { g : Gen D Δ Γ p ((fc[k]).substDecl T_d αs τs)
        ((fp[k]).substDecl T_d αs τs) //
      g.npromoAt = 0 ∧ g.mass = 0 ∧ g.roots = [] } :=
  ⟨.declSub T_d (fc[k]) (fp[k]) Γ_d αs τs hD
    (hsub.fields_of hD hc hp hwfc hwfp k hk hk') hok (harc k hk) (harp k hk')
    (hc.wellFormed hD hwfc k hk) (hp.wellFormed hD hwfp k hk'), rfl, rfl, rfl⟩

/-! ### The field elements of a chain element

`AdtFieldsG` is the `Gen`-level field view, parameterised by the constructor
index — which, unlike the ADT *arguments*, a folded ADT does not determine: it is
fixed by wherever the chain unfolds, and has to be supplied.  Elements that *do*
determine it (constructor values, and the unfolding rules) check it and answer
`none` on a mismatch. -/

/-- **The field premises an `adtFields?` view exposes never raise the charge.**
    `Subtype-Cons` hands over its fields (a tuple-like subset); `Subtype-Cons-Adt`
    and `Subtype-Adt-Struct` hand over theirs under a dropped unfold node (a
    strict subset — the consumed node is the slack).  Every other rule has no
    field view. -/
theorem SubtypeT.adtFields?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {a b : Value} (h : SubtypeT D Δ Γ a b) w,
      w ∈ h.adtFields? → ∀ k hk hk', (w.fs k hk hk').nodes.Sublist h.nodes
  | _, _, .cons hv hv' hadt hlenυ hf, w, hw => by
      simp only [SubtypeT.adtFields?] at hw
      rw [Option.mem_def] at hw; injection hw with hw'; subst hw'
      intro k hk _
      show (hf k hk).nodes.Sublist _
      simp only [SubtypeT.nodes, SubtypeT.skel, DerivSkel.nodes_ordinary .cons rfl]
      exact sublist_flatten_map_nodes_of_mem
        (List.mem_cons_of_mem _ (mem_listUpTo (fun k hk => (hf k hk).skel) k hk))
  | _, _, .consAdt st hv hv' hadt hn hft hlenυ hf, w, hw => by
      simp only [SubtypeT.adtFields?] at hw
      rw [Option.mem_def] at hw; injection hw with hw'; subst hw'
      intro k hk _
      show (hf k hk).nodes.Sublist _
      simp only [SubtypeT.nodes, SubtypeT.skel,
        DerivSkel.nodes_unfold .consAdt rfl]
      exact List.Sublist.trans (sublist_flatten_map_nodes_of_mem
        (List.mem_cons_of_mem _ (mem_listUpTo (fun k hk => (hf k hk).skel) k hk)))
        (List.sublist_cons_self _ _)
  | _, _, .adtStruct st hv hv' hone hadt hft hlenυ hf, w, hw => by
      simp only [SubtypeT.adtFields?] at hw
      rw [Option.mem_def] at hw; injection hw with hw'; subst hw'
      intro k hk _
      show (hf k hk).nodes.Sublist _
      simp only [SubtypeT.nodes, SubtypeT.skel,
        DerivSkel.nodes_unfold .adtStruct rfl]
      exact List.Sublist.trans (sublist_flatten_map_nodes_of_mem
        (List.mem_cons_of_mem _ (mem_listUpTo (fun k hk => (hf k hk).skel) k hk)))
        (List.sublist_cons_self _ _)
  | _, _, .refl _, w, hw => by simp [SubtypeT.adtFields?] at hw
  | _, _, .mutBorrow _ _ _ _ _, w, hw => by simp [SubtypeT.adtFields?] at hw
  | _, _, .shrBorrow _ _ _ _, w, hw => by simp [SubtypeT.adtFields?] at hw
  | _, _, .mutLoan _ _ _ _, w, hw => by simp [SubtypeT.adtFields?] at hw
  | _, _, .shrLoan _ _ _ _, w, hw => by simp [SubtypeT.adtFields?] at hw
  | _, _, .box _ _ _, w, hw => by simp [SubtypeT.adtFields?] at hw
  | _, _, .tuple _ _ _ _, w, hw => by simp [SubtypeT.adtFields?] at hw
  | _, _, .adt _ _ _ _ _ _, w, hw => by simp [SubtypeT.adtFields?] at hw
  | _, _, .bot _ _ _ _, w, hw => by simp [SubtypeT.adtFields?] at hw
  | _, _, .mutBorrowDeadRight _ _ _ _ _, w, hw => by simp [SubtypeT.adtFields?] at hw
  | _, _, .shrBorrowDeadRight _ _ _ _, w, hw => by simp [SubtypeT.adtFields?] at hw
  | _, _, .mutLoanDeadLeft _ _ _ _, w, hw => by simp [SubtypeT.adtFields?] at hw
  | _, _, .shrLoanDeadLeft _ _ _ _, w, hw => by simp [SubtypeT.adtFields?] at hw
  | _, _, .mutLoanRight _ _ _ _, w, hw => by simp [SubtypeT.adtFields?] at hw
  | _, _, .mutLoanSame _ _ _, w, hw => by simp [SubtypeT.adtFields?] at hw
  | _, _, .shrLoanRight _ _ _, w, hw => by simp [SubtypeT.adtFields?] at hw

/-- Casting a field premise's endpoints keeps its nodes. -/
theorem SubtypeT.castEnds_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {x x' y y' : Value} (hx : x = x') (hy : y = y') (h : SubtypeT D Δ Γ x y) :
    (SubtypeT.castEnds hx hy h).1.nodes = h.nodes := by
  subst hx; subst hy; rfl

/-- **The field premises a `SubtypeVT` `adtFields?` view exposes never raise the
    charge**, threading through variance. -/
theorem SubtypeVT.adtFields?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} :
    ∀ {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) w,
      w ∈ h.adtFields? → ∀ k hk hk', (w.fs k hk hk').nodes.Sublist h.nodes
  | _, _, _, .covariant h₀, w, hw => by
      simp only [SubtypeVT.adtFields?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw; injection hw with hw'; subst hw'
          intro k hk hk'
          show (SubtypeVT.covariant (v.fs k hk hk')).nodes.Sublist _
          rw [SubtypeVT.nodes_covariant, SubtypeVT.nodes_covariant]
          exact SubtypeT.adtFields?_nodes_subset h₀ v
            (by rw [Option.mem_def]; exact hv) k hk hk'
  | _, _, _, .contravariant h₀, w, hw => by
      simp only [SubtypeVT.adtFields?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw; injection hw with hw'; subst hw'
          intro k hk hk'
          show (SubtypeVT.contravariant (v.fs k hk' hk)).nodes.Sublist _
          rw [SubtypeVT.nodes_contravariant, SubtypeVT.nodes_contravariant]
          exact SubtypeT.adtFields?_nodes_subset h₀ v
            (by rw [Option.mem_def]; exact hv) k hk' hk
  | _, _, _, .invariant h₀ h₁, w, hw => by
      simp only [SubtypeVT.adtFields?] at hw
      split at hw
      case _ wv vv hwv hvv =>
          split at hw
          case isTrue hc =>
              rw [Option.mem_def] at hw; injection hw with hw'; subst hw'
              intro k hk hk'
              show (SubtypeVT.invariant (wv.fs k hk hk')
                (SubtypeT.castEnds _ _ (vv.fs k _ _)).1).nodes.Sublist _
              rw [SubtypeVT.nodes_invariant, SubtypeVT.nodes_invariant,
                SubtypeT.castEnds_nodes]
              exact append_sublist_append
                (SubtypeT.adtFields?_nodes_subset h₀ wv
                  (by rw [Option.mem_def]; exact hwv) k hk hk')
                (SubtypeT.adtFields?_nodes_subset h₁ vv
                  (by rw [Option.mem_def]; exact hvv) k _ _)
          case isFalse => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)

/-- The `Gen`-level field view, at a given constructor index.

    **Only `comp₁` is bounded.**  `comp₂` and `comp₃` may *grow* here: block birth
    introduces a declared type where there was none, and promotion replaces a
    declared type by a larger one.  That is by design — the field descent is one
    of the two transitions `comp₁` pays for, and the chain-level statement is that
    `comp₁` strictly drops because the chain consumes the `Subtype-Adt-Struct` or
    `Subtype-Cons-Adt` node that unfolded the ADT. -/
structure AdtFieldsG (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (a b : Value) (ctor n : Nat) (rs : List (Root D Δ))
    (ns : List DerivSkel) : Type where
  T : String
  αs : List (Option Lifetime)
  τs : List Value
  αs' : List (Option Lifetime)
  τs' : List Value
  left : List Value
  right : List Value
  ha : a.HasAdtFields D T αs τs ctor left
  hb : b.HasAdtFields D T αs' τs' ctor right
  hlen : left.length = right.length
  fs : ∀ k (hk : k < left.length) (hk' : k < right.length),
    Gen D Δ Γ p left[k] right[k]
  hnpromo : ∀ k (hk : k < left.length) (hk' : k < right.length),
    (fs k hk hk').npromoAt ≤ n
  /-- **The roots obligation.**  Three of the five branches return *children* of
      what the element held (`Roots.Covers.child`); the two block branches return
      a block over the **same** premise family, so the root list is literally
      unchanged (`Roots.Covers.refl`); a `declSub` holds nothing. -/
  hroots : ∀ k (hk : k < left.length) (hk' : k < right.length),
    ∀ x ∈ (fs k hk hk').roots, Roots.Covers rs x
  /-- **The node-set analogue of `hroots`**: each field element's ADT-unfolding
      nodes are among `ns` (the parent's `Gen.nodes`).  At the two block branches
      (`consAdtFields`/`adtAdtFields`) the field block carries only the premise
      family, so `ns` is that family and the `Sublist` is an equality; the consumed
      `Subtype-Cons-Adt`/`Subtype-Adt-Struct` node is a *chain*-level drop, not
      captured here. -/
  hnodes : ∀ k (hk : k < left.length) (hk' : k < right.length),
    (fs k hk hk').nodes.Sublist ns

/-! ### Block birth at a `Subtype-Adt` element

`Subtype-Adt` compares two *folded* ADTs, so it has no field premises and
`SubtypeT.adtFields?` answers `none` on it — and, before this arm,
`Gen.baseAdtFields?` did too.  That `none` is precisely the shape
`composeFuel`'s fallback was still holding (§56.3, §113.3).

What such an element *does* have is the type-argument premise family
`τ⃗ ≤ τ⃗'`, and that is exactly what a **substitution block** over the `k`-th
declared field type needs (`Gen.fieldBlock`): the two field types being compared
are one declared type at two instantiations.  So the arm below turns a
`Subtype-Adt` `base` element into the same block family `Gen.adtAdtFields`
already produces for a `subst` element over a folded ADT.

The side conditions a block needs — the declaration is well formed, both
argument lists are well formed at the ambient context and carry the declared
arity, and the constructor index is in range — are **not** recoverable from
`SubtypeT.adt` alone: `SubtypeT` carries no well-formedness, and the field views
are not threaded any.  They are taken here as a `Classical.propDecidable` guard,
exactly as `composeField` takes its split (§51.3).  When they hold the arm
fires; when they do not the view answers `none`, as it did before.  **The change
is therefore monotone: `none` can only become `some`.** -/

/-- Transporting a family concatenation along an equality of its length. -/
theorem flatMapUpTo_eq_of_len {α : Type} {n m : Nat} (hnm : n = m)
    (f : (i : Nat) → i < n → List α) (g : (i : Nat) → i < m → List α)
    (hfg : ∀ i (hi : i < n) (hi' : i < m), f i hi = g i hi') :
    flatMapUpTo n f = flatMapUpTo m g := by
  subst hnm; exact flatMapUpTo_congr fun i hi => hfg i hi hi

/-- Transporting a family sum along an equality of its length. -/
theorem sumUpTo_eq_of_len {n m : Nat} (hnm : n = m)
    (f : (i : Nat) → i < n → Nat) (g : (i : Nat) → i < m → Nat)
    (hfg : ∀ i (hi : i < n) (hi' : i < m), f i hi = g i hi') :
    sumUpTo n f = sumUpTo m g := by
  subst hnm; exact sumUpTo_congr fun i hi => hfg i hi hi

theorem Roots.ofFamL_congr {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {n : Nat} {f g : (i : Nat) → i < n → List (Root D Δ)},
      (∀ i (hi : i < n), f i hi = g i hi) →
      Roots.ofFamL n f = Roots.ofFamL n g := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
      intro f g h
      simp only [Roots.ofFamL, h n (Nat.lt_succ_self n),
        ih (f := fun i hi => f i (Nat.lt_succ_of_lt hi))
           (g := fun i hi => g i (Nat.lt_succ_of_lt hi))
          fun i hi => h i (Nat.lt_succ_of_lt hi)]

/-- Transporting a family root list along an equality of its length. -/
theorem Roots.ofFamL_eq_of_len {D : DeclCtx} {Δ : TyVarCtx} {n m : Nat}
    (hnm : n = m) (f : (i : Nat) → i < n → List (Root D Δ))
    (g : (i : Nat) → i < m → List (Root D Δ))
    (hfg : ∀ i (hi : i < n) (hi' : i < m), f i hi = g i hi') :
    Roots.ofFamL n f = Roots.ofFamL m g := by
  subst hnm; exact Roots.ofFamL_congr fun i hi => hfg i hi hi

/-- **The side conditions a `Subtype-Adt` element needs in order to give birth to
    field blocks.**  Everything a `Gen.subst` element carries as constructor data
    and a `SubtypeT.adt` node does not. -/
structure AdtBlockOk (D : DeclCtx) (Δ : TyVarCtx) (T : String)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value) (ctor : Nat) :
    Prop where
  /-- the declarations are well formed -/
  decls : D.WellFormed
  /-- the left endpoint is well formed at the ambient context -/
  wfa : (Value.adt T αs τs).WellFormed D Δ
  /-- … and so is the right one -/
  wfb : (Value.adt T αs' τs').WellFormed D Δ
  /-- the dispatched constructor index exists -/
  ctorLt : ctor < (D.lookup T).constructors.length

namespace AdtBlockOk

variable {D : DeclCtx} {Δ : TyVarCtx} {T : String}
  {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {ctor : Nat}

theorem declWf (h : AdtBlockOk D Δ T αs αs' τs τs' ctor) :
    (D.lookup T).WellFormed D :=
  h.decls _ (Value.WellFormed.adt_iff.mp h.wfa).1.1

theorem nodupLft (h : AdtBlockOk D Δ T αs αs' τs τs' ctor) :
    ((D.lookup T).lifetimes.map LftBinder.name).Nodup :=
  h.declWf.1.2.2.2.1

theorem nodupTy (h : AdtBlockOk D Δ T αs αs' τs τs' ctor) :
    ((D.lookup T).typeVars.map TyVarBinder.name).Nodup :=
  h.declWf.1.2.2.2.2.1

theorem lenτ (h : AdtBlockOk D Δ T αs αs' τs τs' ctor) :
    (D.lookup T).typeVars.length = τs.length :=
  (Value.WellFormed.adt_iff.mp h.wfa).1.2.2

theorem lenτ' (h : AdtBlockOk D Δ T αs αs' τs τs' ctor) :
    (D.lookup T).typeVars.length = τs'.length :=
  (Value.WellFormed.adt_iff.mp h.wfb).1.2.2

theorem lenα (h : AdtBlockOk D Δ T αs αs' τs τs' ctor) :
    (D.lookup T).lifetimes.length = αs.length :=
  (Value.WellFormed.adt_iff.mp h.wfa).1.2.1

theorem argsWf (h : AdtBlockOk D Δ T αs αs' τs τs' ctor) :
    ∀ v ∈ τs, v.WellFormed D Δ :=
  (Value.WellFormed.adt_iff.mp h.wfa).2

theorem argsWf' (h : AdtBlockOk D Δ T αs αs' τs τs' ctor) :
    ∀ v ∈ τs', v.WellFormed D Δ :=
  (Value.WellFormed.adt_iff.mp h.wfb).2

/-- **`AdtBlockOk` is exactly endpoint well-formedness plus an in-range
    constructor index.**  Nothing else is in the structure, so §62.7's fallback
    row "a field chain whose `AdtBlockOk` cannot be certified" is *only* the
    absence of `hwa`/`hwb` at the element — which `Gen.wellFormed_iff` now
    supplies from the chain's own endpoints. -/
theorem of_wellFormed (hD : D.WellFormed)
    (hwa : (Value.adt T αs τs).WellFormed D Δ)
    (hwb : (Value.adt T αs' τs').WellFormed D Δ)
    (hctor : ctor < (D.lookup T).constructors.length) :
    AdtBlockOk D Δ T αs αs' τs τs' ctor :=
  ⟨hD, hwa, hwb, hctor⟩

/-- The `SubstWfOk` a block over `T`'s declared field types needs.  The one
    component that is not read off the two endpoints is the shape agreement, and
    that comes from the element's own premise family: subtyping preserves shape
    (`SubtypeV.toShape`). -/
theorem substWfOk {Γ : LftCtx} (h : AdtBlockOk D Δ T αs αs' τs τs' ctor)
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega))) :
    SubstWfOk D (D.lookup T) Δ τs τs' where
  decls := h.decls
  len := h.lenτ
  len' := h.lenτ'
  args := h.argsWf
  args' := h.argsWf'
  shape := by
    refine List.ext_getElem (by simp [hlenτ]) (fun i h₀ h₁ => ?_)
    simp only [List.length_map] at h₀ h₁
    simp only [List.getElem_map]
    exact (hτ i h₀).toProp.toShape

end AdtBlockOk

/-- **`Subtype-Adt`'s type-argument premises, as a block's `hτsh`.**  Every
    subtyping premise is in particular a shared-subtyping one
    (`SubtypeV.toShared`, which needs only the source's well-formedness), and the
    positional reading agrees with the by-name reading under distinct binder
    names. -/
theorem AdtBlockOk.hτshByName {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    {ctor : Nat} (h : AdtBlockOk D Δ T αs αs' τs τs' ctor)
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega))) :
    ∀ j (hj : j < (D.lookup T).typeVars.length),
      SharedSubtypeV D Δ Γ ((D.lookup T).typeVars[j]).variance
        (((D.lookup T).tyArg τs ((D.lookup T).typeVars[j]).name).getD
          (.var ((D.lookup T).typeVars[j]).name))
        (((D.lookup T).tyArg τs' ((D.lookup T).typeVars[j]).name).getD
          (.var ((D.lookup T).typeVars[j]).name)) := by
  intro j hj
  have hjτ : j < τs.length := by rw [← h.lenτ]; exact hj
  have hjτ' : j < τs'.length := by rw [← h.lenτ']; exact hj
  have e₀ : ((D.lookup T).tyArg τs ((D.lookup T).typeVars[j]).name).getD
      (.var ((D.lookup T).typeVars[j]).name) = τs[j] := by
    rw [TypeDecl.tyArg_getElem h.nodupTy hj, List.getElem?_eq_getElem hjτ,
      Option.getD_some]
  have e₁ : ((D.lookup T).tyArg τs' ((D.lookup T).typeVars[j]).name).getD
      (.var ((D.lookup T).typeVars[j]).name) = τs'[j] := by
    rw [TypeDecl.tyArg_getElem h.nodupTy hj, List.getElem?_eq_getElem hjτ',
      Option.getD_some]
  rw [e₀, e₁, ← TypeDecl.tyVarVariance_getElem hj]
  exact SubtypeV.toShared h.decls (hτ j hjτ).toProp
    (h.argsWf _ (List.getElem_mem hjτ))

/-- **Block birth from a `Subtype-Adt` node.**  The `k`-th field comparison the
    node yields, as a substitution block over `T`'s `k`-th declared field type,
    with the node's own type-argument premises — and with the three measure
    components the field view has to report.

    `GenChain.npromoAt` does not rise (`Gen.fieldBlock_npromoAt_le` — ⚠ the
    lemma is about `npromoAt`, not about `GenChain.comp₁`, which since the
    `DerivSkel.card` migration is a different function); the root list and the
    node list are *literally* the node's premise family's, since the block hands
    the family through unchanged (`TypeDecl.premisesByName`). -/
noncomputable def Gen.adtBlockField {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    {ctor : Nat} (hb : AdtBlockOk D Δ T αs αs' τs τs' ctor)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] (αs'[i]'(by omega)))
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (k : Nat) (hk : k < ((D.lookup T).ctor ctor).fields.length) :
    { g : Gen D Δ Γ .covariant
        ((((D.lookup T).ctor ctor).fields[k]).substDecl (D.lookup T) αs τs)
        ((((D.lookup T).ctor ctor).fields[k]).substDecl (D.lookup T) αs' τs') //
      g.npromoAt ≤ (sumUpTo τs.length fun j hj => (hτ j hj).npromo) ∧
        g.roots = Roots.ofFamL τs.length (fun j hj => Root.ofV (hτ j hj)) ∧
        g.nodes = flatMapUpTo τs.length fun j hj => (hτ j hj).nodes } := by
  refine ⟨(Gen.fieldBlock hb.declWf.2.2.1 hb.declWf.2.1
      (TypeDecl.lftArg_bridge hb.nodupLft hlenα hα)
      (hb.hτshByName hlenτ hτ) (hb.substWfOk hlenτ hτ)
      (TypeDecl.premisesByName hb.nodupTy hb.lenτ hb.lenτ'
        (fun j hj _ => hτ j hj)).1
      ctor k hb.ctorLt hk).1, ?_, ?_, ?_⟩
  · rw [(Gen.fieldBlock hb.declWf.2.2.1 hb.declWf.2.1
      (TypeDecl.lftArg_bridge hb.nodupLft hlenα hα)
      (hb.hτshByName hlenτ hτ) (hb.substWfOk hlenτ hτ)
      (TypeDecl.premisesByName hb.nodupTy hb.lenτ hb.lenτ'
        (fun j hj _ => hτ j hj)).1 ctor k hb.ctorLt hk).2]
    refine Nat.le_trans (Gen.fieldBlock_npromoAt_le _) (Nat.le_of_eq ?_)
    exact sumUpTo_eq_of_len hb.lenτ _ _ fun i hi _ =>
      (((TypeDecl.premisesByName hb.nodupTy hb.lenτ hb.lenτ'
        (fun j hj _ => hτ j hj)).2 i hi)).1
  · rw [Gen.fieldBlock_roots]
    exact Roots.ofFamL_eq_of_len hb.lenτ _ _ fun i hi _ =>
      (((TypeDecl.premisesByName hb.nodupTy hb.lenτ hb.lenτ'
        (fun j hj _ => hτ j hj)).2 i hi)).2.2
  · rw [Gen.fieldBlock_nodes]
    exact flatMapUpTo_eq_of_len hb.lenτ _ _ fun i hi _ =>
      (((TypeDecl.premisesByName hb.nodupTy hb.lenτ hb.lenτ'
        (fun j hj _ => hτ j hj)).2 i hi)).2.1

/-- The contravariant reading of `Gen.adtBlockField`: the same block, built at
    `covariant` with the two instantiations swapped and read back with
    `Gen.flip`, which changes neither the charge, nor the roots, nor the
    nodes. -/
noncomputable def Gen.adtBlockFieldContra {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {T : String} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value} {ctor : Nat}
    (hb : AdtBlockOk D Δ T αs αs' τs τs' ctor)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] (αs'[i]'(by omega)))
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (k : Nat) (hk : k < ((D.lookup T).ctor ctor).fields.length) :
    { g : Gen D Δ Γ .contravariant
        ((((D.lookup T).ctor ctor).fields[k]).substDecl (D.lookup T) αs' τs')
        ((((D.lookup T).ctor ctor).fields[k]).substDecl (D.lookup T) αs τs) //
      g.npromoAt ≤ (sumUpTo τs.length fun j hj => (hτ j hj).npromo) ∧
        g.roots = Roots.ofFamL τs.length (fun j hj => Root.ofV (hτ j hj)) ∧
        g.nodes = flatMapUpTo τs.length fun j hj => (hτ j hj).nodes } :=
  let w := Gen.adtBlockField hb hlenα hα hlenτ hτ k hk
  ⟨.flip w.1, w.2.1, w.2.2.1, w.2.2.2⟩

/-- The `k`-th field of a `Subtype-Adt` node, as a block, with its endpoints
    displayed as members of the instantiated declared field list. -/
theorem flatten_listUpTo {α : Type} :
    ∀ {n : Nat} (f : (i : Nat) → i < n → List α),
      (listUpTo n f).flatten = flatMapUpTo n f := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro f
      simp only [listUpTo, flatMapUpTo, List.flatten_cons,
        ih fun i hi => f i (Nat.lt_succ_of_lt hi)]

/-- **A `Subtype-Adt` node holds exactly its type arguments' nodes.**  Its tag is
    not an unfolding, so it contributes none of its own. -/
theorem SubtypeT.nodes_adt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {T : String} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value} (h₀ : v₀ = .adt T αs τs) (h₁ : v₁ = .adt T αs' τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs'[j]) :
    (SubtypeT.adt h₀ h₁ hlenα hα hlenτ hτ).nodes
      = flatMapUpTo τs.length fun j hj => (hτ j hj).nodes := by
  simp only [SubtypeT.nodes, SubtypeT.skel, DerivSkel.nodes_ordinary .adt rfl,
    map_listUpTo]
  exact flatten_listUpTo _

/-- **The field elements a `Subtype-Adt` `base` element contributes** — the arm
    §114.3 asks for.  `none` at `invariant`, and `none` whenever the block's side
    conditions cannot be certified. -/
noncomputable def Gen.adtBlockFields? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (ctor : Nat) :
    {a b : Value} → (h : SubtypeVT D Δ Γ p a b) →
    Option { _w : AdtFieldsG D Δ Γ p a b ctor (Gen.base h).npromoAt
        (Gen.base h).roots (Gen.base h).nodes //
      (∃ T βs σs, a = .adt T βs σs) ∧ (∃ T βs σs, b = .adt T βs σs) }
  | _, _, .covariant (.adt (T := T) (αs := αs) (τs := τs) (αs' := αs')
      (τs' := τs') hv hv' hlenα hα hlenτ hτ) =>
      @dite _ (AdtBlockOk D Δ T αs αs' τs τs' ctor) (Classical.propDecidable _)
        (fun hb => by
          refine some ⟨⟨T, αs, τs, αs', τs',
            (D.lookup T).fieldTypes ctor αs τs,
            (D.lookup T).fieldTypes ctor αs' τs',
            hv ▸ Value.HasAdtFields.adt, hv' ▸ Value.HasAdtFields.adt,
            by simp [TypeDecl.fieldTypes],
            fun k hk _ =>
              (Gen.castParts
                (TypeDecl.fieldTypes_getElem _ _ αs τs k
                  (by simpa [TypeDecl.fieldTypes] using hk)).symm
                (TypeDecl.fieldTypes_getElem _ _ αs' τs' k
                  (by simpa [TypeDecl.fieldTypes] using hk)).symm
                (Gen.adtBlockField hb hlenα hα hlenτ hτ k
                  (by simpa [TypeDecl.fieldTypes] using hk)).1).1,
            fun k hk _ => ?_, fun k hk _ x hx => ?_, fun k hk _ => ?_⟩,
            ⟨⟨T, αs, τs, hv⟩, ⟨T, αs', τs', hv'⟩⟩⟩
          · rw [(Gen.castParts
              (TypeDecl.fieldTypes_getElem _ _ αs τs k
                (by simpa [TypeDecl.fieldTypes] using hk)).symm
              (TypeDecl.fieldTypes_getElem _ _ αs' τs' k
                (by simpa [TypeDecl.fieldTypes] using hk)).symm
              (Gen.adtBlockField hb hlenα hα hlenτ hτ k
                (by simpa [TypeDecl.fieldTypes] using hk)).1).2.1]
            exact (Gen.adtBlockField hb hlenα hα hlenτ hτ k
              (by simpa [TypeDecl.fieldTypes] using hk)).2.1
          · rw [(Gen.castParts
              (TypeDecl.fieldTypes_getElem _ _ αs τs k
                (by simpa [TypeDecl.fieldTypes] using hk)).symm
              (TypeDecl.fieldTypes_getElem _ _ αs' τs' k
                (by simpa [TypeDecl.fieldTypes] using hk)).symm
              (Gen.adtBlockField hb hlenα hα hlenτ hτ k
                (by simpa [TypeDecl.fieldTypes] using hk)).1).2.2.2.2,
              (Gen.adtBlockField hb hlenα hα hlenτ hτ k
                (by simpa [TypeDecl.fieldTypes] using hk)).2.2.1] at hx
            have hcov : Roots.Covers
                (Gen.base (SubtypeVT.covariant
                  (SubtypeT.adt hv hv' hlenα hα hlenτ hτ))).roots
                (Root.sub (SubtypeT.adt hv hv' hlenα hα hlenτ hτ)) :=
              Roots.Covers.refl (by simp [Gen.roots, Root.ofV])
            exact hcov.child hx
          · rw [Gen.castParts_nodes,
              (Gen.adtBlockField hb hlenα hα hlenτ hτ k
                (by simpa [TypeDecl.fieldTypes] using hk)).2.2.2]
            show List.Sublist _ (SubtypeVT.covariant _).nodes
            rw [SubtypeVT.nodes_covariant, SubtypeT.nodes_adt])
        (fun _ => none)
  | _, _, .contravariant (.adt (T := T) (αs := αs) (τs := τs) (αs' := αs')
      (τs' := τs') hv hv' hlenα hα hlenτ hτ) =>
      @dite _ (AdtBlockOk D Δ T αs αs' τs τs' ctor) (Classical.propDecidable _)
        (fun hb => by
          refine some ⟨⟨T, αs', τs', αs, τs,
            (D.lookup T).fieldTypes ctor αs' τs',
            (D.lookup T).fieldTypes ctor αs τs,
            hv' ▸ Value.HasAdtFields.adt, hv ▸ Value.HasAdtFields.adt,
            by simp [TypeDecl.fieldTypes],
            fun k hk _ =>
              (Gen.castParts
                (TypeDecl.fieldTypes_getElem _ _ αs' τs' k
                  (by simpa [TypeDecl.fieldTypes] using hk)).symm
                (TypeDecl.fieldTypes_getElem _ _ αs τs k
                  (by simpa [TypeDecl.fieldTypes] using hk)).symm
                (Gen.adtBlockFieldContra hb hlenα hα hlenτ hτ k
                  (by simpa [TypeDecl.fieldTypes] using hk)).1).1,
            fun k hk _ => ?_, fun k hk _ x hx => ?_, fun k hk _ => ?_⟩,
            ⟨⟨T, αs', τs', hv'⟩, ⟨T, αs, τs, hv⟩⟩⟩
          · rw [(Gen.castParts
              (TypeDecl.fieldTypes_getElem _ _ αs' τs' k
                (by simpa [TypeDecl.fieldTypes] using hk)).symm
              (TypeDecl.fieldTypes_getElem _ _ αs τs k
                (by simpa [TypeDecl.fieldTypes] using hk)).symm
              (Gen.adtBlockFieldContra hb hlenα hα hlenτ hτ k
                (by simpa [TypeDecl.fieldTypes] using hk)).1).2.1]
            exact (Gen.adtBlockFieldContra hb hlenα hα hlenτ hτ k
              (by simpa [TypeDecl.fieldTypes] using hk)).2.1
          · rw [(Gen.castParts
              (TypeDecl.fieldTypes_getElem _ _ αs' τs' k
                (by simpa [TypeDecl.fieldTypes] using hk)).symm
              (TypeDecl.fieldTypes_getElem _ _ αs τs k
                (by simpa [TypeDecl.fieldTypes] using hk)).symm
              (Gen.adtBlockFieldContra hb hlenα hα hlenτ hτ k
                (by simpa [TypeDecl.fieldTypes] using hk)).1).2.2.2.2,
              (Gen.adtBlockFieldContra hb hlenα hα hlenτ hτ k
                (by simpa [TypeDecl.fieldTypes] using hk)).2.2.1] at hx
            have hcov : Roots.Covers
                (Gen.base (SubtypeVT.contravariant
                  (SubtypeT.adt hv hv' hlenα hα hlenτ hτ))).roots
                (Root.sub (SubtypeT.adt hv hv' hlenα hα hlenτ hτ)) :=
              Roots.Covers.refl (by simp [Gen.roots, Root.ofV])
            exact hcov.child hx
          · rw [Gen.castParts_nodes,
              (Gen.adtBlockFieldContra hb hlenα hα hlenτ hτ k
                (by simpa [TypeDecl.fieldTypes] using hk)).2.2.2]
            show List.Sublist _ (SubtypeVT.contravariant _).nodes
            rw [SubtypeVT.nodes_contravariant, SubtypeT.nodes_adt])
        (fun _ => none)
  | _, _, _ => none

/-- **The field elements a *real* chain element contributes.**  Its own field
    premises, wrapped as `base` elements: `comp₂` stays `0` and `comp₃` strictly
    drops.

    …unless the element is a `Subtype-Adt`, which has no field premises at all;
    there the arm above supplies a block family instead, when it can certify the
    side conditions a block needs. -/
noncomputable def Gen.baseAdtFields? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (ctor : Nat) (h : SubtypeVT D Δ Γ p a b) :
    Option (AdtFieldsG D Δ Γ p a b ctor (Gen.base h).npromoAt
      (Gen.base h).roots (Gen.base h).nodes) :=
  match hw : h.adtFields? with
  | none => (Gen.adtBlockFields? ctor h).map (·.1)
  | some w => by
      exact
        if hc : w.ctor = ctor then by
          subst hc
          exact some ⟨w.T, w.αs, w.τs, w.αs', w.τs', w.left, w.right, w.ha, w.hb,
            w.hlen, fun k hk hk' => .base (w.fs k hk hk'),
            fun k hk hk' => w.hnpromo k hk hk',
            fun k hk hk' x hx => by
              simp only [Gen.roots] at hx ⊢
              exact w.hroots k hk hk' x hx,
            fun k hk hk' => by
              simp only [Gen.nodes]
              exact SubtypeVT.adtFields?_nodes_subset h w
                (Option.mem_def.mpr hw) k hk hk'⟩
        else none

/-- **The field elements a block over a constructor-valued declared type
    contributes.**  Each is the block over that field's declared current type;
    `comp₁` is unchanged, and `comp₂` drops (the declared type shrinks), though the
    view records only the `comp₁` bound. -/
noncomputable def Gen.consAdtFields {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T_d : TypeDecl} {U : String} {m : Nat}
    {βs : List (Option Lifetime)} {σs υs : List Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv : WfVariance D false p T_d (.cons U m βs σs υs))
    (hwf : (Value.cons U m βs σs υs).WellFormed D T_d.boundTyVarCtx)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    AdtFieldsG D Δ Γ p ((Value.cons U m βs σs υs).substDecl T_d αs τs)
      ((Value.cons U m βs σs υs).substDecl T_d αs' τs') m
      (sumUpTo T_d.typeVars.length fun i hi => (ps i hi).npromoAt p)
      (Roots.ofFamL T_d.typeVars.length fun i hi => Root.ofV (ps i hi))
      (flatMapUpTo T_d.typeVars.length fun i hi => (ps i hi).nodes) where
  T := U
  αs := βs.map (fun β => β.bind (T_d.lftArg αs))
  τs := σs.map (Value.substDecl T_d αs τs)
  αs' := βs.map (fun β => β.bind (T_d.lftArg αs'))
  τs' := σs.map (Value.substDecl T_d αs' τs')
  left := υs.map (Value.substDecl T_d αs τs)
  right := υs.map (Value.substDecl T_d αs' τs')
  ha := Or.inr ⟨_, by rw [Value.substDecl], rfl⟩
  hb := Or.inr ⟨_, by rw [Value.substDecl], rfl⟩
  hlen := by simp
  fs := fun k hk _ =>
    (Gen.castParts (List.getElem_map _).symm (List.getElem_map _).symm
      (Gen.fieldCurrent hv hwf hα hτsh hok ps k (by simpa using hk)).1).1
  hnpromo := fun k hk _ => by
    rw [(Gen.castParts (List.getElem_map _).symm (List.getElem_map _).symm
      (Gen.fieldCurrent hv hwf hα hτsh hok ps k (by simpa using hk)).1).2.1,
      (Gen.fieldCurrent hv hwf hα hτsh hok ps k (by simpa using hk)).2.1]
  hroots := fun k hk _ x hx => by
    rw [(Gen.castParts (List.getElem_map _).symm (List.getElem_map _).symm
      (Gen.fieldCurrent hv hwf hα hτsh hok ps k (by simpa using hk)).1).2.2.2.2,
      (Gen.fieldCurrent hv hwf hα hτsh hok ps k (by simpa using hk)).2.2] at hx
    exact Roots.Covers.refl hx
  hnodes := fun k hk _ => by
    rw [Gen.castParts_nodes]
    show (Gen.fieldCurrent hv hwf hα hτsh hok ps k (by simpa using hk)).1.nodes.Sublist _
    simp only [Gen.fieldCurrent, Gen.nodes]
    exact List.Sublist.refl _

/-- **The field elements a block over a *folded* ADT contributes** — promotion.
    `comp₁` is unchanged (the same premise family passes through); `comp₂` and
    `comp₃` grow, which is what the consumed unfolding node pays for. -/
noncomputable def Gen.adtAdtFields {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T_d : TypeDecl} {U : String}
    {βs : List (Option Lifetime)} {σs : List Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hD : D.WellFormed)
    (hv : WfVariance D false p T_d (.adt U βs σs))
    (hwf : (Value.adt U βs σs).WellFormed D T_d.boundTyVarCtx)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
    (ctor : Nat) :
    AdtFieldsG D Δ Γ p ((Value.adt U βs σs).substDecl T_d αs τs)
      ((Value.adt U βs σs).substDecl T_d αs' τs') ctor
      (sumUpTo T_d.typeVars.length fun i hi => (ps i hi).npromoAt p)
      (Roots.ofFamL T_d.typeVars.length fun i hi => Root.ofV (ps i hi))
      (flatMapUpTo T_d.typeVars.length fun i hi => (ps i hi).nodes) where
  T := U
  αs := βs.map (fun β => β.bind (T_d.lftArg αs))
  τs := σs.map (Value.substDecl T_d αs τs)
  αs' := βs.map (fun β => β.bind (T_d.lftArg αs'))
  τs' := σs.map (Value.substDecl T_d αs' τs')
  left := (D.lookup U).fieldTypes ctor (βs.map (fun β => β.bind (T_d.lftArg αs)))
    (σs.map (Value.substDecl T_d αs τs))
  right := (D.lookup U).fieldTypes ctor
    (βs.map (fun β => β.bind (T_d.lftArg αs')))
    (σs.map (Value.substDecl T_d αs' τs'))
  ha := Or.inl ⟨by rw [Value.substDecl], rfl⟩
  hb := Or.inl ⟨by rw [Value.substDecl], rfl⟩
  hlen := by simp [TypeDecl.fieldTypes]
  fs := fun k hk _ =>
    have hυ : (D.lookup U).typeVars.length ≤ σs.length :=
      Nat.le_of_eq (Value.WellFormed.adt_iff.mp hwf).1.2.2
    have hk₀ : k < ((D.lookup U).fieldTypes ctor βs σs).length := by
      simpa [TypeDecl.fieldTypes] using hk
    (Gen.castParts
      (by simp only [← TypeDecl.fieldTypes_substDecl hD hυ, List.getElem_map])
      (by simp only [← TypeDecl.fieldTypes_substDecl hD hυ, List.getElem_map])
      (Gen.fieldPromote hD hv hwf hα hτsh hok ps ctor k hk₀).1).1
  hnpromo := fun k hk _ => by
    have hυ : (D.lookup U).typeVars.length ≤ σs.length :=
      Nat.le_of_eq (Value.WellFormed.adt_iff.mp hwf).1.2.2
    have hk₀ : k < ((D.lookup U).fieldTypes ctor βs σs).length := by
      simpa [TypeDecl.fieldTypes] using hk
    rw [(Gen.castParts
      (by simp only [← TypeDecl.fieldTypes_substDecl hD hυ, List.getElem_map])
      (by simp only [← TypeDecl.fieldTypes_substDecl hD hυ, List.getElem_map])
      (Gen.fieldPromote hD hv hwf hα hτsh hok ps ctor k hk₀).1).2.1,
      (Gen.fieldPromote hD hv hwf hα hτsh hok ps ctor k hk₀).2.1]
  hroots := fun k hk _ x hx => by
    have hυ : (D.lookup U).typeVars.length ≤ σs.length :=
      Nat.le_of_eq (Value.WellFormed.adt_iff.mp hwf).1.2.2
    have hk₀ : k < ((D.lookup U).fieldTypes ctor βs σs).length := by
      simpa [TypeDecl.fieldTypes] using hk
    rw [(Gen.castParts
      (by simp only [← TypeDecl.fieldTypes_substDecl hD hυ, List.getElem_map])
      (by simp only [← TypeDecl.fieldTypes_substDecl hD hυ, List.getElem_map])
      (Gen.fieldPromote hD hv hwf hα hτsh hok ps ctor k hk₀).1).2.2.2.2,
      (Gen.fieldPromote hD hv hwf hα hτsh hok ps ctor k hk₀).2.2] at hx
    exact Roots.Covers.refl hx
  hnodes := fun k hk _ => by
    have hυ : (D.lookup U).typeVars.length ≤ σs.length :=
      Nat.le_of_eq (Value.WellFormed.adt_iff.mp hwf).1.2.2
    have hk₀ : k < ((D.lookup U).fieldTypes ctor βs σs).length := by
      simpa [TypeDecl.fieldTypes] using hk
    rw [Gen.castParts_nodes]
    show (Gen.fieldPromote hD hv hwf hα hτsh hok ps ctor k hk₀).1.nodes.Sublist _
    simp only [Gen.fieldPromote, Gen.nodes]
    exact List.Sublist.refl _

/-- **Instantiating a declaration's binders preserves the field presentation.**
    The field analogue of `Value.HasAdtArgs.substDecl`; the folded case is exactly
    `TypeDecl.fieldTypes_substDecl` — substitution composes. -/
theorem Value.HasAdtFields.substDecl {D : DeclCtx} (hD : D.WellFormed)
    {v : Value} {T : String} {βs : List (Option Lifetime)} {σs : List Value}
    {ctor : Nat} {fs : List Value}
    (h : v.HasAdtFields D T βs σs ctor fs)
    (hυ : (D.lookup T).typeVars.length ≤ σs.length)
    (T_d : TypeDecl) (αs : List (Option Lifetime)) (τs : List Value) :
    (v.substDecl T_d αs τs).HasAdtFields D T
      (βs.map (fun β => β.bind (T_d.lftArg αs)))
      (σs.map (Value.substDecl T_d αs τs)) ctor
      (fs.map (Value.substDecl T_d αs τs)) := by
  rcases h with ⟨hv, hfs⟩ | ⟨υs, hv, hfs⟩
  · subst hv; subst hfs
    exact Or.inl ⟨by rw [Value.substDecl],
      TypeDecl.fieldTypes_substDecl hD hυ⟩
  · subst hv; subst hfs
    exact Or.inr ⟨_, by rw [Value.substDecl], rfl⟩

/-- Reading a value's field presentation at a given constructor index. -/
def Value.adtFieldsAt? (D : DeclCtx) (ctor : Nat) : (v : Value) →
    Option ((T : String) ×' (βs : List (Option Lifetime)) ×' (σs : List Value) ×'
      (fs : List Value) ×' PLift (v.HasAdtFields D T βs σs ctor fs))
  | .adt T βs σs =>
      some ⟨T, βs, σs, (D.lookup T).fieldTypes ctor βs σs,
        ⟨Value.HasAdtFields.adt⟩⟩
  | .cons T n βs σs υs =>
      if h : n = ctor then
        some ⟨T, βs, σs, υs, ⟨h ▸ Value.HasAdtFields.cons⟩⟩
      else none
  | _ => none

/-- A well-formed value's field list has the declared length — whether it
    presents the declared field types or its own current ones. -/
theorem Value.HasAdtFields.length {D : DeclCtx} {Δ : TyVarCtx} {v : Value}
    {T : String} {βs : List (Option Lifetime)} {σs : List Value} {ctor : Nat}
    {fs : List Value} (h : v.HasAdtFields D T βs σs ctor fs)
    (hwf : v.WellFormed D Δ) :
    fs.length = ((D.lookup T).ctor ctor).fields.length := by
  rcases h with ⟨hv, hfs⟩ | ⟨υs, hv, hfs⟩
  · subst hv; subst hfs
    simp [TypeDecl.fieldTypes]
  · subst hv; subst hfs
    have := (Value.WellFormed.cons_iff.mp hwf).2.1
    simpa [TypeDecl.fieldTypes] using this.2.1.symm

/-- The declared arity a well-formed value's presentation carries. -/
theorem Value.HasAdtFields.typeVars_len {D : DeclCtx} {Δ : TyVarCtx} {v : Value}
    {T : String} {βs : List (Option Lifetime)} {σs : List Value} {ctor : Nat}
    {fs : List Value} (h : v.HasAdtFields D T βs σs ctor fs)
    (hwf : v.WellFormed D Δ) : (D.lookup T).typeVars.length = σs.length := by
  rcases h with ⟨hv, _⟩ | ⟨υs, hv, _⟩
  · subst hv
    exact (Value.WellFormed.adt_iff.mp hwf).1.2.2
  · subst hv
    exact (Value.WellFormed.adt_iff.mp
      (Value.WellFormed.cons_iff.mp hwf).1).1.2.2

/-- The fields a well-formed value presents have well-formed arities. -/
theorem Value.HasAdtFields.arityOk {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {v : Value} {T : String} {βs : List (Option Lifetime)}
    {σs : List Value} {ctor : Nat} {fs : List Value}
    (h : v.HasAdtFields D T βs σs ctor fs) (hwf : v.WellFormed D Δ)
    (k : Nat) (hk : k < fs.length) : (fs[k]).ArityOk D := by
  rcases h with ⟨hv, hfs⟩ | ⟨υs, hv, hfs⟩
  · subst hv; subst hfs
    exact Value.WellFormed.arityOk (TypeDecl.fieldTypes_wellFormed hD hwf k hk)
  · subst hv; subst hfs
    exact Value.WellFormed.arityOk
      ((Value.WellFormed.cons_iff.mp hwf).2.2 _ (List.getElem_mem hk))

/-- **The field elements a `declSub` element contributes.**  Both declared types
    are read at the requested constructor index, the declaration's own comparison
    is descended by `SubtypeV.fields_of`, and each field is again a `declSub` — so
    `comp₁` stays `0`. -/
noncomputable def Gen.declSubAdtFields? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T_d : TypeDecl} {σ_c σ_p : Value} {Γ_d : LftCtx}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hD : D.WellFormed)
    (hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p)
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (hwfc : σ_c.WellFormed D T_d.tyVarCtx)
    (hwfp : σ_p.WellFormed D T_d.tyVarCtx) (ctor : Nat) :
    Option (AdtFieldsG D Δ Γ p (σ_c.substDecl T_d αs τs)
      (σ_p.substDecl T_d αs τs) ctor 0 [] []) := by
  exact match Value.adtFieldsAt? D ctor σ_c, Value.adtFieldsAt? D ctor σ_p with
    | some wc, some wp => by
        exact
          if hT : wc.1 = wp.1 then by
            have hc := wc.2.2.2.2.down
            have hp : σ_p.HasAdtFields D wc.1 wp.2.1 wp.2.2.1 ctor wp.2.2.2.1 := by
              rw [hT]; exact wp.2.2.2.2.down
            have hlen : wc.2.2.2.1.length = wp.2.2.2.1.length := by
              rw [hc.length hwfc, hp.length hwfp]
            refine some ⟨wc.1, _, _, _, _,
              wc.2.2.2.1.map (Value.substDecl T_d αs τs),
              wp.2.2.2.1.map (Value.substDecl T_d αs τs),
              hc.substDecl hD (Nat.le_of_eq (hc.typeVars_len hwfc)) T_d αs τs,
              hp.substDecl hD (Nat.le_of_eq (hp.typeVars_len hwfp)) T_d αs τs,
              by simp [hlen],
              fun k hk hk' =>
                (Gen.castParts (List.getElem_map _).symm (List.getElem_map _).symm
                  (Gen.fieldDeclSub hD hsub hok hc hp hwfc hwfp
                    (fun j hj => hc.arityOk hD hwfc j hj)
                    (fun j hj => hp.arityOk hD hwfp j hj) k
                    (by simpa using hk) (by simpa using hk')).1).1,
              fun k hk hk' => ?_, fun k hk hk' x hx => ?_,
              fun k hk hk' => ?_⟩
            · rw [(Gen.castParts (List.getElem_map _).symm
                (List.getElem_map _).symm
                (Gen.fieldDeclSub hD hsub hok hc hp hwfc hwfp
                  (fun j hj => hc.arityOk hD hwfc j hj)
                  (fun j hj => hp.arityOk hD hwfp j hj) k
                  (by simpa using hk) (by simpa using hk')).1).2.1,
                (Gen.fieldDeclSub hD hsub hok hc hp hwfc hwfp
                  (fun j hj => hc.arityOk hD hwfc j hj)
                  (fun j hj => hp.arityOk hD hwfp j hj) k
                  (by simpa using hk) (by simpa using hk')).2.1]
            · rw [(Gen.castParts (List.getElem_map _).symm
                (List.getElem_map _).symm
                (Gen.fieldDeclSub hD hsub hok hc hp hwfc hwfp
                  (fun j hj => hc.arityOk hD hwfc j hj)
                  (fun j hj => hp.arityOk hD hwfp j hj) k
                  (by simpa using hk) (by simpa using hk')).1).2.2.2.2,
                (Gen.fieldDeclSub hD hsub hok hc hp hwfc hwfp
                  (fun j hj => hc.arityOk hD hwfc j hj)
                  (fun j hj => hp.arityOk hD hwfp j hj) k
                  (by simpa using hk) (by simpa using hk')).2.2.2] at hx
              exact absurd hx (by simp)
            · apply List.sublist_nil.mpr
              rw [Gen.castParts_nodes]
              simp only [Gen.fieldDeclSub, Gen.nodes]
          else none
    | _, _ => none

/-- Reading a field view at the reverse polarity, with the two ends swapped. -/
def AdtFieldsG.flip {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} {ctor n : Nat} {rs : List (Root D Δ)} {ns : List DerivSkel}
    (w : AdtFieldsG D Δ Γ p a b ctor n rs ns) :
    AdtFieldsG D Δ Γ p.reverse b a ctor n rs ns where
  T := w.T
  αs := w.αs'
  τs := w.τs'
  αs' := w.αs
  τs' := w.τs
  left := w.right
  right := w.left
  ha := w.hb
  hb := w.ha
  hlen := w.hlen.symm
  fs := fun k hk hk' => .flip (w.fs k hk' hk)
  hnpromo := fun k hk hk' => w.hnpromo k hk' hk
  hroots := fun k hk hk' x hx => w.hroots k hk' hk x hx
  hnodes := fun k hk hk' => by
    show (Gen.flip (w.fs k hk' hk)).nodes.Sublist _
    simp only [Gen.nodes]
    exact w.hnodes k hk' hk

/-- Combining the field views of the two directions of an invariant element.
    The two field lists are identified by `Value.HasAdtFields.eq` — the
    constructor index is the same parameter on both sides, so no guard is
    needed. -/
noncomputable def AdtFieldsG.both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} {ctor n m : Nat} {rs rs' : List (Root D Δ)}
    {ns ns' : List DerivSkel}
    (w : AdtFieldsG D Δ Γ .covariant a b ctor n rs ns)
    (v : AdtFieldsG D Δ Γ .covariant b a ctor m rs' ns') :
    AdtFieldsG D Δ Γ .invariant a b ctor (n + m) (rs ++ rs') (ns ++ ns') where
  T := w.T
  αs := w.αs
  τs := w.τs
  αs' := w.αs'
  τs' := w.τs'
  left := w.left
  right := w.right
  ha := w.ha
  hb := w.hb
  hlen := w.hlen
  fs := fun k hk hk' =>
    .both (w.fs k hk hk')
      (Gen.castParts (by simp only [(w.hb.eq v.ha rfl).2.2.2])
        (by simp only [(w.ha.eq v.hb rfl).2.2.2])
        (v.fs k (by rw [← (w.hb.eq v.ha rfl).2.2.2]; exact hk')
          (by rw [← (w.ha.eq v.hb rfl).2.2.2]; exact hk))).1
  hnpromo := fun k hk hk' => by
    have h₁ := w.hnpromo k hk hk'
    have h₂ := v.hnpromo k (by rw [← (w.hb.eq v.ha rfl).2.2.2]; exact hk')
      (by rw [← (w.ha.eq v.hb rfl).2.2.2]; exact hk)
    have h₃ := (Gen.castParts (x' := w.right[k]) (y' := w.left[k])
      (by simp only [(w.hb.eq v.ha rfl).2.2.2]) (by simp only [(w.ha.eq v.hb rfl).2.2.2])
      (v.fs k (by rw [← (w.hb.eq v.ha rfl).2.2.2]; exact hk')
        (by rw [← (w.ha.eq v.hb rfl).2.2.2]; exact hk))).2.1
    simp only [Gen.npromoAt]
    omega
  hroots := fun k hk hk' x hx => by
    have h₃ := (Gen.castParts (x' := w.right[k]) (y' := w.left[k])
      (by simp only [(w.hb.eq v.ha rfl).2.2.2])
      (by simp only [(w.ha.eq v.hb rfl).2.2.2])
      (v.fs k (by rw [← (w.hb.eq v.ha rfl).2.2.2]; exact hk')
        (by rw [← (w.ha.eq v.hb rfl).2.2.2]; exact hk))).2.2.2.2
    simp only [Gen.roots, List.mem_append] at hx
    rcases hx with hx | hx
    · exact (w.hroots k hk hk' x hx).mono (List.subset_append_left _ _)
    · rw [h₃] at hx
      exact (v.hroots k (by rw [← (w.hb.eq v.ha rfl).2.2.2]; exact hk')
        (by rw [← (w.ha.eq v.hb rfl).2.2.2]; exact hk) x hx).mono
        (List.subset_append_right _ _)
  hnodes := fun k hk hk' => by
    show (Gen.both (w.fs k hk hk')
      (Gen.castParts _ _ (v.fs k _ _)).1).nodes.Sublist _
    simp only [Gen.nodes]
    rw [Gen.castParts_nodes]
    exact append_sublist_append (w.hnodes k hk hk') (v.hnodes k _ _)

/-- **The field elements a chain element contributes**, dispatching the five kinds.
    `none` when the element is not an ADT element at this constructor index — a
    case the chain-level descent has to recognise, not an error. -/
noncomputable def Gen.asAdtField? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → (g : Gen D Δ Γ p a b) →
    Option (AdtFieldsG D Δ Γ p a b ctor g.npromoAt g.roots g.nodes)
  | _, _, .base h => Gen.baseAdtFields? ctor h
  | _, _, .subst _ σ₀ _ _ _ _ hv hwf har hα hτsh hok ps =>
      match σ₀, hv, hwf, har with
      | .cons _ m _ _ _, hv, hwf, _ =>
          if h : m = ctor then
            some (h ▸ Gen.consAdtFields hv hwf hα hτsh hok ps)
          else none
      | .adt _ _ _, hv, hwf, _ =>
          some (Gen.adtAdtFields hD hv hwf hα hτsh hok ps ctor)
      | _, _, _, _ => none
  | _, _, .declSub _ _ _ _ _ _ _ hsub hok _ _ hwc hwp =>
      Gen.declSubAdtFields? hD hsub hok hwc hwp ctor
  | _, _, .flip g => (Gen.asAdtField? hD ctor g).map AdtFieldsG.flip
  | _, _, .both g g' =>
      match Gen.asAdtField? hD ctor g, Gen.asAdtField? hD ctor g' with
      | some w, some v => some (AdtFieldsG.both w v)
      | _, _ => none

/-- **The `comp₁` gate at the element level: `Gen.asAdtField?` never raises the
    charge.**  A pure projection of the carried `hnodes` field — as with
    `asAdtArg?`, the result `AdtFieldsG`'s node bound is `g.nodes` by its type,
    so no case analysis on the un-unfoldable `Gen.asAdtField?` is needed. -/
theorem Gen.asAdtField?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hD : D.WellFormed) (ctor : Nat)
    (g : Gen D Δ Γ p a b) :
    ∀ w ∈ g.asAdtField? hD ctor, ∀ k hk hk',
      (w.fs k hk hk').nodes.Sublist g.nodes := by
  intro w _ k hk hk'
  exact w.hnodes k hk hk'

/-- Casting a field chain's endpoints keeps its nodes. -/
theorem GenChain.castEnds_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (c : GenChain D Δ Γ p x y) :
    (GenChain.castEnds hx hy c).1.nodes = c.nodes := by
  subst hx; subst hy; rfl

/-- The field chains an ADT chain yields, at a given constructor index. -/
structure AdtFieldsChain (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (p : Variance) (a b : Value) (ctor n : Nat) (rs : List (Root D Δ))
    (ns : List DerivSkel) :
    Type where
  T : String
  αs : List (Option Lifetime)
  τs : List Value
  αs' : List (Option Lifetime)
  τs' : List Value
  left : List Value
  right : List Value
  ha : a.HasAdtFields D T αs τs ctor left
  hb : b.HasAdtFields D T αs' τs' ctor right
  hlen : left.length = right.length
  fs : ∀ k (hk : k < left.length) (hk' : k < right.length),
    GenChain D Δ Γ p left[k] right[k]
  hnpromo : ∀ k (hk : k < left.length) (hk' : k < right.length),
    (fs k hk hk').npromoAt ≤ n
  /-- **The roots obligation**, at the chain level. -/
  hroots : ∀ k (hk : k < left.length) (hk' : k < right.length),
    ∀ x ∈ (fs k hk hk').roots, Roots.Covers rs x
  /-- **The node-set analogue of `hroots`** at the chain level. -/
  hnodes : ∀ k (hk : k < left.length) (hk' : k < right.length),
    (fs k hk hk').nodes.Sublist ns

/-- **The field chains.**  One per field, glued exactly as the header chain is:
    the value between two elements presents its fields in one way only
    (`Value.HasAdtFields.eq`), so the two elements' views of it agree.

    Only `comp₁` is bounded — the field descent is a step `comp₁` pays for; see
    `AdtFieldsG`. -/
noncomputable def GenChain.asAdtField? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option (AdtFieldsChain D Δ Γ p a b ctor c.npromoAt c.roots c.nodes)
  | _, _, .single g =>
      match g.asAdtField? hD ctor with
      | none => none
      | some w =>
          some ⟨w.T, w.αs, w.τs, w.αs', w.τs', w.left, w.right, w.ha, w.hb,
            w.hlen, fun k hk hk' => .single (w.fs k hk hk'),
            fun k hk hk' => w.hnpromo k hk hk',
            fun k hk hk' x hx => by
              simp only [GenChain.roots] at hx
              simp only [GenChain.roots]
              exact w.hroots k hk hk' x hx,
            fun k hk hk' => by
              show (GenChain.single (w.fs k hk hk')).nodes.Sublist _
              simp only [GenChain.nodes]
              exact w.hnodes k hk hk'⟩
  | _, _, .cons g c => by
      exact match g.asAdtField? hD ctor, GenChain.asAdtField? hD ctor c with
        | some w, some v => by
            have hall := w.hb.eq v.ha rfl
            have hmid : w.right = v.left := hall.2.2.2
            have hwl := w.hlen
            have hvl := v.hlen
            refine some ⟨w.T, w.αs, w.τs, v.αs', v.τs', w.left, v.right, w.ha,
              (by rw [hall.1]; exact v.hb), by rw [hwl, hmid, hvl],
              fun k hk hk' =>
                .cons (w.fs k hk (by omega))
                  (GenChain.castEnds (by simp only [hmid]) rfl
                    (v.fs k (by rw [← hmid]; omega) hk')).1,
              fun k hk hk' => ?_, fun k hk hk' x hx => ?_,
              fun k hk hk' => ?_⟩
            · have h₁ := w.hnpromo k hk (by omega)
              have h₂ := v.hnpromo k (by rw [← hmid]; omega) hk'
              have h₃ := (GenChain.castEnds (x' := w.right[k]'(by omega))
                (by simp only [hmid]) rfl
                (v.fs k (by rw [← hmid]; omega) hk')).2.1
              simp only [GenChain.npromoAt]
              omega
            · have h₃ := (GenChain.castEnds (x' := w.right[k]'(by omega))
                (by simp only [hmid]) rfl
                (v.fs k (by rw [← hmid]; omega) hk')).2.2.2.2
              simp only [GenChain.roots, List.mem_append] at hx
              simp only [GenChain.roots]
              rcases hx with hx | hx
              · exact (w.hroots k hk (by omega) x hx).mono
                  (List.subset_append_left _ _)
              · rw [h₃] at hx
                exact (v.hroots k (by rw [← hmid]; omega) hk' x hx).mono
                  (List.subset_append_right _ _)
            · simp only [GenChain.nodes]
              rw [GenChain.castEnds_nodes]
              exact append_sublist_append (w.hnodes k hk (by omega))
                (v.hnodes k (by rw [← hmid]; omega) hk')
        | _, _ => none

/-- **The `comp₁` gate at the chain level: `GenChain.asAdtField?` never raises the
    charge.**  A pure projection of `AdtFieldsChain`'s carried `hnodes`. -/
theorem GenChain.asAdtField?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (hD : D.WellFormed) (ctor : Nat)
    (c : GenChain D Δ Γ p a b) :
    ∀ w ∈ c.asAdtField? hD ctor, ∀ k hk hk',
      (w.fs k hk hk').nodes.Sublist c.nodes := by
  intro w _ k hk hk'
  exact w.hnodes k hk hk'

/-! ### The split, at a single derivation

The two ADT-*unfolding* rules put their own node first
(`DerivSkel.nodes_unfold`), and state their fields as premises, so their field
view consumes exactly that head occurrence: `l₁ = []`.  `Subtype-Cons` does not —
it is not an unfolding rule and holds no node of its own — which is why the split
is a property of the rule and not of `SubtypeT.adtFields?`. -/

/-- **A derivation whose field view consumes one of its node occurrences.** -/
def SubtypeT.ConsumesUnfold {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (h : SubtypeT D Δ Γ a b) : Prop :=
  ∀ w ∈ h.adtFields?,
    ∃ l₁ x l₂, h.nodes = l₁ ++ x :: l₂ ∧
      ∀ k (hk : k < w.left.length) (hk' : k < w.right.length),
        (w.fs k hk hk').nodes.Subperm (l₁ ++ l₂)

/-- The same, at a variance. -/
def SubtypeVT.ConsumesUnfold {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) : Prop :=
  ∀ w ∈ h.adtFields?,
    ∃ l₁ x l₂, h.nodes = l₁ ++ x :: l₂ ∧
      ∀ k (hk : k < w.left.length) (hk' : k < w.right.length),
        (w.fs k hk hk').nodes.Subperm (l₁ ++ l₂)

/-- **`Subtype-Cons-Adt` consumes its own node.**  Its `nodes` is
    `x :: (premises' nodes)` and its field view hands back exactly those
    premises, so the split is `l₁ = []`. -/
theorem SubtypeT.consumesUnfold_consAdt {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ : Value} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' υs τf : List Value} (s : Nat)
    (hv : v₀ = .cons T n αs τs υs) (hv' : v₁ = .adt T αs' τs')
    (hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlenυ : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k]) :
    (SubtypeT.consAdt s hv hv' hadt hn hft hlenυ hf).ConsumesUnfold := by
  intro w hw
  simp only [SubtypeT.adtFields?] at hw
  rw [Option.mem_def] at hw
  injection hw with hw'
  subst hw'
  refine ⟨[], DerivSkel.sub .consAdt s v₀ v₁
      (hadt.skel :: listUpTo υs.length fun k hk => (hf k hk).skel),
    ((hadt.skel :: listUpTo υs.length fun k hk => (hf k hk).skel).map
      DerivSkel.nodes).flatten, ?_, ?_⟩
  · simp only [SubtypeT.nodes, SubtypeT.skel,
      DerivSkel.nodes_unfold .consAdt rfl, List.nil_append]
  · intro k hk _
    show ((hf k hk).nodes).Subperm _
    simp only [List.nil_append, SubtypeT.nodes]
    exact (sublist_flatten_map_nodes_of_mem
      (List.mem_cons_of_mem _
        (mem_listUpTo (fun k hk => (hf k hk).skel) k hk))).subperm

/-- **`Subtype-Adt-Struct` consumes its own node** — the mirror. -/
theorem SubtypeT.consumesUnfold_adtStruct {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ : Value} {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' υs τf : List Value} (s : Nat)
    (hv : v₀ = .adt T αs τs) (hv' : v₁ = .cons T 0 αs' τs' υs)
    (hone : (D.lookup T).constructors.length = 1)
    (hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hft : (D.lookup T).fieldTypes 0 αs τs = τf)
    (hlenυ : τf.length = υs.length)
    (hf : ∀ k (hk : k < τf.length), SubtypeT D Δ Γ τf[k] υs[k]) :
    (SubtypeT.adtStruct s hv hv' hone hadt hft hlenυ hf).ConsumesUnfold := by
  intro w hw
  simp only [SubtypeT.adtFields?] at hw
  rw [Option.mem_def] at hw
  injection hw with hw'
  subst hw'
  refine ⟨[], DerivSkel.sub .adtStruct s v₀ v₁
      (hadt.skel :: listUpTo τf.length fun k hk => (hf k hk).skel),
    ((hadt.skel :: listUpTo τf.length fun k hk => (hf k hk).skel).map
      DerivSkel.nodes).flatten, ?_, ?_⟩
  · simp only [SubtypeT.nodes, SubtypeT.skel,
      DerivSkel.nodes_unfold .adtStruct rfl, List.nil_append]
  · intro k hk _
    show ((hf k hk).nodes).Subperm _
    simp only [List.nil_append, SubtypeT.nodes]
    exact (sublist_flatten_map_nodes_of_mem
      (List.mem_cons_of_mem _
        (mem_listUpTo (fun k hk => (hf k hk).skel) k hk))).subperm

/-- Reading a consuming derivation covariantly still consumes. -/
theorem SubtypeVT.consumesUnfold_covariant {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} (h₀ : SubtypeT D Δ Γ a b)
    (hc : h₀.ConsumesUnfold) :
    (SubtypeVT.covariant h₀).ConsumesUnfold := by
  intro w hw
  simp only [SubtypeVT.adtFields?] at hw
  cases hh : h₀.adtFields? with
  | none => rw [hh] at hw; simp at hw
  | some v =>
      rw [hh] at hw
      rw [Option.mem_def] at hw
      injection hw with hw'
      subst hw'
      obtain ⟨l₁, x, l₂, hsplit, hsub⟩ := hc v (Option.mem_def.mpr hh)
      refine ⟨l₁, x, l₂, ?_, ?_⟩
      · rw [SubtypeVT.nodes_covariant]
        exact hsplit
      · intro k hk hk'
        show (SubtypeVT.covariant (v.fs k hk hk')).nodes.Subperm _
        rw [SubtypeVT.nodes_covariant]
        exact hsub k hk hk'

/-- …and so does reading it contravariantly: `SubtypeVT.contravariant` keeps the
    node list and only swaps the two field lists. -/
theorem SubtypeVT.consumesUnfold_contravariant {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} (h₀ : SubtypeT D Δ Γ b a)
    (hc : h₀.ConsumesUnfold) :
    (SubtypeVT.contravariant h₀).ConsumesUnfold := by
  intro w hw
  simp only [SubtypeVT.adtFields?] at hw
  cases hh : h₀.adtFields? with
  | none => rw [hh] at hw; simp at hw
  | some v =>
      rw [hh] at hw
      rw [Option.mem_def] at hw
      injection hw with hw'
      subst hw'
      obtain ⟨l₁, x, l₂, hsplit, hsub⟩ := hc v (Option.mem_def.mpr hh)
      refine ⟨l₁, x, l₂, ?_, ?_⟩
      · rw [SubtypeVT.nodes_contravariant]
        exact hsplit
      · intro k hk hk'
        show (SubtypeVT.contravariant (v.fs k hk' hk)).nodes.Subperm _
        rw [SubtypeVT.nodes_contravariant]
        exact hsub k hk' hk

/-! ### The split, lifted from one element to the chain

`GenChain.field_descent` needs the parent's node occurrences split around the one
the descent **consumes**.  §51.3 records why this cannot be a field of
`AdtFieldsG`: it is *false* at the two block branches (`Gen.consAdtFields` /
`Gen.adtAdtFields` return a node list equal to the parent's).  It is instead a
property of the *particular* element, and the theorem below lifts it: **one**
element of the chain that really applies `Subtype-Cons-Adt` / `Subtype-Adt-Struct`
suffices, because every other element contributes a plain `Sublist` and
`List.Subperm` composes over `++`.

`GenChain.asAdtField?_split` is exactly the hypothesis `composeField`'s guard
tests, so proving `GenChain.ConsumesUnfold` for a chain proves the guard. -/

/-- **An element whose field view consumes one of its own node occurrences.** -/
def Gen.ConsumesUnfold {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (hD : D.WellFormed) (ctor : Nat) (g : Gen D Δ Γ p a b) : Prop :=
  ∀ w ∈ g.asAdtField? hD ctor,
    ∃ l₁ x l₂, g.nodes = l₁ ++ x :: l₂ ∧
      ∀ k (hk : k < w.left.length) (hk' : k < w.right.length),
        (w.fs k hk hk').nodes.Subperm (l₁ ++ l₂)

/-- **Some element of the chain consumes an occurrence.**  Mirrors
    `GenChain.HasPromotion`'s shape. -/
def GenChain.ConsumesUnfold {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.ConsumesUnfold hD ctor
  | _, _, .cons g c => g.ConsumesUnfold hD ctor ∨ GenChain.ConsumesUnfold hD ctor c

/-- **The split, at the chain level.**  One consuming element anywhere in the
    chain gives the whole chain's occurrences a split around the consumed one,
    with every field child a `Subperm` of what is left — precisely
    `GenChain.field_descent`'s two hypotheses, and precisely the guard
    `composeField` tests. -/
theorem GenChain.asAdtField?_split {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    GenChain.ConsumesUnfold hD ctor c →
    ∀ w ∈ c.asAdtField? hD ctor,
      ∃ l₁ x l₂, c.nodes = l₁ ++ x :: l₂ ∧
        ∀ k (hk : k < w.left.length) (hk' : k < w.right.length),
          (w.fs k hk hk').nodes.Subperm (l₁ ++ l₂)
  | _, _, .single g, hcu, w, hw => by
      simp only [GenChain.asAdtField?] at hw
      cases hg : g.asAdtField? hD ctor with
      | none => rw [hg] at hw; simp at hw
      | some v =>
          rw [hg] at hw
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          obtain ⟨l₁, x, l₂, hsplit, hsub⟩ :=
            hcu v (Option.mem_def.mpr hg)
          refine ⟨l₁, x, l₂, ?_, ?_⟩
          · simpa only [GenChain.nodes] using hsplit
          · intro k hk hk'
            show (GenChain.single (v.fs k hk hk')).nodes.Subperm _
            simpa only [GenChain.nodes] using hsub k hk hk'
  | _, _, .cons g c, hcu, w, hw => by
      simp only [GenChain.asAdtField?] at hw
      cases hg : g.asAdtField? hD ctor with
      | none => rw [hg] at hw; simp at hw
      | some wg =>
          cases hc : GenChain.asAdtField? hD ctor c with
          | none => rw [hg, hc] at hw; simp at hw
          | some v =>
              rw [hg, hc] at hw
              rw [Option.mem_def] at hw
              injection hw with hw'
              subst hw'
              rcases hcu with hcg | hcc
              · obtain ⟨l₁, x, l₂, hsplit, hsub⟩ := hcg wg (Option.mem_def.mpr hg)
                refine ⟨l₁, x, l₂ ++ c.nodes, ?_, ?_⟩
                · simp only [GenChain.nodes, hsplit, List.append_assoc,
                    List.cons_append]
                · intro k hk hk'
                  show ((wg.fs k hk _).nodes ++
                    (GenChain.castEnds _ _ (v.fs k _ hk')).1.nodes).Subperm _
                  rw [GenChain.castEnds_nodes, ← List.append_assoc]
                  exact append_subperm_append (hsub k hk _)
                    (v.hnodes k _ hk').subperm
              · obtain ⟨l₁, x, l₂, hsplit, hsub⟩ :=
                  GenChain.asAdtField?_split hD ctor c hcc v
                    (Option.mem_def.mpr hc)
                refine ⟨g.nodes ++ l₁, x, l₂, ?_, ?_⟩
                · simp only [GenChain.nodes, hsplit, List.append_assoc]
                · intro k hk hk'
                  show ((wg.fs k hk _).nodes ++
                    (GenChain.castEnds _ _ (v.fs k _ hk')).1.nodes).Subperm _
                  rw [GenChain.castEnds_nodes, List.append_assoc]
                  exact append_subperm_append (wg.hnodes k hk _).subperm
                    (hsub k _ hk')

/-- **A `base` element consumes exactly when its derivation does.**  ⚠ The
    element-level `Gen.asAdtField?` has no equation lemmas, but at the `.base`
    head it reduces definitionally (`rfl`) — the blanket opacity claim of §30 is
    false, and this is where it matters. -/
theorem Gen.consumesUnfold_base {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hD : D.WellFormed) (ctor : Nat)
    (h : SubtypeVT D Δ Γ p a b) (hs : (h.adtFields?).isSome = true)
    (hc : h.ConsumesUnfold) :
    (Gen.base h).ConsumesUnfold hD ctor := by
  intro w hw
  have hbase : Gen.asAdtField? hD ctor (Gen.base h) = Gen.baseAdtFields? ctor h :=
    rfl
  rw [hbase] at hw
  simp only [Gen.baseAdtFields?] at hw
  split at hw
  · rename_i hh
    rw [hh] at hs
    exact absurd hs (by simp)
  · rename_i v hh
    split at hw
    · rename_i hcc
      subst hcc
      rw [Option.mem_def] at hw
      injection hw with hw'
      subst hw'
      obtain ⟨l₁, x, l₂, hsplit, hsub⟩ := hc v (Option.mem_def.mpr hh)
      refine ⟨l₁, x, l₂, ?_, ?_⟩
      · simpa only [Gen.nodes] using hsplit
      · intro k hk hk'
        show (Gen.base (v.fs k hk hk')).nodes.Subperm _
        simpa only [Gen.nodes] using hsub k hk hk'
    · simp at hw

/-! ### The arm fires

The wiring is only *monotone* if the new arm really turns a `none` into a
`some`; the two statements below check exactly that, in general rather than on
an instance.  Together with `GenChain.asAdtField?_isSome_of_allFieldable` they
say: a chain every one of whose elements is `asAdtField?`-able has a field view,
and a `Subtype-Adt` `base` element is now among the `asAdtField?`-able ones. -/

/-- **A `Subtype-Adt` `base` element now HAS a field view.**  Before the arm this
    was `none` at every constructor index — `Scratch/FieldBlockWall.lean`'s
    `h₁_asAdtField_none` / `hId_asAdtField_none`, both by `rfl`.  It is `some`
    exactly when the block's side conditions hold. -/
theorem Gen.asAdtField?_isSome_of_adt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} {T : String} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value} {ctor : Nat} (hD : D.WellFormed)
    (hv : v₀ = .adt T αs τs) (hv' : v₁ = .adt T αs' τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs'[j])
    (hb : AdtBlockOk D Δ T αs αs' τs τs' ctor) :
    (Gen.asAdtField? hD ctor
      (Gen.base (SubtypeVT.covariant
        (SubtypeT.adt hv hv' hlenα hα hlenτ hτ)))).isSome = true := by
  show ((Gen.adtBlockFields? (D := D) (Δ := Δ) (Γ := Γ) ctor
    (SubtypeVT.covariant
      (SubtypeT.adt hv hv' hlenα hα hlenτ hτ))).map (·.1)).isSome = true
  simp only [Gen.adtBlockFields?, dif_pos hb, Option.map_some, Option.isSome_some]

/-- The contravariant reading of the same fact. -/
theorem Gen.asAdtField?_isSome_of_adt_contra {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ : Value} {T : String} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value} {ctor : Nat} (hD : D.WellFormed)
    (hv : v₁ = .adt T αs τs) (hv' : v₀ = .adt T αs' τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs'[j])
    (hb : AdtBlockOk D Δ T αs αs' τs τs' ctor) :
    (Gen.asAdtField? hD ctor
      (Gen.base (SubtypeVT.contravariant
        (SubtypeT.adt hv hv' hlenα hα hlenτ hτ)))).isSome = true := by
  show ((Gen.adtBlockFields? (D := D) (Δ := Δ) (Γ := Γ) ctor
    (SubtypeVT.contravariant
      (SubtypeT.adt hv hv' hlenα hα hlenτ hτ))).map (·.1)).isSome = true
  simp only [Gen.adtBlockFields?, dif_pos hb, Option.map_some, Option.isSome_some]

/-! ### The block side conditions, from well-formedness alone

§62.7 listed "a field chain whose `AdtBlockOk` cannot be certified" as a
fallback row, and §62.9 item 2 briefed threading `hwa`/`hwb` through
`GenChain.asAdtField?` to remove it — a signature change reaching
`GenChain.Reachable.adtField`.

It is not needed.  `AdtBlockOk` is *definitionally* `D.WellFormed`, the two
endpoints' well-formedness and an in-range constructor index
(`AdtBlockOk.of_wellFormed`), and well-formedness already travels along a chain
for free (`Gen.wellFormed_iff` / `GenChain.wellFormed_iff`, `SubtypeTGen.lean`).
So the two statements below need **no** new argument on any view: they read the
element's own endpoint well-formedness off the chain's, and the constructor
bound off the `.cons` endpoint that chose the index in the first place. -/

/-- **A `Subtype-Adt` `base` element has a field view as soon as its left
    endpoint is well formed**, at any in-range constructor index.  The right
    endpoint's well-formedness is *derived*, not assumed: the element denotes a
    subtyping derivation, and subtyping preserves well-formedness. -/
theorem Gen.asAdtField?_isSome_of_adt_wf {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ : Value} {T : String} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value} {ctor : Nat} (hD : D.WellFormed)
    (hv : v₀ = .adt T αs τs) (hv' : v₁ = .adt T αs' τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs'[j])
    (hw₀ : v₀.WellFormed D Δ)
    (hctor : ctor < (D.lookup T).constructors.length) :
    (Gen.asAdtField? hD ctor
      (Gen.base (SubtypeVT.covariant
        (SubtypeT.adt hv hv' hlenα hα hlenτ hτ)))).isSome = true := by
  have hw₁ : v₁.WellFormed D Δ :=
    (Gen.wellFormed_iff hD
      (Gen.base (SubtypeVT.covariant
        (SubtypeT.adt hv hv' hlenα hα hlenτ hτ)))).mp hw₀
  exact Gen.asAdtField?_isSome_of_adt hD hv hv' hlenα hα hlenτ hτ
    (AdtBlockOk.of_wellFormed hD (hv ▸ hw₀) (hv' ▸ hw₁) hctor)

/-- The contravariant reading of `Gen.asAdtField?_isSome_of_adt_wf`.  Here the
    element runs `v₁ ≤ v₀`, so the assumed endpoint is `v₁`. -/
theorem Gen.asAdtField?_isSome_of_adt_contra_wf {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ : Value} {T : String} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value} {ctor : Nat} (hD : D.WellFormed)
    (hv : v₁ = .adt T αs τs) (hv' : v₀ = .adt T αs' τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs'[j])
    (hw₁ : v₁.WellFormed D Δ)
    (hctor : ctor < (D.lookup T).constructors.length) :
    (Gen.asAdtField? hD ctor
      (Gen.base (SubtypeVT.contravariant
        (SubtypeT.adt hv hv' hlenα hα hlenτ hτ)))).isSome = true := by
  have hw₀ : v₀.WellFormed D Δ :=
    (Gen.wellFormed_iff hD
      (Gen.base (SubtypeVT.contravariant
        (SubtypeT.adt hv hv' hlenα hα hlenτ hτ)))).mpr hw₁
  exact Gen.asAdtField?_isSome_of_adt_contra hD hv hv' hlenα hα hlenτ hτ
    (AdtBlockOk.of_wellFormed hD (hv ▸ hw₁) (hv' ▸ hw₀) hctor)

/-- **The constructor index `composeField` dispatches on is in range**, whenever
    the endpoint that supplied it is well formed.  `Value.fieldCtor` reads the
    index off a `.cons` endpoint, and `Value.WellFormed` of a `.cons` carries
    exactly that bound. -/
theorem Value.WellFormed.cons_ctorLt {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {τs υs : List Value}
    (h : (Value.cons T n αs τs υs).WellFormed D Δ) :
    n < (D.lookup T).constructors.length := by
  simp only [Value.WellFormed] at h
  exact h.2.1.1

/-- **Every element of the chain has a field view at this constructor index.** -/
def GenChain.AllFieldable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => (g.asAdtField? hD ctor).isSome = true
  | _, _, .cons g c =>
      (g.asAdtField? hD ctor).isSome = true ∧ GenChain.AllFieldable hD ctor c

/-- **…and then so does the chain.**  The gluing of `GenChain.asAdtField?` is
    total on the element views: adjacent elements agree on the value between
    them, hence on its field presentation (`Value.HasAdtFields.eq`), so the only
    way the chain view can fail is for an element view to. -/
theorem GenChain.asAdtField?_isSome_of_allFieldable {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    GenChain.AllFieldable hD ctor c → (c.asAdtField? hD ctor).isSome = true
  | _, _, .single g, hf => by
      have hf' : (g.asAdtField? hD ctor).isSome = true := hf
      simp only [GenChain.asAdtField?]
      cases hg : g.asAdtField? hD ctor with
      | none => rw [hg] at hf'; exact absurd hf' (by simp)
      | some v => rfl
  | _, _, .cons g c, hf => by
      have hf₁ : (g.asAdtField? hD ctor).isSome = true := hf.1
      have hf₂ := GenChain.asAdtField?_isSome_of_allFieldable hD ctor c hf.2
      simp only [GenChain.asAdtField?]
      cases hg : g.asAdtField? hD ctor with
      | none => rw [hg] at hf₁; exact absurd hf₁ (by simp)
      | some wg =>
          cases hc : GenChain.asAdtField? hD ctor c with
          | none => rw [hc] at hf₂; exact absurd hf₂ (by simp)
          | some v => rfl

end BorrowCheck.BC
