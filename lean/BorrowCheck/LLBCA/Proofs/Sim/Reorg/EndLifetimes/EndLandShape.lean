module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableEnd
public import BorrowCheck.LLBCA.Proofs.BotShape
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.P3DResidue

@[expose] public section

/-! # The landing half of P3D across the metadata End (F6″ WP-9 END-KIT)

`reports/bc3-inv-tyite.md` "Proof brief — `Env.P3DTransportOpen.endLifetimes`" and
`reports/bc3-atk-tyite.md` (d), under F6(b) (DeepBot's `tyIte` ends at a `⊥` of either branch).
The metadata End (`Value.EndLifetimes`) keeps every node constructor, child, loan head and a
reserved loan's flag, and changes BC types only in regions, `⊥` annotations, constructor type
arguments and function pointers, none of which the landing walk (`Value.StructAtD D true`)
reads. The relational kit is the *landing shape* of a BC type (`BC.Ty.landShape`): the nodes the
landing walk enters, with lifetimes erased (an ADT's lifetime arguments only up to whether they
are bound), `⊥` annotations erased and constructor type arguments dropped. End keeps it
(`BC.Ty.EndLifetimes.landShape_eq`), a declaration's instantiation depends on its type
arguments only through their shapes (`BC.TypeDecl.fieldTypes_landShape`), and a landing walk is
carried forward along End to a type of the same shape (`Value.StructAtD.endShape`). Hence typing
anchors, deep-⊥, activated contents, hiding-chain folds and landing are carried forward, and hard
loans pull back (`Value.EndLifetimes.landedBack`: the landing half of `Value.P3DBackTuD D id`).
The crossing half is TU (held, CK-11). Proof-only.
-/

namespace BorrowCheck.BC

/-- An optional lifetime of a type up to whether it is bound. -/
def LftVar.boundPart : Option LftVar → Option LftVar
  | some (.bound b) => some (.bound b)
  | _ => none

/-- Proof-only: **the landing shape of a BC type**: the nodes the landing walk enters (boxes,
    tuples, constructor fields, a mutable borrow's content, type-level loans, a reserved loan's
    current and future types, a reserved borrow's current type, an ADT's type arguments,
    conditionals, sets of variants and `⊥`s), lifetimes and annotations erased. -/
def Ty.landShape : Ty → Ty
  | .box τ => .box τ.landShape
  | .tuple τs => .tuple (τs.map Ty.landShape)
  | .cons T n _ υs => .cons T n [] (υs.map Ty.landShape)
  | .mutBorrow _ _ τ_c => .mutBorrow none (.var "") τ_c.landShape
  | .mutLoan _ τ => .mutLoan none τ.landShape
  | .shrLoan _ τ => .shrLoan none τ.landShape
  | .resLoan _ _ τ_c _ τ_f => .resLoan none (.var "") τ_c.landShape none τ_f.landShape
  | .resBorrow _ τ_c _ _ => .resBorrow none τ_c.landShape none (.var "")
  | .adt T βs τs => .adt T (βs.map LftVar.boundPart) (τs.map Ty.landShape)
  | .bot _ => .bot (.var "")
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s τ₀.landShape τ₁.landShape
  | .variants T _ V => .variants T [] (V.map fun υs? => match _ : υs? with
      | none => none
      | some υs => some (υs.map Ty.landShape))
  | .lit _ | .var _ | .shrBorrow _ _ | .fnPtr _ _ _ _ | .symbolic _ _ => .var ""

/-- The landing shape of a set of variants, with the map over the variants written with
    `Option.map`. -/
theorem Ty.landShape_variants (T : String) (τs : List Ty) (V : List (Option (List Ty))) :
    Ty.landShape (.variants T τs V) =
      .variants T [] (V.map (Option.map (List.map Ty.landShape))) := by
  simp only [Ty.landShape, Ty.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? with
  | none => rfl
  | some => rfl

/-- Mapping the landing shape over two pointwise-equal-shape lists. -/
theorem List.map_landShape_eq {τs τs' : List Ty} (hlen : τs.length = τs'.length)
    (h : ∀ i (h₁ : i < τs.length) (h₂ : i < τs'.length), τs'[i].landShape = τs[i].landShape) :
    τs'.map Ty.landShape = τs.map Ty.landShape :=
  List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => by
    simp only [List.getElem_map]
    exact h i (by simpa using h₂) (by simpa using h₁)

/-- Optional free lifetimes erase to `∅`. -/
theorem List.map_ofOpt_boundPart (αs : List (Option Lifetime)) :
    (αs.map LftVar.ofOpt).map LftVar.boundPart = αs.map fun _ => none := by
  simp only [List.map_map]
  refine List.map_congr_left fun a _ => ?_
  cases a with
  | none => rfl
  | some a => rfl

/-- **Ending lifetimes keeps the landing shape of a type.** -/
theorem Ty.EndLifetimes.landShape_eq {D : DeclCtx} {Γ : LftCtx} {τ τ' : Ty}
    (h : Ty.EndLifetimes D Γ τ τ') : τ'.landShape = τ.landShape := by
  induction h with
  | lit h₁ h₂ => subst h₁ h₂; simp [Ty.landShape]
  | var h₁ h₂ => subst h₁ h₂; simp [Ty.landShape]
  | tuple h₁ h₂ hlen _ ih =>
      subst h₁ h₂
      simp only [Ty.landShape]
      rw [List.map_landShape_eq hlen fun i h₁ _ => ih i h₁]
  | adt h₁ h₂ hlenα _ hlen _ ih =>
      subst h₁ h₂
      simp only [Ty.landShape]
      rw [List.map_landShape_eq hlen fun i h₁ _ => ih i h₁, List.map_ofOpt_boundPart,
        List.map_ofOpt_boundPart]
      simp only [List.map_const', hlenα]
  | cons h₁ h₂ _ _ hlen _ ih =>
      subst h₁ h₂
      simp only [Ty.landShape]
      rw [List.map_landShape_eq hlen fun i h₁ _ => ih i h₁]
  | mutBorrowDead h₁ h₂ _ _ _ _ ihc =>
      subst h₁ h₂
      simp only [Ty.landShape]
      rw [ihc]
  | mutBorrowLive h₁ h₂ _ _ _ _ ihc =>
      subst h₁ h₂
      simp only [Ty.landShape]
      rw [ihc]
  | shrBorrowDead h₁ h₂ => subst h₁ h₂; simp [Ty.landShape]
  | shrBorrowLive h₁ h₂ => subst h₁ h₂; simp [Ty.landShape]
  | mutLoanDead h₁ h₂ _ _ ih =>
      subst h₁ h₂
      simp only [Ty.landShape]
      rw [ih]
  | mutLoanLive h₁ h₂ _ _ ih =>
      subst h₁ h₂
      simp only [Ty.landShape]
      rw [ih]
  | shrLoanDead h₁ h₂ _ _ ih =>
      subst h₁ h₂
      simp only [Ty.landShape]
      rw [ih]
  | shrLoanLive h₁ h₂ _ _ ih =>
      subst h₁ h₂
      simp only [Ty.landShape]
      rw [ih]
  | resBorrow h₁ h₂ _ _ _ _ ihp _ =>
      subst h₁ h₂
      simp only [Ty.landShape]
      rw [ihp]
  | resLoan h₁ h₂ _ _ _ _ _ _ ihc ihf =>
      subst h₁ h₂
      simp only [Ty.landShape]
      rw [ihc, ihf]
  | box h₁ h₂ _ ih =>
      subst h₁ h₂
      simp only [Ty.landShape]
      rw [ih]
  | bot h₁ h₂ => subst h₁ h₂; simp [Ty.landShape]
  | fnPtr h₁ h₂ => subst h₁ h₂; simp [Ty.landShape]
  | symbolic h₁ h₂ => subst h₁ h₂; simp [Ty.landShape]
  | ifThenElse h₁ h₂ _ _ ih₀ ih₁ =>
      subst h₁ h₂
      simp only [Ty.landShape]
      rw [ih₀, ih₁]
  | @variants _ _ _ _ _ _ V V' h₁ h₂ _ _ hVlen hnone hlen _ ih =>
      subst h₁ h₂
      rw [Ty.landShape_variants, Ty.landShape_variants]
      congr 1
      refine Variants.ext_lookup (by simp [hVlen]) fun n => ?_
      rw [Variants.lookup_map_optMap, Variants.lookup_map_optMap]
      cases hV : Variants.lookup V n with
      | none => rw [(hnone n).mp hV]
      | some υs =>
          cases hV' : Variants.lookup V' n with
          | none =>
              have h := (hnone n).mpr hV'
              rw [hV] at h
              cases h
          | some υs' =>
              simp only [Option.map_some]
              rw [List.map_landShape_eq (hlen n υs υs' ⟨hV, hV'⟩)
                fun k h₁ h₂ => ih n υs υs' ⟨hV, hV'⟩ k h₁ h₂]

/-- Instantiating a lifetime keeps whether it is bound, when no argument is bound. -/
theorem TypeDecl.boundPart_substLftVar (T_d : TypeDecl) {l : List (Option LftVar)}
    (hl : ∀ x ∈ l, LftVar.boundPart x = none) (b : Option LftVar) :
    LftVar.boundPart (T_d.substLftVar l b) = LftVar.boundPart b := by
  match b with
  | none => rfl
  | some (.bound x) => rfl
  | some (.free a) =>
      simp only [TypeDecl.substLftVar, TypeDecl.lftArg]
      cases T_d.lifetimes.findIdx? (fun b => b.name = a) with
      | none => rfl
      | some i =>
          dsimp only
          cases hx : l[i]? with
          | none => rfl
          | some y => exact hl y (List.mem_of_getElem? hx)

/-- The landing shape of an instantiated declared type depends on the type arguments only
    through their shapes, and not on the lifetime arguments when none is bound. -/
theorem Ty.landShape_substDecl (T_d : TypeDecl) (τ : Ty) :
    ∀ (l₁ l₂ : List (Option LftVar)) (τs₁ τs₂ : List Ty),
      (∀ x ∈ l₁, LftVar.boundPart x = none) → (∀ x ∈ l₂, LftVar.boundPart x = none) →
      (∀ a, ((T_d.tyArg τs₁ a).getD (.var a)).landShape =
        ((T_d.tyArg τs₂ a).getD (.var a)).landShape) →
      (τ.substDecl T_d l₁ τs₁).landShape = (τ.substDecl T_d l₂ τs₂).landShape := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (l₁ l₂ : List (Option LftVar)) (τs₁ τs₂ : List Ty),
      (∀ x ∈ l₁, LftVar.boundPart x = none) → (∀ x ∈ l₂, LftVar.boundPart x = none) →
      (∀ a, ((T_d.tyArg τs₁ a).getD (.var a)).landShape =
        ((T_d.tyArg τs₂ a).getD (.var a)).landShape) →
      (τ.substDecl T_d l₁ τs₁).landShape = (τ.substDecl T_d l₂ τs₂).landShape)
    (motive_2 := fun vs => ∀ (l₁ l₂ : List (Option LftVar)) (τs₁ τs₂ : List Ty),
      (∀ x ∈ l₁, LftVar.boundPart x = none) → (∀ x ∈ l₂, LftVar.boundPart x = none) →
      (∀ a, ((T_d.tyArg τs₁ a).getD (.var a)).landShape =
        ((T_d.tyArg τs₂ a).getD (.var a)).landShape) →
      (vs.map (Ty.substDecl T_d l₁ τs₁)).map Ty.landShape =
        (vs.map (Ty.substDecl T_d l₂ τs₂)).map Ty.landShape)
    (motive_3 := fun V => ∀ vs, some vs ∈ V → ∀ (l₁ l₂ : List (Option LftVar))
      (τs₁ τs₂ : List Ty),
      (∀ x ∈ l₁, LftVar.boundPart x = none) → (∀ x ∈ l₂, LftVar.boundPart x = none) →
      (∀ a, ((T_d.tyArg τs₁ a).getD (.var a)).landShape =
        ((T_d.tyArg τs₂ a).getD (.var a)).landShape) →
      (vs.map (Ty.substDecl T_d l₁ τs₁)).map Ty.landShape =
        (vs.map (Ty.substDecl T_d l₂ τs₂)).map Ty.landShape)
    (motive_4 := fun vs? => ∀ vs, vs? = some vs → ∀ (l₁ l₂ : List (Option LftVar))
      (τs₁ τs₂ : List Ty),
      (∀ x ∈ l₁, LftVar.boundPart x = none) → (∀ x ∈ l₂, LftVar.boundPart x = none) →
      (∀ a, ((T_d.tyArg τs₁ a).getD (.var a)).landShape =
        ((T_d.tyArg τs₂ a).getD (.var a)).landShape) →
      (vs.map (Ty.substDecl T_d l₁ τs₁)).map Ty.landShape =
        (vs.map (Ty.substDecl T_d l₂ τs₂)).map Ty.landShape)
    (t := τ)
  case var =>
    intro a l₁ l₂ τs₁ τs₂ _ _ h
    simpa only [Ty.substDecl] using h a
  case tuple =>
    intro vs ih l₁ l₂ τs₁ τs₂ h₁ h₂ h
    simp only [Ty.substDecl, Ty.landShape]
    rw [ih l₁ l₂ τs₁ τs₂ h₁ h₂ h]
  case mutBorrow =>
    intro α p c _ ihc l₁ l₂ τs₁ τs₂ h₁ h₂ h
    simp only [Ty.substDecl, Ty.landShape]
    rw [ihc l₁ l₂ τs₁ τs₂ h₁ h₂ h]
  case mutLoan =>
    intro α c ihc l₁ l₂ τs₁ τs₂ h₁ h₂ h
    simp only [Ty.substDecl, Ty.landShape]
    rw [ihc l₁ l₂ τs₁ τs₂ h₁ h₂ h]
  case shrLoan =>
    intro α c ihc l₁ l₂ τs₁ τs₂ h₁ h₂ h
    simp only [Ty.substDecl, Ty.landShape]
    rw [ihc l₁ l₂ τs₁ τs₂ h₁ h₂ h]
  case resBorrow =>
    intro α c β f ihc _ l₁ l₂ τs₁ τs₂ h₁ h₂ h
    simp only [Ty.substDecl, Ty.landShape]
    rw [ihc l₁ l₂ τs₁ τs₂ h₁ h₂ h]
  case resLoan =>
    intro α p c β f _ ihc ihf l₁ l₂ τs₁ τs₂ h₁ h₂ h
    simp only [Ty.substDecl, Ty.landShape]
    rw [ihc l₁ l₂ τs₁ τs₂ h₁ h₂ h, ihf l₁ l₂ τs₁ τs₂ h₁ h₂ h]
  case box =>
    intro τ ih l₁ l₂ τs₁ τs₂ h₁ h₂ h
    simp only [Ty.substDecl, Ty.landShape]
    rw [ih l₁ l₂ τs₁ τs₂ h₁ h₂ h]
  case adt =>
    intro U βs υs ih l₁ l₂ τs₁ τs₂ h₁ h₂ h
    have hυ := ih l₁ l₂ τs₁ τs₂ h₁ h₂ h
    simp only [List.map_map] at hυ
    simp only [Ty.substDecl, Ty.landShape, List.map_map, hυ]
    congr 1
    refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp_apply, TypeDecl.boundPart_substLftVar T_d h₁,
      TypeDecl.boundPart_substLftVar T_d h₂]
  case cons =>
    intro T n τs υs _ ih l₁ l₂ τs₁ τs₂ h₁ h₂ h
    simp only [Ty.substDecl, Ty.landShape]
    rw [ih l₁ l₂ τs₁ τs₂ h₁ h₂ h]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ l₁ l₂ τs₁ τs₂ h₁ h₂ h
    simp only [Ty.substDecl, Ty.landShape]
    rw [ih₀ l₁ l₂ τs₁ τs₂ h₁ h₂ h, ih₁ l₁ l₂ τs₁ τs₂ h₁ h₂ h]
  case variants =>
    intro U vs V _ ihV l₁ l₂ τs₁ τs₂ h₁ h₂ h
    rw [Ty.substDecl_variants, Ty.substDecl_variants, Ty.landShape_variants,
      Ty.landShape_variants, Variants.map_optMap_map, Variants.map_optMap_map]
    congr 1
    apply Variants.map_optMap_congr
    intro ws hws
    simpa only [List.map_map] using ihV ws hws l₁ l₂ τs₁ τs₂ h₁ h₂ h
  case lit | symbolic | shrBorrow | bot | fnPtr =>
    intros
    simp only [Ty.substDecl, Ty.landShape]
  case nil => intros; rfl
  case cons =>
    intro v vs ih ihs l₁ l₂ τs₁ τs₂ h₁ h₂ h
    simp only [List.map_cons]
    rw [ih l₁ l₂ τs₁ τs₂ h₁ h₂ h, ihs l₁ l₂ τs₁ τs₂ h₁ h₂ h]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- **A constructor's field types have the landing shapes of their type arguments' shapes**:
    any lifetime arguments, type arguments of equal shapes. -/
theorem TypeDecl.fieldTypes_landShape (T_d : TypeDecl) (n : Nat)
    (αs αs' : List (Option Lifetime)) {τs τs' : List Ty} (γs : List (Option Lifetime))
    (hτ : τs'.map Ty.landShape = τs.map Ty.landShape) :
    (T_d.fieldTypesExists n αs' τs' γs).map Ty.landShape =
      (T_d.fieldTypesExists n αs τs γs).map Ty.landShape := by
  have hof : ∀ (l : List (Option Lifetime)), ∀ x ∈ l.map LftVar.ofOpt,
      LftVar.boundPart x = none := fun l x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    cases a with
    | none => rfl
    | some a => rfl
  simp only [TypeDecl.fieldTypesExists_eq_substDecl]
  simp only [List.map_map]
  refine List.map_congr_left fun τ _ => ?_
  simp only [Function.comp_apply]
  refine Ty.landShape_substDecl (T_d.ctorBinders n) τ _ _ _ _ (hof _) (hof _) fun a => ?_
  unfold TypeDecl.tyArg
  cases (T_d.ctorBinders n).typeVars.findIdx? (fun b => b.name = a) with
  | none => rfl
  | some j =>
      dsimp only
      have hj := congrArg (fun l => l[j]?) hτ
      simp only [List.getElem?_map] at hj
      cases h₁ : τs'[j]? with
      | none =>
          rw [h₁] at hj
          cases h₂ : τs[j]? with
          | none => rfl
          | some y => rw [h₂] at hj; cases hj
      | some x =>
          rw [h₁] at hj
          cases h₂ : τs[j]? with
          | none => rw [h₂] at hj; cases hj
          | some y =>
              rw [h₂] at hj
              exact Option.some.inj hj

/-! ### Inverting a landing shape -/

/-- A type of the landing shape of a `⊥` is a `⊥`. -/
theorem Ty.eq_bot_of_landShape {τ : Ty} (h : τ.landShape = .bot (.var "")) :
    ∃ A, τ = .bot A := by
  cases τ with
  | bot A => exact ⟨A, rfl⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box
  | adt | cons | fnPtr | symbolic | ifThenElse | variants => simp [Ty.landShape] at h

theorem Ty.eq_ite_of_landShape {τ a b : Ty} {s : SymbolicId}
    (h : τ.landShape = .ifThenElse s a b) :
    ∃ a' b', τ = .ifThenElse s a' b' ∧ a'.landShape = a ∧ b'.landShape = b := by
  cases τ with
  | ifThenElse s' a' b' =>
      simp only [Ty.landShape, Ty.ifThenElse.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨a', b', rfl, rfl, rfl⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box
  | adt | cons | fnPtr | symbolic | bot | variants => simp [Ty.landShape] at h

theorem Ty.eq_mutLoan_of_landShape {τ x : Ty} (h : τ.landShape = .mutLoan none x) :
    ∃ α τ₀, τ = .mutLoan α τ₀ ∧ τ₀.landShape = x := by
  cases τ with
  | mutLoan α τ₀ =>
      simp only [Ty.landShape, Ty.mutLoan.injEq, true_and] at h
      exact ⟨α, τ₀, rfl, h⟩
  | lit | var | tuple | mutBorrow | shrBorrow | ifThenElse | shrLoan | resBorrow | resLoan | box
  | adt | cons | fnPtr | symbolic | bot | variants => simp [Ty.landShape] at h

theorem Ty.eq_shrLoan_of_landShape {τ x : Ty} (h : τ.landShape = .shrLoan none x) :
    ∃ α τ₀, τ = .shrLoan α τ₀ ∧ τ₀.landShape = x := by
  cases τ with
  | shrLoan α τ₀ =>
      simp only [Ty.landShape, Ty.shrLoan.injEq, true_and] at h
      exact ⟨α, τ₀, rfl, h⟩
  | lit | var | tuple | mutBorrow | shrBorrow | ifThenElse | mutLoan | resBorrow | resLoan | box
  | adt | cons | fnPtr | symbolic | bot | variants => simp [Ty.landShape] at h

theorem Ty.eq_box_of_landShape {τ x : Ty} (h : τ.landShape = .box x) :
    ∃ τ₀, τ = .box τ₀ ∧ τ₀.landShape = x := by
  cases τ with
  | box τ₀ =>
      simp only [Ty.landShape, Ty.box.injEq] at h
      exact ⟨τ₀, rfl, h⟩
  | lit | var | tuple | mutBorrow | shrBorrow | ifThenElse | mutLoan | resBorrow | resLoan
  | shrLoan | adt | cons | fnPtr | symbolic | bot | variants => simp [Ty.landShape] at h

theorem Ty.eq_mutBorrow_of_landShape {τ x : Ty}
    (h : τ.landShape = .mutBorrow none (.var "") x) :
    ∃ β p c, τ = .mutBorrow β p c ∧ c.landShape = x := by
  cases τ with
  | mutBorrow β p c =>
      simp only [Ty.landShape, Ty.mutBorrow.injEq, true_and] at h
      exact ⟨β, p, c, rfl, h⟩
  | lit | var | tuple | box | shrBorrow | ifThenElse | mutLoan | resBorrow | resLoan
  | shrLoan | adt | cons | fnPtr | symbolic | bot | variants => simp [Ty.landShape] at h

theorem Ty.eq_resLoan_of_landShape {τ c f : Ty}
    (h : τ.landShape = .resLoan none (.var "") c none f) :
    ∃ α p c' β f', τ = .resLoan α p c' β f' ∧ c'.landShape = c ∧ f'.landShape = f := by
  cases τ with
  | resLoan α p c' β f' =>
      simp only [Ty.landShape, Ty.resLoan.injEq, true_and] at h
      exact ⟨α, p, c', β, f', rfl, h.1, h.2⟩
  | lit | var | tuple | box | shrBorrow | ifThenElse | mutLoan | resBorrow | mutBorrow
  | shrLoan | adt | cons | fnPtr | symbolic | bot | variants => simp [Ty.landShape] at h

theorem Ty.eq_resBorrow_of_landShape {τ c : Ty}
    (h : τ.landShape = .resBorrow none c none (.var "")) :
    ∃ α c' β f, τ = .resBorrow α c' β f ∧ c'.landShape = c := by
  cases τ with
  | resBorrow α c' β f =>
      simp only [Ty.landShape, Ty.resBorrow.injEq, true_and, and_true] at h
      exact ⟨α, c', β, f, rfl, h⟩
  | lit | var | tuple | box | shrBorrow | ifThenElse | mutLoan | resLoan | mutBorrow
  | shrLoan | adt | cons | fnPtr | symbolic | bot | variants => simp [Ty.landShape] at h

theorem Ty.eq_tuple_of_landShape {τ : Ty} {xs : List Ty}
    (h : τ.landShape = .tuple xs) : ∃ τs, τ = .tuple τs ∧ τs.map Ty.landShape = xs := by
  cases τ with
  | tuple τs =>
      simp only [Ty.landShape, Ty.tuple.injEq] at h
      exact ⟨τs, rfl, h⟩
  | lit | var | resBorrow | box | shrBorrow | ifThenElse | mutLoan | resLoan | mutBorrow
  | shrLoan | adt | cons | fnPtr | symbolic | bot | variants => simp [Ty.landShape] at h

theorem Ty.eq_cons_of_landShape {τ : Ty} {T : String} {n : Nat} {xs : List Ty}
    (h : τ.landShape = .cons T n [] xs) :
    ∃ τs υs, τ = .cons T n τs υs ∧ υs.map Ty.landShape = xs := by
  cases τ with
  | cons T' n' τs υs =>
      simp only [Ty.landShape, Ty.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl, h⟩ := h
      exact ⟨τs, υs, rfl, h⟩
  | lit | var | resBorrow | box | shrBorrow | ifThenElse | mutLoan | resLoan | mutBorrow
  | shrLoan | adt | tuple | fnPtr | symbolic | bot | variants => simp [Ty.landShape] at h

theorem Ty.eq_adt_of_landShape {τ : Ty} {T : String} {bs : List (Option LftVar)}
    {xs : List Ty} (h : τ.landShape = .adt T bs xs) :
    ∃ βs τs, τ = .adt T βs τs ∧ βs.map LftVar.boundPart = bs ∧ τs.map Ty.landShape = xs := by
  cases τ with
  | adt T' βs τs =>
      simp only [Ty.landShape, Ty.adt.injEq] at h
      obtain ⟨rfl, h₁, h₂⟩ := h
      exact ⟨βs, τs, rfl, h₁, h₂⟩
  | lit | var | resBorrow | box | shrBorrow | ifThenElse | mutLoan | resLoan | mutBorrow
  | shrLoan | cons | tuple | fnPtr | symbolic | bot | variants => simp [Ty.landShape] at h

theorem Ty.eq_variants_of_landShape {τ : Ty} {T : String} {W : List (Option (List Ty))}
    (h : τ.landShape = .variants T [] W) :
    ∃ τs V, τ = .variants T τs V ∧ V.map (Option.map (List.map Ty.landShape)) = W := by
  cases τ with
  | variants T' τs V =>
      rw [Ty.landShape_variants, Ty.variants.injEq] at h
      obtain ⟨rfl, -, h⟩ := h
      exact ⟨τs, V, rfl, h⟩
  | lit | var | resBorrow | box | shrBorrow | ifThenElse | mutLoan | resLoan | mutBorrow
  | shrLoan | cons | tuple | fnPtr | symbolic | bot | adt => simp [Ty.landShape] at h

/-- Lifetime arguments erasing as optional free ones are optional free ones. -/
theorem List.eq_map_ofOpt_of_boundPart :
    ∀ {βs : List (Option LftVar)} {αs : List (Option Lifetime)},
      βs.map LftVar.boundPart = (αs.map LftVar.ofOpt).map LftVar.boundPart →
      ∃ αs' : List (Option Lifetime), βs = αs'.map LftVar.ofOpt
  | [], _, _ => ⟨[], rfl⟩
  | b :: βs, [], h => by simp at h
  | b :: βs, a :: αs, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hb, h⟩ := h
      obtain ⟨αs', rfl⟩ := List.eq_map_ofOpt_of_boundPart h
      have hb' : LftVar.boundPart b = none := by
        rw [hb]
        cases a with
        | none => rfl
        | some a => rfl
      match b, hb' with
      | none, _ => exact ⟨none :: αs', rfl⟩
      | some (.free x), _ => exact ⟨some x :: αs', rfl⟩

/-- An index of a list with the same image under `f` as another. -/
theorem List.getElem?_of_map_eq {α β : Type} {f : α → β} {l l' : List α} {k : Nat} {x : α}
    (hm : l'.map f = l.map f) (h : l[k]? = some x) : ∃ y, l'[k]? = some y ∧ f y = f x := by
  have hk := congrArg (fun l => l[k]?) hm
  simp only [List.getElem?_map, h, Option.map_some] at hk
  obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.mp hk
  exact ⟨y, hy, he⟩

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Γ : LftCtx}

/-! ### End keeps the nodes the landing walk reads -/

theorem Option.Rel.some_left_ls {α β : Type} {R : α → β → Prop} {a : α} {b : Option β}
    (h : Option.Rel R (some a) b) : ∃ y, b = some y ∧ R a y := by
  cases h with
  | some h => exact ⟨_, rfl, h⟩

theorem Option.Rel.none_left_ls {α β : Type} {R : α → β → Prop} {b : Option β}
    (h : Option.Rel R none b) : b = none := by
  cases h
  rfl

/-- End keeps live reservations. -/
theorem Value.EndLifetimes.isLiveRes_iff_ls {v v' : Value} (h : Value.EndLifetimes D Γ v v') :
    v'.IsLiveRes ↔ v.IsLiveRes := by
  cases h with
  | @resLoan _ _ _ _ res _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ =>
      subst h₁ h₂
      cases res with
      | true => exact Iff.rfl
      | false => exact Iff.rfl
  | _ => subst_vars; simp [Value.IsLiveRes]

/-- End keeps holders of live reservations (shape-preserving). -/
theorem Value.EndLifetimes.holdsLiveRes_iff_ls {v v' : Value}
    (h : Value.EndLifetimes D Γ v v') : v'.HoldsLiveRes ↔ v.HoldsLiveRes := by
  induction h with
  | fakeMutLoan h₁ h₂ _ ih =>
      subst h₁ h₂
      exact ih
  | shrLoan h₁ h₂ _ ih =>
      subst h₁ h₂
      exact ih
  | ifThenElse h₁ h₂ _ _ _ ih =>
      subst h₁ h₂
      exact ih
  | @resLoan _ _ _ _ res _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ =>
      subst h₁ h₂
      cases res with
      | true => exact Iff.rfl
      | false => exact Iff.rfl
  | _ => subst_vars; simp [Value.HoldsLiveRes]

/-- Reads are carried forward by End. -/
theorem Value.EndLifetimes.read_fwd_ls :
    ∀ (P : PathElems) {v v' r : Value}, Value.EndLifetimes D Γ v v' → Read v P r →
      ∃ r', Read v' P r' ∧ Value.EndLifetimes D Γ r r'
  | [], v, v', _, h, hr => ⟨v', .base rfl rfl, (Read.det (.base rfl rfl) hr) ▸ h⟩
  | e :: P, _, _, _, h, hr => by
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      have hcr := h.childAt_tu e
      rw [hc] at hcr
      obtain ⟨c', hc', hcd⟩ := Option.Rel.some_left_ls hcr
      obtain ⟨r', hr₀, hrel⟩ := Value.EndLifetimes.read_fwd_ls P hcd hr'
      exact ⟨r', Read.cons_iff.mpr ⟨c', hc', hr₀⟩, hrel⟩

/-- A single folded-spine step is carried forward by End. -/
theorem Value.EndLifetimes.spine1_fwd_ls {v v' : Value} (h : Value.EndLifetimes D Γ v v')
    (e : PathElem) (hs : v.FoldedSpineAlong [e]) : v'.FoldedSpineAlong [e] := by
  cases h with
  | tuple h1 h2 h3 h4 =>
      subst h1 h2
      cases e with
      | field j =>
          have hc := List.rel_getElem?_tu h3 (fun i hi _ => h4 i hi) j
          simp only [Value.FoldedSpineAlong] at hs ⊢
          obtain ⟨x, hx, -⟩ := hs
          rw [hx] at hc
          obtain ⟨y, hy, -⟩ := Option.Rel.some_left_ls hc
          exact ⟨y, hy, trivial⟩
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  | adt h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      subst h1 h2
      cases e with
      | field j =>
          have hc := List.rel_getElem?_tu h8 (fun i hi _ => h9 i hi) j
          simp only [Value.FoldedSpineAlong] at hs ⊢
          obtain ⟨x, hx, -⟩ := hs
          rw [hx] at hc
          obtain ⟨y, hy, -⟩ := Option.Rel.some_left_ls hc
          exact ⟨y, hy, trivial⟩
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  | cons h1 h2 h3 h4 h5 h6 =>
      subst h1 h2
      cases e with
      | field j =>
          have hc := List.rel_getElem?_tu h5 (fun i hi _ => h6 i hi) j
          simp only [Value.FoldedSpineAlong] at hs ⊢
          obtain ⟨x, hx, -⟩ := hs
          rw [hx] at hc
          obtain ⟨y, hy, -⟩ := Option.Rel.some_left_ls hc
          exact ⟨y, hy, trivial⟩
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  | variants h1 h2 h3 h4 _ =>
      subst h1 h2
      cases e with
      | field j =>
          have hc := List.rel_getElem?_tu h3 (fun i hi _ => h4 i hi) j
          simp only [Value.FoldedSpineAlong] at hs ⊢
          obtain ⟨x, hx, -⟩ := hs
          rw [hx] at hc
          obtain ⟨y, hy, -⟩ := Option.Rel.some_left_ls hc
          exact ⟨y, hy, trivial⟩
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  | @resLoan _ _ _ _ res _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 =>
      subst h1 h2
      revert hs
      cases res with
      | false =>
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong]
      | true =>
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong]
  | _ =>
      subst_vars
      revert hs
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong]

/-- Folded spines are carried forward by End. -/
theorem Value.EndLifetimes.foldedSpineAlong_fwd_ls :
    ∀ (Y : PathElems) {v v' : Value}, Value.EndLifetimes D Γ v v' → v.FoldedSpineAlong Y →
      v'.FoldedSpineAlong Y
  | [], _, _, _, _ => trivial
  | e :: Y, _, _, h, hw => by
      obtain ⟨hs, d, hd, hY⟩ := Value.foldedSpineAlong_cons_iff.mp hw
      have hc := h.childAt_tu e
      rw [hd] at hc
      obtain ⟨d', hd', hdd⟩ := Option.Rel.some_left_ls hc
      exact Value.foldedSpineAlong_cons_iff.mpr ⟨h.spine1_fwd_ls e hs, d', hd',
        Value.EndLifetimes.foldedSpineAlong_fwd_ls Y hdd hY⟩

/-! ### Inversions of End at the nodes the walks read -/

theorem Value.EndLifetimes.box_left_ls {w v' : Value} (h : Value.EndLifetimes D Γ (.box w) v') :
    ∃ w', v' = .box w' ∧ Value.EndLifetimes D Γ w w' := by
  cases h with
  | box h₁ h₂ h₃ => cases h₁; exact ⟨_, h₂, h₃⟩
  | _ => contradiction

theorem Value.EndLifetimes.mutBorrow_left_ls {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {p0 p : BC.Ty} {w v' : Value}
    (h : Value.EndLifetimes D Γ (.mutBorrow ℓ α₀ α p0 p w) v') :
    ∃ p0' p' w', v' = .mutBorrow ℓ α₀ α p0' p' w' ∧ Value.EndLifetimes D Γ w w' := by
  cases h with
  | mutBorrow h₁ h₂ _ _ h₃ => cases h₁; exact ⟨_, _, _, h₂, h₃⟩
  | _ => contradiction

theorem Value.EndLifetimes.ite_left_ls {s : SymbolicId} {b : Bool} {w : Value} {t0 t : BC.Ty}
    {v' : Value} (h : Value.EndLifetimes D Γ (.ifThenElse s b w t0 t) v') :
    ∃ w' t0' t', v' = .ifThenElse s b w' t0' t' ∧ Value.EndLifetimes D Γ w w' := by
  cases h with
  | ifThenElse h₁ h₂ h₃ => cases h₁; exact ⟨_, _, _, h₂, h₃⟩
  | _ => contradiction

theorem Value.EndLifetimes.tuple_left_ls {ws : List Value} {v' : Value}
    (h : Value.EndLifetimes D Γ (.tuple ws) v') :
    ∃ ws', v' = .tuple ws' ∧ ∀ i : Nat, Option.Rel (Value.EndLifetimes D Γ) ws[i]? ws'[i]? := by
  cases h with
  | tuple h₁ h₂ h₃ h₄ =>
      cases h₁
      exact ⟨_, h₂, List.rel_getElem?_tu h₃ fun i hi _ => h₄ i hi⟩
  | _ => contradiction

theorem Value.EndLifetimes.adt_left_ls {T : String} {n : Nat} {c : Bool} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {v' : Value} (h : Value.EndLifetimes D Γ (.adt T n c hd τs vs ηs ζ φ) v') :
    ∃ hd' τs' vs' ζ', v' = .adt T n c hd' τs' vs' ηs ζ' φ ∧
      ∀ i : Nat, Option.Rel (Value.EndLifetimes D Γ) vs[i]? vs'[i]? := by
  cases h with
  | adt h₁ h₂ _ _ _ _ _ h₃ h₄ =>
      cases h₁
      exact ⟨_, _, _, _, h₂, List.rel_getElem?_tu h₃ fun i hi _ => h₄ i hi⟩
  | cons h₁ h₂ _ _ h₃ h₄ =>
      cases h₁
      exact ⟨_, _, _, _, h₂, List.rel_getElem?_tu h₃ fun i hi _ => h₄ i hi⟩
  | _ => contradiction

theorem Value.EndLifetimes.variants_left_ls {T : String} {n : Nat} {τs : List BC.Ty}
    {vs : List Value} {V : List (Option (List BC.Ty))} {v' : Value}
    (h : Value.EndLifetimes D Γ (.variants T n τs vs V) v') :
    ∃ τs' vs' V', v' = .variants T n τs' vs' V' ∧
      ∀ i : Nat, Option.Rel (Value.EndLifetimes D Γ) vs[i]? vs'[i]? := by
  cases h with
  | variants h₁ h₂ h₃ h₄ =>
      cases h₁
      exact ⟨_, _, _, h₂, List.rel_getElem?_tu h₃ fun i hi _ => h₄ i hi⟩
  | _ => contradiction

/-- A folded value's End: its header's type arguments are ended, its fields related. -/
theorem Value.EndLifetimes.folded_left_ls {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {v' : Value}
    (h : Value.EndLifetimes D Γ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) v') :
    ∃ αs' θ₀' ρs vs' ζ', v' = .adt T n false (some (αs', θ₀')) ρs vs' ηs ζ' φ ∧
      ρs.map BC.Ty.landShape = τs.map BC.Ty.landShape ∧
      ∀ i : Nat, Option.Rel (Value.EndLifetimes D Γ) vs[i]? vs'[i]? := by
  cases h with
  | adt h₁ h₂ _ _ hlenτ hτs _ h₃ h₄ =>
      cases h₁
      exact ⟨_, _, _, _, _, h₂,
        BC.List.map_landShape_eq hlenτ fun i h₁ _ => (hτs i h₁).landShape_eq,
        List.rel_getElem?_tu h₃ fun i hi _ => h₄ i hi⟩
  | cons h₁ => cases h₁
  | _ => contradiction

theorem Value.EndLifetimes.resLoanTrue_left_ls {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τp τf : BC.Ty} {w : Value} {vis : Bool} {τs : List BC.Ty}
    {v' : Value} (h : Value.EndLifetimes D Γ (.resLoan true ℓ α₀ α τp w vis β₀ β τf τs) v') :
    ∃ τp' w' τf' τs', v' = .resLoan true ℓ α₀ α τp' w' vis β₀ β τf' τs' ∧
      Value.EndLifetimes D Γ w w' := by
  cases h with
  | resLoan h₁ h₂ _ h₃ => cases h₁; exact ⟨_, _, _, _, h₂, h₃⟩
  | _ => contradiction

theorem Value.EndLifetimes.arb_left_ls {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {c v' : Value}
    (h : Value.EndLifetimes D Γ (.activatedResBorrow α τ_p β τ_f c) v') :
    ∃ τ_p' τ_f' c', v' = .activatedResBorrow α τ_p' β τ_f' c' ∧
      BC.Ty.EndLifetimes D Γ τ_p τ_p' ∧ Value.EndLifetimes D Γ c c' := by
  cases h with
  | activatedResBorrow h₁ h₂ h₃ _ h₄ => cases h₁; exact ⟨_, _, _, h₂, h₃, h₄⟩
  | _ => contradiction

theorem Value.EndLifetimes.arl_left_ls {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty}
    {c v' : Value} (h : Value.EndLifetimes D Γ (.activatedResLoan α τ_p τ_c β τ_f c) v') :
    ∃ τ_p' τ_c' τ_f' c', v' = .activatedResLoan α τ_p' τ_c' β τ_f' c' ∧
      BC.Ty.EndLifetimes D Γ τ_f τ_f' ∧ Value.EndLifetimes D Γ c c' := by
  cases h with
  | activatedResLoan h₁ h₂ _ _ h₃ h₄ => cases h₁; exact ⟨_, _, _, _, h₂, h₃, h₄⟩
  | _ => contradiction

theorem Value.EndLifetimes.mutLoan_right_ls {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} {v : Value}
    (h : Value.EndLifetimes D Γ v (.mutLoan vis ℓ α₀ α τ_f τs)) :
    ∃ τ_f₀ τs₀, v = .mutLoan vis ℓ α₀ α τ_f₀ τs₀ := by
  cases h with
  | mutLoan h₁ h₂ => cases h₂; exact ⟨_, _, h₁⟩
  | _ => contradiction

theorem Value.EndLifetimes.vml_right_ls {α₀ α : Lifetime} {w : Value} {τ_f : BC.Ty}
    {τs : List BC.Ty} {v : Value}
    (h : Value.EndLifetimes D Γ v (.virtualMutLoan α₀ α w τ_f τs)) :
    ∃ w₀ τ_f₀ τs₀, v = .virtualMutLoan α₀ α w₀ τ_f₀ τs₀ := by
  cases h with
  | virtualMutLoan h₁ h₂ => cases h₂; exact ⟨_, _, _, h₁⟩
  | _ => contradiction

theorem Value.EndLifetimes.resLoanTrue_right_ls {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τp τf : BC.Ty} {w : Value} {vis : Bool} {τs : List BC.Ty}
    {v : Value} (h : Value.EndLifetimes D Γ v (.resLoan true ℓ α₀ α τp w vis β₀ β τf τs)) :
    ∃ τp₀ w₀ τf₀ τs₀, v = .resLoan true ℓ α₀ α τp₀ w₀ vis β₀ β τf₀ τs₀ := by
  cases h with
  | resLoan h₁ h₂ => cases h₂; exact ⟨_, _, _, _, h₁⟩
  | _ => contradiction

/-! ### The landing walk, anchors and landing across End -/

/-- **A landing walk is carried forward by End** to any type of the same landing shape, reaching
    a type of the same landing shape (F6(b): a `tyIte` ends at a `⊥` of either branch, whose
    annotation End may change). -/
theorem Value.StructAtD.endShape {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D true v τ P u) :
    ∀ {v' : Value} {τ' : BC.Ty}, Value.EndLifetimes D Γ v v' →
      τ'.landShape = τ.landShape →
      ∃ u', Value.StructAtD D true v' τ' P u' ∧ u'.landShape = u.landShape := by
  induction h with
  | nil => intro v' τ' _ hs; exact ⟨τ', .nil, hs⟩
  | tyIte _ _ _ ih₀ ih₁ =>
      intro v' τ' hE hs
      simp only [BC.Ty.landShape] at hs
      obtain ⟨a, b, rfl, ha, hb⟩ := BC.Ty.eq_ite_of_landShape hs
      obtain ⟨u₀, hu₀, hs₀⟩ := ih₀ hE ha
      obtain ⟨u₁, hu₁, hs₁⟩ := ih₁ hE hb
      simp only [BC.Ty.landShape] at hs₀ hs₁
      obtain ⟨A₀, rfl⟩ := BC.Ty.eq_bot_of_landShape hs₀
      obtain ⟨A₁, rfl⟩ := BC.Ty.eq_bot_of_landShape hs₁
      exact ⟨_, .tyIte rfl hu₀ hu₁, by simp [BC.Ty.landShape]⟩
  | botBelow _ =>
      intro v' τ' _ hs
      simp only [BC.Ty.landShape] at hs
      obtain ⟨A', rfl⟩ := BC.Ty.eq_bot_of_landShape hs
      exact ⟨_, .botBelow rfl, by simp [BC.Ty.landShape]⟩
  | tyMutLoan _ _ ih =>
      intro v' τ' hE hs
      simp only [BC.Ty.landShape] at hs
      obtain ⟨α', τ₀', rfl, h₀⟩ := BC.Ty.eq_mutLoan_of_landShape hs
      obtain ⟨u', hu', hsu⟩ := ih hE h₀
      exact ⟨u', .tyMutLoan rfl hu', hsu⟩
  | tyShrLoan _ _ ih =>
      intro v' τ' hE hs
      simp only [BC.Ty.landShape] at hs
      obtain ⟨α', τ₀', rfl, h₀⟩ := BC.Ty.eq_shrLoan_of_landShape hs
      obtain ⟨u', hu', hsu⟩ := ih hE h₀
      exact ⟨u', .tyShrLoan rfl hu', hsu⟩
  | tyMutLoanE _ ih =>
      intro v' τ' hE hs
      simp only [BC.Ty.landShape] at hs
      obtain ⟨α', τ₀', rfl, h₀⟩ := BC.Ty.eq_mutLoan_of_landShape hs
      obtain ⟨u', hu', hsu⟩ := ih hE h₀
      exact ⟨u', .tyMutLoan rfl hu', hsu⟩
  | tyShrLoanE _ ih =>
      intro v' τ' hE hs
      simp only [BC.Ty.landShape] at hs
      obtain ⟨α', τ₀', rfl, h₀⟩ := BC.Ty.eq_shrLoan_of_landShape hs
      obtain ⟨u', hu', hsu⟩ := ih hE h₀
      exact ⟨u', .tyShrLoan rfl hu', hsu⟩
  | tyResLoan _ hres _ ih =>
      intro v' τ' hE hs
      simp only [BC.Ty.landShape] at hs
      obtain ⟨α', p', c', β', f', rfl, -, hf⟩ := BC.Ty.eq_resLoan_of_landShape hs
      obtain ⟨u', hu', hsu⟩ := ih hE hf
      exact ⟨u', .tyResLoan rfl (fun h => hres (hE.holdsLiveRes_iff_ls.mp h)) hu', hsu⟩
  | resLoanCur _ _ ih =>
      intro v' τ' hE hs
      obtain ⟨τp', w', τf', τs', rfl, hw⟩ := hE.resLoanTrue_left_ls
      simp only [BC.Ty.landShape] at hs
      obtain ⟨α', p', c', β', f', rfl, hc, -⟩ := BC.Ty.eq_resLoan_of_landShape hs
      obtain ⟨u', hu', hsu⟩ := ih hw hc
      exact ⟨u', .resLoanCur rfl hu', hsu⟩
  | @ite s b w _ _ τ₀ τ₁ _ _ _ ih =>
      intro v' τ' hE hs
      obtain ⟨w', t0', t', rfl, hw⟩ := hE.ite_left_ls
      simp only [BC.Ty.landShape] at hs
      obtain ⟨a, a', rfl, ha, ha'⟩ := BC.Ty.eq_ite_of_landShape hs
      cases b with
      | true =>
          obtain ⟨u', hu', hsu⟩ := ih hw ha
          exact ⟨u', .ite hu', hsu⟩
      | false =>
          obtain ⟨u', hu', hsu⟩ := ih hw ha'
          exact ⟨u', .ite hu', hsu⟩
  | vIte _ ih =>
      intro v' τ' hE hs
      obtain ⟨w', t0', t', rfl, hw⟩ := hE.ite_left_ls
      obtain ⟨u', hu', hsu⟩ := ih hw hs
      exact ⟨u', .vIte hu', hsu⟩
  | vLoan hl _ hres _ ih =>
      intro v' τ' hE hs
      have hc := hE.childAt_tu .loan
      rw [hl] at hc
      obtain ⟨w', hw', hw⟩ := Option.Rel.some_left_ls hc
      obtain ⟨u', hu', hsu⟩ := ih hw hs
      exact ⟨u', .vLoan hw' (fun h => by cases h) (fun h => hres (hE.isLiveRes_iff_ls.mp h))
        hu', hsu⟩
  | box _ ih =>
      intro v' τ' hE hs
      obtain ⟨w', rfl, hw⟩ := hE.box_left_ls
      simp only [BC.Ty.landShape] at hs
      obtain ⟨τ₀', rfl, h₀⟩ := BC.Ty.eq_box_of_landShape hs
      obtain ⟨u', hu', hsu⟩ := ih hw h₀
      exact ⟨u', .box hu', hsu⟩
  | mutBorrow _ ih =>
      intro v' τ' hE hs
      obtain ⟨p0', p', w', rfl, hw⟩ := hE.mutBorrow_left_ls
      simp only [BC.Ty.landShape] at hs
      obtain ⟨β', q', c', rfl, hc⟩ := BC.Ty.eq_mutBorrow_of_landShape hs
      obtain ⟨u', hu', hsu⟩ := ih hw hc
      exact ⟨u', .mutBorrow hu', hsu⟩
  | resBorrow _ _ ih =>
      intro v' τ' hE hs
      obtain ⟨p0', p', w', rfl, hw⟩ := hE.mutBorrow_left_ls
      simp only [BC.Ty.landShape] at hs
      obtain ⟨α', c', β', f', rfl, hc⟩ := BC.Ty.eq_resBorrow_of_landShape hs
      obtain ⟨u', hu', hsu⟩ := ih hw hc
      exact ⟨u', .resBorrow rfl hu', hsu⟩
  | @tuple ws τs i w τ u P hw hτ _ ih =>
      intro v' τ' hE hs
      obtain ⟨ws', rfl, hws⟩ := hE.tuple_left_ls
      simp only [BC.Ty.landShape] at hs
      obtain ⟨τs', rfl, hτs⟩ := BC.Ty.eq_tuple_of_landShape hs
      have hc := hws i
      rw [hw] at hc
      obtain ⟨w', hw', hww⟩ := Option.Rel.some_left_ls hc
      obtain ⟨τ₀', hτ₀', hτsh⟩ := BC.List.getElem?_of_map_eq hτs hτ
      obtain ⟨u', hu', hsu⟩ := ih hww hτsh
      exact ⟨u', .tuple hw' hτ₀' hu', hsu⟩
  | @cons T n c hd τs' vs ηs ζ φ τs υs k w υ u P hw hυ _ ih =>
      intro v' τ' hE hs
      obtain ⟨hd', τs'', vs', ζ', rfl, hvs⟩ := hE.adt_left_ls
      simp only [BC.Ty.landShape] at hs
      obtain ⟨τs₁, υs', rfl, hυs⟩ := BC.Ty.eq_cons_of_landShape hs
      have hc := hvs k
      rw [hw] at hc
      obtain ⟨w', hw', hww⟩ := Option.Rel.some_left_ls hc
      obtain ⟨υ', hυ', hυsh⟩ := BC.List.getElem?_of_map_eq hυs hυ
      obtain ⟨u', hu', hsu⟩ := ih hww hυsh
      exact ⟨u', .cons hw' hυ' hu', hsu⟩
  | @variants T n c hd τs' vs ηs ζ φ τs Vv υs k w υ u P hltV hnV hw hυ _ ih =>
      intro v' τ' hE hs
      obtain ⟨hd', τs'', vs', ζ', rfl, hvs⟩ := hE.adt_left_ls
      rw [BC.Ty.landShape_variants] at hs
      obtain ⟨τs₁, V', rfl, hV⟩ := BC.Ty.eq_variants_of_landShape hs
      obtain ⟨υs', hnV', hυs⟩ := BC.Variants.lookup_of_map_optMap_eq hV hnV
      have hc := hvs k
      rw [hw] at hc
      obtain ⟨w', hw', hww⟩ := Option.Rel.some_left_ls hc
      obtain ⟨υ', hυ', hυsh⟩ := BC.List.getElem?_of_map_eq hυs hυ
      obtain ⟨u', hu', hsu⟩ := ih hww hυsh
      exact ⟨u', .variants hltV hnV' hw' hυ' hu', hsu⟩
  | @vField T n τsF vs VF τF k w υ u P hltV hw hυ _ ih =>
      intro v' τ' hE hs
      obtain ⟨τsF', vs', VF', rfl, hvs⟩ := hE.variants_left_ls
      have hc := hvs k
      rw [hw] at hc
      obtain ⟨w', hw', hww⟩ := Option.Rel.some_left_ls hc
      cases hυ with
      | variants hn hυk =>
          rw [BC.Ty.landShape_variants] at hs
          obtain ⟨τs₁, W', rfl, hW⟩ := BC.Ty.eq_variants_of_landShape hs
          obtain ⟨υs', hn', hυs⟩ := BC.Variants.lookup_of_map_optMap_eq hW hn
          obtain ⟨υ', hυ', hυsh⟩ := BC.List.getElem?_of_map_eq hυs hυk
          obtain ⟨u', hu', hsu⟩ := ih hww hυsh
          exact ⟨u', .vField hltV hw' (.variants hn' hυ') hu', hsu⟩
      | cons hυk =>
          simp only [BC.Ty.landShape] at hs
          obtain ⟨τs₁, υs', rfl, hυs⟩ := BC.Ty.eq_cons_of_landShape hs
          obtain ⟨υ', hυ', hυsh⟩ := BC.List.getElem?_of_map_eq hυs hυk
          obtain ⟨u', hu', hsu⟩ := ih hww hυsh
          exact ⟨u', .vField hltV hw' (.cons hυ') hu', hsu⟩
      | @adt T_d αsT τsT _ hT hτk =>
          simp only [BC.Ty.landShape] at hs
          obtain ⟨βs, τsT', rfl, hβ, hτs⟩ := BC.Ty.eq_adt_of_landShape hs
          obtain ⟨αsT', rfl⟩ := BC.List.eq_map_ofOpt_of_boundPart hβ
          have hft : ∀ (αs : List (Option Lifetime)) (τs : List BC.Ty),
              T_d.fieldTypes n αs τs = T_d.fieldTypesExists n αs τs [] := fun αs τs =>
            (BC.TypeDecl.fieldTypesExists_replicate_none T_d n αs τs 0).symm
          rw [hft] at hτk
          obtain ⟨υ', hυ', hυsh⟩ := BC.List.getElem?_of_map_eq
            (BC.TypeDecl.fieldTypes_landShape T_d n αsT αsT' [] hτs) hτk
          rw [← hft] at hυ'
          obtain ⟨u', hu', hsu⟩ := ih hww hυsh
          exact ⟨u', .vField hltV hw' (.adt hT hυ') hu', hsu⟩
  | @adt T n c hd τs' vs ηs ζ φ T_d αsT τsT k w τ u P hT hw hτ _ ih =>
      intro v' τ' hE hs
      obtain ⟨hd', τs'', vs', ζ', rfl, hvs⟩ := hE.adt_left_ls
      simp only [BC.Ty.landShape] at hs
      obtain ⟨βs, τsT', rfl, hβ, hτs⟩ := BC.Ty.eq_adt_of_landShape hs
      obtain ⟨αsT', rfl⟩ := BC.List.eq_map_ofOpt_of_boundPart hβ
      have hc := hvs k
      rw [hw] at hc
      obtain ⟨w', hw', hww⟩ := Option.Rel.some_left_ls hc
      obtain ⟨τ'', hτ'', hτsh⟩ := BC.List.getElem?_of_map_eq
        (BC.TypeDecl.fieldTypes_landShape T_d n αsT αsT' (if c then [] else ηs.map some) hτs) hτ
      obtain ⟨u', hu', hsu⟩ := ih hww hτsh
      exact ⟨u', .adt hT hw' hτ'' hu', hsu⟩

/-- **A typing anchor is carried forward by End**, to a node related by End and a type of the
    same landing shape. -/
theorem Value.TypeAnchor.endShape {root root' : Value} (hE : Value.EndLifetimes D Γ root root')
    {Q : PathElems} {x : Value} {τ : BC.Ty} (h : root.TypeAnchor D Q x τ) :
    ∃ x' τ', root'.TypeAnchor D Q x' τ' ∧ Value.EndLifetimes D Γ x x' ∧
      τ'.landShape = τ.landShape := by
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  have hsp' := hE.foldedSpineAlong_fwd_ls Q₀ hsp
  obtain ⟨x', hrQ', hx⟩ := hE.read_fwd_ls Q hrQ
  rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrK, hT, hτ⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hrB, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hrL, hcs, hres, rfl⟩
  · obtain ⟨K', hrK', hK⟩ := hE.read_fwd_ls Q₀ hrK
    obtain ⟨αs', θ₀', ρs, vs', ζ', rfl, hρ, -⟩ := hK.folded_left_ls
    obtain ⟨τ', hτ', hsh⟩ := BC.List.getElem?_of_map_eq
      (BC.TypeDecl.fieldTypes_landShape T_d n αs αs' (ηs.map some) hρ) hτ
    exact ⟨x', τ', ⟨Q₀, hsp', hrQ', .inl ⟨k, T, n, αs', θ₀', ρs, vs', ηs, ζ', φ, T_d, rfl, hrK',
      hT, hτ'⟩⟩, hx, hsh⟩
  · obtain ⟨B', hrB', hB⟩ := hE.read_fwd_ls Q₀ hrB
    obtain ⟨τ_p', τ_f', c', rfl, hp, -⟩ := hB.arb_left_ls
    exact ⟨x', .mutBorrow β τ_f' τ_p', ⟨Q₀, hsp', hrQ', .inr (.inl ⟨α, τ_p', β, τ_f', c', rfl,
      hrB', rfl⟩)⟩, hx, by simp only [BC.Ty.landShape, hp.landShape_eq]⟩
  · obtain ⟨L', hrL', hL⟩ := hE.read_fwd_ls Q₀ hrL
    obtain ⟨τ_p', τ_c', τ_f', c', rfl, hf, hc⟩ := hL.arl_left_ls
    exact ⟨x', τ_f', ⟨Q₀, hsp', hrQ', .inr (.inr ⟨α, τ_p', τ_c', β, τ_f', c', rfl, hrL',
      hc.spine1_fwd_ls .loan hcs, fun h => hres (hc.holdsLiveRes_iff_ls.mp h), rfl⟩)⟩, hx,
      hf.landShape_eq⟩

/-- **Deep below ⊥ is carried forward by End.** -/
theorem Value.BelowBotD.endShape {root root' : Value} (hE : Value.EndLifetimes D Γ root root')
    {S : PathElems} (h : root.BelowBotD D S) : root'.BelowBotD D S := by
  obtain ⟨Q, x, τ, S₁, S₂, A, rfl, hanc, hst⟩ := h
  obtain ⟨x', τ', hanc', hx, hsh⟩ := hanc.endShape hE
  obtain ⟨u', hu', hsu⟩ := hst.endShape hx hsh
  simp only [BC.Ty.landShape] at hsu
  obtain ⟨A', rfl⟩ := BC.Ty.eq_bot_of_landShape hsu
  exact ⟨Q, x', τ', S₁, S₂, A', rfl, hanc', hu'⟩

/-- **Activated contents are carried forward by End.** -/
theorem Value.InArlArbContent.endShape {root root' : Value}
    (hE : Value.EndLifetimes D Γ root root') {P : PathElems} (h : root.InArlArbContent P) :
    root'.InArlArbContent P := by
  obtain ⟨Q₀, R, u, rfl, hru, hu⟩ := h
  obtain ⟨u', hru', hu'⟩ := hE.read_fwd_ls Q₀ hru
  refine ⟨Q₀, R, u', rfl, hru', ?_⟩
  rcases hu with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
  · obtain ⟨_, _, _, rfl, -, -⟩ := hu'.arb_left_ls
    exact .inl ⟨_, _, _, _, _, rfl⟩
  · obtain ⟨_, _, _, _, rfl, -, -⟩ := hu'.arl_left_ls
    exact .inr ⟨_, _, _, _, _, _, rfl⟩

/-- **The hiding-chain fold is carried forward by End** (End keeps a fold's hidden lifetimes),
    in environments whose anchor chains grow (`hC`). -/
theorem Value.InsideFoldedHidingChainAlong.endShape {root root' : Value}
    (hE : Value.EndLifetimes D Γ root root') {E E' : Env}
    (hC : ∀ a η, η ∈ Env.chain E a → η ∈ Env.chain E' a) {P : PathElems} {α₀ : Lifetime}
    (h : root.InsideFoldedHidingChainAlong E P α₀) :
    root'.InsideFoldedHidingChainAlong E' P α₀ := by
  obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr, hη⟩ := h
  obtain ⟨K', hr', hK⟩ := hE.read_fwd_ls Q hr
  obtain ⟨hd', τs', υs', ζ', rfl, -⟩ := hK.adt_left_ls
  refine ⟨Q, e, S, T, n, hd', τs', υs', ηs, ζ', φ, rfl, hr', ?_⟩
  rcases hη with hη | ⟨η, hm, hc⟩
  · exact .inl hη
  · exact .inr ⟨η, hm, hC _ _ hc⟩

/-- **Landing is carried forward by End.** -/
theorem Value.LandedAt.endShape {root root' : Value} (hE : Value.EndLifetimes D Γ root root')
    {E E' : Env} (hC : ∀ a η, η ∈ Env.chain E a → η ∈ Env.chain E' a) {P : PathElems}
    {α₀ : Lifetime} (h : root.LandedAt D E P α₀) : root'.LandedAt D E' P α₀ := by
  rcases h with hns | hbb | harl | hfc
  · exact .inl fun hs => hns (hE.foldedSpineAlong_back_tu P hs)
  · exact .inr (.inl (hbb.endShape hE))
  · exact .inr (.inr (.inl (harl.endShape hE)))
  · exact .inr (.inr (.inr (hfc.endShape hE hC)))

/-- **Hard loans pull back across End** (End keeps every loan head and a reserved loan's
    flag). -/
theorem Value.HardLoanAt.endBack {root root' : Value} (hE : Value.EndLifetimes D Γ root root')
    {P : PathElems} {a : Lifetime} (h : root'.HardLoanAt P a) : root.HardLoanAt P a := by
  rcases h with (⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, w, τ_f, τs, hr⟩) |
      ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, ha⟩
  · obtain ⟨x, hx, hxx⟩ := hE.read_back_tu P hr
    obtain ⟨τ_f₀, τs₀, rfl⟩ := hxx.mutLoan_right_ls
    exact .inl (.inl ⟨vis, ℓ, α, τ_f₀, τs₀, hx⟩)
  · obtain ⟨x, hx, hxx⟩ := hE.read_back_tu P hr
    obtain ⟨w₀, τ_f₀, τs₀, rfl⟩ := hxx.vml_right_ls
    exact .inl (.inr ⟨α, w₀, τ_f₀, τs₀, hx⟩)
  · obtain ⟨x, hx, hxx⟩ := hE.read_back_tu P hr
    obtain ⟨τp₀, w₀, τf₀, τs₀, rfl⟩ := hxx.resLoanTrue_right_ls
    exact .inr ⟨ℓ, α₀, α, τp₀, w₀, vis, β₀, β, τf₀, τs₀, hx, ha⟩

/-- **The landing half of P3D across the metadata End** (`Value.P3DBackTuD D id v v'`'s second
    conjunct; `Env.P3DTransportOpen.endLifetimes`'s landing half, `reports/bc3-inv-tyite.md`): a
    hard loan of the ended value is one of the source at the same position, whose landing
    carries over. -/
theorem Value.EndLifetimes.p3DBack_landing {v v' : Value} (hE : Value.EndLifetimes D Γ v v') :
    ∀ (E E' : Env), Env.ChainMapTuD id E E' → ∀ (P : PathElems) (α₀ : Lifetime),
      v'.HardLoanAt P α₀ → v'.LandedAt D E' P α₀ ∨ ∃ (P₀ : PathElems) (α₀' : Lifetime),
        v.HardLoanAt P₀ α₀' ∧ α₀ = id α₀' ∧ (v.LandedAt D E P₀ α₀' → v'.LandedAt D E' P α₀) :=
  fun _ _ hC P α₀ hl => .inr ⟨P, α₀, hl.endBack hE, rfl, fun h => h.endShape hE hC⟩

end BorrowCheck.LLBCA

end
