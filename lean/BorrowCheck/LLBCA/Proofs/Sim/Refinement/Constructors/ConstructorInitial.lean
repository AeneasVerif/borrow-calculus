module

public import BorrowCheck.BC.Proofs.SubtypingBase
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorViewFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem argsShapeM {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T_d : BC.TypeDecl} {m : BC.SubtypeMode} {τs τs' : List BC.Ty}
    (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      BC.SubtypeMV D Δ Γ (T_d.adtMode j m) (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega))) :
    τs.map BC.Ty.shape = τs'.map BC.Ty.shape := by
  refine List.ext_getElem (by simpa using hlen) fun j hj _ => ?_
  simp only [List.length_map] at hj
  simp only [List.getElem_map]
  exact (hτ j hj).toShape

/- A proof-only partial observation. Outer None rejects a different constructor
   of the selected ADT; inner None records a non-ADT head. Loan wrappers are
   retained on each observed field, so their subtyping rules remain explicit. -/
private def constructorFields (T : String) (T_d : BC.TypeDecl) (c : Nat) :
    BC.Ty → Option (Option (List BC.Ty))
  | .adt U αs τs =>
      if U = T then
        if T_d.ctorExists c = [] then some (some (T_d.fieldTypes c (αs.map BC.LftVar.toFree?) τs))
        else some none
      else some none
  | .cons U n _ fields =>
      if U = T then if n = c then some (some fields) else none else some none
  | .mutLoan α v =>
      (constructorFields T T_d c v).map (fun fs => fs.map (List.map (BC.Ty.mutLoan α)))
  | .shrLoan α v =>
      (constructorFields T T_d c v).map (fun fs => fs.map (List.map (BC.Ty.shrLoan α)))
  | .resLoan _ _ _ β f =>
      (constructorFields T T_d c f).map (fun fs => fs.map (List.map (BC.Ty.mutLoan β)))
  | .variants U _ V => if U = T then (BC.Variants.lookup V c).map some else some none
  | _ => some none

@[simp] private theorem map_toFree?_map_ofOpt (as : List (Option Lifetime)) :
    (as.map BC.LftVar.ofOpt).map BC.LftVar.toFree? = as := by
  simp [List.map_map, Function.comp_def]

private abbrev FieldsBelow (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (xs ys : Option (List BC.Ty)) : Prop :=
  ∀ bs, ys = some bs → ∃ as, xs = some as ∧ List.Forall₂ (BC.SharedSubtype D Δ Γ) as bs

private theorem sharedList_refl {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (xs : List BC.Ty) : List.Forall₂ (BC.SharedSubtype D Δ Γ) xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (.refl) ih

private theorem sharedList_trans {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {xs ys zs : List BC.Ty}
    (h : List.Forall₂ (BC.SharedSubtype D Δ Γ) xs ys)
    (h' : List.Forall₂ (BC.SharedSubtype D Δ Γ) ys zs) :
    List.Forall₂ (BC.SharedSubtype D Δ Γ) xs zs := by
  induction h generalizing zs with
  | nil => cases h'; exact .nil
  | cons h hs ih =>
      cases h' with
      | cons h' hs' => exact .cons (BC.SubtypeM.trans h h') (ih hs')

private theorem sharedList_map {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx}
    {xs ys : List BC.Ty} {f g : BC.Ty → BC.Ty}
    (hfg : ∀ x y, BC.SharedSubtype D Δ Γ x y → BC.SharedSubtype D Δ Γ' (f x) (g y))
    (h : List.Forall₂ (BC.SharedSubtype D Δ Γ) xs ys) :
    List.Forall₂ (BC.SharedSubtype D Δ Γ') (xs.map f) (ys.map g) := by
  induction h with
  | nil => exact .nil
  | cons h hs ih => exact .cons (hfg _ _ h) ih

private theorem fieldsBelow_none {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (xs : Option (List BC.Ty)) : FieldsBelow D Δ Γ xs none := by
  intro bs hb
  cases hb

private theorem fieldsBelow_refl {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (xs : Option (List BC.Ty)) : FieldsBelow D Δ Γ xs xs := by
  intro bs hb
  exact ⟨bs, hb, sharedList_refl bs⟩

private theorem fieldsBelow_trans {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {xs ys zs : Option (List BC.Ty)}
    (h : FieldsBelow D Δ Γ xs ys) (h' : FieldsBelow D Δ Γ ys zs) :
    FieldsBelow D Δ Γ xs zs := by
  intro cs hc
  obtain ⟨bs, hb, hbc⟩ := h' cs hc
  obtain ⟨as, ha, hab⟩ := h bs hb
  exact ⟨as, ha, sharedList_trans hab hbc⟩

private theorem fieldsBelow_map {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx}
    {xs ys : Option (List BC.Ty)} {f g : BC.Ty → BC.Ty}
    (hfg : ∀ x y, BC.SharedSubtype D Δ Γ x y → BC.SharedSubtype D Δ Γ' (f x) (g y))
    (h : FieldsBelow D Δ Γ xs ys) :
    FieldsBelow D Δ Γ' (xs.map (List.map f)) (ys.map (List.map g)) := by
  cases ys with
  | none => exact fieldsBelow_none _
  | some ys =>
      obtain ⟨xs, rfl, hxy⟩ := h ys rfl
      intro zs hz
      cases Option.some.inj hz
      exact ⟨xs.map f, rfl, sharedList_map hfg hxy⟩

private theorem sharedList_of_get {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {xs ys : List BC.Ty} (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), BC.SharedSubtype D Δ Γ xs[i] ys[i]) :
    List.Forall₂ (BC.SharedSubtype D Δ Γ) xs ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact .nil
      | cons y ys => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          refine .cons (h 0 (by simp)) (ih (by simpa using hlen) ?_)
          intro i hi
          exact h (i + 1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hi)

theorem _root_.BorrowCheck.BC.SharedSubtype.list_refl
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} (xs : List BC.Ty) :
    List.Forall₂ (BC.SharedSubtype D Δ Γ) xs xs :=
  sharedList_refl xs

theorem _root_.BorrowCheck.BC.SharedSubtype.list_trans
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {xs ys zs : List BC.Ty}
    (h : List.Forall₂ (BC.SharedSubtype D Δ Γ) xs ys)
    (h' : List.Forall₂ (BC.SharedSubtype D Δ Γ) ys zs) :
    List.Forall₂ (BC.SharedSubtype D Δ Γ) xs zs :=
  sharedList_trans h h'

theorem _root_.BorrowCheck.BC.SharedSubtype.list_of_get
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {xs ys : List BC.Ty}
    (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), BC.SharedSubtype D Δ Γ xs[i] ys[i]) :
    List.Forall₂ (BC.SharedSubtype D Δ Γ) xs ys :=
  sharedList_of_get hlen h

/- Only the shell inspected by constructorFields must be nonconditional.
   Constructor fields, type arguments and borrow contents remain unrestricted. -/
private def ConstructorFieldsSource : BC.Ty → Prop
  | .mutLoan _ v | .shrLoan _ v => ConstructorFieldsSource v
  | .resLoan _ _ _ _ f => ConstructorFieldsSource f
  | .ifThenElse _ _ _ => False
  | _ => True

private theorem constructorFieldsSource_of_fields
    {T : String} {Td : BC.TypeDecl} {c : Nat} {v : BC.Ty} {fields : List BC.Ty}
    (ho : constructorFields T Td c v = some (some fields)) :
    ConstructorFieldsSource v := by
  cases v with
  | mutLoan α v =>
      cases hv : constructorFields T Td c v with
      | none => simp only [constructorFields, hv, Option.map_none, reduceCtorEq] at ho
      | some fs =>
          cases fs with
          | none =>
              simp only [constructorFields, hv, Option.map_some, Option.map_none,
                Option.some.injEq, reduceCtorEq] at ho
          | some fs => exact constructorFieldsSource_of_fields (v := v) hv
  | shrLoan α v =>
      cases hv : constructorFields T Td c v with
      | none => simp only [constructorFields, hv, Option.map_none, reduceCtorEq] at ho
      | some fs =>
          cases fs with
          | none =>
              simp only [constructorFields, hv, Option.map_some, Option.map_none,
                Option.some.injEq, reduceCtorEq] at ho
          | some fs => exact constructorFieldsSource_of_fields (v := v) hv
  | resLoan α p current β future =>
      cases hf : constructorFields T Td c future with
      | none => simp only [constructorFields, hf, Option.map_none, reduceCtorEq] at ho
      | some fs =>
          cases fs with
          | none =>
              simp only [constructorFields, hf, Option.map_some, Option.map_none,
                Option.some.injEq, reduceCtorEq] at ho
          | some fs => exact constructorFieldsSource_of_fields (v := future) hf
  | ifThenElse s left right =>
      simp only [constructorFields, Option.some.injEq, reduceCtorEq] at ho
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | box | bot | symbolic | adt | variants
  | cons | fnPtr =>
      trivial

private theorem shared_constructorFieldsSource
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v w : BC.Ty}
    (h : BC.SharedSubtype D Δ Γ v w) :
    ConstructorFieldsSource v → ConstructorFieldsSource w := by
  apply BC.SharedSubtype.recShared (t := h)
    (motive_1 := fun _ _ v w _ => ConstructorFieldsSource v → ConstructorFieldsSource w)
    (motive_2 := fun _ _ _ _ _ => True)
  case refl =>
      intro Γ _ v w he hs
      subst he
      exact hs
  case transRule =>
      intro Γ _ v u w h₀ h₁ ih₀ ih₁ hs
      exact ih₁ (ih₀ hs)
  case literalValue =>
      intros
      subst_vars
      simp only [BC.Literal.Val.toType, ConstructorFieldsSource]
  case mutBorrow =>
      intros
      subst_vars
      trivial
  case shrBorrow =>
      intros
      subst_vars
      trivial
  case mutLoan =>
      intro Γ _ v w α β a b he₀ he₁ hl h ih hs
      subst he₀; subst he₁
      exact ih hs
  case shrLoan =>
      intro Γ _ v w α β a b he₀ he₁ _ h ih hs
      subst he₀; subst he₁
      exact ih hs
  case resBorrow =>
      intros
      subst_vars
      trivial
  case resBorrowActivate =>
      intros
      subst_vars
      trivial
  case resBorrowRight =>
      intros
      subst_vars
      trivial
  case sharedResLoan =>
      intro Γ _ v w α α' β β' p p' a a' f f' he₀ he₁ ha hb hp hc hf ihc ihf hs
      subst he₀; subst he₁
      exact ihf hs
  case sharedResLoanActivate =>
      intros
      subst_vars
      assumption
  case resLoanDeadRight =>
      intros
      subst_vars
      assumption
  case box =>
      intros
      subst_vars
      trivial
  case tuple =>
      intros
      subst_vars
      trivial
  case sharedBot =>
      intros
      subst_vars
      trivial
  case mutBorrowDeadRight | shrBorrowDeadRight | sharedMutBorrowDeadRight
      | sharedShrBorrowDeadRight =>
      intros
      subst_vars
      trivial
  case mutLoanDeadLeft =>
      intro Γ _ v w α a b he₀ he₁ hd h ih hs
      subst he₀; subst he₁
      exact ih hs
  case sharedShrLoanLeft =>
      intro Γ _ v w α a b he₀ he₁ h ih hs
      subst he₀; subst he₁
      exact ih hs
  case sharedMutLoanRight =>
      intro Γ _ v w α a b he₀ he₁ h ih hs
      subst he₀; subst he₁
      exact ih hs
  case shrLoanRight =>
      intro Γ _ v w α a b he₀ he₁ h ih hs
      subst he₀; subst he₁
      exact ih hs
  case adt =>
      intros
      subst_vars
      trivial
  case cons =>
      intros
      subst_vars
      trivial
  case consAdt =>
      intros
      subst_vars
      trivial
  case adtStruct =>
      intros
      subst_vars
      trivial
  case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₁ hv₂
      obtain ⟨_, _, _, rfl⟩ := BC.Ty.eq_fnPtr_of_mapOptLifetimes hv₁
      obtain ⟨_, _, _, rfl⟩ := BC.Ty.eq_fnPtr_of_mapOptLifetimes hv₂
      intros
      trivial
  case symbolicElim =>
      intros
      subst_vars
      trivial
  case symbolicSubtype =>
      intros
      subst_vars
      trivial
  case ifThenElse =>
      intros
      subst_vars
      contradiction
  case variants | consVariants | variantsCons | variantsAdt =>
      intros
      subst_vars
      trivial
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case shrLoanSubsumed =>
      intro Γ _ v w α _ a b he₀ he₁ h _ _ ih hs
      subst he₀; subst he₁
      exact ih hs
  case shrLoanDeadLeft =>
      intro Γ _ v w α a b he₀ he₁ _ h ih hs
      subst he₀; subst he₁
      exact ih hs
  case mutLoanRight =>
      intro Γ _ v w α a b he₀ he₁ h ih hs
      subst he₀; subst he₁
      exact ih hs
  case mutLoanRightForget =>
      intro Γ _ v w α a b he₀ he₁ h _ ih hs
      subst he₀; subst he₁
      exact ih hs
  case bot =>
      intros
      subst_vars
      trivial
  case resLoanActivate =>
      intros
      subst_vars
      assumption
  case resLoan =>
      intro Γ _ v w α α' β β' p p' a a' f f' he₀ he₁ ha hb hp hc hf ihc _ ihf hs
      subst he₀; subst he₁
      exact ihf hs
private theorem shared_constructorFields
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v w : BC.Ty}
    (h : BC.SharedSubtype D Δ Γ v w) :
    ∀ (T : String) (T_d : BC.TypeDecl) (c : Nat),
      D.WellFormed → D.HasTypeDecl T T_d → c < T_d.constructors.length →
      v.WellFormed D Δ → ConstructorFieldsSource v →
      ∀ xs, constructorFields T T_d c v = some xs →
        ∃ ys, constructorFields T T_d c w = some ys ∧ FieldsBelow D Δ Γ xs ys := by
  apply BC.SharedSubtype.recShared (t := h)
    (motive_1 := fun Γ _ v w _ =>
      ∀ (T : String) (T_d : BC.TypeDecl) (c : Nat),
        D.WellFormed → D.HasTypeDecl T T_d → c < T_d.constructors.length →
        v.WellFormed D Δ → ConstructorFieldsSource v →
        ∀ xs, constructorFields T T_d c v = some xs →
          ∃ ys, constructorFields T T_d c w = some ys ∧ FieldsBelow D Δ Γ xs ys)
    (motive_2 := fun _ _ _ _ _ => True)
  case sharedResLoan =>
      intro Γ _ v w α α' β β' p p' a a' f f' hs ht ha hb hp hc hf ihc ihf
        T Td c hD hT hc₀ hw hsource xs hx
      subst hs; subst ht
      cases hfields : constructorFields T Td c f with
      | none => simp only [constructorFields, hfields, Option.map_none, reduceCtorEq] at hx
      | some fs =>
          have he : xs = fs.map (List.map (BC.Ty.mutLoan β)) := by
            simpa only [constructorFields, hfields, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          obtain ⟨fs', he', hrel⟩ :=
            ihf T Td c hD hT hc₀ (BC.Ty.WellFormed.resLoan_iff.mp hw).2.2.2.2.1 hsource fs hfields
          exact ⟨fs'.map (List.map (BC.Ty.mutLoan β')),
            by simp only [constructorFields, he', Option.map_some],
            fieldsBelow_map (fun x y h => .mutLoan rfl rfl hb h) hrel⟩
  case sharedResLoanActivate | resLoanDeadRight | resLoanActivate =>
      intros
      subst_vars
      rename_i xs hw hsource hx
      exact ⟨xs, by simpa only [constructorFields] using hx, fieldsBelow_refl xs⟩
  case resBorrow =>
      intro Γ _ v w α α' β β' p p' f f' hs ht ha hb hp hf ihp ihf
        T Td c hD hT hc hw hsource xs hx
      exact ⟨none, by simp only [ht, constructorFields], fieldsBelow_none xs⟩
  case resBorrowActivate | resBorrowRight =>
      intros
      subst_vars
      rename_i xs hw hsource hx
      exact ⟨none, by simp only [constructorFields], fieldsBelow_none xs⟩
  case refl =>
      intro Γ _ v w he T Td c hD hT hc hw hsource xs hx
      subst he
      exact ⟨xs, hx, fieldsBelow_refl xs⟩
  case transRule =>
      intro Γ _ v u w h₀ h₁ ih₀ ih₁ T Td c hD hT hc hw hsource xs hx
      obtain ⟨ys, hy, hxy⟩ := ih₀ T Td c hD hT hc hw hsource xs hx
      obtain ⟨zs, hz, hyz⟩ :=
        ih₁ T Td c hD hT hc (h₀.wf_fwd hD hw)
          (shared_constructorFieldsSource (h₀.shared_change_alpha ∅) hsource) ys hy
      exact ⟨zs, hz, fieldsBelow_trans hxy hyz⟩
  case mutBorrow =>
      intro Γ _ v w α β p p' a b he₀ he₁ hl hp hs ihp ih T Td c hD hT hc hw hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelow_none xs⟩
  case shrBorrow =>
      intro Γ _ v w α β a b he₀ he₁ hl hs ih T Td c hD hT hc hw hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelow_none xs⟩
  case box =>
      intro Γ _ v w a b he₀ he₁ hs ih T Td c hD hT hc hw hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelow_none xs⟩
  case tuple =>
      intro Γ _ v w as bs he₀ he₁ hn hs ih T Td c hD hT hc hw hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelow_none xs⟩
  case sharedBot =>
      intro Γ _ v w a b he₀ he₁ hs T Td c hD hT hc hw hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelow_none xs⟩
  case mutBorrowDeadRight | shrBorrowDeadRight | sharedMutBorrowDeadRight
      | sharedShrBorrowDeadRight =>
      intros
      subst_vars
      exact ⟨none, by simp only [constructorFields], fieldsBelow_none _⟩
  case mutLoan =>
      intro Γ _ v w α β a b he₀ he₁ hl hs ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      cases ha : constructorFields T Td c a with
      | none => simp only [constructorFields, ha, Option.map_none, reduceCtorEq] at hx
      | some as =>
          have he : xs = as.map (List.map (BC.Ty.mutLoan α)) := by
            simpa only [constructorFields, ha, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          obtain ⟨bs, hb, hab⟩ := ih T Td c hD hT hc
            (BC.Ty.WellFormed.mutLoan_iff.mp hw).1 hsource as ha
          exact ⟨bs.map (List.map (BC.Ty.mutLoan β)),
            by simp only [constructorFields, hb, Option.map_some],
            fieldsBelow_map (fun x y hxy => .mutLoan rfl rfl hl hxy) hab⟩
  case shrLoan =>
      intro Γ _ v w α β a b he₀ he₁ _ hs ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      cases ha : constructorFields T Td c a with
      | none => simp only [constructorFields, ha, Option.map_none, reduceCtorEq] at hx
      | some as =>
          have he : xs = as.map (List.map (BC.Ty.shrLoan α)) := by
            simpa only [constructorFields, ha, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          obtain ⟨bs, hb, hab⟩ := ih T Td c hD hT hc
            (BC.Ty.WellFormed.shrLoan_iff.mp hw).1 hsource as ha
          exact ⟨bs.map (List.map (BC.Ty.shrLoan β)),
            by simp only [constructorFields, hb, Option.map_some],
            fieldsBelow_map (fun x y hxy => BC.SubtypeM.shrLoan_shared hxy) hab⟩
  case mutLoanDeadLeft =>
      intro Γ _ v w α a b he₀ he₁ hd hs ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      cases ha : constructorFields T Td c a with
      | none => simp only [constructorFields, ha, Option.map_none, reduceCtorEq] at hx
      | some as =>
          have he : xs = as.map (List.map (BC.Ty.mutLoan α)) := by
            simpa only [constructorFields, ha, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          obtain ⟨bs, hb, hab⟩ := ih T Td c hD hT hc
            (BC.Ty.WellFormed.mutLoan_iff.mp hw).1 hsource as ha
          refine ⟨bs, hb, ?_⟩
          simpa using fieldsBelow_map (f := BC.Ty.mutLoan α) (g := id)
            (fun x y hxy => BC.SubtypeM.mutLoanDeadLeftOld rfl rfl (by decide) hd hxy) hab
  case sharedShrLoanLeft =>
      intro Γ _ v w α a b he₀ he₁ hs ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      cases ha : constructorFields T Td c a with
      | none => simp only [constructorFields, ha, Option.map_none, reduceCtorEq] at hx
      | some as =>
          have he : xs = as.map (List.map (BC.Ty.shrLoan α)) := by
            simpa only [constructorFields, ha, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          obtain ⟨bs, hb, hab⟩ := ih T Td c hD hT hc
            (BC.Ty.WellFormed.shrLoan_iff.mp hw).1 hsource as ha
          refine ⟨bs, hb, ?_⟩
          simpa using fieldsBelow_map (f := BC.Ty.shrLoan α) (g := id)
            (fun x y hxy => BC.SubtypeM.sharedShrLoanLeftOld rfl rfl rfl hxy) hab
  case sharedMutLoanRight =>
      intro Γ _ v w α a b he₀ he₁ hs ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      obtain ⟨ys, hy, hxy⟩ := ih T Td c hD hT hc hw hsource xs hx
      refine ⟨ys.map (List.map (BC.Ty.mutLoan α)),
        by simp only [constructorFields, hy, Option.map_some], ?_⟩
      simpa using fieldsBelow_map (f := id) (g := BC.Ty.mutLoan α)
        (fun x y hxy => BC.SubtypeM.sharedMutLoanRightOld rfl rfl rfl hxy) hxy
  case shrLoanRight =>
      intro Γ _ v w α a b he₀ he₁ hs ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      obtain ⟨ys, hy, hxy⟩ := ih T Td c hD hT hc hw hsource xs hx
      refine ⟨ys.map (List.map (BC.Ty.shrLoan α)),
        by simp only [constructorFields, hy, Option.map_some], ?_⟩
      simpa using fieldsBelow_map (f := id) (g := BC.Ty.shrLoan α)
        (fun x y hxy => BC.SubtypeM.shrLoanRightOld rfl rfl hxy.of_empty_alpha) hxy
  case adt =>
      intro Γ _ v w U Ud as bs ts us he₀ he₁ hd hnα hl hnτ ht ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      by_cases hU : U = T
      · subst U
        obtain rfl := hd.unique hT
        by_cases hex : Ud.ctorExists c = []
        swap
        · exact ⟨none, by simp only [constructorFields, ↓reduceIte, hex], fieldsBelow_none xs⟩
        simp only [constructorFields, ↓reduceIte, hex, Option.some.injEq,
          map_toFree?_map_ofOpt] at hx
        subst xs
        have hsub : BC.SharedSubtype D Δ Γ (.adt T (as.map BC.LftVar.ofOpt) ts)
            (.adt T (bs.map BC.LftVar.ofOpt) us) :=
          .adtOld rfl rfl hd hnα hl hnτ ht
        have hcl := BC.Ty.WellFormed.closed _ hw
        have hw' := (hsub.wellFormedL_iff hD).mp hw.toL
        obtain ⟨⟨Td₀, hd₀, _, hnt₀⟩, hargs⟩ := BC.Ty.WellFormedL.adt_iff.mp hw.toL
        obtain rfl := hd.unique hd₀
        obtain ⟨⟨Td₁, hd₁, _, hnt₁⟩, hargs'⟩ := BC.Ty.WellFormedL.adt_iff.mp hw'
        obtain rfl := hd.unique hd₁
        have hcl' := (hsub.closed_iff hD).mp hcl
        simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Tys.LC_iff] at hcl hcl'
        have hok : BC.SubstWfOk D Ud Δ ts us :=
          ⟨hD, hnt₀, hnt₁, hargs, hargs', argsShapeM hnτ ht, hcl.2, hcl'.2⟩
        refine ⟨some (Ud.fieldTypes c bs us),
          by simp only [constructorFields, ↓reduceIte, hex, map_toFree?_map_ofOpt], ?_⟩
        intro fs hf
        cases Option.some.inj hf
        refine ⟨_, rfl, sharedList_of_get (by simp only [BC.TypeDecl.fieldTypes, List.length_map]) ?_⟩
        exact BC.TypeDecl.fieldTypes_sharedSubtype (hD.consistent hd) (hD.wfVarianceCond hd)
          (hD.wellFormedCtors hd) (hD.wfCall hd) hok hnα hl hnτ ht
          (BC.Ty.WellFormed.adt_iff.mp hw).2.1
          (BC.Ty.WellFormed.adt_iff.mp (hsub.wf_fwd hD hw)).2.1
      · exact ⟨none, by simp only [constructorFields, if_neg hU], fieldsBelow_none xs⟩
  case cons =>
      intro Γ _ v w U n ts us as bs he₀ he₁ hnτ ht hn hs ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      by_cases hU : U = T
      · subst U
        by_cases hn' : n = c
        · subst n
          simp only [constructorFields, ↓reduceIte, Option.some.injEq] at hx
          subst xs
          refine ⟨some bs, by simp only [constructorFields, ↓reduceIte], ?_⟩
          intro fs hf
          cases Option.some.inj hf
          exact ⟨as, rfl, sharedList_of_get hn (fun k hk => (hs k hk).shared_change_alpha ∅)⟩
        · simp only [constructorFields, ↓reduceIte, if_neg hn', reduceCtorEq] at hx
      · exact ⟨none, by simp only [constructorFields, if_neg hU], fieldsBelow_none xs⟩
  case consAdt =>
      intro Γ _ v w U Ud n bs ts us as fs he₀ he₁ hd hnα hnτ ht hn hf hlen hs ih _ hex T Td c hD hT hc hw
          hsource xs hx
      subst he₀; subst he₁
      by_cases hU : U = T
      · subst U
        obtain rfl := hd.unique hT
        by_cases hn' : n = c
        · subst n; subst hf
          simp only [constructorFields, ↓reduceIte, Option.some.injEq] at hx
          subst xs
          refine ⟨some (Ud.fieldTypes c bs us),
            by simp only [constructorFields, ↓reduceIte, hex, map_toFree?_map_ofOpt], ?_⟩
          intro fs hf
          cases Option.some.inj hf
          exact ⟨as, rfl, sharedList_of_get hlen (fun k hk => (hs k hk).shared_change_alpha ∅)⟩
        · simp only [constructorFields, ↓reduceIte, if_neg hn', reduceCtorEq] at hx
      · exact ⟨none, by simp only [constructorFields, if_neg hU], fieldsBelow_none xs⟩
  case adtStruct =>
      intro Γ _ v w U Ud as ts us bs fs he₀ he₁ hd hnα hone hnτ ht hf hlen hs ih _ hex T Td c hD hT hc hw
          hsource xs hx
      subst he₀; subst he₁
      by_cases hU : U = T
      · subst U
        obtain rfl := hd.unique hT
        have hc0 : c = 0 := by omega
        subst c; subst hf
        simp only [constructorFields, ↓reduceIte, hex, Option.some.injEq,
          map_toFree?_map_ofOpt] at hx
        subst xs
        refine ⟨some bs, by simp only [constructorFields, ↓reduceIte], ?_⟩
        intro fs hf
        cases Option.some.inj hf
        exact ⟨_, rfl, sharedList_of_get hlen (fun k hk => (hs k hk).shared_change_alpha ∅)⟩
      · exact ⟨none, by simp only [constructorFields, if_neg hU], fieldsBelow_none xs⟩
  case literalValue =>
      intros
      subst_vars
      refine ⟨none, ?_, fieldsBelow_none _⟩
      simp only [BC.Literal.Val.toType, constructorFields]
  case symbolicElim | symbolicSubtype | ifThenElse =>
      intros
      subst_vars
      exact ⟨none, rfl, fieldsBelow_none _⟩
  case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₀ hv₁
      obtain ⟨_, _, _, rfl⟩ := BC.Ty.eq_fnPtr_of_mapOptLifetimes hv₀
      obtain ⟨_, _, _, rfl⟩ := BC.Ty.eq_fnPtr_of_mapOptLifetimes hv₁
      intros
      subst_vars
      exact ⟨none, rfl, fieldsBelow_none _⟩
  case variants =>
      intro Γ _ v w U Ud τs τs' V V' σ he₀ he₁ hd hlenτ hτlen hargs hlenV hlenV' hcont hlens hpt
        hσ hnlen hncomp ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      by_cases hU : U = T
      · subst U
        cases hfs : BC.Variants.lookup V c with
        | none =>
            simp only [constructorFields, ↓reduceIte, hfs, Option.map_none, reduceCtorEq] at hx
        | some fs =>
            simp only [constructorFields, ↓reduceIte, hfs, Option.map_some,
              Option.some.injEq] at hx
            subst xs
            obtain ⟨fs', hfs'⟩ := Option.ne_none_iff_exists'.mp
              (hcont c (by rw [hfs]; exact Option.some_ne_none fs))
            have hl := hlens c fs fs' ⟨hfs, hfs'⟩
            refine ⟨some fs', by simp only [constructorFields, ↓reduceIte, hfs', Option.map_some],
                                   ?_⟩
            intro bs hb
            cases Option.some.inj hb
            exact ⟨fs, rfl, sharedList_of_get hl (fun k hk =>
              (hpt c fs fs' ⟨hfs, hfs'⟩ k hk (hl ▸ hk)).shared_change_alpha ∅)⟩
      · exact ⟨none, by simp only [constructorFields, if_neg hU], fieldsBelow_none xs⟩
  case consVariants =>
      intro Γ _ v w U Ud n τs υs V he₀ he₁ hd hlenV hlk hnone T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      by_cases hU : U = T
      · subst U
        by_cases hn' : n = c
        · subst n
          simp only [constructorFields, ↓reduceIte, Option.some.injEq] at hx
          subst xs
          exact ⟨some υs, by simp only [constructorFields, ↓reduceIte, hlk, Option.map_some],
            fieldsBelow_refl _⟩
        · simp only [constructorFields, ↓reduceIte, if_neg hn', reduceCtorEq] at hx
      · exact ⟨none, by simp only [constructorFields, if_neg hU], fieldsBelow_none xs⟩
  case variantsCons =>
      intro Γ _ v w U Ud n τs τs' υs υs' V he₀ he₁ hd hlenV hlenτ hargs hlk hnone hlenυ hs ih
        T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      by_cases hU : U = T
      · subst U
        by_cases hn' : n = c
        · subst n
          simp only [constructorFields, ↓reduceIte, hlk, Option.map_some, Option.some.injEq] at hx
          subst xs
          refine ⟨some υs', by simp only [constructorFields, ↓reduceIte], ?_⟩
          intro bs hb
          cases Option.some.inj hb
          exact ⟨υs, rfl, sharedList_of_get hlenυ (fun k hk => (hs k hk).shared_change_alpha ∅)⟩
        · simp only [constructorFields, ↓reduceIte, hnone c (Ne.symm hn'), Option.map_none,
            reduceCtorEq] at hx
      · exact ⟨none, by simp only [constructorFields, if_neg hU], fieldsBelow_none xs⟩
  case variantsAdt =>
      intro Γ _ v w U Ud αs' τs τs' V σ he₀ he₁ hd hlenα hlenτ hτlen hargs hlenV hexv hσ hlens hs ih
        T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      by_cases hU : U = T
      · subst U
        obtain rfl := hd.unique hT
        cases hfs : BC.Variants.lookup V c with
        | none =>
            simp only [constructorFields, ↓reduceIte, hfs, Option.map_none, reduceCtorEq] at hx
        | some fs =>
            simp only [constructorFields, ↓reduceIte, hfs, Option.map_some,
              Option.some.injEq] at hx
            subst xs
            refine ⟨some (Ud.fieldTypes c αs' τs'),
              by simp only [constructorFields, ↓reduceIte, map_toFree?_map_ofOpt, hexv c fs hfs], ?_⟩
            intro bs hb
            cases Option.some.inj hb
            have hl := hlens c fs hfs
            refine ⟨fs, rfl, sharedList_of_get (by rw [BC.TypeDecl.length_fieldTypes]; exact hl) ?_⟩
            intro k hk
            have hk' := (hs c fs hfs k hk (hl ▸ hk)).shared_change_alpha ∅
            subst hσ
            simpa only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.getElem_map] using hk'
      · exact ⟨none, by simp only [constructorFields, if_neg hU], fieldsBelow_none xs⟩
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case shrLoanSubsumed =>
      intro Γ _ v w α _ a b he₀ he₁ hs _ _ ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      cases ha : constructorFields T Td c a with
      | none => simp only [constructorFields, ha, Option.map_none, reduceCtorEq] at hx
      | some as =>
          have he : xs = as.map (List.map (BC.Ty.shrLoan α)) := by
            simpa only [constructorFields, ha, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          obtain ⟨bs, hb, hab⟩ := ih T Td c hD hT hc
            (BC.Ty.WellFormed.shrLoan_iff.mp hw).1 hsource as ha
          refine ⟨bs, hb, ?_⟩
          simpa using fieldsBelow_map (f := BC.Ty.shrLoan α) (g := id)
            (fun x y hxy => BC.SubtypeM.sharedShrLoanLeftOld rfl rfl rfl hxy) hab
  case shrLoanDeadLeft =>
      intro Γ _ v w α a b he₀ he₁ _ hs ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      cases ha : constructorFields T Td c a with
      | none => simp only [constructorFields, ha, Option.map_none, reduceCtorEq] at hx
      | some as =>
          have he : xs = as.map (List.map (BC.Ty.shrLoan α)) := by
            simpa only [constructorFields, ha, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          obtain ⟨bs, hb, hab⟩ := ih T Td c hD hT hc
            (BC.Ty.WellFormed.shrLoan_iff.mp hw).1 hsource as ha
          refine ⟨bs, hb, ?_⟩
          simpa using fieldsBelow_map (f := BC.Ty.shrLoan α) (g := id)
            (fun x y hxy => BC.SubtypeM.sharedShrLoanLeftOld rfl rfl rfl hxy) hab
  case mutLoanRight =>
      intro Γ _ v w α a b he₀ he₁ hs ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      obtain ⟨ys, hy, hxy⟩ := ih T Td c hD hT hc hw hsource xs hx
      refine ⟨ys.map (List.map (BC.Ty.mutLoan α)),
        by simp only [constructorFields, hy, Option.map_some], ?_⟩
      simpa using fieldsBelow_map (f := id) (g := BC.Ty.mutLoan α)
        (fun x y hxy => BC.SubtypeM.mutLoanRightOld rfl rfl hxy) hxy
  case mutLoanRightForget =>
      intro Γ _ v w α a b he₀ he₁ hs _ ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      obtain ⟨ys, hy, hxy⟩ := ih T Td c hD hT hc hw hsource xs hx
      refine ⟨ys.map (List.map (BC.Ty.mutLoan α)),
        by simp only [constructorFields, hy, Option.map_some], ?_⟩
      simpa using fieldsBelow_map (f := id) (g := BC.Ty.mutLoan α)
        (fun x y hxy => BC.SubtypeM.sharedMutLoanRightOld rfl rfl rfl hxy) hxy
  case bot =>
      intro Γ _ v w a b he₀ he₁ _ hs T Td c hD hT hc hw hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelow_none xs⟩
  case resLoan =>
      intro Γ _ v w α α' β β' p p' a a' f f' hs ht ha hb hp hc hf ihc _ ihf
        T Td c hD hT hc₀ hw hsource xs hx
      subst hs; subst ht
      cases hfields : constructorFields T Td c f with
      | none => simp only [constructorFields, hfields, Option.map_none, reduceCtorEq] at hx
      | some fs =>
          have he : xs = fs.map (List.map (BC.Ty.mutLoan β)) := by
            simpa only [constructorFields, hfields, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          obtain ⟨fs', he', hrel⟩ :=
            ihf T Td c hD hT hc₀ (BC.Ty.WellFormed.resLoan_iff.mp hw).2.2.2.2.1 hsource fs hfields
          exact ⟨fs'.map (List.map (BC.Ty.mutLoan β')),
            by simp only [constructorFields, he', Option.map_some],
            fieldsBelow_map (fun x y h => .mutLoan rfl rfl hb h) hrel⟩
private theorem compatArgs_of_shapes
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {xs ys : List BC.Ty}
    (hx : ∀ x ∈ xs, x.WellFormedL D Δ) (hy : ∀ y ∈ ys, y.WellFormedL D Δ)
    (hxc : ∀ x ∈ xs, x.Closed) (hyc : ∀ y ∈ ys, y.Closed)
    (hs : xs.map BC.Ty.shape = ys.map BC.Ty.shape) :
    List.Forall₂ (BC.Compat D) xs ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact .nil
      | cons y ys => simp at hs
  | cons x xs ih =>
      cases ys with
      | nil => simp at hs
      | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at hs
          exact .cons (BC.Compat.ofShapeRec (hx _ (by simp)) (hy _ (by simp))
              (hxc _ (by simp)) (hyc _ (by simp)) hs.1)
            (ih (fun x h => hx x (by simp [h])) (fun y h => hy y (by simp [h]))
              (fun x h => hxc x (by simp [h])) (fun y h => hyc y (by simp [h])) hs.2)

private theorem args_closed {τs : List BC.Ty} (h : BC.Tys.ClosedIn [] τs) :
    ∀ τ ∈ τs, τ.Closed :=
  BC.Tys.LC_iff.mp h

/-- Genuine field transport through an arbitrary composed folded comparison.
    This conclusion does not assert header variance. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.unfold_constructor_of_subtype
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs αs' : List (Option BC.Lifetime)} {τs τs' : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length) (hex : T_d.ctorExists c = [])
    (hwF : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ) :
    BC.SharedSubtype D Δ Γ
      (.cons T c τs (T_d.fieldTypes c αs τs))
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  have hw := hwF.toL
  have hcl := BC.Ty.WellFormed.closed _ hwF
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields h T T_d c hD hT hc hwF trivial
    (some (T_d.fieldTypes c αs τs))
    (by simp only [constructorFields, ↓reduceIte, hex, map_toFree?_map_ofOpt])
  have hy' : ys = some (T_d.fieldTypes c αs' τs') := by
    simpa only [constructorFields, ↓reduceIte, hex, Option.some.injEq, map_toFree?_map_ofOpt]
      using hy.symm
  obtain ⟨xs, hx, hs⟩ := hfields _ hy'
  cases Option.some.inj hx
  have hw' := (h.wellFormedL_iff hD).mp hw
  have hcl' := (h.closed_iff hD).mp hcl
  have hshape : τs.map BC.Ty.shape = τs'.map BC.Ty.shape := by
    have he := h.toShape
    simp only [BC.Ty.shape] at he
    injection he
  have hcargs := compatArgs_of_shapes (BC.Ty.WellFormedL.adt_iff.mp hw).2
    (BC.Ty.WellFormedL.adt_iff.mp hw').2 (args_closed hcl.2) (args_closed hcl'.2) hshape
  exact .cons rfl rfl hcargs.length_eq
    (fun j hj => hcargs.get hj (by simpa only [hcargs.length_eq] using hj))
    hs.length_eq
    (fun k hk => hs.get hk (by simpa only [hs.length_eq] using hk))

/-- The initial header's own constructor is a common lower view, using actual
    field transport through the composed comparison rather than header inversion. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.constructor_common_refinement_of_subtype
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs αs' : List (Option BC.Lifetime)} {τs τs' : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length) (hex : T_d.ctorExists c = [])
    (hwF : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ) :
    BC.SharedSubtype D Δ Γ (.cons T c τs (T_d.fieldTypes c αs τs))
      (.adt T (αs.map BC.LftVar.ofOpt) τs) ∧
    BC.SharedSubtype D Δ Γ (.cons T c τs (T_d.fieldTypes c αs τs))
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) ∧
    (∀ Γ', (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).ValidLifetimes Γ' →
      (BC.Ty.cons T c τs (T_d.fieldTypes c αs τs)).ValidLifetimes Γ') := by
  obtain ⟨⟨Td, hd, ha, hτarity⟩, hargsF, hτarity⟩ := BC.Ty.WellFormed.adt_iff.mp hwF
  obtain rfl := hT.unique hd
  have hαarity : αs.length = T_d.lifetimes.length := by
    simpa only [List.length_map] using ha.symm
  refine ⟨.consAdtOld rfl rfl hT hαarity rfl (fun _ _ => .refl) hc
    rfl rfl
    (fun _ _ => .refl) hτarity.symm hex, h.unfold_constructor_of_subtype hD hT hc hex hwF, ?_⟩
  intro Γ' hl
  obtain ⟨hα, hτ⟩ := BC.Ty.ValidLifetimes_adt.mp hl
  refine BC.Ty.ValidLifetimes_cons.mpr fun τ hτf => ?_
  exact BC.TypeDecl.fieldTypes_allLive
    (fun α hαm => BC.LftValidV_ofOpt.mp (hα _ (List.mem_map_of_mem hαm))) hτ c hτf

/-- Keep an already selected constructor when unfolding its folded target.
    Declaration/source WF justify transport through composed header steps. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.constructor_target
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs' : List (Option BC.Lifetime)} {τs τs' fields : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.cons T c τs fields) (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists c = [])
    (hwF : (BC.Ty.cons T c τs fields).WellFormed D Δ) :
    BC.SharedSubtype D Δ Γ (.cons T c τs fields)
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  have hw := hwF.toL
  have hcl := BC.Ty.WellFormed.closed _ hwF
  obtain ⟨hargs, ⟨Td, hd, hlenτ, hc, hrest⟩, hwfields⟩ := BC.Ty.WellFormedL.cons_iff.mp hw
  obtain rfl := hT.unique hd
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields h T T_d c hD hT hc hwF trivial
    (some fields) (by simp only [constructorFields, ↓reduceIte])
  have hy' : ys = some (T_d.fieldTypes c αs' τs') := by
    simpa only [constructorFields, ↓reduceIte, hex, Option.some.injEq, map_toFree?_map_ofOpt]
      using hy.symm
  obtain ⟨xs, hx, hs⟩ := hfields _ hy'
  cases Option.some.inj hx
  have hw' := (h.wellFormedL_iff hD).mp hw
  have hcl' := (h.closed_iff hD).mp hcl
  have hshape : τs.map BC.Ty.shape = τs'.map BC.Ty.shape := by
    have he := h.toShape
    simp only [BC.Ty.shape] at he
    injection he
  have hcargs := compatArgs_of_shapes hargs (BC.Ty.WellFormedL.adt_iff.mp hw').2
    (args_closed hcl.1) (args_closed hcl'.2) hshape
  exact .cons rfl rfl hcargs.length_eq
    (fun j hj => hcargs.get hj (by simpa only [hcargs.length_eq] using hj))
    hs.length_eq
    (fun k hk => hs.get hk (by simpa only [hs.length_eq] using hk))

theorem _root_.BorrowCheck.BC.SharedSubtype.cons_components
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T U : String} {n m : Nat} {τs σs fields fields' : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.cons T n τs fields) (.cons U m σs fields'))
    (hD : D.WellFormed) (hwF : (BC.Ty.cons T n τs fields).WellFormed D Δ) :
    T = U ∧ n = m ∧ List.Forall₂ (BC.Compat D) τs σs ∧
      List.Forall₂ (BC.SharedSubtype D Δ Γ) fields fields' := by
  have hw := hwF.toL
  have hcl := BC.Ty.WellFormed.closed _ hwF
  have hshape := h.toShape
  simp only [BC.Ty.shape] at hshape
  injection hshape with hU hargs
  subst U
  have hw' := (h.wellFormedL_iff hD).mp hw
  obtain ⟨hτ, ⟨Td, hd, hlenτ, hn, hrest⟩, hf⟩ := BC.Ty.WellFormedL.cons_iff.mp hw
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields h T Td n hD hd hn hwF trivial
    (some fields) (by simp only [constructorFields, ↓reduceIte])
  have hmn : m = n := by
    by_contra hmn
    simp only [constructorFields, ↓reduceIte, if_neg hmn, reduceCtorEq] at hy
  subst m
  have hy' : ys = some fields' := by
    simpa only [constructorFields, ↓reduceIte, Option.some.injEq] using hy.symm
  obtain ⟨xs, hx, hfs⟩ := hfields _ hy'
  cases Option.some.inj hx
  have hcl' := (h.closed_iff hD).mp hcl
  exact ⟨rfl, rfl, compatArgs_of_shapes hτ (BC.Ty.WellFormedL.cons_iff.mp hw').1
    (args_closed hcl.1) (args_closed hcl'.1) hargs, hfs⟩

theorem _root_.BorrowCheck.BC.SharedSubtype.folded_cons_components
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T U : String} {n : Nat} {αs : List (Option BC.Lifetime)} {τs σs fields : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.adt T (αs.map BC.LftVar.ofOpt) τs) (.cons U n σs fields))
    (hD : D.WellFormed) (hwF : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ) :
    T = U ∧ ∃ Td, D.HasTypeDecl T Td ∧ Td.constructors.length = 1 ∧ n = 0 ∧
      Td.ctorExists 0 = [] ∧ List.Forall₂ (BC.Compat D) τs σs ∧
      List.Forall₂ (BC.SharedSubtype D Δ Γ) (Td.fieldTypes 0 αs τs) fields := by
  have hw := hwF.toL
  have hcl := BC.Ty.WellFormed.closed _ hwF
  have hshape := h.toShape
  simp only [BC.Ty.shape] at hshape
  injection hshape with hU hargs
  subst U
  have hw' := (h.wellFormedL_iff hD).mp hw
  obtain ⟨hτ', ⟨Td, hd, hlenτ, hn, hrest⟩, hf⟩ := BC.Ty.WellFormedL.cons_iff.mp hw'
  have hc0 : 0 < Td.constructors.length := by omega
  have hex : Td.ctorExists 0 = [] := by
    by_contra hex
    obtain ⟨ys, hy, hfields⟩ := shared_constructorFields h T Td 0 hD hd hc0 hwF trivial
      none (by simp only [constructorFields, ↓reduceIte, hex])
    by_cases hn0 : n = 0
    · subst n
      simp only [constructorFields, ↓reduceIte, Option.some.injEq] at hy
      obtain ⟨xs, hx, -⟩ := hfields _ hy.symm
      cases hx
    · simp only [constructorFields, ↓reduceIte, if_neg hn0, reduceCtorEq] at hy
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields h T Td 0 hD hd hc0 hwF trivial
    (some (Td.fieldTypes 0 αs τs))
    (by simp only [constructorFields, ↓reduceIte, hex, map_toFree?_map_ofOpt])
  have hn0 : n = 0 := by
    by_contra hn0
    simp only [constructorFields, ↓reduceIte, if_neg hn0, reduceCtorEq] at hy
  subst n
  have hone : Td.constructors.length = 1 := by
    by_contra hne
    have hc1 : 1 < Td.constructors.length := by omega
    obtain ⟨ys₁, hy₁, _⟩ := shared_constructorFields h T Td 1 hD hd hc1 hwF trivial
      (constructorFields T Td 1 (.adt T (αs.map BC.LftVar.ofOpt) τs)).get!
      (by
        simp only [constructorFields, ↓reduceIte]
        split
        · rfl
        · rfl)
    simp only [constructorFields, ↓reduceIte, reduceCtorEq] at hy₁
  have hy' : ys = some fields := by
    simpa only [constructorFields, ↓reduceIte, Option.some.injEq] using hy.symm
  obtain ⟨xs, hx, hfs⟩ := hfields _ hy'
  cases Option.some.inj hx
  have hcl' := (h.closed_iff hD).mp hcl
  exact ⟨rfl, Td, hd, hone, rfl, hex,
    compatArgs_of_shapes (BC.Ty.WellFormedL.adt_iff.mp hw).2 hτ'
      (args_closed hcl.2) (args_closed hcl'.1) hargs, hfs⟩

/-- A set of variants below a constructor of its type has no other variant, and the
    fields of that constructor's variant (if present) are below the constructor's. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.variants_cons_components
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T U : String} {m : Nat} {τs σs fields' : List BC.Ty} {V : List (Option (List BC.Ty))}
    (h : BC.SharedSubtype D Δ Γ (.variants T τs V) (.cons U m σs fields'))
    (hD : D.WellFormed) (hwF : (BC.Ty.variants T τs V).WellFormed D Δ) :
    T = U ∧ List.Forall₂ (BC.Compat D) τs σs ∧
      (∀ k, k ≠ m → BC.Variants.lookup V k = none) ∧
      ∀ fields, BC.Variants.lookup V m = some fields →
        List.Forall₂ (BC.SharedSubtype D Δ Γ) fields fields' := by
  have hw := hwF.toL
  have hcl := BC.Ty.WellFormed.closed _ hwF
  have hshape := h.toShape
  simp only [BC.Ty.shape] at hshape
  injection hshape with hU hargs
  subst U
  have hw' := (h.wellFormedL_iff hD).mp hw
  obtain ⟨hτ, ⟨Td, hd, -, hlenV, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hw
  have hcl' := (h.closed_iff hD).mp hcl
  refine ⟨rfl, compatArgs_of_shapes hτ (BC.Ty.WellFormedL.cons_iff.mp hw').1
    (args_closed hcl.1) (args_closed hcl'.1) hargs, fun k hk => ?_, fun fields hfields => ?_⟩
  · cases hlk : BC.Variants.lookup V k with
    | none => rfl
    | some fs =>
        exfalso
        have hkc : k < Td.constructors.length := by
          rw [hlenV]
          exact BC.Variants.lt_length_of_lookup hlk
        obtain ⟨ys, hy, -⟩ := shared_constructorFields h T Td k hD hd hkc hwF trivial (some fs)
          (by simp only [constructorFields, ↓reduceIte, hlk, Option.map_some])
        simp only [constructorFields, ↓reduceIte, if_neg (Ne.symm hk), reduceCtorEq] at hy
  · have hmc : m < Td.constructors.length := by
      rw [hlenV]
      exact BC.Variants.lt_length_of_lookup hfields
    obtain ⟨ys, hy, hfs⟩ := shared_constructorFields h T Td m hD hd hmc hwF trivial
      (some fields) (by simp only [constructorFields, ↓reduceIte, hfields, Option.map_some])
    have hy' : ys = some fields' := by
      simpa only [constructorFields, ↓reduceIte, Option.some.injEq] using hy.symm
    obtain ⟨xs, hx, hres⟩ := hfs _ hy'
    cases Option.some.inj hx
    exact hres

/-- A constructor application below a set of variants of its type is present in the set,
    with its fields below the variant's fields. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.cons_variants_fields
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T U : String} {n : Nat} {τs σs fields : List BC.Ty} {W : List (Option (List BC.Ty))}
    (h : BC.SharedSubtype D Δ Γ (.cons T n τs fields) (.variants U σs W))
    (hD : D.WellFormed) (hwF : (BC.Ty.cons T n τs fields).WellFormed D Δ) :
    T = U ∧ List.Forall₂ (BC.Compat D) τs σs ∧
      ∃ ws, BC.Variants.lookup W n = some ws ∧
        List.Forall₂ (BC.SharedSubtype D Δ Γ) fields ws := by
  have hw := hwF.toL
  have hcl := BC.Ty.WellFormed.closed _ hwF
  have hshape := h.toShape
  simp only [BC.Ty.shape] at hshape
  injection hshape with hU hargs
  subst U
  have hw' := (h.wellFormedL_iff hD).mp hw
  obtain ⟨hτ, ⟨Td, hd, hlenτ, hn, hrest⟩, hf⟩ := BC.Ty.WellFormedL.cons_iff.mp hw
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields h T Td n hD hd hn hwF trivial
    (some fields) (by simp only [constructorFields, ↓reduceIte])
  have hcl' := (h.closed_iff hD).mp hcl
  have hcargs := compatArgs_of_shapes hτ (BC.Ty.WellFormedL.variants_iff.mp hw').1
    (args_closed hcl.1) (args_closed hcl'.1) hargs
  cases hlk : BC.Variants.lookup W n with
  | none =>
      simp only [constructorFields, ↓reduceIte, hlk, Option.map_none, reduceCtorEq] at hy
  | some ws =>
      have hy' : ys = some ws := by
        simpa only [constructorFields, ↓reduceIte, hlk, Option.map_some, Option.some.injEq]
          using hy.symm
      obtain ⟨xs, hx, hfs⟩ := hfields _ hy'
      cases Option.some.inj hx
      exact ⟨rfl, hcargs, ws, rfl, hfs⟩

/-- A folded ADT below a set of variants of its type: each of its constructors has no
    existential lifetimes (a constructor with existentials has no field view of the folded
    ADT, while every set of variants above a constructor has one). -/
theorem _root_.BorrowCheck.BC.SharedSubtype.adt_variants_exists
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T U : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option BC.LftVar)} {τs σs : List BC.Ty} {W : List (Option (List BC.Ty))}
    (h : BC.SharedSubtype D Δ Γ (.adt T αs τs) (.variants U σs W))
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hwF : (BC.Ty.adt T αs τs).WellFormed D Δ) :
    T_d.ctorExists c = [] := by
  have hshape := h.toShape
  simp only [BC.Ty.shape] at hshape
  injection hshape with hU
  subst U
  by_contra hex
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields h T T_d c hD hT hc hwF trivial none
    (by simp only [constructorFields, ↓reduceIte, hex])
  cases hlk : BC.Variants.lookup W c with
  | none => simp only [constructorFields, ↓reduceIte, hlk, Option.map_none, reduceCtorEq] at hy
  | some ws =>
      simp only [constructorFields, ↓reduceIte, hlk, Option.map_some, Option.some.injEq] at hy
      obtain ⟨xs, hx, -⟩ := hfields _ hy.symm
      cases hx

/-- A well-formed folded ADT with hidden lifetimes or a fold anchor is never seen at a set of
    variants: its pinned header is a folded ADT, whose sets of variants above only have
    constructors without existential lifetimes, while its own constructor has some. -/
theorem Value.WellFormed.folded_not_variants
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {T U : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs σs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {W : List (Option (List BC.Ty))}
    (hw : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ Γ Α allow)
    (hne : ηs ≠ [] ∨ ζ ≠ none) (hD : D.WellFormed)
    (hθ : BC.SharedSubtype D Δ.toBC Γ' θ₀ (.variants U σs W)) : False := by
  obtain ⟨T_d, hT, -, hα, -, hn, -, hnc, -⟩ := hw
  obtain ⟨-, ⟨αs₀, τs₀, rfl, -, -⟩, hθw, -⟩ := hα _ _ rfl
  have hex := BC.SharedSubtype.adt_variants_exists hθ hD hT hn hθw
  obtain ⟨hlenη, -, hζ⟩ := hnc rfl
  have hη : ηs = [] := List.eq_nil_of_length_eq_zero (by rw [hlenη, hex]; rfl)
  exact hne.elim (fun hne' => hne' hη) (fun hζ' => hζ hζ' hη)

/-- A constructor application below a set of variants is below the present variant's
    constructor view. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.cons_variants_select
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T U : String} {n : Nat} {τs σs fields ws : List BC.Ty} {W : List (Option (List BC.Ty))}
    (h : BC.SharedSubtype D Δ Γ (.cons T n τs fields) (.variants U σs W))
    (hD : D.WellFormed) (hwF : (BC.Ty.cons T n τs fields).WellFormed D Δ)
    (hws : BC.Variants.lookup W n = some ws) :
    BC.SharedSubtype D Δ Γ (.cons T n τs fields) (.cons U n σs ws) := by
  obtain ⟨rfl, hcargs, ws', hlk, hfs⟩ := h.cons_variants_fields hD hwF
  rw [hws] at hlk
  cases hlk
  exact .cons rfl rfl hcargs.length_eq
    (fun j hj => hcargs.get hj (by simpa only [hcargs.length_eq] using hj))
    hfs.length_eq
    (fun k hk => hfs.get hk (by simpa only [hfs.length_eq] using hk))

open Classical in
noncomputable def sharedAdtHead (Γ : BC.LftCtx) : BC.Ty → Bool
  | .adt _ _ _ | .cons _ _ _ _ | .variants _ _ _ => true
  | .mutLoan α v => decide (BC.LftDead Γ (BC.LftVar.toFree? α)) && sharedAdtHead Γ v
  | .shrLoan _ v => sharedAdtHead Γ v
  | .resLoan _ _ _ β f => decide (BC.LftDead Γ (BC.LftVar.toFree? β)) && sharedAdtHead Γ f
  | _ => false

theorem sharedAdtHead_back
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v w : BC.Ty}
    (h : BC.SharedSubtype D Δ Γ v w) :
    sharedAdtHead Γ w = true → sharedAdtHead Γ v = true := by
  classical
  apply BC.SharedSubtype.recShared (t := h)
    (motive_1 := fun Γ _ v w _ => sharedAdtHead Γ w = true → sharedAdtHead Γ v = true)
    (motive_2 := fun _ _ _ _ _ => True)
  case sharedResLoan =>
      intro Γ _ v w α α' β β' p p' c c' f f' hs ht ha hb hp hc hf ihc ihf hhead
      subst hs; subst ht
      have hh : BC.LftDead Γ β' ∧ sharedAdtHead Γ f' = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq,
          BC.LftVar.toFree?_monadLift] using hhead
      have hd := BC.LftDead.leDead hh.1 hb
      simp only [sharedAdtHead, BC.LftVar.toFree?_monadLift, decide_eq_true hd, Bool.true_and, ihf hh.2]
  case sharedResLoanActivate | resLoanDeadRight | resLoanActivate =>
      intros; subst_vars; assumption
  case resBorrow | resBorrowActivate | resBorrowRight =>
      intros; subst_vars
      rename_i hh
      simp only [sharedAdtHead, Bool.false_eq_true] at hh
  case refl => intro Γ _ v w he hh; simpa only [he] using hh
  case transRule => intro Γ _ v u w h₀ h₁ ih₀ ih₁ hh; exact ih₀ (ih₁ hh)
  case mutBorrow =>
      intro Γ _ v w α β p p' a b he₀ he₁ hl hp hs ihp ih hh
      simp only [he₁, sharedAdtHead, Bool.false_eq_true] at hh
  case shrBorrow =>
      intro Γ _ v w α β a b he₀ he₁ hl hs ih hh
      simp only [he₁, sharedAdtHead, Bool.false_eq_true] at hh
  case box =>
      intro Γ _ v w a b he₀ he₁ hs ih hh
      simp only [he₁, sharedAdtHead, Bool.false_eq_true] at hh
  case tuple =>
      intro Γ _ v w as bs he₀ he₁ hn hs ih hh
      simp only [he₁, sharedAdtHead, Bool.false_eq_true] at hh
  case sharedBot =>
      intro Γ _ v w a b he₀ he₁ hs hh
      simp only [he₁, sharedAdtHead, Bool.false_eq_true] at hh
  case mutBorrowDeadRight | shrBorrowDeadRight | sharedMutBorrowDeadRight
      | sharedShrBorrowDeadRight =>
      intros
      subst_vars
      rename_i hh
      simp only [sharedAdtHead, Bool.false_eq_true] at hh
  case mutLoan =>
      intro Γ _ v w α β a b he₀ he₁ hl hs ih hh
      subst he₀; subst he₁
      have ht : BC.LftDead Γ β ∧ sharedAdtHead Γ b = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq,
          BC.LftVar.toFree?_monadLift] using hh
      have hd := BC.LftDead.leDead ht.1 hl
      simp only [sharedAdtHead, BC.LftVar.toFree?_monadLift, decide_eq_true hd, Bool.true_and, ih ht.2]
  case shrLoan =>
      intro Γ _ v w α β a b he₀ he₁ _ hs ih hh
      subst he₀; subst he₁
      exact ih hh
  case mutLoanDeadLeft =>
      intro Γ _ v w α a b he₀ he₁ hd hs ih hh
      subst he₀; subst he₁
      simp only [sharedAdtHead, BC.LftVar.toFree?_monadLift, decide_eq_true hd, Bool.true_and, ih hh]
  case sharedShrLoanLeft =>
      intro Γ _ v w α a b he₀ he₁ hs ih hh
      subst he₀; subst he₁
      exact ih hh
  case sharedMutLoanRight =>
      intro Γ _ v w α a b he₀ he₁ hs ih hh
      subst he₀; subst he₁
      have ht : BC.LftDead Γ α ∧ sharedAdtHead Γ b = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq,
          BC.LftVar.toFree?_monadLift] using hh
      have he := BC.LftCtx.kill_eq_of_dead ht.1
      have hb := ih (by simpa only [he] using ht.2)
      simpa only [he] using hb
  case shrLoanRight =>
      intro Γ _ v w α a b he₀ he₁ hs ih hh
      subst he₀; subst he₁
      exact ih hh
  case adt =>
      intro Γ _ v w U Ud as bs ts us he₀ he₁ hd hnα hl hnτ ht ih hh
      simp only [he₀, sharedAdtHead]
  case cons =>
      intro Γ _ v w U n ts us as bs he₀ he₁ hnτ ht hn hs ih hh
      simp only [he₀, sharedAdtHead]
  case consAdt =>
      intro Γ _ v w U Ud n bs ts us as fs he₀ he₁ hd hnα hnτ ht hn hf hlen hs ih _ hex hh
      simp only [he₀, sharedAdtHead]
  case adtStruct =>
      intro Γ _ v w U Ud as ts us bs fs he₀ he₁ hd hnα hone hnτ ht hf hlen hs ih _ hex hh
      simp only [he₀, sharedAdtHead]
  case variants | consVariants | variantsCons | variantsAdt =>
      intros
      subst_vars
      simp only [sharedAdtHead]
  case literalValue =>
      intros
      subst_vars
      rename_i hh
      simp only [BC.Literal.Val.toType, sharedAdtHead, Bool.false_eq_true] at hh
  case symbolicElim | symbolicSubtype | ifThenElse =>
      intros
      subst_vars
      rename_i hh
      simp only [sharedAdtHead, Bool.false_eq_true] at hh
  case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₂
      obtain ⟨_, _, _, rfl⟩ := BC.Ty.eq_fnPtr_of_mapOptLifetimes hv₂
      intros
      rename_i hh
      simp only [sharedAdtHead, Bool.false_eq_true] at hh
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case shrLoanSubsumed =>
      intro Γ _ v w α _ a b he₀ he₁ hs _ _ ih hh
      subst he₀; subst he₁
      exact ih hh
  case shrLoanDeadLeft =>
      intro Γ _ v w α a b he₀ he₁ _ hs ih hh
      subst he₀; subst he₁
      exact ih hh
  case mutLoanRight =>
      intro Γ _ v w α a b he₀ he₁ hs ih hh
      subst he₀; subst he₁
      have ht : BC.LftDead Γ α ∧ sharedAdtHead Γ b = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq,
          BC.LftVar.toFree?_monadLift] using hh
      have he := BC.LftCtx.kill_eq_of_dead ht.1
      have hb := ih (by simpa only [he] using ht.2)
      simpa only [he] using hb
  case mutLoanRightForget =>
      intro Γ _ v w α a b he₀ he₁ hs _ ih hh
      subst he₀; subst he₁
      have ht : BC.LftDead Γ α ∧ sharedAdtHead Γ b = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq,
          BC.LftVar.toFree?_monadLift] using hh
      have he := BC.LftCtx.kill_eq_of_dead ht.1
      have hb := ih (by simpa only [he] using ht.2)
      simpa only [he] using hb
  case bot =>
      intro Γ _ v w a b he₀ he₁ _ hs hh
      simp only [he₁, sharedAdtHead, Bool.false_eq_true] at hh
  case resLoan =>
      intro Γ _ v w α α' β β' p p' c c' f f' hs ht ha hb hp hc hf ihc _ ihf hhead
      subst hs; subst ht
      have hh : BC.LftDead Γ β' ∧ sharedAdtHead Γ f' = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq,
          BC.LftVar.toFree?_monadLift] using hhead
      have hd := BC.LftDead.leDead hh.1 hb
      simp only [sharedAdtHead, BC.LftVar.toFree?_monadLift, decide_eq_true hd, Bool.true_and, ihf hh.2]
theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_adt_dead
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option BC.Lifetime} {v : BC.Ty} {T : String}
    {αs : List (Option BC.LftVar)} {τs : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α v) (.adt T αs τs)) :
    BC.LftDead Γ α := by
  have hh := sharedAdtHead_back h (by simp only [sharedAdtHead])
  have ht : BC.LftDead Γ α ∧ sharedAdtHead Γ v = true := by
    simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq, BC.LftVar.toFree?_monadLift]
      using hh
  exact ht.1

theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_cons_dead
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option BC.Lifetime} {v : BC.Ty} {T : String} {n : Nat}
    {τs fields : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α v) (.cons T n τs fields)) :
    BC.LftDead Γ α := by
  have hh := sharedAdtHead_back h (by simp only [sharedAdtHead])
  have ht : BC.LftDead Γ α ∧ sharedAdtHead Γ v = true := by
    simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq, BC.LftVar.toFree?_monadLift]
      using hh
  exact ht.1

theorem _root_.BorrowCheck.BC.SharedSubtype.not_bot_adt
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v : BC.Ty}
    {T : String} {αs : List (Option BC.LftVar)} {τs : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.bot v) (.adt T αs τs)) : False := by
  have hh := sharedAdtHead_back h (by simp only [sharedAdtHead])
  simp only [sharedAdtHead, Bool.false_eq_true] at hh

theorem _root_.BorrowCheck.BC.SharedSubtype.cons_source_head
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {source : BC.Ty} {T : String} {n : Nat} {τs fields : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ source (.cons T n τs fields))
    (hm : ∀ α v, source ≠ .mutLoan α v)
    (hs : ∀ α v, source ≠ .shrLoan α v) :
    (∃ U αs τs, source = .adt U αs τs) ∨
      (∃ U c τs vs, source = .cons U c τs vs) ∨
      (∃ α p c β f, source = .resLoan α p c β f) ∨
      (∃ U τs V, source = .variants U τs V) := by
  have hh := sharedAdtHead_back h (by simp only [sharedAdtHead])
  cases source with
  | adt U as ts => exact Or.inl ⟨U, as, ts, rfl⟩
  | cons U c ts vs => exact Or.inr (Or.inl ⟨U, c, ts, vs, rfl⟩)
  | resLoan α p c β f => exact Or.inr (Or.inr (Or.inl ⟨α, p, c, β, f, rfl⟩))
  | variants U ts V => exact Or.inr (Or.inr (Or.inr ⟨U, ts, V, rfl⟩))
  | resBorrow => simp only [sharedAdtHead, Bool.false_eq_true] at hh
  | mutLoan α v => exact (hm α v rfl).elim
  | shrLoan α v => exact (hs α v rfl).elim
  | lit | var | tuple | mutBorrow | shrBorrow | box | bot | symbolic | ifThenElse | fnPtr =>
      simp only [sharedAdtHead, Bool.false_eq_true] at hh

/-- The facts of the local well-formedness of a folded ADT value that exclude its constructor
    views: hidden lifetimes or a fold anchor imply existential lifetimes
    (`ζ^? ≠ ∅ ⇒ η⃗ ≠ []` and `|η⃗| = |exists(T_d, n)|`), and the shape `T<…>` of its pinned
    initial header `θ₀`. -/
def Value.FoldedHidden (D : BC.DeclCtx) : Value → Prop
  | .adt T n false αs? _ _ ηs ζ _ => (ζ ≠ none → ηs ≠ []) ∧ (ηs ≠ [] →
      ∃ T_d, D.HasTypeDecl T T_d ∧ n < T_d.constructors.length ∧ T_d.ctorExists n ≠ []) ∧
      ∀ αs θ₀, αs? = some (αs, θ₀) → ∃ αs₀ τs₀, θ₀ = .adt T αs₀ τs₀
  | _ => True

theorem Value.WellFormed.foldedHidden
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {ad : Bool} {v : Value}
    (hw : v.WellFormed D Δ Γ Α ad) : v.FoldedHidden D := by
  cases v with
  | adt T n cons αs τs υs ηs ζ φ =>
      cases cons with
      | true => trivial
      | false =>
          obtain ⟨T_d, hT, -, hα, -, hn, -, hnc, -⟩ := hw
          obtain ⟨hlen, -, hanc⟩ := hnc rfl
          refine ⟨hanc, fun hne => ⟨T_d, hT, hn, fun hex => ?_⟩, fun αs θ₀ he => ?_⟩
          · exact hne (List.length_eq_zero_iff.mp (by rw [hlen, hex]; rfl))
          · obtain ⟨αs₀, τs₀, rfl, -⟩ := (hα αs θ₀ he).2.1
            exact ⟨_, _, rfl⟩
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan
  | shrLoan | resBorrow | cyclicResBorrow | activatedResBorrow | resLoan | cyclicResLoan
  | activatedResLoan | box | bot | fnPtr | ifThenElse | variants => trivial

theorem SharedSubtypeVT.adt_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : Option AdtHeader} {αs' : List (Option Lifetime)}
    {τs τs' : List BC.Ty} {vs : List Value}
    (h : SharedSubtypeVT D Δ Γ (.adt T c cons αs τs vs ηs ζ φ) (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hT : D.HasTypeDecl T T_d) (hηs : ηs = [])
    (hh : (Value.adt T c cons αs τs vs ηs ζ φ).FoldedHidden D) :
    SharedSubtypeVT D Δ Γ (.adt T c cons αs τs vs ηs ζ φ)
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  subst hηs
  cases h with
  | resLoanDeadRight ht => cases ht
  | resBorrowRight ht => cases ht
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv => cases hv
  | adt hv ht hd hlenα hlenτ hcompat hc hηl hf hlen hs =>
      cases hv
      injection ht with _ hα hτ
      rw [BC.LftVar.map_ofOpt_inj] at hα
      subst hα hτ
      have heq := hd.unique hT
      cases heq
      subst hf
      obtain ⟨hlen, hs⟩ := SharedSubtypeVT.adt_fieldsOld rfl hlen hs
      exact .cons rfl rfl hlenτ hcompat hlen (fun i hi => hs i hi (by omega))
  | folded hv hne hs =>
      cases hv
      exact (hne.elim (fun h => h rfl) fun hζ => hh.1 hζ rfl).elim
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow
  | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan
  | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | deadMutBorrowEnter | deadShrBorrowEnter | mutBorrowDeadRight | shrBorrowDeadRight
  | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | symbolicElim | symbolicSubtype
  | ifThenElseTrue | ifThenElseFalse | fnPtr
  | variants | consVariants | variantsAdt | variantsCons => simp_all only [reduceCtorEq]

/-- `SharedSubtypeVT.adt_constructor` for a set of variants: its folded view
    (`SharedSubtype-Variants-Adt`) unfolds to its actual constructor. -/
theorem SharedSubtypeVT.variants_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {αs' : List (Option Lifetime)}
    {τs τs' : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))}
    (h : SharedSubtypeVT D Δ Γ (.variants T c τs vs V) (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hT : D.HasTypeDecl T T_d) :
    SharedSubtypeVT D Δ Γ (.variants T c τs vs V)
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  cases h with
  | resLoanDeadRight ht => cases ht
  | resBorrowRight ht => cases ht
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv => cases hv
  | variantsAdt hv ht hd hlenα hlenτ hcompat hc hex hf hlen hs =>
      cases hv
      injection ht with _ hα hτ
      rw [BC.LftVar.map_ofOpt_inj] at hα
      subst hα hτ
      have heq := hd.unique hT
      cases heq
      subst hf
      obtain ⟨hlen, hs⟩ := SharedSubtypeVT.adt_fieldsOld rfl hlen hs
      exact .variantsCons rfl rfl hlenτ hcompat hlen (fun i hi => hs i hi (by omega))
  | folded hv => cases hv
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow
  | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan
  | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | deadMutBorrowEnter | deadShrBorrowEnter | mutBorrowDeadRight | shrBorrowDeadRight
  | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | symbolicElim | symbolicSubtype
  | ifThenElseTrue | ifThenElseFalse | fnPtr
  | adt | variants | consVariants | variantsCons => simp_all only [reduceCtorEq]

/-- The head of a type, under loans, is a set of variants without any variant. -/
def _root_.BorrowCheck.BC.Ty.EmptyVariantsHead : BC.Ty → Prop
  | .variants _ _ V => ∀ m, BC.Variants.lookup V m = none
  | .mutLoan _ v | .shrLoan _ v => v.EmptyVariantsHead
  | .resLoan _ _ _ _ f => f.EmptyVariantsHead
  | _ => False

/-- `source` has no shared view that is a set of variants without any variant. Proof-only;
    the shared views of environment values have this property
    (`Env.WellFormedAndLive.noEmptyView`). -/
def _root_.BorrowCheck.BC.NoEmptyView (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (source : BC.Ty) : Prop :=
  ∀ (T : String) (τs : List BC.Ty) (V : List (Option (List BC.Ty))),
    (∀ n, BC.Variants.lookup V n = none) →
      ¬ BC.SharedSubtype D Δ Γ source (.variants T τs V)

theorem _root_.BorrowCheck.BC.NoEmptyView.mono {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {source target : BC.Ty} (h : BC.NoEmptyView D Δ Γ source)
    (hs : BC.SharedSubtype D Δ Γ source target) : BC.NoEmptyView D Δ Γ target :=
  fun T τs V hV ht => h T τs V hV (BC.SubtypeM.trans hs ht)

/-- A type whose shared head (`sharedAdtHead`) is an empty set of variants is below that
    empty set. -/
private theorem emptyVariantsHead_shared
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {source : BC.Ty}
    (hw : source.WellFormed D Δ) (hh : sharedAdtHead Γ source = true)
    (he : source.EmptyVariantsHead) :
    ∃ T τs V, (∀ n, BC.Variants.lookup V n = none) ∧
      BC.SharedSubtype D Δ Γ source (.variants T τs V) := by
  have hcl := BC.Ty.WellFormed.closed _ hw
  cases source with
  | variants T τs V => exact ⟨T, τs, V, he, .refl⟩
  | mutLoan α v =>
      obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hcl.1
      have hh' : BC.LftDead Γ α ∧ sharedAdtHead Γ v = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq,
          BC.LftVar.toFree?_monadLift] using hh
      obtain ⟨T, τs, V, hV, hs⟩ := emptyVariantsHead_shared
        (BC.Ty.WellFormed.mutLoan_iff.mp hw).1 hh'.2
        (by simpa only [BC.Ty.EmptyVariantsHead] using he)
      exact ⟨T, τs, V, hV, .mutLoanDeadLeftOld rfl rfl (by decide) hh'.1 hs⟩
  | shrLoan α v =>
      obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hcl.1
      obtain ⟨T, τs, V, hV, hs⟩ := emptyVariantsHead_shared
        (BC.Ty.WellFormed.shrLoan_iff.mp hw).1 hh
        (by simpa only [BC.Ty.EmptyVariantsHead] using he)
      exact ⟨T, τs, V, hV, .sharedShrLoanLeftOld rfl rfl rfl hs⟩
  | resLoan α p current β future =>
      obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hcl.1
      obtain ⟨β, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hcl.2.2.2.1
      have hh' : BC.LftDead Γ β ∧ sharedAdtHead Γ future = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq,
          BC.LftVar.toFree?_monadLift] using hh
      have hr := BC.Ty.WellFormed.resLoan_iff.mp hw
      obtain ⟨T, τs, V, hV, hs⟩ := emptyVariantsHead_shared hr.2.2.2.2.1 hh'.2
        (by simpa only [BC.Ty.EmptyVariantsHead] using he)
      have hactivate :
          BC.SharedSubtype D Δ Γ (.resLoan α p current β future) (.mutLoan β future) :=
        BC.SubtypeM.trans (.resLoan rfl rfl (.deadLe (.emptyDead rfl)) (.refl)
          (.refl) (.refl) (.refl))
          (.sharedResLoanActivate rfl rfl rfl (.emptyDead rfl) hr.1 (hr.1.symm.trans hr.2.1))
      exact ⟨T, τs, V, hV,
        BC.SubtypeM.trans hactivate (.mutLoanDeadLeftOld rfl rfl (by decide) hh'.1 hs)⟩
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | box | bot | symbolic | ifThenElse
  | fnPtr | adt | cons =>
      exact he.elim
termination_by sizeOf source
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

/-- A type without empty shared views does not have an empty set of variants as its shared
    head. -/
theorem _root_.BorrowCheck.BC.NoEmptyView.not_emptyVariantsHead
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {source : BC.Ty}
    (h : BC.NoEmptyView D Δ Γ source) (hw : source.WellFormed D Δ)
    (hh : sharedAdtHead Γ source = true) : ¬ source.EmptyVariantsHead := by
  intro he
  obtain ⟨T, τs, V, hV, hs⟩ := emptyVariantsHead_shared hw hh he
  exact h T τs V hV hs

private def constructorChoice (T : String) (Td : BC.TypeDecl) (c : Nat) : BC.Ty → Prop
  | .adt U _ _ => U = T ∧ Td.constructors.length = 1 ∧ c = 0 ∧ Td.ctorExists 0 = []
  | .cons U n _ _ => U = T ∧ n = c
  | .variants U _ V => U = T ∧ ∀ m, m ≠ c → BC.Variants.lookup V m = none
  | .mutLoan _ v | .shrLoan _ v => constructorChoice T Td c v
  | .resLoan _ _ _ _ f => constructorChoice T Td c f
  | _ => False

/-- The constructor choice is reflected backwards along shared subtyping,
    independently of the lifetimes involved. -/
private theorem constructorChoice_back
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v w : BC.Ty}
    (h : BC.SharedSubtype D Δ Γ v w) :
    ∀ (T : String) (Td : BC.TypeDecl) (c : Nat), D.HasTypeDecl T Td →
      constructorChoice T Td c w → constructorChoice T Td c v := by
  apply BC.SharedSubtype.recShared (t := h)
    (motive_1 := fun _ _ v w _ => ∀ (T : String) (Td : BC.TypeDecl) (c : Nat),
      D.HasTypeDecl T Td → constructorChoice T Td c w → constructorChoice T Td c v)
    (motive_2 := fun _ _ _ _ _ => True)
  case refl =>
      intro Γ _ v w he T Td c hT hc
      simpa only [he] using hc
  case transRule =>
      intro Γ _ v u w h₀ h₁ ih₀ ih₁ T Td c hT hc
      exact ih₀ T Td c hT (ih₁ T Td c hT hc)
  case sharedResLoan =>
      intro Γ _ v w α α' β β' p p' c c' f f' hs ht ha hb hp hc hf ihc ihf T Td k hT hk
      subst hs; subst ht
      simp only [constructorChoice] at hk ⊢
      exact ihf T Td k hT hk
  case sharedResLoanActivate | resLoanDeadRight | resLoanActivate =>
      intros
      subst_vars
      rename_i hc
      simpa only [constructorChoice] using hc
  case mutBorrowDeadRight | shrBorrowDeadRight | sharedMutBorrowDeadRight
      | sharedShrBorrowDeadRight =>
      intros
      subst_vars
      rename_i hc
      simp only [constructorChoice] at hc
  case mutLoanDeadLeft | sharedShrLoanLeft | shrLoanSubsumed | shrLoanDeadLeft =>
      intros
      subst_vars
      rename_i ih T Td c hT hc
      simp only [constructorChoice] at hc ⊢
      exact ih T Td c hT hc
  case mutLoan | shrLoan =>
      intros
      subst_vars
      rename_i ih T Td c hT hc
      simp only [constructorChoice] at hc ⊢
      exact ih T Td c hT hc
  case sharedMutLoanRight | shrLoanRight | mutLoanRight | mutLoanRightForget =>
      intros
      subst_vars
      rename_i ih T Td c hT hc
      simp only [constructorChoice] at hc ⊢
      exact ih T Td c hT hc
  case adt =>
      intro Γ _ v w U Ud as bs ts us he₀ he₁ hd hnα hl hnτ ht ih T Td c hT hc
      subst he₀; subst he₁
      exact hc
  case cons =>
      intro Γ _ v w U n ts us as bs he₀ he₁ hnτ ht hn hs ih T Td c hT hc
      subst he₀; subst he₁
      exact hc
  case consAdt =>
      intro Γ _ v w U Ud n bs ts us as fs he₀ he₁ hd hnα hnτ ht hn hf hlen hs ih _ hex T Td c hT hc
      subst he₀; subst he₁
      obtain ⟨rfl, hone, rfl, -⟩ := hc
      cases hd.unique hT
      exact ⟨rfl, by omega⟩
  case adtStruct =>
      intro Γ _ v w U Ud as ts us bs fs he₀ he₁ hd hnα hone hnτ ht hf hlen hs ih _ hex T Td c hT hc
      subst he₀; subst he₁
      obtain ⟨rfl, rfl⟩ := hc
      cases hd.unique hT
      exact ⟨rfl, hone, rfl, hex⟩
  case variants =>
      intro Γ _ v w U Ud τs τs' V V' σ he₀ he₁ hd hlenτ hτlen hargs hlenV hlenV' hcont hlens hpt
        hσ hnlen hncomp ih T Td c hT hc
      subst he₀; subst he₁
      obtain ⟨rfl, hnone⟩ := hc
      refine ⟨rfl, fun m hm => ?_⟩
      exact Classical.byContradiction fun h => hcont m h (hnone m hm)
  case consVariants =>
      intro Γ _ v w U Ud n τs υs V he₀ he₁ hd hlenV hlk hnone T Td c hT hc
      subst he₀; subst he₁
      obtain ⟨rfl, hnone'⟩ := hc
      refine ⟨rfl, Classical.byContradiction fun hn => ?_⟩
      rw [hnone' n hn] at hlk
      cases hlk
  case variantsCons =>
      intro Γ _ v w U Ud n τs τs' υs υs' V he₀ he₁ hd hlenV hlenτ hargs hlk hnone hlenυ hs ih
        T Td c hT hc
      subst he₀; subst he₁
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨rfl, hnone⟩
  case variantsAdt =>
      intro Γ _ v w U Ud αs' τs τs' V σ he₀ he₁ hd hlenα hlenτ hτlen hargs hlenV hexv hσ hlens hs ih
        T Td c hT hc
      subst he₀; subst he₁
      obtain ⟨rfl, hone, rfl, -⟩ := hc
      cases hd.unique hT
      refine ⟨rfl, fun m hm => ?_⟩
      have hm' : V.length ≤ m := by omega
      simp only [BC.Variants.lookup, List.getElem?_eq_none hm', Option.join_none]
  case resBorrow | resBorrowActivate | resBorrowRight | mutBorrow | shrBorrow | box | tuple | sharedBot | symbolicElim | symbolicSubtype | ifThenElse | bot =>
      intros
      subst_vars
      rename_i hc
      simp only [constructorChoice] at hc
  case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₂
      obtain ⟨_, _, _, rfl⟩ := BC.Ty.eq_fnPtr_of_mapOptLifetimes hv₂
      intros
      rename_i hc
      simp only [constructorChoice] at hc
  case literalValue =>
      intros
      subst_vars
      rename_i hc
      simp only [BC.Literal.Val.toType, constructorChoice] at hc
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case resLoan =>
      intro Γ _ v w α α' β β' p p' c c' f f' hs ht ha hb hp hc hf ihc _ ihf T Td k hT hk
      subst hs; subst ht
      simp only [constructorChoice] at hk ⊢
      exact ihf T Td k hT hk
private theorem constructorChoice_of_shared
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {source : BC.Ty} {T : String} {Td : BC.TypeDecl} {c : Nat}
    {args fields : List BC.Ty} (hT : D.HasTypeDecl T Td)
    (h : BC.SharedSubtype D Δ Γ source (.cons T c args fields)) :
    constructorChoice T Td c source :=
  constructorChoice_back h T Td c hT ⟨rfl, rfl⟩

/-- A folded value with hidden lifetimes or a fold anchor has no constructor view:
    `Subtype-Adt-Struct` excludes existential lifetimes. -/
theorem Value.FoldedHidden.not_cons
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T U : String} {n c : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs σs fs : List BC.Ty} {υs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool}
    (h : (Value.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ).FoldedHidden D)
    (hne : ηs ≠ [] ∨ ζ ≠ none)
    (hs : BC.SharedSubtype D Δ Γ θ₀ (.cons U c σs fs)) :
    False := by
  obtain ⟨αs₀, τs₀, rfl⟩ := h.2.2 αs θ₀ rfl
  obtain ⟨T_d, hT, hn, hex⟩ := h.2.1 (hne.elim id h.1)
  have hshape := hs.toShape
  simp only [BC.Ty.shape] at hshape
  injection hshape with hU
  subst hU
  obtain ⟨-, hone, -, hex0⟩ := constructorChoice_of_shared hT hs
  have hn0 : n = 0 := by omega
  subst hn0
  exact hex hex0

private theorem cons_wrap_fields
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {c : Nat} {args fields : List BC.Ty}
    (wrap : BC.Ty → BC.Ty)
    (hwrap : ∀ v, BC.SharedSubtype D Δ Γ v (wrap v)) :
    BC.SharedSubtype D Δ Γ (.cons T c args fields) (.cons T c args (fields.map wrap)) := by
  refine .cons rfl rfl rfl (fun _ _ => .refl) (by simp) ?_
  intro i hi
  simpa only [List.getElem_map] using hwrap fields[i]

private theorem constructorChoice_source
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {source : BC.Ty} {T : String} {Td : BC.TypeDecl} {c : Nat}
    (hT : D.HasTypeDecl T Td) (hw : source.WellFormed D Δ)
    (hc : constructorChoice T Td c source) (hh : sharedAdtHead Γ source = true)
    (hne : ¬ source.EmptyVariantsHead) :
    ∃ args fields, constructorFields T Td c source = some (some fields) ∧
      BC.SharedSubtype D Δ Γ source (.cons T c args fields) ∧
      ∀ τ ∈ args, τ.WellFormed D Δ := by
  have hcl := BC.Ty.WellFormed.closed _ hw
  classical
  cases source with
  | adt U as ts =>
      obtain ⟨rfl, hone, rfl, hex⟩ := hc
      obtain ⟨as, rfl⟩ := BC.LftVar.exists_map_ofOpt_of_closed hcl.1
      obtain ⟨⟨Td', hd, hα, hτarity⟩, hts, _⟩ := BC.Ty.WellFormed.adt_iff.mp hw
      cases hd.unique hT
      exact ⟨ts, Td.fieldTypes 0 as ts,
        by simp only [constructorFields, ↓reduceIte, hex, map_toFree?_map_ofOpt],
        .adtStructOld rfl rfl hT (by simpa only [List.length_map] using hα.symm) hone
          rfl
          (fun _ _ => .refl) rfl rfl (fun _ _ => .refl) hτarity.symm hex, hts⟩
  | cons U n ts vs =>
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨ts, vs, by simp only [constructorFields, ↓reduceIte], .refl,
        (BC.Ty.WellFormed.cons_iff.mp hw).1⟩
  | mutLoan α v =>
      obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hcl.1
      have hh' : BC.LftDead Γ α ∧ sharedAdtHead Γ v = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq,
          BC.LftVar.toFree?_monadLift] using hh
      obtain ⟨args, fields, ho, hs, hargs⟩ :=
        constructorChoice_source hT (BC.Ty.WellFormed.mutLoan_iff.mp hw).1 hc hh'.2
          (by simpa only [BC.Ty.EmptyVariantsHead] using hne)
      refine ⟨args, fields.map (BC.Ty.mutLoan α), ?_, ?_, hargs⟩
      · simp only [constructorFields, ho, Option.map_some]
      · exact BC.SubtypeM.trans (.mutLoanDeadLeftOld rfl rfl (by decide) hh'.1 hs)
          (cons_wrap_fields _ (fun _ => .sharedMutLoanRightOld rfl rfl rfl (.refl)))
  | shrLoan α v =>
      obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hcl.1
      obtain ⟨args, fields, ho, hs, hargs⟩ :=
        constructorChoice_source hT (BC.Ty.WellFormed.shrLoan_iff.mp hw).1 hc hh
          (by simpa only [BC.Ty.EmptyVariantsHead] using hne)
      refine ⟨args, fields.map (BC.Ty.shrLoan α), ?_, ?_, hargs⟩
      · simp only [constructorFields, ho, Option.map_some]
      · exact BC.SubtypeM.trans (.sharedShrLoanLeftOld rfl rfl rfl hs)
          (cons_wrap_fields _ (fun _ => .shrLoanRightOld rfl rfl (.refl)))
  | resLoan α p current β future =>
      obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hcl.1
      obtain ⟨β, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hcl.2.2.2.1
      have hh' : BC.LftDead Γ β ∧ sharedAdtHead Γ future = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq,
          BC.LftVar.toFree?_monadLift] using hh
      have hr := BC.Ty.WellFormed.resLoan_iff.mp hw
      obtain ⟨args, fields, ho, hs, hargs⟩ :=
        constructorChoice_source hT hr.2.2.2.2.1 hc hh'.2
          (by simpa only [BC.Ty.EmptyVariantsHead] using hne)
      have hactivate : BC.SharedSubtype D Δ Γ (.resLoan α p current β future) (.mutLoan β future) :=
        BC.SubtypeM.trans (.resLoan rfl rfl (.deadLe (.emptyDead rfl)) (.refl)
          (.refl) (.refl) (.refl))
          (.sharedResLoanActivate rfl rfl rfl (.emptyDead rfl) hr.1 (hr.1.symm.trans hr.2.1))
      refine ⟨args, fields.map (BC.Ty.mutLoan β), ?_, ?_, hargs⟩
      · simp only [constructorFields, ho, Option.map_some]
      · exact BC.SubtypeM.trans hactivate
          (BC.SubtypeM.trans (.mutLoanDeadLeftOld rfl rfl (by decide) hh'.1 hs)
            (cons_wrap_fields _ (fun _ => .sharedMutLoanRightOld rfl rfl rfl (.refl))))
  | variants U ts V =>
      obtain ⟨rfl, hnone⟩ := hc
      cases hfs : BC.Variants.lookup V c with
      | none =>
          refine (hne ?_).elim
          intro m
          by_cases hm : m = c
          · subst hm
            exact hfs
          · exact hnone m hm
      | some fs =>
          obtain ⟨-, ⟨Td', hd, -, hlenV, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hw.toL
          cases hd.unique hT
          exact ⟨ts, fs, by simp only [constructorFields, ↓reduceIte, hfs, Option.map_some],
            .variantsCons rfl rfl hT hlenV.symm rfl (fun _ _ => .refl) hfs hnone rfl
              (fun _ _ => .refl),
            (BC.Ty.WellFormed.variants_inv hw).1⟩
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | box | bot | symbolic | ifThenElse
  | fnPtr =>
      exact hc.elim
termination_by sizeOf source
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

/-- Select the observed constructor at the other comparison's own header.
    The killed context is used only to recover the context-free constructor
    choice; all field comparisons and reconstruction use the original context. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.select_constructor
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {source : BC.Ty}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option BC.Lifetime)} {τs υs fields : List BC.Ty}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists c = [])
    (hwF : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ)
    (hold : BC.SharedSubtype D Δ Γ source (.adt T (αs.map BC.LftVar.ofOpt) τs))
    (hnew : BC.SharedSubtype D Δ Γ source (.cons T c υs fields))
    (hsourceF : source.WellFormed D Δ) (hinh : BC.NoEmptyView D Δ Γ source) :
    BC.SharedSubtype D Δ Γ source (.cons T c τs (T_d.fieldTypes c αs τs)) := by
  have hne := hinh.not_emptyVariantsHead hsourceF (sharedAdtHead_back hnew rfl)
  have hw := hwF.toL
  have hcl := BC.Ty.WellFormed.closed _ hwF
  have hsource := hsourceF.toL
  have hscl := BC.Ty.WellFormed.closed _ hsourceF
  have htarget := (hnew.wellFormedL_iff hD).mp hsource
  obtain ⟨_, ⟨Td, hd, _, hc, _⟩, _⟩ := BC.Ty.WellFormedL.cons_iff.mp htarget
  cases hd.unique hT
  obtain ⟨args, fs, ho, hs, -⟩ := constructorChoice_source hT hsourceF
    (constructorChoice_of_shared hT hnew) (sharedAdtHead_back hnew rfl) hne
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields hold T T_d c hD hT hc hsourceF
    (constructorFieldsSource_of_fields ho) (some fs) ho
  have hy' : ys = some (T_d.fieldTypes c αs τs) := by
    simpa only [constructorFields, ↓reduceIte, hex, Option.some.injEq, map_toFree?_map_ofOpt]
      using hy.symm
  obtain ⟨xs, hx, hfs⟩ := hfields _ hy'
  cases Option.some.inj hx
  have hws := (hs.wellFormedL_iff hD).mp hsource
  have hwcl := (hs.closed_iff hD).mp hscl
  have hshape : args.map BC.Ty.shape = τs.map BC.Ty.shape := by
    simpa only [BC.Ty.shape, BC.Shape.adt.injEq, true_and] using
      hs.toShape.symm.trans hold.toShape
  have hargs := compatArgs_of_shapes (BC.Ty.WellFormedL.cons_iff.mp hws).1
    (BC.Ty.WellFormedL.adt_iff.mp hw).2 (args_closed hwcl.1) (args_closed hcl.2) hshape
  exact BC.SubtypeM.trans hs (.cons rfl rfl hargs.length_eq
    (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
    hfs.length_eq (fun i hi => hfs.get hi (by simpa only [hfs.length_eq] using hi)))

/-- `SharedSubtype.select_constructor` for a set of variants: the constructor observed by the
    other comparison is present in the set, and the source is below its variant. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.select_constructor_variants
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {source : BC.Ty}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {τs υs fields : List BC.Ty} {V : List (Option (List BC.Ty))}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hwF : (BC.Ty.variants T τs V).WellFormed D Δ)
    (hold : BC.SharedSubtype D Δ Γ source (.variants T τs V))
    (hnew : BC.SharedSubtype D Δ Γ source (.cons T c υs fields))
    (hsourceF : source.WellFormed D Δ) (hinh : BC.NoEmptyView D Δ Γ source) :
    ∃ σs, BC.Variants.lookup V c = some σs ∧
      BC.SharedSubtype D Δ Γ source (.cons T c τs σs) := by
  have hne := hinh.not_emptyVariantsHead hsourceF (sharedAdtHead_back hnew rfl)
  have hw := hwF.toL
  have hcl := BC.Ty.WellFormed.closed _ hwF
  have hsource := hsourceF.toL
  have hscl := BC.Ty.WellFormed.closed _ hsourceF
  have htarget := (hnew.wellFormedL_iff hD).mp hsource
  obtain ⟨_, ⟨Td, hd, _, hc, _⟩, _⟩ := BC.Ty.WellFormedL.cons_iff.mp htarget
  cases hd.unique hT
  obtain ⟨args, fs, ho, hs, -⟩ := constructorChoice_source hT hsourceF
    (constructorChoice_of_shared hT hnew) (sharedAdtHead_back hnew rfl) hne
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields hold T T_d c hD hT hc hsourceF
    (constructorFieldsSource_of_fields ho) (some fs) ho
  cases hlk : BC.Variants.lookup V c with
  | none =>
      simp only [constructorFields, ↓reduceIte, hlk, Option.map_none, reduceCtorEq] at hy
  | some σs =>
      have hy' : ys = some σs := by
        simpa only [constructorFields, ↓reduceIte, hlk, Option.map_some, Option.some.injEq]
          using hy.symm
      obtain ⟨xs, hx, hfs⟩ := hfields _ hy'
      cases Option.some.inj hx
      have hws := (hs.wellFormedL_iff hD).mp hsource
      have hwcl := (hs.closed_iff hD).mp hscl
      have hshape : args.map BC.Ty.shape = τs.map BC.Ty.shape := by
        simpa only [BC.Ty.shape, BC.Shape.adt.injEq, true_and] using
          hs.toShape.symm.trans hold.toShape
      have hargs := compatArgs_of_shapes (BC.Ty.WellFormedL.cons_iff.mp hws).1
        (BC.Ty.WellFormedL.variants_iff.mp hw).1 (args_closed hwcl.1) (args_closed hcl.1) hshape
      exact ⟨σs, rfl, BC.SubtypeM.trans hs (.cons rfl rfl hargs.length_eq
        (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
        hfs.length_eq (fun i hi => hfs.get hi (by simpa only [hfs.length_eq] using hi)))⟩

private theorem constructorFields_cons_compare
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {source : BC.Ty} {T : String} {Td : BC.TypeDecl} {c : Nat}
    {args fields sourceFields : List BC.Ty}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T Td) (hc : c < Td.constructors.length)
    (hwF : source.WellFormed D Δ)
    (ho : constructorFields T Td c source = some (some sourceFields))
    (h : BC.SharedSubtype D Δ Γ source (.cons T c args fields)) :
    List.Forall₂ (BC.SharedSubtype D Δ Γ) sourceFields fields := by
  have hw := hwF.toL
  have hcl := BC.Ty.WellFormed.closed _ hwF
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields h T Td c hD hT hc hwF
    (constructorFieldsSource_of_fields ho) (some sourceFields) ho
  have hy' : ys = some fields := by
    simpa only [constructorFields, ↓reduceIte, Option.some.injEq] using hy.symm
  obtain ⟨xs, hx, hs⟩ := hfields _ hy'
  cases Option.some.inj hx
  exact hs

/-- A selected constructor observation comes from the reservation's future
    in the original context, without assuming its reservation observer dead. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.resLoan_cons_future
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α β : Option BC.LftVar} {p current future : BC.Ty}
    {T : String} {c : Nat} {args fields : List BC.Ty}
    (hD : D.WellFormed) (hwF : (BC.Ty.resLoan α p current β future).WellFormed D Δ)
    (h : BC.SharedSubtype D Δ Γ (.resLoan α p current β future) (.cons T c args fields))
    (hinh : BC.NoEmptyView D Δ Γ (.resLoan α p current β future)) :
    BC.SharedSubtype D Δ Γ future (.cons T c args fields) := by
  have hw := hwF.toL
  have hcl := BC.Ty.WellFormed.closed _ hwF
  obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hcl.1
  obtain ⟨β, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hcl.2.2.2.1
  have hwt := (h.wellFormedL_iff hD).mp hw
  have hclt := (h.closed_iff hD).mp hcl
  obtain ⟨_, ⟨Td, hT, _, hc, _⟩, _⟩ := BC.Ty.WellFormedL.cons_iff.mp hwt
  have hr := BC.Ty.WellFormedL.resLoan_iff.mp hw
  have hh : BC.LftDead Γ β ∧ sharedAdtHead Γ future = true := by
    simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq,
      BC.LftVar.toFree?_monadLift] using sharedAdtHead_back h rfl
  have hchoice := constructorChoice_of_shared hT h
  have hrF := BC.Ty.WellFormed.resLoan_iff.mp hwF
  have hforward : BC.SharedSubtype D Δ Γ (.resLoan α p current β future) future :=
    BC.SubtypeM.trans
      (.resLoan rfl rfl (.deadLe (.emptyDead rfl)) (.refl) (.refl) (.refl) (.refl))
      (BC.SubtypeM.trans
        (.sharedResLoanActivate rfl rfl rfl (.emptyDead rfl) hr.1 (hr.1.symm.trans hr.2.1))
        (.mutLoanDeadLeftOld rfl rfl (by decide) hh.1 (.refl)))
  have hne := (hinh.mono hforward).not_emptyVariantsHead hrF.2.2.2.2.1 hh.2
  obtain ⟨sourceArgs, fs, ho, hs, -⟩ :=
    constructorChoice_source (source := future) hT hrF.2.2.2.2.1 hchoice hh.2 hne
  have ho' : constructorFields T Td c (.resLoan ↑α p current ↑β future) =
      some (some (fs.map (BC.Ty.mutLoan ↑β))) := by
    simp only [constructorFields, ho, Option.map_some]
  have hfields := constructorFields_cons_compare hD hT hc hwF ho' h
  have hws := (hs.wellFormedL_iff hD).mp hr.2.2.2.2
  have hwcl := (hs.closed_iff hD).mp hcl.2.2.2.2
  have hshape : sourceArgs.map BC.Ty.shape = args.map BC.Ty.shape := by
    simpa only [BC.Ty.shape, BC.Shape.adt.injEq, true_and] using
      hs.toShape.symm.trans (hforward.toShape.symm.trans h.toShape)
  have hargs := compatArgs_of_shapes (BC.Ty.WellFormedL.cons_iff.mp hws).1
    (BC.Ty.WellFormedL.cons_iff.mp hwt).1 (args_closed hwcl.1) (args_closed hclt.1) hshape
  have hlen : fs.length = fields.length := by simpa using hfields.length_eq
  refine BC.SubtypeM.trans hs (.cons rfl rfl hargs.length_eq
    (fun i hi => hargs.get hi (by simpa only [hargs.length_eq] using hi))
    hlen ?_)
  intro i hi
  have hfield := hfields.get (i := i) (by simpa using hi) (by omega)
  simp only [List.get_eq_getElem, List.getElem_map] at hfield
  exact BC.SubtypeM.trans (.sharedMutLoanRightOld rfl rfl rfl (.refl)) hfield

/-- Both constructor views compare the same actual source fields, including
    the loan wrappers contributed by a reserved source. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.cons_source_fields
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {source : BC.Ty}
    {T : String} {c : Nat} {args args' initialFields targetFields : List BC.Ty}
    (hD : D.WellFormed) (hwF : source.WellFormed D Δ)
    (hold : BC.SharedSubtype D Δ Γ source (.cons T c args initialFields))
    (hnew : BC.SharedSubtype D Δ Γ source (.cons T c args' targetFields))
    (hinh : BC.NoEmptyView D Δ Γ source) :
    ∃ sourceFields,
      List.Forall₂ (BC.SharedSubtype D Δ Γ) sourceFields initialFields ∧
      List.Forall₂ (BC.SharedSubtype D Δ Γ) sourceFields targetFields ∧
      ∀ newFields, List.Forall₂ (BC.SharedSubtype D Δ Γ) sourceFields newFields →
        BC.SharedSubtype D Δ Γ source (.cons T c args newFields) := by
  have hne := hinh.not_emptyVariantsHead hwF (sharedAdtHead_back hold rfl)
  have hw := hwF.toL
  have hcl := BC.Ty.WellFormed.closed _ hwF
  have hwi := (hold.wellFormedL_iff hD).mp hw
  obtain ⟨_, ⟨Td, hT, _, hc, _⟩, _⟩ := BC.Ty.WellFormedL.cons_iff.mp hwi
  obtain ⟨sourceArgs, fs, ho, hs, -⟩ := constructorChoice_source hT hwF
    (constructorChoice_of_shared hT hold) (sharedAdtHead_back hold rfl) hne
  have hws := (hs.wellFormedL_iff hD).mp hw
  have hwcl := (hs.closed_iff hD).mp hcl
  have hicl := (hold.closed_iff hD).mp hcl
  have hshape : sourceArgs.map BC.Ty.shape = args.map BC.Ty.shape := by
    simpa only [BC.Ty.shape, BC.Shape.adt.injEq, true_and] using
      hs.toShape.symm.trans hold.toShape
  have hargs := compatArgs_of_shapes (BC.Ty.WellFormedL.cons_iff.mp hws).1
    (BC.Ty.WellFormedL.cons_iff.mp hwi).1 (args_closed hwcl.1) (args_closed hicl.1) hshape
  refine ⟨fs, constructorFields_cons_compare hD hT hc hwF ho hold,
    constructorFields_cons_compare hD hT hc hwF ho hnew, ?_⟩
  intro newFields hfields
  exact BC.SubtypeM.trans hs (.cons rfl rfl hargs.length_eq
    (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
    hfields.length_eq (fun i hi => hfields.get hi (by simpa only [hfields.length_eq] using hi)))

end BorrowCheck.LLBCA

end
