module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorViewFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers

@[expose] public section

namespace BorrowCheck.LLBCA

/- A proof-only partial observation. Outer None rejects a different constructor
   of the selected ADT; inner None records a non-ADT head. Loan wrappers are
   retained on each observed field, so their subtyping rules remain explicit. -/
private def constructorFields (T : String) (T_d : BC.TypeDecl) (c : Nat) :
    BC.Value → Option (Option (List BC.Value))
  | .adt U αs τs => if U = T then some (some (T_d.fieldTypes c αs τs)) else some none
  | .cons U n _ fields =>
      if U = T then if n = c then some (some fields) else none else some none
  | .mutLoan α v =>
      (constructorFields T T_d c v).map (fun fs => fs.map (List.map (BC.Value.mutLoan α)))
  | .shrLoan α v =>
      (constructorFields T T_d c v).map (fun fs => fs.map (List.map (BC.Value.shrLoan α)))
  | .resLoan _ _ _ β f =>
      (constructorFields T T_d c f).map (fun fs => fs.map (List.map (BC.Value.mutLoan β)))
  | _ => some none

private abbrev FieldsBelow (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (xs ys : Option (List BC.Value)) : Prop :=
  ∀ bs, ys = some bs → ∃ as, xs = some as ∧ List.Forall₂ (BC.SharedSubtype D Δ Γ) as bs

private theorem sharedList_refl {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (xs : List BC.Value) : List.Forall₂ (BC.SharedSubtype D Δ Γ) xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (.refl rfl) ih

private theorem sharedList_trans {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {xs ys zs : List BC.Value}
    (h : List.Forall₂ (BC.SharedSubtype D Δ Γ) xs ys)
    (h' : List.Forall₂ (BC.SharedSubtype D Δ Γ) ys zs) :
    List.Forall₂ (BC.SharedSubtype D Δ Γ) xs zs := by
  induction h generalizing zs with
  | nil => cases h'; exact .nil
  | cons h hs ih =>
      cases h' with
      | cons h' hs' => exact .cons (.transRule h h') (ih hs')

private theorem sharedList_map {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx}
    {xs ys : List BC.Value} {f g : BC.Value → BC.Value}
    (hfg : ∀ x y, BC.SharedSubtype D Δ Γ x y → BC.SharedSubtype D Δ Γ' (f x) (g y))
    (h : List.Forall₂ (BC.SharedSubtype D Δ Γ) xs ys) :
    List.Forall₂ (BC.SharedSubtype D Δ Γ') (xs.map f) (ys.map g) := by
  induction h with
  | nil => exact .nil
  | cons h hs ih => exact .cons (hfg _ _ h) ih

private theorem fieldsBelow_none {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (xs : Option (List BC.Value)) : FieldsBelow D Δ Γ xs none := by
  intro bs hb
  cases hb

private theorem fieldsBelow_refl {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (xs : Option (List BC.Value)) : FieldsBelow D Δ Γ xs xs := by
  intro bs hb
  exact ⟨bs, hb, sharedList_refl bs⟩

private theorem fieldsBelow_trans {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {xs ys zs : Option (List BC.Value)}
    (h : FieldsBelow D Δ Γ xs ys) (h' : FieldsBelow D Δ Γ ys zs) :
    FieldsBelow D Δ Γ xs zs := by
  intro cs hc
  obtain ⟨bs, hb, hbc⟩ := h' cs hc
  obtain ⟨as, ha, hab⟩ := h bs hb
  exact ⟨as, ha, sharedList_trans hab hbc⟩

private theorem fieldsBelow_map {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx}
    {xs ys : Option (List BC.Value)} {f g : BC.Value → BC.Value}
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
    {xs ys : List BC.Value} (hlen : xs.length = ys.length)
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
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} (xs : List BC.Value) :
    List.Forall₂ (BC.SharedSubtype D Δ Γ) xs xs :=
  sharedList_refl xs

theorem _root_.BorrowCheck.BC.SharedSubtype.list_trans
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {xs ys zs : List BC.Value}
    (h : List.Forall₂ (BC.SharedSubtype D Δ Γ) xs ys)
    (h' : List.Forall₂ (BC.SharedSubtype D Δ Γ) ys zs) :
    List.Forall₂ (BC.SharedSubtype D Δ Γ) xs zs :=
  sharedList_trans h h'

theorem _root_.BorrowCheck.BC.SharedSubtype.list_of_get
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {xs ys : List BC.Value}
    (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), BC.SharedSubtype D Δ Γ xs[i] ys[i]) :
    List.Forall₂ (BC.SharedSubtype D Δ Γ) xs ys :=
  sharedList_of_get hlen h

/- Only the shell inspected by constructorFields must be nonconditional.
   Constructor fields, type arguments and borrow contents remain unrestricted. -/
private def ConstructorFieldsSource : BC.Value → Prop
  | .mutLoan _ v | .shrLoan _ v => ConstructorFieldsSource v
  | .resLoan _ _ _ _ f => ConstructorFieldsSource f
  | .ifThenElse _ _ _ => False
  | _ => True

private theorem constructorFieldsSource_of_fields
    {T : String} {Td : BC.TypeDecl} {c : Nat} {v : BC.Value} {fields : List BC.Value}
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
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | box | bot | symbolic | adt | cons =>
      trivial

private theorem shared_constructorFieldsSource
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v w : BC.Value}
    (h : BC.SharedSubtype D Δ Γ v w) :
    ConstructorFieldsSource v → ConstructorFieldsSource w := by
  apply BC.SharedSubtype.rec (t := h)
    (motive_1 := fun _ v w _ => ConstructorFieldsSource v → ConstructorFieldsSource w)
    (motive_2 := fun _ _ _ _ _ => True)
  case refl =>
      intro Γ v w he hs
      subst he
      exact hs
  case transRule =>
      intro Γ v u w h₀ h₁ ih₀ ih₁ hs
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
      intro Γ v w α β a b he₀ he₁ hl h ih hs
      subst he₀; subst he₁
      exact ih hs
  case shrLoan =>
      intro Γ v w α β a b he₀ he₁ h ih hs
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
  case resBorrowDeadRight =>
      intros
      subst_vars
      trivial
  case resLoan =>
      intro Γ v w α α' β β' p p' a a' f f' he₀ he₁ ha hb hp hc hf ihc ihf hs
      subst he₀; subst he₁
      exact ihf hs
  case resLoanActivate =>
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
  case bot =>
      intros
      subst_vars
      trivial
  case mutBorrowDeadRight =>
      intros
      subst_vars
      trivial
  case shrBorrowDeadRight =>
      intros
      subst_vars
      trivial
  case mutLoanDeadLeft =>
      intro Γ v w α a b he₀ he₁ hd h ih hs
      subst he₀; subst he₁
      exact ih hs
  case shrLoanLeft =>
      intro Γ v w α a b he₀ he₁ h ih hs
      subst he₀; subst he₁
      exact ih hs
  case mutLoanRight =>
      intro Γ v w α a b he₀ he₁ h ih hs
      subst he₀; subst he₁
      exact ih hs
  case shrLoanRight =>
      intro Γ v w α a b he₀ he₁ h ih hs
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
  case ifThenElseElim =>
      intros
      subst_vars
      contradiction
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

private theorem shared_constructorFields
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v w : BC.Value}
    (h : BC.SharedSubtype D Δ Γ v w) :
    ∀ (T : String) (T_d : BC.TypeDecl) (c : Nat),
      D.WellFormed → D.HasTypeDecl T T_d → c < T_d.constructors.length →
      v.WellFormed D Δ → ConstructorFieldsSource v →
      ∀ xs, constructorFields T T_d c v = some xs →
        ∃ ys, constructorFields T T_d c w = some ys ∧ FieldsBelow D Δ Γ xs ys := by
  apply BC.SharedSubtype.rec (t := h)
    (motive_1 := fun Γ v w _ =>
      ∀ (T : String) (T_d : BC.TypeDecl) (c : Nat),
        D.WellFormed → D.HasTypeDecl T T_d → c < T_d.constructors.length →
        v.WellFormed D Δ → ConstructorFieldsSource v →
        ∀ xs, constructorFields T T_d c v = some xs →
          ∃ ys, constructorFields T T_d c w = some ys ∧ FieldsBelow D Δ Γ xs ys)
    (motive_2 := fun _ _ _ _ _ => True)
  case resLoan =>
      intro Γ v w α α' β β' p p' a a' f f' hs ht ha hb hp hc hf ihc ihf
        T Td c hD hT hc₀ hw hsource xs hx
      subst hs; subst ht
      cases hfields : constructorFields T Td c f with
      | none => simp only [constructorFields, hfields, Option.map_none, reduceCtorEq] at hx
      | some fs =>
          have he : xs = fs.map (List.map (BC.Value.mutLoan β)) := by
            simpa only [constructorFields, hfields, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          simp only [BC.Value.WellFormed] at hw
          obtain ⟨fs', he', hrel⟩ := ihf T Td c hD hT hc₀ hw.2.2.2.2 hsource fs hfields
          exact ⟨fs'.map (List.map (BC.Value.mutLoan β')),
            by simp only [constructorFields, he', Option.map_some],
            fieldsBelow_map (fun x y h => .mutLoan rfl rfl hb h) hrel⟩
  case resLoanActivate | resLoanDeadRight =>
      intros
      subst_vars
      rename_i xs hw hsource hx
      exact ⟨xs, by simpa only [constructorFields] using hx, fieldsBelow_refl xs⟩
  case resBorrow =>
      intro Γ v w α α' β β' p p' f f' hs ht ha hb hp hf ih
        T Td c hD hT hc hw hsource xs hx
      exact ⟨none, by simp only [ht, constructorFields], fieldsBelow_none xs⟩
  case resBorrowActivate | resBorrowDeadRight =>
      intros
      subst_vars
      rename_i xs hw hsource hx
      exact ⟨none, by simp only [constructorFields], fieldsBelow_none xs⟩
  case refl =>
      intro Γ v w he T Td c hD hT hc hw hsource xs hx
      subst he
      exact ⟨xs, hx, fieldsBelow_refl xs⟩
  case transRule =>
      intro Γ v u w h₀ h₁ ih₀ ih₁ T Td c hD hT hc hw hsource xs hx
      obtain ⟨ys, hy, hxy⟩ := ih₀ T Td c hD hT hc hw hsource xs hx
      obtain ⟨zs, hz, hyz⟩ :=
        ih₁ T Td c hD hT hc ((h₀.wellFormed_iff hD).mp hw)
          (shared_constructorFieldsSource h₀ hsource) ys hy
      exact ⟨zs, hz, fieldsBelow_trans hxy hyz⟩
  case mutBorrow =>
      intro Γ v w α β p p' a b he₀ he₁ hl hp hs ih T Td c hD hT hc hw hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelow_none xs⟩
  case shrBorrow =>
      intro Γ v w α β a b he₀ he₁ hl hs ih T Td c hD hT hc hw hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelow_none xs⟩
  case box =>
      intro Γ v w a b he₀ he₁ hs ih T Td c hD hT hc hw hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelow_none xs⟩
  case tuple =>
      intro Γ v w as bs he₀ he₁ hn hs ih T Td c hD hT hc hw hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelow_none xs⟩
  case bot =>
      intro Γ v w a b he₀ he₁ hs T Td c hD hT hc hw hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelow_none xs⟩
  case mutBorrowDeadRight =>
      intro Γ v w α p a he hd hs T Td c hD hT hc hw hsource xs hx
      exact ⟨none, by simp only [he, constructorFields], fieldsBelow_none xs⟩
  case shrBorrowDeadRight =>
      intro Γ v w α a he hd hs T Td c hD hT hc hw hsource xs hx
      exact ⟨none, by simp only [he, constructorFields], fieldsBelow_none xs⟩
  case mutLoan =>
      intro Γ v w α β a b he₀ he₁ hl hs ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      cases ha : constructorFields T Td c a with
      | none => simp only [constructorFields, ha, Option.map_none, reduceCtorEq] at hx
      | some as =>
          have he : xs = as.map (List.map (BC.Value.mutLoan α)) := by
            simpa only [constructorFields, ha, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          obtain ⟨bs, hb, hab⟩ := ih T Td c hD hT hc
            (BC.Value.WellFormed.mutLoan_iff.mp hw) hsource as ha
          exact ⟨bs.map (List.map (BC.Value.mutLoan β)),
            by simp only [constructorFields, hb, Option.map_some],
            fieldsBelow_map (fun x y hxy => .mutLoan rfl rfl hl hxy) hab⟩
  case shrLoan =>
      intro Γ v w α β a b he₀ he₁ hs ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      cases ha : constructorFields T Td c a with
      | none => simp only [constructorFields, ha, Option.map_none, reduceCtorEq] at hx
      | some as =>
          have he : xs = as.map (List.map (BC.Value.shrLoan α)) := by
            simpa only [constructorFields, ha, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          obtain ⟨bs, hb, hab⟩ := ih T Td c hD hT hc
            (BC.Value.WellFormed.shrLoan_iff.mp hw) hsource as ha
          exact ⟨bs.map (List.map (BC.Value.shrLoan β)),
            by simp only [constructorFields, hb, Option.map_some],
            fieldsBelow_map (fun x y hxy => .shrLoan rfl rfl hxy) hab⟩
  case mutLoanDeadLeft =>
      intro Γ v w α a b he₀ he₁ hd hs ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      cases ha : constructorFields T Td c a with
      | none => simp only [constructorFields, ha, Option.map_none, reduceCtorEq] at hx
      | some as =>
          have he : xs = as.map (List.map (BC.Value.mutLoan α)) := by
            simpa only [constructorFields, ha, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          obtain ⟨bs, hb, hab⟩ := ih T Td c hD hT hc
            (BC.Value.WellFormed.mutLoan_iff.mp hw) hsource as ha
          refine ⟨bs, hb, ?_⟩
          simpa using fieldsBelow_map (f := BC.Value.mutLoan α) (g := id)
            (fun x y hxy => BC.SharedSubtype.mutLoanDeadLeft rfl rfl hd hxy) hab
  case shrLoanLeft =>
      intro Γ v w α a b he₀ he₁ hs ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      cases ha : constructorFields T Td c a with
      | none => simp only [constructorFields, ha, Option.map_none, reduceCtorEq] at hx
      | some as =>
          have he : xs = as.map (List.map (BC.Value.shrLoan α)) := by
            simpa only [constructorFields, ha, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          obtain ⟨bs, hb, hab⟩ := ih T Td c hD hT hc
            (BC.Value.WellFormed.shrLoan_iff.mp hw) hsource as ha
          refine ⟨bs, hb, ?_⟩
          simpa using fieldsBelow_map (f := BC.Value.shrLoan α) (g := id)
            (fun x y hxy => BC.SharedSubtype.shrLoanLeft rfl rfl hxy) hab
  case mutLoanRight =>
      intro Γ v w α a b he₀ he₁ hs ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      obtain ⟨ys, hy, hxy⟩ := ih T Td c hD hT hc hw hsource xs hx
      refine ⟨ys.map (List.map (BC.Value.mutLoan α)),
        by simp only [constructorFields, hy, Option.map_some], ?_⟩
      simpa using fieldsBelow_map (f := id) (g := BC.Value.mutLoan α)
        (fun x y hxy => BC.SharedSubtype.mutLoanRight rfl rfl hxy) hxy
  case shrLoanRight =>
      intro Γ v w α a b he₀ he₁ hs ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      obtain ⟨ys, hy, hxy⟩ := ih T Td c hD hT hc hw hsource xs hx
      refine ⟨ys.map (List.map (BC.Value.shrLoan α)),
        by simp only [constructorFields, hy, Option.map_some], ?_⟩
      simpa using fieldsBelow_map (f := id) (g := BC.Value.shrLoan α)
        (fun x y hxy => BC.SharedSubtype.shrLoanRight rfl rfl hxy) hxy
  case adt =>
      intro Γ v w U Ud as bs ts us he₀ he₁ hd hnα hl hnτ ht ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      by_cases hU : U = T
      · subst U
        obtain rfl := hd.unique hT
        simp only [constructorFields, ↓reduceIte, Option.some.injEq] at hx
        subst xs
        have hsub : BC.SharedSubtype D Δ Γ (.adt T as ts) (.adt T bs us) :=
          .adt rfl rfl hd hnα hl hnτ ht
        have hw' := (hsub.wellFormed_iff hD).mp hw
        obtain ⟨⟨Td₀, hd₀, _, hnt₀⟩, hargs⟩ := BC.Value.WellFormed.adt_iff.mp hw
        obtain rfl := hd.unique hd₀
        obtain ⟨⟨Td₁, hd₁, _, hnt₁⟩, hargs'⟩ := BC.Value.WellFormed.adt_iff.mp hw'
        obtain rfl := hd.unique hd₁
        have hok : BC.SubstWfOk D Ud Δ ts us :=
          ⟨hD, hnt₀, hnt₁, hargs, hargs', BC.SharedSubtypeV.map_shape hnτ ht⟩
        refine ⟨some (Ud.fieldTypes c bs us), by simp only [constructorFields, ↓reduceIte], ?_⟩
        intro fs hf
        cases Option.some.inj hf
        refine ⟨_, rfl, sharedList_of_get (by simp only [BC.TypeDecl.fieldTypes, List.length_map]) ?_⟩
        exact BC.TypeDecl.fieldTypes_sharedSubtype (hD.consistent hd) (hD.wfVarianceCond hd)
          (hD.wellFormedCtors hd) hok hnα hl hnτ ht
      · exact ⟨none, by simp only [constructorFields, if_neg hU], fieldsBelow_none xs⟩
  case cons =>
      intro Γ v w U n ts us as bs he₀ he₁ hnτ ht hn hs ih T Td c hD hT hc hw hsource xs hx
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
          exact ⟨as, rfl, sharedList_of_get hn hs⟩
        · simp only [constructorFields, ↓reduceIte, if_neg hn', reduceCtorEq] at hx
      · exact ⟨none, by simp only [constructorFields, if_neg hU], fieldsBelow_none xs⟩
  case consAdt =>
      intro Γ v w U Ud n bs ts us as fs he₀ he₁ hd hnα hnτ ht hn hf hlen hs ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      by_cases hU : U = T
      · subst U
        obtain rfl := hd.unique hT
        by_cases hn' : n = c
        · subst n; subst hf
          simp only [constructorFields, ↓reduceIte, Option.some.injEq] at hx
          subst xs
          refine ⟨some (Ud.fieldTypes c bs us), by simp only [constructorFields, ↓reduceIte], ?_⟩
          intro fs hf
          cases Option.some.inj hf
          exact ⟨as, rfl, sharedList_of_get hlen hs⟩
        · simp only [constructorFields, ↓reduceIte, if_neg hn', reduceCtorEq] at hx
      · exact ⟨none, by simp only [constructorFields, if_neg hU], fieldsBelow_none xs⟩
  case adtStruct =>
      intro Γ v w U Ud as ts us bs fs he₀ he₁ hd hnα hone hnτ ht hf hlen hs ih T Td c hD hT hc hw hsource xs hx
      subst he₀; subst he₁
      by_cases hU : U = T
      · subst U
        obtain rfl := hd.unique hT
        have hc0 : c = 0 := by omega
        subst c; subst hf
        simp only [constructorFields, ↓reduceIte, Option.some.injEq] at hx
        subst xs
        refine ⟨some bs, by simp only [constructorFields, ↓reduceIte], ?_⟩
        intro fs hf
        cases Option.some.inj hf
        exact ⟨_, rfl, sharedList_of_get hlen hs⟩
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
  case ifThenElseElim =>
      intros
      subst_vars
      contradiction
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

private theorem compatArgs_of_shapes
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {xs ys : List BC.Value}
    (hx : ∀ x ∈ xs, x.WellFormed D Δ) (hy : ∀ y ∈ ys, y.WellFormed D Δ)
    (hs : xs.map BC.Value.shape = ys.map BC.Value.shape) :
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
          exact .cons (BC.Compat.ofShape (hx _ (by simp)) (hy _ (by simp)) hs.1)
            (ih (fun x h => hx x (by simp [h])) (fun y h => hy y (by simp [h])) hs.2)

/-- Genuine field transport through an arbitrary composed folded comparison.
    This conclusion does not assert header variance. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.unfold_constructor_of_subtype
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length) (hw : (BC.Value.adt T αs τs).WellFormed D Δ) :
    BC.SharedSubtype D Δ Γ
      (.cons T c τs (T_d.fieldTypes c αs τs))
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields h T T_d c hD hT hc hw trivial
    (some (T_d.fieldTypes c αs τs)) (by simp only [constructorFields, ↓reduceIte])
  have hy' : ys = some (T_d.fieldTypes c αs' τs') := by
    simpa only [constructorFields, ↓reduceIte, Option.some.injEq] using hy.symm
  obtain ⟨xs, hx, hs⟩ := hfields _ hy'
  cases Option.some.inj hx
  have hw' := (h.wellFormed_iff hD).mp hw
  have hshape : τs.map BC.Value.shape = τs'.map BC.Value.shape := by
    have he := h.toShape
    simp only [BC.Value.shape] at he
    injection he
  have hcargs := compatArgs_of_shapes (BC.Value.WellFormed.adt_iff.mp hw).2
    (BC.Value.WellFormed.adt_iff.mp hw').2 hshape
  exact .cons rfl rfl hcargs.length_eq
    (fun j hj => hcargs.get hj (by simpa only [hcargs.length_eq] using hj)) hs.length_eq
    (fun k hk => hs.get hk (by simpa only [hs.length_eq] using hk))

/-- Resolved field transport: a resolved folded comparison unfolds to the
    resolved comparison of the selected constructors. Resolution keeps the
    constructor argument layout, so both ends are bridged by the layout-aware
    field instantiation `SymbolFacts.fieldTypes_resolve_subtypes`. -/
theorem ResolvedSharedSubtype.unfold_constructor
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' : List BC.Value}
    (h : ResolvedSharedSubtype D Δ Γ S (.adt T αs τs) (.adt T αs' τs'))
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length) (hw : (BC.Value.adt T αs τs).WellFormed D Δ)
    (hw' : (BC.Value.adt T αs' τs').WellFormed D Δ) :
    ResolvedSharedSubtype D Δ Γ S
      (.cons T c τs (T_d.fieldTypes c αs τs))
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  have hwR : (BC.Value.adt T αs (τs.map S.resolve)).WellFormed D Δ := by
    simpa only [SymbolFacts.resolve] using S.wellFormed_resolve hD hw
  have hraw : BC.SharedSubtype D Δ Γ (.adt T αs (τs.map S.resolve))
      (.adt T αs' (τs'.map S.resolve)) := by
    simpa only [ResolvedSharedSubtype, SymbolFacts.resolve] using h
  have hunfold := BC.SharedSubtype.unfold_constructor_of_subtype hraw hD hT hc hwR
  have hargs := (BC.Value.WellFormed.adt_iff.mp hw).2
  have hargs' := (BC.Value.WellFormed.adt_iff.mp hw').2
  unfold ResolvedSharedSubtype
  simp only [SymbolFacts.resolve]
  have hleft : BC.SharedSubtype D Δ Γ
      (.cons T c τs ((T_d.fieldTypes c αs τs).map S.resolve))
      (.cons T c (τs.map S.resolve) (T_d.fieldTypes c αs (τs.map S.resolve))) := by
    refine .cons rfl rfl (by simp only [List.length_map]) ?_
      (by simp only [BC.TypeDecl.fieldTypes, List.length_map]) ?_
    · intro j hj
      simp only [List.getElem_map]
      exact S.compat_resolve (hargs _ (List.getElem_mem hj))
    · intro k hk
      simp only [List.length_map] at hk
      have hfield := BC.TypeDecl.fieldTypes_wellFormed hD hT hw k hk
      have hbridge := (SymbolFacts.fieldTypes_resolve_subtypes hD S hT hw hc k hk Γ ∅).1
      simpa only [List.getElem_map] using
        hbridge.toShared hD (S.wellFormed_resolve hD hfield)
  have hright : BC.SharedSubtype D Δ Γ
      (.cons T c (τs'.map S.resolve) (T_d.fieldTypes c αs' (τs'.map S.resolve)))
      (.cons T c τs' ((T_d.fieldTypes c αs' τs').map S.resolve)) := by
    refine .cons rfl rfl (by simp only [List.length_map]) ?_
      (by simp only [BC.TypeDecl.fieldTypes, List.length_map]) ?_
    · intro j hj
      simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact (S.compat_resolve (hargs' _ (List.getElem_mem hj))).symm
    · intro k hk
      have hk' : k < (T_d.fieldTypes c αs' τs').length := by
        simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
      have hfield := BC.TypeDecl.fieldTypes_wellFormed hD hT hw' k hk'
      have hbridge := (SymbolFacts.fieldTypes_resolve_subtypes hD S hT hw' hc k hk' Γ ∅).2
      have hfield' := (hbridge.wellFormed_iff hD).mpr (S.wellFormed_resolve hD hfield)
      simpa only [List.getElem_map] using hbridge.toShared hD hfield'
  exact .transRule hleft (.transRule hunfold hright)

theorem _root_.BorrowCheck.BC.SharedSubtype.reserved_future_adt_not_constructor
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α β : Option Lifetime} {p c : BC.Value} {T : String} {Td : BC.TypeDecl}
    {αs : List (Option Lifetime)} {ts ts' fields : List BC.Value} {n m : Nat}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T Td)
    (hm : m < Td.constructors.length) (hnm : n ≠ m)
    (hw : (BC.Value.resLoan α p c β (.adt T αs ts)).WellFormed D Δ)
    (hs : BC.SharedSubtype D Δ Γ (.resLoan α p c β (.adt T αs ts))
      (.cons T n ts' fields)) : False := by
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields hs T Td m hD hT hm hw trivial
    (some ((Td.fieldTypes m αs ts).map (BC.Value.mutLoan β))) (by
      simp only [constructorFields, ↓reduceIte, Option.map_some])
  simp only [constructorFields, ↓reduceIte, if_neg hnm, reduceCtorEq] at hy

/-- The initial header's own constructor is a common lower view, using actual
    field transport through the composed comparison rather than header inversion. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.constructor_common_refinement_of_subtype
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length) (hw : (BC.Value.adt T αs τs).WellFormed D Δ) :
    BC.SharedSubtype D Δ Γ (.cons T c τs (T_d.fieldTypes c αs τs)) (.adt T αs τs) ∧
    BC.SharedSubtype D Δ Γ (.cons T c τs (T_d.fieldTypes c αs τs))
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) ∧
    (∀ Γ', (BC.Value.adt T αs τs).AllValidLifetimes Γ' →
      (BC.Value.cons T c τs (T_d.fieldTypes c αs τs)).AllValidLifetimes Γ') := by
  have hαarity : αs.length = T_d.lifetimes.length := by
    obtain ⟨⟨Td, hd, ha, _⟩, _⟩ := BC.Value.WellFormed.adt_iff.mp hw
    obtain rfl := hT.unique hd
    exact ha.symm
  refine ⟨.consAdt rfl rfl hT hαarity rfl (fun _ _ => .refl rfl) hc rfl rfl
    (fun _ _ => .refl rfl), h.unfold_constructor_of_subtype hD hT hc hw, ?_⟩
  intro Γ' hl
  have hfields : ∀ τ ∈ T_d.fieldTypes c αs τs, τ.AllValidLifetimes Γ' :=
    fun τ hτ => BC.TypeDecl.fieldTypes_allLive hl.1 hl.2 c hτ
  change BC.Values.AllValidLifetimes Γ' (T_d.fieldTypes c αs τs)
  revert hfields
  induction T_d.fieldTypes c αs τs with
  | nil => intro hfields; trivial
  | cons τ τs ih =>
      intro hfields
      exact ⟨hfields τ (by simp), ih (fun σ hσ => hfields σ (by simp [hσ]))⟩

/-- Keep an already selected constructor when unfolding its folded target.
    Declaration/source WF justify transport through composed header steps. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.constructor_target
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs' : List (Option Lifetime)} {τs τs' fields : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.cons T c τs fields) (.adt T αs' τs'))
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hw : (BC.Value.cons T c τs fields).WellFormed D Δ) :
    BC.SharedSubtype D Δ Γ (.cons T c τs fields)
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  obtain ⟨hargs, ⟨Td, hd, hlenτ, hc, hrest⟩, hwfields⟩ := BC.Value.WellFormed.cons_iff.mp hw
  obtain rfl := hT.unique hd
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields h T T_d c hD hT hc hw trivial
    (some fields) (by simp only [constructorFields, ↓reduceIte])
  have hy' : ys = some (T_d.fieldTypes c αs' τs') := by
    simpa only [constructorFields, ↓reduceIte, Option.some.injEq] using hy.symm
  obtain ⟨xs, hx, hs⟩ := hfields _ hy'
  cases Option.some.inj hx
  have hw' := (h.wellFormed_iff hD).mp hw
  have hshape : τs.map BC.Value.shape = τs'.map BC.Value.shape := by
    have he := h.toShape
    simp only [BC.Value.shape] at he
    injection he
  have hcargs := compatArgs_of_shapes hargs (BC.Value.WellFormed.adt_iff.mp hw').2 hshape
  exact .cons rfl rfl hcargs.length_eq
    (fun j hj => hcargs.get hj (by simpa only [hcargs.length_eq] using hj)) hs.length_eq
    (fun k hk => hs.get hk (by simpa only [hs.length_eq] using hk))

theorem _root_.BorrowCheck.BC.SharedSubtype.cons_components
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T U : String} {n m : Nat} {τs σs fields fields' : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.cons T n τs fields) (.cons U m σs fields'))
    (hD : D.WellFormed) (hw : (BC.Value.cons T n τs fields).WellFormed D Δ) :
    T = U ∧ n = m ∧ List.Forall₂ (BC.Compat D) τs σs ∧
      List.Forall₂ (BC.SharedSubtype D Δ Γ) fields fields' := by
  have hshape := h.toShape
  simp only [BC.Value.shape] at hshape
  injection hshape with hU hargs
  subst U
  have hw' := (h.wellFormed_iff hD).mp hw
  obtain ⟨hτ, ⟨Td, hd, hlenτ, hn, hrest⟩, hf⟩ := BC.Value.WellFormed.cons_iff.mp hw
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields h T Td n hD hd hn hw trivial
    (some fields) (by simp only [constructorFields, ↓reduceIte])
  have hmn : m = n := by
    by_contra hmn
    simp only [constructorFields, ↓reduceIte, if_neg hmn, reduceCtorEq] at hy
  subst m
  have hy' : ys = some fields' := by
    simpa only [constructorFields, ↓reduceIte, Option.some.injEq] using hy.symm
  obtain ⟨xs, hx, hfs⟩ := hfields _ hy'
  cases Option.some.inj hx
  exact ⟨rfl, rfl, compatArgs_of_shapes hτ (BC.Value.WellFormed.cons_iff.mp hw').1 hargs, hfs⟩

theorem _root_.BorrowCheck.BC.SharedSubtype.folded_cons_components
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T U : String} {n : Nat} {αs : List (Option Lifetime)} {τs σs fields : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.adt T αs τs) (.cons U n σs fields))
    (hD : D.WellFormed) (hw : (BC.Value.adt T αs τs).WellFormed D Δ) :
    T = U ∧ ∃ Td, D.HasTypeDecl T Td ∧ Td.constructors.length = 1 ∧ n = 0 ∧
      List.Forall₂ (BC.Compat D) τs σs ∧
      List.Forall₂ (BC.SharedSubtype D Δ Γ) (Td.fieldTypes 0 αs τs) fields := by
  have hshape := h.toShape
  simp only [BC.Value.shape] at hshape
  injection hshape with hU hargs
  subst U
  have hw' := (h.wellFormed_iff hD).mp hw
  obtain ⟨hτ', ⟨Td, hd, hlenτ, hn, hrest⟩, hf⟩ := BC.Value.WellFormed.cons_iff.mp hw'
  have hc0 : 0 < Td.constructors.length := by omega
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields h T Td 0 hD hd hc0 hw trivial
    (some (Td.fieldTypes 0 αs τs)) (by simp only [constructorFields, ↓reduceIte])
  have hn0 : n = 0 := by
    by_contra hn0
    simp only [constructorFields, ↓reduceIte, if_neg hn0, reduceCtorEq] at hy
  subst n
  have hone : Td.constructors.length = 1 := by
    by_contra hne
    have hc1 : 1 < Td.constructors.length := by omega
    obtain ⟨ys₁, hy₁, _⟩ := shared_constructorFields h T Td 1 hD hd hc1 hw trivial
      (some (Td.fieldTypes 1 αs τs)) (by simp only [constructorFields, ↓reduceIte])
    simp only [constructorFields, ↓reduceIte, reduceCtorEq] at hy₁
  have hy' : ys = some fields := by
    simpa only [constructorFields, ↓reduceIte, Option.some.injEq] using hy.symm
  obtain ⟨xs, hx, hfs⟩ := hfields _ hy'
  cases Option.some.inj hx
  exact ⟨rfl, Td, hd, hone, rfl,
    compatArgs_of_shapes (BC.Value.WellFormed.adt_iff.mp hw).2 hτ' hargs, hfs⟩

open Classical in
noncomputable def sharedAdtHead (Γ : BC.LftCtx) : BC.Value → Bool
  | .adt _ _ _ | .cons _ _ _ _ => true
  | .mutLoan α v => decide (BC.LftDead Γ α) && sharedAdtHead Γ v
  | .shrLoan _ v => sharedAdtHead Γ v
  | .resLoan _ _ _ β f => decide (BC.LftDead Γ β) && sharedAdtHead Γ f
  | _ => false

theorem sharedAdtHead_back
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v w : BC.Value}
    (h : BC.SharedSubtype D Δ Γ v w) :
    sharedAdtHead Γ w = true → sharedAdtHead Γ v = true := by
  classical
  apply BC.SharedSubtype.rec (t := h)
    (motive_1 := fun Γ v w _ => sharedAdtHead Γ w = true → sharedAdtHead Γ v = true)
    (motive_2 := fun _ _ _ _ _ => True)
  case resLoan =>
      intro Γ v w α α' β β' p p' c c' f f' hs ht ha hb hp hc hf ihc ihf hhead
      subst hs; subst ht
      have hh : BC.LftDead Γ β' ∧ sharedAdtHead Γ f' = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq] using hhead
      have hd := BC.LftDead.leDead hh.1 hb
      simp only [sharedAdtHead, decide_eq_true hd, Bool.true_and, ihf hh.2]
  case resLoanActivate | resLoanDeadRight =>
      intros; subst_vars; assumption
  case resBorrow | resBorrowActivate | resBorrowDeadRight =>
      intros; subst_vars
      rename_i hh
      simp only [sharedAdtHead, Bool.false_eq_true] at hh
  case refl => intro Γ v w he hh; simpa only [he] using hh
  case transRule => intro Γ v u w h₀ h₁ ih₀ ih₁ hh; exact ih₀ (ih₁ hh)
  case mutBorrow =>
      intro Γ v w α β p p' a b he₀ he₁ hl hp hs ih hh
      simp only [he₁, sharedAdtHead, Bool.false_eq_true] at hh
  case shrBorrow =>
      intro Γ v w α β a b he₀ he₁ hl hs ih hh
      simp only [he₁, sharedAdtHead, Bool.false_eq_true] at hh
  case box =>
      intro Γ v w a b he₀ he₁ hs ih hh
      simp only [he₁, sharedAdtHead, Bool.false_eq_true] at hh
  case tuple =>
      intro Γ v w as bs he₀ he₁ hn hs ih hh
      simp only [he₁, sharedAdtHead, Bool.false_eq_true] at hh
  case bot =>
      intro Γ v w a b he₀ he₁ hs hh
      simp only [he₁, sharedAdtHead, Bool.false_eq_true] at hh
  case mutBorrowDeadRight =>
      intro Γ v w α p a he hd hs hh
      simp only [he, sharedAdtHead, Bool.false_eq_true] at hh
  case shrBorrowDeadRight =>
      intro Γ v w α a he hd hs hh
      simp only [he, sharedAdtHead, Bool.false_eq_true] at hh
  case mutLoan =>
      intro Γ v w α β a b he₀ he₁ hl hs ih hh
      subst he₀; subst he₁
      have ht : BC.LftDead Γ β ∧ sharedAdtHead Γ b = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq] using hh
      have hd := BC.LftDead.leDead ht.1 hl
      simp only [sharedAdtHead, decide_eq_true hd, Bool.true_and, ih ht.2]
  case shrLoan =>
      intro Γ v w α β a b he₀ he₁ hs ih hh
      subst he₀; subst he₁
      exact ih hh
  case mutLoanDeadLeft =>
      intro Γ v w α a b he₀ he₁ hd hs ih hh
      subst he₀; subst he₁
      simp only [sharedAdtHead, decide_eq_true hd, Bool.true_and, ih hh]
  case shrLoanLeft =>
      intro Γ v w α a b he₀ he₁ hs ih hh
      subst he₀; subst he₁
      exact ih hh
  case mutLoanRight =>
      intro Γ v w α a b he₀ he₁ hs ih hh
      subst he₀; subst he₁
      have ht : BC.LftDead Γ α ∧ sharedAdtHead Γ b = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq] using hh
      have he := BC.LftCtx.kill_eq_of_dead ht.1
      have hb := ih (by simpa only [he] using ht.2)
      simpa only [he] using hb
  case shrLoanRight =>
      intro Γ v w α a b he₀ he₁ hs ih hh
      subst he₀; subst he₁
      exact ih hh
  case adt =>
      intro Γ v w U Ud as bs ts us he₀ he₁ hd hnα hl hnτ ht ih hh
      simp only [he₀, sharedAdtHead]
  case cons =>
      intro Γ v w U n ts us as bs he₀ he₁ hnτ ht hn hs ih hh
      simp only [he₀, sharedAdtHead]
  case consAdt =>
      intro Γ v w U Ud n bs ts us as fs he₀ he₁ hd hnα hnτ ht hn hf hlen hs ih hh
      simp only [he₀, sharedAdtHead]
  case adtStruct =>
      intro Γ v w U Ud as ts us bs fs he₀ he₁ hd hnα hone hnτ ht hf hlen hs ih hh
      simp only [he₀, sharedAdtHead]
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
  case ifThenElseElim =>
      /- TODO(sharedAdtHead_back):
         BorrowCheck.LLBCA.constructor_conditional_head_counterexample in
         Proofs/Tests/SymbolicSimulationRefinementCounterexamples.lean
         satisfies even declaration/source WF and gives an actual shared
         elimination from a conditional of identical constructors to one
         constructor. The fixed source classifier is false and target true. -/
      sorry
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_adt_dead
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {v : BC.Value} {T : String}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α v) (.adt T αs τs)) :
    BC.LftDead Γ α := by
  have hh := sharedAdtHead_back h (by simp only [sharedAdtHead])
  have ht : BC.LftDead Γ α ∧ sharedAdtHead Γ v = true := by
    simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq] using hh
  exact ht.1

theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_cons_dead
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {v : BC.Value} {T : String} {n : Nat}
    {τs fields : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α v) (.cons T n τs fields)) :
    BC.LftDead Γ α := by
  have hh := sharedAdtHead_back h (by simp only [sharedAdtHead])
  have ht : BC.LftDead Γ α ∧ sharedAdtHead Γ v = true := by
    simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq] using hh
  exact ht.1

theorem _root_.BorrowCheck.BC.SharedSubtype.not_bot_adt
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v : BC.Value}
    {T : String} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.bot v) (.adt T αs τs)) : False := by
  have hh := sharedAdtHead_back h (by simp only [sharedAdtHead])
  simp only [sharedAdtHead, Bool.false_eq_true] at hh

theorem _root_.BorrowCheck.BC.SharedSubtype.cons_source_head
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {source : BC.Value} {T : String} {n : Nat} {τs fields : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ source (.cons T n τs fields))
    (hm : ∀ α v, source ≠ .mutLoan α v)
    (hs : ∀ α v, source ≠ .shrLoan α v) :
    (∃ U αs τs, source = .adt U αs τs) ∨
      (∃ U c τs vs, source = .cons U c τs vs) ∨
      (∃ α p c β f, source = .resLoan α p c β f) := by
  have hh := sharedAdtHead_back h (by simp only [sharedAdtHead])
  cases source with
  | adt U as ts => exact Or.inl ⟨U, as, ts, rfl⟩
  | cons U c ts vs => exact Or.inr (Or.inl ⟨U, c, ts, vs, rfl⟩)
  | resLoan α p c β f => exact Or.inr (Or.inr ⟨α, p, c, β, f, rfl⟩)
  | resBorrow => simp only [sharedAdtHead, Bool.false_eq_true] at hh
  | mutLoan α v => exact (hm α v rfl).elim
  | shrLoan α v => exact (hs α v rfl).elim
  | lit | var | tuple | mutBorrow | shrBorrow | box | bot | symbolic | ifThenElse =>
      simp only [sharedAdtHead, Bool.false_eq_true] at hh

theorem SharedSubtypeVT.adt_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {αs' : List (Option Lifetime)}
    {τs τs' : List BC.Value} {vs : List Value}
    (h : SharedSubtypeVT D Δ Γ S (.adt T c cons αs τs vs) (.adt T αs' τs'))
    (hT : D.HasTypeDecl T T_d) :
    SharedSubtypeVT D Δ Γ S (.adt T c cons αs τs vs)
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  cases h with
  | resLoanDeadRight ht => cases ht
  | resBorrowDeadRight ht => cases ht
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv => cases hv
  | adt hv ht hd hlenα hlenτ hcompat hc hf hlen hs =>
      cases hv
      cases ht
      have heq := hd.unique hT
      cases heq
      subst hf
      exact .cons rfl rfl hlenτ hcompat hlen (fun i hi => hs i hi (by omega))
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
  | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan
  | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | mutBorrowDeadRight | shrBorrowDeadRight | symbolicElim | symbolicSubtype
  | ifThenElseTrue | ifThenElseFalse | ifThenElseElim
  | ifThenElseKnownElim | ifThenElseKnownIntroTrue | ifThenElseKnownIntroFalse => simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.adt_cons_index
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts}
    {T U : String} {c n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs τs' μs : List BC.Value} {vs : List Value}
    (h : SharedSubtypeVT D Δ Γ S (.adt T c cons αs τs vs)
      (.cons U n τs' μs)) : n = c := by
  cases h with
  | resLoanDeadRight ht => cases ht
  | resBorrowDeadRight ht => cases ht
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv => cases hv
  | cons hv ht hlenτ hcompat hlen hs =>
      cases hv
      cases ht
      rfl
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
  | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan
  | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | mutBorrowDeadRight | shrBorrowDeadRight | symbolicElim | symbolicSubtype
  | ifThenElseTrue | ifThenElseFalse | ifThenElseElim
  | ifThenElseKnownElim | ifThenElseKnownIntroTrue | ifThenElseKnownIntroFalse => simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.adt_mutLoan
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts}
    {T : String} {c : Nat} {cons : Bool} {α : Option Lifetime} {σ : BC.Value}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    (h : SharedSubtypeVT D Δ Γ S (.adt T c cons αs τs vs) (.mutLoan α σ)) :
    SharedSubtypeVT D Δ (Γ.kill α) S (.adt T c cons αs τs vs) σ := by
  cases h with
  | resLoanDeadRight ht => cases ht
  | resBorrowDeadRight ht => cases ht
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv => cases hv
  | mutLoanRight ht hs => cases ht; exact hs
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
  | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan
  | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | shrLoanRight
  | mutBorrowDeadRight | shrBorrowDeadRight | symbolicElim | symbolicSubtype
  | ifThenElseTrue | ifThenElseFalse | ifThenElseElim
  | ifThenElseKnownElim | ifThenElseKnownIntroTrue | ifThenElseKnownIntroFalse => simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.adt_shrLoan
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts}
    {T : String} {c : Nat} {cons : Bool} {α : Option Lifetime} {σ : BC.Value}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    (h : SharedSubtypeVT D Δ Γ S (.adt T c cons αs τs vs) (.shrLoan α σ)) :
    SharedSubtypeVT D Δ Γ S (.adt T c cons αs τs vs) σ := by
  cases h with
  | resLoanDeadRight ht => cases ht
  | resBorrowDeadRight ht => cases ht
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv => cases hv
  | shrLoanRight ht hs => cases ht; exact hs
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
  | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan
  | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | adt | cons | bot | shrLoanLeft | mutLoanRight
  | mutBorrowDeadRight | shrBorrowDeadRight | symbolicElim | symbolicSubtype
  | ifThenElseTrue | ifThenElseFalse | ifThenElseElim
  | ifThenElseKnownElim | ifThenElseKnownIntroTrue | ifThenElseKnownIntroFalse => simp_all only [reduceCtorEq]

/-- Pull a selected constructor back into any supported initial view of an
    actual ADT. The witness retains its own header arguments and loan wrappers.
    Its actual value support and both checked-initial side conditions are
    conclusions; neither a common view nor constructor-index agreement is
    assumed. -/
theorem SharedSubtypeVT.constructor_initial
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {αs' : List (Option Lifetime)}
    {τs τs' : List BC.Value}
    {vs : List Value} {σ : BC.Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length) (hw : σ.WellFormed D Δ.toBC)
    (hv : SharedSubtypeVT D Δ Γ S (.adt T c cons αs τs vs) σ)
    (hs : BC.SharedSubtype D Δ.toBC Γ σ (.adt T αs' τs')) :
    ∃ η : BC.Value,
      SharedSubtypeVT D Δ Γ S (.adt T c cons αs τs vs) η ∧
      BC.SharedSubtype D Δ.toBC Γ η σ ∧
      BC.SharedSubtype D Δ.toBC Γ η
        (.cons T c τs' (T_d.fieldTypes c αs' τs')) ∧
      (∀ Γ', σ.AllValidLifetimes Γ' → η.AllValidLifetimes Γ') ∧
      (∀ Γ', BCValueAllFrozenDeep Γ' σ → BCValueAllFrozenDeep Γ' η) := by
  have hhead := sharedAdtHead_back hs (by simp only [sharedAdtHead])
  cases σ with
  | resBorrow => simp only [sharedAdtHead, Bool.false_eq_true] at hhead
  | resLoan a p current b f =>
      cases hv with
      | resLoanDeadRight ht hd hpc hcf hi =>
          cases ht
          have hpos : 0 < sizeOf a := by
            cases a with
            | none => simp
            | some a => simp; omega
          have hback : BC.SharedSubtype D Δ.toBC Γ (.mutLoan b f)
              (.resLoan a p current b f) :=
            .resLoanDeadRight rfl rfl hd hpc hcf
          have hwl : (BC.Value.mutLoan b f).WellFormed D Δ.toBC := by
            simp only [BC.Value.WellFormed] at hw ⊢
            exact hw.2.2.2.2
          obtain ⟨η, hv', hb, hr, hl, hf⟩ :=
            hi.constructor_initial hD hT hc hwl (.transRule hback hs)
          refine ⟨η, hv', .transRule hb hback, hr, ?_, ?_⟩
          · intro Γ' hal
            exact hl Γ' ⟨hal.2.1, hal.2.2.2.2⟩
          · intro Γ' hfr
            apply hf Γ'
            simp only [BCValueAllFrozenDeep] at hfr ⊢
            exact ⟨hfr.2.1, hfr.2.2.2.2⟩
      | resBorrowDeadRight ht => cases ht
      | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | deadMutBorrowSkip
      | shrBorrow | deadShrBorrow | deadShrBorrowSkip | mutLoan | virtualMutLoan | cyclicMutLoan
      | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | resLoan | resBorrow | cyclicResLoan
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | activatedResLoanSkip
      | activatedResBorrowSkip | shrLoan | box | botBot | botEnter | adt | cons | bot
      | shrLoanLeft | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight
      | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse | ifThenElseElim
      | ifThenElseKnownElim | ifThenElseKnownIntroTrue | ifThenElseKnownIntroFalse =>
          simp_all only [reduceCtorEq]
  | adt U bs us =>
      have hshape := hs.toShape
      simp only [BC.Value.shape] at hshape
      injection hshape with hU hargs
      subst U
      have hαarity : bs.length = T_d.lifetimes.length := by
        obtain ⟨⟨Td, hd, ha, _⟩, _⟩ := BC.Value.WellFormed.adt_iff.mp hw
        obtain rfl := hT.unique hd
        exact ha.symm
      refine ⟨.cons T c us (T_d.fieldTypes c bs us), hv.adt_constructor hT,
        .consAdt rfl rfl hT hαarity rfl (fun _ _ => .refl rfl) hc rfl rfl
          (fun _ _ => .refl rfl),
        hs.unfold_constructor_of_subtype hD hT hc hw, ?_,
        fun Γ' hf => hf.constructor hD hT hc hw⟩
      intro Γ' hl
      have hfields : ∀ τ ∈ T_d.fieldTypes c bs us, τ.AllValidLifetimes Γ' :=
        fun τ hτ => BC.TypeDecl.fieldTypes_allLive hl.1 hl.2 c hτ
      change BC.Values.AllValidLifetimes Γ' (T_d.fieldTypes c bs us)
      revert hfields
      induction T_d.fieldTypes c bs us with
      | nil => intro hfields; trivial
      | cons τ τs ih =>
          intro hfields
          exact ⟨hfields τ (by simp), ih (fun σ hσ => hfields σ (by simp [hσ]))⟩
  | cons U n us fields =>
      have hshape := hs.toShape
      simp only [BC.Value.shape] at hshape
      injection hshape with hU hargs
      subst U
      have hi := hv.adt_cons_index
      subst n
      exact ⟨_, hv, .refl rfl, hs.constructor_target hD hT hw,
        fun Γ' hl => hl, fun Γ' hf => hf⟩
  | mutLoan α inner =>
      have hd := hs.mutLoan_adt_dead
      have hinner : BC.SharedSubtype D Δ.toBC Γ inner (.adt T αs' τs') :=
        .transRule (.mutLoanRight rfl rfl (.refl rfl)) hs
      obtain ⟨η, hv', hb, hr, hl, hf⟩ :=
        hv.adt_mutLoan.constructor_initial hD hT hc
          (BC.Value.WellFormed.mutLoan_iff.mp hw) (hinner.mono (BC.Ctx.Le.kill_self Γ α))
      exact ⟨.mutLoan α η, .mutLoanRight rfl hv',
        .mutLoan rfl rfl (.refl rfl) (hb.mono (BC.Ctx.Le.kill_dead hd)),
        .mutLoanDeadLeft rfl rfl hd (hr.mono (BC.Ctx.Le.kill_dead hd)),
        fun Γ' h => ⟨h.1, hl Γ' h.2⟩,
        fun Γ' h => by
          simp only [BCValueAllFrozenDeep] at h ⊢
          exact ⟨h.1, hf Γ' h.2⟩⟩
  | shrLoan α inner =>
      have hinner : BC.SharedSubtype D Δ.toBC Γ inner (.adt T αs' τs') :=
        .transRule (.shrLoanRight rfl rfl (.refl rfl)) hs
      obtain ⟨η, hv', hb, hr, hl, hf⟩ :=
        hv.adt_shrLoan.constructor_initial hD hT hc
          (BC.Value.WellFormed.shrLoan_iff.mp hw) hinner
      exact ⟨.shrLoan α η, .shrLoanRight rfl hv',
        .shrLoan rfl rfl hb, .shrLoanLeft rfl rfl hr,
        fun Γ' h => ⟨h.1, hl Γ' h.2⟩,
        fun Γ' h => by
          simp only [BCValueAllFrozenDeep] at h ⊢
          exact ⟨h.1, hf Γ' h.2⟩⟩
  | lit | var | tuple | mutBorrow | shrBorrow | box | bot | symbolic | ifThenElse =>
      simp only [sharedAdtHead, Bool.false_eq_true] at hhead
termination_by sizeOf σ
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

private def constructorChoice (T : String) (Td : BC.TypeDecl) (c : Nat) : BC.Value → Prop
  | .adt U _ _ => U = T ∧ Td.constructors.length = 1 ∧ c = 0
  | .cons U n _ _ => U = T ∧ n = c
  | .mutLoan _ v | .shrLoan _ v => constructorChoice T Td c v
  | .resLoan _ _ _ _ f => constructorChoice T Td c f
  | _ => False

private theorem constructorChoice_of_shared
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {source : BC.Value} {T : String} {Td : BC.TypeDecl} {c : Nat}
    {args fields : List BC.Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T Td) (hw : source.WellFormed D Δ)
    (h : BC.SharedSubtype D Δ Γ source (.cons T c args fields)) :
    constructorChoice T Td c source := by
  cases source with
  | adt U as ts =>
      obtain ⟨rfl, Td', hd, hone, hc, _, _⟩ := h.folded_cons_components hD hw
      cases hd.unique hT
      exact ⟨rfl, hone, hc⟩
  | cons U n ts vs =>
      obtain ⟨hU, hn, _, _⟩ := h.cons_components hD hw
      exact ⟨hU, hn⟩
  | mutLoan α v =>
      exact constructorChoice_of_shared (source := v) hD hT (BC.Value.WellFormed.mutLoan_iff.mp hw)
        (.transRule (.mutLoanRight rfl rfl (.refl rfl)) h)
  | shrLoan α v =>
      exact constructorChoice_of_shared (source := v) hD hT (BC.Value.WellFormed.shrLoan_iff.mp hw)
        (.transRule (.shrLoanRight rfl rfl (.refl rfl)) h)
  | resLoan α p current β future =>
      have hr := BC.Value.WellFormed.resLoan_iff.mp hw
      have hlower : BC.SharedSubtype D Δ (Γ.kill α) future (.resLoan α p current β future) :=
        .transRule (.mutLoanRight rfl rfl (.refl rfl))
          (.resLoanDeadRight rfl rfl (BC.LftDead.killed Γ α) hr.1 (hr.1.symm.trans hr.2.1))
      exact constructorChoice_of_shared (source := future) hD hT hr.2.2.2.2
        (.transRule hlower (h.mono (BC.Ctx.Le.kill_self Γ α)))
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | box | bot | symbolic | ifThenElse =>
      have hh := sharedAdtHead_back h rfl
      cases hh
termination_by sizeOf source
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

private theorem cons_wrap_fields
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {c : Nat} {args fields : List BC.Value}
    (wrap : BC.Value → BC.Value)
    (hwrap : ∀ v, BC.SharedSubtype D Δ Γ v (wrap v)) :
    BC.SharedSubtype D Δ Γ (.cons T c args fields) (.cons T c args (fields.map wrap)) := by
  refine .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp) ?_
  intro i hi
  simpa only [List.getElem_map] using hwrap fields[i]

private theorem constructorChoice_source
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {source : BC.Value} {T : String} {Td : BC.TypeDecl} {c : Nat}
    (hT : D.HasTypeDecl T Td) (hw : source.WellFormed D Δ)
    (hc : constructorChoice T Td c source) (hh : sharedAdtHead Γ source = true) :
    ∃ args fields, constructorFields T Td c source = some (some fields) ∧
      BC.SharedSubtype D Δ Γ source (.cons T c args fields) := by
  classical
  cases source with
  | adt U as ts =>
      obtain ⟨rfl, hone, rfl⟩ := hc
      obtain ⟨⟨Td', hd, hα, _⟩, _⟩ := BC.Value.WellFormed.adt_iff.mp hw
      cases hd.unique hT
      exact ⟨ts, Td.fieldTypes 0 as ts, by simp only [constructorFields, ↓reduceIte],
        .adtStruct rfl rfl hT hα.symm hone rfl (fun _ _ => .refl rfl)
          rfl rfl (fun _ _ => .refl rfl)⟩
  | cons U n ts vs =>
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨ts, vs, by simp only [constructorFields, ↓reduceIte], .refl rfl⟩
  | mutLoan α v =>
      have hh' : BC.LftDead Γ α ∧ sharedAdtHead Γ v = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq] using hh
      obtain ⟨args, fields, ho, hs⟩ :=
        constructorChoice_source hT (BC.Value.WellFormed.mutLoan_iff.mp hw) hc hh'.2
      refine ⟨args, fields.map (BC.Value.mutLoan α), ?_, ?_⟩
      · simp only [constructorFields, ho, Option.map_some]
      · exact .transRule (.mutLoanDeadLeft rfl rfl hh'.1 hs)
          (cons_wrap_fields _ (fun _ => .mutLoanRight rfl rfl (.refl rfl)))
  | shrLoan α v =>
      obtain ⟨args, fields, ho, hs⟩ :=
        constructorChoice_source hT (BC.Value.WellFormed.shrLoan_iff.mp hw) hc hh
      refine ⟨args, fields.map (BC.Value.shrLoan α), ?_, ?_⟩
      · simp only [constructorFields, ho, Option.map_some]
      · exact .transRule (.shrLoanLeft rfl rfl hs)
          (cons_wrap_fields _ (fun _ => .shrLoanRight rfl rfl (.refl rfl)))
  | resLoan α p current β future =>
      have hh' : BC.LftDead Γ β ∧ sharedAdtHead Γ future = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq] using hh
      have hr := BC.Value.WellFormed.resLoan_iff.mp hw
      obtain ⟨args, fields, ho, hs⟩ := constructorChoice_source hT hr.2.2.2.2 hc hh'.2
      have hactivate : BC.SharedSubtype D Δ Γ (.resLoan α p current β future) (.mutLoan β future) :=
        .transRule (.resLoan rfl rfl (.deadLe .empty) (.refl rfl)
          (.refl rfl) (.refl rfl) (.refl rfl))
          (.resLoanActivate rfl rfl .empty hr.1 (hr.1.symm.trans hr.2.1))
      refine ⟨args, fields.map (BC.Value.mutLoan β), ?_, ?_⟩
      · simp only [constructorFields, ho, Option.map_some]
      · exact .transRule hactivate
          (.transRule (.mutLoanDeadLeft rfl rfl hh'.1 hs)
            (cons_wrap_fields _ (fun _ => .mutLoanRight rfl rfl (.refl rfl))))
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | box | bot | symbolic | ifThenElse =>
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
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {source : BC.Value}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs υs fields : List BC.Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hw : (BC.Value.adt T αs τs).WellFormed D Δ)
    (hold : BC.SharedSubtype D Δ Γ source (.adt T αs τs))
    (hnew : BC.SharedSubtype D Δ Γ source (.cons T c υs fields)) :
    BC.SharedSubtype D Δ Γ source (.cons T c τs (T_d.fieldTypes c αs τs)) := by
  have hsource := (hold.wellFormed_iff hD).mpr hw
  have htarget := (hnew.wellFormed_iff hD).mp hsource
  obtain ⟨_, ⟨Td, hd, _, hc, _⟩, _⟩ := BC.Value.WellFormed.cons_iff.mp htarget
  cases hd.unique hT
  obtain ⟨args, fs, ho, hs⟩ := constructorChoice_source hT hsource
    (constructorChoice_of_shared hD hT hsource hnew) (sharedAdtHead_back hnew rfl)
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields hold T T_d c hD hT hc hsource
    (constructorFieldsSource_of_fields ho) (some fs) ho
  have hy' : ys = some (T_d.fieldTypes c αs τs) := by
    simpa only [constructorFields, ↓reduceIte, Option.some.injEq] using hy.symm
  obtain ⟨xs, hx, hfs⟩ := hfields _ hy'
  cases Option.some.inj hx
  have hws := (hs.wellFormed_iff hD).mp hsource
  have hshape : args.map BC.Value.shape = τs.map BC.Value.shape := by
    simpa only [BC.Value.shape, BC.Shape.adt.injEq, true_and] using
      hs.toShape.symm.trans hold.toShape
  have hargs := compatArgs_of_shapes (BC.Value.WellFormed.cons_iff.mp hws).1
    (BC.Value.WellFormed.adt_iff.mp hw).2 hshape
  exact .transRule hs (.cons rfl rfl hargs.length_eq
    (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
    hfs.length_eq (fun i hi => hfs.get hi (by simpa only [hfs.length_eq] using hi)))

private theorem constructorFields_cons_compare
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {source : BC.Value} {T : String} {Td : BC.TypeDecl} {c : Nat}
    {args fields sourceFields : List BC.Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T Td) (hc : c < Td.constructors.length)
    (hw : source.WellFormed D Δ)
    (ho : constructorFields T Td c source = some (some sourceFields))
    (h : BC.SharedSubtype D Δ Γ source (.cons T c args fields)) :
    List.Forall₂ (BC.SharedSubtype D Δ Γ) sourceFields fields := by
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields h T Td c hD hT hc hw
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
    {α β : Option Lifetime} {p current future : BC.Value}
    {T : String} {c : Nat} {args fields : List BC.Value}
    (hD : D.WellFormed) (hw : (BC.Value.resLoan α p current β future).WellFormed D Δ)
    (h : BC.SharedSubtype D Δ Γ (.resLoan α p current β future) (.cons T c args fields)) :
    BC.SharedSubtype D Δ Γ future (.cons T c args fields) := by
  have hwt := (h.wellFormed_iff hD).mp hw
  obtain ⟨_, ⟨Td, hT, _, hc, _⟩, _⟩ := BC.Value.WellFormed.cons_iff.mp hwt
  have hr := BC.Value.WellFormed.resLoan_iff.mp hw
  have hh : BC.LftDead Γ β ∧ sharedAdtHead Γ future = true := by
    simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq] using
      sharedAdtHead_back h rfl
  have hchoice := constructorChoice_of_shared hD hT hw h
  obtain ⟨sourceArgs, fs, ho, hs⟩ :=
    constructorChoice_source (source := future) hT hr.2.2.2.2 hchoice hh.2
  have ho' : constructorFields T Td c (.resLoan α p current β future) =
      some (some (fs.map (BC.Value.mutLoan β))) := by
    simp only [constructorFields, ho, Option.map_some]
  have hfields := constructorFields_cons_compare hD hT hc hw ho' h
  have hforward : BC.SharedSubtype D Δ Γ (.resLoan α p current β future) future :=
    .transRule
      (.resLoan rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl))
      (.transRule (.resLoanActivate rfl rfl .empty hr.1 (hr.1.symm.trans hr.2.1))
        (.mutLoanDeadLeft rfl rfl hh.1 (.refl rfl)))
  have hws := (hs.wellFormed_iff hD).mp hr.2.2.2.2
  have hshape : sourceArgs.map BC.Value.shape = args.map BC.Value.shape := by
    simpa only [BC.Value.shape, BC.Shape.adt.injEq, true_and] using
      hs.toShape.symm.trans (hforward.toShape.symm.trans h.toShape)
  have hargs := compatArgs_of_shapes (BC.Value.WellFormed.cons_iff.mp hws).1
    (BC.Value.WellFormed.cons_iff.mp hwt).1 hshape
  have hlen : fs.length = fields.length := by simpa using hfields.length_eq
  refine .transRule hs (.cons rfl rfl hargs.length_eq
    (fun i hi => hargs.get hi (by simpa only [hargs.length_eq] using hi)) hlen ?_)
  intro i hi
  have hfield := hfields.get (i := i) (by simpa using hi) (by omega)
  simp only [List.get_eq_getElem, List.getElem_map] at hfield
  exact .transRule (.mutLoanRight rfl rfl (.refl rfl)) hfield

/-- Both constructor views compare the same actual source fields, including
    the loan wrappers contributed by a reserved source. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.cons_source_fields
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {source : BC.Value}
    {T : String} {c : Nat} {args args' initialFields targetFields : List BC.Value}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (hold : BC.SharedSubtype D Δ Γ source (.cons T c args initialFields))
    (hnew : BC.SharedSubtype D Δ Γ source (.cons T c args' targetFields)) :
    ∃ sourceFields,
      List.Forall₂ (BC.SharedSubtype D Δ Γ) sourceFields initialFields ∧
      List.Forall₂ (BC.SharedSubtype D Δ Γ) sourceFields targetFields ∧
      ∀ newFields, List.Forall₂ (BC.SharedSubtype D Δ Γ) sourceFields newFields →
        BC.SharedSubtype D Δ Γ source (.cons T c args newFields) := by
  have hwi := (hold.wellFormed_iff hD).mp hw
  obtain ⟨_, ⟨Td, hT, _, hc, _⟩, _⟩ := BC.Value.WellFormed.cons_iff.mp hwi
  obtain ⟨sourceArgs, fs, ho, hs⟩ := constructorChoice_source hT hw
    (constructorChoice_of_shared hD hT hw hold) (sharedAdtHead_back hold rfl)
  have hws := (hs.wellFormed_iff hD).mp hw
  have hshape : sourceArgs.map BC.Value.shape = args.map BC.Value.shape := by
    simpa only [BC.Value.shape, BC.Shape.adt.injEq, true_and] using
      hs.toShape.symm.trans hold.toShape
  have hargs := compatArgs_of_shapes (BC.Value.WellFormed.cons_iff.mp hws).1
    (BC.Value.WellFormed.cons_iff.mp hwi).1 hshape
  refine ⟨fs, constructorFields_cons_compare hD hT hc hw ho hold,
    constructorFields_cons_compare hD hT hc hw ho hnew, ?_⟩
  intro newFields hfields
  exact .transRule hs (.cons rfl rfl hargs.length_eq
    (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
    hfields.length_eq (fun i hi => hfields.get hi (by simpa only [hfields.length_eq] using hi)))

end BorrowCheck.LLBCA

end
