module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorViewFrozen
public import BorrowCheck.Tactics.PolarityCirc
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.LLBCA

/- A proof-only partial observation. Outer None rejects a different constructor
   of the selected ADT; inner None records a non-ADT head. Loan wrappers are
   retained on each observed field, so their subtyping rules remain explicit. -/
private def constructorFields (T : String) (T_d : BC.TypeDecl) (c : Nat) :
    BC.Value → Option (Option (List BC.Value))
  | .adt U αs τs =>
      if U = T then some (some (T_d.fieldTypes c (αs.map BC.LftVar.toFree?) τs)) else some none
  | .cons U n _ fields =>
      if U = T then if n = c then some (some fields) else none else some none
  | .mutLoan α v =>
      (constructorFields T T_d c v).map (fun fs => fs.map (List.map (BC.Value.mutLoan α)))
  | .shrLoan α v =>
      (constructorFields T T_d c v).map (fun fs => fs.map (List.map (BC.Value.shrLoan α)))
  | .resLoan _ _ _ β f =>
      (constructorFields T T_d c f).map (fun fs => fs.map (List.map (BC.Value.mutLoan β)))
  | _ => some none

@[simp] private theorem map_toFree?_map_ofOpt (as : List (Option Lifetime)) :
    (as.map BC.LftVar.ofOpt).map BC.LftVar.toFree? = as := by
  simp [List.map_map, Function.comp_def]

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
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | box | bot | symbolic | adt | cons | fnPtr =>
      trivial

private theorem shared_constructorFieldsSource
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v w : BC.Value}
    (h : BC.SharedSubtype D Δ Γ v w) :
    ConstructorFieldsSource v → ConstructorFieldsSource w := by
  apply BC.SharedSubtype.recShared (t := h)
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
  case resBorrowRight =>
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
  case fnPtr =>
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
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

private theorem shared_constructorFields
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v w : BC.Value}
    (h : BC.SharedSubtype D Δ Γ v w) :
    ∀ (T : String) (T_d : BC.TypeDecl) (c : Nat),
      D.WellFormed → D.HasTypeDecl T T_d → c < T_d.constructors.length →
      v.WellFormedL D Δ → v.Closed → ConstructorFieldsSource v →
      ∀ xs, constructorFields T T_d c v = some xs →
        ∃ ys, constructorFields T T_d c w = some ys ∧ FieldsBelow D Δ Γ xs ys := by
  apply BC.SharedSubtype.recShared (t := h)
    (motive_1 := fun Γ v w _ =>
      ∀ (T : String) (T_d : BC.TypeDecl) (c : Nat),
        D.WellFormed → D.HasTypeDecl T T_d → c < T_d.constructors.length →
        v.WellFormedL D Δ → v.Closed → ConstructorFieldsSource v →
        ∀ xs, constructorFields T T_d c v = some xs →
          ∃ ys, constructorFields T T_d c w = some ys ∧ FieldsBelow D Δ Γ xs ys)
    (motive_2 := fun _ _ _ _ _ => True)
  case resLoan =>
      intro Γ v w α α' β β' p p' a a' f f' hs ht ha hb hp hc hf ihc ihf
        T Td c hD hT hc₀ hw hcl hsource xs hx
      subst hs; subst ht
      cases hfields : constructorFields T Td c f with
      | none => simp only [constructorFields, hfields, Option.map_none, reduceCtorEq] at hx
      | some fs =>
          have he : xs = fs.map (List.map (BC.Value.mutLoan β)) := by
            simpa only [constructorFields, hfields, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          simp only [BC.Value.WellFormedL] at hw
          obtain ⟨fs', he', hrel⟩ := ihf T Td c hD hT hc₀ hw.2.2.2.2 hcl.2.2.2.2 hsource fs hfields
          exact ⟨fs'.map (List.map (BC.Value.mutLoan β')),
            by simp only [constructorFields, he', Option.map_some],
            fieldsBelow_map (fun x y h => .mutLoan rfl rfl hb h) hrel⟩
  case resLoanActivate | resLoanDeadRight =>
      intros
      subst_vars
      rename_i xs hw hcl hsource hx
      exact ⟨xs, by simpa only [constructorFields] using hx, fieldsBelow_refl xs⟩
  case resBorrow =>
      intro Γ v w α α' β β' p p' f f' hs ht ha hb hp hf ihp ihf
        T Td c hD hT hc hw hcl hsource xs hx
      exact ⟨none, by simp only [ht, constructorFields], fieldsBelow_none xs⟩
  case resBorrowActivate | resBorrowRight =>
      intros
      subst_vars
      rename_i xs hw hcl hsource hx
      exact ⟨none, by simp only [constructorFields], fieldsBelow_none xs⟩
  case refl =>
      intro Γ v w he T Td c hD hT hc hw hcl hsource xs hx
      subst he
      exact ⟨xs, hx, fieldsBelow_refl xs⟩
  case transRule =>
      intro Γ v u w h₀ h₁ ih₀ ih₁ T Td c hD hT hc hw hcl hsource xs hx
      obtain ⟨ys, hy, hxy⟩ := ih₀ T Td c hD hT hc hw hcl hsource xs hx
      obtain ⟨zs, hz, hyz⟩ :=
        ih₁ T Td c hD hT hc ((h₀.wellFormedL_iff hD).mp hw) ((h₀.closed_iff hD).mp hcl)
          (shared_constructorFieldsSource h₀ hsource) ys hy
      exact ⟨zs, hz, fieldsBelow_trans hxy hyz⟩
  case mutBorrow =>
      intro Γ v w α β p p' a b he₀ he₁ hl hp hs ihp ih T Td c hD hT hc hw hcl hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelow_none xs⟩
  case shrBorrow =>
      intro Γ v w α β a b he₀ he₁ hl hs ih T Td c hD hT hc hw hcl hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelow_none xs⟩
  case box =>
      intro Γ v w a b he₀ he₁ hs ih T Td c hD hT hc hw hcl hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelow_none xs⟩
  case tuple =>
      intro Γ v w as bs he₀ he₁ hn hs ih T Td c hD hT hc hw hcl hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelow_none xs⟩
  case bot =>
      intro Γ v w a b he₀ he₁ hs T Td c hD hT hc hw hcl hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelow_none xs⟩
  case mutLoan =>
      intro Γ v w α β a b he₀ he₁ hl hs ih T Td c hD hT hc hw hcl hsource xs hx
      subst he₀; subst he₁
      cases ha : constructorFields T Td c a with
      | none => simp only [constructorFields, ha, Option.map_none, reduceCtorEq] at hx
      | some as =>
          have he : xs = as.map (List.map (BC.Value.mutLoan α)) := by
            simpa only [constructorFields, ha, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          obtain ⟨bs, hb, hab⟩ := ih T Td c hD hT hc
            (BC.Value.WellFormedL.mutLoan_iff.mp hw) hcl.2 hsource as ha
          exact ⟨bs.map (List.map (BC.Value.mutLoan β)),
            by simp only [constructorFields, hb, Option.map_some],
            fieldsBelow_map (fun x y hxy => .mutLoan rfl rfl hl hxy) hab⟩
  case shrLoan =>
      intro Γ v w α β a b he₀ he₁ hs ih T Td c hD hT hc hw hcl hsource xs hx
      subst he₀; subst he₁
      cases ha : constructorFields T Td c a with
      | none => simp only [constructorFields, ha, Option.map_none, reduceCtorEq] at hx
      | some as =>
          have he : xs = as.map (List.map (BC.Value.shrLoan α)) := by
            simpa only [constructorFields, ha, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          obtain ⟨bs, hb, hab⟩ := ih T Td c hD hT hc
            (BC.Value.WellFormedL.shrLoan_iff.mp hw) hcl.2 hsource as ha
          exact ⟨bs.map (List.map (BC.Value.shrLoan β)),
            by simp only [constructorFields, hb, Option.map_some],
            fieldsBelow_map (fun x y hxy => .shrLoan rfl rfl hxy) hab⟩
  case mutLoanDeadLeft =>
      intro Γ v w α a b he₀ he₁ hd hs ih T Td c hD hT hc hw hcl hsource xs hx
      subst he₀; subst he₁
      cases ha : constructorFields T Td c a with
      | none => simp only [constructorFields, ha, Option.map_none, reduceCtorEq] at hx
      | some as =>
          have he : xs = as.map (List.map (BC.Value.mutLoan α)) := by
            simpa only [constructorFields, ha, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          obtain ⟨bs, hb, hab⟩ := ih T Td c hD hT hc
            (BC.Value.WellFormedL.mutLoan_iff.mp hw) hcl.2 hsource as ha
          refine ⟨bs, hb, ?_⟩
          simpa using fieldsBelow_map (f := BC.Value.mutLoan α) (g := id)
            (fun x y hxy => BC.SharedSubtype.mutLoanDeadLeft rfl rfl hd hxy) hab
  case shrLoanLeft =>
      intro Γ v w α a b he₀ he₁ hs ih T Td c hD hT hc hw hcl hsource xs hx
      subst he₀; subst he₁
      cases ha : constructorFields T Td c a with
      | none => simp only [constructorFields, ha, Option.map_none, reduceCtorEq] at hx
      | some as =>
          have he : xs = as.map (List.map (BC.Value.shrLoan α)) := by
            simpa only [constructorFields, ha, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          obtain ⟨bs, hb, hab⟩ := ih T Td c hD hT hc
            (BC.Value.WellFormedL.shrLoan_iff.mp hw) hcl.2 hsource as ha
          refine ⟨bs, hb, ?_⟩
          simpa using fieldsBelow_map (f := BC.Value.shrLoan α) (g := id)
            (fun x y hxy => BC.SharedSubtype.shrLoanLeft rfl rfl hxy) hab
  case mutLoanRight =>
      intro Γ v w α a b he₀ he₁ hs ih T Td c hD hT hc hw hcl hsource xs hx
      subst he₀; subst he₁
      obtain ⟨ys, hy, hxy⟩ := ih T Td c hD hT hc hw hcl hsource xs hx
      refine ⟨ys.map (List.map (BC.Value.mutLoan α)),
        by simp only [constructorFields, hy, Option.map_some], ?_⟩
      simpa using fieldsBelow_map (f := id) (g := BC.Value.mutLoan α)
        (fun x y hxy => BC.SharedSubtype.mutLoanRight rfl rfl hxy) hxy
  case shrLoanRight =>
      intro Γ v w α a b he₀ he₁ hs ih T Td c hD hT hc hw hcl hsource xs hx
      subst he₀; subst he₁
      obtain ⟨ys, hy, hxy⟩ := ih T Td c hD hT hc hw hcl hsource xs hx
      refine ⟨ys.map (List.map (BC.Value.shrLoan α)),
        by simp only [constructorFields, hy, Option.map_some], ?_⟩
      simpa using fieldsBelow_map (f := id) (g := BC.Value.shrLoan α)
        (fun x y hxy => BC.SharedSubtype.shrLoanRight rfl rfl hxy) hxy
  case adt =>
      intro Γ v w U Ud as bs ts us he₀ he₁ hd hnα hl hnτ ht ih T Td c hD hT hc hw hcl hsource xs hx
      subst he₀; subst he₁
      by_cases hU : U = T
      · subst U
        obtain rfl := hd.unique hT
        simp only [constructorFields, ↓reduceIte, Option.some.injEq, map_toFree?_map_ofOpt] at hx
        subst xs
        have hsub : BC.SharedSubtype D Δ Γ (.adt T (as.map BC.LftVar.ofOpt) ts)
            (.adt T (bs.map BC.LftVar.ofOpt) us) :=
          .adt rfl rfl hd hnα hl hnτ ht
        have hw' := (hsub.wellFormedL_iff hD).mp hw
        obtain ⟨⟨Td₀, hd₀, _, hnt₀⟩, hargs⟩ := BC.Value.WellFormedL.adt_iff.mp hw
        obtain rfl := hd.unique hd₀
        obtain ⟨⟨Td₁, hd₁, _, hnt₁⟩, hargs'⟩ := BC.Value.WellFormedL.adt_iff.mp hw'
        obtain rfl := hd.unique hd₁
        have hcl' := (hsub.closed_iff hD).mp hcl
        simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hcl hcl'
        have hok : BC.SubstWfOk D Ud Δ ts us :=
          ⟨hD, hnt₀, hnt₁, hargs, hargs', BC.TypeDecl.sharedArgs_shape hnτ ht, hcl.2, hcl'.2⟩
        refine ⟨some (Ud.fieldTypes c bs us),
          by simp only [constructorFields, ↓reduceIte, map_toFree?_map_ofOpt], ?_⟩
        intro fs hf
        cases Option.some.inj hf
        refine ⟨_, rfl, sharedList_of_get (by simp only [BC.TypeDecl.fieldTypes, List.length_map]) ?_⟩
        exact BC.TypeDecl.fieldTypes_sharedSubtype (hD.consistent hd) (hD.wfVarianceCond hd)
          (hD.wellFormedCtors hd) hok hnα hl hnτ ht
      · exact ⟨none, by simp only [constructorFields, if_neg hU], fieldsBelow_none xs⟩
  case cons =>
      intro Γ v w U n ts us as bs he₀ he₁ hnτ ht hn hs ih T Td c hD hT hc hw hcl hsource xs hx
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
      intro Γ v w U Ud n bs ts us as fs he₀ he₁ hd hnα hnτ ht hn hf hlen hs ih T Td c hD hT hc hw hcl hsource xs hx
      subst he₀; subst he₁
      by_cases hU : U = T
      · subst U
        obtain rfl := hd.unique hT
        by_cases hn' : n = c
        · subst n; subst hf
          simp only [constructorFields, ↓reduceIte, Option.some.injEq] at hx
          subst xs
          refine ⟨some (Ud.fieldTypes c bs us),
            by simp only [constructorFields, ↓reduceIte, map_toFree?_map_ofOpt], ?_⟩
          intro fs hf
          cases Option.some.inj hf
          exact ⟨as, rfl, sharedList_of_get hlen hs⟩
        · simp only [constructorFields, ↓reduceIte, if_neg hn', reduceCtorEq] at hx
      · exact ⟨none, by simp only [constructorFields, if_neg hU], fieldsBelow_none xs⟩
  case adtStruct =>
      intro Γ v w U Ud as ts us bs fs he₀ he₁ hd hnα hone hnτ ht hf hlen hs ih T Td c hD hT hc hw hcl hsource xs hx
      subst he₀; subst he₁
      by_cases hU : U = T
      · subst U
        obtain rfl := hd.unique hT
        have hc0 : c = 0 := by omega
        subst c; subst hf
        simp only [constructorFields, ↓reduceIte, Option.some.injEq,
          map_toFree?_map_ofOpt] at hx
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
  case symbolicElim | symbolicSubtype | ifThenElse | fnPtr =>
      intros
      subst_vars
      exact ⟨none, rfl, fieldsBelow_none _⟩
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

private theorem compatArgs_of_shapes
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {xs ys : List BC.Value}
    (hx : ∀ x ∈ xs, x.WellFormedL D Δ) (hy : ∀ y ∈ ys, y.WellFormedL D Δ)
    (hxc : ∀ x ∈ xs, x.Closed) (hyc : ∀ y ∈ ys, y.Closed)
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
          exact .cons (BC.Compat.ofShapeRec (hx _ (by simp)) (hy _ (by simp))
              (hxc _ (by simp)) (hyc _ (by simp)) hs.1)
            (ih (fun x h => hx x (by simp [h])) (fun y h => hy y (by simp [h]))
              (fun x h => hxc x (by simp [h])) (fun y h => hyc y (by simp [h])) hs.2)

private theorem args_closed {τs : List BC.Value} (h : BC.Values.ClosedIn [] τs) :
    ∀ τ ∈ τs, τ.Closed :=
  BC.Values.LC_iff.mp h

/-- Genuine field transport through an arbitrary composed folded comparison.
    This conclusion does not assert header variance. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.unfold_constructor_of_subtype
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs αs' : List (Option BC.Lifetime)} {τs τs' : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length)
    (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ)
    (hcl : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).Closed) :
    BC.SharedSubtype D Δ Γ
      (.cons T c τs (T_d.fieldTypes c αs τs))
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields h T T_d c hD hT hc hw hcl trivial
    (some (T_d.fieldTypes c αs τs))
    (by simp only [constructorFields, ↓reduceIte, map_toFree?_map_ofOpt])
  have hy' : ys = some (T_d.fieldTypes c αs' τs') := by
    simpa only [constructorFields, ↓reduceIte, Option.some.injEq, map_toFree?_map_ofOpt]
      using hy.symm
  obtain ⟨xs, hx, hs⟩ := hfields _ hy'
  cases Option.some.inj hx
  have hw' := (h.wellFormedL_iff hD).mp hw
  have hcl' := (h.closed_iff hD).mp hcl
  have hshape : τs.map BC.Value.shape = τs'.map BC.Value.shape := by
    have he := h.toShape
    simp only [BC.Value.shape] at he
    injection he
  have hcargs := compatArgs_of_shapes (BC.Value.WellFormedL.adt_iff.mp hw).2
    (BC.Value.WellFormedL.adt_iff.mp hw').2 (args_closed hcl.2) (args_closed hcl'.2) hshape
  exact .cons rfl rfl hcargs.length_eq
    (fun j hj => hcargs.get hj (by simpa only [hcargs.length_eq] using hj)) hs.length_eq
    (fun k hk => hs.get hk (by simpa only [hs.length_eq] using hk))

/-- The initial header's own constructor is a common lower view, using actual
    field transport through the composed comparison rather than header inversion. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.constructor_common_refinement_of_subtype
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs αs' : List (Option BC.Lifetime)} {τs τs' : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length)
    (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ)
    (hcl : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).Closed) :
    BC.SharedSubtype D Δ Γ (.cons T c τs (T_d.fieldTypes c αs τs))
      (.adt T (αs.map BC.LftVar.ofOpt) τs) ∧
    BC.SharedSubtype D Δ Γ (.cons T c τs (T_d.fieldTypes c αs τs))
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) ∧
    (∀ Γ', (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).AllValidLifetimes Γ' →
      (BC.Value.cons T c τs (T_d.fieldTypes c αs τs)).AllValidLifetimes Γ') := by
  have hαarity : αs.length = T_d.lifetimes.length := by
    obtain ⟨⟨Td, hd, ha, _⟩, _⟩ := BC.Value.WellFormedL.adt_iff.mp hw
    obtain rfl := hT.unique hd
    simpa only [List.length_map] using ha.symm
  refine ⟨.consAdt rfl rfl hT hαarity rfl (fun _ _ => .refl rfl) hc rfl rfl
    (fun _ _ => .refl rfl), h.unfold_constructor_of_subtype hD hT hc hw hcl, ?_⟩
  intro Γ' hl
  obtain ⟨hα, hτ⟩ := BC.Value.AllValidLifetimes_adt.mp hl
  refine BC.Value.AllValidLifetimes_cons.mpr fun τ hτf => ?_
  exact BC.TypeDecl.fieldTypes_allLive hD hT
    (fun α hαm => BC.LftLiveOptV_ofOpt.mp (hα _ (List.mem_map_of_mem hαm))) hτ c hτf

/-- Keep an already selected constructor when unfolding its folded target.
    Declaration/source WF justify transport through composed header steps. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.constructor_target
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs' : List (Option BC.Lifetime)} {τs τs' fields : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.cons T c τs fields) (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hw : (BC.Value.cons T c τs fields).WellFormedL D Δ)
    (hcl : (BC.Value.cons T c τs fields).Closed) :
    BC.SharedSubtype D Δ Γ (.cons T c τs fields)
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  obtain ⟨hargs, ⟨Td, hd, hlenτ, hc, hrest⟩, hwfields⟩ := BC.Value.WellFormedL.cons_iff.mp hw
  obtain rfl := hT.unique hd
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields h T T_d c hD hT hc hw hcl trivial
    (some fields) (by simp only [constructorFields, ↓reduceIte])
  have hy' : ys = some (T_d.fieldTypes c αs' τs') := by
    simpa only [constructorFields, ↓reduceIte, Option.some.injEq, map_toFree?_map_ofOpt]
      using hy.symm
  obtain ⟨xs, hx, hs⟩ := hfields _ hy'
  cases Option.some.inj hx
  have hw' := (h.wellFormedL_iff hD).mp hw
  have hcl' := (h.closed_iff hD).mp hcl
  have hshape : τs.map BC.Value.shape = τs'.map BC.Value.shape := by
    have he := h.toShape
    simp only [BC.Value.shape] at he
    injection he
  have hcargs := compatArgs_of_shapes hargs (BC.Value.WellFormedL.adt_iff.mp hw').2
    (args_closed hcl.1) (args_closed hcl'.2) hshape
  exact .cons rfl rfl hcargs.length_eq
    (fun j hj => hcargs.get hj (by simpa only [hcargs.length_eq] using hj)) hs.length_eq
    (fun k hk => hs.get hk (by simpa only [hs.length_eq] using hk))

theorem _root_.BorrowCheck.BC.SharedSubtype.cons_components
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T U : String} {n m : Nat} {τs σs fields fields' : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.cons T n τs fields) (.cons U m σs fields'))
    (hD : D.WellFormed) (hw : (BC.Value.cons T n τs fields).WellFormedL D Δ)
    (hcl : (BC.Value.cons T n τs fields).Closed) :
    T = U ∧ n = m ∧ List.Forall₂ (BC.Compat D) τs σs ∧
      List.Forall₂ (BC.SharedSubtype D Δ Γ) fields fields' := by
  have hshape := h.toShape
  simp only [BC.Value.shape] at hshape
  injection hshape with hU hargs
  subst U
  have hw' := (h.wellFormedL_iff hD).mp hw
  obtain ⟨hτ, ⟨Td, hd, hlenτ, hn, hrest⟩, hf⟩ := BC.Value.WellFormedL.cons_iff.mp hw
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields h T Td n hD hd hn hw hcl trivial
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
  exact ⟨rfl, rfl, compatArgs_of_shapes hτ (BC.Value.WellFormedL.cons_iff.mp hw').1
    (args_closed hcl.1) (args_closed hcl'.1) hargs, hfs⟩

theorem _root_.BorrowCheck.BC.SharedSubtype.folded_cons_components
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T U : String} {n : Nat} {αs : List (Option BC.Lifetime)} {τs σs fields : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.adt T (αs.map BC.LftVar.ofOpt) τs) (.cons U n σs fields))
    (hD : D.WellFormed) (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ)
    (hcl : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).Closed) :
    T = U ∧ ∃ Td, D.HasTypeDecl T Td ∧ Td.constructors.length = 1 ∧ n = 0 ∧
      List.Forall₂ (BC.Compat D) τs σs ∧
      List.Forall₂ (BC.SharedSubtype D Δ Γ) (Td.fieldTypes 0 αs τs) fields := by
  have hshape := h.toShape
  simp only [BC.Value.shape] at hshape
  injection hshape with hU hargs
  subst U
  have hw' := (h.wellFormedL_iff hD).mp hw
  obtain ⟨hτ', ⟨Td, hd, hlenτ, hn, hrest⟩, hf⟩ := BC.Value.WellFormedL.cons_iff.mp hw'
  have hc0 : 0 < Td.constructors.length := by omega
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields h T Td 0 hD hd hc0 hw hcl trivial
    (some (Td.fieldTypes 0 αs τs))
    (by simp only [constructorFields, ↓reduceIte, map_toFree?_map_ofOpt])
  have hn0 : n = 0 := by
    by_contra hn0
    simp only [constructorFields, ↓reduceIte, if_neg hn0, reduceCtorEq] at hy
  subst n
  have hone : Td.constructors.length = 1 := by
    by_contra hne
    have hc1 : 1 < Td.constructors.length := by omega
    obtain ⟨ys₁, hy₁, _⟩ := shared_constructorFields h T Td 1 hD hd hc1 hw hcl trivial
      (some (Td.fieldTypes 1 αs τs))
      (by simp only [constructorFields, ↓reduceIte, map_toFree?_map_ofOpt])
    simp only [constructorFields, ↓reduceIte, reduceCtorEq] at hy₁
  have hy' : ys = some fields := by
    simpa only [constructorFields, ↓reduceIte, Option.some.injEq] using hy.symm
  obtain ⟨xs, hx, hfs⟩ := hfields _ hy'
  cases Option.some.inj hx
  have hcl' := (h.closed_iff hD).mp hcl
  exact ⟨rfl, Td, hd, hone, rfl,
    compatArgs_of_shapes (BC.Value.WellFormedL.adt_iff.mp hw).2 hτ'
      (args_closed hcl.2) (args_closed hcl'.1) hargs, hfs⟩

open Classical in
noncomputable def sharedAdtHead (Γ : BC.LftCtx) : BC.Value → Bool
  | .adt _ _ _ | .cons _ _ _ _ => true
  | .mutLoan α v => decide (BC.LftDead Γ (BC.LftVar.toFree? α)) && sharedAdtHead Γ v
  | .shrLoan _ v => sharedAdtHead Γ v
  | .resLoan _ _ _ β f => decide (BC.LftDead Γ (BC.LftVar.toFree? β)) && sharedAdtHead Γ f
  | _ => false

theorem sharedAdtHead_back
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v w : BC.Value}
    (h : BC.SharedSubtype D Δ Γ v w) :
    sharedAdtHead Γ w = true → sharedAdtHead Γ v = true := by
  classical
  apply BC.SharedSubtype.recShared (t := h)
    (motive_1 := fun Γ v w _ => sharedAdtHead Γ w = true → sharedAdtHead Γ v = true)
    (motive_2 := fun _ _ _ _ _ => True)
  case resLoan =>
      intro Γ v w α α' β β' p p' c c' f f' hs ht ha hb hp hc hf ihc ihf hhead
      subst hs; subst ht
      have hh : BC.LftDead Γ β' ∧ sharedAdtHead Γ f' = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq,
          BC.LftVar.toFree?_monadLift] using hhead
      have hd := BC.LftDead.leDead hh.1 hb
      simp only [sharedAdtHead, BC.LftVar.toFree?_monadLift, decide_eq_true hd, Bool.true_and, ihf hh.2]
  case resLoanActivate | resLoanDeadRight =>
      intros; subst_vars; assumption
  case resBorrow | resBorrowActivate | resBorrowRight =>
      intros; subst_vars
      rename_i hh
      simp only [sharedAdtHead, Bool.false_eq_true] at hh
  case refl => intro Γ v w he hh; simpa only [he] using hh
  case transRule => intro Γ v u w h₀ h₁ ih₀ ih₁ hh; exact ih₀ (ih₁ hh)
  case mutBorrow =>
      intro Γ v w α β p p' a b he₀ he₁ hl hp hs ihp ih hh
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
  case mutLoan =>
      intro Γ v w α β a b he₀ he₁ hl hs ih hh
      subst he₀; subst he₁
      have ht : BC.LftDead Γ β ∧ sharedAdtHead Γ b = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq,
          BC.LftVar.toFree?_monadLift] using hh
      have hd := BC.LftDead.leDead ht.1 hl
      simp only [sharedAdtHead, BC.LftVar.toFree?_monadLift, decide_eq_true hd, Bool.true_and, ih ht.2]
  case shrLoan =>
      intro Γ v w α β a b he₀ he₁ hs ih hh
      subst he₀; subst he₁
      exact ih hh
  case mutLoanDeadLeft =>
      intro Γ v w α a b he₀ he₁ hd hs ih hh
      subst he₀; subst he₁
      simp only [sharedAdtHead, BC.LftVar.toFree?_monadLift, decide_eq_true hd, Bool.true_and, ih hh]
  case shrLoanLeft =>
      intro Γ v w α a b he₀ he₁ hs ih hh
      subst he₀; subst he₁
      exact ih hh
  case mutLoanRight =>
      intro Γ v w α a b he₀ he₁ hs ih hh
      subst he₀; subst he₁
      have ht : BC.LftDead Γ α ∧ sharedAdtHead Γ b = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq,
          BC.LftVar.toFree?_monadLift] using hh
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
  case fnPtr =>
      intros
      subst_vars
      rename_i hh _
      simp only [sharedAdtHead, Bool.false_eq_true] at hh
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_adt_dead
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option BC.Lifetime} {v : BC.Value} {T : String}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α v) (.adt T αs τs)) :
    BC.LftDead Γ α := by
  have hh := sharedAdtHead_back h (by simp only [sharedAdtHead])
  have ht : BC.LftDead Γ α ∧ sharedAdtHead Γ v = true := by
    simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq, BC.LftVar.toFree?_monadLift]
      using hh
  exact ht.1

theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_cons_dead
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option BC.Lifetime} {v : BC.Value} {T : String} {n : Nat}
    {τs fields : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α v) (.cons T n τs fields)) :
    BC.LftDead Γ α := by
  have hh := sharedAdtHead_back h (by simp only [sharedAdtHead])
  have ht : BC.LftDead Γ α ∧ sharedAdtHead Γ v = true := by
    simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq, BC.LftVar.toFree?_monadLift]
      using hh
  exact ht.1

theorem _root_.BorrowCheck.BC.SharedSubtype.not_bot_adt
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v : BC.Value}
    {T : String} {αs : List (Option BC.LftVar)} {τs : List BC.Value}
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
  | lit | var | tuple | mutBorrow | shrBorrow | box | bot | symbolic | ifThenElse | fnPtr =>
      simp only [sharedAdtHead, Bool.false_eq_true] at hh

theorem SharedSubtypeVT.adt_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {αs' : List (Option Lifetime)}
    {τs τs' : List BC.Value} {vs : List Value}
    (h : SharedSubtypeVT D Δ Γ (.adt T c cons αs τs vs) (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hT : D.HasTypeDecl T T_d) :
    SharedSubtypeVT D Δ Γ (.adt T c cons αs τs vs)
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  cases h with
  | resLoanDeadRight ht => cases ht
  | resBorrowRight ht => cases ht
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv => cases hv
  | adt hv ht hd hlenα hlenτ hcompat hc hf hlen hs =>
      cases hv
      injection ht with _ hα hτ
      rw [BC.LftVar.map_ofOpt_inj] at hα
      subst hα hτ
      have heq := hd.unique hT
      cases heq
      subst hf
      exact .cons rfl rfl hlenτ hcompat hlen (fun i hi => hs i hi (by omega))
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow
  | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan
  | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
  | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
  | symbolicElim | symbolicSubtype
  | ifThenElseTrue | ifThenElseFalse | fnPtr => simp_all only [reduceCtorEq]

private def constructorChoice (T : String) (Td : BC.TypeDecl) (c : Nat) : BC.Value → Prop
  | .adt U _ _ => U = T ∧ Td.constructors.length = 1 ∧ c = 0
  | .cons U n _ _ => U = T ∧ n = c
  | .mutLoan _ v | .shrLoan _ v => constructorChoice T Td c v
  | .resLoan _ _ _ _ f => constructorChoice T Td c f
  | _ => False

/-- The constructor choice is reflected backwards along shared subtyping,
    independently of the lifetimes involved. -/
private theorem constructorChoice_back
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v w : BC.Value}
    (h : BC.SharedSubtype D Δ Γ v w) :
    ∀ (T : String) (Td : BC.TypeDecl) (c : Nat), D.HasTypeDecl T Td →
      constructorChoice T Td c w → constructorChoice T Td c v := by
  apply BC.SharedSubtype.recShared (t := h)
    (motive_1 := fun _ v w _ => ∀ (T : String) (Td : BC.TypeDecl) (c : Nat),
      D.HasTypeDecl T Td → constructorChoice T Td c w → constructorChoice T Td c v)
    (motive_2 := fun _ _ _ _ _ => True)
  case refl =>
      intro Γ v w he T Td c hT hc
      simpa only [he] using hc
  case transRule =>
      intro Γ v u w h₀ h₁ ih₀ ih₁ T Td c hT hc
      exact ih₀ T Td c hT (ih₁ T Td c hT hc)
  case resLoan =>
      intro Γ v w α α' β β' p p' c c' f f' hs ht ha hb hp hc hf ihc ihf T Td k hT hk
      subst hs; subst ht
      simp only [constructorChoice] at hk ⊢
      exact ihf T Td k hT hk
  case resLoanActivate | resLoanDeadRight =>
      intros
      subst_vars
      rename_i hc
      simpa only [constructorChoice] using hc
  case mutLoanDeadLeft | shrLoanLeft =>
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
  case mutLoanRight | shrLoanRight =>
      intros
      subst_vars
      rename_i ih T Td c hT hc
      simp only [constructorChoice] at hc ⊢
      exact ih T Td c hT hc
  case adt =>
      intro Γ v w U Ud as bs ts us he₀ he₁ hd hnα hl hnτ ht ih T Td c hT hc
      subst he₀; subst he₁
      exact hc
  case cons =>
      intro Γ v w U n ts us as bs he₀ he₁ hnτ ht hn hs ih T Td c hT hc
      subst he₀; subst he₁
      exact hc
  case consAdt =>
      intro Γ v w U Ud n bs ts us as fs he₀ he₁ hd hnα hnτ ht hn hf hlen hs ih T Td c hT hc
      subst he₀; subst he₁
      obtain ⟨rfl, hone, rfl⟩ := hc
      cases hd.unique hT
      exact ⟨rfl, by omega⟩
  case adtStruct =>
      intro Γ v w U Ud as ts us bs fs he₀ he₁ hd hnα hone hnτ ht hf hlen hs ih T Td c hT hc
      subst he₀; subst he₁
      obtain ⟨rfl, rfl⟩ := hc
      cases hd.unique hT
      exact ⟨rfl, hone, rfl⟩
  case resBorrow | resBorrowActivate | resBorrowRight | mutBorrow | shrBorrow | box | tuple
      | bot | symbolicElim | symbolicSubtype | ifThenElse =>
      intros
      subst_vars
      rename_i hc
      simp only [constructorChoice] at hc
  case fnPtr =>
      intros
      subst_vars
      rename_i hc _
      simp only [constructorChoice] at hc
  case literalValue =>
      intros
      subst_vars
      rename_i hc
      simp only [BC.Literal.Val.toType, constructorChoice] at hc
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

private theorem constructorChoice_of_shared
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {source : BC.Value} {T : String} {Td : BC.TypeDecl} {c : Nat}
    {args fields : List BC.Value} (hT : D.HasTypeDecl T Td)
    (h : BC.SharedSubtype D Δ Γ source (.cons T c args fields)) :
    constructorChoice T Td c source :=
  constructorChoice_back h T Td c hT ⟨rfl, rfl⟩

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
    (hT : D.HasTypeDecl T Td) (hw : source.WellFormedL D Δ) (hcl : source.Closed)
    (hc : constructorChoice T Td c source) (hh : sharedAdtHead Γ source = true) :
    ∃ args fields, constructorFields T Td c source = some (some fields) ∧
      BC.SharedSubtype D Δ Γ source (.cons T c args fields) := by
  classical
  cases source with
  | adt U as ts =>
      obtain ⟨rfl, hone, rfl⟩ := hc
      obtain ⟨as, rfl⟩ := BC.LftVar.exists_map_ofOpt_of_closed hcl.1
      obtain ⟨⟨Td', hd, hα, _⟩, _⟩ := BC.Value.WellFormedL.adt_iff.mp hw
      cases hd.unique hT
      exact ⟨ts, Td.fieldTypes 0 as ts,
        by simp only [constructorFields, ↓reduceIte, map_toFree?_map_ofOpt],
        .adtStruct rfl rfl hT (by simpa only [List.length_map] using hα.symm) hone rfl
          (fun _ _ => .refl rfl) rfl rfl (fun _ _ => .refl rfl)⟩
  | cons U n ts vs =>
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨ts, vs, by simp only [constructorFields, ↓reduceIte], .refl rfl⟩
  | mutLoan α v =>
      obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hcl.1
      have hh' : BC.LftDead Γ α ∧ sharedAdtHead Γ v = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq,
          BC.LftVar.toFree?_monadLift] using hh
      obtain ⟨args, fields, ho, hs⟩ :=
        constructorChoice_source hT (BC.Value.WellFormedL.mutLoan_iff.mp hw) hcl.2 hc hh'.2
      refine ⟨args, fields.map (BC.Value.mutLoan α), ?_, ?_⟩
      · simp only [constructorFields, ho, Option.map_some]
      · exact .transRule (.mutLoanDeadLeft rfl rfl hh'.1 hs)
          (cons_wrap_fields _ (fun _ => .mutLoanRight rfl rfl (.refl rfl)))
  | shrLoan α v =>
      obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hcl.1
      obtain ⟨args, fields, ho, hs⟩ :=
        constructorChoice_source hT (BC.Value.WellFormedL.shrLoan_iff.mp hw) hcl.2 hc hh
      refine ⟨args, fields.map (BC.Value.shrLoan α), ?_, ?_⟩
      · simp only [constructorFields, ho, Option.map_some]
      · exact .transRule (.shrLoanLeft rfl rfl hs)
          (cons_wrap_fields _ (fun _ => .shrLoanRight rfl rfl (.refl rfl)))
  | resLoan α p current β future =>
      obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hcl.1
      obtain ⟨β, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hcl.2.2.2.1
      have hh' : BC.LftDead Γ β ∧ sharedAdtHead Γ future = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq,
          BC.LftVar.toFree?_monadLift] using hh
      have hr := BC.Value.WellFormedL.resLoan_iff.mp hw
      obtain ⟨args, fields, ho, hs⟩ :=
        constructorChoice_source hT hr.2.2.2.2 hcl.2.2.2.2 hc hh'.2
      have hactivate : BC.SharedSubtype D Δ Γ (.resLoan α p current β future) (.mutLoan β future) :=
        .transRule (.resLoan rfl rfl (.deadLe .empty) (.refl rfl)
          (.refl rfl) (.refl rfl) (.refl rfl))
          (.resLoanActivate rfl rfl .empty hr.1 (hr.1.symm.trans hr.2.1))
      refine ⟨args, fields.map (BC.Value.mutLoan β), ?_, ?_⟩
      · simp only [constructorFields, ho, Option.map_some]
      · exact .transRule hactivate
          (.transRule (.mutLoanDeadLeft rfl rfl hh'.1 hs)
            (cons_wrap_fields _ (fun _ => .mutLoanRight rfl rfl (.refl rfl))))
  | lit | var | tuple | mutBorrow | shrBorrow | resBorrow | box | bot | symbolic | ifThenElse | fnPtr =>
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
    {αs : List (Option BC.Lifetime)} {τs υs fields : List BC.Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ)
    (hcl : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).Closed)
    (hold : BC.SharedSubtype D Δ Γ source (.adt T (αs.map BC.LftVar.ofOpt) τs))
    (hnew : BC.SharedSubtype D Δ Γ source (.cons T c υs fields)) :
    BC.SharedSubtype D Δ Γ source (.cons T c τs (T_d.fieldTypes c αs τs)) := by
  have hsource := (hold.wellFormedL_iff hD).mpr hw
  have hscl := (hold.closed_iff hD).mpr hcl
  have htarget := (hnew.wellFormedL_iff hD).mp hsource
  obtain ⟨_, ⟨Td, hd, _, hc, _⟩, _⟩ := BC.Value.WellFormedL.cons_iff.mp htarget
  cases hd.unique hT
  obtain ⟨args, fs, ho, hs⟩ := constructorChoice_source hT hsource hscl
    (constructorChoice_of_shared hT hnew) (sharedAdtHead_back hnew rfl)
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields hold T T_d c hD hT hc hsource hscl
    (constructorFieldsSource_of_fields ho) (some fs) ho
  have hy' : ys = some (T_d.fieldTypes c αs τs) := by
    simpa only [constructorFields, ↓reduceIte, Option.some.injEq, map_toFree?_map_ofOpt]
      using hy.symm
  obtain ⟨xs, hx, hfs⟩ := hfields _ hy'
  cases Option.some.inj hx
  have hws := (hs.wellFormedL_iff hD).mp hsource
  have hwcl := (hs.closed_iff hD).mp hscl
  have hshape : args.map BC.Value.shape = τs.map BC.Value.shape := by
    simpa only [BC.Value.shape, BC.Shape.adt.injEq, true_and] using
      hs.toShape.symm.trans hold.toShape
  have hargs := compatArgs_of_shapes (BC.Value.WellFormedL.cons_iff.mp hws).1
    (BC.Value.WellFormedL.adt_iff.mp hw).2 (args_closed hwcl.1) (args_closed hcl.2) hshape
  exact .transRule hs (.cons rfl rfl hargs.length_eq
    (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
    hfs.length_eq (fun i hi => hfs.get hi (by simpa only [hfs.length_eq] using hi)))

private theorem constructorFields_cons_compare
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {source : BC.Value} {T : String} {Td : BC.TypeDecl} {c : Nat}
    {args fields sourceFields : List BC.Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T Td) (hc : c < Td.constructors.length)
    (hw : source.WellFormedL D Δ) (hcl : source.Closed)
    (ho : constructorFields T Td c source = some (some sourceFields))
    (h : BC.SharedSubtype D Δ Γ source (.cons T c args fields)) :
    List.Forall₂ (BC.SharedSubtype D Δ Γ) sourceFields fields := by
  obtain ⟨ys, hy, hfields⟩ := shared_constructorFields h T Td c hD hT hc hw hcl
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
    {α β : Option BC.LftVar} {p current future : BC.Value}
    {T : String} {c : Nat} {args fields : List BC.Value}
    (hD : D.WellFormed) (hw : (BC.Value.resLoan α p current β future).WellFormedL D Δ)
    (hcl : (BC.Value.resLoan α p current β future).Closed)
    (h : BC.SharedSubtype D Δ Γ (.resLoan α p current β future) (.cons T c args fields)) :
    BC.SharedSubtype D Δ Γ future (.cons T c args fields) := by
  obtain ⟨α, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hcl.1
  obtain ⟨β, rfl⟩ := BC.LftVar.exists_monadLift_of_closed hcl.2.2.2.1
  have hwt := (h.wellFormedL_iff hD).mp hw
  have hclt := (h.closed_iff hD).mp hcl
  obtain ⟨_, ⟨Td, hT, _, hc, _⟩, _⟩ := BC.Value.WellFormedL.cons_iff.mp hwt
  have hr := BC.Value.WellFormedL.resLoan_iff.mp hw
  have hh : BC.LftDead Γ β ∧ sharedAdtHead Γ future = true := by
    simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq,
      BC.LftVar.toFree?_monadLift] using sharedAdtHead_back h rfl
  have hchoice := constructorChoice_of_shared hT h
  obtain ⟨sourceArgs, fs, ho, hs⟩ :=
    constructorChoice_source (source := future) hT hr.2.2.2.2 hcl.2.2.2.2 hchoice hh.2
  have ho' : constructorFields T Td c (.resLoan ↑α p current ↑β future) =
      some (some (fs.map (BC.Value.mutLoan ↑β))) := by
    simp only [constructorFields, ho, Option.map_some]
  have hfields := constructorFields_cons_compare hD hT hc hw hcl ho' h
  have hforward : BC.SharedSubtype D Δ Γ (.resLoan α p current β future) future :=
    .transRule
      (.resLoan rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl))
      (.transRule (.resLoanActivate rfl rfl .empty hr.1 (hr.1.symm.trans hr.2.1))
        (.mutLoanDeadLeft rfl rfl hh.1 (.refl rfl)))
  have hws := (hs.wellFormedL_iff hD).mp hr.2.2.2.2
  have hwcl := (hs.closed_iff hD).mp hcl.2.2.2.2
  have hshape : sourceArgs.map BC.Value.shape = args.map BC.Value.shape := by
    simpa only [BC.Value.shape, BC.Shape.adt.injEq, true_and] using
      hs.toShape.symm.trans (hforward.toShape.symm.trans h.toShape)
  have hargs := compatArgs_of_shapes (BC.Value.WellFormedL.cons_iff.mp hws).1
    (BC.Value.WellFormedL.cons_iff.mp hwt).1 (args_closed hwcl.1) (args_closed hclt.1) hshape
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
    (hD : D.WellFormed) (hw : source.WellFormedL D Δ) (hcl : source.Closed)
    (hold : BC.SharedSubtype D Δ Γ source (.cons T c args initialFields))
    (hnew : BC.SharedSubtype D Δ Γ source (.cons T c args' targetFields)) :
    ∃ sourceFields,
      List.Forall₂ (BC.SharedSubtype D Δ Γ) sourceFields initialFields ∧
      List.Forall₂ (BC.SharedSubtype D Δ Γ) sourceFields targetFields ∧
      ∀ newFields, List.Forall₂ (BC.SharedSubtype D Δ Γ) sourceFields newFields →
        BC.SharedSubtype D Δ Γ source (.cons T c args newFields) := by
  have hwi := (hold.wellFormedL_iff hD).mp hw
  obtain ⟨_, ⟨Td, hT, _, hc, _⟩, _⟩ := BC.Value.WellFormedL.cons_iff.mp hwi
  obtain ⟨sourceArgs, fs, ho, hs⟩ := constructorChoice_source hT hw hcl
    (constructorChoice_of_shared hT hold) (sharedAdtHead_back hold rfl)
  have hws := (hs.wellFormedL_iff hD).mp hw
  have hwcl := (hs.closed_iff hD).mp hcl
  have hicl := (hold.closed_iff hD).mp hcl
  have hshape : sourceArgs.map BC.Value.shape = args.map BC.Value.shape := by
    simpa only [BC.Value.shape, BC.Shape.adt.injEq, true_and] using
      hs.toShape.symm.trans hold.toShape
  have hargs := compatArgs_of_shapes (BC.Value.WellFormedL.cons_iff.mp hws).1
    (BC.Value.WellFormedL.cons_iff.mp hwi).1 (args_closed hwcl.1) (args_closed hicl.1) hshape
  refine ⟨fs, constructorFields_cons_compare hD hT hc hw hcl ho hold,
    constructorFields_cons_compare hD hT hc hw hcl ho hnew, ?_⟩
  intro newFields hfields
  exact .transRule hs (.cons rfl rfl hargs.length_eq
    (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
    hfields.length_eq (fun i hi => hfields.get hi (by simpa only [hfields.length_eq] using hi)))

/-! ### The constructor analysis under the mixed shared subtyping `⊢_G ≤ˢ`

The mixed port of the analysis above (`shared_constructorFields` and the lemmas built on it):
the induction runs on `SharedSubtypeMixed`, whose lifetime skeleton is read in `Γ` exactly as
BC's, so every step is its BC twin; function pointers are never constructor heads. -/

private abbrev FieldsBelowM (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (G : Finset Lifetime) (ε : Polarity)
    (xs ys : Option (List BC.Value)) : Prop :=
  ∀ bs, ys = some bs → ∃ as, xs = some as ∧ List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) as bs

private theorem sharedListM_refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset Lifetime} {ε : Polarity} (xs : List BC.Value) :
    List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (.refl rfl) ih

private theorem sharedListM_trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset Lifetime} {ε : Polarity} {xs ys zs : List BC.Value}
    (h : List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) xs ys)
    (h' : List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) ys zs) :
    List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) xs zs := by
  induction h generalizing zs with
  | nil => cases h'; exact .nil
  | cons h hs ih =>
      cases h' with
      | cons h' hs' => exact .cons (.transRule h h') (ih hs')

private theorem sharedListM_map {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G : Finset Lifetime} {ε : Polarity} {xs ys : List BC.Value} {f g : BC.Value → BC.Value}
    (hfg : ∀ x y, SharedSubtypeMixed D Δ Γ G ε x y → SharedSubtypeMixed D Δ Γ' G ε (f x) (g y))
    (h : List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) xs ys) :
    List.Forall₂ (SharedSubtypeMixed D Δ Γ' G ε) (xs.map f) (ys.map g) := by
  induction h with
  | nil => exact .nil
  | cons h hs ih => exact .cons (hfg _ _ h) ih

private theorem fieldsBelowM_none {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset Lifetime} {ε : Polarity} (xs : Option (List BC.Value)) : FieldsBelowM D Δ Γ G ε xs none := by
  intro bs hb
  cases hb

private theorem fieldsBelowM_refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset Lifetime} {ε : Polarity} (xs : Option (List BC.Value)) : FieldsBelowM D Δ Γ G ε xs xs := by
  intro bs hb
  exact ⟨bs, hb, sharedListM_refl bs⟩

private theorem fieldsBelowM_trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset Lifetime} {ε : Polarity} {xs ys zs : Option (List BC.Value)}
    (h : FieldsBelowM D Δ Γ G ε xs ys) (h' : FieldsBelowM D Δ Γ G ε ys zs) :
    FieldsBelowM D Δ Γ G ε xs zs := by
  intro cs hc
  obtain ⟨bs, hb, hbc⟩ := h' cs hc
  obtain ⟨as, ha, hab⟩ := h bs hb
  exact ⟨as, ha, sharedListM_trans hab hbc⟩

private theorem fieldsBelowM_map {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G : Finset Lifetime} {ε : Polarity} {xs ys : Option (List BC.Value)} {f g : BC.Value → BC.Value}
    (hfg : ∀ x y, SharedSubtypeMixed D Δ Γ G ε x y → SharedSubtypeMixed D Δ Γ' G ε (f x) (g y))
    (h : FieldsBelowM D Δ Γ G ε xs ys) :
    FieldsBelowM D Δ Γ' G ε (xs.map (List.map f)) (ys.map (List.map g)) := by
  cases ys with
  | none => exact fieldsBelowM_none _
  | some ys =>
      obtain ⟨xs, rfl, hxy⟩ := h ys rfl
      intro zs hz
      cases Option.some.inj hz
      exact ⟨xs.map f, rfl, sharedListM_map hfg hxy⟩

private theorem sharedListM_of_get {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset Lifetime} {ε : Polarity} {xs ys : List BC.Value} (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), SharedSubtypeMixed D Δ Γ G ε xs[i] ys[i]) :
    List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) xs ys := by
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

private theorem sharedM_constructorFieldsSource
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity} {v w : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε v w) :
    ConstructorFieldsSource v → ConstructorFieldsSource w := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun _ _ ε v w _ => ConstructorFieldsSource v → ConstructorFieldsSource w)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h
  case refl =>
      intros; rename_i Γ G ε v w he hs
      subst he
      exact hs
  case transRule =>
      intros; rename_i Γ G ε v u w h₀ h₁ ih₀ ih₁ hs
      exact ih₁ (ih₀ hs)
  case literalValue =>
      intros
      subst_vars
      simp only [BC.Literal.Val.toType, ConstructorFieldsSource]
  case mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight | box | tuple
    | bot | adt | cons | consAdt | adtStruct | fnPtr | fnPtrPos | fnPtrLink | fnPtrNegKill | fnPtrNegLocal
    | symbolicElim | symbolicSubtype =>
      intros
      subst_vars
      trivial
  case mutLoan =>
      intros; rename_i Γ G ε v w α β a b he₀ he₁ hl h ih hs
      subst he₀; subst he₁
      exact ih hs
  case shrLoan =>
      intros; rename_i Γ G ε v w α β a b he₀ he₁ h ih hs
      subst he₀; subst he₁
      exact ih hs
  case resLoan =>
      intros; rename_i Γ G ε v w α α' β β' p p' a a' f f' he₀ he₁ ha hb hp hc hf ihc ihf hs
      subst he₀; subst he₁
      exact ihf hs
  case resLoanActivate | resLoanDeadRight =>
      intros
      subst_vars
      assumption
  case mutLoanDeadLeft =>
      intros; rename_i Γ G ε v w α a b he₀ he₁ hd h ih hs
      subst he₀; subst he₁
      exact ih hs
  case shrLoanLeft =>
      intros; rename_i Γ G ε v w α a b he₀ he₁ h ih hs
      subst he₀; subst he₁
      exact ih hs
  case mutLoanRight =>
      intros; rename_i Γ G ε v w α a b he₀ he₁ h ih hs
      subst he₀; subst he₁
      exact ih hs
  case shrLoanRight =>
      intros; rename_i Γ G ε v w α a b he₀ he₁ h ih hs
      subst he₀; subst he₁
      exact ih hs
  case ifThenElse =>
      intros
      subst_vars
      contradiction
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

/-- Variance-indexed mixed shared subtyping relates types of the same shape, at every
    polarity. -/
private theorem sharedMixedV_toShapePol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset Lifetime} {ε : Polarity} {p : BC.Variance} {τ τ' : BC.Value}
    (h : SharedSubtypeMixedV D Δ Γ G ε p τ τ') : τ.shape = τ'.shape := by
  cases h with
  | covariant h => exact h.pkill.toShape
  | contravariant h => exact h.pkill.toShape.symm
  | invariant h _ => exact h.pkill.toShape

private theorem sharedM_constructorFields
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity} {v w : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε v w) :
    ∀ (T : String) (T_d : BC.TypeDecl) (c : Nat),
      D.WellFormed → (∀ Γ_b, ε ≠ .pos Γ_b) → D.HasTypeDecl T T_d → c < T_d.constructors.length →
      v.WellFormedL D Δ.toBC → v.Closed → ConstructorFieldsSource v →
      ∀ xs, constructorFields T T_d c v = some xs →
        ∃ ys, constructorFields T T_d c w = some ys ∧ FieldsBelowM D Δ Γ G ε xs ys := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε v w _ => 
      ∀ (T : String) (T_d : BC.TypeDecl) (c : Nat),
        D.WellFormed → (∀ Γ_b, ε ≠ .pos Γ_b) → D.HasTypeDecl T T_d → c < T_d.constructors.length →
        v.WellFormedL D Δ.toBC → v.Closed → ConstructorFieldsSource v →
        ∀ xs, constructorFields T T_d c v = some xs →
          ∃ ys, constructorFields T T_d c w = some ys ∧ FieldsBelowM D Δ Γ G ε xs ys)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h
  case resLoan =>
      intros; rename_i Γ G ε v w α α' β β' p p' a a' f f' hs ht ha hb hp hc hf ihc ihf
        T Td c hD hεp hT hc₀ hw hcl hsource xs hx
      subst hs; subst ht
      cases hfields : constructorFields T Td c f with
      | none => simp only [constructorFields, hfields, Option.map_none, reduceCtorEq] at hx
      | some fs =>
          have he : xs = fs.map (List.map (BC.Value.mutLoan β)) := by
            simpa only [constructorFields, hfields, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          simp only [BC.Value.WellFormedL] at hw
          obtain ⟨fs', he', hrel⟩ := ihf T Td c hD hεp hT hc₀ hw.2.2.2.2 hcl.2.2.2.2 hsource fs hfields
          exact ⟨fs'.map (List.map (BC.Value.mutLoan β')),
            by simp only [constructorFields, he', Option.map_some],
            fieldsBelowM_map (fun x y h => .mutLoan rfl rfl hb h) hrel⟩
  case resLoanActivate | resLoanDeadRight =>
      intros
      subst_vars
      rename_i xs hw hcl hsource hx
      exact ⟨xs, by simpa only [constructorFields] using hx, fieldsBelowM_refl xs⟩
  case resBorrow =>
      intros; rename_i Γ G ε v w α α' β β' p p' f f' hs ht ha hb hp hf ihp ihf
        T Td c hD hεp hT hc hw hcl hsource xs hx
      exact ⟨none, by simp only [ht, constructorFields], fieldsBelowM_none xs⟩
  case resBorrowActivate | resBorrowRight =>
      intros
      subst_vars
      rename_i xs hw hcl hsource hx
      exact ⟨none, by simp only [constructorFields], fieldsBelowM_none xs⟩
  case refl =>
      intros; rename_i Γ G ε v w he T Td c hD hεp hT hc hw hcl hsource xs hx
      subst he
      exact ⟨xs, hx, fieldsBelowM_refl xs⟩
  case transRule =>
      intros; rename_i Γ G ε v u w h₀ h₁ ih₀ ih₁ T Td c hD hεp hT hc hw hcl hsource xs hx
      obtain ⟨ys, hy, hxy⟩ := ih₀ T Td c hD hεp hT hc hw hcl hsource xs hx
      obtain ⟨zs, hz, hyz⟩ :=
        ih₁ T Td c hD hεp hT hc ((h₀.pkill.wellFormedL_iff hD).mp hw) ((h₀.pkill.closed_iff hD).mp hcl)
          (sharedM_constructorFieldsSource h₀ hsource) ys hy
      exact ⟨zs, hz, fieldsBelowM_trans hxy hyz⟩
  case mutBorrow =>
      intros; rename_i Γ G ε v w α β p p' a b he₀ he₁ hl hp hs ihp ih T Td c hD hεp hT hc hw hcl hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelowM_none xs⟩
  case shrBorrow =>
      intros; rename_i Γ G ε v w α β a b he₀ he₁ hl hs ih T Td c hD hεp hT hc hw hcl hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelowM_none xs⟩
  case box =>
      intros; rename_i Γ G ε v w a b he₀ he₁ hs ih T Td c hD hεp hT hc hw hcl hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelowM_none xs⟩
  case tuple =>
      intros; rename_i Γ G ε v w as bs he₀ he₁ hn hs ih T Td c hD hεp hT hc hw hcl hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelowM_none xs⟩
  case bot =>
      intros; rename_i Γ G ε v w a b he₀ he₁ hs T Td c hD hεp hT hc hw hcl hsource xs hx
      exact ⟨none, by simp only [he₁, constructorFields], fieldsBelowM_none xs⟩
  case mutLoan =>
      intros; rename_i Γ G ε v w α β a b he₀ he₁ hl hs ih T Td c hD hεp hT hc hw hcl hsource xs hx
      subst he₀; subst he₁
      cases ha : constructorFields T Td c a with
      | none => simp only [constructorFields, ha, Option.map_none, reduceCtorEq] at hx
      | some as =>
          have he : xs = as.map (List.map (BC.Value.mutLoan α)) := by
            simpa only [constructorFields, ha, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          obtain ⟨bs, hb, hab⟩ := ih T Td c hD hεp hT hc
            (BC.Value.WellFormedL.mutLoan_iff.mp hw) hcl.2 hsource as ha
          exact ⟨bs.map (List.map (BC.Value.mutLoan β)),
            by simp only [constructorFields, hb, Option.map_some],
            fieldsBelowM_map (fun x y hxy => .mutLoan rfl rfl hl hxy) hab⟩
  case shrLoan =>
      intros; rename_i Γ G ε v w α β a b he₀ he₁ hs ih T Td c hD hεp hT hc hw hcl hsource xs hx
      subst he₀; subst he₁
      cases ha : constructorFields T Td c a with
      | none => simp only [constructorFields, ha, Option.map_none, reduceCtorEq] at hx
      | some as =>
          have he : xs = as.map (List.map (BC.Value.shrLoan α)) := by
            simpa only [constructorFields, ha, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          obtain ⟨bs, hb, hab⟩ := ih T Td c hD hεp hT hc
            (BC.Value.WellFormedL.shrLoan_iff.mp hw) hcl.2 hsource as ha
          exact ⟨bs.map (List.map (BC.Value.shrLoan β)),
            by simp only [constructorFields, hb, Option.map_some],
            fieldsBelowM_map (fun x y hxy => .shrLoan rfl rfl hxy) hab⟩
  case mutLoanDeadLeft =>
      intros; rename_i Γ G ε v w α a b he₀ he₁ hd hs ih T Td c hD hεp hT hc hw hcl hsource xs hx
      subst he₀; subst he₁
      cases ha : constructorFields T Td c a with
      | none => simp only [constructorFields, ha, Option.map_none, reduceCtorEq] at hx
      | some as =>
          have he : xs = as.map (List.map (BC.Value.mutLoan α)) := by
            simpa only [constructorFields, ha, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          obtain ⟨bs, hb, hab⟩ := ih T Td c hD hεp hT hc
            (BC.Value.WellFormedL.mutLoan_iff.mp hw) hcl.2 hsource as ha
          refine ⟨bs, hb, ?_⟩
          simpa using fieldsBelowM_map (f := BC.Value.mutLoan α) (g := id)
            (fun x y hxy => SharedSubtypeMixed.mutLoanDeadLeft rfl rfl hd hxy) hab
  case shrLoanLeft =>
      intros; rename_i Γ G ε v w α a b he₀ he₁ hs ih T Td c hD hεp hT hc hw hcl hsource xs hx
      subst he₀; subst he₁
      cases ha : constructorFields T Td c a with
      | none => simp only [constructorFields, ha, Option.map_none, reduceCtorEq] at hx
      | some as =>
          have he : xs = as.map (List.map (BC.Value.shrLoan α)) := by
            simpa only [constructorFields, ha, Option.map_some, Option.some.injEq] using hx.symm
          subst xs
          obtain ⟨bs, hb, hab⟩ := ih T Td c hD hεp hT hc
            (BC.Value.WellFormedL.shrLoan_iff.mp hw) hcl.2 hsource as ha
          refine ⟨bs, hb, ?_⟩
          simpa using fieldsBelowM_map (f := BC.Value.shrLoan α) (g := id)
            (fun x y hxy => SharedSubtypeMixed.shrLoanLeft rfl rfl hxy) hab
  case mutLoanRight =>
      intros; rename_i Γ G ε v w α a b he₀ he₁ hs ih T Td c hD hεp hT hc hw hcl hsource xs hx
      subst he₀; subst he₁
      obtain ⟨ys, hy, hxy⟩ := ih T Td c hD hεp hT hc hw hcl hsource xs hx
      refine ⟨ys.map (List.map (BC.Value.mutLoan α)),
        by simp only [constructorFields, hy, Option.map_some], ?_⟩
      simpa using fieldsBelowM_map (f := id) (g := BC.Value.mutLoan α)
        (fun x y hxy => SharedSubtypeMixed.mutLoanRight rfl rfl hxy) hxy
  case shrLoanRight =>
      intros; rename_i Γ G ε v w α a b he₀ he₁ hs ih T Td c hD hεp hT hc hw hcl hsource xs hx
      subst he₀; subst he₁
      obtain ⟨ys, hy, hxy⟩ := ih T Td c hD hεp hT hc hw hcl hsource xs hx
      refine ⟨ys.map (List.map (BC.Value.shrLoan α)),
        by simp only [constructorFields, hy, Option.map_some], ?_⟩
      simpa using fieldsBelowM_map (f := id) (g := BC.Value.shrLoan α)
        (fun x y hxy => SharedSubtypeMixed.shrLoanRight rfl rfl hxy) hxy
  case adt =>
      intros; rename_i Γ G ε v w U Ud as bs ts us he₀ he₁ hd hnα hnτ hl ht hbc ih T Td c hD hεp hT hc hw hcl hsource
        xs hx
      subst he₀; subst he₁
      by_cases hU : U = T
      · subst U
        obtain rfl := hd.unique hT
        simp only [constructorFields, ↓reduceIte, Option.some.injEq, map_toFree?_map_ofOpt] at hx
        subst xs
        have hsub : SharedSubtypeMixed D Δ Γ G ε (.adt T (as.map BC.LftVar.ofOpt) ts)
            (.adt T (bs.map BC.LftVar.ofOpt) us) :=
          .adt rfl rfl hd hnα hnτ hl ht hbc
        have hw' := (hsub.pkill.wellFormedL_iff hD).mp hw
        obtain ⟨⟨Td₀, hd₀, _, hnt₀⟩, hargs⟩ := BC.Value.WellFormedL.adt_iff.mp hw
        obtain rfl := hd.unique hd₀
        obtain ⟨⟨Td₁, hd₁, _, hnt₁⟩, hargs'⟩ := BC.Value.WellFormedL.adt_iff.mp hw'
        obtain rfl := hd.unique hd₁
        have hcl' := (hsub.pkill.closed_iff hD).mp hcl
        simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hcl hcl'
        have hshape : ts.map BC.Value.shape = us.map BC.Value.shape := by
          refine List.ext_getElem (by simpa using hnτ) fun j hj _ => ?_
          simp only [List.length_map] at hj
          simp only [List.getElem_map]
          exact sharedMixedV_toShapePol (ht j hj)
        have hok : BC.SubstWfOk D Ud Δ.toBC ts us :=
          ⟨hD, hnt₀, hnt₁, hargs, hargs', hshape, hcl.2, hcl'.2⟩
        refine ⟨some (Ud.fieldTypes c bs us),
          by simp only [constructorFields, ↓reduceIte, map_toFree?_map_ofOpt], ?_⟩
        intro fs hf
        cases Option.some.inj hf
        refine ⟨_, rfl, sharedListM_of_get
          (by simp only [BC.TypeDecl.fieldTypes, List.length_map]) ?_⟩
        by_cases hεc : ε = .circ
        · subst hεc
          exact BC.TypeDecl.fieldTypes_sharedSubtypeMixed (hD.consistent hd) (hD.wfVarianceCond hd)
            (hD.wellFormedCtors hd) hok hnα hl hnτ ht
        · exact BC.TypeDecl.fieldTypes_sharedSubtypeMixedPol hεp (hD.consistent hd)
            (hD.wfVarianceCond hd) (hD.wellFormedCtors hd) hok hnα hl hnτ ht
            (fun j hj hg => hbc j hj hεc hg)
      · exact ⟨none, by simp only [constructorFields, if_neg hU], fieldsBelowM_none xs⟩
  case cons =>
      intros; rename_i Γ G ε v w U n ts us as bs he₀ he₁ hnτ ht hn hs ih T Td c hD hεp hT hc hw hcl hsource xs hx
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
          exact ⟨as, rfl, sharedListM_of_get hn hs⟩
        · simp only [constructorFields, ↓reduceIte, if_neg hn', reduceCtorEq] at hx
      · exact ⟨none, by simp only [constructorFields, if_neg hU], fieldsBelowM_none xs⟩
  case consAdt =>
      intros; rename_i Γ G ε v w U Ud n bs ts us as fs he₀ he₁ hd hnα hnτ ht hn hf hlen hs ih
        T Td c hD hεp hT hc hw hcl hsource xs hx
      subst he₀; subst he₁
      by_cases hU : U = T
      · subst U
        obtain rfl := hd.unique hT
        by_cases hn' : n = c
        · subst n; subst hf
          simp only [constructorFields, ↓reduceIte, Option.some.injEq] at hx
          subst xs
          refine ⟨some (Ud.fieldTypes c bs us),
            by simp only [constructorFields, ↓reduceIte, map_toFree?_map_ofOpt], ?_⟩
          intro fs hf
          cases Option.some.inj hf
          exact ⟨as, rfl, sharedListM_of_get hlen hs⟩
        · simp only [constructorFields, ↓reduceIte, if_neg hn', reduceCtorEq] at hx
      · exact ⟨none, by simp only [constructorFields, if_neg hU], fieldsBelowM_none xs⟩
  case adtStruct =>
      intros; rename_i Γ G ε v w U Ud as ts us bs fs he₀ he₁ hd hnα hone hnτ ht hf hlen hs ih
        T Td c hD hεp hT hc hw hcl hsource xs hx
      subst he₀; subst he₁
      by_cases hU : U = T
      · subst U
        obtain rfl := hd.unique hT
        have hc0 : c = 0 := by omega
        subst c; subst hf
        simp only [constructorFields, ↓reduceIte, Option.some.injEq,
          map_toFree?_map_ofOpt] at hx
        subst xs
        refine ⟨some bs, by simp only [constructorFields, ↓reduceIte], ?_⟩
        intro fs hf
        cases Option.some.inj hf
        exact ⟨_, rfl, sharedListM_of_get hlen hs⟩
      · exact ⟨none, by simp only [constructorFields, if_neg hU], fieldsBelowM_none xs⟩
  case literalValue =>
      intros
      subst_vars
      refine ⟨none, ?_, fieldsBelowM_none _⟩
      simp only [BC.Literal.Val.toType, constructorFields]
  case symbolicElim | symbolicSubtype | ifThenElse | fnPtr | fnPtrPos | fnPtrLink | fnPtrNegKill
      | fnPtrNegLocal =>
      intros
      subst_vars
      exact ⟨none, rfl, fieldsBelowM_none _⟩
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

/-- `BC.SharedSubtype.constructor_target` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.constructor_target
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs' : List (Option BC.Lifetime)} {τs τs' fields : List BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε (.cons T c τs fields)
      (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hw : (BC.Value.cons T c τs fields).WellFormedL D Δ.toBC)
    (hcl : (BC.Value.cons T c τs fields).Closed)
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h) :
    SharedSubtypeMixed D Δ Γ G ε (.cons T c τs fields)
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  obtain ⟨hargs, ⟨Td, hd, hlenτ, hc, hrest⟩, hwfields⟩ := BC.Value.WellFormedL.cons_iff.mp hw
  obtain rfl := hT.unique hd
  obtain ⟨ys, hy, hfields⟩ := sharedM_constructorFields h T T_d c hD hεp hT hc hw hcl trivial
    (some fields) (by simp only [constructorFields, ↓reduceIte])
  have hy' : ys = some (T_d.fieldTypes c αs' τs') := by
    simpa only [constructorFields, ↓reduceIte, Option.some.injEq, map_toFree?_map_ofOpt]
      using hy.symm
  obtain ⟨xs, hx, hs⟩ := hfields _ hy'
  cases Option.some.inj hx
  have hw' := (h.pkill.wellFormedL_iff hD).mp hw
  have hcl' := (h.pkill.closed_iff hD).mp hcl
  have hshape : τs.map BC.Value.shape = τs'.map BC.Value.shape := by
    have he := h.pkill.toShape
    simp only [BC.Value.shape] at he
    injection he
  have hcargs := compatArgs_of_shapes hargs (BC.Value.WellFormedL.adt_iff.mp hw').2
    (args_closed hcl.1) (args_closed hcl'.2) hshape
  exact .cons rfl rfl hcargs.length_eq
    (fun j hj => hcargs.get hj (by simpa only [hcargs.length_eq] using hj)) hs.length_eq
    (fun k hk => hs.get hk (by simpa only [hs.length_eq] using hk))

/-- `sharedAdtHead_back` under `⊢_G ≤ˢ`: the head is read in the lifetime skeleton `Γ`. -/
theorem sharedAdtHead_backM
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity} {v w : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε v w) :
    sharedAdtHead Γ w = true → sharedAdtHead Γ v = true := by
  classical
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ _ ε v w _ => sharedAdtHead Γ w = true → sharedAdtHead Γ v = true)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h
  case resLoan =>
      intros; rename_i Γ G ε v w α α' β β' p p' c c' f f' hs ht ha hb hp hc hf ihc ihf hhead
      subst hs; subst ht
      have hh : BC.LftDead Γ β' ∧ sharedAdtHead Γ f' = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq,
          BC.LftVar.toFree?_monadLift] using hhead
      have hd := BC.LftDead.leDead hh.1 hb
      simp only [sharedAdtHead, BC.LftVar.toFree?_monadLift, decide_eq_true hd, Bool.true_and,
        ihf hh.2]
  case resLoanActivate | resLoanDeadRight =>
      intros; subst_vars; assumption
  case resBorrow | resBorrowActivate | resBorrowRight =>
      intros; subst_vars
      rename_i hh
      simp only [sharedAdtHead, Bool.false_eq_true] at hh
  case refl => intros; rename_i Γ G ε v w he hh; simpa only [he] using hh
  case transRule => intros; rename_i Γ G ε v u w h₀ h₁ ih₀ ih₁ hh; exact ih₀ (ih₁ hh)
  case mutBorrow =>
      intros; rename_i Γ G ε v w α β p p' a b he₀ he₁ hl hp hs ihp ih hh
      simp only [he₁, sharedAdtHead, Bool.false_eq_true] at hh
  case shrBorrow =>
      intros; rename_i Γ G ε v w α β a b he₀ he₁ hl hs ih hh
      simp only [he₁, sharedAdtHead, Bool.false_eq_true] at hh
  case box =>
      intros; rename_i Γ G ε v w a b he₀ he₁ hs ih hh
      simp only [he₁, sharedAdtHead, Bool.false_eq_true] at hh
  case tuple =>
      intros; rename_i Γ G ε v w as bs he₀ he₁ hn hs ih hh
      simp only [he₁, sharedAdtHead, Bool.false_eq_true] at hh
  case bot =>
      intros; rename_i Γ G ε v w a b he₀ he₁ hs hh
      simp only [he₁, sharedAdtHead, Bool.false_eq_true] at hh
  case mutLoan =>
      intros; rename_i Γ G ε v w α β a b he₀ he₁ hl hs ih hh
      subst he₀; subst he₁
      have ht : BC.LftDead Γ β ∧ sharedAdtHead Γ b = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq,
          BC.LftVar.toFree?_monadLift] using hh
      have hd := BC.LftDead.leDead ht.1 hl
      simp only [sharedAdtHead, BC.LftVar.toFree?_monadLift, decide_eq_true hd, Bool.true_and,
        ih ht.2]
  case shrLoan =>
      intros; rename_i Γ G ε v w α β a b he₀ he₁ hs ih hh
      subst he₀; subst he₁
      exact ih hh
  case mutLoanDeadLeft =>
      intros; rename_i Γ G ε v w α a b he₀ he₁ hd hs ih hh
      subst he₀; subst he₁
      simp only [sharedAdtHead, BC.LftVar.toFree?_monadLift, decide_eq_true hd, Bool.true_and,
        ih hh]
  case shrLoanLeft =>
      intros; rename_i Γ G ε v w α a b he₀ he₁ hs ih hh
      subst he₀; subst he₁
      exact ih hh
  case mutLoanRight =>
      intros; rename_i Γ G ε v w α a b he₀ he₁ hs ih hh
      subst he₀; subst he₁
      have ht : BC.LftDead Γ α ∧ sharedAdtHead Γ b = true := by
        simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq,
          BC.LftVar.toFree?_monadLift] using hh
      have he := LftCtx.kill_eq_of_dead ht.1
      have hb := ih (by simpa only [he] using ht.2)
      simpa only [he] using hb
  case shrLoanRight =>
      intros; rename_i Γ G ε v w α a b he₀ he₁ hs ih hh
      subst he₀; subst he₁
      exact ih hh
  case adt | cons | consAdt | adtStruct =>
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
      intros
      subst_vars
      rename_i hh _
      simp only [sharedAdtHead, Bool.false_eq_true] at hh
  case fnPtrPos | fnPtrLink | fnPtrNegKill | fnPtrNegLocal =>
      intros
      subst_vars
      simp_all only [sharedAdtHead, Bool.false_eq_true]
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

/-- `BC.SharedSubtype.mutLoan_adt_dead` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.mutLoan_adt_dead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity}
    {α : Option BC.Lifetime} {v : BC.Value} {T : String}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε (.mutLoan α v) (.adt T αs τs)) :
    BC.LftDead Γ α := by
  have hh := sharedAdtHead_backM h (by simp only [sharedAdtHead])
  have ht : BC.LftDead Γ α ∧ sharedAdtHead Γ v = true := by
    simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq, BC.LftVar.toFree?_monadLift]
      using hh
  exact ht.1

/-- `BC.SharedSubtype.mutLoan_cons_dead` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.mutLoan_cons_dead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity}
    {α : Option BC.Lifetime} {v : BC.Value} {T : String} {n : Nat}
    {τs fields : List BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε (.mutLoan α v) (.cons T n τs fields)) :
    BC.LftDead Γ α := by
  have hh := sharedAdtHead_backM h (by simp only [sharedAdtHead])
  have ht : BC.LftDead Γ α ∧ sharedAdtHead Γ v = true := by
    simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq, BC.LftVar.toFree?_monadLift]
      using hh
  exact ht.1

/-- `BC.SharedSubtype.not_bot_adt` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.not_bot_adt
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity} {v : BC.Value}
    {T : String} {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε (.bot v) (.adt T αs τs)) : False := by
  have hh := sharedAdtHead_backM h (by simp only [sharedAdtHead])
  simp only [sharedAdtHead, Bool.false_eq_true] at hh

/-- `constructorChoice_back` under `⊢_G ≤ˢ`. -/
private theorem constructorChoice_backM
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity} {v w : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε v w) :
    ∀ (T : String) (Td : BC.TypeDecl) (c : Nat), D.HasTypeDecl T Td →
      constructorChoice T Td c w → constructorChoice T Td c v := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun _ _ ε v w _ => ∀ (T : String) (Td : BC.TypeDecl) (c : Nat),
      D.HasTypeDecl T Td → constructorChoice T Td c w → constructorChoice T Td c v)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ _ h
  case refl =>
      intros; rename_i Γ G ε v w he T Td c hT hc
      simpa only [he] using hc
  case transRule =>
      intros; rename_i Γ G ε v u w h₀ h₁ ih₀ ih₁ T Td c hT hc
      exact ih₀ T Td c hT (ih₁ T Td c hT hc)
  case resLoan =>
      intros; rename_i Γ G ε v w α α' β β' p p' c c' f f' hs ht ha hb hp hc hf ihc ihf T Td k hT hk
      subst hs; subst ht
      simp only [constructorChoice] at hk ⊢
      exact ihf T Td k hT hk
  case resLoanActivate | resLoanDeadRight =>
      intros
      subst_vars
      rename_i hc
      simpa only [constructorChoice] using hc
  case mutLoanDeadLeft | shrLoanLeft | mutLoan | shrLoan | mutLoanRight | shrLoanRight =>
      intros
      subst_vars
      rename_i ih T Td c hT hc
      simp only [constructorChoice] at hc ⊢
      exact ih T Td c hT hc
  case adt | cons =>
      intros
      subst_vars
      assumption
  case consAdt =>
      intros; rename_i Γ G ε v w U Ud n bs ts us as fs he₀ he₁ hd hnα hnτ ht hn hf hlen hs ih T Td c hT hc
      subst he₀; subst he₁
      obtain ⟨rfl, hone, rfl⟩ := hc
      cases hd.unique hT
      exact ⟨rfl, by omega⟩
  case adtStruct =>
      intros; rename_i Γ G ε v w U Ud as ts us bs fs he₀ he₁ hd hnα hone hnτ ht hf hlen hs ih T Td c hT hc
      subst he₀; subst he₁
      obtain ⟨rfl, rfl⟩ := hc
      cases hd.unique hT
      exact ⟨rfl, hone, rfl⟩
  case resBorrow | resBorrowActivate | resBorrowRight | mutBorrow | shrBorrow | box | tuple
      | bot | symbolicElim | symbolicSubtype | ifThenElse =>
      intros
      subst_vars
      rename_i hc
      simp only [constructorChoice] at hc
  case fnPtr =>
      intros
      subst_vars
      rename_i hc _
      simp only [constructorChoice] at hc
  case fnPtrPos | fnPtrLink | fnPtrNegKill | fnPtrNegLocal =>
      intros
      subst_vars
      simp_all only [constructorChoice]
  case literalValue =>
      intros
      subst_vars
      rename_i hc
      simp only [BC.Literal.Val.toType, constructorChoice] at hc
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

/-- `BC.SharedSubtype.cons_components` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.cons_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity}
    {T U : String} {n m : Nat} {τs σs fields fields' : List BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε (.cons T n τs fields) (.cons U m σs fields'))
    (hD : D.WellFormed) (hw : (BC.Value.cons T n τs fields).WellFormedL D Δ.toBC)
    (hcl : (BC.Value.cons T n τs fields).Closed)
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h) :
    T = U ∧ n = m ∧ List.Forall₂ (BC.Compat D) τs σs ∧
      List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) fields fields' := by
  have hshape := h.pkill.toShape
  simp only [BC.Value.shape] at hshape
  injection hshape with hU hargs
  subst U
  have hw' := (h.pkill.wellFormedL_iff hD).mp hw
  obtain ⟨hτ, ⟨Td, hd, hlenτ, hn, hrest⟩, hf⟩ := BC.Value.WellFormedL.cons_iff.mp hw
  obtain ⟨ys, hy, hfields⟩ := sharedM_constructorFields h T Td n hD hεp hd hn hw hcl trivial
    (some fields) (by simp only [constructorFields, ↓reduceIte])
  have hmn : m = n := by
    by_contra hmn
    simp only [constructorFields, ↓reduceIte, if_neg hmn, reduceCtorEq] at hy
  subst m
  have hy' : ys = some fields' := by
    simpa only [constructorFields, ↓reduceIte, Option.some.injEq] using hy.symm
  obtain ⟨xs, hx, hfs⟩ := hfields _ hy'
  cases Option.some.inj hx
  have hcl' := (h.pkill.closed_iff hD).mp hcl
  exact ⟨rfl, rfl, compatArgs_of_shapes hτ (BC.Value.WellFormedL.cons_iff.mp hw').1
    (args_closed hcl.1) (args_closed hcl'.1) hargs, hfs⟩

/-- `BC.SharedSubtype.select_constructor` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.select_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity} {source : BC.Value}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option BC.Lifetime)} {τs υs fields : List BC.Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ.toBC)
    (hcl : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).Closed)
    (hold : SharedSubtypeMixed D Δ Γ G ε source (.adt T (αs.map BC.LftVar.ofOpt) τs))
    (hnew : SharedSubtypeMixed D Δ Γ G ε source (.cons T c υs fields))
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h) :
    SharedSubtypeMixed D Δ Γ G ε source (.cons T c τs (T_d.fieldTypes c αs τs)) := by
  have hscl := (hold.pkill.closed_iff hD).mpr hcl
  have hsource := (hold.pkill.wellFormedL_iff hD hscl).mpr hw
  have htarget := (hnew.pkill.wellFormedL_iff hD).mp hsource
  obtain ⟨_, ⟨Td, hd, _, hc, _⟩, _⟩ := BC.Value.WellFormedL.cons_iff.mp htarget
  cases hd.unique hT
  obtain ⟨args, fs, ho, hs⟩ := constructorChoice_source (Γ := Γ.toLftCtx) hT hsource hscl
    (constructorChoice_backM hnew T T_d c hT ⟨rfl, rfl⟩) (sharedAdtHead_backM hnew rfl)
  obtain ⟨ys, hy, hfields⟩ := sharedM_constructorFields hold T T_d c hD hεp hT hc hsource hscl
    (constructorFieldsSource_of_fields ho) (some fs) ho
  have hy' : ys = some (T_d.fieldTypes c αs τs) := by
    simpa only [constructorFields, ↓reduceIte, Option.some.injEq, map_toFree?_map_ofOpt]
      using hy.symm
  obtain ⟨xs, hx, hfs⟩ := hfields _ hy'
  cases Option.some.inj hx
  have hws := (hs.wellFormedL_iff hD).mp hsource
  have hwcl := (hs.closed_iff hD).mp hscl
  have hshape : args.map BC.Value.shape = τs.map BC.Value.shape := by
    simpa only [BC.Value.shape, BC.Shape.adt.injEq, true_and] using
      hs.toShape.symm.trans hold.pkill.toShape
  have hargs := compatArgs_of_shapes (BC.Value.WellFormedL.cons_iff.mp hws).1
    (BC.Value.WellFormedL.adt_iff.mp hw).2 (args_closed hwcl.1) (args_closed hcl.2) hshape
  exact .transRule (SharedSubtypeMixed.of_bc_le_pol hεp hs (BC.Ctx.Le.refl _)) (.cons rfl rfl hargs.length_eq
    (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
    hfs.length_eq (fun i hi => hfs.get hi (by simpa only [hfs.length_eq] using hi)))

private theorem constructorFields_cons_compareM
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity}
    {source : BC.Value} {T : String} {Td : BC.TypeDecl} {c : Nat}
    {args fields sourceFields : List BC.Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T Td) (hc : c < Td.constructors.length)
    (hw : source.WellFormedL D Δ.toBC) (hcl : source.Closed)
    (ho : constructorFields T Td c source = some (some sourceFields))
    (h : SharedSubtypeMixed D Δ Γ G ε source (.cons T c args fields))
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h) :
    List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) sourceFields fields := by
  obtain ⟨ys, hy, hfields⟩ := sharedM_constructorFields h T Td c hD hεp hT hc hw hcl
    (constructorFieldsSource_of_fields ho) (some sourceFields) ho
  have hy' : ys = some fields := by
    simpa only [constructorFields, ↓reduceIte, Option.some.injEq] using hy.symm
  obtain ⟨xs, hx, hs⟩ := hfields _ hy'
  cases Option.some.inj hx
  exact hs

/-- `BC.SharedSubtype.cons_source_fields` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.cons_source_fields
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity} {source : BC.Value}
    {T : String} {c : Nat} {args args' initialFields targetFields : List BC.Value}
    (hD : D.WellFormed) (hw : source.WellFormedL D Δ.toBC) (hcl : source.Closed)
    (hold : SharedSubtypeMixed D Δ Γ G ε source (.cons T c args initialFields))
    (hnew : SharedSubtypeMixed D Δ Γ G ε source (.cons T c args' targetFields))
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h) :
    ∃ sourceFields,
      List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) sourceFields initialFields ∧
      List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) sourceFields targetFields ∧
      ∀ newFields, List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) sourceFields newFields →
        SharedSubtypeMixed D Δ Γ G ε source (.cons T c args newFields) := by
  have hwi := (hold.pkill.wellFormedL_iff hD).mp hw
  obtain ⟨_, ⟨Td, hT, _, hc, _⟩, _⟩ := BC.Value.WellFormedL.cons_iff.mp hwi
  obtain ⟨sourceArgs, fs, ho, hs⟩ := constructorChoice_source (Γ := Γ.toLftCtx) hT hw hcl
    (constructorChoice_backM hold T Td c hT ⟨rfl, rfl⟩) (sharedAdtHead_backM hold rfl)
  have hws := (hs.wellFormedL_iff hD).mp hw
  have hwcl := (hs.closed_iff hD).mp hcl
  have hicl := (hold.pkill.closed_iff hD).mp hcl
  have hshape : sourceArgs.map BC.Value.shape = args.map BC.Value.shape := by
    simpa only [BC.Value.shape, BC.Shape.adt.injEq, true_and] using
      hs.toShape.symm.trans hold.pkill.toShape
  have hargs := compatArgs_of_shapes (BC.Value.WellFormedL.cons_iff.mp hws).1
    (BC.Value.WellFormedL.cons_iff.mp hwi).1 (args_closed hwcl.1) (args_closed hicl.1) hshape
  refine ⟨fs, constructorFields_cons_compareM hD hT hc hw hcl ho hold hεp,
    constructorFields_cons_compareM hD hT hc hw hcl ho hnew hεp, ?_⟩
  intro newFields hfields
  exact .transRule (SharedSubtypeMixed.of_bc_le_pol hεp hs (BC.Ctx.Le.refl _)) (.cons rfl rfl hargs.length_eq
    (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
    hfields.length_eq (fun i hi => hfields.get hi (by simpa only [hfields.length_eq] using hi)))

/-- `BC.SharedSubtype.folded_cons_components` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.folded_cons_components
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity}
    {T U : String} {n : Nat} {αs : List (Option BC.Lifetime)} {τs σs fields : List BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε (.adt T (αs.map BC.LftVar.ofOpt) τs) (.cons U n σs fields))
    (hD : D.WellFormed) (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ.toBC)
    (hcl : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).Closed)
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h) :
    T = U ∧ ∃ Td, D.HasTypeDecl T Td ∧ Td.constructors.length = 1 ∧ n = 0 ∧
      List.Forall₂ (BC.Compat D) τs σs ∧
      List.Forall₂ (SharedSubtypeMixed D Δ Γ G ε) (Td.fieldTypes 0 αs τs) fields := by
  have hshape := h.pkill.toShape
  simp only [BC.Value.shape] at hshape
  injection hshape with hU hargs
  subst U
  have hw' := (h.pkill.wellFormedL_iff hD).mp hw
  obtain ⟨hτ', ⟨Td, hd, hlenτ, hn, hrest⟩, hf⟩ := BC.Value.WellFormedL.cons_iff.mp hw'
  have hc0 : 0 < Td.constructors.length := by omega
  obtain ⟨ys, hy, hfields⟩ := sharedM_constructorFields h T Td 0 hD hεp hd hc0 hw hcl trivial
    (some (Td.fieldTypes 0 αs τs))
    (by simp only [constructorFields, ↓reduceIte, map_toFree?_map_ofOpt])
  have hn0 : n = 0 := by
    by_contra hn0
    simp only [constructorFields, ↓reduceIte, if_neg hn0, reduceCtorEq] at hy
  subst n
  have hone : Td.constructors.length = 1 := by
    by_contra hne
    have hc1 : 1 < Td.constructors.length := by omega
    obtain ⟨ys₁, hy₁, _⟩ := sharedM_constructorFields h T Td 1 hD hεp hd hc1 hw hcl trivial
      (some (Td.fieldTypes 1 αs τs))
      (by simp only [constructorFields, ↓reduceIte, map_toFree?_map_ofOpt])
    simp only [constructorFields, ↓reduceIte, reduceCtorEq] at hy₁
  have hy' : ys = some fields := by
    simpa only [constructorFields, ↓reduceIte, Option.some.injEq] using hy.symm
  obtain ⟨xs, hx, hfs⟩ := hfields _ hy'
  cases Option.some.inj hx
  have hcl' := (h.pkill.closed_iff hD).mp hcl
  exact ⟨rfl, Td, hd, hone, rfl,
    compatArgs_of_shapes (BC.Value.WellFormedL.adt_iff.mp hw).2 hτ'
      (args_closed hcl.2) (args_closed hcl'.1) hargs, hfs⟩

/-- `BC.SharedSubtype.unfold_constructor_of_subtype` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.unfold_constructor_of_subtype
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs αs' : List (Option BC.Lifetime)} {τs τs' : List BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length)
    (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ.toBC)
    (hcl : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).Closed)
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h) :
    SharedSubtypeMixed D Δ Γ G ε
      (.cons T c τs (T_d.fieldTypes c αs τs))
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  obtain ⟨ys, hy, hfields⟩ := sharedM_constructorFields h T T_d c hD hεp hT hc hw hcl trivial
    (some (T_d.fieldTypes c αs τs))
    (by simp only [constructorFields, ↓reduceIte, map_toFree?_map_ofOpt])
  have hy' : ys = some (T_d.fieldTypes c αs' τs') := by
    simpa only [constructorFields, ↓reduceIte, Option.some.injEq, map_toFree?_map_ofOpt]
      using hy.symm
  obtain ⟨xs, hx, hs⟩ := hfields _ hy'
  cases Option.some.inj hx
  have hw' := (h.pkill.wellFormedL_iff hD).mp hw
  have hcl' := (h.pkill.closed_iff hD).mp hcl
  have hshape : τs.map BC.Value.shape = τs'.map BC.Value.shape := by
    have he := h.pkill.toShape
    simp only [BC.Value.shape] at he
    injection he
  have hcargs := compatArgs_of_shapes (BC.Value.WellFormedL.adt_iff.mp hw).2
    (BC.Value.WellFormedL.adt_iff.mp hw').2 (args_closed hcl.2) (args_closed hcl'.2) hshape
  exact .cons rfl rfl hcargs.length_eq
    (fun j hj => hcargs.get hj (by simpa only [hcargs.length_eq] using hj)) hs.length_eq
    (fun k hk => hs.get hk (by simpa only [hs.length_eq] using hk))

/-- `BC.SharedSubtype.exposed_fields` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.exposed_fields
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option BC.Lifetime)} {τs υs fields : List BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε (.adt T (αs.map BC.LftVar.ofOpt) τs) (.cons T c υs fields))
    (hD : D.WellFormed)
    (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ.toBC)
    (hcl : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).Closed)
    (hT : D.HasTypeDecl T T_d)
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h) :
    SharedSubtypeMixed D Δ Γ G ε (.cons T c τs (T_d.fieldTypes c αs τs))
      (.cons T c υs fields) := by
  obtain ⟨_, Td, hd, _, rfl, hargs, hfields⟩ := h.folded_cons_components hD hw hcl hεp
  cases hd.unique hT
  exact .cons rfl rfl hargs.length_eq
    (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
    hfields.length_eq
    (fun i hi => hfields.get hi (by simpa only [hfields.length_eq] using hi))

end BorrowCheck.LLBCA

end
