module

public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.DeclWellFormed

@[expose] public section

/-!
# Commuting declaration instantiation with a lifetime renaming

`Value.substDecl` instantiates the binders of a declaration inside a *declared*
field type; `Value.substLifetimes` renames the lifetimes of a value. The two
commute unconditionally: `lftArg` defaults to the empty lifetime and `tyArg`
defaults to the original variable, both fixed by lifetime renaming.
Constructor substitutions traverse layout arguments as well as current fields,
although semantic lifetime collection inspects only current fields.
-/

namespace BorrowCheck.BC

/-- `findIdx?` of a bound lifetime is in range. -/
private theorem TypeDecl.findIdx?_of_mem_boundLifetimes {T_d : TypeDecl} {α : Lifetime}
    (h : α ∈ T_d.boundLifetimes) :
    ∃ i, T_d.lifetimes.findIdx? (fun b => b.name = α) = some i ∧
      i < T_d.lifetimes.length := by
  simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map] at h
  obtain ⟨b, hb, hname⟩ := h
  have hany : T_d.lifetimes.any (fun b => b.name = α) = true := by
    simp only [List.any_eq_true]
    exact ⟨b, hb, by simpa using hname⟩
  have hsome : (T_d.lifetimes.findIdx? (fun b => b.name = α)).isSome = true := by
    rw [List.findIdx?_isSome]; exact hany
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨i, hi, (List.findIdx?_eq_some_iff_findIdx_eq.mp hi).1⟩

/-- A bound lifetime's argument is one of the supplied arguments, provided the
    argument list has the declared arity. -/
theorem TypeDecl.lftArg_mem {L : Type} {T_d : TypeDecl} {α : Lifetime}
    {αs : List (Option L)}
    (h : α ∈ T_d.boundLifetimes) (hlen : T_d.lifetimes.length = αs.length) :
    T_d.lftArg αs α ∈ αs := by
  obtain ⟨i, hi, hlt⟩ := TypeDecl.findIdx?_of_mem_boundLifetimes h
  simp only [TypeDecl.lftArg, hi]
  rw [List.getElem?_eq_getElem (by omega)]
  exact List.getElem_mem _

/-- The lifetime-argument lookup commutes with a renaming, *unconditionally*.

    Both of `lftArg`'s total-lookup defaults (an undeclared lifetime, and a
    bound lifetime whose argument is missing) yield the empty lifetime, which
    every renaming fixes, so no boundedness or arity hypothesis is needed —
    exactly as for `TypeDecl.tyArg_substLifetimes`. -/
theorem TypeDecl.lftArg_map {L L' : Type} {T_d : TypeDecl}
    {αs : List (Option L)} {f : Option L → Option L'}
    (hf : f none = none) {α : Lifetime} :
    f (T_d.lftArg αs α) = T_d.lftArg (αs.map f) α := by
  cases hidx : T_d.lifetimes.findIdx? (fun b => b.name = α) with
  | none => simp [TypeDecl.lftArg, hidx, hf]
  | some i =>
      by_cases hi : i < αs.length
      · simp only [TypeDecl.lftArg, hidx,
          List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem (show i < (αs.map f).length by
            simpa using hi),
          Option.getD_some, List.getElem_map]
      · have hge : αs.length ≤ i := by omega
        simp only [TypeDecl.lftArg, hidx,
          List.getElem?_eq_none hge,
          List.getElem?_eq_none (show (αs.map f).length ≤ i by
            simpa using hge),
          Option.getD_none, hf]

/-! ### Shifting commutes with renaming -/

@[simp] theorem LftVar.toFree?_map_shift (c : Nat) (a : Option LftVar) :
    LftVar.toFree? (a.map (LftVar.shift c)) = LftVar.toFree? a := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · by_cases h : c ≤ d
    · simp [LftVar.shift, h, LftVar.toFree?]
    · simp [LftVar.shift, h, LftVar.toFree?]

@[simp] theorem LftVar.freeLifetimes_map_shift (c : Nat) (a : Option LftVar) :
    LftVar.freeLifetimes (a.map (LftVar.shift c)) = LftVar.freeLifetimes a := by
  simp only [LftVar.freeLifetimes, LftVar.toFree?_map_shift]

theorem LftVar.rename_shift (σ : Lifetime → Lifetime) (c : Nat) (v : LftVar) :
    (v.shift c).rename σ = (v.rename σ).shift c := by
  rcases v with α | ⟨d, i⟩
  · rfl
  · by_cases h : c ≤ d
    · simp [LftVar.shift, h, LftVar.rename]
    · simp [LftVar.shift, h, LftVar.rename]

@[simp] theorem LftVarConstraint.lifetimes_shift (c : Nat) (C : List LftVarConstraint) :
    LftVarConstraint.lifetimes (LftVarConstraint.shift c C) = LftVarConstraint.lifetimes C := by
  simp only [LftVarConstraint.lifetimes, LftVarConstraint.shift, List.foldl_map,
    LftVar.freeLifetimes_map_shift]

/-- Shifting the bound lifetimes of a value commutes with renaming its free ones. -/
theorem Value.substLifetimes_shiftLft (σ : Lifetime → Lifetime) (τ : Value) :
    ∀ c, (τ.shiftLft c).substLifetimes σ = (τ.substLifetimes σ).shiftLft c := by
  apply Value.rec
    (motive_1 := fun τ => ∀ c, (τ.shiftLft c).substLifetimes σ = (τ.substLifetimes σ).shiftLft c)
    (motive_2 := fun τs => ∀ c, (τs.map (Value.shiftLft c)).map (Value.substLifetimes σ) =
      (τs.map (Value.substLifetimes σ)).map (Value.shiftLft c))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.shiftLft, Value.substLifetimes]
  case tuple =>
    intro τs ih c
    simp only [Value.shiftLft, Value.substLifetimes, ih]
  case mutBorrow =>
    intro α p q ihp ihq c
    simp only [Value.shiftLft, Value.substLifetimes, ihp, ihq, Option.map_map,
      Function.comp_def, LftVar.rename_shift]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih c
    simp only [Value.shiftLft, Value.substLifetimes, ih, Option.map_map,
      Function.comp_def, LftVar.rename_shift]
  case box | bot =>
    intros
    rename_i ih c
    simp only [Value.shiftLft, Value.substLifetimes, ih]
  case resBorrow =>
    intro α p β f ihp ihf c
    simp only [Value.shiftLft, Value.substLifetimes, ihp, ihf, Option.map_map,
      Function.comp_def, LftVar.rename_shift]
  case resLoan =>
    intro α p q β f ihp ihq ihf c
    simp only [Value.shiftLft, Value.substLifetimes, ihp, ihq, ihf, Option.map_map,
      Function.comp_def, LftVar.rename_shift]
  case adt =>
    intro T αs τs ih c
    simp only [Value.shiftLft, Value.substLifetimes, ih, List.map_map, Option.map_map,
      LftVar.rename_shift, Function.comp_def]
  case cons =>
    intro T n τs υs ih ihυ c
    simp only [Value.shiftLft, Value.substLifetimes, ih, ihυ]
  case fnPtr =>
    intro n C τs τ ihs ih c
    simp only [Value.shiftLft, Value.substLifetimes, ihs, ih, LftVarConstraint.shift,
      List.map_map, Option.map_map, LftVar.rename_shift, Function.comp_def]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ c
    simp only [Value.shiftLft, Value.substLifetimes, ih₀, ih₁]
  case nil => intro c; rfl
  case cons =>
    intro τ τs ih ihs c
    simp only [List.map_cons, ih, ihs]

/-- Shifting the bound lifetimes of a value does not change its free lifetimes. -/
theorem Value.lifetimes_shiftLft (τ : Value) :
    ∀ c, (τ.shiftLft c).lifetimes = τ.lifetimes := by
  apply Value.rec
    (motive_1 := fun τ => ∀ c, (τ.shiftLft c).lifetimes = τ.lifetimes)
    (motive_2 := fun τs => ∀ c acc,
      (τs.map (Value.shiftLft c)).foldl (fun acc τ => acc ∪ τ.lifetimes) acc =
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc)
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.shiftLft, Value.lifetimes]
  case tuple =>
    intro τs ih c
    simp only [Value.shiftLft, Value.lifetimes, ih]
  case mutBorrow =>
    intro α p q ihp ihq c
    simp only [Value.shiftLft, Value.lifetimes, ihp, ihq, LftVar.freeLifetimes_map_shift]
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih c
    simp only [Value.shiftLft, Value.lifetimes, ih, LftVar.freeLifetimes_map_shift]
  case bot => intros; simp only [Value.shiftLft, Value.lifetimes]
  case resBorrow =>
    intro α p β f ihp ihf c
    simp only [Value.shiftLft, Value.lifetimes, ihp, ihf, LftVar.freeLifetimes_map_shift]
  case resLoan =>
    intro α p q β f ihp ihq ihf c
    simp only [Value.shiftLft, Value.lifetimes, ihp, ihq, ihf,
      LftVar.freeLifetimes_map_shift]
  case adt =>
    intro T αs τs ih c
    simp only [Value.shiftLft, Value.lifetimes, ih, List.flatMap_map,
      LftVar.toFree?_map_shift]
  case cons =>
    intro T n τs υs _ ihυ c
    simp only [Value.shiftLft, Value.lifetimes, ihυ]
  case fnPtr =>
    intro n C τs τ ihs ih c
    simp only [Value.shiftLft, Value.lifetimes, ihs, ih, LftVarConstraint.lifetimes_shift]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ c
    simp only [Value.shiftLft, Value.lifetimes, ih₀, ih₁]
  case nil => intro c acc; rfl
  case cons =>
    intro τ τs ih ihs c acc
    simp only [List.map_cons, List.foldl_cons, ih, ihs]

/-- Shifts at two cutoffs commute. -/
theorem LftVar.shift_shift {k c : Nat} (hk : k ≤ c) (v : LftVar) :
    (v.shift k).shift (c + 1) = (v.shift c).shift k := by
  rcases v with α | ⟨d, i⟩
  · rfl
  · by_cases hc : c ≤ d
    · have hkd : k ≤ d := by omega
      simp [LftVar.shift, hc, hkd, show k ≤ d + 1 by omega]
    · by_cases hkd : k ≤ d
      · simp [LftVar.shift, hc, hkd, show ¬ c + 1 ≤ d + 1 by omega]
      · simp [LftVar.shift, hc, hkd, show ¬ c + 1 ≤ d by omega]

/-- Shifts of a value at two cutoffs commute. -/
theorem Value.shiftLft_shiftLft (τ : Value) :
    ∀ k c, k ≤ c → (τ.shiftLft k).shiftLft (c + 1) = (τ.shiftLft c).shiftLft k := by
  apply Value.rec
    (motive_1 := fun τ => ∀ k c, k ≤ c →
      (τ.shiftLft k).shiftLft (c + 1) = (τ.shiftLft c).shiftLft k)
    (motive_2 := fun τs => ∀ k c, k ≤ c →
      (τs.map (Value.shiftLft k)).map (Value.shiftLft (c + 1)) =
        (τs.map (Value.shiftLft c)).map (Value.shiftLft k))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.shiftLft]
  case tuple =>
    intro τs ih k c hk
    simp only [Value.shiftLft, ih k c hk]
  case mutBorrow =>
    intro α p q ihp ihq k c hk
    simp only [Value.shiftLft, ihp k c hk, ihq k c hk, Option.map_map, Function.comp_def,
      LftVar.shift_shift hk]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih k c hk
    simp only [Value.shiftLft, ih k c hk, Option.map_map, Function.comp_def,
      LftVar.shift_shift hk]
  case box | bot =>
    intros
    rename_i ih k c hk
    simp only [Value.shiftLft, ih k c hk]
  case resBorrow =>
    intro α p β f ihp ihf k c hk
    simp only [Value.shiftLft, ihp k c hk, ihf k c hk, Option.map_map, Function.comp_def,
      LftVar.shift_shift hk]
  case resLoan =>
    intro α p q β f ihp ihq ihf k c hk
    simp only [Value.shiftLft, ihp k c hk, ihq k c hk, ihf k c hk, Option.map_map,
      Function.comp_def, LftVar.shift_shift hk]
  case adt =>
    intro T αs τs ih k c hk
    simp only [Value.shiftLft, ih k c hk, List.map_map, Option.map_map, Function.comp_def,
      LftVar.shift_shift hk]
  case cons =>
    intro T n τs υs ih ihυ k c hk
    simp only [Value.shiftLft, ih k c hk, ihυ k c hk]
  case fnPtr =>
    intro n C τs τ ihs ih k c hk
    have hk' : k + 1 ≤ c + 1 := by omega
    simp only [Value.shiftLft, ihs (k + 1) (c + 1) hk', ih (k + 1) (c + 1) hk',
      LftVarConstraint.shift, List.map_map, Option.map_map, Function.comp_def,
      LftVar.shift_shift hk']
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ k c hk
    simp only [Value.shiftLft, ih₀ k c hk, ih₁ k c hk]
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs k c hk
    simp only [List.map_cons, ih k c hk, ihs k c hk]

/-- Substituting commutes with shifting, provided the substituted types are
    shifted as well. -/
theorem Value.shiftLft_subst (τ : Value) :
    ∀ (c : Nat) (δ δ' : Subst), δ'.lft = δ.lft → (∀ a, δ'.ty a = (δ.ty a).shiftLft c) →
      (τ.shiftLft c).subst δ' = (τ.subst δ).shiftLft c := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (c : Nat) (δ δ' : Subst), δ'.lft = δ.lft →
      (∀ a, δ'.ty a = (δ.ty a).shiftLft c) →
      (τ.shiftLft c).subst δ' = (τ.subst δ).shiftLft c)
    (motive_2 := fun τs => ∀ (c : Nat) (δ δ' : Subst), δ'.lft = δ.lft →
      (∀ a, δ'.ty a = (δ.ty a).shiftLft c) →
      (τs.map (Value.shiftLft c)).map (Value.subst δ') =
        (τs.map (Value.subst δ)).map (Value.shiftLft c))
    (t := τ)
  case lit | symbolic => intros; simp only [Value.shiftLft, Value.subst]
  case var =>
    intro a c δ δ' _ hty
    simp only [Value.shiftLft, Value.subst, hty]
  case tuple =>
    intro τs ih c δ δ' hl hty
    simp only [Value.shiftLft, Value.subst, ih c δ δ' hl hty]
  case mutBorrow =>
    intro α p q ihp ihq c δ δ' hl hty
    simp only [Value.shiftLft, Value.subst, ihp c δ δ' hl hty, ihq c δ δ' hl hty,
      Option.map_map, Function.comp_def, hl, LftVar.rename_shift]
  case shrBorrow | mutLoan | shrLoan =>
    intro α p ih c δ δ' hl hty
    simp only [Value.shiftLft, Value.subst, ih c δ δ' hl hty, Option.map_map,
      Function.comp_def, hl, LftVar.rename_shift]
  case box | bot =>
    intro p ih c δ δ' hl hty
    simp only [Value.shiftLft, Value.subst, ih c δ δ' hl hty]
  case resBorrow =>
    intro α p β f ihp ihf c δ δ' hl hty
    simp only [Value.shiftLft, Value.subst, ihp c δ δ' hl hty, ihf c δ δ' hl hty,
      Option.map_map, Function.comp_def, hl, LftVar.rename_shift]
  case resLoan =>
    intro α p q β f ihp ihq ihf c δ δ' hl hty
    simp only [Value.shiftLft, Value.subst, ihp c δ δ' hl hty, ihq c δ δ' hl hty,
      ihf c δ δ' hl hty, Option.map_map, Function.comp_def, hl, LftVar.rename_shift]
  case adt =>
    intro T αs τs ih c δ δ' hl hty
    simp only [Value.shiftLft, Value.subst, ih c δ δ' hl hty, List.map_map, Option.map_map,
      Function.comp_def, hl, LftVar.rename_shift]
  case cons =>
    intro T n τs υs ih ihυ c δ δ' hl hty
    simp only [Value.shiftLft, Value.subst, ih c δ δ' hl hty, ihυ c δ δ' hl hty]
  case fnPtr =>
    intro n C τs τ ihs ih c δ δ' hl hty
    have hl' : δ'.shift.lft = δ.shift.lft := hl
    have hty' : ∀ a, δ'.shift.ty a = (δ.shift.ty a).shiftLft (c + 1) := by
      intro a
      simp only [Subst.shift, hty]
      exact (Value.shiftLft_shiftLft (δ.ty a) 0 c (Nat.zero_le c)).symm
    simp only [Value.shiftLft, Value.subst, ihs (c + 1) δ.shift δ'.shift hl' hty',
      ih (c + 1) δ.shift δ'.shift hl' hty', LftVarConstraint.shift, List.map_map,
      Option.map_map, Function.comp_def, hl, LftVar.rename_shift]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ c δ δ' hl hty
    simp only [Value.shiftLft, Value.subst, ih₀ c δ δ' hl hty, ih₁ c δ δ' hl hty]
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs c δ δ' hl hty
    simp only [List.map_cons, ih c δ δ' hl hty, ihs c δ δ' hl hty]

/-- Instantiating a lifetime commutes with shifting. -/
theorem TypeDecl.substLftVar_shift {T_d : TypeDecl} {αs : List (Option LftVar)} (c : Nat)
    (a : Option LftVar) :
    (T_d.substLftVar αs a).map (LftVar.shift c) =
      T_d.substLftVar (αs.map (·.map (LftVar.shift c))) (a.map (LftVar.shift c)) := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · exact TypeDecl.lftArg_map (f := Option.map (LftVar.shift c)) rfl
  · by_cases h : c ≤ d
    · simp [TypeDecl.substLftVar, LftVar.shift, h]
    · simp [TypeDecl.substLftVar, LftVar.shift, h]

private theorem TypeDecl.tyArg_shiftLft {T_d : TypeDecl} {τs : List Value}
    {c : Nat} {a : String} :
    ((T_d.tyArg τs a).getD (.var a)).shiftLft c =
      (T_d.tyArg (τs.map (Value.shiftLft c)) a).getD (.var a) := by
  cases hidx : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [TypeDecl.tyArg, hidx, Value.shiftLft]
  | some j =>
      by_cases hj : j < τs.length
      · simp only [TypeDecl.tyArg, hidx,
          List.getElem?_eq_getElem hj,
          List.getElem?_eq_getElem (show j < (τs.map (Value.shiftLft c)).length by
            simpa using hj),
          Option.getD_some, List.getElem_map]
      · have hge : τs.length ≤ j := by omega
        simp only [TypeDecl.tyArg, hidx,
          List.getElem?_eq_none hge,
          List.getElem?_eq_none (show (τs.map (Value.shiftLft c)).length ≤ j by
            simpa using hge),
          Option.getD_none, Value.shiftLft]

/-- Declaration instantiation commutes with shifting. -/
theorem Value.substDecl_shiftLft {T_d : TypeDecl} (τ : Value) :
    ∀ (c : Nat) (αs : List (Option LftVar)) (τs : List Value),
      (τ.substDecl T_d αs τs).shiftLft c =
        (τ.shiftLft c).substDecl T_d (αs.map (·.map (LftVar.shift c)))
          (τs.map (Value.shiftLft c)) := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (c : Nat) (αs : List (Option LftVar)) (τs : List Value),
      (τ.substDecl T_d αs τs).shiftLft c =
        (τ.shiftLft c).substDecl T_d (αs.map (·.map (LftVar.shift c)))
          (τs.map (Value.shiftLft c)))
    (motive_2 := fun vs => ∀ (c : Nat) (αs : List (Option LftVar)) (τs : List Value),
      (vs.map (Value.substDecl T_d αs τs)).map (Value.shiftLft c) =
        (vs.map (Value.shiftLft c)).map (Value.substDecl T_d (αs.map (·.map (LftVar.shift c)))
          (τs.map (Value.shiftLft c))))
    (t := τ)
  case lit | symbolic => intros; simp only [Value.substDecl, Value.shiftLft]
  case var =>
    intro a c αs τs
    simpa only [Value.substDecl, Value.shiftLft] using
      TypeDecl.tyArg_shiftLft (T_d := T_d) (τs := τs) (c := c) (a := a)
  case tuple =>
    intro vs ih c αs τs
    simp only [Value.substDecl, Value.shiftLft, ih]
  case mutBorrow =>
    intro α p q ihp ihq c αs τs
    simp only [Value.substDecl, Value.shiftLft, ihp, ihq, TypeDecl.substLftVar_shift]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih c αs τs
    simp only [Value.substDecl, Value.shiftLft, ih, TypeDecl.substLftVar_shift]
  case box | bot =>
    intros
    rename_i ih c αs τs
    simp only [Value.substDecl, Value.shiftLft, ih]
  case resBorrow =>
    intro α p β f ihp ihf c αs τs
    simp only [Value.substDecl, Value.shiftLft, ihp, ihf, TypeDecl.substLftVar_shift]
  case resLoan =>
    intro α p q β f ihp ihq ihf c αs τs
    simp only [Value.substDecl, Value.shiftLft, ihp, ihq, ihf, TypeDecl.substLftVar_shift]
  case adt =>
    intro T βs vs ih c αs τs
    simp only [Value.substDecl, Value.shiftLft, ih, List.map_map, Function.comp_def,
      TypeDecl.substLftVar_shift]
  case cons =>
    intro T n vs υs ih ihυ c αs τs
    simp only [Value.substDecl, Value.shiftLft, ih, ihυ]
  case fnPtr =>
    intro n C vs τ ihs ih c αs τs
    have hα : ((αs.map (·.map (LftVar.shift 0))).map (·.map (LftVar.shift (c + 1)))) =
        (αs.map (·.map (LftVar.shift c))).map (·.map (LftVar.shift 0)) := by
      simp only [List.map_map, Function.comp_def, Option.map_map,
        LftVar.shift_shift (Nat.zero_le c)]
    have hτ : ((τs.map (Value.shiftLft 0)).map (Value.shiftLft (c + 1))) =
        (τs.map (Value.shiftLft c)).map (Value.shiftLft 0) := by
      simp only [List.map_map, Function.comp_def,
        Value.shiftLft_shiftLft _ 0 c (Nat.zero_le c)]
    simp only [Value.substDecl, Value.shiftLft, ihs, ih, TypeDecl.substConstraints,
      LftVarConstraint.shift, List.map_map, Function.comp_def,
      TypeDecl.substLftVar_shift, hα, hτ]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ c αs τs
    simp only [Value.substDecl, Value.shiftLft, ih₀, ih₁]
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs c αs τs'
    simp only [List.map_cons, ih, ihs]

/-- Instantiating a lifetime twice composes. -/
theorem TypeDecl.substLftVar_substLftVar {U_d T_d : TypeDecl}
    {βs αs : List (Option LftVar)} (a : Option LftVar) :
    T_d.substLftVar αs (U_d.substLftVar βs a) =
      U_d.substLftVar (βs.map (T_d.substLftVar αs)) a := by
  rcases a with _ | ⟨α⟩ | b
  · rfl
  · exact TypeDecl.lftArg_map (f := T_d.substLftVar αs) rfl
  · rfl

private theorem TypeDecl.substLftVar_substLifetimes {T_d : TypeDecl}
    {αs : List (Option LftVar)} {σ : Lifetime → Lifetime} (a : Option LftVar) :
    (T_d.substLftVar αs a).map (LftVar.rename σ) =
      T_d.substLftVar (αs.map (Option.map (LftVar.rename σ))) a := by
  rcases a with _ | ⟨α⟩ | b
  · rfl
  · exact TypeDecl.lftArg_map (f := Option.map (LftVar.rename σ)) rfl
  · rfl

/-- The type-argument lookup commutes with a renaming unconditionally. -/
private theorem TypeDecl.tyArg_substLifetimes {T_d : TypeDecl} {τs : List Value}
    {σ : Lifetime → Lifetime} {a : String} :
    ((T_d.tyArg τs a).getD (.var a)).substLifetimes σ =
      (T_d.tyArg (τs.map (Value.substLifetimes σ)) a).getD (.var a) := by
  cases hidx : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [TypeDecl.tyArg, hidx, Value.substLifetimes]
  | some j =>
      by_cases hj : j < τs.length
      · simp only [TypeDecl.tyArg, hidx,
          List.getElem?_eq_getElem hj,
          List.getElem?_eq_getElem (show j < (τs.map (Value.substLifetimes σ)).length by simpa using hj),
          Option.getD_some, List.getElem_map]
      · have hge : τs.length ≤ j := by omega
        simp only [TypeDecl.tyArg, hidx,
          List.getElem?_eq_none hge,
          List.getElem?_eq_none (show (τs.map (Value.substLifetimes σ)).length ≤ j by simpa using hge),
          Option.getD_none, Value.substLifetimes]

/-- Every lifetime of a sub-value of a value is a lifetime of the value.
    Stated in the `foldl` shape used by `Value.allLifetimes` for lists. -/
theorem Values.mem_foldl_allLifetimes {α : Lifetime} {τs : List Value}
    {acc : Finset Lifetime} {τ : Value} (hmem : τ ∈ τs)
    (h : α ∈ τ.allLifetimes) :
    α ∈ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) acc := by
  induction τs generalizing acc with
  | nil => simp at hmem
  | cons τ₀ τs ih =>
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · -- the accumulator only ever grows
        have hgrow : ∀ (τs : List Value) (a b : Finset Lifetime), a ⊆ b →
            τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) a ⊆
              τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) b := by
          intro τs
          induction τs with
          | nil => intro a b hab; exact hab
          | cons τ₁ τs ihg =>
              intro a b hab
              exact ihg _ _ (Finset.union_subset_union hab subset_rfl)
        have hstart : α ∈ acc ∪ τ.allLifetimes := Finset.mem_union_right acc h
        have hbase : ∀ (τs : List Value) (a : Finset Lifetime), α ∈ a →
            α ∈ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) a := by
          intro τs
          induction τs with
          | nil => intro a ha; exact ha
          | cons τ₁ τs ihb =>
              intro a ha
              exact ihb _ (Finset.mem_union_left _ ha)
        exact hbase τs _ hstart
      · exact ih hmem'

private theorem Value.substDecl_substLifetimes_aux {T_d : TypeDecl} {σ : Lifetime → Lifetime}
    (τ : Value) :
    ∀ (αs : List (Option LftVar)) (τs : List Value),
      (τ.substDecl T_d αs τs).substLifetimes σ =
        τ.substDecl T_d (αs.map (Option.map (LftVar.rename σ)))
          (τs.map (Value.substLifetimes σ)) := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (αs : List (Option LftVar)) (τs : List Value),
      (τ.substDecl T_d αs τs).substLifetimes σ =
        τ.substDecl T_d (αs.map (Option.map (LftVar.rename σ)))
          (τs.map (Value.substLifetimes σ)))
    (motive_2 := fun vs => ∀ (αs : List (Option LftVar)) (τs : List Value),
      (vs.map (Value.substDecl T_d αs τs)).map (Value.substLifetimes σ) =
        vs.map (Value.substDecl T_d (αs.map (Option.map (LftVar.rename σ)))
          (τs.map (Value.substLifetimes σ))))
    (t := τ)
  case lit | symbolic => intros; simp only [Value.substDecl, Value.substLifetimes]
  case var =>
    intro a αs τs
    simpa only [Value.substDecl] using
      TypeDecl.tyArg_substLifetimes (T_d := T_d) (τs := τs) (σ := σ) (a := a)
  case tuple =>
    intro vs ih αs τs
    simp only [Value.substDecl, Value.substLifetimes, ih]
  case mutBorrow =>
    intro α p q ihp ihq αs τs
    simp only [Value.substDecl, Value.substLifetimes, ihp, ihq,
      TypeDecl.substLftVar_substLifetimes]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih αs τs
    simp only [Value.substDecl, Value.substLifetimes, ih,
      TypeDecl.substLftVar_substLifetimes]
  case box | bot =>
    intros
    rename_i ih αs τs
    simp only [Value.substDecl, Value.substLifetimes, ih]
  case resBorrow =>
    intro α p β f ihp ihf αs τs
    simp only [Value.substDecl, Value.substLifetimes, ihp, ihf,
      TypeDecl.substLftVar_substLifetimes]
  case resLoan =>
    intro α p q β f ihp ihq ihf αs τs
    simp only [Value.substDecl, Value.substLifetimes, ihp, ihq, ihf,
      TypeDecl.substLftVar_substLifetimes]
  case adt =>
    intro T βs vs ih αs τs
    simp only [Value.substDecl, Value.substLifetimes, ih, List.map_map, Function.comp_def,
      TypeDecl.substLftVar_substLifetimes]
  case cons =>
    intro T n vs υs ih ihυ αs τs
    simp only [Value.substDecl, Value.substLifetimes, ih, ihυ]
  case fnPtr =>
    intro n C vs τ ihs ih αs τs
    simp only [Value.substDecl, Value.substLifetimes, ihs, ih, TypeDecl.substConstraints,
      List.map_map, Function.comp_def, TypeDecl.substLftVar_substLifetimes, Option.map_map,
      LftVar.rename_shift, Value.substLifetimes_shiftLft]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ αs τs
    simp only [Value.substDecl, Value.substLifetimes, ih₀, ih₁]
  case nil => intro αs τs; rfl
  case cons =>
    intro τ τs ih ihs αs τs'
    simp only [List.map_cons, ih, ihs]

/-- **Declaration instantiation commutes with a lifetime renaming.**

    No hypothesis is needed: `TypeDecl.lftArg` and `TypeDecl.tyArg` are total
    lookups whose defaults (the empty lifetime, resp. the type variable itself)
    are fixed by every renaming, and renaming commutes with the shifts performed
    under function-pointer binders. -/
theorem Value.substDecl_substLifetimes {T_d : TypeDecl}
    {αs : List (Option LftVar)} {τs : List Value} {σ : Lifetime → Lifetime}
    (τ : Value) :
    (τ.substDecl T_d αs τs).substLifetimes σ =
      τ.substDecl T_d (αs.map (Option.map (LftVar.rename σ)))
        (τs.map (Value.substLifetimes σ)) :=
  Value.substDecl_substLifetimes_aux τ αs τs

/-! ### Instantiation only introduces the lifetimes it is given -/

/-- Membership in a `foldl`-shaped union of `Value.lifetimes`. -/
theorem Values.mem_foldl_lifetimes_iff {α : Lifetime} {τs : List Value}
    {acc : Finset Lifetime} :
    α ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc ↔
      α ∈ acc ∨ ∃ τ ∈ τs, α ∈ τ.lifetimes := by
  induction τs generalizing acc with
  | nil => simp
  | cons τ τs ih =>
      simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨v, hv, hα⟩)
        · exact Or.inl h
        · exact Or.inr ⟨τ, Or.inl rfl, h⟩
        · exact Or.inr ⟨v, Or.inr hv, hα⟩
      · rintro (h | ⟨v, hv | hv, hα⟩)
        · exact Or.inl (Or.inl h)
        · subst hv; exact Or.inl (Or.inr hα)
        · exact Or.inr ⟨v, hv, hα⟩

/-- Membership in the free lifetimes of a list of constraints. -/
theorem LftVarConstraint.mem_lifetimes_iff {α : Lifetime} {C : List LftVarConstraint} :
    α ∈ LftVarConstraint.lifetimes C ↔
      ∃ c ∈ C, α ∈ LftVar.freeLifetimes c.shorter ∨ α ∈ LftVar.freeLifetimes c.longer := by
  have hgen : ∀ (C : List LftVarConstraint) (acc : Finset Lifetime),
      α ∈ C.foldl (fun acc c =>
          acc ∪ LftVar.freeLifetimes c.shorter ∪ LftVar.freeLifetimes c.longer) acc ↔
        α ∈ acc ∨ ∃ c ∈ C,
          α ∈ LftVar.freeLifetimes c.shorter ∨ α ∈ LftVar.freeLifetimes c.longer := by
    intro C
    induction C with
    | nil => simp
    | cons c C ih =>
        intro acc
        simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons,
          exists_eq_or_imp, or_assoc]
  simpa [LftVarConstraint.lifetimes] using hgen C ∅

/-- A free lifetime of an instantiated lifetime comes from the arguments. -/
private theorem TypeDecl.mem_freeLifetimes_substLftVar {T_d : TypeDecl}
    {αs : List (Option LftVar)} {α : Lifetime} {a : Option LftVar}
    (h : α ∈ LftVar.freeLifetimes (T_d.substLftVar αs a)) :
    some (.free α) ∈ αs := by
  rcases a with _ | ⟨β⟩ | b
  · simp [TypeDecl.substLftVar] at h
  · simp only [TypeDecl.substLftVar, LftVar.mem_freeLifetimes] at h
    simp only [TypeDecl.lftArg] at h
    split at h
    · rename_i i _
      cases hi : αs[i]? with
      | none => rw [hi] at h; simp at h
      | some a' =>
          rw [hi] at h
          simp only [Option.getD_some] at h
          subst h
          exact List.mem_of_getElem? hi
    · simp at h
  · simp [TypeDecl.substLftVar] at h

private theorem Value.mem_substDecl_lifetimes_aux {T_d : TypeDecl} {α : Lifetime}
    (τ : Value) :
    ∀ (αs : List (Option LftVar)) (τs : List Value),
      α ∈ (τ.substDecl T_d αs τs).lifetimes →
        some (.free α) ∈ αs ∨ ∃ v ∈ τs, α ∈ v.lifetimes := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (αs : List (Option LftVar)) (τs : List Value),
      α ∈ (τ.substDecl T_d αs τs).lifetimes →
        some (.free α) ∈ αs ∨ ∃ v ∈ τs, α ∈ v.lifetimes)
    (motive_2 := fun vs => ∀ (αs : List (Option LftVar)) (τs : List Value),
      ∀ w ∈ vs, α ∈ (w.substDecl T_d αs τs).lifetimes →
        some (.free α) ∈ αs ∨ ∃ v ∈ τs, α ∈ v.lifetimes)
    (t := τ)
  case lit | symbolic | bot =>
    intros
    rename_i h
    simp [Value.substDecl, Value.lifetimes] at h
  case var =>
    intro a αs τs h
    simp only [Value.substDecl, TypeDecl.tyArg] at h
    split at h
    · rename_i j _
      cases hj : τs[j]? with
      | none => rw [hj] at h; simp [Value.lifetimes] at h
      | some v =>
          rw [hj] at h
          simp only [Option.getD_some] at h
          exact Or.inr ⟨v, List.mem_of_getElem? hj, h⟩
    · simp [Value.lifetimes] at h
  case tuple =>
    intro vs ih αs τs h
    simp only [Value.substDecl, Value.lifetimes] at h
    rcases Values.mem_foldl_lifetimes_iff.mp h with h | ⟨v, hv, hα⟩
    · simp at h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact ih αs τs w hw hα
  case mutBorrow =>
    intro a τ_p τ_c ihp ihc αs τs h
    simp only [Value.substDecl, Value.lifetimes, Finset.mem_union] at h
    rcases h with (h | h) | h
    · exact Or.inl (TypeDecl.mem_freeLifetimes_substLftVar h)
    · exact ihp αs τs h
    · exact ihc αs τs h
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih αs τs h
    simp only [Value.substDecl, Value.lifetimes, Finset.mem_union] at h
    rcases h with h | h
    · exact Or.inl (TypeDecl.mem_freeLifetimes_substLftVar h)
    · exact ih αs τs h
  case box =>
    intro τ ih αs τs h
    simp only [Value.substDecl, Value.lifetimes] at h
    exact ih αs τs h
  case resBorrow =>
    intro _ _ _ _ ihp ihf αs τs h
    simp only [Value.substDecl, Value.lifetimes, Finset.mem_union] at h
    rcases h with ((h | h) | h) | h
    · exact Or.inl (TypeDecl.mem_freeLifetimes_substLftVar h)
    · exact ihp αs τs h
    · exact Or.inl (TypeDecl.mem_freeLifetimes_substLftVar h)
    · exact ihf αs τs h
  case resLoan =>
    intro _ _ _ _ _ ihp ihc ihf αs τs h
    simp only [Value.substDecl, Value.lifetimes, Finset.mem_union] at h
    rcases h with (((h | h) | h) | h) | h
    · exact Or.inl (TypeDecl.mem_freeLifetimes_substLftVar h)
    · exact ihp αs τs h
    · exact ihc αs τs h
    · exact Or.inl (TypeDecl.mem_freeLifetimes_substLftVar h)
    · exact ihf αs τs h
  case adt =>
    intro T as vs ih αs τs h
    simp only [Value.substDecl, Value.lifetimes, Finset.mem_union] at h
    rcases h with h | h
    · simp only [List.mem_toFinset, List.mem_flatMap] at h
      obtain ⟨b, hb, hα⟩ := h
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
      exact Or.inl (TypeDecl.mem_freeLifetimes_substLftVar (a := a)
        (by simpa [LftVar.freeLifetimes] using hα))
    · rcases Values.mem_foldl_lifetimes_iff.mp h with h | ⟨v, hv, hα⟩
      · simp at h
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        exact ih αs τs w hw hα
  case cons =>
    intro T n vs υs _ ihυ αs τs h
    simp only [Value.substDecl, Value.lifetimes] at h
    rcases Values.mem_foldl_lifetimes_iff.mp h with h | ⟨v, hv, hα⟩
    · simp at h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact ihυ αs τs w hw hα
  case fnPtr =>
    intro n C vs τ ihs ih αs τs h
    have hαs : some (.free α) ∈ αs.map (·.map (LftVar.shift 0)) →
        some (.free α) ∈ αs := by
      intro hm
      obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
      rcases a with _ | ⟨β⟩ | ⟨d, i⟩
      · simp at he
      · simp only [Option.map_some, LftVar.shift, Option.some.injEq,
          LftVar.free.injEq] at he
        subst he
        exact ha
      · by_cases hd : 0 ≤ d
        · simp [LftVar.shift, hd] at he
        · simp [LftVar.shift, hd] at he
    have hτs : (∃ v ∈ τs.map (Value.shiftLft 0), α ∈ v.lifetimes) →
        ∃ v ∈ τs, α ∈ v.lifetimes := by
      rintro ⟨v, hv, hα⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact ⟨w, hw, by rwa [Value.lifetimes_shiftLft] at hα⟩
    simp only [Value.substDecl, Value.lifetimes, Finset.mem_union] at h
    rcases h with (h | h) | h
    · obtain ⟨c, hc, hα⟩ := LftVarConstraint.mem_lifetimes_iff.mp h
      obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc
      rcases hα with hα | hα
      · exact Or.inl (hαs (TypeDecl.mem_freeLifetimes_substLftVar hα))
      · exact Or.inl (hαs (TypeDecl.mem_freeLifetimes_substLftVar hα))
    · rcases Values.mem_foldl_lifetimes_iff.mp h with h | ⟨v, hv, hα⟩
      · simp at h
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        exact (ihs _ _ w hw hα).imp hαs hτs
    · exact (ih _ _ h).imp hαs hτs
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ αs τs h
    simp only [Value.substDecl, Value.lifetimes, Finset.mem_union] at h
    exact h.elim (ih₀ αs τs) (ih₁ αs τs)
  case nil => intro αs τs w hw; simp at hw
  case cons =>
    intro τ τs ih ihs αs τs' w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih αs τs'
    · exact ihs αs τs' w hw

/-- **Instantiation introduces no new lifetime.**

    Because `TypeDecl.lftArg` is a total lookup whose default is the *empty*
    lifetime, every free lifetime of an instantiated declared type comes either
    from the lifetime arguments or from the type arguments — never from the
    declaration itself. -/
theorem Value.mem_substDecl_lifetimes {T_d : TypeDecl}
    {αs : List (Option LftVar)} {τs : List Value} {α : Lifetime} (τ : Value)
    (h : α ∈ (τ.substDecl T_d αs τs).lifetimes) :
    some (.free α) ∈ αs ∨ ∃ v ∈ τs, α ∈ v.lifetimes :=
  Value.mem_substDecl_lifetimes_aux τ αs τs h

/-- The instantiated field types of a constructor commute with a lifetime
    renaming. Like `Value.substDecl_substLifetimes`, this needs no hypothesis:
    in particular neither the declared arity of `ᾱ?` nor `𝒟.WellFormed`. -/
theorem TypeDecl.fieldTypes_substLifetimes {T_d : TypeDecl}
    {n : Nat} {αs : List (Option LftVar)} {τs τf : List Value}
    {σ : Lifetime → Lifetime}
    (h : T_d.fieldTypes n αs τs = τf) :
    T_d.fieldTypes n (αs.map (Option.map (LftVar.rename σ)))
        (τs.map (Value.substLifetimes σ)) =
      τf.map (Value.substLifetimes σ) := by
  subst h
  simp only [TypeDecl.fieldTypes, List.map_map]
  refine (List.map_congr_left ?_).symm
  intro τ _
  simp only [Function.comp_apply]
  exact Value.substDecl_substLifetimes (τs := τs) τ

/-! ### Composing two instantiations

A *declared* field type of `U` may itself mention `U`'s binders; instantiating
`U` and then instantiating an outer declaration `T_d` is the same as
instantiating `U` at the already-instantiated arguments.

The lifetime half needs no hypothesis at all — `TypeDecl.lftArg_map` is
unconditional, because both of `lftArg`'s total-lookup defaults are the empty
lifetime, which every substitution fixes. The type-variable half does need
hypotheses: `tyArg`'s default is the *variable itself*, which the outer
substitution may capture. So we ask that the declared type only mentions `U`'s
binders, and that enough type arguments were supplied. -/

/-- Membership in a `foldl`-shaped union of `Value.typeVars`. -/
private theorem Values.mem_foldl_typeVars_iff {a : String} {τs : List Value}
    {acc : Finset String} :
    a ∈ τs.foldl (fun acc τ => acc ∪ τ.typeVars) acc ↔
      a ∈ acc ∨ ∃ τ ∈ τs, a ∈ τ.typeVars := by
  induction τs generalizing acc with
  | nil => simp
  | cons τ τs ih =>
      simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨v, hv, ha⟩)
        · exact Or.inl h
        · exact Or.inr ⟨τ, Or.inl rfl, h⟩
        · exact Or.inr ⟨v, Or.inr hv, ha⟩
      · rintro (h | ⟨v, hv | hv, ha⟩)
        · exact Or.inl (Or.inl h)
        · subst hv; exact Or.inl (Or.inr ha)
        · exact Or.inr ⟨v, hv, ha⟩

/-- A member of a list whose type variables are all bound has its own type
    variables bound. -/
private theorem Values.typeVars_subset_of_mem {U_d : TypeDecl} {τs : List Value}
    (h : τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ ⊆ U_d.boundTypeVars)
    {τ : Value} (hτ : τ ∈ τs) : τ.typeVars ⊆ U_d.boundTypeVars :=
  fun _ ha => h (Values.mem_foldl_typeVars_iff.mpr (Or.inr ⟨τ, hτ, ha⟩))

/-- `findIdx?` of a bound type variable is in range. -/
private theorem TypeDecl.findIdx?_of_mem_boundTypeVars {U_d : TypeDecl}
    {a : String} (h : a ∈ U_d.boundTypeVars) :
    ∃ j, U_d.typeVars.findIdx? (fun b => b.name = a) = some j ∧
      j < U_d.typeVars.length := by
  simp only [TypeDecl.boundTypeVars, List.mem_toFinset, List.mem_map] at h
  obtain ⟨b, hb, hname⟩ := h
  have hany : U_d.typeVars.any (fun b => b.name = a) = true := by
    simp only [List.any_eq_true]
    exact ⟨b, hb, by simpa using hname⟩
  have hsome : (U_d.typeVars.findIdx? (fun b => b.name = a)).isSome = true := by
    rw [List.findIdx?_isSome]; exact hany
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨j, hj, (List.findIdx?_eq_some_iff_findIdx_eq.mp hj).1⟩

/-- **Instantiation composes.** -/
private theorem Value.substDecl_substDecl_aux {U_d T_d : TypeDecl} (τ : Value) :
    ∀ (βs : List (Option LftVar)) (υs : List Value)
      (αs : List (Option LftVar)) (τs : List Value),
      U_d.typeVars.length ≤ υs.length → τ.typeVars ⊆ U_d.boundTypeVars →
      (τ.substDecl U_d βs υs).substDecl T_d αs τs
        = τ.substDecl U_d (βs.map (T_d.substLftVar αs))
            (υs.map (Value.substDecl T_d αs τs)) := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (βs : List (Option LftVar)) (υs : List Value)
      (αs : List (Option LftVar)) (τs : List Value),
      U_d.typeVars.length ≤ υs.length → τ.typeVars ⊆ U_d.boundTypeVars →
      (τ.substDecl U_d βs υs).substDecl T_d αs τs
        = τ.substDecl U_d (βs.map (T_d.substLftVar αs))
            (υs.map (Value.substDecl T_d αs τs)))
    (motive_2 := fun vs => ∀ (βs : List (Option LftVar)) (υs : List Value)
      (αs : List (Option LftVar)) (τs : List Value),
      U_d.typeVars.length ≤ υs.length →
      vs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ ⊆ U_d.boundTypeVars →
      (vs.map (Value.substDecl U_d βs υs)).map (Value.substDecl T_d αs τs) =
        vs.map (Value.substDecl U_d (βs.map (T_d.substLftVar αs))
          (υs.map (Value.substDecl T_d αs τs))))
    (t := τ)
  case lit | symbolic => intros; simp only [Value.substDecl]
  case var =>
    intro a βs υs αs τs hυ ha
    have hmem : a ∈ U_d.boundTypeVars := ha (by simp [Value.typeVars])
    obtain ⟨j, hfind, hj⟩ := TypeDecl.findIdx?_of_mem_boundTypeVars hmem
    have hjlen : j < υs.length := by omega
    simp only [Value.substDecl, TypeDecl.tyArg, hfind,
      List.getElem?_eq_getElem hjlen,
      List.getElem?_eq_getElem (show j < (υs.map
        (Value.substDecl T_d αs τs)).length by simpa using hjlen),
      Option.getD_some, List.getElem_map]
  case tuple =>
    intro vs ih βs υs αs τs hυ hsub
    simp only [Value.typeVars] at hsub
    simp only [Value.substDecl, ih βs υs αs τs hυ hsub]
  case mutBorrow =>
    intro a τ_p τ_c ihp ihc βs υs αs τs hυ hsub
    simp only [Value.typeVars, Finset.union_subset_iff] at hsub
    simp only [Value.substDecl, TypeDecl.substLftVar_substLftVar,
      ihp βs υs αs τs hυ hsub.1, ihc βs υs αs τs hυ hsub.2]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih βs υs αs τs hυ hsub
    simp only [Value.typeVars] at hsub
    simp only [Value.substDecl, TypeDecl.substLftVar_substLftVar,
      ih βs υs αs τs hυ hsub]
  case box | bot =>
    intros
    rename_i ih βs υs αs τs hυ hsub
    simp only [Value.typeVars] at hsub
    simp only [Value.substDecl, ih βs υs αs τs hυ hsub]
  case resBorrow =>
    intro _ _ _ _ ihp ihf βs υs αs τs hυ hsub
    simp only [Value.typeVars, Finset.union_subset_iff] at hsub
    simp only [Value.substDecl, TypeDecl.substLftVar_substLftVar,
      ihp βs υs αs τs hυ hsub.1, ihf βs υs αs τs hυ hsub.2]
  case resLoan =>
    intro _ _ _ _ _ ihp ihc ihf βs υs αs τs hυ hsub
    simp only [Value.typeVars, Finset.union_subset_iff] at hsub
    simp only [Value.substDecl, TypeDecl.substLftVar_substLftVar,
      ihp βs υs αs τs hυ hsub.1.1, ihc βs υs αs τs hυ hsub.1.2,
      ihf βs υs αs τs hυ hsub.2]
  case adt =>
    intro T as vs ih βs υs αs τs hυ hsub
    simp only [Value.typeVars] at hsub
    simp only [Value.substDecl, List.map_map, Function.comp_def,
      TypeDecl.substLftVar_substLftVar, ih βs υs αs τs hυ hsub]
  case cons =>
    intro T n vs υs' ihτ ihυ βs υs αs τs hυ hsub
    simp only [Value.typeVars, Finset.union_subset_iff] at hsub
    simp only [Value.substDecl, ihτ βs υs αs τs hυ hsub.1, ihυ βs υs αs τs hυ hsub.2]
  case fnPtr =>
    intro n C vs τ ihs ih βs υs αs τs hυ hsub
    simp only [Value.typeVars, Finset.union_subset_iff] at hsub
    have hυ' : U_d.typeVars.length ≤ (υs.map (Value.shiftLft 0)).length := by simpa using hυ
    have hβ : (βs.map (·.map (LftVar.shift 0))).map
          (T_d.substLftVar (αs.map (·.map (LftVar.shift 0)))) =
        (βs.map (T_d.substLftVar αs)).map (·.map (LftVar.shift 0)) := by
      simp only [List.map_map, Function.comp_def, TypeDecl.substLftVar_shift]
    have hυs : (υs.map (Value.shiftLft 0)).map
          (Value.substDecl T_d (αs.map (·.map (LftVar.shift 0))) (τs.map (Value.shiftLft 0))) =
        (υs.map (Value.substDecl T_d αs τs)).map (Value.shiftLft 0) := by
      simp only [List.map_map, Function.comp_def, Value.substDecl_shiftLft]
    simp only [Value.substDecl, TypeDecl.substConstraints, List.map_map, Function.comp_def,
      TypeDecl.substLftVar_substLftVar, ihs _ _ _ _ hυ' hsub.1, ih _ _ _ _ hυ' hsub.2,
      hβ, hυs]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ βs υs αs τs hυ hsub
    simp only [Value.typeVars, Finset.union_subset_iff] at hsub
    simp only [Value.substDecl, ih₀ βs υs αs τs hυ hsub.1, ih₁ βs υs αs τs hυ hsub.2]
  case nil => intros; rfl
  case cons =>
    intro τ vs ih ihs βs υs αs τs hυ hsub
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨ih βs υs αs τs hυ (Values.typeVars_subset_of_mem hsub (by simp)),
      ihs βs υs αs τs hυ (fun _ ha => hsub (Values.mem_foldl_typeVars_iff.mpr
        (Or.inr (by
          obtain ⟨v, hv, hva⟩ := Values.mem_foldl_typeVars_iff.mp ha |>.resolve_left
            (by simp)
          exact ⟨v, List.mem_cons_of_mem _ hv, hva⟩))))⟩

/-- A declaration whose constructors are consistent has, for every constructor
    index, declared field types mentioning only its own binders. -/
private theorem DeclCtx.WellFormed.ctor_typeVars {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    (n : Nat) {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    τ.typeVars ⊆ U_d.boundTypeVars := by
  refine ((hD.1 U U_d hd).1.1 (U_d.ctor n) ?_ τ hτ).2
  simp only [TypeDecl.ctor] at hτ ⊢
  cases hn : U_d.constructors[n]? with
  | none => rw [hn] at hτ; simp at hτ
  | some C => simpa using List.mem_of_getElem? hn

/-- Public composition API, retaining the original private proof. -/
theorem Value.substituteDecl_comp {U_d T_d : TypeDecl}
    {βs : List (Option LftVar)} {υs : List Value}
    {αs : List (Option LftVar)} {τs : List Value} {τ : Value}
    (hυ : U_d.typeVars.length ≤ υs.length) (hscope : τ.typeVars ⊆ U_d.boundTypeVars) :
    (τ.substDecl U_d βs υs).substDecl T_d αs τs =
      τ.substDecl U_d (βs.map (T_d.substLftVar αs))
        (υs.map (Value.substDecl T_d αs τs)) :=
  Value.substDecl_substDecl_aux τ βs υs αs τs hυ hscope

/-- **The instantiated field types of a constructor compose.** -/
theorem TypeDecl.fieldTypes_substDecl {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {U : String} {U_d : TypeDecl} {n : Nat}
    {βs : List (Option LftVar)} {υs : List Value}
    {αs : List (Option LftVar)} {τs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hυ : U_d.typeVars.length ≤ υs.length) :
    (U_d.fieldTypes n βs υs).map (Value.substDecl T_d αs τs) =
      U_d.fieldTypes n
        (βs.map (T_d.substLftVar αs))
        (υs.map (Value.substDecl T_d αs τs)) := by
  simp only [TypeDecl.fieldTypes, List.map_map]
  refine List.map_congr_left (fun τ hτ => ?_)
  exact Value.substDecl_substDecl_aux τ βs υs αs τs hυ (hD.ctor_typeVars hd n hτ)

/-! ### The arity invariant carried by the substitution lemma

`Subtype-Cons-Adt` and `Subtype-Adt-Struct` compare their fields against
`fieldTypes`, and `Value.substDecl_substDecl` only composes when enough type
arguments were supplied. `WellTyped` records that, but it also records the
field *layout*, which the subtyping induction would then have to re-establish.
`ArityOk` keeps only what is needed, and is consequently closed under
instantiation with no side conditions. -/

mutual
/-- Every ADT node is applied to exactly its declared number of type
    arguments. -/
def Value.ArityOk (D : DeclCtx) : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => Values.ArityOk D τs
  | .mutBorrow _ τ_p τ_c => τ_p.ArityOk D ∧ τ_c.ArityOk D
  | .shrBorrow _ τ => τ.ArityOk D
  | .mutLoan _ τ => τ.ArityOk D
  | .shrLoan _ τ => τ.ArityOk D
  | .resLoan _ τ_p τ_c _ τ_f => τ_p.ArityOk D ∧ τ_c.ArityOk D ∧ τ_f.ArityOk D
  | .resBorrow _ τ_p _ τ_f => τ_p.ArityOk D ∧ τ_f.ArityOk D
  | .box τ => τ.ArityOk D
  | .adt T _ τs =>
      ∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧ Values.ArityOk D τs
  | .cons T _ τs υs =>
      ∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧
        Values.ArityOk D τs ∧ Values.ArityOk D υs
  | .bot τ => τ.ArityOk D
  | .fnPtr _ _ τs τ => Values.ArityOk D τs ∧ τ.ArityOk D
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.ArityOk D ∧ τ₁.ArityOk D

def Values.ArityOk (D : DeclCtx) : List Value → Prop
  | [] => True
  | τ :: τs => τ.ArityOk D ∧ Values.ArityOk D τs
end

theorem Values.ArityOk.get {D : DeclCtx} {τs : List Value}
    (h : Values.ArityOk D τs) (i : Nat) (hi : i < τs.length) :
    τs[i].ArityOk D := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

private theorem Values.ArityOk.of_forall {D : DeclCtx} {τs : List Value}
    (h : ∀ τ ∈ τs, τ.ArityOk D) : Values.ArityOk D τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (by simp), ih (fun w hw => h w (by simp [hw]))⟩

theorem Values.ArityOk.mem {D : DeclCtx} {τs : List Value}
    (h : Values.ArityOk D τs) {τ : Value} (hτ : τ ∈ τs) : τ.ArityOk D := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
  exact h.get i hi

private theorem Values.ArityOk.congr {D : DeclCtx} {τs τs' : List Value}
    (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), τs[i].ArityOk D ↔ τs'[i].ArityOk D) :
    Values.ArityOk D τs ↔ Values.ArityOk D τs' := by
  constructor
  · intro ha
    apply Values.ArityOk.of_forall
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact (h i (by omega)).mp (ha.get i (by omega))
  · intro ha
    apply Values.ArityOk.of_forall
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact (h i hi).mpr (ha.get i (by omega))

/-- Well-formed values satisfy the arity invariant: `Value.WellFormed` records
    the declared arity of every ADT node exactly, which is (strictly more than)
    what `Value.ArityOk` asks for. -/
theorem Value.WellFormedRec.arityOk {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {τ : Value}, τ.WellFormedRec D Δ → τ.ArityOk D := by
  intro τ
  induction τ using Value.induct with
  | lit _ => intro _; trivial
  | var _ => intro _; trivial
  | tuple τs ih =>
      intro h
      rw [Value.WellFormedRec.tuple_iff] at h
      exact Values.ArityOk.of_forall (fun w hw => ih w hw (h w hw))
  | mutBorrow _ τ_p τ_c ihp ihc =>
      intro h
      rw [Value.WellFormedRec.mutBorrow_iff] at h
      exact ⟨ihp h.2.1, ihc h.2.2⟩
  | shrBorrow _ _ ih => intro h; rw [Value.WellFormedRec.shrBorrow_iff] at h; exact ih h
  | mutLoan _ _ ih => intro h; rw [Value.WellFormedRec.mutLoan_iff] at h; exact ih h
  | shrLoan _ _ ih => intro h; rw [Value.WellFormedRec.shrLoan_iff] at h; exact ih h
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro h
      rw [Value.WellFormedRec.resLoan_iff] at h
      exact ⟨ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro h
      rw [Value.WellFormedRec.resBorrow_iff] at h
      exact ⟨ihp h.2.1, ihf h.2.2⟩
  | box _ ih => intro h; rw [Value.WellFormedRec.box_iff] at h; exact ih h
  | adt T αs τs ih =>
      intro h
      rw [Value.WellFormedRec.adt_iff] at h
      obtain ⟨⟨T_d, hd, _, hlenτ⟩, hargs⟩ := h
      exact ⟨T_d, hd, hlenτ,
        Values.ArityOk.of_forall (fun w hw => ih w hw (hargs w hw))⟩
  | cons T n τs υs ihτ ihυ =>
      intro h
      rw [Value.WellFormedRec.cons_iff] at h
      obtain ⟨hargs, ⟨T_d, hd, hlenτ, -⟩, hfields⟩ := h
      exact ⟨T_d, hd, hlenτ,
        Values.ArityOk.of_forall (fun w hw => ihτ w hw (hargs w hw)),
        Values.ArityOk.of_forall (fun w hw => ihυ w hw (hfields w hw))⟩
  | bot _ ih => intro h; rw [Value.WellFormedRec.bot_iff] at h; exact ih h
  | fnPtr n C τs τ ihs ih =>
      intro h
      rw [Value.WellFormedRec.fnPtr_iff] at h
      exact ⟨Values.ArityOk.of_forall (fun w hw => ihs w hw (h.1 w hw)), ih h.2⟩
  | symbolic s l => intro h; trivial
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      rw [Value.WellFormedRec.ifThenElse_iff] at h
      exact ⟨ih₀ h.2.1, ih₁ h.2.2⟩

/-- Well-formed values satisfy the arity invariant. -/
theorem Value.WellFormed.arityOk {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormed D Δ) : τ.ArityOk D :=
  Value.WellFormedRec.arityOk h.2

private theorem Values.ArityOk.map {D : DeclCtx} {f : Value → Value} {vs : List Value}
    (ih : ∀ v ∈ vs, v.ArityOk D → (f v).ArityOk D) (h : Values.ArityOk D vs) :
    Values.ArityOk D (vs.map f) := by
  refine Values.ArityOk.of_forall (fun w hw => ?_)
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  exact ih v hv (h.mem hv)

/-- The arity invariant is closed under shifting bound lifetimes. -/
private theorem Value.ArityOk.shiftLft {D : DeclCtx} :
    ∀ τ : Value, ∀ c, τ.ArityOk D → (τ.shiftLft c).ArityOk D := by
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cLit => intro _ _ _; simp only [Value.shiftLft, Value.ArityOk]
  case cVar => intro _ _ _; simp only [Value.shiftLft, Value.ArityOk]
  case cSymbolic => intro _ _ _ _; simp only [Value.shiftLft, Value.ArityOk]
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ c h
      simp only [Value.shiftLft, Value.ArityOk] at h ⊢
      exact ⟨ih₀ c h.1, ih₁ c h.2⟩
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf c h
      simp only [Value.shiftLft, Value.ArityOk] at h ⊢
      exact ⟨ihp c h.1, ihc c h.2.1, ihf c h.2.2⟩
  case cResBorrow =>
      intro _ _ _ _ ihp ihf c h
      simp only [Value.shiftLft, Value.ArityOk] at h ⊢
      exact ⟨ihp c h.1, ihf c h.2⟩
  case cTuple =>
      intro vs ih c h
      simp only [Value.shiftLft, Value.ArityOk] at h ⊢
      exact Values.ArityOk.map (fun v hv => ih v hv c) h
  case cMutBorrow =>
      intro _ τ_p τ_c ihp ihc c h
      simp only [Value.shiftLft, Value.ArityOk] at h ⊢
      exact ⟨ihp c h.1, ihc c h.2⟩
  case cShrBorrow | cMutLoan | cShrLoan =>
      intro _ τ ih c h
      simp only [Value.shiftLft, Value.ArityOk] at h ⊢
      exact ih c h
  case cBox | cBot =>
      intro τ ih c h
      simp only [Value.shiftLft, Value.ArityOk] at h ⊢
      exact ih c h
  case cAdt =>
      intro T as vs ih c h
      simp only [Value.shiftLft, Value.ArityOk] at h ⊢
      obtain ⟨U_d, hd, hlen, hargs'⟩ := h
      exact ⟨U_d, hd, by simpa using hlen, Values.ArityOk.map (fun v hv => ih v hv c) hargs'⟩
  case cCons =>
      intro T n vs υs ihτ ihυ c h
      simp only [Value.shiftLft, Value.ArityOk] at h ⊢
      obtain ⟨U_d, hd, hlen, hargs', hfields⟩ := h
      exact ⟨U_d, hd, by simpa using hlen,
        Values.ArityOk.map (fun v hv => ihτ v hv c) hargs',
        Values.ArityOk.map (fun v hv => ihυ v hv c) hfields⟩
  case cFnPtr =>
      intro n C vs τ ihs ih c h
      simp only [Value.shiftLft, Value.ArityOk] at h ⊢
      exact ⟨Values.ArityOk.map (fun v hv => ihs v hv (c + 1)) h.1, ih (c + 1) h.2⟩

private theorem Values.ArityOk.map_iff {D : DeclCtx} {f : Value → Value} {vs : List Value}
    (ih : ∀ v ∈ vs, (f v).ArityOk D ↔ v.ArityOk D) :
    Values.ArityOk D (vs.map f) ↔ Values.ArityOk D vs := by
  induction vs with
  | nil => exact Iff.rfl
  | cons v vs ihv =>
      simp only [List.map_cons, Values.ArityOk]
      exact and_congr (ih v (by simp)) (ihv (fun w hw => ih w (by simp [hw])))

/-- Opening bound lifetimes does not affect the arity invariant. -/
theorem Value.ArityOk.openLft_iff {D : DeclCtx} (βs : List (Option Lifetime)) :
    ∀ τ : Value, ∀ k, (τ.openLft k βs).ArityOk D ↔ τ.ArityOk D := by
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cLit | cVar | cSymbolic => intros; simp only [Value.openLft]
  case cTuple =>
      intro vs ih k
      simp only [Value.openLft, Value.ArityOk]
      exact Values.ArityOk.map_iff (fun v hv => ih v hv k)
  case cMutBorrow =>
      intro _ p q ihp ihq k
      simp only [Value.openLft, Value.ArityOk, ihp k, ihq k]
  case cShrBorrow | cMutLoan | cShrLoan =>
      intro _ τ ih k
      simp only [Value.openLft, Value.ArityOk, ih k]
  case cBox | cBot =>
      intro τ ih k
      simp only [Value.openLft, Value.ArityOk, ih k]
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf k
      simp only [Value.openLft, Value.ArityOk, ihp k, ihc k, ihf k]
  case cResBorrow =>
      intro _ _ _ _ ihp ihf k
      simp only [Value.openLft, Value.ArityOk, ihp k, ihf k]
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ k
      simp only [Value.openLft, Value.ArityOk, ih₀ k, ih₁ k]
  case cAdt =>
      intro T as vs ih k
      simp only [Value.openLft, Value.ArityOk, List.length_map,
        Values.ArityOk.map_iff (fun v hv => ih v hv k)]
  case cCons =>
      intro T n vs υs ihτ ihυ k
      simp only [Value.openLft, Value.ArityOk, List.length_map,
        Values.ArityOk.map_iff (fun v hv => ihτ v hv k),
        Values.ArityOk.map_iff (fun v hv => ihυ v hv k)]
  case cFnPtr =>
      intro n C vs τ ihs ih k
      simp only [Value.openLft, Value.ArityOk, ih (k + 1),
        Values.ArityOk.map_iff (fun v hv => ihs v hv (k + 1))]

/-- The arity invariant is closed under instantiation. -/
private theorem Value.ArityOk.substDecl {D : DeclCtx} {T_d : TypeDecl} :
    ∀ τ : Value, ∀ (αs : List (Option LftVar)) (τs : List Value),
      Values.ArityOk D τs → τ.ArityOk D → (τ.substDecl T_d αs τs).ArityOk D := by
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cSymbolic => intro s l _ _ _ _; simp only [Value.substDecl, Value.ArityOk]
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ αs τs hargs h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ⟨ih₀ αs τs hargs h.1, ih₁ αs τs hargs h.2⟩
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf αs τs hargs h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ⟨ihp αs τs hargs h.1, ihc αs τs hargs h.2.1, ihf αs τs hargs h.2.2⟩
  case cResBorrow =>
      intro _ _ _ _ ihp ihf αs τs hargs h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ⟨ihp αs τs hargs h.1, ihf αs τs hargs h.2⟩
  case cLit => intro _ _ _ _ _; simp only [Value.substDecl, Value.ArityOk]
  case cVar =>
      intro a _ τs hargs _
      simp only [Value.substDecl, TypeDecl.tyArg]
      split
      · rename_i j _
        cases hj : τs[j]? with
        | none => simp only [Option.getD_none, Value.ArityOk]
        | some τ' =>
            simp only [Option.getD_some]
            exact hargs.mem (List.mem_of_getElem? hj)
      · trivial
  case cTuple =>
      intro vs ih αs τs hargs h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact Values.ArityOk.map (fun v hv => ih v hv αs τs hargs) h
  case cMutBorrow =>
      intro _ τ_p τ_c ihp ihc αs τs hargs h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ⟨ihp αs τs hargs h.1, ihc αs τs hargs h.2⟩
  case cShrBorrow | cMutLoan | cShrLoan =>
      intro _ τ ih αs τs hargs h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ih αs τs hargs h
  case cBox | cBot =>
      intro τ ih αs τs hargs h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ih αs τs hargs h
  case cAdt =>
      intro T as vs ih αs τs hargs h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      obtain ⟨U_d, hd, hlen, hargs'⟩ := h
      exact ⟨U_d, hd, by simpa using hlen,
        Values.ArityOk.map (fun v hv => ih v hv αs τs hargs) hargs'⟩
  case cCons =>
      intro T n vs υs ihτ ihυ αs τs hargs h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      obtain ⟨U_d, hd, hlen, hargs', hfields⟩ := h
      exact ⟨U_d, hd, by simpa using hlen,
        Values.ArityOk.map (fun v hv => ihτ v hv αs τs hargs) hargs',
        Values.ArityOk.map (fun v hv => ihυ v hv αs τs hargs) hfields⟩
  case cFnPtr =>
      intro n C vs τ ihs ih αs τs hargs h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      have hargs' : Values.ArityOk D (τs.map (Value.shiftLft 0)) :=
        Values.ArityOk.map (fun v _ hv => Value.ArityOk.shiftLft v 0 hv) hargs
      exact ⟨Values.ArityOk.map (fun v hv => ihs v hv _ _ hargs') h.1, ih _ _ hargs' h.2⟩

/-- Every declared field type of every constructor satisfies the arity
    invariant. -/
theorem DeclCtx.WellFormed.ctor_arityOk {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    (n : Nat) {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    τ.ArityOk D := by
  have hmemC : U_d.ctor n ∈ U_d.constructors := by
    simp only [TypeDecl.ctor] at hτ ⊢
    cases hn : U_d.constructors[n]? with
    | none => rw [hn] at hτ; simp at hτ
    | some C => simpa using List.mem_of_getElem? hn
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hτ
  exact Value.WellFormed.arityOk ((hD.1 U U_d hd).2.1 (U_d.ctor n) hmemC k hk)

/-- Every declared field type of every constructor is well formed at the
    declaration's own binders. -/
theorem DeclCtx.WellFormed.ctor_wellFormed {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    (n : Nat) {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    τ.WellFormed D U_d.boundTyVarCtx := by
  have hmemC : U_d.ctor n ∈ U_d.constructors := by
    simp only [TypeDecl.ctor] at hτ ⊢
    cases hn : U_d.constructors[n]? with
    | none => rw [hn] at hτ; simp at hτ
    | some C => simpa using List.mem_of_getElem? hn
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hτ
  exact (hD.1 U U_d hd).2.1 (U_d.ctor n) hmemC k hk

theorem DeclCtx.WellFormed.wellFormedCtors {D : DeclCtx} (h : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) :
    T_d.WellFormedCtors D :=
  (h.1 T T_d hd).2.1

/-- The instantiated field types of a constructor satisfy the arity
    invariant. -/
theorem TypeDecl.fieldTypes_arityOk {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} {n : Nat}
    {αs : List (Option LftVar)} {τs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hargs : Values.ArityOk D τs) :
    Values.ArityOk D (U_d.fieldTypes n αs τs) := by
  refine Values.ArityOk.of_forall (fun w hw => ?_)
  simp only [TypeDecl.fieldTypes] at hw
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hw
  exact Value.ArityOk.substDecl τ _ _ hargs (hD.ctor_arityOk hd n hτ)

/-- Compatible values agree on the ADT arity invariant.

It has to be stated as an *equivalence*: `Compat-Symm` is a primitive rule, so
any induction on `Compat` that concluded in one direction only would not go
through. Stating it as an `Iff` also supplies the missing hypothesis in the
`Compat-Trans` case, where nothing is known a priori about the middle value. -/
private theorem Compat.arityOk_iff {D : DeclCtx} (hD : D.WellFormed) {τ τ' : Value}
    (h : Compat D τ τ') : τ.ArityOk D ↔ τ'.ArityOk D := by
  induction h with
  | refl hv => subst hv; exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₀ ih₁ => exact ih₀.trans ih₁
  | literalValue hv₀ hv₁ =>
      subst hv₀; subst hv₁
      simp [Literal.Val.toType, Value.ArityOk]
  | symbolic hv _ ih =>
      subst hv
      simpa only [Value.ArityOk] using ih
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      exact ⟨fun h => ih₀.mp h.1, fun h => ⟨ih₀.mpr h, ih₁.mpr h⟩⟩
  | tuple hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.ArityOk]
      constructor
      · intro hk
        refine Values.ArityOk.of_forall (fun w hw => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ih i (by omega)).mp (hk.get i (by omega))
      · intro hk
        refine Values.ArityOk.of_forall (fun w hw => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ih i hi).mpr (hk.get i (by omega))
  | mutBorrow hv₀ hv₁ _ _ ihp ihc =>
      subst hv₀; subst hv₁
      simp only [Value.ArityOk]
      exact and_congr ihp ihc
  | shrBorrow hv₀ hv₁ _ ih => subst hv₀; subst hv₁; simpa only [Value.ArityOk] using ih
  | box hv₀ hv₁ _ ih => subst hv₀; subst hv₁; simpa only [Value.ArityOk] using ih
  | mutLoan hv₀ _ ih => subst hv₀; simpa only [Value.ArityOk] using ih
  | shrLoan hv₀ _ ih => subst hv₀; simpa only [Value.ArityOk] using ih
  | resLoan hv₀ hpc hcf hc ihpc ihcf ih =>
      subst hv₀
      constructor
      · exact fun hw => ih.mp hw.2.1
      · intro hw
        have hwc := ih.mpr hw
        exact ⟨ihpc.mpr hwc, hwc, ihcf.mp hwc⟩
  | resBorrow hv₀ _ ih =>
      subst hv₀
      simpa only [Value.ArityOk, and_comm] using ih
  | bot hv₀ _ ih => subst hv₀; simpa only [Value.ArityOk] using ih
  | adt hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨U_d, hd, harity, hargs⟩
        refine ⟨U_d, hd, by omega, Values.ArityOk.of_forall (fun w hw => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ih j (by omega)).mp (hargs.get j (by omega))
      · rintro ⟨U_d, hd, harity, hargs⟩
        refine ⟨U_d, hd, by omega, Values.ArityOk.of_forall (fun w hw => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ih j hj).mpr (hargs.get j (by omega))
  | consAdt hv₀ hv₁ hd hlenα hlenτ hargs hn hf hlenυ hfields ihargs ih =>
      subst hv₀; subst hv₁; subst hf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨U_d', hd', harity, hargs, -⟩
        refine ⟨U_d', hd', by omega, Values.ArityOk.of_forall ?_⟩
        intro w hw
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihargs j (by omega)).mp (hargs.get j (by omega))
      · rintro ⟨U_d', hd', harity, hargs'⟩
        have heq := hd.unique hd'
        subst U_d'
        refine ⟨_, hd, by omega, Values.ArityOk.of_forall ?_,
          Values.ArityOk.of_forall ?_⟩
        · intro w hw
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
          exact (ihargs j hj).mpr (hargs'.get j (by omega))
        · intro w hw
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
          exact (ih k hk).mpr
            ((TypeDecl.fieldTypes_arityOk hD hd hargs').get k (by omega))
  | fnPtr hv₀ hv₁ hlen _ _ ihs ih =>
      subst hv₀; subst hv₁
      simp only [Value.ArityOk]
      refine and_congr ?_ ih
      constructor
      · intro hk
        refine Values.ArityOk.of_forall (fun w hw => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihs i (by omega)).mp (hk.get i (by omega))
      · intro hk
        refine Values.ArityOk.of_forall (fun w hw => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihs i hi).mpr (hk.get i (by omega))

/-! ### Shifting declared types and compatibility

Declared field types are closed (`Value.LC []`), so shifting the bound
lifetimes of an instantiation only shifts the arguments
(`TypeDecl.fieldTypes_shiftLft`). Consequently compatibility and the recursive
part of well-formedness are closed under shifting. -/

/-- Shifting at a cutoff beyond the binders of a locally closed lifetime is the
    identity. -/
theorem LftVar.map_shift_of_LC {A : List Nat} {c : Nat} {a : Option LftVar}
    (h : LftVar.LC A a) (hc : A.length ≤ c) : a.map (LftVar.shift c) = a := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · have hd : d < A.length := by
      simp only [LftVar.LC] at h
      split at h
      · rename_i m hA
        exact (List.getElem?_eq_some_iff.mp hA).1
      · exact h.elim
    simp [LftVar.shift, show ¬ c ≤ d by omega]

/-- Shifting a locally closed lifetime keeps it locally closed under the
    enlarged binder list. -/
theorem LftVar.LC_map_shift {A : List Nat} {c m : Nat} {a : Option LftVar}
    (h : LftVar.LC A a) : LftVar.LC (A.insertIdx c m) (a.map (LftVar.shift c)) := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · trivial
  · trivial
  · by_cases hc : c ≤ d
    · simp only [Option.map_some, LftVar.shift, hc, if_true, LftVar.LC]
      rw [List.getElem?_insertIdx_of_gt (by omega), Nat.add_sub_cancel]
      exact h
    · simp only [Option.map_some, LftVar.shift, hc, if_false, LftVar.LC]
      rw [List.getElem?_insertIdx_of_lt (by omega)]
      exact h

/-- Shifting at a cutoff beyond the binders of a locally closed value is the
    identity. -/
theorem Value.shiftLft_of_LC (τ : Value) :
    ∀ (A : List Nat) (c : Nat), τ.LC A → A.length ≤ c → τ.shiftLft c = τ := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (A : List Nat) (c : Nat), τ.LC A → A.length ≤ c →
      τ.shiftLft c = τ)
    (motive_2 := fun τs => ∀ (A : List Nat) (c : Nat), Values.LC A τs → A.length ≤ c →
      τs.map (Value.shiftLft c) = τs)
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.shiftLft]
  case tuple =>
    intro τs ih A c h hc
    simp only [Value.LC] at h
    simp only [Value.shiftLft, ih A c h hc]
  case mutBorrow =>
    intro α p q ihp ihq A c h hc
    simp only [Value.LC] at h
    simp only [Value.shiftLft, ihp A c h.2.1 hc, ihq A c h.2.2 hc,
      LftVar.map_shift_of_LC h.1 hc]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A c h hc
    simp only [Value.LC] at h
    simp only [Value.shiftLft, ih A c h.2 hc, LftVar.map_shift_of_LC h.1 hc]
  case box | bot =>
    intros
    rename_i ih A c h hc
    simp only [Value.LC] at h
    simp only [Value.shiftLft, ih A c h hc]
  case resBorrow =>
    intro α p β f ihp ihf A c h hc
    simp only [Value.LC] at h
    simp only [Value.shiftLft, ihp A c h.2.1 hc, ihf A c h.2.2.2 hc,
      LftVar.map_shift_of_LC h.1 hc, LftVar.map_shift_of_LC h.2.2.1 hc]
  case resLoan =>
    intro α p q β f ihp ihq ihf A c h hc
    simp only [Value.LC] at h
    simp only [Value.shiftLft, ihp A c h.2.1 hc, ihq A c h.2.2.1 hc, ihf A c h.2.2.2.2 hc,
      LftVar.map_shift_of_LC h.1 hc, LftVar.map_shift_of_LC h.2.2.2.1 hc]
  case adt =>
    intro T αs τs ih A c h hc
    simp only [Value.LC] at h
    have hα : αs.map (·.map (LftVar.shift c)) = αs :=
      (List.map_congr_left (fun a ha => LftVar.map_shift_of_LC (h.1 a ha) hc)).trans
        (List.map_id' αs)
    simp only [Value.shiftLft, ih A c h.2 hc, hα]
  case cons =>
    intro T n τs υs ih ihυ A c h hc
    simp only [Value.LC] at h
    simp only [Value.shiftLft, ih A c h.1 hc, ihυ A c h.2 hc]
  case fnPtr =>
    intro n C τs τ ihs ih A c h hc
    simp only [Value.LC] at h
    have hc' : (n :: A).length ≤ c + 1 := by simpa using hc
    have hC : LftVarConstraint.shift (c + 1) C = C := by
      simp only [LftVarConstraint.shift]
      refine (List.map_congr_left (fun γ hγ => ?_)).trans (List.map_id' C)
      rw [LftVar.map_shift_of_LC (h.1 γ hγ).1 hc', LftVar.map_shift_of_LC (h.1 γ hγ).2 hc']
    simp only [Value.shiftLft, ihs (n :: A) (c + 1) h.2.1 hc', ih (n :: A) (c + 1) h.2.2 hc', hC]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A c h hc
    simp only [Value.LC] at h
    simp only [Value.shiftLft, ih₀ A c h.1 hc, ih₁ A c h.2 hc]
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs A c h hc
    simp only [Values.LC] at h
    simp only [List.map_cons, ih A c h.1 hc, ihs A c h.2 hc]

/-- Shifting keeps a value locally closed under the enlarged binder list. -/
theorem Value.LC_shiftLft (τ : Value) :
    ∀ (A : List Nat) (c m : Nat), τ.LC A → (τ.shiftLft c).LC (A.insertIdx c m) := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (A : List Nat) (c m : Nat), τ.LC A →
      (τ.shiftLft c).LC (A.insertIdx c m))
    (motive_2 := fun τs => ∀ (A : List Nat) (c m : Nat), Values.LC A τs →
      Values.LC (A.insertIdx c m) (τs.map (Value.shiftLft c)))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.shiftLft, Value.LC]
  case tuple =>
    intro τs ih A c m h
    simp only [Value.LC] at h
    simp only [Value.shiftLft, Value.LC]
    exact ih A c m h
  case mutBorrow =>
    intro α p q ihp ihq A c m h
    simp only [Value.LC] at h
    simp only [Value.shiftLft, Value.LC]
    exact ⟨LftVar.LC_map_shift h.1, ihp A c m h.2.1, ihq A c m h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A c m h
    simp only [Value.LC] at h
    simp only [Value.shiftLft, Value.LC]
    exact ⟨LftVar.LC_map_shift h.1, ih A c m h.2⟩
  case box | bot =>
    intros
    rename_i ih A c m h
    simp only [Value.LC] at h
    simp only [Value.shiftLft, Value.LC]
    exact ih A c m h
  case resBorrow =>
    intro α p β f ihp ihf A c m h
    simp only [Value.LC] at h
    simp only [Value.shiftLft, Value.LC]
    exact ⟨LftVar.LC_map_shift h.1, ihp A c m h.2.1, LftVar.LC_map_shift h.2.2.1,
      ihf A c m h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A c m h
    simp only [Value.LC] at h
    simp only [Value.shiftLft, Value.LC]
    exact ⟨LftVar.LC_map_shift h.1, ihp A c m h.2.1, ihq A c m h.2.2.1,
      LftVar.LC_map_shift h.2.2.2.1, ihf A c m h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A c m h
    simp only [Value.LC] at h
    simp only [Value.shiftLft, Value.LC, List.mem_map]
    refine ⟨?_, ih A c m h.2⟩
    rintro _ ⟨a, ha, rfl⟩
    exact LftVar.LC_map_shift (h.1 a ha)
  case cons =>
    intro T n τs υs ih ihυ A c m h
    simp only [Value.LC] at h
    simp only [Value.shiftLft, Value.LC]
    exact ⟨ih A c m h.1, ihυ A c m h.2⟩
  case fnPtr =>
    intro n C τs τ ihs ih A c m h
    simp only [Value.LC] at h
    simp only [Value.shiftLft, Value.LC, LftVarConstraint.shift, List.mem_map]
    refine ⟨?_, ihs (n :: A) (c + 1) m h.2.1, ih (n :: A) (c + 1) m h.2.2⟩
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨LftVar.LC_map_shift (A := n :: A) (h.1 γ hγ).1,
      LftVar.LC_map_shift (A := n :: A) (h.1 γ hγ).2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A c m h
    simp only [Value.LC] at h
    simp only [Value.shiftLft, Value.LC]
    exact ⟨ih₀ A c m h.1, ih₁ A c m h.2⟩
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A c m h
    simp only [Values.LC] at h
    simp only [List.map_cons, Values.LC]
    exact ⟨ih A c m h.1, ihs A c m h.2⟩

/-- Shifting the arguments of an instantiation shifts the instantiated field
    types: declared field types are closed. -/
theorem TypeDecl.fieldTypes_shiftLft {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) (n c : Nat)
    (αs : List (Option LftVar)) (τs : List Value) :
    (U_d.fieldTypes n αs τs).map (Value.shiftLft c) =
      U_d.fieldTypes n (αs.map (·.map (LftVar.shift c))) (τs.map (Value.shiftLft c)) := by
  simp only [TypeDecl.fieldTypes, List.map_map]
  refine List.map_congr_left (fun τ hτ => ?_)
  rw [Function.comp_apply, Value.substDecl_shiftLft,
    Value.shiftLft_of_LC τ [] c (hD.ctor_wellFormed hd n hτ).1 (Nat.zero_le c)]

/-- Compatibility is closed under shifting. -/
theorem Compat.shiftLft {D : DeclCtx} (hD : D.WellFormed) {τ τ' : Value}
    (h : Compat D τ τ') (c : Nat) : Compat D (τ.shiftLft c) (τ'.shiftLft c) := by
  induction h generalizing c with
  | refl hv => subst hv; exact .refl rfl
  | symm _ ih => exact .symm (ih c)
  | trans _ _ ih₀ ih₁ => exact .trans (ih₀ c) (ih₁ c)
  | literalValue hv₀ hv₁ =>
      subst hv₀; subst hv₁
      simp only [Value.shiftLft, Literal.Val.toType]
      exact .literalValue rfl rfl
  | symbolic hv _ ih =>
      subst hv
      simp only [Value.shiftLft]
      exact .symbolic rfl (by simpa only [Value.shiftLft] using ih c)
  | ifThenElse hv _ _ ih₀ ih₁ =>
      subst hv
      simp only [Value.shiftLft]
      exact .ifThenElse rfl (ih₀ c) (ih₁ c)
  | tuple hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.shiftLft]
      exact .tuple rfl rfl (by simpa using hlen)
        (fun i hi => by
          simp only [List.getElem_map]
          exact ih i (by simpa using hi) c)
  | mutBorrow hv₀ hv₁ _ _ ihp ihc =>
      subst hv₀; subst hv₁
      simp only [Value.shiftLft]
      exact .mutBorrow rfl rfl (ihp c) (ihc c)
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.shiftLft]
      exact .shrBorrow rfl rfl (ih c)
  | box hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.shiftLft]
      exact .box rfl rfl (ih c)
  | mutLoan hv₀ _ ih =>
      subst hv₀
      simp only [Value.shiftLft]
      exact .mutLoan rfl (ih c)
  | shrLoan hv₀ _ ih =>
      subst hv₀
      simp only [Value.shiftLft]
      exact .shrLoan rfl (ih c)
  | resLoan hv₀ _ _ _ ihpc ihcf ih =>
      subst hv₀
      simp only [Value.shiftLft]
      exact .resLoan rfl (ihpc c) (ihcf c) (ih c)
  | resBorrow hv₀ _ ih =>
      subst hv₀
      simp only [Value.shiftLft]
      exact .resBorrow rfl (by simpa only [Value.shiftLft] using ih c)
  | bot hv₀ _ ih =>
      subst hv₀
      simp only [Value.shiftLft]
      exact .bot rfl (ih c)
  | adt hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.shiftLft]
      exact .adt rfl rfl (by simpa using hlenα) (by simpa using hlen)
        (fun j hj => by
          simp only [List.getElem_map]
          exact ih j (by simpa using hj) c)
  | @consAdt _ _ T U_d n as' ts ts' υs τf
      hv₀ hv₁ hd hlenα hlenArgs _ hn hf hlenυ _ ihargs ih =>
      subst hv₀; subst hv₁; subst hf
      simp only [Value.shiftLft]
      refine .consAdt (τf := (U_d.fieldTypes n as' ts').map (Value.shiftLft c)) rfl rfl hd
        (by simpa using hlenα) (by simpa using hlenArgs) ?_ hn ?_ ?_ ?_
      · intro j hj
        simp only [List.getElem_map]
        exact ihargs j (by simpa using hj) c
      · exact (TypeDecl.fieldTypes_shiftLft hD hd n c as' ts').symm
      · simpa using hlenυ
      · intro k hk
        simp only [List.getElem_map]
        exact ih k (by simpa using hk) c
  | fnPtr hv₀ hv₁ hlen _ _ ihs ih =>
      subst hv₀; subst hv₁
      simp only [Value.shiftLft]
      exact .fnPtr rfl rfl (by simpa using hlen)
        (fun k hk => by
          simp only [List.getElem_map]
          exact ihs k (by simpa using hk) (c + 1))
        (ih (c + 1))

/-- The recursive part of well-formedness is closed under shifting. -/
theorem Value.WellFormedRec.shiftLft {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    ∀ τ : Value, ∀ c, τ.WellFormedRec D Δ → (τ.shiftLft c).WellFormedRec D Δ := by
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cLit | cVar | cSymbolic => intros; simpa only [Value.shiftLft]
  case cTuple =>
      intro vs ih c h
      rw [Value.WellFormedRec.tuple_iff] at h
      simp only [Value.shiftLft, Value.WellFormedRec.tuple_iff, List.mem_map]
      rintro _ ⟨v, hv, rfl⟩
      exact ih v hv c (h v hv)
  case cMutBorrow =>
      intro _ τ_p τ_c ihp ihc c h
      rw [Value.WellFormedRec.mutBorrow_iff] at h
      simp only [Value.shiftLft, Value.WellFormedRec.mutBorrow_iff]
      exact ⟨Compat.shiftLft hD h.1 c, ihp c h.2.1, ihc c h.2.2⟩
  case cShrBorrow =>
      intro _ τ ih c h
      rw [Value.WellFormedRec.shrBorrow_iff] at h
      simpa only [Value.shiftLft, Value.WellFormedRec.shrBorrow_iff] using ih c h
  case cMutLoan =>
      intro _ τ ih c h
      rw [Value.WellFormedRec.mutLoan_iff] at h
      simpa only [Value.shiftLft, Value.WellFormedRec.mutLoan_iff] using ih c h
  case cShrLoan =>
      intro _ τ ih c h
      rw [Value.WellFormedRec.shrLoan_iff] at h
      simpa only [Value.shiftLft, Value.WellFormedRec.shrLoan_iff] using ih c h
  case cBox =>
      intro τ ih c h
      rw [Value.WellFormedRec.box_iff] at h
      simpa only [Value.shiftLft, Value.WellFormedRec.box_iff] using ih c h
  case cBot =>
      intro τ ih c h
      rw [Value.WellFormedRec.bot_iff] at h
      simpa only [Value.shiftLft, Value.WellFormedRec.bot_iff] using ih c h
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf c h
      rw [Value.WellFormedRec.resLoan_iff] at h
      simp only [Value.shiftLft, Value.WellFormedRec.resLoan_iff]
      exact ⟨Compat.shiftLft hD h.1 c, Compat.shiftLft hD h.2.1 c,
        ihp c h.2.2.1, ihc c h.2.2.2.1, ihf c h.2.2.2.2⟩
  case cResBorrow =>
      intro _ _ _ _ ihp ihf c h
      rw [Value.WellFormedRec.resBorrow_iff] at h
      simp only [Value.shiftLft, Value.WellFormedRec.resBorrow_iff]
      exact ⟨Compat.shiftLft hD h.1 c, ihp c h.2.1, ihf c h.2.2⟩
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ c h
      rw [Value.WellFormedRec.ifThenElse_iff] at h
      simp only [Value.shiftLft, Value.WellFormedRec.ifThenElse_iff]
      exact ⟨Compat.shiftLft hD h.1 c, ih₀ c h.2.1, ih₁ c h.2.2⟩
  case cFnPtr =>
      intro n C vs τ ihs ih c h
      rw [Value.WellFormedRec.fnPtr_iff] at h
      simp only [Value.shiftLft, Value.WellFormedRec.fnPtr_iff, List.mem_map]
      refine ⟨?_, ih (c + 1) h.2⟩
      rintro _ ⟨v, hv, rfl⟩
      exact ihs v hv (c + 1) (h.1 v hv)
  case cAdt =>
      intro T as vs ih c h
      rw [Value.WellFormedRec.adt_iff] at h
      obtain ⟨⟨U_d, hd, hlenα, hlenτ⟩, hwf⟩ := h
      simp only [Value.shiftLft, Value.WellFormedRec.adt_iff, List.mem_map]
      refine ⟨⟨U_d, hd, by simpa using hlenα, by simpa using hlenτ⟩, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact ih v hv c (hwf v hv)
  case cCons =>
      intro T n vs υs ihτ ihυ c h
      rw [Value.WellFormedRec.cons_iff] at h
      obtain ⟨hargsWf, ⟨U_d, hd, hlenτ, hn, hlen, hfields⟩, hυ⟩ := h
      have hmap : U_d.fieldTypes n (List.replicate U_d.lifetimes.length none)
            (vs.map (Value.shiftLft c)) =
          (U_d.fieldTypes n (List.replicate U_d.lifetimes.length none) vs).map
            (Value.shiftLft c) := by
        rw [TypeDecl.fieldTypes_shiftLft hD hd]
        simp
      simp only [Value.shiftLft, Value.WellFormedRec.cons_iff, List.mem_map]
      refine ⟨?_, ⟨U_d, hd, by simpa using hlenτ, hn, ?_, ?_⟩, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact ihτ v hv c (hargsWf v hv)
      · rw [hmap]; simpa using hlen
      · simp only [hmap, List.getElem_map, List.length_map]
        intro k hk hk'
        exact Compat.shiftLft hD (hfields k hk (by simpa using hk')) c
      · rintro _ ⟨v, hv, rfl⟩
        exact ihυ v hv c (hυ v hv)

/-- Compatibility is preserved by instantiating a declaration's binders.

`Compat-Cons-Adt` compares the fields against the *declared* field types, so the
instantiation has to be pushed through `TypeDecl.fieldTypes`; that is
`TypeDecl.fieldTypes_substDecl`, whence the declaration-context well-formedness
hypothesis. -/
theorem Compat.substDecl {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl}
    {αs : List (Option LftVar)} {τs : List Value}
    {τ τ' : Value} (h : Compat D τ τ') (ha : τ.ArityOk D) :
    Compat D (τ.substDecl T_d αs τs) (τ'.substDecl T_d αs τs) := by
  revert ha
  induction h generalizing αs τs with
  | refl hv => subst hv; intro _; exact .refl rfl
  | literalValue hv₀ hv₁ =>
      subst hv₀; subst hv₁
      intro ha
      simp only [Value.substDecl, Literal.Val.toType]
      exact .literalValue rfl rfl
  | symbolic hv h ih =>
      subst hv
      intro ha
      simp only [Value.substDecl]
      exact .symbolic rfl (by simpa only [Value.substDecl] using ih ha)
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      intro ha
      simp only [Value.substDecl]
      exact .ifThenElse rfl (ih₀ ha.1) (ih₁ ha.2)
  | symm hsym ih => intro ha; exact .symm (ih ((Compat.arityOk_iff hD hsym).mpr ha))
  | trans h₀ h₁ ih₀ ih₁ =>
      intro ha
      exact .trans (ih₀ ha) (ih₁ ((Compat.arityOk_iff hD h₀).mp ha))
  | tuple hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substDecl]
      exact .tuple rfl rfl (by simpa using hlen)
        (fun i hi => by
          simp only [List.getElem_map]
          exact ih i (by simpa using hi) (ha.get i (by simpa using hi)))
  | mutBorrow hv₀ hv₁ _ _ ihp ihc =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substDecl]
      exact .mutBorrow rfl rfl (ihp ha.1) (ihc ha.2)
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substDecl]
      exact .shrBorrow rfl rfl (ih ha)
  | box hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substDecl]
      exact .box rfl rfl (ih ha)
  | mutLoan hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [Value.substDecl]
      exact .mutLoan rfl (ih ha)
  | shrLoan hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [Value.substDecl]
      exact .shrLoan rfl (ih ha)
  | resLoan hv₀ _ _ _ ihpc ihcf ih =>
      subst hv₀
      intro ha
      simp only [Value.substDecl]
      exact .resLoan rfl (ihpc ha.1) (ihcf ha.2.1) (ih ha.2.1)
  | resBorrow hv₀ _ ih =>
      subst hv₀
      intro ha
      simp only [Value.substDecl]
      exact .resBorrow rfl (by
        simpa only [Value.substDecl] using ih ⟨ha.2, ha.1⟩)
  | bot hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [Value.substDecl]
      exact .bot rfl (ih ha)
  | adt hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substDecl]
      obtain ⟨_, _, _, hargs⟩ := ha
      exact .adt rfl rfl (by simpa using hlenα) (by simpa using hlen)
        (fun j hj => by
          simp only [List.getElem_map]
          exact ih j (by simpa using hj) (hargs.get j (by simpa using hj)))
  | @consAdt _ _ T U_d n as' ts ts' υs τf
      hv₀ hv₁ hd hlenα hlenArgs hargs hn hf hlenυ _ ihargs ih =>
      subst hv₀; subst hv₁; subst hf
      intro ha
      simp only [Value.substDecl]
      obtain ⟨U_d', hd', hlenSource, hargsSource, hfieldsSource⟩ := ha
      have heq := hd.unique hd'
      subst U_d'
      have hlenτ : U_d.typeVars.length ≤ ts'.length := by omega
      refine .consAdt (τf := (U_d.fieldTypes n as' ts').map
          (Value.substDecl T_d αs τs)) rfl rfl hd
        (by simpa using hlenα) (by simpa using hlenArgs) ?_ hn ?_ ?_ ?_
      · intro j hj
        simp only [List.getElem_map]
        exact ihargs j (by simpa using hj) (hargsSource.get j (by simpa using hj))
      · exact (TypeDecl.fieldTypes_substDecl hD (T_d := T_d) (αs := αs)
          (τs := τs) (βs := as') hd hlenτ).symm
      · simpa using hlenυ
      · intro k hk
        simp only [List.getElem_map]
        exact ih k (by simpa using hk) (hfieldsSource.get k (by simpa using hk))
  | fnPtr hv₀ hv₁ hlen _ _ ihs ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substDecl]
      exact .fnPtr rfl rfl (by simpa using hlen)
        (fun k hk => by
          simp only [List.getElem_map]
          exact ihs k (by simpa using hk) (ha.1.get k (by simpa using hk)))
        (ih ha.2)




/-! ### Well-formedness survives instantiation

Instantiating a declaration's binders inside a *declared* type yields a type
that is well formed in the ambient context. The type-variable case is exactly
why `Value.WellFormed` carries a type-variable context: a declared type may
mention the declaration's own type variables, and instantiation replaces each of
them by one of the supplied arguments, whose well-formedness is a hypothesis. -/

/-- A lifetime-argument lookup is empty or one of the supplied arguments. -/
theorem TypeDecl.lftArg_eq_none_or_mem {L : Type} {T_d : TypeDecl}
    {αs : List (Option L)} {α : Lifetime} :
    T_d.lftArg αs α = none ∨ T_d.lftArg αs α ∈ αs := by
  unfold TypeDecl.lftArg
  split
  · rename_i i _
    cases h : αs[i]? with
    | none => left; rfl
    | some a => right; simpa using List.mem_of_getElem? h
  · left; rfl

private theorem TypeDecl.LC_substLftVar {T_d : TypeDecl} {A : List Nat}
    {αs : List (Option LftVar)} {a : Option LftVar}
    (ha : LftVar.LC A a) (hαs : ∀ α ∈ αs, LftVar.LC A α) :
    LftVar.LC A (T_d.substLftVar αs a) := by
  rcases a with _ | ⟨α⟩ | b
  · trivial
  · simp only [TypeDecl.substLftVar]
    rcases TypeDecl.lftArg_eq_none_or_mem (T_d := T_d) (αs := αs) (α := α) with h | h
    · rw [h]; trivial
    · exact hαs _ h
  · exact ha

/-- Instantiation keeps a value locally closed, provided the arguments are. -/
theorem Value.LC_substDecl {T_d : TypeDecl} (τ : Value) :
    ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Value),
      τ.LC A → (∀ α ∈ αs, LftVar.LC A α) → Values.LC A τs →
        (τ.substDecl T_d αs τs).LC A := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Value),
      τ.LC A → (∀ α ∈ αs, LftVar.LC A α) → Values.LC A τs →
        (τ.substDecl T_d αs τs).LC A)
    (motive_2 := fun vs => ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Value),
      Values.LC A vs → (∀ α ∈ αs, LftVar.LC A α) → Values.LC A τs →
        Values.LC A (vs.map (Value.substDecl T_d αs τs)))
    (t := τ)
  case lit | symbolic => intros; simp only [Value.substDecl, Value.LC]
  case var =>
    intro a A αs τs _ _ hτs
    simp only [Value.substDecl, TypeDecl.tyArg]
    split
    · rename_i j _
      cases hj : τs[j]? with
      | none => simp only [Option.getD_none, Value.LC]
      | some τ' =>
          simpa only [Option.getD_some] using
            Values.LC_iff.mp hτs τ' (List.mem_of_getElem? hj)
    · trivial
  case tuple =>
    intro vs ih A αs τs h hα hτ
    simp only [Value.LC] at h
    simp only [Value.substDecl, Value.LC]
    exact ih A αs τs h hα hτ
  case mutBorrow =>
    intro α p q ihp ihq A αs τs h hα hτ
    simp only [Value.LC] at h
    simp only [Value.substDecl, Value.LC]
    exact ⟨TypeDecl.LC_substLftVar h.1 hα, ihp A αs τs h.2.1 hα hτ, ihq A αs τs h.2.2 hα hτ⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A αs τs h hα hτ
    simp only [Value.LC] at h
    simp only [Value.substDecl, Value.LC]
    exact ⟨TypeDecl.LC_substLftVar h.1 hα, ih A αs τs h.2 hα hτ⟩
  case box | bot =>
    intros
    rename_i ih A αs τs h hα hτ
    simp only [Value.LC] at h
    simp only [Value.substDecl, Value.LC]
    exact ih A αs τs h hα hτ
  case resBorrow =>
    intro α p β f ihp ihf A αs τs h hα hτ
    simp only [Value.LC] at h
    simp only [Value.substDecl, Value.LC]
    exact ⟨TypeDecl.LC_substLftVar h.1 hα, ihp A αs τs h.2.1 hα hτ,
      TypeDecl.LC_substLftVar h.2.2.1 hα, ihf A αs τs h.2.2.2 hα hτ⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A αs τs h hα hτ
    simp only [Value.LC] at h
    simp only [Value.substDecl, Value.LC]
    exact ⟨TypeDecl.LC_substLftVar h.1 hα, ihp A αs τs h.2.1 hα hτ,
      ihq A αs τs h.2.2.1 hα hτ, TypeDecl.LC_substLftVar h.2.2.2.1 hα,
      ihf A αs τs h.2.2.2.2 hα hτ⟩
  case adt =>
    intro T βs vs ih A αs τs h hα hτ
    simp only [Value.LC] at h
    simp only [Value.substDecl, Value.LC, List.mem_map]
    refine ⟨?_, ih A αs τs h.2 hα hτ⟩
    rintro _ ⟨b, hb, rfl⟩
    exact TypeDecl.LC_substLftVar (h.1 b hb) hα
  case cons =>
    intro T n vs υs ih ihυ A αs τs h hα hτ
    simp only [Value.LC] at h
    simp only [Value.substDecl, Value.LC]
    exact ⟨ih A αs τs h.1 hα hτ, ihυ A αs τs h.2 hα hτ⟩
  case fnPtr =>
    intro n C vs τ ihs ih A αs τs h hα hτ
    simp only [Value.LC] at h
    have hα' : ∀ α ∈ αs.map (·.map (LftVar.shift 0)), LftVar.LC (n :: A) α := by
      simp only [List.mem_map]
      rintro _ ⟨a, ha, rfl⟩
      exact LftVar.LC_map_shift (c := 0) (m := n) (hα a ha)
    have hτ' : Values.LC (n :: A) (τs.map (Value.shiftLft 0)) := by
      rw [Values.LC_iff] at hτ ⊢
      simp only [List.mem_map]
      rintro _ ⟨v, hv, rfl⟩
      exact Value.LC_shiftLft v A 0 n (hτ v hv)
    simp only [Value.substDecl, Value.LC, TypeDecl.substConstraints, List.mem_map]
    refine ⟨?_, ihs (n :: A) _ _ h.2.1 hα' hτ', ih (n :: A) _ _ h.2.2 hα' hτ'⟩
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨TypeDecl.LC_substLftVar (h.1 γ hγ).1 hα', TypeDecl.LC_substLftVar (h.1 γ hγ).2 hα'⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A αs τs h hα hτ
    simp only [Value.LC] at h
    simp only [Value.substDecl, Value.LC]
    exact ⟨ih₀ A αs τs h.1 hα hτ, ih₁ A αs τs h.2 hα hτ⟩
  case nil => intros; trivial
  case cons =>
    intro v vs ih ihs A αs τs h hα hτ
    simp only [Values.LC] at h
    simp only [List.map_cons, Values.LC]
    exact ⟨ih A αs τs h.1 hα hτ, ihs A αs τs h.2 hα hτ⟩

/-- The recursive part of well-formedness is preserved by instantiating a
    declaration's binders. -/
theorem Value.WellFormedRec.substDecl {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {Δ : TyVarCtx} :
    ∀ τ : Value, ∀ (αs : List (Option LftVar)) (τs : List Value),
      T_d.typeVars.length = τs.length → (∀ v ∈ τs, v.WellFormedRec D Δ) →
      τ.WellFormedRec D T_d.boundTyVarCtx → τ.ArityOk D →
        (τ.substDecl T_d αs τs).WellFormedRec D Δ := by
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cLit => intros; simp only [Value.substDecl, Value.WellFormedRec.lit_iff]
  case cSymbolic => intros; simp only [Value.substDecl, Value.WellFormedRec.symbolic_iff]
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ αs τs hlen hargs h ha
      rw [Value.WellFormedRec.ifThenElse_iff] at h
      simp only [Value.substDecl, Value.WellFormedRec.ifThenElse_iff]
      exact ⟨Compat.substDecl hD h.1 ha.1, ih₀ αs τs hlen hargs h.2.1 ha.1,
        ih₁ αs τs hlen hargs h.2.2 ha.2⟩
  case cVar =>
      intro a αs τs hlen hargs hv _
      -- A *declared* type is well formed at the declaration's own binders, so
      -- `a` is one of them and the lookup succeeds; instantiation then replaces
      -- it by one of the arguments, whose well-formedness is `hargs`.
      rw [Value.WellFormedRec.var_iff] at hv
      simp only [TypeDecl.boundTyVarCtx, Set.mem_ofPred_eq,
        TypeDecl.boundTypeVars, List.mem_toFinset, List.mem_map] at hv
      obtain ⟨b, hb, rfl⟩ := hv
      simp only [Value.substDecl, TypeDecl.tyArg]
      cases hidx : T_d.typeVars.findIdx? (fun c => c.name = b.name) with
      | none =>
          exact absurd (List.findIdx?_eq_none_iff.mp hidx b hb) (by simp)
      | some j =>
          have hj : j < τs.length := by
            obtain ⟨hlt, -, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx
            omega
          simp only [List.getElem?_eq_getElem hj, Option.getD_some]
          exact hargs τs[j] (List.getElem_mem hj)
  case cTuple =>
      intro vs ih αs τs hlen hargs h ha
      rw [Value.WellFormedRec.tuple_iff] at h
      simp only [Value.substDecl, Value.WellFormedRec.tuple_iff, List.mem_map]
      rintro _ ⟨v, hv, rfl⟩
      exact ih v hv αs τs hlen hargs (h v hv) (ha.mem hv)
  case cFnPtr =>
      intro n C vs τ ihs ih αs τs hlen hargs h ha
      rw [Value.WellFormedRec.fnPtr_iff] at h
      have hlen' : T_d.typeVars.length = (τs.map (Value.shiftLft 0)).length := by
        simpa using hlen
      have hargs' : ∀ v ∈ τs.map (Value.shiftLft 0), v.WellFormedRec D Δ := by
        simp only [List.mem_map]
        rintro _ ⟨v, hv, rfl⟩
        exact Value.WellFormedRec.shiftLft hD v 0 (hargs v hv)
      simp only [Value.substDecl, Value.WellFormedRec.fnPtr_iff, List.mem_map]
      refine ⟨?_, ih _ _ hlen' hargs' h.2 ha.2⟩
      rintro _ ⟨v, hv, rfl⟩
      exact ihs v hv _ _ hlen' hargs' (h.1 v hv) (ha.1.mem hv)
  case cMutBorrow =>
      intro _ τ_p τ_c ihp ihc αs τs hlen hargs h ha
      rw [Value.WellFormedRec.mutBorrow_iff] at h
      simp only [Value.substDecl, Value.WellFormedRec.mutBorrow_iff]
      exact ⟨Compat.substDecl hD h.1 ha.1, ihp αs τs hlen hargs h.2.1 ha.1,
        ihc αs τs hlen hargs h.2.2 ha.2⟩
  case cShrBorrow =>
      intro _ _ ih αs τs hlen hargs h ha
      rw [Value.WellFormedRec.shrBorrow_iff] at h
      simpa only [Value.substDecl, Value.WellFormedRec.shrBorrow_iff] using
        ih αs τs hlen hargs h ha
  case cMutLoan =>
      intro _ _ ih αs τs hlen hargs h ha
      rw [Value.WellFormedRec.mutLoan_iff] at h
      simpa only [Value.substDecl, Value.WellFormedRec.mutLoan_iff] using
        ih αs τs hlen hargs h ha
  case cShrLoan =>
      intro _ _ ih αs τs hlen hargs h ha
      rw [Value.WellFormedRec.shrLoan_iff] at h
      simpa only [Value.substDecl, Value.WellFormedRec.shrLoan_iff] using
        ih αs τs hlen hargs h ha
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf αs τs hlen hargs h ha
      rw [Value.WellFormedRec.resLoan_iff] at h
      simp only [Value.substDecl, Value.WellFormedRec.resLoan_iff]
      exact ⟨Compat.substDecl hD h.1 ha.1, Compat.substDecl hD h.2.1 ha.1,
        ihp αs τs hlen hargs h.2.2.1 ha.1, ihc αs τs hlen hargs h.2.2.2.1 ha.2.1,
        ihf αs τs hlen hargs h.2.2.2.2 ha.2.2⟩
  case cResBorrow =>
      intro _ _ _ _ ihp ihf αs τs hlen hargs h ha
      rw [Value.WellFormedRec.resBorrow_iff] at h
      simp only [Value.substDecl, Value.WellFormedRec.resBorrow_iff]
      exact ⟨Compat.substDecl hD h.1 ha.1, ihp αs τs hlen hargs h.2.1 ha.1,
        ihf αs τs hlen hargs h.2.2 ha.2⟩
  case cBox =>
      intro _ ih αs τs hlen hargs h ha
      rw [Value.WellFormedRec.box_iff] at h
      simpa only [Value.substDecl, Value.WellFormedRec.box_iff] using
        ih αs τs hlen hargs h ha
  case cBot =>
      intro _ ih αs τs hlen hargs h ha
      rw [Value.WellFormedRec.bot_iff] at h
      simpa only [Value.substDecl, Value.WellFormedRec.bot_iff] using
        ih αs τs hlen hargs h ha
  case cAdt =>
      intro T as vs ih αs τs hlen hargs h ha
      rw [Value.WellFormedRec.adt_iff] at h
      simp only [Value.substDecl, Value.WellFormedRec.adt_iff, List.mem_map]
      obtain ⟨⟨U_d, hd, hlenα, hlenτ⟩, hwf⟩ := h
      obtain ⟨U_d', hd', _, hargs'⟩ := ha
      have heq := hd.unique hd'
      subst U_d'
      refine ⟨⟨U_d, hd, by simpa using hlenα, by simpa using hlenτ⟩, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact ih v hv αs τs hlen hargs (hwf v hv) (hargs'.mem hv)
  case cCons =>
      intro T n vs υs ihτ ihυ αs τs hlen hargs h ha
      rw [Value.WellFormedRec.cons_iff] at h
      obtain ⟨hargsWf, ⟨U_d, hd, hlenτ', hn, hlenF, hfields⟩, hυ⟩ := h
      obtain ⟨U_d', hd', _, hargsArity, hfieldsArity⟩ := ha
      have heq := hd.unique hd'
      subst U_d'
      have hlenτ : U_d.typeVars.length ≤ vs.length := le_of_eq hlenτ'
      have hmap : (U_d.fieldTypes n (List.replicate U_d.lifetimes.length none) vs).map
            (Value.substDecl T_d αs τs)
          = U_d.fieldTypes n
              (List.replicate U_d.lifetimes.length none)
              (vs.map (Value.substDecl T_d αs τs)) := by
        simpa [TypeDecl.substLftVar] using (TypeDecl.fieldTypes_substDecl hD (T_d := T_d)
          (αs := αs) (τs := τs) (βs := List.replicate U_d.lifetimes.length none) hd hlenτ)
      simp only [Value.substDecl, Value.WellFormedRec.cons_iff, List.mem_map]
      refine ⟨?_, ⟨U_d, hd, by simpa using hlenτ', hn, ?_, ?_⟩, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact ihτ v hv αs τs hlen hargs (hargsWf v hv) (hargsArity.mem hv)
      · rw [← hmap]; simpa using hlenF
      · -- rewrite the goal wholesale rather than under the index, so that the
        -- index bounds stay type-correct
        simp only [← hmap, List.getElem_map, List.length_map]
        intro k hk hk'
        exact Compat.substDecl hD (hfields k hk (by simpa using hk'))
          ((TypeDecl.fieldTypes_arityOk hD hd hargsArity).get k hk)
      · rintro _ ⟨υ, hυ', rfl⟩
        exact ihυ υ hυ' αs τs hlen hargs (hυ υ hυ') (hfieldsArity.mem hυ')

/-- Well-formedness is preserved by instantiating a declaration's binders with
    arguments that are not bound lifetimes. -/
theorem Value.WellFormed.substDecl {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option LftVar)} {τs : List Value}
    (hαs : ∀ α ∈ αs, LftVar.LC [] α)
    (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ τ ∈ τs, τ.WellFormed D Δ) {τ : Value}
    (h : τ.WellFormed D T_d.boundTyVarCtx) (ha : τ.ArityOk D) :
    (τ.substDecl T_d αs τs).WellFormed D Δ :=
  ⟨Value.LC_substDecl τ [] αs τs h.1 hαs (Values.LC_iff.mpr (fun v hv => (hargs v hv).1)),
    Value.WellFormedRec.substDecl hD τ αs τs hlen (fun v hv => (hargs v hv).2) h.2 ha⟩

/-- **The instantiated field types of a constructor are well formed.**

This is what lets a proof descend through `Subtype-Cons-Adt` and
`Subtype-Adt-Struct`, whose field premises compare a value against the *declared*
field types instantiated at the ADT's arguments. -/
theorem TypeDecl.fieldTypes_wellFormed {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option LftVar)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Value.adt T αs τs).WellFormed D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      (T_d.fieldTypes n αs τs)[k].WellFormed D Δ := by
  intro k hk
  have hadtIff := hadt
  rw [Value.WellFormed.adt_iff] at hadtIff
  obtain ⟨⟨T_d', hd', hlenα, hlenτ⟩, hargs, hαs⟩ := hadtIff
  have heq := hd.unique hd'
  subst T_d'
  have hk' : k < (T_d.ctor n).fields.length := by
    simpa [TypeDecl.fieldTypes] using hk
  have hmemC : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hk' ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hk'; simp at hk'
    | some C => simpa using List.mem_of_getElem? hn
  -- the declared field is well formed at the declaration's own binders …
  have hfield := (hD.1 T T_d hd).2.1 (T_d.ctor n) hmemC k hk'
  -- … and instantiation transports it to the ambient context
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  exact Value.WellFormed.substDecl hD hαs hlenτ hargs hfield
    (hD.ctor_arityOk hd n (List.getElem_mem hk'))

/-- The side conditions under which two instantiations of a *declared* type are
    both well formed, bundled so that they can be threaded through an induction
    without multiplying the antecedents. -/
structure SubstWfOk (D : DeclCtx) (T_d : TypeDecl) (Δ : TyVarCtx)
    (τs τs' : List Value) : Prop where
  /-- the declarations are well formed -/
  decls : D.WellFormed
  /-- both argument lists have the declared arity -/
  len : T_d.typeVars.length = τs.length
  /-- … -/
  len' : T_d.typeVars.length = τs'.length
  /- Only the lifetime-independent part of well-formedness is asked for: local
     closure is not preserved by subtyping (`∅ ≤ ⟨0, i⟩`), and no consumer of
     this bundle needs it. -/
  /-- both argument lists are recursively well formed in the ambient context -/
  args : ∀ v ∈ τs, v.WellFormedRec D Δ
  /-- … -/
  args' : ∀ v ∈ τs', v.WellFormedRec D Δ
  /-- corresponding arguments have the same shape -/
  shape : τs.map Value.shape = τs'.map Value.shape

/-- **Two instantiations of the same declared type are compatible** as soon as
the type arguments have the same shapes.

This is the `Compat` companion of `Value.shape_substDecl`: shapes alone do not
give compatibility (`Compat.ofShape` needs well-formedness), but both
instantiations of a *declared* type are well formed by
`Value.WellFormed.substDecl`, which supplies exactly the missing premises. -/
theorem Value.compat_substDecl {D : DeclCtx}
    {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs')
    {τ : Value} (hwf : τ.WellFormed D T_d.boundTyVarCtx) (ha : τ.ArityOk D) :
    Compat D (τ.substDecl T_d αs τs) (τ.substDecl T_d αs' τs') :=
  Compat.ofShapeRec
    (Value.WellFormedRec.substDecl hok.decls τ αs τs hok.len hok.args hwf.2 ha)
    (Value.WellFormedRec.substDecl hok.decls τ αs' τs' hok.len' hok.args' hwf.2 ha)
    (Value.shape_substDecl hok.shape τ)

/-- **The instantiated field types of a constructor are compatible across two
    instantiations of the same declared type.**  This is `Value.compat_substDecl`
    read at the declared field types. -/
theorem TypeDecl.fieldTypes_compat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat}
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Value.adt T αs τs).WellFormed D Δ)
    (hadt' : (Value.adt T αs' τs').WellFormed D Δ)
    (hshape : τs.map Value.shape = τs'.map Value.shape)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (hk' : k < (T_d.fieldTypes n αs' τs').length) :
    Compat D (T_d.fieldTypes n αs τs)[k]
      (T_d.fieldTypes n αs' τs')[k] := by
  obtain ⟨⟨T_d₀, hd₀, -, hlenτ⟩, hargs, -⟩ := Value.WellFormed.adt_iff.mp hadt
  obtain ⟨⟨T_d₁, hd₁, -, hlenτ'⟩, hargs', -⟩ := Value.WellFormed.adt_iff.mp hadt'
  have heq₀ := hd.unique hd₀
  have heq₁ := hd.unique hd₁
  subst T_d₀
  subst T_d₁
  have hk₀ : k < (T_d.ctor n).fields.length := by
    simpa [TypeDecl.fieldTypes] using hk
  have hmemC : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hk₀ ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hk₀; simp at hk₀
    | some C => simpa using List.mem_of_getElem? hn
  have hfield := (hD.1 T T_d hd).2.1 (T_d.ctor n) hmemC k hk₀
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  exact Value.compat_substDecl
    ⟨hD, hlenτ, hlenτ', fun v hv => (hargs v hv).toRec,
      fun v hv => (hargs' v hv).toRec, hshape⟩ hfield
    (Value.WellFormed.arityOk hfield)

private theorem TypeDecl.ctor_mem_of_lt {T_d : TypeDecl} {n k : Nat}
    (hk : k < (T_d.ctor n).fields.length) : T_d.ctor n ∈ T_d.constructors := by
  simp only [TypeDecl.ctor] at hk ⊢
  cases hn : T_d.constructors[n]? with
  | none => rw [hn] at hk; simp at hk
  | some C => simpa using List.mem_of_getElem? hn

/-- `TypeDecl.fieldTypes_wellFormed` for the lifetime-independent part of
    well-formedness. -/
theorem TypeDecl.fieldTypes_wellFormedRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option LftVar)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Value.adt T αs τs).WellFormedRec D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      (T_d.fieldTypes n αs τs)[k].WellFormedRec D Δ := by
  intro k hk
  obtain ⟨⟨T_d', hd', -, hlenτ⟩, hargs⟩ := Value.WellFormedRec.adt_iff.mp hadt
  have heq := hd.unique hd'
  subst T_d'
  have hk' : k < (T_d.ctor n).fields.length := by
    simpa [TypeDecl.fieldTypes] using hk
  have hfield := (hD.1 T T_d hd).2.1 (T_d.ctor n) (TypeDecl.ctor_mem_of_lt hk') k hk'
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  exact Value.WellFormedRec.substDecl hD _ αs τs hlenτ hargs hfield.2
    (hD.ctor_arityOk hd n (List.getElem_mem hk'))

/-- `TypeDecl.fieldTypes_compat` for the lifetime-independent part of
    well-formedness. -/
theorem TypeDecl.fieldTypes_compatRec {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat}
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Value.adt T αs τs).WellFormedRec D Δ)
    (hadt' : (Value.adt T αs' τs').WellFormedRec D Δ)
    (hshape : τs.map Value.shape = τs'.map Value.shape)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (hk' : k < (T_d.fieldTypes n αs' τs').length) :
    Compat D (T_d.fieldTypes n αs τs)[k]
      (T_d.fieldTypes n αs' τs')[k] := by
  have hk₀ : k < (T_d.ctor n).fields.length := by
    simpa [TypeDecl.fieldTypes] using hk
  have hfield := (hD.1 T T_d hd).2.1 (T_d.ctor n) (TypeDecl.ctor_mem_of_lt hk₀) k hk₀
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  exact Compat.ofShapeRec
    (by simpa only [TypeDecl.fieldTypes, List.getElem_map] using
      TypeDecl.fieldTypes_wellFormedRec (n := n) hD hd hadt k hk)
    (by simpa only [TypeDecl.fieldTypes, List.getElem_map] using
      TypeDecl.fieldTypes_wellFormedRec (n := n) hD hd hadt' k hk')
    (Value.shape_substDecl hshape _)

/-- Between values satisfying the recursive part of well-formedness,
    compatibility is equality of shapes. -/
theorem Compat.iff_shape {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (hv : v.WellFormedRec D Δ) (hw : w.WellFormedRec D Δ) :
    Compat D v w ↔ v.shape = w.shape :=
  ⟨Compat.toShape, Compat.ofShapeRec hv hw⟩

/-- The field condition of a constructor application only depends on the shapes
    of its arguments and fields. -/
theorem consFields_of_shape {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat} (hd : D.HasTypeDecl T T_d)
    {τs τs' υs υs' : List Value}
    (hτ : τs.map Value.shape = τs'.map Value.shape)
    (hυ : υs.map Value.shape = υs'.map Value.shape)
    (hlen' : T_d.typeVars.length = τs'.length)
    (hτw' : ∀ τ ∈ τs', τ.WellFormedRec D Δ) (hυw' : ∀ υ ∈ υs', υ.WellFormedRec D Δ)
    (h : (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length = υs.length ∧
      ∀ k (hk : k < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length)
        (hk' : k < υs.length),
        Compat D (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs)[k] υs[k]) :
    (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs').length = υs'.length ∧
      ∀ k (hk : k < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs').length)
        (hk' : k < υs'.length),
        Compat D (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs')[k]
          υs'[k] := by
  have hυlen : υs.length = υs'.length := by simpa using congrArg List.length hυ
  have hflen : ∀ ts ts' : List Value,
      (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) ts).length =
        (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) ts').length := by
    intro ts ts'
    simp only [TypeDecl.fieldTypes, List.length_map]
  refine ⟨(hflen τs' τs).trans (h.1.trans hυlen), fun k hk hk' => ?_⟩
  have hadt : (Value.adt T (List.replicate T_d.lifetimes.length none) τs').WellFormedRec D Δ :=
    Value.WellFormedRec.adt_iff.mpr ⟨⟨T_d, hd, by simp, hlen'⟩, hτw'⟩
  refine Compat.ofShapeRec (TypeDecl.fieldTypes_wellFormedRec hD hd hadt k hk)
    (hυw' _ (List.getElem_mem hk')) ?_
  have hk₀ : k < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length :=
    by rw [hflen τs τs']; exact hk
  have hc := (h.2 k hk₀ (by omega)).toShape
  have hυk : υs[k].shape = υs'[k].shape := by
    have := congrArg (·[k]?) hυ
    simpa [List.getElem?_map, List.getElem?_eq_getElem (h := hk'),
      List.getElem?_eq_getElem (h := (hυlen ▸ hk' : k < υs.length))] using this
  rw [← hυk, ← hc]
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  exact Value.shape_substDecl hτ.symm _

/-- Opening the bound lifetimes of a value does not affect the recursive part
    of well-formedness, which ignores lifetimes. -/
theorem Value.WellFormedRec.openLft_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (βs : List (Option Lifetime)) :
    ∀ τ : Value, ∀ k, (τ.openLft k βs).WellFormedRec D Δ ↔ τ.WellFormedRec D Δ := by
  have hmap : ∀ (vs : List Value) k,
      (vs.map (Value.openLft k βs)).map Value.shape = vs.map Value.shape := by
    intro vs k
    simp only [List.map_map, Function.comp_def, Value.shape_openLft]
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cLit | cVar | cSymbolic => intros; simp only [Value.openLft]
  case cTuple =>
      intro vs ih k
      simp only [Value.openLft, Value.WellFormedRec.tuple_iff, List.forall_mem_map]
      exact forall₂_congr (fun v hv => ih v hv k)
  case cMutBorrow =>
      intro _ τ_p τ_c ihp ihc k
      simp only [Value.openLft, Value.WellFormedRec.mutBorrow_iff]
      constructor
      · rintro ⟨hc, hp, hc'⟩
        refine ⟨Compat.ofShapeRec ((ihp k).mp hp) ((ihc k).mp hc') ?_, (ihp k).mp hp,
          (ihc k).mp hc'⟩
        simpa only [Value.shape_openLft] using hc.toShape
      · rintro ⟨hc, hp, hc'⟩
        refine ⟨Compat.ofShapeRec ((ihp k).mpr hp) ((ihc k).mpr hc') ?_, (ihp k).mpr hp,
          (ihc k).mpr hc'⟩
        simpa only [Value.shape_openLft] using hc.toShape
  case cShrBorrow =>
      intro _ τ ih k
      simp only [Value.openLft, Value.WellFormedRec.shrBorrow_iff, ih k]
  case cMutLoan =>
      intro _ τ ih k
      simp only [Value.openLft, Value.WellFormedRec.mutLoan_iff, ih k]
  case cShrLoan =>
      intro _ τ ih k
      simp only [Value.openLft, Value.WellFormedRec.shrLoan_iff, ih k]
  case cBox =>
      intro τ ih k
      simp only [Value.openLft, Value.WellFormedRec.box_iff, ih k]
  case cBot =>
      intro τ ih k
      simp only [Value.openLft, Value.WellFormedRec.bot_iff, ih k]
  case cResLoan =>
      intro _ τ_p τ_c _ τ_f ihp ihc ihf k
      simp only [Value.openLft, Value.WellFormedRec.resLoan_iff]
      constructor
      · rintro ⟨hpc, hpf, hp, hc, hf⟩
        have hp' := (ihp k).mp hp
        have hc' := (ihc k).mp hc
        have hf' := (ihf k).mp hf
        exact ⟨Compat.ofShapeRec hp' hc' (by simpa only [Value.shape_openLft] using hpc.toShape),
          Compat.ofShapeRec hp' hf' (by simpa only [Value.shape_openLft] using hpf.toShape),
          hp', hc', hf'⟩
      · rintro ⟨hpc, hpf, hp, hc, hf⟩
        have hp' := (ihp k).mpr hp
        have hc' := (ihc k).mpr hc
        have hf' := (ihf k).mpr hf
        exact ⟨Compat.ofShapeRec hp' hc' (by simpa only [Value.shape_openLft] using hpc.toShape),
          Compat.ofShapeRec hp' hf' (by simpa only [Value.shape_openLft] using hpf.toShape),
          hp', hc', hf'⟩
  case cResBorrow =>
      intro _ τ_p _ τ_f ihp ihf k
      simp only [Value.openLft, Value.WellFormedRec.resBorrow_iff]
      constructor
      · rintro ⟨hpf, hp, hf⟩
        have hp' := (ihp k).mp hp
        have hf' := (ihf k).mp hf
        exact ⟨Compat.ofShapeRec hp' hf' (by simpa only [Value.shape_openLft] using hpf.toShape),
          hp', hf'⟩
      · rintro ⟨hpf, hp, hf⟩
        have hp' := (ihp k).mpr hp
        have hf' := (ihf k).mpr hf
        exact ⟨Compat.ofShapeRec hp' hf' (by simpa only [Value.shape_openLft] using hpf.toShape),
          hp', hf'⟩
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ k
      simp only [Value.openLft, Value.WellFormedRec.ifThenElse_iff]
      constructor
      · rintro ⟨hc, h₀, h₁⟩
        have h₀' := (ih₀ k).mp h₀
        have h₁' := (ih₁ k).mp h₁
        exact ⟨Compat.ofShapeRec h₀' h₁' (by simpa only [Value.shape_openLft] using hc.toShape),
          h₀', h₁'⟩
      · rintro ⟨hc, h₀, h₁⟩
        have h₀' := (ih₀ k).mpr h₀
        have h₁' := (ih₁ k).mpr h₁
        exact ⟨Compat.ofShapeRec h₀' h₁' (by simpa only [Value.shape_openLft] using hc.toShape),
          h₀', h₁'⟩
  case cFnPtr =>
      intro n C vs τ ihs ih k
      simp only [Value.openLft, Value.WellFormedRec.fnPtr_iff, List.forall_mem_map, ih (k + 1)]
      exact and_congr_left' (forall₂_congr (fun v hv => ihs v hv (k + 1)))
  case cAdt =>
      intro T as vs ih k
      simp only [Value.openLft, Value.WellFormedRec.adt_iff, List.forall_mem_map,
        List.length_map]
      exact and_congr_right' (forall₂_congr (fun v hv => ih v hv k))
  case cCons =>
      intro T n vs υs ihτ ihυ k
      simp only [Value.openLft, Value.WellFormedRec.cons_iff, List.forall_mem_map]
      have hτ : (∀ v ∈ vs, (v.openLft k βs).WellFormedRec D Δ) ↔ ∀ v ∈ vs, v.WellFormedRec D Δ :=
        forall₂_congr (fun v hv => ihτ v hv k)
      have hυ : (∀ v ∈ υs, (v.openLft k βs).WellFormedRec D Δ) ↔ ∀ v ∈ υs, v.WellFormedRec D Δ :=
        forall₂_congr (fun v hv => ihυ v hv k)
      constructor
      · rintro ⟨hτw, ⟨T_d, hd, hlen, hn, hf⟩, hυw⟩
        have hlen' : T_d.typeVars.length = vs.length := by simpa using hlen
        refine ⟨hτ.mp hτw, ⟨T_d, hd, hlen', hn,
          consFields_of_shape hD hd (hmap vs k) (hmap υs k) hlen' (hτ.mp hτw) (hυ.mp hυw) hf⟩,
          hυ.mp hυw⟩
      · rintro ⟨hτw, ⟨T_d, hd, hlen, hn, hf⟩, hυw⟩
        have hτw' : ∀ v ∈ vs.map (Value.openLft k βs), v.WellFormedRec D Δ := by
          simpa only [List.forall_mem_map] using hτ.mpr hτw
        have hυw' : ∀ v ∈ υs.map (Value.openLft k βs), v.WellFormedRec D Δ := by
          simpa only [List.forall_mem_map] using hυ.mpr hυw
        refine ⟨hτ.mpr hτw, ⟨T_d, hd, by simpa using hlen, hn,
          consFields_of_shape hD hd (hmap vs k).symm (hmap υs k).symm (by simpa using hlen)
            hτw' hυw' hf⟩, hυ.mpr hυw⟩

/-! ### Subtyping preserves the ADT arity invariant

With `Compat-Cons` gone, every rule that relates two constructor applications
relates their type-argument lists pointwise (directly, or through the field
types the declaration prescribes), so the arity invariant travels along a
derivation with no well-formedness premise at all. As for `Compat` the
statement has to be an equivalence, because `Subtype-Adt` compares its type
arguments at a *variance*. -/


/-- The forgettability motive of `subtypeBlock_arityOk_iff`. -/
private def arityForgetMotive (D : DeclCtx) (v : Value) : Prop :=
  match v with
  | .mutBorrow _ τ_p τ_c => τ_c.ArityOk D ↔ τ_p.ArityOk D
  | _ => True

/-- Proven together: the two judgements are mutually defined. -/
private theorem subtypeBlock_arityOk_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun _ v₀ v₁ _ => v₀.ArityOk D ↔ v₁.ArityOk D) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun _ _ v₀ v₁ _ => v₀.ArityOk D ↔ v₁.ArityOk D) Γ Α v₀ v₁ h) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun _ v₀ v₁ _ => v₀.ArityOk D ↔ v₁.ArityOk D)
      (fun _ _ τ τ' _ => τ.ArityOk D ↔ τ'.ArityOk D)
      (fun _ _ v₀ v₁ _ => v₀.ArityOk D ↔ v₁.ArityOk D)
      (fun _ _ τ τ' _ => τ.ArityOk D ↔ τ'.ArityOk D)
      (fun _ _ _ v _ => arityForgetMotive D v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @Subtype.rec D Δ
      (fun _ v₀ v₁ _ => v₀.ArityOk D ↔ v₁.ArityOk D)
      (fun _ _ τ τ' _ => τ.ArityOk D ↔ τ'.ArityOk D)
      (fun _ _ v₀ v₁ _ => v₀.ArityOk D ↔ v₁.ArityOk D)
      (fun _ _ τ τ' _ => τ.ArityOk D ↔ τ'.ArityOk D)
      (fun _ _ _ v _ => arityForgetMotive D v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse⟩
  case sLiteralValue =>
      intros; subst_vars
      simp [Literal.Val.toType, Value.ArityOk]
  case sSymbolicElim => intros; subst_vars; exact Iff.rfl
  case sSymbolicSubtype => intros; subst_vars; exact Iff.rfl
  case sIfThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀; subst he₁
      exact and_congr ih₀ ih₁
  case sRefl => intro _ _ _ heq; subst heq; exact Iff.rfl
  case sResLoan =>
      intros; rename_i he₀ he₁ _ _ hp _ _ ihc ihf
      subst he₀; subst he₁
      exact and_congr (Compat.arityOk_iff hD hp) (and_congr ihc ihf)
  case sResBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ ihp ihf
      subst he₀; subst he₁
      exact and_congr ihp ihf.symm
  case sResLoanActivate =>
      intros; rename_i he₀ he₁ hd hpc hcf
      subst he₀; subst he₁
      constructor
      · exact fun hw => hw.2.2
      · intro hf
        have hc := (Compat.arityOk_iff hD hcf).mpr hf
        exact ⟨(Compat.arityOk_iff hD hpc).mpr hc, hc, hf⟩
  case sResBorrowActivate =>
      intros; rename_i he₀ he₁ _
      subst he₀; subst he₁
      exact and_comm
  case sResLoanDeadRight =>
      intros; rename_i he₀ he₁ _ hpc hcf
      subst he₀; subst he₁
      have hp := Compat.arityOk_iff hD hpc
      have hc := Compat.arityOk_iff hD hcf
      exact ⟨fun hf => ⟨hp.mpr (hc.mpr hf), hc.mpr hf, hf⟩, fun hr => hr.2.2⟩
  case sResBorrowRight =>
      intros; rename_i he₀ he₁
      subst he₀; subst he₁
      exact and_comm
  case sTransRule =>
      intro _ _ _ _ _ _ ih₀ ih₁
      exact ih₀.trans ih₁
  case sMutBorrow =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ ihp ih
      subst he0; subst he1
      simp only [Value.ArityOk]
      exact and_congr ihp.symm ih
  case sShrBorrow =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sMutLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sShrLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sBox =>
      intro _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sTuple =>
      intro _ _ _ τs τs' he0 he1 hlen _ ih
      subst he0; subst he1
      simp only [Value.ArityOk]
      constructor
      · intro hw
        refine Values.ArityOk.of_forall (fun w hw' => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).mp (hw.get i (by omega))
      · intro hw
        refine Values.ArityOk.of_forall (fun w hw' => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).mpr (hw.get i (by omega))
  case sBot =>
      intro _ _ _ _ _ he0 he1 hc
      subst he0; subst he1
      simpa only [Value.ArityOk] using Compat.arityOk_iff hD hc
  case sMutLoanDeadLeft =>
      intro _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sShrLoanLeft =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sMutLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sShrLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sAdt =>
      intros
      rename_i he0 he1 hd _ _ hlenτ _ ih
      subst he0; subst he1
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        refine ⟨_, hd, by omega, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).mp (hargs.get j (by omega))
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        refine ⟨_, hd, by omega, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).mpr (hargs.get j (by omega))
  case sCons =>
      intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihf
      subst he0; subst he1
      have hargsIff := Values.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Values.ArityOk.congr hlenυ ihf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd, harity, hargs, hfields⟩
        exact ⟨T_d, hd, harity.trans hlenτ, hargsIff.mp hargs, hfieldsIff.mp hfields⟩
      · rintro ⟨T_d, hd, harity, hargs, hfields⟩
        exact ⟨T_d, hd, harity.trans hlenτ.symm, hargsIff.mpr hargs, hfieldsIff.mpr hfields⟩
  case sConsAdt =>
      intros
      rename_i he0 he1 hd _ hlenτ hargs _ hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hargsIff := Values.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Values.ArityOk.congr hlenυ ihf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd', harity, hargs, -⟩
        exact ⟨T_d, hd', harity.trans hlenτ, hargsIff.mp hargs⟩
      · rintro ⟨T_d, hd', harity, hargs'⟩
        have heq := hd.unique hd'
        subst T_d
        exact ⟨_, hd, harity.trans hlenτ.symm, hargsIff.mpr hargs',
          hfieldsIff.mpr (TypeDecl.fieldTypes_arityOk hD hd hargs')⟩
  case sAdtStruct =>
      intros
      rename_i he0 he1 hd _ _ hlenτ hargs hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hargsIff := Values.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Values.ArityOk.congr hlenυ ihf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        exact ⟨_, hd, harity.trans hlenτ, hargsIff.mp hargs,
          hfieldsIff.mp (TypeDecl.fieldTypes_arityOk hD hd hargs)⟩
      · rintro ⟨T_d, hd', harity, hargs, -⟩
        exact ⟨T_d, hd', harity.trans hlenτ.symm, hargsIff.mpr hargs⟩
  case sCovariant => intro _ _ _ _ ih; exact ih
  case sContravariant => intro _ _ _ _ ih; exact ih.symm
  case sInvariant => intro _ _ _ _ _ ih _; exact ih
  case sFnPtr =>
      intros; rename_i he0 he1 hlen L _ _ _ ihs ih
      subst he0; subst he1
      obtain ⟨βs, ihs', ih'⟩ := Lifetime.exists_of_cofinite (L := L)
        (fun βs hlen hnd hfresh => And.intro (ihs βs hlen hnd hfresh) (ih βs hlen hnd hfresh))
      simp only [Value.openBody, Value.ArityOk.openLft_iff] at ihs' ih'
      simp only [Value.ArityOk]
      exact and_congr (Values.ArityOk.congr hlen (fun i hi => (ihs' i hi).symm)) ih'
  case literalValue =>
      intros; subst_vars
      simp [Literal.Val.toType, Value.ArityOk]
  case symbolicElim => intros; subst_vars; exact Iff.rfl
  case symbolicSubtype => intros; subst_vars; exact Iff.rfl
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀; subst he₁
      exact and_congr ih₀ ih₁
  case fSymbolic => intros; subst_vars; trivial
  case fIfThenElse => intros; subst_vars; trivial
  case refl =>
      intro _ _ _ _ he₀; subst he₀; exact Iff.rfl
  case resLoan =>
      intros; rename_i he₀ he₁ _ _ _ _ _ ihp ihc ihf
      subst he₀; subst he₁
      exact and_congr ihp.symm (and_congr ihc ihf)
  case resBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ ihp ihf
      subst he₀; subst he₁
      exact and_congr ihp ihf.symm
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf hf ih
      subst he₀; subst he₁
      constructor
      · exact fun hw => hw.2.2
      · intro hw
        have hc := (Compat.arityOk_iff hD hcf).mpr hw
        exact ⟨ih.mp hc, hc, hw⟩
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ _
      subst he₀; subst he₁
      exact and_comm
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ _ hpc hcf
      subst he₀; subst he₁
      have hp := Compat.arityOk_iff hD hpc
      have hc := Compat.arityOk_iff hD hcf
      exact ⟨fun hf => ⟨hp.mpr (hc.mpr hf), hc.mpr hf, hf⟩, fun hr => hr.2.2⟩
  case resBorrowRight =>
      intros; rename_i he₀ he₁
      subst he₀; subst he₁
      exact and_comm
  case fResLoan => intros; subst_vars; trivial
  case fResBorrow => intros; subst_vars; trivial
  case transRule =>
      intro _ _ _ _ _ _ _ ih₀ ih₁
      exact ih₀.trans ih₁
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ ihp ihc
      subst he0; subst he1
      simp only [Value.ArityOk]
      exact and_congr ihp.symm ihc
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      simpa only [Value.ArityOk] using ih
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case box =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case tuple =>
      intro _ _ _ _ τs τs' he0 he1 hlen _ ih
      subst he0; subst he1
      simp only [Value.ArityOk]
      constructor
      · intro hw
        refine Values.ArityOk.of_forall (fun w hw' => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).mp (hw.get i (by omega))
      · intro hw
        refine Values.ArityOk.of_forall (fun w hw' => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).mpr (hw.get i (by omega))
  case bot =>
      intro _ _ _ _ _ _ he0 he1 _ hc _
      subst he0; subst he1
      simpa only [Value.ArityOk] using (Compat.arityOk_iff hD hc).symm
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih _
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case adt =>
      intros
      rename_i he0 he1 hd _ _ hlenτ _ ih
      subst he0; subst he1
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        refine ⟨_, hd, by omega, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).mp (hargs.get j (by omega))
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        refine ⟨_, hd, by omega, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).mpr (hargs.get j (by omega))
  case cons =>
      intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihf
      subst he0; subst he1
      have hargsIff := Values.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Values.ArityOk.congr hlenυ ihf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd, harity, hargs, hfields⟩
        exact ⟨T_d, hd, harity.trans hlenτ, hargsIff.mp hargs, hfieldsIff.mp hfields⟩
      · rintro ⟨T_d, hd, harity, hargs, hfields⟩
        exact ⟨T_d, hd, harity.trans hlenτ.symm, hargsIff.mpr hargs, hfieldsIff.mpr hfields⟩
  case consAdt =>
      intros
      rename_i he0 he1 hd _ hlenτ hargs _ hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hargsIff := Values.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Values.ArityOk.congr hlenυ ihf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd', harity, hargs, -⟩
        exact ⟨T_d, hd', harity.trans hlenτ, hargsIff.mp hargs⟩
      · rintro ⟨T_d, hd', harity, hargs'⟩
        have heq := hd.unique hd'
        subst T_d
        exact ⟨_, hd, harity.trans hlenτ.symm, hargsIff.mpr hargs',
          hfieldsIff.mpr (TypeDecl.fieldTypes_arityOk hD hd hargs')⟩
  case adtStruct =>
      intros
      rename_i he0 he1 hd _ _ hlenτ hargs hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hargsIff := Values.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Values.ArityOk.congr hlenυ ihf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        exact ⟨_, hd, harity.trans hlenτ, hargsIff.mp hargs,
          hfieldsIff.mp (TypeDecl.fieldTypes_arityOk hD hd hargs)⟩
      · rintro ⟨T_d, hd', harity, hargs, -⟩
        exact ⟨T_d, hd', harity.trans hlenτ.symm, hargsIff.mpr hargs⟩
  case covariant => intro _ _ _ _ ih; exact ih
  case contravariant => intro _ _ _ _ ih; exact ih.symm
  case invariant => intro _ _ _ _ _ ih _; exact ih
  case fVar => intros; subst_vars; trivial
  case fBox => intros; subst_vars; trivial
  case fTuple => intros; subst_vars; trivial
  case fLit => intros; subst_vars; trivial
  case fMutBorrow =>
      intros; rename_i hv _ _ ih _
      subst hv
      exact ih
  case fShrBorrow => intros; subst_vars; trivial
  case fMutLoan => intros; subst_vars; trivial
  case fShrLoan => intros; subst_vars; trivial
  case fAdt => intros; subst_vars; trivial
  case fCons => intros; subst_vars; trivial
  case fStruct => intros; subst_vars; trivial
  case fBot => intros; subst_vars; trivial
  case fnPtr =>
      intros; rename_i he0 he1 hlen L _ _ _ ihs ih
      subst he0; subst he1
      obtain ⟨βs, ihs', ih'⟩ := Lifetime.exists_of_cofinite (L := L)
        (fun βs hlen hnd hfresh => And.intro (ihs βs hlen hnd hfresh) (ih βs hlen hnd hfresh))
      simp only [Value.openBody, Value.ArityOk.openLft_iff] at ihs' ih'
      simp only [Value.ArityOk]
      exact and_congr (Values.ArityOk.congr hlen (fun i hi => (ihs' i hi).symm)) ih'
  case fFnPtr => intros; subst_vars; trivial

/-- **Shared subtyping preserves the ADT arity invariant.** -/
private theorem SharedSubtype.arityOk_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁) :
    v₀.ArityOk D ↔ v₁.ArityOk D := by
  exact (subtypeBlock_arityOk_iff hD).1 h

/-- **Subtyping preserves the ADT arity invariant.** -/
theorem Subtype.arityOk_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) :
    v₀.ArityOk D ↔ v₁.ArityOk D := by
  exact (subtypeBlock_arityOk_iff hD).2 h

/-! ### Compatibility preserves well-formedness

Compatibility is an equivalence relation whose ADT-shaped rules mirror the
subtyping ones, so it relates only values that agree on every condition
`Value.WellFormed` records. The statement has to be an **equivalence**:
`Compat-Symm` is a primitive rule, and `Compat-Trans` says nothing about the
middle value, so a one-directional statement would not survive its own
induction. -/

/-- **`Compat` preserves well-formedness.** -/
theorem Compat.wellFormedRec_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {τ τ' : Value} (h : Compat D τ τ') :
    τ.WellFormedRec D Δ ↔ τ'.WellFormedRec D Δ := by
  induction h with
  | refl hv => subst hv; exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₀ ih₁ => exact ih₀.trans ih₁
  | literalValue hv₀ hv₁ =>
      subst hv₀; subst hv₁
      simp [Literal.Val.toType]
  | symbolic hv h ih =>
      subst hv
      simpa only [Value.WellFormedRec.symbolic_iff, Value.WellFormedRec.lit_iff] using ih
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      rw [Value.WellFormedRec.ifThenElse_iff]
      exact ⟨fun h => ih₀.mp h.2.1,
        fun h => ⟨h₀.trans h₁.symm, ih₀.mpr h, ih₁.mpr h⟩⟩
  | @tuple _ _ τs τs' hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.WellFormedRec.tuple_iff]
      constructor
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).mp (hw τs[i] (List.getElem_mem (by omega)))
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).mpr (hw τs'[i] (List.getElem_mem (by omega)))
  | mutBorrow hv₀ hv₁ hp hc ihp ihc =>
      subst hv₀; subst hv₁
      simp only [Value.WellFormedRec.mutBorrow_iff]
      constructor
      · exact fun hw => ⟨hp.symm.trans (hw.1.trans hc), ihp.mp hw.2.1, ihc.mp hw.2.2⟩
      · exact fun hw => ⟨hp.trans (hw.1.trans hc.symm), ihp.mpr hw.2.1, ihc.mpr hw.2.2⟩
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁; simpa only [Value.WellFormedRec.shrBorrow_iff] using ih
  | box hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁; simpa only [Value.WellFormedRec.box_iff] using ih
  | mutLoan hv₀ _ ih =>
      subst hv₀; simpa only [Value.WellFormedRec.mutLoan_iff] using ih
  | shrLoan hv₀ _ ih =>
      subst hv₀; simpa only [Value.WellFormedRec.shrLoan_iff] using ih
  | resLoan hv₀ hpc hcf hc ihpc ihcf ih =>
      subst hv₀
      constructor
      · intro hw
        exact ih.mp (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.1
      · intro hw
        have hwc := ih.mpr hw
        exact Value.WellFormedRec.resLoan_iff.mpr
          ⟨hpc, hpc.trans hcf, ihpc.mpr hwc, hwc, ihcf.mp hwc⟩
  | resBorrow hv₀ _ ih =>
      subst hv₀
      rw [Value.WellFormedRec.resBorrow_iff]
      rw [Value.WellFormedRec.mutBorrow_iff] at ih
      constructor
      · rintro ⟨hpf, hp, hf⟩
        exact ih.mp ⟨hpf.symm, hf, hp⟩
      · intro hw
        obtain ⟨hfp, hf, hp⟩ := ih.mpr hw
        exact ⟨hfp.symm, hp, hf⟩
  | bot hv₀ _ ih =>
      subst hv₀; simpa only [Value.WellFormedRec.bot_iff] using ih
  | @fnPtr _ _ _ _ _ _ τs τs' _ _ hv₀ hv₁ hlen _ _ ihs ih =>
      subst hv₀; subst hv₁
      simp only [Value.WellFormedRec.fnPtr_iff]
      refine and_congr ⟨fun hw w hw' => ?_, fun hw w hw' => ?_⟩ ih
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ihs i (by omega)).mp (hw τs[i] (List.getElem_mem (by omega)))
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ihs i hi).mpr (hw τs'[i] (List.getElem_mem (by omega)))
  | @adt _ _ T αs αs' τs τs' hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.WellFormedRec.adt_iff]
      constructor
      · rintro ⟨⟨T_d, hd, hlenα', hlenτ⟩, hwf⟩
        refine ⟨⟨T_d, hd, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).mp (hwf τs[j] (List.getElem_mem (by omega)))
      · rintro ⟨⟨T_d, hd, hlenα', hlenτ⟩, hwf⟩
        refine ⟨⟨T_d, hd, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).mpr (hwf τs'[j] (List.getElem_mem (by omega)))
  | @consAdt _ _ T T_d n αs' τs τs' υs τf
      hv₀ hv₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihargs ihf =>
      subst hv₀; subst hv₁; subst hf
      have hshape : τs.map Value.shape = τs'.map Value.shape := by
        apply List.ext_getElem
        · simpa using hlenτ
        · intro j hj hj'
          simpa only [List.getElem_map] using (hcompat j (by simpa using hj)).toShape
      rw [Value.WellFormedRec.cons_iff]
      constructor
      · rintro ⟨hargs, ⟨T_d', hd', harity, -⟩, -⟩
        have heq := hd.unique hd'
        subst T_d'
        apply Value.WellFormedRec.adt_iff.mpr
        refine ⟨⟨T_d, hd, hlenα.symm, by omega⟩, ?_⟩
        intro w hw
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihargs j (by omega)).mp (hargs τs[j] (List.getElem_mem (by omega)))
      · intro hw
        obtain ⟨⟨T_d', hd', harityα, harityτ⟩, hargs'⟩ := Value.WellFormedRec.adt_iff.mp hw
        have heq := hd.unique hd'
        subst T_d'
        have hargs : ∀ v ∈ τs, v.WellFormedRec D Δ := by
          intro w hw
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
          exact (ihargs j hj).mpr (hargs' τs'[j] (List.getElem_mem (by omega)))
        have hadtL : (Value.adt T (List.replicate T_d.lifetimes.length none) τs).WellFormedRec D Δ :=
          Value.WellFormedRec.adt_iff.mpr ⟨⟨T_d, hd, by simp, by omega⟩, hargs⟩
        have hlenf : (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length
            = (T_d.fieldTypes n αs' τs').length := by
          simp only [TypeDecl.fieldTypes, List.length_map]
        have hυwf : ∀ k (hk : k < υs.length), υs[k].WellFormedRec D Δ := fun k hk =>
          (ihf k hk).mpr (TypeDecl.fieldTypes_wellFormedRec hD hd hw k (by omega))
        refine ⟨hargs, ⟨T_d, hd, by omega, hn, by omega, fun k hk hk' => ?_⟩,
          fun w hw' => ?_⟩
        · exact (TypeDecl.fieldTypes_compatRec hD hd hadtL hw hshape k hk
            (by omega)).trans (Compat.symm (‹∀ k (hk : k < υs.length),
              Compat D υs[k] (T_d.fieldTypes n αs' τs')[k]› k hk'))
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact hυwf k hk

private theorem wellFormedRec_compat_of_both {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {v w : Value}
    (hf : v.WellFormedRec D Δ → Compat D v w)
    (hb : w.WellFormedRec D Δ → Compat D v w) :
    (v.WellFormedRec D Δ ↔ w.WellFormedRec D Δ) ∧
      (v.WellFormedRec D Δ → Compat D v w) :=
  ⟨⟨fun hw => (Compat.wellFormedRec_iff hD (hf hw)).mp hw,
    fun hw => (Compat.wellFormedRec_iff hD (hb hw)).mpr hw⟩, hf⟩

private theorem resBorrow_wellFormedRec_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_f : Value} :
    (Value.resBorrow α τ_p β τ_f).WellFormedRec D Δ ↔
      (Value.mutBorrow β τ_f τ_p).WellFormedRec D Δ := by
  simp only [Value.WellFormedRec.resBorrow_iff, Value.WellFormedRec.mutBorrow_iff]
  exact ⟨fun h => ⟨h.1.symm, h.2.2, h.2.1⟩,
    fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩

private theorem resLoan_wellFormedRec_compat {D : DeclCtx}
    {Δ : TyVarCtx} {α α' β β' : Option LftVar}
    {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
    (hp : (τ_p.WellFormedRec D Δ ↔ τ'_p.WellFormedRec D Δ) ∧
      (τ_p.WellFormedRec D Δ → Compat D τ_p τ'_p))
    (hc : (τ_c.WellFormedRec D Δ ↔ τ'_c.WellFormedRec D Δ) ∧
      (τ_c.WellFormedRec D Δ → Compat D τ_c τ'_c))
    (hf : (τ_f.WellFormedRec D Δ ↔ τ'_f.WellFormedRec D Δ) ∧
      (τ_f.WellFormedRec D Δ → Compat D τ_f τ'_f)) :
    ((Value.resLoan α τ_p τ_c β τ_f).WellFormedRec D Δ ↔
      (Value.resLoan α' τ'_p τ'_c β' τ'_f).WellFormedRec D Δ) ∧
    ((Value.resLoan α τ_p τ_c β τ_f).WellFormedRec D Δ →
      Compat D (.resLoan α τ_p τ_c β τ_f) (.resLoan α' τ'_p τ'_c β' τ'_f)) := by
  have forward : (Value.resLoan α τ_p τ_c β τ_f).WellFormedRec D Δ →
      (Value.resLoan α' τ'_p τ'_c β' τ'_f).WellFormedRec D Δ := by
    intro hw
    have h := Value.WellFormedRec.resLoan_iff.mp hw
    exact Value.WellFormedRec.resLoan_iff.mpr
      ⟨(hp.2 h.2.2.1).symm.trans (h.1.trans (hc.2 h.2.2.2.1)),
        (hp.2 h.2.2.1).symm.trans (h.2.1.trans (hf.2 h.2.2.2.2)),
        hp.1.mp h.2.2.1, hc.1.mp h.2.2.2.1, hf.1.mp h.2.2.2.2⟩
  refine ⟨⟨forward, ?_⟩, ?_⟩
  · intro hw
    have h := Value.WellFormedRec.resLoan_iff.mp hw
    exact Value.WellFormedRec.resLoan_iff.mpr
      ⟨(hp.2 (hp.1.mpr h.2.2.1)).trans (h.1.trans (hc.2 (hc.1.mpr h.2.2.2.1)).symm),
        (hp.2 (hp.1.mpr h.2.2.1)).trans (h.2.1.trans (hf.2 (hf.1.mpr h.2.2.2.2)).symm),
        hp.1.mpr h.2.2.1, hc.1.mpr h.2.2.2.1, hf.1.mpr h.2.2.2.2⟩
  · intro hw
    have h := Value.WellFormedRec.resLoan_iff.mp hw
    have h' := Value.WellFormedRec.resLoan_iff.mp (forward hw)
    exact .resLoan rfl h.1 (h.1.symm.trans h.2.1)
      ((hc.2 h.2.2.2.1).trans
        (.symm (.resLoan rfl h'.1 (h'.1.symm.trans h'.2.1) (.refl rfl))))

private theorem resBorrow_wellFormedRec_compat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {α α' β β' : Option LftVar} {τ_p τ'_p τ_f τ'_f : Value}
    (hp : (τ_p.WellFormedRec D Δ ↔ τ'_p.WellFormedRec D Δ) ∧
      (τ_p.WellFormedRec D Δ → Compat D τ_p τ'_p))
    (hf : (τ_f.WellFormedRec D Δ ↔ τ'_f.WellFormedRec D Δ) ∧
      (τ_f.WellFormedRec D Δ → Compat D τ_f τ'_f)) :
    ((Value.resBorrow α τ_p β τ_f).WellFormedRec D Δ ↔
      (Value.resBorrow α' τ'_p β' τ'_f).WellFormedRec D Δ) ∧
    ((Value.resBorrow α τ_p β τ_f).WellFormedRec D Δ →
      Compat D (.resBorrow α τ_p β τ_f) (.resBorrow α' τ'_p β' τ'_f)) := by
  apply wellFormedRec_compat_of_both hD
  · intro hw
    have hw' := Value.WellFormedRec.resBorrow_iff.mp hw
    exact .resBorrow rfl (.trans (.mutBorrow rfl rfl (hf.2 hw'.2.2) (hp.2 hw'.2.1))
      (.symm (.resBorrow rfl (.refl rfl))))
  · intro hw
    have hw' := Value.WellFormedRec.resBorrow_iff.mp hw
    exact .resBorrow rfl (.trans
      (.mutBorrow rfl rfl (hf.2 (hf.1.mpr hw'.2.2)) (hp.2 (hp.1.mpr hw'.2.1)))
      (.symm (.resBorrow rfl (.refl rfl))))

private theorem Compat.cons_of_wellFormedRec {D : DeclCtx} {Δ : TyVarCtx}
    {T : String} {n : Nat} {τs τs' υs υs' : List Value}
    (hw : (Value.cons T n τs υs).WellFormedRec D Δ)
    (hlenτ : τs.length = τs'.length)
    (hargs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlenυ : υs.length = υs'.length)
    (hfields : ∀ k (hk : k < υs.length), Compat D υs[k] υs'[k]) :
    Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
  obtain ⟨-, ⟨T_d, hd, harity, hn, hlenf, hlayout⟩, -⟩ :=
    Value.WellFormedRec.cons_iff.mp hw
  apply Compat.trans (τ'' := .adt T (List.replicate T_d.lifetimes.length none) τs)
  · exact .consAdt rfl rfl hd (by simp) rfl (fun _ _ => .refl rfl)
      hn rfl hlenf.symm (fun k hk => (hlayout k (by omega) hk).symm)
  · apply Compat.symm
    refine .consAdt rfl rfl hd (by simp) hlenτ.symm
      (fun j hj => (hargs j (by omega)).symm) hn rfl (by omega) ?_
    intro k hk
    exact (hfields k (by omega)).symm.trans (hlayout k (by omega) (by omega)).symm

/-! ### Shared subtyping preserves well-formedness

`Value.WellFormed` records, for a constructor application, that its fields are
compatible with the field types its declaration prescribes. Establishing that
for the *target* of a `SharedSubtype-Cons` step needs the compatibility of the
corresponding fields, i.e. `SharedSubtype.toCompat` at a strict sub-derivation —
so preservation and `toCompat` are proved by a single recursion. -/

private theorem ifThenElse_wellFormedRec_compat {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolId} {τ₀ τ₁ τ'₀ τ'₁ : Value}
    (ih₀ : (τ₀.WellFormedRec D Δ ↔ τ'₀.WellFormedRec D Δ) ∧
      (τ₀.WellFormedRec D Δ → Compat D τ₀ τ'₀))
    (ih₁ : (τ₁.WellFormedRec D Δ ↔ τ'₁.WellFormedRec D Δ) ∧
      (τ₁.WellFormedRec D Δ → Compat D τ₁ τ'₁)) :
    ((Value.ifThenElse s τ₀ τ₁).WellFormedRec D Δ ↔
      (Value.ifThenElse s τ'₀ τ'₁).WellFormedRec D Δ) ∧
    ((Value.ifThenElse s τ₀ τ₁).WellFormedRec D Δ →
      Compat D (.ifThenElse s τ₀ τ₁) (.ifThenElse s τ'₀ τ'₁)) := by
  have hw : (Value.ifThenElse s τ₀ τ₁).WellFormedRec D Δ ↔
      (Value.ifThenElse s τ'₀ τ'₁).WellFormedRec D Δ := by
    simp only [Value.WellFormedRec.ifThenElse_iff]
    constructor
    · intro h
      exact ⟨(ih₀.2 h.2.1).symm.trans (h.1.trans (ih₁.2 h.2.2)),
        ih₀.1.mp h.2.1, ih₁.1.mp h.2.2⟩
    · intro h
      exact ⟨(ih₀.2 (ih₀.1.mpr h.2.1)).trans
          (h.1.trans (ih₁.2 (ih₁.1.mpr h.2.2)).symm),
        ih₀.1.mpr h.2.1, ih₁.1.mpr h.2.2⟩
  refine ⟨hw, fun h => Compat.ofShapeRec h (hw.mp h) ?_⟩
  simpa only [Value.shape] using (ih₀.2 (Value.WellFormedRec.ifThenElse_iff.mp h).2.1).toShape


/-! ### Subtyping preserves well-formedness

Same statement, same proof shape as for shared subtyping. `Subtype-SharedBorrow`
appeals to `SharedSubtype.wellFormedRec_compat`, and `Subtype-MutableBorrow`
recovers the target's borrow compatibility from the source's by composing the
contravariant promise premise with the covariant current one. -/

/-- The forgettability motive of `subtypeBlock_wellFormedRec_compat`. -/
private def wfForgetMotive (D : DeclCtx) (Δ : TyVarCtx) (v : Value) : Prop :=
  match v with
  | .mutBorrow _ τ_p τ_c =>
      (τ_c.WellFormedRec D Δ ↔ τ_p.WellFormedRec D Δ) ∧
        (τ_c.WellFormedRec D Δ → Compat D τ_c τ_p)
  | _ => True

/-- Proven together: the two judgements are mutually defined. -/
private theorem subtypeBlock_wellFormedRec_compat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun _ v₀ v₁ _ =>
      (v₀.WellFormedRec D Δ ↔ v₁.WellFormedRec D Δ) ∧
        (v₀.WellFormedRec D Δ → Compat D v₀ v₁)) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun _ _ v₀ v₁ _ =>
      (v₀.WellFormedRec D Δ ↔ v₁.WellFormedRec D Δ) ∧
        (v₀.WellFormedRec D Δ → Compat D v₀ v₁)) Γ Α v₀ v₁ h) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun _ v₀ v₁ _ =>
      (v₀.WellFormedRec D Δ ↔ v₁.WellFormedRec D Δ) ∧
        (v₀.WellFormedRec D Δ → Compat D v₀ v₁))
      (fun _ _ τ τ' _ =>
      (τ.WellFormedRec D Δ ↔ τ'.WellFormedRec D Δ) ∧
        (τ.WellFormedRec D Δ → Compat D τ τ'))
      (fun _ _ v₀ v₁ _ =>
      (v₀.WellFormedRec D Δ ↔ v₁.WellFormedRec D Δ) ∧
        (v₀.WellFormedRec D Δ → Compat D v₀ v₁))
      (fun _ _ τ τ' _ =>
      (τ.WellFormedRec D Δ ↔ τ'.WellFormedRec D Δ) ∧
        (τ.WellFormedRec D Δ → Compat D τ τ'))
      (fun _ _ _ v _ => wfForgetMotive D Δ v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @Subtype.rec D Δ
      (fun _ v₀ v₁ _ =>
      (v₀.WellFormedRec D Δ ↔ v₁.WellFormedRec D Δ) ∧
        (v₀.WellFormedRec D Δ → Compat D v₀ v₁))
      (fun _ _ τ τ' _ =>
      (τ.WellFormedRec D Δ ↔ τ'.WellFormedRec D Δ) ∧
        (τ.WellFormedRec D Δ → Compat D τ τ'))
      (fun _ _ v₀ v₁ _ =>
      (v₀.WellFormedRec D Δ ↔ v₁.WellFormedRec D Δ) ∧
        (v₀.WellFormedRec D Δ → Compat D v₀ v₁))
      (fun _ _ τ τ' _ =>
      (τ.WellFormedRec D Δ ↔ τ'.WellFormedRec D Δ) ∧
        (τ.WellFormedRec D Δ → Compat D τ τ'))
      (fun _ _ _ v _ => wfForgetMotive D Δ v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse⟩
  case sLiteralValue =>
      intros; rename_i he₀ he₁
      have hc : Compat D _ _ := .literalValue he₀ he₁
      exact ⟨hc.wellFormedRec_iff hD, fun _ => hc⟩
  case sSymbolicElim =>
      intros; subst_vars
      exact ⟨by simp, fun _ => .symbolic rfl (.refl rfl)⟩
  case sSymbolicSubtype =>
      intros; rename_i he₀ he₁ h ih
      subst he₀; subst he₁
      exact ⟨by simp, fun _ => .symbolic rfl
        ((ih.2 (by simp)).trans (Compat.symbolic rfl (.refl rfl)).symm)⟩
  case sIfThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀; subst he₁
      exact ifThenElse_wellFormedRec_compat ih₀ ih₁
  case sResLoan =>
      intros; rename_i he₀ he₁ _ _ hp _ _ ihc ihf
      subst he₀; subst he₁
      exact resLoan_wellFormedRec_compat ⟨Compat.wellFormedRec_iff hD hp, fun _ => hp⟩ ihc ihf
  case sResBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ ihp ihf
      subst he₀; subst he₁
      exact resBorrow_wellFormedRec_compat hD ihp
        ⟨ihf.1.symm, fun hw => (ihf.2 (ihf.1.mpr hw)).symm⟩
  case sResLoanActivate =>
      intros; rename_i he₀ he₁ hd hpc hcf
      subst he₀; subst he₁
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro hw
        exact Value.WellFormedRec.mutLoan_iff.mpr
          (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2
      · intro hw
        have hwf := Value.WellFormedRec.mutLoan_iff.mp hw
        have hwc := (Compat.wellFormedRec_iff hD hcf).mpr hwf
        exact Value.WellFormedRec.resLoan_iff.mpr
          ⟨hpc, hpc.trans hcf, (Compat.wellFormedRec_iff hD hpc).mpr hwc, hwc, hwf⟩
      · intro hw
        have hr := Value.WellFormedRec.resLoan_iff.mp hw
        exact .resLoan rfl hpc hcf (.trans (hr.1.symm.trans hr.2.1)
          (.symm (.mutLoan rfl (.refl rfl))))
  case sResBorrowActivate =>
      intros; rename_i he₀ he₁ _
      subst he₀; subst he₁
      exact ⟨resBorrow_wellFormedRec_iff, fun _ => .resBorrow rfl (.refl rfl)⟩
  case sResLoanDeadRight =>
      intros; rename_i he₀ he₁ _ hpc hcf
      subst he₀; subst he₁
      exact ⟨Compat.wellFormedRec_iff hD (.mutLoan rfl (.symm (.resLoan rfl hpc hcf hcf))),
        fun _ => .mutLoan rfl (.symm (.resLoan rfl hpc hcf hcf))⟩
  case sResBorrowRight =>
      intros; rename_i he₀ he₁
      subst he₀; subst he₁
      exact ⟨resBorrow_wellFormedRec_iff.symm, fun _ => .symm (.resBorrow rfl (.refl rfl))⟩
  case sRefl =>
      intro _ _ _ heq; subst heq
      exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  case sTransRule =>
      intro _ _ _ _ _ _ ih₀ ih₁
      exact ⟨ih₀.1.trans ih₁.1, fun hw => (ih₀.2 hw).trans (ih₁.2 (ih₀.1.mp hw))⟩
  case sMutBorrow =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ ihp ih
      subst he0; subst he1
      have hpc := fun hwp => (ihp.2 (ihp.1.mpr hwp)).symm
      refine ⟨?_, fun hw => .mutBorrow rfl rfl
        (hpc (Value.WellFormedRec.mutBorrow_iff.mp hw).2.1)
        (ih.2 (Value.WellFormedRec.mutBorrow_iff.mp hw).2.2)⟩
      simp only [Value.WellFormedRec.mutBorrow_iff]
      constructor
      · intro hw
        have hp := hpc hw.2.1
        exact ⟨hp.symm.trans (hw.1.trans (ih.2 hw.2.2)),
          ihp.1.mpr hw.2.1, ih.1.mp hw.2.2⟩
      · intro hw
        have hp := hpc (ihp.1.mp hw.2.1)
        have hc : Compat D _ _ := ih.2 (ih.1.mpr hw.2.2)
        exact ⟨hp.trans (hw.1.trans hc.symm),
          ihp.1.mp hw.2.1, ih.1.mpr hw.2.2⟩
  case sShrBorrow =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      refine ⟨by simpa only [Value.WellFormedRec.shrBorrow_iff] using ih.1,
        fun hw => .shrBorrow rfl rfl
          (ih.2 (Value.WellFormedRec.shrBorrow_iff.mp hw))⟩
  case sMutLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      refine ⟨by simpa only [Value.WellFormedRec.mutLoan_iff] using ih.1, fun hw => ?_⟩
      exact .mutLoan rfl ((ih.2 (Value.WellFormedRec.mutLoan_iff.mp hw)).trans
        (Compat.mutLoan rfl (.refl rfl)).symm)
  case sShrLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      refine ⟨by simpa only [Value.WellFormedRec.shrLoan_iff] using ih.1, fun hw => ?_⟩
      exact .shrLoan rfl ((ih.2 (Value.WellFormedRec.shrLoan_iff.mp hw)).trans
        (Compat.shrLoan rfl (.refl rfl)).symm)
  case sBox =>
      intro _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedRec.box_iff] using ih.1,
        fun hw => .box rfl rfl (ih.2 (Value.WellFormedRec.box_iff.mp hw))⟩
  case sTuple =>
      intro _ _ _ τs τs' he0 he1 hlen _ ih
      subst he0; subst he1
      refine ⟨?_, fun hw => .tuple rfl rfl hlen (fun i hi =>
        (ih i hi).2 (Value.WellFormedRec.tuple_iff.mp hw τs[i] (List.getElem_mem hi)))⟩
      simp only [Value.WellFormedRec.tuple_iff]
      constructor
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).1.mp (hw τs[i] (List.getElem_mem (by omega)))
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).1.mpr (hw τs'[i] (List.getElem_mem (by omega)))
  case sBot =>
      intro _ _ _ _ _ he0 he1 hc
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedRec.bot_iff] using Compat.wellFormedRec_iff hD hc,
        fun _ => (Compat.bot rfl hc.symm).symm⟩
  case sMutLoanDeadLeft =>
      intro _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedRec.mutLoan_iff] using ih.1,
        fun hw => .mutLoan rfl (ih.2 (Value.WellFormedRec.mutLoan_iff.mp hw))⟩
  case sShrLoanLeft =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedRec.shrLoan_iff] using ih.1,
        fun hw => .shrLoan rfl (ih.2 (Value.WellFormedRec.shrLoan_iff.mp hw))⟩
  case sMutLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedRec.mutLoan_iff] using ih.1,
        fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case sShrLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedRec.shrLoan_iff] using ih.1,
        fun hw => (Compat.shrLoan rfl (ih.2 hw).symm).symm⟩
  case sAdt =>
      intros
      rename_i he0 he1 hd hlenα _ hlenτ _ ih
      subst he0; subst he1
      refine ⟨?_, fun hw => .adt rfl rfl hlenα hlenτ (fun j hj =>
        (ih j hj).2 ((Value.WellFormedRec.adt_iff.mp hw).2 _
          (List.getElem_mem hj)))⟩
      simp only [Value.WellFormedRec.adt_iff]
      constructor
      · rintro ⟨⟨T_d, hd', hlenα', hlenτ'⟩, hwf⟩
        have heq := hd.unique hd'
        subst T_d
        refine ⟨⟨_, hd, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).1.mp (hwf _ (List.getElem_mem (by omega)))
      · rintro ⟨⟨T_d, hd', hlenα', hlenτ'⟩, hwf⟩
        have heq := hd.unique hd'
        subst T_d
        refine ⟨⟨_, hd, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).1.mpr (hwf _ (List.getElem_mem (by omega)))
  case sCons =>
      intro _ _ _ T n τs τs' υs υs' he0 he1 hlenτ hargs hlenυ _ ihf
      subst he0; subst he1
      have fwd : (Value.cons T n τs υs).WellFormedRec D Δ →
          Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
        intro hw
        exact Compat.cons_of_wellFormedRec hw hlenτ hargs hlenυ (fun k hk =>
          (ihf k hk).2 ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)))
      have bwd : (Value.cons T n τs' υs').WellFormedRec D Δ →
          Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
        intro hw
        apply Compat.symm
        refine Compat.cons_of_wellFormedRec hw hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hlenυ.symm ?_
        intro k hk
        have hwk := (ihf k (by omega)).1.mpr
          ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        exact ((ihf k (by omega)).2 hwk).symm
      exact ⟨⟨fun hw => (Compat.wellFormedRec_iff hD (fwd hw)).mp hw,
        fun hw => (Compat.wellFormedRec_iff hD (bwd hw)).mpr hw⟩, fwd⟩
  case sConsAdt =>
      intro _ _ _ T T_d n αs' τs τs' υs τf
        he0 he1 hd hlenα hlenτ hargs hn hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have fwd : (Value.cons T n τs υs).WellFormedRec D Δ →
          Compat D (.cons T n τs υs) (.adt T αs' τs') := by
        intro hw
        exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ (fun k hk =>
          (ihf k hk).2 ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)))
      have bwd : (Value.adt T αs' τs').WellFormedRec D Δ →
          Compat D (.cons T n τs υs) (.adt T αs' τs') := by
        intro hw
        exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ (fun k hk =>
          (ihf k hk).2 ((ihf k hk).1.mpr
            (TypeDecl.fieldTypes_wellFormedRec hD hd hw k (by omega))))
      exact ⟨⟨fun hw => (Compat.wellFormedRec_iff hD (fwd hw)).mp hw,
        fun hw => (Compat.wellFormedRec_iff hD (bwd hw)).mpr hw⟩, fwd⟩
  case sAdtStruct =>
      intro _ _ _ T T_d αs τs τs' υs τf
        he0 he1 hd hlenα hone hlenτ hargs hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hn : 0 < T_d.constructors.length := by omega
      have fwd : (Value.adt T αs τs).WellFormedRec D Δ →
          Compat D (.adt T αs τs) (.cons T 0 τs' υs) := by
        intro hw
        apply Compat.symm
        exact .consAdt rfl rfl hd hlenα hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hn rfl hlenυ.symm (fun k hk =>
            ((ihf k (by omega)).2
              (TypeDecl.fieldTypes_wellFormedRec hD hd hw k (by omega))).symm)
      have bwd : (Value.cons T 0 τs' υs).WellFormedRec D Δ →
          Compat D (.adt T αs τs) (.cons T 0 τs' υs) := by
        intro hw
        apply Compat.symm
        refine .consAdt rfl rfl hd hlenα hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hn rfl hlenυ.symm ?_
        intro k hk
        have hwk := (ihf k (by omega)).1.mpr
          ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        exact ((ihf k (by omega)).2 hwk).symm
      exact ⟨⟨fun hw => (Compat.wellFormedRec_iff hD (fwd hw)).mp hw,
        fun hw => (Compat.wellFormedRec_iff hD (bwd hw)).mpr hw⟩, fwd⟩
  case sCovariant => intro _ _ _ _ ih; exact ih
  case sContravariant =>
      intro _ _ _ _ ih
      exact ⟨ih.1.symm, fun hw => (ih.2 (ih.1.mpr hw)).symm⟩
  case sInvariant => intro _ _ _ _ _ ih _; exact ih
  case sFnPtr =>
      intro _ _ _ _ _ _ τs τs' τ τ' he0 he1 hlen L _ _ _ ihs ih
      subst he0; subst he1
      obtain ⟨βs, ihs', ih'⟩ := Lifetime.exists_of_cofinite (L := L)
        (fun βs hlen hnd hfresh => And.intro (ihs βs hlen hnd hfresh) (ih βs hlen hnd hfresh))
      simp only [Value.openBody, Value.WellFormedRec.openLft_iff hD] at ihs' ih'
      have hiff : (∀ w ∈ τs, w.WellFormedRec D Δ) ↔ (∀ w ∈ τs', w.WellFormedRec D Δ) := by
        constructor
        · intro hw w hw'
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihs' i (by omega)).1.mpr (hw _ (List.getElem_mem (by omega)))
        · intro hw w hw'
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihs' i hi).1.mp (hw _ (List.getElem_mem (by omega)))
      simp only [Value.WellFormedRec.fnPtr_iff]
      refine ⟨and_congr hiff ih'.1, fun hw => .fnPtr rfl rfl hlen (fun k hk => ?_) ?_⟩
      · have hwk : τs'[k].WellFormedRec D Δ :=
          (ihs' k hk).1.mpr (hw.1 _ (List.getElem_mem hk))
        refine Compat.ofShapeRec (hw.1 _ (List.getElem_mem hk)) hwk ?_
        simpa only [Value.shape_openLft] using ((ihs' k hk).2 hwk).toShape.symm
      · refine Compat.ofShapeRec hw.2 (ih'.1.mp hw.2) ?_
        simpa only [Value.shape_openLft] using (ih'.2 hw.2).toShape
  case literalValue =>
      intros; rename_i he₀ he₁
      have hc : Compat D _ _ := .literalValue he₀ he₁
      exact ⟨hc.wellFormedRec_iff hD, fun _ => hc⟩
  case symbolicElim =>
      intros; subst_vars
      exact ⟨by simp, fun _ => .symbolic rfl (.refl rfl)⟩
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ h ih
      subst he₀; subst he₁
      exact ⟨by simp, fun _ => .symbolic rfl
        ((ih.2 (by simp)).trans (Compat.symbolic rfl (.refl rfl)).symm)⟩
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀; subst he₁
      exact ifThenElse_wellFormedRec_compat ih₀ ih₁
  case fSymbolic => intros; subst_vars; trivial
  case fIfThenElse => intros; subst_vars; trivial
  case resLoan =>
      intros; rename_i he₀ he₁ _ _ _ _ _ ihp ihc ihf
      subst he₀; subst he₁
      exact resLoan_wellFormedRec_compat
        ⟨ihp.1.symm, fun hw => (ihp.2 (ihp.1.mpr hw)).symm⟩ ihc ihf
  case resBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ ihp ihf
      subst he₀; subst he₁
      exact resBorrow_wellFormedRec_compat hD ihp
        ⟨ihf.1.symm, fun hw => (ihf.2 (ihf.1.mpr hw)).symm⟩
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf hf ih
      subst he₀; subst he₁
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro hw
        exact Value.WellFormedRec.mutLoan_iff.mpr
          (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2
      · intro hw
        have hwf := Value.WellFormedRec.mutLoan_iff.mp hw
        have hwc := (Compat.wellFormedRec_iff hD hcf).mpr hwf
        have hpc := (ih.2 hwc).symm
        exact Value.WellFormedRec.resLoan_iff.mpr
          ⟨hpc, hpc.trans hcf, ih.1.mp hwc, hwc, hwf⟩
      · intro hw
        have hr := Value.WellFormedRec.resLoan_iff.mp hw
        exact .resLoan rfl hr.1 hcf (.trans (hr.1.symm.trans hr.2.1)
          (.symm (.mutLoan rfl (.refl rfl))))
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ _
      subst he₀; subst he₁
      exact ⟨resBorrow_wellFormedRec_iff, fun _ => .resBorrow rfl (.refl rfl)⟩
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ _ hpc hcf
      subst he₀; subst he₁
      exact ⟨Compat.wellFormedRec_iff hD (.mutLoan rfl (.symm (.resLoan rfl hpc hcf hcf))),
        fun _ => .mutLoan rfl (.symm (.resLoan rfl hpc hcf hcf))⟩
  case resBorrowRight =>
      intros; rename_i he₀ he₁
      subst he₀; subst he₁
      exact ⟨resBorrow_wellFormedRec_iff.symm, fun _ => .symm (.resBorrow rfl (.refl rfl))⟩
  case fResLoan => intros; subst_vars; trivial
  case fResBorrow => intros; subst_vars; trivial
  case refl =>
      intro _ _ _ _ he₀; subst he₀
      exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  case transRule =>
      intro _ _ _ _ _ _ _ ih₀ ih₁
      exact ⟨ih₀.1.trans ih₁.1,
        fun hw => (ih₀.2 hw).trans (ih₁.2 (ih₀.1.mp hw))⟩
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ ihp ihc
      subst he0; subst he1
      refine ⟨?_, fun hw => ?_⟩
      · simp only [Value.WellFormedRec.mutBorrow_iff]
        constructor
        · intro hw
          have hp' := ihp.1.mpr hw.2.1
          exact ⟨(ihp.2 hp').trans (hw.1.trans (ihc.2 hw.2.2)), hp', ihc.1.mp hw.2.2⟩
        · intro hw
          have hpc := ihp.2 hw.2.1
          have hcc := ihc.2 (ihc.1.mpr hw.2.2)
          exact ⟨hpc.symm.trans (hw.1.trans hcc.symm), ihp.1.mp hw.2.1,
            ihc.1.mpr hw.2.2⟩
      · rw [Value.WellFormedRec.mutBorrow_iff] at hw
        exact .mutBorrow rfl rfl (ihp.2 (ihp.1.mpr hw.2.1)).symm (ihc.2 hw.2.2)
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedRec.shrBorrow_iff] using ih.1,
        fun hw => .shrBorrow rfl rfl (ih.2 (Value.WellFormedRec.shrBorrow_iff.mp hw))⟩
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      refine ⟨by simpa only [Value.WellFormedRec.mutLoan_iff] using ih.1, fun hw => ?_⟩
      exact .mutLoan rfl ((ih.2 (Value.WellFormedRec.mutLoan_iff.mp hw)).trans
        (Compat.mutLoan rfl (.refl rfl)).symm)
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      refine ⟨by simpa only [Value.WellFormedRec.shrLoan_iff] using ih.1, fun hw => ?_⟩
      exact .shrLoan rfl ((ih.2 (Value.WellFormedRec.shrLoan_iff.mp hw)).trans
        (Compat.shrLoan rfl (.refl rfl)).symm)
  case shrLoanSubsumed =>
      /- The target is the inner type itself, so — exactly as in
         `Subtype-SharedLoan-Dead-Left` — the source's shared loan is simply
         dropped by `Compat-SharedLoan`. -/
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedRec.shrLoan_iff] using ih.1,
        fun hw => .shrLoan rfl (ih.2 (Value.WellFormedRec.shrLoan_iff.mp hw))⟩
  case box =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedRec.box_iff] using ih.1,
        fun hw => .box rfl rfl (ih.2 (Value.WellFormedRec.box_iff.mp hw))⟩
  case tuple =>
      intro _ _ _ _ τs τs' he0 he1 hlen _ ih
      subst he0; subst he1
      refine ⟨?_, fun hw => .tuple rfl rfl hlen (fun i hi =>
        (ih i hi).2 (Value.WellFormedRec.tuple_iff.mp hw τs[i] (List.getElem_mem hi)))⟩
      simp only [Value.WellFormedRec.tuple_iff]
      constructor
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).1.mp (hw τs[i] (List.getElem_mem (by omega)))
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).1.mpr (hw τs'[i] (List.getElem_mem (by omega)))
  case bot =>
      intro _ _ _ _ _ _ he0 he1 _ hc _
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedRec.bot_iff]
          using (Compat.wellFormedRec_iff hD hc).symm,
        fun _ => (Compat.bot rfl hc).symm⟩
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedRec.mutLoan_iff] using ih.1,
        fun hw => .mutLoan rfl (ih.2 (Value.WellFormedRec.mutLoan_iff.mp hw))⟩
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedRec.shrLoan_iff] using ih.1,
        fun hw => .shrLoan rfl (ih.2 (Value.WellFormedRec.shrLoan_iff.mp hw))⟩
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih _
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedRec.mutLoan_iff] using ih.1,
        fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedRec.mutLoan_iff] using ih.1,
        fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedRec.shrLoan_iff] using ih.1,
        fun hw => (Compat.shrLoan rfl (ih.2 hw).symm).symm⟩
  case adt =>
      intro _ _ _ _ T T_d αs αs' τs τs' he0 he1 hd hlenα _ hlenτ _ ih
      subst he0; subst he1
      refine ⟨?_, fun hw => .adt rfl rfl hlenα hlenτ (fun j hj =>
        (ih j hj).2 ((Value.WellFormedRec.adt_iff.mp hw).2 _
          (List.getElem_mem hj)))⟩
      simp only [Value.WellFormedRec.adt_iff]
      constructor
      · rintro ⟨⟨T_d', hd', hlenα', hlenτ'⟩, hwf⟩
        have heq := hd.unique hd'
        subst T_d'
        refine ⟨⟨T_d, hd, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).1.mp (hwf _ (List.getElem_mem (by omega)))
      · rintro ⟨⟨T_d', hd', hlenα', hlenτ'⟩, hwf⟩
        have heq := hd.unique hd'
        subst T_d'
        refine ⟨⟨T_d, hd, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).1.mpr (hwf _ (List.getElem_mem (by omega)))
  case cons =>
      intro _ _ _ _ T n τs τs' υs υs' he0 he1 hlenτ hargs hlenυ _ ihf
      subst he0; subst he1
      have fwd : (Value.cons T n τs υs).WellFormedRec D Δ →
          Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
        intro hw
        exact Compat.cons_of_wellFormedRec hw hlenτ hargs hlenυ (fun k hk =>
          (ihf k hk).2 ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)))
      have bwd : (Value.cons T n τs' υs').WellFormedRec D Δ →
          Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
        intro hw
        apply Compat.symm
        refine Compat.cons_of_wellFormedRec hw hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hlenυ.symm ?_
        intro k hk
        have hwk := (ihf k (by omega)).1.mpr
          ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        exact ((ihf k (by omega)).2 hwk).symm
      exact ⟨⟨fun hw => (Compat.wellFormedRec_iff hD (fwd hw)).mp hw,
        fun hw => (Compat.wellFormedRec_iff hD (bwd hw)).mpr hw⟩, fwd⟩
  case consAdt =>
      intro _ _ _ _ T T_d n αs' τs τs' υs τf
        he0 he1 hd hlenα hlenτ hargs hn hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have fwd : (Value.cons T n τs υs).WellFormedRec D Δ →
          Compat D (.cons T n τs υs) (.adt T αs' τs') := by
        intro hw
        exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ (fun k hk =>
          (ihf k hk).2 ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)))
      have bwd : (Value.adt T αs' τs').WellFormedRec D Δ →
          Compat D (.cons T n τs υs) (.adt T αs' τs') := by
        intro hw
        exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ (fun k hk =>
          (ihf k hk).2 ((ihf k hk).1.mpr
            (TypeDecl.fieldTypes_wellFormedRec hD hd hw k (by omega))))
      exact ⟨⟨fun hw => (Compat.wellFormedRec_iff hD (fwd hw)).mp hw,
        fun hw => (Compat.wellFormedRec_iff hD (bwd hw)).mpr hw⟩, fwd⟩
  case adtStruct =>
      intro _ _ _ _ T T_d αs τs τs' υs τf
        he0 he1 hd hlenα hone hlenτ hargs hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hn : 0 < T_d.constructors.length := by omega
      have fwd : (Value.adt T αs τs).WellFormedRec D Δ →
          Compat D (.adt T αs τs) (.cons T 0 τs' υs) := by
        intro hw
        apply Compat.symm
        exact .consAdt rfl rfl hd hlenα hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hn rfl hlenυ.symm (fun k hk =>
            ((ihf k (by omega)).2
              (TypeDecl.fieldTypes_wellFormedRec hD hd hw k (by omega))).symm)
      have bwd : (Value.cons T 0 τs' υs).WellFormedRec D Δ →
          Compat D (.adt T αs τs) (.cons T 0 τs' υs) := by
        intro hw
        apply Compat.symm
        refine .consAdt rfl rfl hd hlenα hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hn rfl hlenυ.symm ?_
        intro k hk
        have hwk := (ihf k (by omega)).1.mpr
          ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        exact ((ihf k (by omega)).2 hwk).symm
      exact ⟨⟨fun hw => (Compat.wellFormedRec_iff hD (fwd hw)).mp hw,
        fun hw => (Compat.wellFormedRec_iff hD (bwd hw)).mpr hw⟩, fwd⟩
  case covariant => intro _ _ _ _ ih; exact ih
  case contravariant =>
      intro _ _ _ _ ih
      exact ⟨ih.1.symm, fun hw => (ih.2 (ih.1.mpr hw)).symm⟩
  case invariant => intro _ _ _ _ _ ih _; exact ih
  case fVar => intros; subst_vars; trivial
  case fBox => intros; subst_vars; trivial
  case fTuple => intros; subst_vars; trivial
  case fLit => intros; subst_vars; trivial
  case fMutBorrow =>
      intros; rename_i hv _ _ ih _
      subst hv
      exact ih
  case fShrBorrow => intros; subst_vars; trivial
  case fMutLoan => intros; subst_vars; trivial
  case fShrLoan => intros; subst_vars; trivial
  case fAdt => intros; subst_vars; trivial
  case fCons => intros; subst_vars; trivial
  case fStruct => intros; subst_vars; trivial
  case fBot => intros; subst_vars; trivial
  case fFnPtr => intros; subst_vars; trivial
  case fnPtr =>
      intro _ _ _ _ _ _ _ τs τs' τ τ' he0 he1 hlen L _ _ _ ihs ih
      subst he0; subst he1
      obtain ⟨βs, ihs', ih'⟩ := Lifetime.exists_of_cofinite (L := L)
        (fun βs hlen hnd hfresh => And.intro (ihs βs hlen hnd hfresh) (ih βs hlen hnd hfresh))
      simp only [Value.openBody, Value.WellFormedRec.openLft_iff hD] at ihs' ih'
      have hiff : (∀ w ∈ τs, w.WellFormedRec D Δ) ↔ (∀ w ∈ τs', w.WellFormedRec D Δ) := by
        constructor
        · intro hw w hw'
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihs' i (by omega)).1.mpr (hw _ (List.getElem_mem (by omega)))
        · intro hw w hw'
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihs' i hi).1.mp (hw _ (List.getElem_mem (by omega)))
      simp only [Value.WellFormedRec.fnPtr_iff]
      refine ⟨and_congr hiff ih'.1, fun hw => .fnPtr rfl rfl hlen (fun k hk => ?_) ?_⟩
      · have hwk : τs'[k].WellFormedRec D Δ :=
          (ihs' k hk).1.mpr (hw.1 _ (List.getElem_mem hk))
        refine Compat.ofShapeRec (hw.1 _ (List.getElem_mem hk)) hwk ?_
        simpa only [Value.shape_openLft] using ((ihs' k hk).2 hwk).toShape.symm
      · refine Compat.ofShapeRec hw.2 (ih'.1.mp hw.2) ?_
        simpa only [Value.shape_openLft] using (ih'.2 hw.2).toShape

/-- **Shared subtyping preserves well-formedness, and a shared-subtyping
derivation between well-formed values is a compatibility.**

The preservation half is an equivalence because `SharedSubtype-Adt` compares its
type arguments at a *variance*, so a contravariant argument is related in the
opposite direction. -/
theorem SharedSubtype.wellFormedRec_compat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁) :
    (v₀.WellFormedRec D Δ ↔ v₁.WellFormedRec D Δ) ∧
      (v₀.WellFormedRec D Δ → Compat D v₀ v₁) := by
  exact (subtypeBlock_wellFormedRec_compat hD).1 h

/-- **Subtyping preserves well-formedness, and a subtyping derivation between
well-formed values is a compatibility.** -/
theorem Subtype.wellFormedRec_compat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) :
    (v₀.WellFormedRec D Δ ↔ v₁.WellFormedRec D Δ) ∧
      (v₀.WellFormedRec D Δ → Compat D v₀ v₁) := by
  exact (subtypeBlock_wellFormedRec_compat hD).2 h

/-- **Shared subtyping preserves well-formedness.** -/
theorem SharedSubtype.wellFormedRec_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁) :
    v₀.WellFormedRec D Δ ↔ v₁.WellFormedRec D Δ :=
  (h.wellFormedRec_compat hD).1

/-- **Variance-indexed shared subtyping preserves well-formedness.** -/
theorem SharedSubtypeV.wellFormedRec_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Value}
    (h : SharedSubtypeV D Δ Γ p τ τ') :
    τ.WellFormedRec D Δ ↔ τ'.WellFormedRec D Δ := by
  cases h with
  | covariant h => exact h.wellFormedRec_iff hD
  | contravariant h => exact (h.wellFormedRec_iff hD).symm
  | invariant h _ => exact h.wellFormedRec_iff hD

/-- Shared subtyping implies compatibility. Only the *source* needs to be well
    formed: shared subtyping preserves well-formedness. -/
theorem SharedSubtype.toCompatRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ Γ v₀ v₁) (h₀ : v₀.WellFormedRec D Δ) :
    Compat D v₀ v₁ :=
  (h.wellFormedRec_compat hD).2 h₀

/-- `SharedSubtype.toCompat` read from the *target*: preservation is an
    equivalence, so either endpoint's well-formedness will do. -/
theorem SharedSubtype.toCompatRec_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ Γ v₀ v₁) (h₁ : v₁.WellFormedRec D Δ) :
    Compat D v₀ v₁ :=
  (h.wellFormedRec_compat hD).2 ((h.wellFormedRec_compat hD).1.mpr h₁)

/-- **Subtyping preserves well-formedness.** -/
theorem Subtype.wellFormedRec_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) :
    v₀.WellFormedRec D Δ ↔ v₁.WellFormedRec D Δ :=
  (h.wellFormedRec_compat hD).1

/-- **Variance-indexed subtyping preserves well-formedness.** -/
theorem SubtypeV.wellFormedRec_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Value}
    (h : SubtypeV D Δ Γ p τ τ') : τ.WellFormedRec D Δ ↔ τ'.WellFormedRec D Δ := by
  cases h with
  | covariant h => exact h.wellFormedRec_iff hD
  | contravariant h => exact (h.wellFormedRec_iff hD).symm
  | invariant h _ => exact h.wellFormedRec_iff hD

/-- Subtyping implies compatibility. Only the *source* needs to be well formed:
    subtyping preserves well-formedness. -/
theorem Subtype.toCompatRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₀ : v₀.WellFormedRec D Δ) : Compat D v₀ v₁ :=
  (h.wellFormedRec_compat hD).2 h₀

/-- `Subtype.toCompat` read from the *target*. -/
theorem Subtype.toCompatRec_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₁ : v₁.WellFormedRec D Δ) : Compat D v₀ v₁ :=
  (h.wellFormedRec_compat hD).2 ((h.wellFormedRec_compat hD).1.mpr h₁)

/-! ### Well-formedness proper

`Value.WellFormed` also asks the type to be closed, and closedness is *not*
preserved: compatibility ignores lifetimes and binder arities, and shared loans
(`SharedSubtype-SharedLoan`, `Subtype-MutableLoan-Right`, …) relate arbitrary
lifetimes, so a well-formed type can be related to one with a dangling bound
lifetime. The equivalences below therefore take the closedness of both sides as
a hypothesis; compatibility only needs the recursive part. -/

/-- **`Compat` preserves well-formedness** between types that are both closed or
    both not. -/
theorem Compat.wellFormed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {τ τ' : Value} (h : Compat D τ τ') (hlc : τ.LC [] ↔ τ'.LC []) :
    τ.WellFormed D Δ ↔ τ'.WellFormed D Δ :=
  and_congr hlc (h.wellFormedRec_iff hD)

/-- **Shared subtyping preserves well-formedness** (closedness assumed). -/
theorem SharedSubtype.wellFormed_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁)
    (hlc : v₀.LC [] ↔ v₁.LC []) :
    v₀.WellFormed D Δ ↔ v₁.WellFormed D Δ :=
  and_congr hlc (h.wellFormedRec_iff hD)

/-- **Subtyping preserves well-formedness** (closedness assumed). -/
theorem Subtype.wellFormed_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (hlc : v₀.LC [] ↔ v₁.LC []) :
    v₀.WellFormed D Δ ↔ v₁.WellFormed D Δ :=
  and_congr hlc (h.wellFormedRec_iff hD)

/-- **Variance-indexed shared subtyping preserves well-formedness** (closedness
    assumed). -/
theorem SharedSubtypeV.wellFormed_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Value}
    (h : SharedSubtypeV D Δ Γ p τ τ') (hlc : τ.LC [] ↔ τ'.LC []) :
    τ.WellFormed D Δ ↔ τ'.WellFormed D Δ :=
  and_congr hlc (h.wellFormedRec_iff hD)

/-- **Variance-indexed subtyping preserves well-formedness** (closedness
    assumed). -/
theorem SubtypeV.wellFormed_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Value}
    (h : SubtypeV D Δ Γ p τ τ') (hlc : τ.LC [] ↔ τ'.LC []) :
    τ.WellFormed D Δ ↔ τ'.WellFormed D Δ :=
  and_congr hlc (h.wellFormedRec_iff hD)

/-- Shared subtyping from a well-formed source is a compatibility. -/
theorem SharedSubtype.toCompat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ Γ v₀ v₁) (h₀ : v₀.WellFormed D Δ) :
    Compat D v₀ v₁ :=
  h.toCompatRec hD h₀.2

/-- Shared subtyping to a well-formed target is a compatibility. -/
theorem SharedSubtype.toCompat_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ Γ v₀ v₁) (h₁ : v₁.WellFormed D Δ) :
    Compat D v₀ v₁ :=
  h.toCompatRec_target hD h₁.2

/-- Subtyping from a well-formed source is a compatibility. -/
theorem Subtype.toCompat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₀ : v₀.WellFormed D Δ) : Compat D v₀ v₁ :=
  h.toCompatRec hD h₀.2

/-- Subtyping to a well-formed target is a compatibility. -/
theorem Subtype.toCompat_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₁ : v₁.WellFormed D Δ) : Compat D v₀ v₁ :=
  h.toCompatRec_target hD h₁.2

end BorrowCheck.BC

end
