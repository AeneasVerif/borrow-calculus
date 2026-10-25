module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.DeclWellFormed
public import BorrowCheck.BC.Proofs.Binders
public import BorrowCheck.BC.Proofs.Shapes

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

/-! ### Instantiating the existential lifetimes of a constructor -/

/-- Instantiating a declared lifetime only reads the lifetime-argument lookup. -/
private theorem TypeDecl.substLftVar_congr {T₁ T₂ : TypeDecl}
    {αs₁ αs₂ : List (Option LftVar)} (h : ∀ α, T₁.lftArg αs₁ α = T₂.lftArg αs₂ α)
    (a : Option LftVar) : T₁.substLftVar αs₁ a = T₂.substLftVar αs₂ a := by
  rcases a with _ | ⟨α⟩ | ⟨b⟩
  · rfl
  · exact h α
  · rfl

/-- `Value.substDecl` only reads the lifetime-argument lookup and the type
    variables of the declaration. -/
private theorem Value.substDecl_congr_aux {T₁ T₂ : TypeDecl}
    (htv : T₁.typeVars = T₂.typeVars) (τ : Value) :
    ∀ (αs₁ αs₂ : List (Option LftVar)) (τs : List Value),
      (∀ α, T₁.lftArg αs₁ α = T₂.lftArg αs₂ α) →
      τ.substDecl T₁ αs₁ τs = τ.substDecl T₂ αs₂ τs := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (αs₁ αs₂ : List (Option LftVar)) (τs : List Value),
      (∀ α, T₁.lftArg αs₁ α = T₂.lftArg αs₂ α) →
      τ.substDecl T₁ αs₁ τs = τ.substDecl T₂ αs₂ τs)
    (motive_2 := fun vs => ∀ (αs₁ αs₂ : List (Option LftVar)) (τs : List Value),
      (∀ α, T₁.lftArg αs₁ α = T₂.lftArg αs₂ α) →
      vs.map (Value.substDecl T₁ αs₁ τs) = vs.map (Value.substDecl T₂ αs₂ τs))
    (t := τ)
  case lit | symbolic => intros; simp only [Value.substDecl]
  case var =>
    intro a αs₁ αs₂ τs _
    simp only [Value.substDecl, TypeDecl.tyArg, htv]
  case tuple =>
    intro vs ih αs₁ αs₂ τs h
    simp only [Value.substDecl, ih αs₁ αs₂ τs h]
  case mutBorrow =>
    intro α p q ihp ihq αs₁ αs₂ τs h
    simp only [Value.substDecl, ihp αs₁ αs₂ τs h, ihq αs₁ αs₂ τs h,
      TypeDecl.substLftVar_congr h]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih αs₁ αs₂ τs h
    simp only [Value.substDecl, ih αs₁ αs₂ τs h, TypeDecl.substLftVar_congr h]
  case box | bot =>
    intros
    rename_i ih αs₁ αs₂ τs h
    simp only [Value.substDecl, ih αs₁ αs₂ τs h]
  case resBorrow =>
    intro α p β f ihp ihf αs₁ αs₂ τs h
    simp only [Value.substDecl, ihp αs₁ αs₂ τs h, ihf αs₁ αs₂ τs h,
      TypeDecl.substLftVar_congr h]
  case resLoan =>
    intro α p q β f ihp ihq ihf αs₁ αs₂ τs h
    simp only [Value.substDecl, ihp αs₁ αs₂ τs h, ihq αs₁ αs₂ τs h, ihf αs₁ αs₂ τs h,
      TypeDecl.substLftVar_congr h]
  case adt =>
    intro T βs vs ih αs₁ αs₂ τs h
    have hfun : T₁.substLftVar αs₁ = T₂.substLftVar αs₂ :=
      funext (TypeDecl.substLftVar_congr h)
    simp only [Value.substDecl, ih αs₁ αs₂ τs h, hfun]
  case cons =>
    intro T n vs υs ih ihυ αs₁ αs₂ τs h
    simp only [Value.substDecl, ih αs₁ αs₂ τs h, ihυ αs₁ αs₂ τs h]
  case fnPtr =>
    intro n C vs τ ihs ih αs₁ αs₂ τs h
    have h' : ∀ α, T₁.lftArg (αs₁.map (·.map (LftVar.shift 0))) α =
        T₂.lftArg (αs₂.map (·.map (LftVar.shift 0))) α := by
      intro α
      rw [← TypeDecl.lftArg_map (f := (·.map (LftVar.shift 0))) rfl,
        ← TypeDecl.lftArg_map (f := (·.map (LftVar.shift 0))) rfl, h α]
    simp only [Value.substDecl, TypeDecl.substConstraints, ihs _ _ _ h', ih _ _ _ h',
      TypeDecl.substLftVar_congr h']
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ αs₁ αs₂ τs h
    simp only [Value.substDecl, ih₀ αs₁ αs₂ τs h, ih₁ αs₁ αs₂ τs h]
  case nil => intros; rfl
  case cons =>
    intro τ vs ih ihs αs₁ αs₂ τs h
    simp only [List.map_cons, ih αs₁ αs₂ τs h, ihs αs₁ αs₂ τs h]

/-- Padding (or truncating) lifetime arguments to the arity of a declaration
    commutes with a map fixing `∅`. -/
theorem TypeDecl.padLftArgs_map {L L' : Type} (ls : List LftBinder)
    {αs : List (Option L)} {f : Option L → Option L'} (hf : f none = none) :
    (ls.mapIdx (fun i _ => (αs[i]?).getD none)).map f =
      ls.mapIdx (fun i _ => ((αs.map f)[i]?).getD none) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_mapIdx, List.getElem?_map]
    rcases αs[i]? with _ | a
    · simp [hf]
    · simp

/-- The binders of a constructor look up the lifetime arguments of the
    declaration, as long as the instantiation of its existential lifetimes is
    `∅`. -/
private theorem TypeDecl.lftArg_ctorBinders {T_d : TypeDecl} {n : Nat}
    {αs γs : List (Option Lifetime)}
    (hγ : ∀ l < (T_d.ctorExists n).length, (γs[l]?).getD none = none) (α : Lifetime) :
    (T_d.ctorBinders n).lftArg
        ((T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs).map LftVar.ofOpt) α =
      T_d.lftArg (αs.map LftVar.ofOpt) α := by
  simp only [TypeDecl.lftArg, TypeDecl.ctorBinders, List.findIdx?_append]
  cases hidx : T_d.lifetimes.findIdx? (fun b => b.name = α) with
  | some i =>
      have hi : i < T_d.lifetimes.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hidx).1
      simp only [Option.some_or, List.getElem?_map, List.getElem?_append_left
        (show i < (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none)).length by simpa),
        List.getElem?_mapIdx, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
      rcases αs[i]? with _ | a
      · rfl
      · rfl
  | none =>
      simp only [Option.none_or]
      cases hidx' : ((T_d.ctorExists n).map (fun γ => (⟨γ, .invariant⟩ : LftBinder))).findIdx?
          (fun b => b.name = α) with
      | none => rfl
      | some j =>
          have hj := (List.findIdx?_eq_some_iff_findIdx_eq.mp hidx').1
          simp only [List.length_map] at hj
          have hlen : (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none)).length =
              T_d.lifetimes.length := by simp
          simp only [Option.map_some, List.getElem?_map,
            List.getElem?_append_right (show (T_d.lifetimes.mapIdx
              (fun i _ => (αs[i]?).getD none)).length ≤ j + T_d.lifetimes.length by omega),
            hlen, Nat.add_sub_cancel]
          have h := hγ j hj
          rcases hγj : γs[j]? with _ | g
          · rfl
          · rw [hγj, Option.getD_some] at h
            simp [h]

/-- The instantiated field types of a constructor whose existential lifetimes are
    instantiated with `∅` are the declared field types instantiated at the
    arguments of the declaration. -/
theorem TypeDecl.fieldTypes_eq_substDecl {T_d : TypeDecl} {n : Nat}
    {αs γs : List (Option Lifetime)} {τs : List Value}
    (hγ : ∀ l < (T_d.ctorExists n).length, (γs[l]?).getD none = none) :
    T_d.fieldTypes n αs τs γs =
      (T_d.ctor n).fields.map (fun τ => τ.substDecl T_d (αs.map LftVar.ofOpt) τs) := by
  unfold TypeDecl.fieldTypes
  refine List.map_congr_left fun τ _ => ?_
  exact Value.substDecl_congr_aux (T₁ := T_d.ctorBinders n) (T₂ := T_d) rfl τ _ _ τs
    (TypeDecl.lftArg_ctorBinders hγ)

/-- `TypeDecl.fieldTypes_eq_substDecl` at the instantiation `∅⃗` of the existential
    lifetimes. -/
theorem TypeDecl.fieldTypes_existsArgs_none {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Value} :
    T_d.fieldTypes n αs τs (T_d.existsArgs n none) =
      (T_d.ctor n).fields.map (fun τ => τ.substDecl T_d (αs.map LftVar.ofOpt) τs) := by
  refine TypeDecl.fieldTypes_eq_substDecl fun l hl => ?_
  simp [TypeDecl.existsArgs, hl]

/-- `TypeDecl.fieldTypes_eq_substDecl` for a constructor without existential
    lifetime. -/
theorem TypeDecl.fieldTypes_of_ctorExists_nil {T_d : TypeDecl} {n : Nat}
    {αs γs : List (Option Lifetime)} {τs : List Value} (h : T_d.ctorExists n = []) :
    T_d.fieldTypes n αs τs γs =
      (T_d.ctor n).fields.map (fun τ => τ.substDecl T_d (αs.map LftVar.ofOpt) τs) := by
  refine TypeDecl.fieldTypes_eq_substDecl fun l hl => ?_
  simp [h] at hl

/-- The instantiation `∅⃗` of the existential lifetimes is fixed by every map
    fixing `∅`. -/
theorem TypeDecl.existsArgs_none_map {T_d : TypeDecl} {n : Nat}
    {f : Option Lifetime → Option Lifetime} (hf : f none = none) :
    (T_d.existsArgs n none).map f = T_d.existsArgs n none := by
  simp [TypeDecl.existsArgs, hf]

/-- A constructor without existential lifetime has no existential argument. -/
theorem TypeDecl.existsArgs_of_ctorExists_nil {T_d : TypeDecl} {n : Nat}
    (h : T_d.ctorExists n = []) (ρ : Option Lifetime) : T_d.existsArgs n ρ = [] := by
  simp [TypeDecl.existsArgs, h]

/-- A lifetime argument of the binders of a constructor is a lifetime argument
    of the declaration or an instantiation of an existential lifetime. -/
theorem TypeDecl.mem_ctorArgs {T_d : TypeDecl} {αs γs : List (Option Lifetime)}
    {a : Lifetime}
    (h : some a ∈ T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs) :
    some a ∈ αs ∨ some a ∈ γs := by
  rcases List.mem_append.mp h with h | h
  · left
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp h
    simp only [List.getElem_mapIdx] at heq
    rcases hα : αs[i]? with _ | b
    · rw [hα] at heq
      simp at heq
    · rw [hα, Option.getD_some] at heq
      subst heq
      exact List.mem_of_getElem? hα
  · exact Or.inr h

/-- Padding lifetime arguments of the declared arity leaves them unchanged. -/
theorem TypeDecl.padLftArgs_of_length {L : Type} {ls : List LftBinder}
    {αs : List (Option L)} (h : αs.length = ls.length) :
    ls.mapIdx (fun i _ => (αs[i]?).getD none) = αs := by
  apply List.ext_getElem
  · simp [h]
  · intro i h₁ h₂
    simp [List.getElem_mapIdx, List.getElem?_eq_getElem h₂]

/-- The lifetimes bound by the binders of a constructor: the lifetimes of the
    declaration and the existential lifetimes of the constructor. -/
theorem TypeDecl.boundLifetimes_ctorBinders (T_d : TypeDecl) (n : Nat) :
    (T_d.ctorBinders n).boundLifetimes = T_d.boundLifetimes ∪ (T_d.ctorExists n).toFinset := by
  ext x
  simp [TypeDecl.boundLifetimes, TypeDecl.ctorBinders, List.map_append, List.map_map,
    Function.comp_def]

/-- The lifetime arguments of the binders of a constructor, mapped. -/
theorem TypeDecl.ctorArgs_map {T_d : TypeDecl} {αs γs : List (Option Lifetime)}
    {f : Option Lifetime → Option Lifetime} (hf : f none = none) :
    (T_d.lifetimes.mapIdx (fun i _ => ((αs.map f)[i]?).getD none) ++ γs.map f).map
        LftVar.ofOpt =
      ((T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs).map f).map
        LftVar.ofOpt := by
  simp only [List.map_append, TypeDecl.padLftArgs_map _ hf]

/-- The instantiated field types of a constructor commute with a lifetime
    renaming. Like `Value.substDecl_substLifetimes`, this needs no hypothesis:
    in particular neither the declared arity of `ᾱ?` nor `𝒟.WellFormed`. -/
theorem TypeDecl.fieldTypes_substLifetimes {T_d : TypeDecl}
    {n : Nat} {αs γs : List (Option Lifetime)} {τs τf : List Value}
    {σ : Lifetime → Lifetime}
    (h : T_d.fieldTypes n αs τs γs = τf) :
    T_d.fieldTypes n (αs.map (Option.map σ))
        (τs.map (Value.substLifetimes σ)) (γs.map (Option.map σ)) =
      τf.map (Value.substLifetimes σ) := by
  subst h
  have hα : ∀ (βs : List (Option Lifetime)), (βs.map (Option.map σ)).map LftVar.ofOpt =
      (βs.map LftVar.ofOpt).map (Option.map (LftVar.rename σ)) := by
    intro βs
    simp only [List.map_map]
    refine List.map_congr_left fun a _ => ?_
    rcases a with _ | a
    · rfl
    · rfl
  unfold TypeDecl.fieldTypes
  rw [TypeDecl.ctorArgs_map rfl, hα]
  conv_rhs => rw [List.map_map]
  refine (List.map_congr_left ?_).symm
  intro τ _
  exact Value.substDecl_substLifetimes (τs := τs) τ

/-- `TypeDecl.fieldTypes_substLifetimes` at the instantiation `∅⃗` of the
    existential lifetimes. -/
theorem TypeDecl.fieldTypes_existsArgs_substLifetimes {T_d : TypeDecl}
    {n : Nat} {αs : List (Option Lifetime)} {τs τf : List Value}
    {σ : Lifetime → Lifetime}
    (h : T_d.fieldTypes n αs τs (T_d.existsArgs n none) = τf) :
    T_d.fieldTypes n (αs.map (Option.map σ))
        (τs.map (Value.substLifetimes σ)) (T_d.existsArgs n none) =
      τf.map (Value.substLifetimes σ) := by
  have h' := TypeDecl.fieldTypes_substLifetimes (σ := σ) h
  rwa [TypeDecl.existsArgs_none_map rfl] at h'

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

/-- Instantiating a free lifetime with free lifetime arguments gives a free
    lifetime. -/
theorem TypeDecl.substLftVar_ofOpt (T_d : TypeDecl) (αs : List (Option Lifetime))
    (b : Option Lifetime) :
    T_d.substLftVar (αs.map LftVar.ofOpt) (LftVar.ofOpt b) =
      LftVar.ofOpt (b.bind (T_d.lftArg αs)) := by
  rcases b with _ | x
  · rfl
  · exact (TypeDecl.lftArg_map (f := LftVar.ofOpt) rfl).symm

/-- `TypeDecl.substLftVar_ofOpt` keeping the coercion in the do-form produced by
    the elaboration of the rules. -/
theorem TypeDecl.substLftVar_bind (T_d : TypeDecl) (αs : List (Option Lifetime))
    (b : Option Lifetime) :
    T_d.substLftVar (αs.map LftVar.ofOpt) (b >>= fun β => pure (LftVar.free β)) =
      ((b.bind (T_d.lftArg αs)) >>= fun β => pure (LftVar.free β)) := by
  rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt, TypeDecl.substLftVar_ofOpt]

/-- `TypeDecl.substLftVar_ofOpt` on a list of lifetime arguments. -/
theorem TypeDecl.map_substLftVar_ofOpt (T_d : TypeDecl) (αs βs : List (Option Lifetime)) :
    (βs.map LftVar.ofOpt).map (T_d.substLftVar (αs.map LftVar.ofOpt)) =
      (βs.map (fun b => b.bind (T_d.lftArg αs))).map LftVar.ofOpt := by
  simp only [List.map_map]
  exact List.map_congr_left fun b _ => TypeDecl.substLftVar_ofOpt T_d αs b

/-- **The instantiated field types of a constructor compose.** -/
theorem TypeDecl.fieldTypes_substDecl {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {U : String} {U_d : TypeDecl} {n : Nat}
    {βs γs : List (Option Lifetime)} {υs : List Value}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hυ : U_d.typeVars.length ≤ υs.length) :
    (U_d.fieldTypes n βs υs γs).map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs) =
      U_d.fieldTypes n
        (βs.map (fun b => b.bind (T_d.lftArg αs)))
        (υs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs))
        (γs.map (fun b => b.bind (T_d.lftArg αs))) := by
  unfold TypeDecl.fieldTypes
  rw [TypeDecl.ctorArgs_map rfl, ← TypeDecl.map_substLftVar_ofOpt]
  conv_lhs => rw [List.map_map]
  refine List.map_congr_left (fun τ hτ => ?_)
  exact Value.substDecl_substDecl_aux (U_d := U_d.ctorBinders n) τ _ υs _ τs hυ
    (hD.ctor_typeVars hd n hτ)

/-- `TypeDecl.fieldTypes_substDecl` without existential argument. -/
theorem TypeDecl.fieldTypes_substDecl_nil {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {U : String} {U_d : TypeDecl} {n : Nat}
    {βs : List (Option Lifetime)} {υs : List Value}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hυ : U_d.typeVars.length ≤ υs.length) :
    (U_d.fieldTypes n βs υs []).map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs) =
      U_d.fieldTypes n
        (βs.map (fun b => b.bind (T_d.lftArg αs)))
        (υs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)) [] :=
  TypeDecl.fieldTypes_substDecl hD hd hυ

/-- Mapping the free lifetimes, or opening first. -/
theorem LftVar.mapFree_openLft (g : Option Lifetime → Option Lifetime) (k : Nat)
    (a : List (Option Lifetime)) (x : Option LftVar) :
    LftVar.mapFree g (x.bind (LftVar.openLft k a)) =
      (LftVar.mapFree g x).bind (LftVar.openLft k (a.map g)) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · rcases hg : g none with _ | γ
    · simp [LftVar.mapFree, hg, LftVar.ofOpt]
    · simp [LftVar.mapFree, hg, LftVar.ofOpt, LftVar.openLft]
  · rcases hg : g (some γ) with _ | γ'
    · simp [LftVar.mapFree, hg, LftVar.ofOpt, LftVar.openLft]
    · simp [LftVar.mapFree, hg, LftVar.ofOpt, LftVar.openLft]
  · by_cases hd : d = k
    · subst hd
      rcases ha : a[i]? with _ | b
      · simp [LftVar.mapFree, LftVar.openLft, ha]
      · rcases b with _ | b
        · rcases hg : g none with _ | γ
          · simp [LftVar.mapFree, LftVar.openLft, ha, hg, LftVar.ofOpt]
          · simp [LftVar.mapFree, LftVar.openLft, ha, hg, LftVar.ofOpt]
        · rcases hg : g (some b) with _ | γ
          · simp [LftVar.mapFree, LftVar.openLft, ha, hg, LftVar.ofOpt]
          · simp [LftVar.mapFree, LftVar.openLft, ha, hg, LftVar.ofOpt]
    · simp [LftVar.mapFree, LftVar.openLft, hd]

/-- Openings at two different binders commute (the opening lifetimes are free). -/
theorem LftVar.openLft_comm {j j' : Nat} (hj : j ≠ j') (a b : List (Option Lifetime))
    (x : Option LftVar) :
    (x.bind (LftVar.openLft j a)).bind (LftVar.openLft j' b) =
      (x.bind (LftVar.openLft j' b)).bind (LftVar.openLft j a) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · by_cases hd : d = j
    · subst hd
      have hd' : d ≠ j' := hj
      rcases ha : a[i]? with _ | c
      · simp [LftVar.openLft, ha, hd']
      · rcases c with _ | c
        · simp [LftVar.openLft, ha, hd', LftVar.ofOpt]
        · simp [LftVar.openLft, ha, hd', LftVar.ofOpt]
    · by_cases hd' : d = j'
      · subst hd'
        rcases hb : b[i]? with _ | c
        · simp [LftVar.openLft, hb, hd]
        · rcases c with _ | c
          · simp [LftVar.openLft, hb, hd, LftVar.ofOpt]
          · simp [LftVar.openLft, hb, hd, LftVar.ofOpt]
      · simp [LftVar.openLft, hd, hd']

theorem Value.mapOptLifetimes_openLft (g : Option Lifetime → Option Lifetime)
    (a : List (Option Lifetime)) (τ : Value) :
    ∀ k, (τ.openLft k a).mapOptLifetimes g = (τ.mapOptLifetimes g).openLft k (a.map g) := by
  have hl := LftVar.mapFree_openLft g
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ k,
      (τ.openLft k a).mapOptLifetimes g = (τ.mapOptLifetimes g).openLft k (a.map g)) →
      ∀ k, (τs.map (Value.openLft k a)).map (Value.mapOptLifetimes g) =
        (τs.map (Value.mapOptLifetimes g)).map (Value.openLft k (a.map g)) := by
    intro τs ih k
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ k)
  induction τ using Value.induct with
  | lit | var | symbolic => intro k; simp only [Value.openLft, Value.mapOptLifetimes]
  | tuple τs ih => intro k; simp only [Value.openLft, Value.mapOptLifetimes, hlist τs ih k]
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Value.openLft, Value.mapOptLifetimes, hl, ihp k, ihc k]
  | shrBorrow α τ ih => intro k; simp only [Value.openLft, Value.mapOptLifetimes, hl, ih k]
  | mutLoan α τ ih => intro k; simp only [Value.openLft, Value.mapOptLifetimes, hl, ih k]
  | shrLoan α τ ih => intro k; simp only [Value.openLft, Value.mapOptLifetimes, hl, ih k]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Value.openLft, Value.mapOptLifetimes, hl, ihp k, ihc k, ihf k]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [Value.openLft, Value.mapOptLifetimes, hl, ihp k, ihf k]
  | box τ ih => intro k; simp only [Value.openLft, Value.mapOptLifetimes, ih k]
  | adt T αs τs ih =>
      intro k
      simp only [Value.openLft, Value.mapOptLifetimes, hlist τs ih k, List.map_map,
        Function.comp_def, hl]
  | cons T n τs υs ihτ ihυ =>
      intro k
      simp only [Value.openLft, Value.mapOptLifetimes, hlist τs ihτ k, hlist υs ihυ k]
  | bot τ ih => intro k; simp only [Value.openLft, Value.mapOptLifetimes, ih k]
  | fnPtr n C τs τ ihs ih =>
      intro k
      simp only [Value.openLft, Value.mapOptLifetimes, hlist τs ihs (k + 1), ih (k + 1),
        LftVarConstraint.mapFree, LftVarConstraint.openLft, List.map_map, Function.comp_def, hl]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Value.openLft, Value.mapOptLifetimes, ih₀ k, ih₁ k]

theorem Value.openLft_comm (a b : List (Option Lifetime)) (τ : Value) :
    ∀ {j j' : Nat}, j ≠ j' →
      (τ.openLft j a).openLft j' b = (τ.openLft j' b).openLft j a := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ {j j' : Nat}, j ≠ j' →
      (τ.openLft j a).openLft j' b = (τ.openLft j' b).openLft j a) →
      ∀ {j j' : Nat}, j ≠ j' → (τs.map (Value.openLft j a)).map (Value.openLft j' b) =
        (τs.map (Value.openLft j' b)).map (Value.openLft j a) := by
    intro τs ih j j' hj
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ hj)
  induction τ using Value.induct with
  | lit | var | symbolic => intro j j' _; simp only [Value.openLft]
  | tuple τs ih => intro j j' hj; simp only [Value.openLft, hlist τs ih hj]
  | mutBorrow α p c ihp ihc =>
      intro j j' hj
      simp only [Value.openLft, LftVar.openLft_comm hj, ihp hj, ihc hj]
  | shrBorrow α τ ih =>
      intro j j' hj; simp only [Value.openLft, LftVar.openLft_comm hj, ih hj]
  | mutLoan α τ ih =>
      intro j j' hj; simp only [Value.openLft, LftVar.openLft_comm hj, ih hj]
  | shrLoan α τ ih =>
      intro j j' hj; simp only [Value.openLft, LftVar.openLft_comm hj, ih hj]
  | resLoan α p c β f ihp ihc ihf =>
      intro j j' hj
      simp only [Value.openLft, LftVar.openLft_comm hj, ihp hj, ihc hj, ihf hj]
  | resBorrow α p β f ihp ihf =>
      intro j j' hj
      simp only [Value.openLft, LftVar.openLft_comm hj, ihp hj, ihf hj]
  | box τ ih => intro j j' hj; simp only [Value.openLft, ih hj]
  | adt T αs τs ih =>
      intro j j' hj
      simp only [Value.openLft, hlist τs ih hj, List.map_map, Function.comp_def,
        LftVar.openLft_comm hj]
  | cons T n τs υs ihτ ihυ =>
      intro j j' hj
      simp only [Value.openLft, hlist τs ihτ hj, hlist υs ihυ hj]
  | bot τ ih => intro j j' hj; simp only [Value.openLft, ih hj]
  | fnPtr n C τs τ ihs ih =>
      intro j j' hj
      have hj1 : j + 1 ≠ j' + 1 := by omega
      simp only [Value.openLft, hlist τs ihs hj1, ih hj1, LftVarConstraint.openLft,
        List.map_map, Function.comp_def, LftVar.openLft_comm hj1]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro j j' hj; simp only [Value.openLft, ih₀ hj, ih₁ hj]


/-- Lifetime maps do not change shapes. -/
theorem Value.shape_mapOptLifetimes (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Value, (τ.mapOptLifetimes g).shape = τ.shape := by
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic => simp only [Value.mapOptLifetimes, Value.shape]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimes, Value.shape, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | mutBorrow α τ_p τ_c ihp ihc => simp only [Value.mapOptLifetimes, Value.shape, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih | bot τ ih =>
      simp only [Value.mapOptLifetimes, Value.shape, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, Value.shape, ihc]
  | resBorrow α p β f ihp ihf => simp only [Value.mapOptLifetimes, Value.shape, ihp, ihf]
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimes, Value.shape, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | cons T n τs υs ihτ ihυ =>
      simp only [Value.mapOptLifetimes, Value.shape, List.map_map]
      exact congrArg _ (List.map_congr_left ihτ)
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, Value.shape, List.map_map, Function.comp_def, ih]
      rw [List.map_congr_left ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.mapOptLifetimes, Value.shape, ih₀]


/-- Opening with no lifetimes leaves a lifetime unchanged. -/
theorem LftVar.openLft_nil (k : Nat) (x : Option LftVar) : x.bind (LftVar.openLft k []) = x := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · by_cases hd : d = k
    · simp [LftVar.openLft, hd]
    · simp [LftVar.openLft, hd]

/-- Opening with no lifetimes leaves a type unchanged. -/
theorem Value.openLft_nil (τ : Value) : ∀ {k : Nat}, τ.openLft k [] = τ := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ {k : Nat}, τ.openLft k [] = τ) →
      ∀ {k : Nat}, τs.map (Value.openLft k []) = τs := by
    intro τs ih k
    conv_rhs => rw [← List.map_id τs]
    exact List.map_congr_left (fun τ hτ => ih τ hτ)
  have hC : ∀ (C : List LftVarConstraint) (k : Nat), LftVarConstraint.openLft k [] C = C := by
    intro C k
    simp [LftVarConstraint.openLft, LftVar.openLft_nil]
  induction τ using Value.induct with
  | lit | var | symbolic => intro k; simp only [Value.openLft]
  | tuple τs ih => intro k; simp only [Value.openLft, hlist τs ih]
  | mutBorrow α p c ihp ihc => intro k; simp only [Value.openLft, LftVar.openLft_nil, ihp, ihc]
  | shrBorrow α τ ih => intro k; simp only [Value.openLft, LftVar.openLft_nil, ih]
  | mutLoan α τ ih => intro k; simp only [Value.openLft, LftVar.openLft_nil, ih]
  | shrLoan α τ ih => intro k; simp only [Value.openLft, LftVar.openLft_nil, ih]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Value.openLft, LftVar.openLft_nil, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => intro k; simp only [Value.openLft, LftVar.openLft_nil, ihp, ihf]
  | box τ ih => intro k; simp only [Value.openLft, ih]
  | adt T αs τs ih =>
      intro k
      simp only [Value.openLft, hlist τs ih, LftVar.openLft_nil, List.map_id']
  | cons T n τs υs ihτ ihυ => intro k; simp only [Value.openLft, hlist τs ihτ, hlist υs ihυ]
  | bot τ ih => intro k; simp only [Value.openLft, ih]
  | fnPtr n C τs τ ihs ih => intro k; simp only [Value.openLft, hlist τs ihs, ih, hC]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => intro k; simp only [Value.openLft, ih₀, ih₁]


theorem LftVar.openLft_shift_succ {c k : Nat} (hk : k ≤ c) (a : List (Option Lifetime))
    (x : Option LftVar) :
    (x.map (LftVar.shift (c + 1))).bind (LftVar.openLft k a) =
      (x.bind (LftVar.openLft k a)).map (LftVar.shift (c + 1)) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · by_cases hcd : c + 1 ≤ d
    · have hd : d ≠ k := by omega
      have hd1 : d + 1 ≠ k := by omega
      simp [LftVar.shift, LftVar.openLft, hcd, hd, hd1]
    · by_cases hd : d = k
      · subst hd
        rcases ha : a[i]? with _ | e
        · simp [LftVar.shift, LftVar.openLft, ha, hcd]
        · rcases e with _ | e
          · simp [LftVar.shift, LftVar.openLft, ha, hcd, LftVar.ofOpt]
          · simp [LftVar.shift, LftVar.openLft, ha, hcd, LftVar.ofOpt]
      · simp [LftVar.shift, LftVar.openLft, hcd, hd]

theorem LftVarConstraint.openLft_shift_succ {c k : Nat} (hk : k ≤ c)
    (a : List (Option Lifetime)) (C : List LftVarConstraint) :
    LftVarConstraint.openLft k a (LftVarConstraint.shift (c + 1) C) =
      LftVarConstraint.shift (c + 1) (LftVarConstraint.openLft k a C) := by
  simp only [LftVarConstraint.openLft, LftVarConstraint.shift, List.map_map, Function.comp_def,
    LftVar.openLft_shift_succ hk]

theorem Value.openLft_shiftLft_succ (a : List (Option Lifetime)) (τ : Value) :
    ∀ {c k : Nat}, k ≤ c →
      (τ.shiftLft (c + 1)).openLft k a = (τ.openLft k a).shiftLft (c + 1) := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ {c k : Nat}, k ≤ c →
      (τ.shiftLft (c + 1)).openLft k a = (τ.openLft k a).shiftLft (c + 1)) →
      ∀ {c k : Nat}, k ≤ c → (τs.map (Value.shiftLft (c + 1))).map (Value.openLft k a) =
        (τs.map (Value.openLft k a)).map (Value.shiftLft (c + 1)) := by
    intro τs ih c k hk
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ hk)
  induction τ using Value.induct with
  | lit | var | symbolic => intro c k _; simp only [Value.shiftLft, Value.openLft]
  | tuple τs ih => intro c k hk; simp only [Value.shiftLft, Value.openLft, hlist τs ih hk]
  | mutBorrow α p q ihp ihq =>
      intro c k hk
      simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift_succ hk, ihp hk, ihq hk]
  | shrBorrow α τ ih =>
      intro c k hk; simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift_succ hk, ih hk]
  | mutLoan α τ ih =>
      intro c k hk; simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift_succ hk, ih hk]
  | shrLoan α τ ih =>
      intro c k hk; simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift_succ hk, ih hk]
  | resLoan α p q β f ihp ihq ihf =>
      intro c k hk
      simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift_succ hk, ihp hk, ihq hk,
        ihf hk]
  | resBorrow α p β f ihp ihf =>
      intro c k hk
      simp only [Value.shiftLft, Value.openLft, LftVar.openLft_shift_succ hk, ihp hk, ihf hk]
  | box τ ih => intro c k hk; simp only [Value.shiftLft, Value.openLft, ih hk]
  | adt T αs τs ih =>
      intro c k hk
      simp only [Value.shiftLft, Value.openLft, hlist τs ih hk, List.map_map,
        Function.comp_def, LftVar.openLft_shift_succ hk]
  | cons T n τs υs ihτ ihυ =>
      intro c k hk
      simp only [Value.shiftLft, Value.openLft, hlist τs ihτ hk, hlist υs ihυ hk]
  | bot τ ih => intro c k hk; simp only [Value.shiftLft, Value.openLft, ih hk]
  | fnPtr n C τs τ ihs ih =>
      intro c k hk
      have hk1 : k + 1 ≤ c + 1 := by omega
      simp only [Value.shiftLft, Value.openLft, hlist τs ihs hk1, ih hk1,
        LftVarConstraint.openLft_shift_succ hk1]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro c k hk; simp only [Value.shiftLft, Value.openLft, ih₀ hk, ih₁ hk]


/-- Shifting closed constraints leaves them unchanged. -/
theorem LftVarConstraint.shift_eq_self_of_closed {C : List LftVarConstraint}
    (hC : LftVarConstraint.Closed C) (c : Nat) : LftVarConstraint.shift c C = C := by
  have hx : ∀ x : Option LftVar, LftVar.ClosedIn [] x → x.map (LftVar.shift c) = x := by
    intro x hx
    rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
    · rfl
    · rfl
    · simp [LftVar.ClosedIn] at hx
  simp only [LftVarConstraint.shift]
  conv_rhs => rw [← List.map_id C]
  refine List.map_congr_left fun γ hγ => ?_
  obtain ⟨h₁, h₂⟩ := hC γ hγ
  simp [hx _ h₁, hx _ h₂]


/-! ### Closing an opened binder -/

/-- Closing at `β⃗` the lifetime opened at `β⃗` gives it back, for pairwise
    distinct `β⃗` not occurring in it. -/
theorem LftVar.closeLft_openLft (k : Nat) {βs : List Lifetime} (hnd : βs.Nodup)
    (x : Option LftVar) (hx : ∀ β ∈ βs, β ∉ LftVar.freeLifetimes x) :
    (x.bind (LftVar.openLft k (βs.map some))).map (LftVar.closeLft k βs) = x := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · have hγ : γ ∉ βs := fun h => hx γ h (by simp)
    simp [LftVar.openLft, LftVar.closeLft, List.idxOf?_eq_none_iff.mpr hγ]
  · by_cases hd : d = k
    · subst hd
      by_cases hi : i < βs.length
      · simp only [Option.bind_some, LftVar.openLft, if_true, List.getElem?_map,
          List.getElem?_eq_getElem hi, Option.map_some, LftVar.ofOpt, LftVar.closeLft]
        rw [List.idxOf?_eq_some_iff.mpr ⟨hi, rfl, fun j hj heq => by
          have := (hnd.getElem_inj_iff (hi := by omega) (hj := hi)).mp heq
          omega⟩]
      · simp [LftVar.openLft, LftVar.closeLft, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    · simp [LftVar.openLft, LftVar.closeLft, hd]

/-- `LftVar.closeLft_openLft` for constraints. -/
theorem LftVarConstraint.closeLft_openLft (k : Nat) {βs : List Lifetime} (hnd : βs.Nodup)
    (C : List LftVarConstraint) (hC : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C) :
    LftVarConstraint.closeLft k βs (LftVarConstraint.openLft k (βs.map some) C) = C := by
  simp only [LftVarConstraint.closeLft, LftVarConstraint.openLft, List.map_map, Function.comp_def]
  conv_rhs => rw [← List.map_id C]
  refine List.map_congr_left fun c hc => ?_
  rw [LftVar.closeLft_openLft k hnd c.shorter (fun β hβ h => hC β hβ
      (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl h⟩)),
    LftVar.closeLft_openLft k hnd c.longer (fun β hβ h => hC β hβ
      (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr h⟩))]
  rfl

/-- Closing at `β⃗` the type opened at `β⃗` gives it back, for pairwise distinct
    `β⃗` not occurring in it. -/
theorem Value.closeLft_openLft {βs : List Lifetime} (hnd : βs.Nodup) (τ : Value) :
    ∀ (k : Nat), (∀ β ∈ βs, β ∉ τ.allLifetimes) →
      (τ.openLft k (βs.map some)).closeLft k βs = τ := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ (k : Nat), (∀ β ∈ βs, β ∉ τ.allLifetimes) →
      (τ.openLft k (βs.map some)).closeLft k βs = τ) →
      ∀ (k : Nat), (∀ β ∈ βs, β ∉ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅) →
        (τs.map (Value.openLft k (βs.map some))).map (Value.closeLft k βs) = τs := by
    intro τs ih k h
    simp only [List.map_map]
    conv_rhs => rw [← List.map_id τs]
    exact List.map_congr_left fun τ hτ => ih τ hτ k fun β hβ h' =>
      h β hβ (Values.mem_foldl_allLifetimes hτ h')
  have hl := fun (k : Nat) (x : Option LftVar) (hx : ∀ β ∈ βs, β ∉ LftVar.freeLifetimes x) =>
    LftVar.closeLft_openLft k hnd x hx
  induction τ using Value.induct with
  | lit | var | symbolic => intro k _; simp only [Value.openLft, Value.closeLft]
  | tuple τs ih =>
      intro k h
      simp only [Value.allLifetimes] at h
      simp only [Value.openLft, Value.closeLft, hlist τs ih k h]
  | mutBorrow α p c ihp ihc =>
      intro k h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.openLft, Value.closeLft, hl k α (fun β hβ => (h β hβ).1.1),
        ihp k (fun β hβ => (h β hβ).1.2), ihc k (fun β hβ => (h β hβ).2)]
  | shrBorrow α τ ih =>
      intro k h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.openLft, Value.closeLft, hl k α (fun β hβ => (h β hβ).1),
        ih k (fun β hβ => (h β hβ).2)]
  | mutLoan α τ ih =>
      intro k h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.openLft, Value.closeLft, hl k α (fun β hβ => (h β hβ).1),
        ih k (fun β hβ => (h β hβ).2)]
  | shrLoan α τ ih =>
      intro k h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.openLft, Value.closeLft, hl k α (fun β hβ => (h β hβ).1),
        ih k (fun β hβ => (h β hβ).2)]
  | resLoan α p c β' f ihp ihc ihf =>
      intro k h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.openLft, Value.closeLft, hl k α (fun β hβ => (h β hβ).1.1.1.1),
        hl k β' (fun β hβ => (h β hβ).1.2), ihp k (fun β hβ => (h β hβ).1.1.1.2),
        ihc k (fun β hβ => (h β hβ).1.1.2), ihf k (fun β hβ => (h β hβ).2)]
  | resBorrow α p β' f ihp ihf =>
      intro k h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.openLft, Value.closeLft, hl k α (fun β hβ => (h β hβ).1.1.1),
        hl k β' (fun β hβ => (h β hβ).1.2), ihp k (fun β hβ => (h β hβ).1.1.2),
        ihf k (fun β hβ => (h β hβ).2)]
  | box τ ih =>
      intro k h
      simp only [Value.allLifetimes] at h
      simp only [Value.openLft, Value.closeLft, ih k h]
  | bot τ ih =>
      intro k h
      simp only [Value.allLifetimes] at h
      simp only [Value.openLft, Value.closeLft, ih k h]
  | adt T αs τs ih =>
      intro k h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.openLft, Value.closeLft, hlist τs ih k (fun β hβ => (h β hβ).2),
        List.map_map, Function.comp_def]
      congr 1
      conv_rhs => rw [← List.map_id αs]
      refine List.map_congr_left fun α hα => hl k α fun β hβ hm => (h β hβ).1 ?_
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨α, hα, by
        rcases α with _ | ⟨γ⟩ | b
        · simp [LftVar.freeLifetimes, LftVar.toFree?] at hm
        · simpa [LftVar.freeLifetimes, LftVar.toFree?] using hm
        · simp [LftVar.freeLifetimes, LftVar.toFree?] at hm⟩
  | cons T n τs υs ihτ ihυ =>
      intro k h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.openLft, Value.closeLft, hlist τs ihτ k (fun β hβ => (h β hβ).1),
        hlist υs ihυ k (fun β hβ => (h β hβ).2)]
  | fnPtr n C τs τ ihs ih =>
      intro k h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.openLft, Value.closeLft,
        LftVarConstraint.closeLft_openLft (k + 1) hnd C (fun β hβ => (h β hβ).1.1),
        hlist τs ihs (k + 1) (fun β hβ => (h β hβ).1.2), ih (k + 1) (fun β hβ => (h β hβ).2)]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k h
      simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
      simp only [Value.openLft, Value.closeLft, ih₀ k (fun β hβ => (h β hβ).1),
        ih₁ k (fun β hβ => (h β hβ).2)]

/-- `Value.closeLft_openLft` at the outermost binder. -/
theorem Value.closeBody_openBody {βs : List Lifetime} (hnd : βs.Nodup) {τ : Value}
    (h : ∀ β ∈ βs, β ∉ τ.allLifetimes) : (τ.openBody (βs.map some)).closeBody βs = τ :=
  Value.closeLft_openLft hnd τ 0 h

/-- `LftVarConstraint.closeLft_openLft` at the outermost binder. -/
theorem LftVarConstraint.closeBody_openBody {βs : List Lifetime} (hnd : βs.Nodup)
    {C : List LftVarConstraint} (h : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C) :
    LftVarConstraint.closeBody βs (LftVarConstraint.openBody (βs.map some) C) = C :=
  LftVarConstraint.closeLft_openLft 0 hnd C h


/-- Closing a binder does not change the shape. -/
theorem Value.shape_closeLft (βs : List Lifetime) (τ : Value) :
    ∀ k, (τ.closeLft k βs).shape = τ.shape := by
  apply Value.rec
    (motive_1 := fun τ => ∀ k, (τ.closeLft k βs).shape = τ.shape)
    (motive_2 := fun τs => ∀ k, (τs.map (Value.closeLft k βs)).map Value.shape =
      τs.map Value.shape)
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.closeLft]
  case tuple =>
    intro τs ih k
    simp only [Value.closeLft, Value.shape, ih]
  case mutBorrow =>
    intro α p q ihp ihq k
    simp only [Value.closeLft, Value.shape, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan | box | bot =>
    intros
    rename_i ih k
    simp only [Value.closeLft, Value.shape, ih]
  case resBorrow =>
    intro α p β f ihp ihf k
    simp only [Value.closeLft, Value.shape, ihp, ihf]
  case resLoan =>
    intro α p q β f _ ihq _ k
    simp only [Value.closeLft, Value.shape, ihq]
  case adt =>
    intro T αs τs ih k
    simp only [Value.closeLft, Value.shape, ih]
  case cons =>
    intro T n τs υs ih _ k
    simp only [Value.closeLft, Value.shape, ih]
  case fnPtr =>
    intro n C τs τ ihs ih k
    simp only [Value.closeLft, Value.shape, ihs, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ _ k
    simp only [Value.closeLft, Value.shape, ih₀]
  case nil => intro k; rfl
  case cons =>
    intro τ τs ih ihs k
    simp only [List.map_cons, ih, ihs]

@[simp] theorem Value.shape_closeBody (βs : List Lifetime) (τ : Value) :
    (τ.closeBody βs).shape = τ.shape :=
  Value.shape_closeLft βs τ 0


/-- A fresh lifetime does not occur in the avoided set. -/
theorem Fresh.not_mem {n : Nat} {βs : List Lifetime} {X : Finset Lifetime}
    (h : Fresh n βs X) {β : Lifetime} (hβ : β ∈ βs) : β ∉ X := fun hX => by
  have : β ∈ βs.toFinset ∩ X := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hβ, hX⟩
  rw [h.2.2] at this
  exact Finset.notMem_empty _ this

/-- A fresh lifetime does not occur in the right part of the avoided set. -/
theorem Fresh.not_mem_right {n : Nat} {βs : List Lifetime} {X Y : Finset Lifetime}
    (h : Fresh n βs (X ∪ Y)) {β : Lifetime} (hβ : β ∈ βs) : β ∉ Y :=
  fun hY => h.not_mem hβ (Finset.mem_union_right _ hY)

/-- A fresh lifetime does not occur in the left part of the avoided set. -/
theorem Fresh.not_mem_left {n : Nat} {βs : List Lifetime} {X Y : Finset Lifetime}
    (h : Fresh n βs (X ∪ Y)) {β : Lifetime} (hβ : β ∈ βs) : β ∉ X :=
  fun hX => h.not_mem hβ (Finset.mem_union_left _ hX)

end BorrowCheck.BC

end
