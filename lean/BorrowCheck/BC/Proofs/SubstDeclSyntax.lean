module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.DeclWellFormed
public import BorrowCheck.BC.Proofs.Binders
public import BorrowCheck.BC.Proofs.Shapes
public import BorrowCheck.BC.Proofs.FullLifetimes
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

/-!
# Commuting declaration instantiation with a lifetime renaming

`Ty.substDecl` instantiates the binders of a declaration inside a *declared*
field type; `Ty.substLifetimes` renames the lifetimes of a value. The two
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

/-- `LftVar.subst` only reads the lifetime part of a substitution. -/
theorem LftVar.subst_congr {δ δ' : Subst} (h : δ'.lftVars = δ.lftVars) :
    LftVar.subst δ' = LftVar.subst δ := by
  funext α
  rcases α with _ | ⟨α⟩ | b
  · rfl
  · simp only [LftVar.subst, h]
  · rfl

/-- Applying a substitution commutes with shifting the bound lifetimes. -/
@[simp] theorem LftVar.subst_map_shift (δ : Subst) (c : Nat) (α : Option LftVar) :
    LftVar.subst δ (α.map (LftVar.shift c)) = (LftVar.subst δ α).map (LftVar.shift c) := by
  rcases α with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · cases h : δ.lftVars α with
    | none => simp [LftVar.subst, LftVar.shift, LftVar.ofOpt, h]
    | some β => simp [LftVar.subst, LftVar.shift, LftVar.ofOpt, h]
  · by_cases h : c ≤ d
    · simp [LftVar.subst, LftVar.shift, h]
    · simp [LftVar.subst, LftVar.shift, h]

@[simp] theorem LftVarConstraint.lifetimes_shift (c : Nat) (C : List LftVarConstraint) :
    LftVarConstraint.lifetimes (LftVarConstraint.shift c C) = LftVarConstraint.lifetimes C := by
  simp only [LftVarConstraint.lifetimes, LftVarConstraint.shift, List.foldl_map,
    LftVar.freeLifetimes_map_shift]

/-- Shifting the bound lifetimes of a value commutes with renaming its free ones. -/
theorem Ty.substLifetimes_shiftLft (σ : Lifetime → Lifetime) (τ : Ty) :
    ∀ c, (τ.shiftLft c).substLifetimes σ = (τ.substLifetimes σ).shiftLft c := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ c, (τ.shiftLft c).substLifetimes σ = (τ.substLifetimes σ).shiftLft c)
    (motive_2 := fun τs => ∀ c, (τs.map (Ty.shiftLft c)).map (Ty.substLifetimes σ) =
      (τs.map (Ty.substLifetimes σ)).map (Ty.shiftLft c))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ c, (υs.map (Ty.shiftLft c)).map
                            (Ty.substLifetimes σ) =
      (υs.map (Ty.substLifetimes σ)).map (Ty.shiftLft c))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ c, (υs.map (Ty.shiftLft c)).map
                              (Ty.substLifetimes σ) =
      (υs.map (Ty.substLifetimes σ)).map (Ty.shiftLft c))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Ty.shiftLft, Ty.substLifetimes]
  case tuple =>
    intro τs ih c
    simp only [Ty.shiftLft, Ty.substLifetimes, ih]
  case mutBorrow =>
    intro α p q ihp ihq c
    simp only [Ty.shiftLft, Ty.substLifetimes, ihp, ihq, Option.map_map,
      Function.comp_def, LftVar.rename_shift]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih c
    simp only [Ty.shiftLft, Ty.substLifetimes, ih, Option.map_map,
      Function.comp_def, LftVar.rename_shift]
  case box | bot =>
    intros
    rename_i ih c
    simp only [Ty.shiftLft, Ty.substLifetimes, ih]
  case resBorrow =>
    intro α p β f ihp ihf c
    simp only [Ty.shiftLft, Ty.substLifetimes, ihp, ihf, Option.map_map,
      Function.comp_def, LftVar.rename_shift]
  case resLoan =>
    intro α p q β f ihp ihq ihf c
    simp only [Ty.shiftLft, Ty.substLifetimes, ihp, ihq, ihf, Option.map_map,
      Function.comp_def, LftVar.rename_shift]
  case adt =>
    intro T αs τs ih c
    simp only [Ty.shiftLft, Ty.substLifetimes, ih, List.map_map, Option.map_map,
      LftVar.rename_shift, Function.comp_def]
  case cons =>
    intro T n τs υs ih ihυ c
    simp only [Ty.shiftLft, Ty.substLifetimes, ih, ihυ]
  case fnPtr =>
    intro n C τs τ ihs ih c
    simp only [Ty.shiftLft, Ty.substLifetimes, ihs, ih, LftVarConstraint.shift,
      List.map_map, Option.map_map, LftVar.rename_shift, Function.comp_def]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ c
    simp only [Ty.shiftLft, Ty.substLifetimes, ih₀, ih₁]
  case variants =>
    intro T τs V ih ihV c
    simp only [Ty.shiftLft_variants, Ty.substLifetimes_variants]
    rw [ih c, Variants.map_optMap_comm fun υs hυs => ihV υs hυs c]
  case nil => intro c; rfl
  case cons =>
    intro τ τs ih ihs c
    simp only [List.map_cons, ih, ihs]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- Shifting the bound lifetimes of a value does not change its free lifetimes. -/
theorem Ty.lifetimes_shiftLft (τ : Ty) :
    ∀ c, (τ.shiftLft c).lifetimes = τ.lifetimes := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ c, (τ.shiftLft c).lifetimes = τ.lifetimes)
    (motive_2 := fun τs => ∀ c acc,
      (τs.map (Ty.shiftLft c)).foldl (fun acc τ => acc ∪ τ.lifetimes) acc =
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc)
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ c acc,
      (υs.map (Ty.shiftLft c)).foldl (fun acc τ => acc ∪ τ.lifetimes) acc =
        υs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc)
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ c acc,
      (υs.map (Ty.shiftLft c)).foldl (fun acc τ => acc ∪ τ.lifetimes) acc =
        υs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc)
    (t := τ)
  case lit | var | symbolic => intros; simp only [Ty.shiftLft, Ty.lifetimes]
  case tuple =>
    intro τs ih c
    simp only [Ty.shiftLft, Ty.lifetimes, ih]
  case mutBorrow =>
    intro α p q ihp ihq c
    simp only [Ty.shiftLft, Ty.lifetimes, ihp, ihq, LftVar.freeLifetimes_map_shift]
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih c
    simp only [Ty.shiftLft, Ty.lifetimes, ih, LftVar.freeLifetimes_map_shift]
  case bot => intros; simp only [Ty.shiftLft, Ty.lifetimes]
  case resBorrow =>
    intro α p β f ihp ihf c
    simp only [Ty.shiftLft, Ty.lifetimes, ihp, ihf, LftVar.freeLifetimes_map_shift]
  case resLoan =>
    intro α p q β f ihp ihq ihf c
    simp only [Ty.shiftLft, Ty.lifetimes, ihp, ihq, ihf,
      LftVar.freeLifetimes_map_shift]
  case adt =>
    intro T αs τs ih c
    simp only [Ty.shiftLft, Ty.lifetimes, ih, List.flatMap_map,
      LftVar.toFree?_map_shift]
  case cons =>
    intro T n τs υs _ ihυ c
    simp only [Ty.shiftLft, Ty.lifetimes, ihυ]
  case fnPtr =>
    intro n C τs τ ihs ih c
    simp only [Ty.shiftLft, Ty.lifetimes, ihs, ih, LftVarConstraint.lifetimes_shift]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ c
    simp only [Ty.shiftLft, Ty.lifetimes, ih₀, ih₁]
  case variants =>
    intro T τs V _ ihV c
    rw [Ty.shiftLft_variants, Ty.lifetimes_variants, Ty.lifetimes_variants,
      Variants.unionMap_map_optMap]
    exact Variants.unionMap_congr fun υs hυs => ihV υs hυs c ∅
  case nil => intro c acc; rfl
  case cons =>
    intro τ τs ih ihs c acc
    simp only [List.map_cons, List.foldl_cons, ih, ihs]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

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
theorem Ty.shiftLft_shiftLft (τ : Ty) :
    ∀ k c, k ≤ c → (τ.shiftLft k).shiftLft (c + 1) = (τ.shiftLft c).shiftLft k := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ k c, k ≤ c →
      (τ.shiftLft k).shiftLft (c + 1) = (τ.shiftLft c).shiftLft k)
    (motive_2 := fun τs => ∀ k c, k ≤ c →
      (τs.map (Ty.shiftLft k)).map (Ty.shiftLft (c + 1)) =
        (τs.map (Ty.shiftLft c)).map (Ty.shiftLft k))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ k c, k ≤ c →
      (υs.map (Ty.shiftLft k)).map (Ty.shiftLft (c + 1)) =
        (υs.map (Ty.shiftLft c)).map (Ty.shiftLft k))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ k c, k ≤ c →
      (υs.map (Ty.shiftLft k)).map (Ty.shiftLft (c + 1)) =
        (υs.map (Ty.shiftLft c)).map (Ty.shiftLft k))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Ty.shiftLft]
  case tuple =>
    intro τs ih k c hk
    simp only [Ty.shiftLft, ih k c hk]
  case mutBorrow =>
    intro α p q ihp ihq k c hk
    simp only [Ty.shiftLft, ihp k c hk, ihq k c hk, Option.map_map, Function.comp_def,
      LftVar.shift_shift hk]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih k c hk
    simp only [Ty.shiftLft, ih k c hk, Option.map_map, Function.comp_def,
      LftVar.shift_shift hk]
  case box | bot =>
    intros
    rename_i ih k c hk
    simp only [Ty.shiftLft, ih k c hk]
  case resBorrow =>
    intro α p β f ihp ihf k c hk
    simp only [Ty.shiftLft, ihp k c hk, ihf k c hk, Option.map_map, Function.comp_def,
      LftVar.shift_shift hk]
  case resLoan =>
    intro α p q β f ihp ihq ihf k c hk
    simp only [Ty.shiftLft, ihp k c hk, ihq k c hk, ihf k c hk, Option.map_map,
      Function.comp_def, LftVar.shift_shift hk]
  case adt =>
    intro T αs τs ih k c hk
    simp only [Ty.shiftLft, ih k c hk, List.map_map, Option.map_map, Function.comp_def,
      LftVar.shift_shift hk]
  case cons =>
    intro T n τs υs ih ihυ k c hk
    simp only [Ty.shiftLft, ih k c hk, ihυ k c hk]
  case fnPtr =>
    intro n C τs τ ihs ih k c hk
    have hk' : k + 1 ≤ c + 1 := by omega
    simp only [Ty.shiftLft, ihs (k + 1) (c + 1) hk', ih (k + 1) (c + 1) hk',
      LftVarConstraint.shift, List.map_map, Option.map_map, Function.comp_def,
      LftVar.shift_shift hk']
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ k c hk
    simp only [Ty.shiftLft, ih₀ k c hk, ih₁ k c hk]
  case variants =>
    intro T τs V ih ihV k c hk
    simp only [Ty.shiftLft_variants]
    rw [ih k c hk, Variants.map_optMap_comm fun υs hυs => ihV υs hυs k c hk]
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs k c hk
    simp only [List.map_cons, ih k c hk, ihs k c hk]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- Substituting commutes with shifting, provided the substituted types are
    shifted as well. -/
theorem Ty.shiftLft_subst (τ : Ty) :
    ∀ (c : Nat) (δ δ' : Subst), δ'.lftVars = δ.lftVars → (∀ a, δ'.tyVars a = (δ.tyVars a).shiftLft c) →
      (τ.shiftLft c).subst δ' = (τ.subst δ).shiftLft c := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (c : Nat) (δ δ' : Subst), δ'.lftVars = δ.lftVars →
      (∀ a, δ'.tyVars a = (δ.tyVars a).shiftLft c) →
      (τ.shiftLft c).subst δ' = (τ.subst δ).shiftLft c)
    (motive_2 := fun τs => ∀ (c : Nat) (δ δ' : Subst), δ'.lftVars = δ.lftVars →
      (∀ a, δ'.tyVars a = (δ.tyVars a).shiftLft c) →
      (τs.map (Ty.shiftLft c)).map (Ty.subst δ') =
        (τs.map (Ty.subst δ)).map (Ty.shiftLft c))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ (c : Nat) (δ δ' : Subst), δ'.lftVars = δ.lftVars →
      (∀ a, δ'.tyVars a = (δ.tyVars a).shiftLft c) →
      (υs.map (Ty.shiftLft c)).map (Ty.subst δ') =
        (υs.map (Ty.subst δ)).map (Ty.shiftLft c))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ (c : Nat) (δ δ' : Subst),
                              δ'.lftVars = δ.lftVars →
      (∀ a, δ'.tyVars a = (δ.tyVars a).shiftLft c) →
      (υs.map (Ty.shiftLft c)).map (Ty.subst δ') =
        (υs.map (Ty.subst δ)).map (Ty.shiftLft c))
    (t := τ)
  case lit | symbolic => intros; simp only [Ty.shiftLft, Ty.subst]
  case var =>
    intro a c δ δ' _ hty
    simp only [Ty.shiftLft, Ty.subst, hty]
  case tuple =>
    intro τs ih c δ δ' hl hty
    simp only [Ty.shiftLft, Ty.subst, ih c δ δ' hl hty]
  case mutBorrow =>
    intro α p q ihp ihq c δ δ' hl hty
    simp only [Ty.shiftLft, Ty.subst, ihp c δ δ' hl hty, ihq c δ δ' hl hty,
      LftVar.subst_congr hl, LftVar.subst_map_shift]
  case shrBorrow | mutLoan | shrLoan =>
    intro α p ih c δ δ' hl hty
    simp only [Ty.shiftLft, Ty.subst, ih c δ δ' hl hty,
      LftVar.subst_congr hl, LftVar.subst_map_shift]
  case box | bot =>
    intro p ih c δ δ' hl hty
    simp only [Ty.shiftLft, Ty.subst, ih c δ δ' hl hty]
  case resBorrow =>
    intro α p β f ihp ihf c δ δ' hl hty
    simp only [Ty.shiftLft, Ty.subst, ihp c δ δ' hl hty, ihf c δ δ' hl hty,
      LftVar.subst_congr hl, LftVar.subst_map_shift]
  case resLoan =>
    intro α p q β f ihp ihq ihf c δ δ' hl hty
    simp only [Ty.shiftLft, Ty.subst, ihp c δ δ' hl hty, ihq c δ δ' hl hty,
      ihf c δ δ' hl hty, LftVar.subst_congr hl, LftVar.subst_map_shift]
  case adt =>
    intro T αs τs ih c δ δ' hl hty
    simp only [Ty.shiftLft, Ty.subst, ih c δ δ' hl hty, List.map_map,
      Function.comp_def, LftVar.subst_congr hl, LftVar.subst_map_shift]
  case cons =>
    intro T n τs υs ih ihυ c δ δ' hl hty
    simp only [Ty.shiftLft, Ty.subst, ih c δ δ' hl hty, ihυ c δ δ' hl hty]
  case fnPtr =>
    intro n C τs τ ihs ih c δ δ' hl hty
    have hl' : δ'.shift.lftVars = δ.shift.lftVars := hl
    have hty' : ∀ a, δ'.shift.tyVars a = (δ.shift.tyVars a).shiftLft (c + 1) := by
      intro a
      simp only [Subst.shift, hty]
      exact (Ty.shiftLft_shiftLft (δ.tyVars a) 0 c (Nat.zero_le c)).symm
    simp only [Ty.shiftLft, Ty.subst, ihs (c + 1) δ.shift δ'.shift hl' hty',
      ih (c + 1) δ.shift δ'.shift hl' hty', LftVarConstraint.shift, List.map_map,
      Function.comp_def, LftVar.subst_congr hl, LftVar.subst_map_shift]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ c δ δ' hl hty
    simp only [Ty.shiftLft, Ty.subst, ih₀ c δ δ' hl hty, ih₁ c δ δ' hl hty]
  case variants =>
    intro T τs V ih ihV c δ δ' hl hty
    simp only [Ty.shiftLft_variants, Ty.subst_variants]
    rw [ih c δ δ' hl hty, Variants.map_optMap_comm fun υs hυs => ihV υs hυs c δ δ' hl hty]
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs c δ δ' hl hty
    simp only [List.map_cons, ih c δ δ' hl hty, ihs c δ δ' hl hty]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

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

private theorem TypeDecl.tyArg_shiftLft {T_d : TypeDecl} {τs : List Ty}
    {c : Nat} {a : String} :
    ((T_d.tyArg τs a).getD (.var a)).shiftLft c =
      (T_d.tyArg (τs.map (Ty.shiftLft c)) a).getD (.var a) := by
  cases hidx : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [TypeDecl.tyArg, hidx, Ty.shiftLft]
  | some j =>
      by_cases hj : j < τs.length
      · simp only [TypeDecl.tyArg, hidx,
          List.getElem?_eq_getElem hj,
          List.getElem?_eq_getElem (show j < (τs.map (Ty.shiftLft c)).length by
            simpa using hj),
          Option.getD_some, List.getElem_map]
      · have hge : τs.length ≤ j := by omega
        simp only [TypeDecl.tyArg, hidx,
          List.getElem?_eq_none hge,
          List.getElem?_eq_none (show (τs.map (Ty.shiftLft c)).length ≤ j by
            simpa using hge),
          Option.getD_none, Ty.shiftLft]

/-- Declaration instantiation commutes with shifting. -/
theorem Ty.substDecl_shiftLft {T_d : TypeDecl} (τ : Ty) :
    ∀ (c : Nat) (αs : List (Option LftVar)) (τs : List Ty),
      (τ.substDecl T_d αs τs).shiftLft c =
        (τ.shiftLft c).substDecl T_d (αs.map (·.map (LftVar.shift c)))
          (τs.map (Ty.shiftLft c)) := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (c : Nat) (αs : List (Option LftVar)) (τs : List Ty),
      (τ.substDecl T_d αs τs).shiftLft c =
        (τ.shiftLft c).substDecl T_d (αs.map (·.map (LftVar.shift c)))
          (τs.map (Ty.shiftLft c)))
    (motive_2 := fun vs => ∀ (c : Nat) (αs : List (Option LftVar)) (τs : List Ty),
      (vs.map (Ty.substDecl T_d αs τs)).map (Ty.shiftLft c) =
        (vs.map (Ty.shiftLft c)).map (Ty.substDecl T_d (αs.map (·.map (LftVar.shift c)))
          (τs.map (Ty.shiftLft c))))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ (c : Nat) (αs : List (Option LftVar))
                            (τs : List Ty),
      (υs.map (Ty.substDecl T_d αs τs)).map (Ty.shiftLft c) =
        (υs.map (Ty.shiftLft c)).map (Ty.substDecl T_d (αs.map (·.map (LftVar.shift c)))
          (τs.map (Ty.shiftLft c))))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ (c : Nat) (αs : List (Option LftVar))
                              (τs : List Ty),
      (υs.map (Ty.substDecl T_d αs τs)).map (Ty.shiftLft c) =
        (υs.map (Ty.shiftLft c)).map (Ty.substDecl T_d (αs.map (·.map (LftVar.shift c)))
          (τs.map (Ty.shiftLft c))))
    (t := τ)
  case lit | symbolic => intros; simp only [Ty.substDecl, Ty.shiftLft]
  case var =>
    intro a c αs τs
    simpa only [Ty.substDecl, Ty.shiftLft] using
      TypeDecl.tyArg_shiftLft (T_d := T_d) (τs := τs) (c := c) (a := a)
  case tuple =>
    intro vs ih c αs τs
    simp only [Ty.substDecl, Ty.shiftLft, ih]
  case mutBorrow =>
    intro α p q ihp ihq c αs τs
    simp only [Ty.substDecl, Ty.shiftLft, ihp, ihq, TypeDecl.substLftVar_shift]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih c αs τs
    simp only [Ty.substDecl, Ty.shiftLft, ih, TypeDecl.substLftVar_shift]
  case box | bot =>
    intros
    rename_i ih c αs τs
    simp only [Ty.substDecl, Ty.shiftLft, ih]
  case resBorrow =>
    intro α p β f ihp ihf c αs τs
    simp only [Ty.substDecl, Ty.shiftLft, ihp, ihf, TypeDecl.substLftVar_shift]
  case resLoan =>
    intro α p q β f ihp ihq ihf c αs τs
    simp only [Ty.substDecl, Ty.shiftLft, ihp, ihq, ihf, TypeDecl.substLftVar_shift]
  case adt =>
    intro T βs vs ih c αs τs
    simp only [Ty.substDecl, Ty.shiftLft, ih, List.map_map, Function.comp_def,
      TypeDecl.substLftVar_shift]
  case cons =>
    intro T n vs υs ih ihυ c αs τs
    simp only [Ty.substDecl, Ty.shiftLft, ih, ihυ]
  case fnPtr =>
    intro n C vs τ ihs ih c αs τs
    have hα : ((αs.map (·.map (LftVar.shift 0))).map (·.map (LftVar.shift (c + 1)))) =
        (αs.map (·.map (LftVar.shift c))).map (·.map (LftVar.shift 0)) := by
      simp only [List.map_map, Function.comp_def, Option.map_map,
        LftVar.shift_shift (Nat.zero_le c)]
    have hτ : ((τs.map (Ty.shiftLft 0)).map (Ty.shiftLft (c + 1))) =
        (τs.map (Ty.shiftLft c)).map (Ty.shiftLft 0) := by
      simp only [List.map_map, Function.comp_def,
        Ty.shiftLft_shiftLft _ 0 c (Nat.zero_le c)]
    simp only [Ty.substDecl, Ty.shiftLft, ihs, ih, TypeDecl.substConstraints,
      LftVarConstraint.shift, List.map_map, Function.comp_def,
      TypeDecl.substLftVar_shift, hα, hτ]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ c αs τs
    simp only [Ty.substDecl, Ty.shiftLft, ih₀, ih₁]
  case variants =>
    intro T vs V ih ihV c αs τs
    simp only [Ty.substDecl_variants, Ty.shiftLft_variants]
    rw [ih c αs τs, Variants.map_optMap_comm fun υs hυs => ihV υs hυs c αs τs]
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs c αs τs'
    simp only [List.map_cons, ih, ihs]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-! ### Bridge: the substitution `σ` of a declaration is `Ty.substDecl`

The definition layer instantiates the binders of a declaration with the
substitution `T_d.substParams αs τs` (`Ty.subst`); the proofs were written
for the former `Ty.substDecl`. Both are the same function. -/

/-- `Ty.subst σ` is `Ty.substDecl T_d αs τs` as soon as `σ` instantiates
    the free lifetimes and the type variables as `T_d` does. -/
theorem Ty.subst_eq_substDecl {T_d : TypeDecl} (τ : Ty) :
    ∀ (σ : Subst) (αs : List (Option LftVar)) (τs : List Ty),
      (∀ α, LftVar.subst σ (some (.free α)) = T_d.substLftVar αs (some (.free α))) →
      (∀ a, σ.tyVars a = (T_d.tyArg τs a).getD (.var a)) →
      τ.subst σ = τ.substDecl T_d αs τs := by
  have hlv : ∀ (σ : Subst) (αs : List (Option LftVar)),
      (∀ α, LftVar.subst σ (some (.free α)) = T_d.substLftVar αs (some (.free α))) →
      ∀ x, LftVar.subst σ x = T_d.substLftVar αs x := by
    intro σ αs hl x
    rcases x with _ | ⟨α⟩ | b
    · rfl
    · exact hl α
    · rfl
  apply Ty.rec
    (motive_1 := fun τ => ∀ (σ : Subst) (αs : List (Option LftVar)) (τs : List Ty),
      (∀ α, LftVar.subst σ (some (.free α)) = T_d.substLftVar αs (some (.free α))) →
      (∀ a, σ.tyVars a = (T_d.tyArg τs a).getD (.var a)) →
      τ.subst σ = τ.substDecl T_d αs τs)
    (motive_2 := fun vs => ∀ (σ : Subst) (αs : List (Option LftVar)) (τs : List Ty),
      (∀ α, LftVar.subst σ (some (.free α)) = T_d.substLftVar αs (some (.free α))) →
      (∀ a, σ.tyVars a = (T_d.tyArg τs a).getD (.var a)) →
      vs.map (Ty.subst σ) = vs.map (Ty.substDecl T_d αs τs))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ (σ : Subst) (αs : List (Option LftVar))
                            (τs : List Ty),
      (∀ α, LftVar.subst σ (some (.free α)) = T_d.substLftVar αs (some (.free α))) →
      (∀ a, σ.tyVars a = (T_d.tyArg τs a).getD (.var a)) →
      υs.map (Ty.subst σ) = υs.map (Ty.substDecl T_d αs τs))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ (σ : Subst) (αs : List (Option LftVar))
                              (τs : List Ty),
      (∀ α, LftVar.subst σ (some (.free α)) = T_d.substLftVar αs (some (.free α))) →
      (∀ a, σ.tyVars a = (T_d.tyArg τs a).getD (.var a)) →
      υs.map (Ty.subst σ) = υs.map (Ty.substDecl T_d αs τs))
    (t := τ)
  case lit | symbolic => intros; simp only [Ty.substDecl, Ty.subst]
  case var =>
    intro a σ αs τs _ hty
    simp only [Ty.substDecl, Ty.subst, hty]
  case tuple =>
    intro vs ih σ αs τs hl hty
    simp only [Ty.substDecl, Ty.subst, ih σ αs τs hl hty]
  case mutBorrow =>
    intro α p q ihp ihq σ αs τs hl hty
    simp only [Ty.substDecl, Ty.subst, ihp σ αs τs hl hty, ihq σ αs τs hl hty,
      hlv σ αs hl]
  case shrBorrow | mutLoan | shrLoan =>
    intro α p ih σ αs τs hl hty
    simp only [Ty.substDecl, Ty.subst, ih σ αs τs hl hty, hlv σ αs hl]
  case box | bot =>
    intro p ih σ αs τs hl hty
    simp only [Ty.substDecl, Ty.subst, ih σ αs τs hl hty]
  case resBorrow =>
    intro α p β f ihp ihf σ αs τs hl hty
    simp only [Ty.substDecl, Ty.subst, ihp σ αs τs hl hty, ihf σ αs τs hl hty,
      hlv σ αs hl]
  case resLoan =>
    intro α p q β f ihp ihq ihf σ αs τs hl hty
    simp only [Ty.substDecl, Ty.subst, ihp σ αs τs hl hty, ihq σ αs τs hl hty,
      ihf σ αs τs hl hty, hlv σ αs hl]
  case adt =>
    intro T βs vs ih σ αs τs hl hty
    have hf : LftVar.subst σ = T_d.substLftVar αs := funext (hlv σ αs hl)
    simp only [Ty.substDecl, Ty.subst, ih σ αs τs hl hty, hf]
  case cons =>
    intro T n vs υs ih ihυ σ αs τs hl hty
    simp only [Ty.substDecl, Ty.subst, ih σ αs τs hl hty, ihυ σ αs τs hl hty]
  case fnPtr =>
    intro n C vs τ ihs ih σ αs τs hl hty
    have hl' : ∀ α, LftVar.subst σ.shift (some (.free α)) =
        T_d.substLftVar (αs.map (·.map (LftVar.shift 0))) (some (.free α)) := by
      intro α
      have h₁ : LftVar.subst σ.shift (some (.free α)) = LftVar.subst σ (some (.free α)) := rfl
      have h₂ := TypeDecl.substLftVar_shift (T_d := T_d) (αs := αs) 0 (some (.free α))
      simp only [Option.map_some, LftVar.shift] at h₂
      rw [h₁, ← h₂, ← hl α]
      cases h : σ.lftVars α with
      | none => simp [LftVar.subst, h, LftVar.ofOpt]
      | some β => simp [LftVar.subst, h, LftVar.ofOpt, LftVar.shift]
    have hty' : ∀ a, σ.shift.tyVars a =
        (T_d.tyArg (τs.map (Ty.shiftLft 0)) a).getD (.var a) := by
      intro a
      simp only [Subst.shift, hty]
      exact TypeDecl.tyArg_shiftLft
    have hlv' : ∀ x, LftVar.subst σ x =
        T_d.substLftVar (αs.map (·.map (LftVar.shift 0))) x := by
      intro x
      rw [← hl' |> hlv σ.shift _ |> fun h => h x]
      rfl
    simp only [Ty.substDecl, Ty.subst, TypeDecl.substConstraints,
      ihs σ.shift _ _ hl' hty', ih σ.shift _ _ hl' hty', hlv']
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ σ αs τs hl hty
    simp only [Ty.substDecl, Ty.subst, ih₀ σ αs τs hl hty, ih₁ σ αs τs hl hty]
  case variants =>
    intro T vs V ih ihV σ αs τs hl hty
    simp only [Ty.subst_variants, Ty.substDecl_variants]
    rw [ih σ αs τs hl hty, Variants.map_optMap_congr fun υs hυs => ihV υs hυs σ αs τs hl hty]
  case nil => intros; rfl
  case cons =>
    intro v vs ih ihs σ αs τs hl hty
    simp only [List.map_cons, ih σ αs τs hl hty, ihs σ αs τs hl hty]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- **Bridge.** The substitution `σ = T_d.substParams αs τs` of the definition
    layer is the former `Ty.substDecl T_d (αs.map LftVar.ofOpt) τs`. -/
theorem Ty.subst_substParams (T_d : TypeDecl) (αs : List (Option Lifetime))
    (τs : List Ty) (τ : Ty) :
    τ.subst (T_d.substParams αs τs) = τ.substDecl T_d (αs.map LftVar.ofOpt) τs := by
  refine Ty.subst_eq_substDecl τ _ _ _ (fun α => ?_) (fun a => ?_)
  · simp only [LftVar.subst, TypeDecl.substParams, Subst.ofParams, TypeDecl.substLftVar,
      TypeDecl.lftArg, List.findIdx?_map, Function.comp_def]
    cases hidx : T_d.lifetimes.findIdx? (fun b => decide (b.name = α)) with
    | none => rfl
    | some i =>
        simp only [List.getElem?_map]
        cases αs[i]? with
        | none => rfl
        | some a => rfl
  · simp only [TypeDecl.substParams, Subst.ofParams, TypeDecl.tyArg, List.findIdx?_map,
      Function.comp_def]
    cases hidx : T_d.typeVars.findIdx? (fun b => decide (b.name = a)) with
    | none => rfl
    | some j => rfl

/-- **Bridge** for a function declaration: `f_d.substParams (αs.map some) τs`
    is the former `Ty.substFunDecl f_d αs τs`. -/
theorem Ty.subst_funSubstParams (f_d : FunDecl) (αs : List Lifetime)
    (τs : List Ty) (τ : Ty) :
    τ.subst (f_d.substParams (αs.map some) τs) = Ty.substFunDecl f_d αs τs τ := by
  have h := Ty.subst_substParams f_d.binders (αs.map some) τs τ
  have hσ : f_d.binders.substParams (αs.map some) τs = f_d.substParams (αs.map some) τs := by
    simp [TypeDecl.substParams, FunDecl.substParams, FunDecl.binders, List.map_map,
      Function.comp_def]
  rw [hσ] at h
  rw [h, Ty.substFunDecl, List.map_map]
  rfl

/-- The substitution of a function declaration is the one of its binders. -/
theorem FunDecl.substParams_eq_binders (f_d : FunDecl) (αs : List (Option Lifetime))
    (τs : List Ty) : f_d.substParams αs τs = f_d.binders.substParams αs τs := by
  simp [TypeDecl.substParams, FunDecl.substParams, FunDecl.binders, List.map_map,
    Function.comp_def]

/-- The instantiated constraints of a function declaration, with the former
    lookup of the lifetime arguments (`TypeDecl.lftArg`). -/
def FunDecl.instConstraintsOld (f_d : FunDecl) (αs : List (Option Lifetime)) :
    List LftOptConstraint :=
  f_d.lifetimeConstraints.map (fun c₀ =>
    ⟨f_d.binders.lftArg αs c₀.shorter, f_d.binders.lftArg αs c₀.longer⟩)

theorem FunDecl.instConstraints_substParams (f_d : FunDecl) (αs : List (Option Lifetime))
    (τs : List Ty) :
    f_d.instConstraints (f_d.substParams αs τs) = f_d.instConstraintsOld αs := by
  simp only [FunDecl.instConstraints, FunDecl.instConstraintsOld, FunDecl.substParams_eq_binders,
    TypeDecl.substParams_lft]

/-- **Bridge**: the instantiated signature, with the former `Ty.substDecl` and
    `FunDecl.instConstraintsOld`. -/
theorem FunDecl.sig_eq (f_d : FunDecl) (γs : List Lifetime) (αs : List (Option Lifetime))
    (τs : List Ty) :
    f_d.sig γs αs τs =
      .fnPtr γs.length (LftOptConstraint.close γs (f_d.instConstraintsOld αs))
        (f_d.inputs.map (fun p =>
          (p.2.substDecl f_d.binders (αs.map LftVar.ofOpt) τs).close γs))
        ((f_d.output.substDecl f_d.binders (αs.map LftVar.ofOpt) τs).close γs) := by
  simp only [FunDecl.sig, FunDecl.instConstraints_substParams]
  simp only [FunDecl.substParams_eq_binders, Ty.subst_substParams]

/-- The instantiated field types, with the former `Ty.substDecl`. -/
theorem TypeDecl.fieldTypes_eq_substDecl (T_d : TypeDecl) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List Ty) :
    T_d.fieldTypes n αs τs =
      (T_d.ctor n).types.map (fun τ => τ.substDecl T_d (αs.map LftVar.ofOpt) τs) := by
  simp only [TypeDecl.fieldTypes]
  exact List.map_congr_left fun τ _ => Ty.subst_substParams T_d αs τs τ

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
private theorem TypeDecl.tyArg_substLifetimes {T_d : TypeDecl} {τs : List Ty}
    {σ : Lifetime → Lifetime} {a : String} :
    ((T_d.tyArg τs a).getD (.var a)).substLifetimes σ =
      (T_d.tyArg (τs.map (Ty.substLifetimes σ)) a).getD (.var a) := by
  cases hidx : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [TypeDecl.tyArg, hidx, Ty.substLifetimes]
  | some j =>
      by_cases hj : j < τs.length
      · simp only [TypeDecl.tyArg, hidx,
          List.getElem?_eq_getElem hj,
          List.getElem?_eq_getElem (show j < (τs.map (Ty.substLifetimes σ)).length by simpa using hj),
          Option.getD_some, List.getElem_map]
      · have hge : τs.length ≤ j := by omega
        simp only [TypeDecl.tyArg, hidx,
          List.getElem?_eq_none hge,
          List.getElem?_eq_none (show (τs.map (Ty.substLifetimes σ)).length ≤ j by simpa using hge),
          Option.getD_none, Ty.substLifetimes]

/-- Every lifetime of a sub-value of a value is a lifetime of the value.
    Stated in the `foldl` shape used by `Ty.lifetimes` for lists. -/
theorem Tys.mem_foldl_lifetimes {α : Lifetime} {τs : List Ty}
    {acc : Finset Lifetime} {τ : Ty} (hmem : τ ∈ τs)
    (h : α ∈ τ.lifetimes) :
    α ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
  induction τs generalizing acc with
  | nil => simp at hmem
  | cons τ₀ τs ih =>
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · -- the accumulator only ever grows
        have hgrow : ∀ (τs : List Ty) (a b : Finset Lifetime), a ⊆ b →
            τs.foldl (fun acc τ => acc ∪ τ.lifetimes) a ⊆
              τs.foldl (fun acc τ => acc ∪ τ.lifetimes) b := by
          intro τs
          induction τs with
          | nil => intro a b hab; exact hab
          | cons τ₁ τs ihg =>
              intro a b hab
              exact ihg _ _ (Finset.union_subset_union hab subset_rfl)
        have hstart : α ∈ acc ∪ τ.lifetimes := Finset.mem_union_right acc h
        have hbase : ∀ (τs : List Ty) (a : Finset Lifetime), α ∈ a →
            α ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) a := by
          intro τs
          induction τs with
          | nil => intro a ha; exact ha
          | cons τ₁ τs ihb =>
              intro a ha
              exact ihb _ (Finset.mem_union_left _ ha)
        exact hbase τs _ hstart
      · exact ih hmem'

private theorem Ty.substDecl_substLifetimes_aux {T_d : TypeDecl} {σ : Lifetime → Lifetime}
    (τ : Ty) :
    ∀ (αs : List (Option LftVar)) (τs : List Ty),
      (τ.substDecl T_d αs τs).substLifetimes σ =
        τ.substDecl T_d (αs.map (Option.map (LftVar.rename σ)))
          (τs.map (Ty.substLifetimes σ)) := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (αs : List (Option LftVar)) (τs : List Ty),
      (τ.substDecl T_d αs τs).substLifetimes σ =
        τ.substDecl T_d (αs.map (Option.map (LftVar.rename σ)))
          (τs.map (Ty.substLifetimes σ)))
    (motive_2 := fun vs => ∀ (αs : List (Option LftVar)) (τs : List Ty),
      (vs.map (Ty.substDecl T_d αs τs)).map (Ty.substLifetimes σ) =
        vs.map (Ty.substDecl T_d (αs.map (Option.map (LftVar.rename σ)))
          (τs.map (Ty.substLifetimes σ))))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ (αs : List (Option LftVar)) (τs : List Ty),
      (υs.map (Ty.substDecl T_d αs τs)).map (Ty.substLifetimes σ) =
        υs.map (Ty.substDecl T_d (αs.map (Option.map (LftVar.rename σ)))
          (τs.map (Ty.substLifetimes σ))))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ (αs : List (Option LftVar)) (τs : List Ty),
      (υs.map (Ty.substDecl T_d αs τs)).map (Ty.substLifetimes σ) =
        υs.map (Ty.substDecl T_d (αs.map (Option.map (LftVar.rename σ)))
          (τs.map (Ty.substLifetimes σ))))
    (t := τ)
  case lit | symbolic => intros; simp only [Ty.substDecl, Ty.substLifetimes]
  case var =>
    intro a αs τs
    simpa only [Ty.substDecl] using
      TypeDecl.tyArg_substLifetimes (T_d := T_d) (τs := τs) (σ := σ) (a := a)
  case tuple =>
    intro vs ih αs τs
    simp only [Ty.substDecl, Ty.substLifetimes, ih]
  case mutBorrow =>
    intro α p q ihp ihq αs τs
    simp only [Ty.substDecl, Ty.substLifetimes, ihp, ihq,
      TypeDecl.substLftVar_substLifetimes]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih αs τs
    simp only [Ty.substDecl, Ty.substLifetimes, ih,
      TypeDecl.substLftVar_substLifetimes]
  case box | bot =>
    intros
    rename_i ih αs τs
    simp only [Ty.substDecl, Ty.substLifetimes, ih]
  case resBorrow =>
    intro α p β f ihp ihf αs τs
    simp only [Ty.substDecl, Ty.substLifetimes, ihp, ihf,
      TypeDecl.substLftVar_substLifetimes]
  case resLoan =>
    intro α p q β f ihp ihq ihf αs τs
    simp only [Ty.substDecl, Ty.substLifetimes, ihp, ihq, ihf,
      TypeDecl.substLftVar_substLifetimes]
  case adt =>
    intro T βs vs ih αs τs
    simp only [Ty.substDecl, Ty.substLifetimes, ih, List.map_map, Function.comp_def,
      TypeDecl.substLftVar_substLifetimes]
  case cons =>
    intro T n vs υs ih ihυ αs τs
    simp only [Ty.substDecl, Ty.substLifetimes, ih, ihυ]
  case fnPtr =>
    intro n C vs τ ihs ih αs τs
    simp only [Ty.substDecl, Ty.substLifetimes, ihs, ih, TypeDecl.substConstraints,
      List.map_map, Function.comp_def, TypeDecl.substLftVar_substLifetimes, Option.map_map,
      LftVar.rename_shift, Ty.substLifetimes_shiftLft]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ αs τs
    simp only [Ty.substDecl, Ty.substLifetimes, ih₀, ih₁]
  case variants =>
    intro T vs V ih ihV αs τs
    simp only [Ty.substDecl_variants, Ty.substLifetimes_variants]
    rw [ih αs τs, Variants.map_optMap_map]
    congr 1
    apply Variants.map_optMap_congr
    intro υs hυs
    rw [← List.map_map]
    exact ihV υs hυs αs τs
  case nil => intro αs τs; rfl
  case cons =>
    intro τ τs ih ihs αs τs'
    simp only [List.map_cons, ih, ihs]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- **Declaration instantiation commutes with a lifetime renaming.**

    No hypothesis is needed: `TypeDecl.lftArg` and `TypeDecl.tyArg` are total
    lookups whose defaults (the empty lifetime, resp. the type variable itself)
    are fixed by every renaming, and renaming commutes with the shifts performed
    under function-pointer binders. -/
theorem Ty.substDecl_substLifetimes {T_d : TypeDecl}
    {αs : List (Option LftVar)} {τs : List Ty} {σ : Lifetime → Lifetime}
    (τ : Ty) :
    (τ.substDecl T_d αs τs).substLifetimes σ =
      τ.substDecl T_d (αs.map (Option.map (LftVar.rename σ)))
        (τs.map (Ty.substLifetimes σ)) :=
  Ty.substDecl_substLifetimes_aux τ αs τs

/-! ### Instantiation only introduces the lifetimes it is given -/

/-- Membership in a `foldl`-shaped union of `Ty.lifetimes`. -/
theorem Tys.mem_foldl_lifetimes_iff {α : Lifetime} {τs : List Ty}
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

private theorem Ty.mem_substDecl_lifetimes_aux {T_d : TypeDecl} {α : Lifetime}
    (τ : Ty) :
    ∀ (αs : List (Option LftVar)) (τs : List Ty),
      α ∈ (τ.substDecl T_d αs τs).lifetimes →
        some (.free α) ∈ αs ∨ ∃ v ∈ τs, α ∈ v.lifetimes := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (αs : List (Option LftVar)) (τs : List Ty),
      α ∈ (τ.substDecl T_d αs τs).lifetimes →
        some (.free α) ∈ αs ∨ ∃ v ∈ τs, α ∈ v.lifetimes)
    (motive_2 := fun vs => ∀ (αs : List (Option LftVar)) (τs : List Ty),
      ∀ w ∈ vs, α ∈ (w.substDecl T_d αs τs).lifetimes →
        some (.free α) ∈ αs ∨ ∃ v ∈ τs, α ∈ v.lifetimes)
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ (αs : List (Option LftVar)) (τs : List Ty),
      ∀ w ∈ υs, α ∈ (w.substDecl T_d αs τs).lifetimes →
        some (.free α) ∈ αs ∨ ∃ v ∈ τs, α ∈ v.lifetimes)
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ (αs : List (Option LftVar)) (τs : List Ty),
      ∀ w ∈ υs, α ∈ (w.substDecl T_d αs τs).lifetimes →
        some (.free α) ∈ αs ∨ ∃ v ∈ τs, α ∈ v.lifetimes)
    (t := τ)
  case lit | symbolic | bot =>
    intros
    rename_i h
    simp [Ty.substDecl, Ty.lifetimes] at h
  case var =>
    intro a αs τs h
    simp only [Ty.substDecl, TypeDecl.tyArg] at h
    split at h
    · rename_i j _
      cases hj : τs[j]? with
      | none => rw [hj] at h; simp [Ty.lifetimes] at h
      | some v =>
          rw [hj] at h
          simp only [Option.getD_some] at h
          exact Or.inr ⟨v, List.mem_of_getElem? hj, h⟩
    · simp [Ty.lifetimes] at h
  case tuple =>
    intro vs ih αs τs h
    simp only [Ty.substDecl, Ty.lifetimes] at h
    rcases Tys.mem_foldl_lifetimes_iff.mp h with h | ⟨v, hv, hα⟩
    · simp at h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact ih αs τs w hw hα
  case mutBorrow =>
    intro a τ_p τ_c ihp ihc αs τs h
    simp only [Ty.substDecl, Ty.lifetimes, Finset.mem_union] at h
    rcases h with (h | h) | h
    · exact Or.inl (TypeDecl.mem_freeLifetimes_substLftVar h)
    · exact ihp αs τs h
    · exact ihc αs τs h
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih αs τs h
    simp only [Ty.substDecl, Ty.lifetimes, Finset.mem_union] at h
    rcases h with h | h
    · exact Or.inl (TypeDecl.mem_freeLifetimes_substLftVar h)
    · exact ih αs τs h
  case box =>
    intro τ ih αs τs h
    simp only [Ty.substDecl, Ty.lifetimes] at h
    exact ih αs τs h
  case resBorrow =>
    intro _ _ _ _ ihp ihf αs τs h
    simp only [Ty.substDecl, Ty.lifetimes, Finset.mem_union] at h
    rcases h with ((h | h) | h) | h
    · exact Or.inl (TypeDecl.mem_freeLifetimes_substLftVar h)
    · exact ihp αs τs h
    · exact Or.inl (TypeDecl.mem_freeLifetimes_substLftVar h)
    · exact ihf αs τs h
  case resLoan =>
    intro _ _ _ _ _ ihp ihc ihf αs τs h
    simp only [Ty.substDecl, Ty.lifetimes, Finset.mem_union] at h
    rcases h with (((h | h) | h) | h) | h
    · exact Or.inl (TypeDecl.mem_freeLifetimes_substLftVar h)
    · exact ihp αs τs h
    · exact ihc αs τs h
    · exact Or.inl (TypeDecl.mem_freeLifetimes_substLftVar h)
    · exact ihf αs τs h
  case adt =>
    intro T as vs ih αs τs h
    simp only [Ty.substDecl, Ty.lifetimes, Finset.mem_union] at h
    rcases h with h | h
    · simp only [List.mem_toFinset, List.mem_flatMap] at h
      obtain ⟨b, hb, hα⟩ := h
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
      exact Or.inl (TypeDecl.mem_freeLifetimes_substLftVar (a := a)
        (by simpa [LftVar.freeLifetimes] using hα))
    · rcases Tys.mem_foldl_lifetimes_iff.mp h with h | ⟨v, hv, hα⟩
      · simp at h
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        exact ih αs τs w hw hα
  case cons =>
    intro T n vs υs _ ihυ αs τs h
    simp only [Ty.substDecl, Ty.lifetimes] at h
    rcases Tys.mem_foldl_lifetimes_iff.mp h with h | ⟨v, hv, hα⟩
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
    have hτs : (∃ v ∈ τs.map (Ty.shiftLft 0), α ∈ v.lifetimes) →
        ∃ v ∈ τs, α ∈ v.lifetimes := by
      rintro ⟨v, hv, hα⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact ⟨w, hw, by rwa [Ty.lifetimes_shiftLft] at hα⟩
    simp only [Ty.substDecl, Ty.lifetimes, Finset.mem_union] at h
    rcases h with (h | h) | h
    · obtain ⟨c, hc, hα⟩ := LftVarConstraint.mem_lifetimes_iff.mp h
      obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc
      rcases hα with hα | hα
      · exact Or.inl (hαs (TypeDecl.mem_freeLifetimes_substLftVar hα))
      · exact Or.inl (hαs (TypeDecl.mem_freeLifetimes_substLftVar hα))
    · rcases Tys.mem_foldl_lifetimes_iff.mp h with h | ⟨v, hv, hα⟩
      · simp at h
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        exact (ihs _ _ w hw hα).imp hαs hτs
    · exact (ih _ _ h).imp hαs hτs
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ αs τs h
    simp only [Ty.substDecl, Ty.lifetimes, Finset.mem_union] at h
    exact h.elim (ih₀ αs τs) (ih₁ αs τs)
  case variants =>
    intro T vs V _ ihV αs τs h
    rw [Ty.substDecl_variants, Ty.mem_lifetimes_variants] at h
    obtain ⟨_, hυs', _, hυ', hα⟩ := h
    obtain ⟨υs, hυs, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ'
    exact ihV υs hυs αs τs w hw hα
  case nil => intro αs τs w hw; simp at hw
  case cons =>
    intro τ τs ih ihs αs τs' w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih αs τs'
    · exact ihs αs τs' w hw
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- **Instantiation introduces no new lifetime.**

    Because `TypeDecl.lftArg` is a total lookup whose default is the *empty*
    lifetime, every free lifetime of an instantiated declared type comes either
    from the lifetime arguments or from the type arguments — never from the
    declaration itself. -/
theorem Ty.mem_substDecl_lifetimes {T_d : TypeDecl}
    {αs : List (Option LftVar)} {τs : List Ty} {α : Lifetime} (τ : Ty)
    (h : α ∈ (τ.substDecl T_d αs τs).lifetimes) :
    some (.free α) ∈ αs ∨ ∃ v ∈ τs, α ∈ v.lifetimes :=
  Ty.mem_substDecl_lifetimes_aux τ αs τs h

/-- The instantiated field types of a constructor commute with a lifetime
    renaming. Like `Ty.substDecl_substLifetimes`, this needs no hypothesis:
    in particular neither the declared arity of `ᾱ?` nor `𝒟.WellFormed`. -/
theorem TypeDecl.fieldTypes_substLifetimes {T_d : TypeDecl}
    {n : Nat} {αs : List (Option Lifetime)} {τs τf : List Ty}
    {σ : Lifetime → Lifetime}
    (h : T_d.fieldTypes n αs τs = τf) :
    T_d.fieldTypes n (αs.map (Option.map σ))
        (τs.map (Ty.substLifetimes σ)) =
      τf.map (Ty.substLifetimes σ) := by
  subst h
  have hα : (αs.map (Option.map σ)).map LftVar.ofOpt =
      (αs.map LftVar.ofOpt).map (Option.map (LftVar.rename σ)) := by
    simp only [List.map_map]
    refine List.map_congr_left fun a _ => ?_
    rcases a with _ | a
    · rfl
    · rfl
  rw [TypeDecl.fieldTypes_eq_substDecl, TypeDecl.fieldTypes_eq_substDecl]
  rw [hα]
  conv_rhs => rw [List.map_map]
  refine (List.map_congr_left ?_).symm
  intro τ _
  exact Ty.substDecl_substLifetimes (τs := τs) τ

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

/-- Membership in a `foldl`-shaped union of `Ty.allTypeVars`. -/
private theorem Tys.mem_foldl_typeVars_iff {a : String} {τs : List Ty}
    {acc : Finset String} :
    a ∈ τs.foldl (fun acc τ => acc ∪ τ.allTypeVars) acc ↔
      a ∈ acc ∨ ∃ τ ∈ τs, a ∈ τ.allTypeVars := by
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
private theorem Tys.allTypeVars_subset_of_mem {U_d : TypeDecl} {τs : List Ty}
    (h : τs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ ⊆ U_d.boundTypeVars)
    {τ : Ty} (hτ : τ ∈ τs) : τ.allTypeVars ⊆ U_d.boundTypeVars :=
  fun _ ha => h (Tys.mem_foldl_typeVars_iff.mpr (Or.inr ⟨τ, hτ, ha⟩))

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
private theorem Ty.substDecl_substDecl_aux {U_d T_d : TypeDecl} (τ : Ty) :
    ∀ (βs : List (Option LftVar)) (υs : List Ty)
      (αs : List (Option LftVar)) (τs : List Ty),
      U_d.typeVars.length ≤ υs.length → τ.allTypeVars ⊆ U_d.boundTypeVars →
      (τ.substDecl U_d βs υs).substDecl T_d αs τs
        = τ.substDecl U_d (βs.map (T_d.substLftVar αs))
            (υs.map (Ty.substDecl T_d αs τs)) := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (βs : List (Option LftVar)) (υs : List Ty)
      (αs : List (Option LftVar)) (τs : List Ty),
      U_d.typeVars.length ≤ υs.length → τ.allTypeVars ⊆ U_d.boundTypeVars →
      (τ.substDecl U_d βs υs).substDecl T_d αs τs
        = τ.substDecl U_d (βs.map (T_d.substLftVar αs))
            (υs.map (Ty.substDecl T_d αs τs)))
    (motive_2 := fun vs => ∀ (βs : List (Option LftVar)) (υs : List Ty)
      (αs : List (Option LftVar)) (τs : List Ty),
      U_d.typeVars.length ≤ υs.length →
      vs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ ⊆ U_d.boundTypeVars →
      (vs.map (Ty.substDecl U_d βs υs)).map (Ty.substDecl T_d αs τs) =
        vs.map (Ty.substDecl U_d (βs.map (T_d.substLftVar αs))
          (υs.map (Ty.substDecl T_d αs τs))))
    (motive_3 := fun V => ∀ ws, some ws ∈ V → ∀ (βs : List (Option LftVar)) (υs : List Ty)
      (αs : List (Option LftVar)) (τs : List Ty),
      U_d.typeVars.length ≤ υs.length →
      ws.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ ⊆ U_d.boundTypeVars →
      (ws.map (Ty.substDecl U_d βs υs)).map (Ty.substDecl T_d αs τs) =
        ws.map (Ty.substDecl U_d (βs.map (T_d.substLftVar αs))
          (υs.map (Ty.substDecl T_d αs τs))))
    (motive_4 := fun ws? => ∀ ws, ws? = some ws → ∀ (βs : List (Option LftVar)) (υs : List Ty)
      (αs : List (Option LftVar)) (τs : List Ty),
      U_d.typeVars.length ≤ υs.length →
      ws.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ ⊆ U_d.boundTypeVars →
      (ws.map (Ty.substDecl U_d βs υs)).map (Ty.substDecl T_d αs τs) =
        ws.map (Ty.substDecl U_d (βs.map (T_d.substLftVar αs))
          (υs.map (Ty.substDecl T_d αs τs))))
    (t := τ)
  case lit | symbolic => intros; simp only [Ty.substDecl]
  case var =>
    intro a βs υs αs τs hυ ha
    have hmem : a ∈ U_d.boundTypeVars := ha (by simp [Ty.allTypeVars])
    obtain ⟨j, hfind, hj⟩ := TypeDecl.findIdx?_of_mem_boundTypeVars hmem
    have hjlen : j < υs.length := by omega
    simp only [Ty.substDecl, TypeDecl.tyArg, hfind,
      List.getElem?_eq_getElem hjlen,
      List.getElem?_eq_getElem (show j < (υs.map
        (Ty.substDecl T_d αs τs)).length by simpa using hjlen),
      Option.getD_some, List.getElem_map]
  case tuple =>
    intro vs ih βs υs αs τs hυ hsub
    simp only [Ty.allTypeVars] at hsub
    simp only [Ty.substDecl, ih βs υs αs τs hυ hsub]
  case mutBorrow =>
    intro a τ_p τ_c ihp ihc βs υs αs τs hυ hsub
    simp only [Ty.allTypeVars, Finset.union_subset_iff] at hsub
    simp only [Ty.substDecl, TypeDecl.substLftVar_substLftVar,
      ihp βs υs αs τs hυ hsub.1, ihc βs υs αs τs hυ hsub.2]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih βs υs αs τs hυ hsub
    simp only [Ty.allTypeVars] at hsub
    simp only [Ty.substDecl, TypeDecl.substLftVar_substLftVar,
      ih βs υs αs τs hυ hsub]
  case box | bot =>
    intros
    rename_i ih βs υs αs τs hυ hsub
    simp only [Ty.allTypeVars] at hsub
    simp only [Ty.substDecl, ih βs υs αs τs hυ hsub]
  case resBorrow =>
    intro _ _ _ _ ihp ihf βs υs αs τs hυ hsub
    simp only [Ty.allTypeVars, Finset.union_subset_iff] at hsub
    simp only [Ty.substDecl, TypeDecl.substLftVar_substLftVar,
      ihp βs υs αs τs hυ hsub.1, ihf βs υs αs τs hυ hsub.2]
  case resLoan =>
    intro _ _ _ _ _ ihp ihc ihf βs υs αs τs hυ hsub
    simp only [Ty.allTypeVars, Finset.union_subset_iff] at hsub
    simp only [Ty.substDecl, TypeDecl.substLftVar_substLftVar,
      ihp βs υs αs τs hυ hsub.1.1, ihc βs υs αs τs hυ hsub.1.2,
      ihf βs υs αs τs hυ hsub.2]
  case adt =>
    intro T as vs ih βs υs αs τs hυ hsub
    simp only [Ty.allTypeVars] at hsub
    simp only [Ty.substDecl, List.map_map, Function.comp_def,
      TypeDecl.substLftVar_substLftVar, ih βs υs αs τs hυ hsub]
  case cons =>
    intro T n vs υs' ihτ ihυ βs υs αs τs hυ hsub
    simp only [Ty.allTypeVars, Finset.union_subset_iff] at hsub
    simp only [Ty.substDecl, ihτ βs υs αs τs hυ hsub.1, ihυ βs υs αs τs hυ hsub.2]
  case fnPtr =>
    intro n C vs τ ihs ih βs υs αs τs hυ hsub
    simp only [Ty.allTypeVars, Finset.union_subset_iff] at hsub
    have hυ' : U_d.typeVars.length ≤ (υs.map (Ty.shiftLft 0)).length := by simpa using hυ
    have hβ : (βs.map (·.map (LftVar.shift 0))).map
          (T_d.substLftVar (αs.map (·.map (LftVar.shift 0)))) =
        (βs.map (T_d.substLftVar αs)).map (·.map (LftVar.shift 0)) := by
      simp only [List.map_map, Function.comp_def, TypeDecl.substLftVar_shift]
    have hυs : (υs.map (Ty.shiftLft 0)).map
          (Ty.substDecl T_d (αs.map (·.map (LftVar.shift 0))) (τs.map (Ty.shiftLft 0))) =
        (υs.map (Ty.substDecl T_d αs τs)).map (Ty.shiftLft 0) := by
      simp only [List.map_map, Function.comp_def, Ty.substDecl_shiftLft]
    simp only [Ty.substDecl, TypeDecl.substConstraints, List.map_map, Function.comp_def,
      TypeDecl.substLftVar_substLftVar, ihs _ _ _ _ hυ' hsub.1, ih _ _ _ _ hυ' hsub.2,
      hβ, hυs]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ βs υs αs τs hυ hsub
    simp only [Ty.allTypeVars, Finset.union_subset_iff] at hsub
    simp only [Ty.substDecl, ih₀ βs υs αs τs hυ hsub.1, ih₁ βs υs αs τs hυ hsub.2]
  case variants =>
    intro T vs V ih ihV βs υs αs τs hυ hsub
    rw [Ty.allTypeVars_variants, Finset.union_subset_iff] at hsub
    simp only [Ty.substDecl_variants]
    rw [ih βs υs αs τs hυ hsub.1, Variants.map_optMap_map]
    congr 1
    apply Variants.map_optMap_congr
    intro ws hws
    rw [← List.map_map]
    exact ihV ws hws βs υs αs τs hυ fun a ha => hsub.2 (Variants.mem_unionMap.mpr ⟨ws, hws, ha⟩)
  case nil => intros; rfl
  case cons =>
    intro τ vs ih ihs βs υs αs τs hυ hsub
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨ih βs υs αs τs hυ (Tys.allTypeVars_subset_of_mem hsub (by simp)),
      ihs βs υs αs τs hυ (fun _ ha => hsub (Tys.mem_foldl_typeVars_iff.mpr
        (Or.inr (by
          obtain ⟨v, hv, hva⟩ := Tys.mem_foldl_typeVars_iff.mp ha |>.resolve_left
            (by simp)
          exact ⟨v, List.mem_cons_of_mem _ hv, hva⟩))))⟩
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- A declaration whose constructors are consistent has, for every constructor
    index, declared field types mentioning only its own binders. -/
private theorem DeclCtx.WellFormed.ctor_typeVars {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    (n : Nat) {τ : Ty} (hτ : τ ∈ (U_d.ctor n).types) :
    τ.allTypeVars ⊆ U_d.boundTypeVars := by
  refine ((hD.typeDecl hd).1.1 (U_d.ctor n) ?_ τ hτ).2
  simp only [TypeDecl.ctor] at hτ ⊢
  cases hn : U_d.constructors[n]? with
  | none => rw [hn] at hτ; simp at hτ
  | some C => simpa using List.mem_of_getElem? hn

/-- Public composition API, retaining the original private proof. -/
theorem Ty.substituteDecl_comp {U_d T_d : TypeDecl}
    {βs : List (Option LftVar)} {υs : List Ty}
    {αs : List (Option LftVar)} {τs : List Ty} {τ : Ty}
    (hυ : U_d.typeVars.length ≤ υs.length) (hscope : τ.allTypeVars ⊆ U_d.boundTypeVars) :
    (τ.substDecl U_d βs υs).substDecl T_d αs τs =
      τ.substDecl U_d (βs.map (T_d.substLftVar αs))
        (υs.map (Ty.substDecl T_d αs τs)) :=
  Ty.substDecl_substDecl_aux τ βs υs αs τs hυ hscope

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
    {βs : List (Option Lifetime)} {υs : List Ty}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hd : D.HasTypeDecl U U_d)
    (hυ : U_d.typeVars.length ≤ υs.length) :
    (U_d.fieldTypes n βs υs).map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs) =
      U_d.fieldTypes n
        (βs.map (fun b => b.bind (T_d.lftArg αs)))
        (υs.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs)) := by
  have hβ : (βs.map (fun b => b.bind (T_d.lftArg αs))).map LftVar.ofOpt =
      (βs.map LftVar.ofOpt).map (T_d.substLftVar (αs.map LftVar.ofOpt)) := by
    simp only [List.map_map]
    exact List.map_congr_left fun b _ => (TypeDecl.substLftVar_ofOpt T_d αs b).symm
  rw [TypeDecl.fieldTypes_eq_substDecl, TypeDecl.fieldTypes_eq_substDecl]
  rw [hβ]
  conv_lhs => rw [List.map_map]
  refine List.map_congr_left (fun τ hτ => ?_)
  exact Ty.substDecl_substDecl_aux τ _ υs _ τs hυ (hD.ctor_typeVars hd n hτ)

/-- Mapping the free lifetimes, or opening first. -/
theorem LftVar.mapFree_openLft (g : Option Lifetime → Option Lifetime) (k : Nat)
    (a : List (Option Lifetime)) (x : Option LftVar) :
    LftVar.mapFree g (x.bind (LftVar.open a k)) =
      (LftVar.mapFree g x).bind (LftVar.open (a.map g) k) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · rcases hg : g none with _ | γ
    · simp [LftVar.mapFree, hg, LftVar.ofOpt]
    · simp [LftVar.mapFree, hg, LftVar.ofOpt, LftVar.open]
  · rcases hg : g (some γ) with _ | γ'
    · simp [LftVar.mapFree, hg, LftVar.ofOpt, LftVar.open]
    · simp [LftVar.mapFree, hg, LftVar.ofOpt, LftVar.open]
  · by_cases hd : d = k
    · subst hd
      rcases ha : a[i]? with _ | b
      · simp [LftVar.mapFree, LftVar.open, ha]
      · rcases b with _ | b
        · rcases hg : g none with _ | γ
          · simp [LftVar.mapFree, LftVar.open, ha, hg, LftVar.ofOpt]
          · simp [LftVar.mapFree, LftVar.open, ha, hg, LftVar.ofOpt]
        · rcases hg : g (some b) with _ | γ
          · simp [LftVar.mapFree, LftVar.open, ha, hg, LftVar.ofOpt]
          · simp [LftVar.mapFree, LftVar.open, ha, hg, LftVar.ofOpt]
    · simp [LftVar.mapFree, LftVar.open, hd]

/-- Openings at two different binders commute (the opening lifetimes are free). -/
theorem LftVar.openLft_comm {j j' : Nat} (hj : j ≠ j') (a b : List (Option Lifetime))
    (x : Option LftVar) :
    (x.bind (LftVar.open a j)).bind (LftVar.open b j') =
      (x.bind (LftVar.open b j')).bind (LftVar.open a j) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · by_cases hd : d = j
    · subst hd
      have hd' : d ≠ j' := hj
      rcases ha : a[i]? with _ | c
      · simp [LftVar.open, ha, hd']
      · rcases c with _ | c
        · simp [LftVar.open, ha, hd', LftVar.ofOpt]
        · simp [LftVar.open, ha, hd', LftVar.ofOpt]
    · by_cases hd' : d = j'
      · subst hd'
        rcases hb : b[i]? with _ | c
        · simp [LftVar.open, hb, hd]
        · rcases c with _ | c
          · simp [LftVar.open, hb, hd, LftVar.ofOpt]
          · simp [LftVar.open, hb, hd, LftVar.ofOpt]
      · simp [LftVar.open, hd, hd']

theorem Ty.mapOptLifetimes_openLft (g : Option Lifetime → Option Lifetime)
    (a : List (Option Lifetime)) (τ : Ty) :
    ∀ k, (τ.open a k).mapOptLifetimes g = (τ.mapOptLifetimes g).open (a.map g) k := by
  have hl := LftVar.mapFree_openLft g
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, ∀ k,
      (τ.open a k).mapOptLifetimes g = (τ.mapOptLifetimes g).open (a.map g) k) →
      ∀ k, (τs.map (Ty.open a k)).map (Ty.mapOptLifetimes g) =
        (τs.map (Ty.mapOptLifetimes g)).map (Ty.open (a.map g) k) := by
    intro τs ih k
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ k)
  induction τ using Ty.induct with
  | lit | var | symbolic => intro k; simp only [Ty.open, Ty.mapOptLifetimes]
  | tuple τs ih => intro k; simp only [Ty.open, Ty.mapOptLifetimes, hlist τs ih k]
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Ty.open, Ty.mapOptLifetimes, hl, ihp k, ihc k]
  | shrBorrow α τ ih => intro k; simp only [Ty.open, Ty.mapOptLifetimes, hl, ih k]
  | mutLoan α τ ih => intro k; simp only [Ty.open, Ty.mapOptLifetimes, hl, ih k]
  | shrLoan α τ ih => intro k; simp only [Ty.open, Ty.mapOptLifetimes, hl, ih k]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Ty.open, Ty.mapOptLifetimes, hl, ihp k, ihc k, ihf k]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [Ty.open, Ty.mapOptLifetimes, hl, ihp k, ihf k]
  | box τ ih => intro k; simp only [Ty.open, Ty.mapOptLifetimes, ih k]
  | adt T αs τs ih =>
      intro k
      simp only [Ty.open, Ty.mapOptLifetimes, hlist τs ih k, List.map_map,
        Function.comp_def, hl]
  | cons T n τs υs ihτ ihυ =>
      intro k
      simp only [Ty.open, Ty.mapOptLifetimes, hlist τs ihτ k, hlist υs ihυ k]
  | bot τ ih => intro k; simp only [Ty.open, Ty.mapOptLifetimes, ih k]
  | fnPtr n C τs τ ihs ih =>
      intro k
      simp only [Ty.open, Ty.mapOptLifetimes, hlist τs ihs (k + 1), ih (k + 1),
        LftVarConstraint.mapFree, LftVarConstraint.open, List.map_map, Function.comp_def, hl]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Ty.open, Ty.mapOptLifetimes, ih₀ k, ih₁ k]
  | variants T τs V ihτ ihV =>
      intro k
      simp only [Ty.open_variants, Ty.mapOptLifetimes_variants, hlist τs ihτ k]
      rw [Variants.map_optMap_comm fun υs hυs => hlist υs (ihV υs hυs) k]

theorem Ty.openLft_comm (a b : List (Option Lifetime)) (τ : Ty) :
    ∀ {j j' : Nat}, j ≠ j' →
      (τ.open a j).open b j' = (τ.open b j').open a j := by
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, ∀ {j j' : Nat}, j ≠ j' →
      (τ.open a j).open b j' = (τ.open b j').open a j) →
      ∀ {j j' : Nat}, j ≠ j' → (τs.map (Ty.open a j)).map (Ty.open b j') =
        (τs.map (Ty.open b j')).map (Ty.open a j) := by
    intro τs ih j j' hj
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ hj)
  induction τ using Ty.induct with
  | lit | var | symbolic => intro j j' _; simp only [Ty.open]
  | tuple τs ih => intro j j' hj; simp only [Ty.open, hlist τs ih hj]
  | mutBorrow α p c ihp ihc =>
      intro j j' hj
      simp only [Ty.open, LftVar.openLft_comm hj, ihp hj, ihc hj]
  | shrBorrow α τ ih =>
      intro j j' hj; simp only [Ty.open, LftVar.openLft_comm hj, ih hj]
  | mutLoan α τ ih =>
      intro j j' hj; simp only [Ty.open, LftVar.openLft_comm hj, ih hj]
  | shrLoan α τ ih =>
      intro j j' hj; simp only [Ty.open, LftVar.openLft_comm hj, ih hj]
  | resLoan α p c β f ihp ihc ihf =>
      intro j j' hj
      simp only [Ty.open, LftVar.openLft_comm hj, ihp hj, ihc hj, ihf hj]
  | resBorrow α p β f ihp ihf =>
      intro j j' hj
      simp only [Ty.open, LftVar.openLft_comm hj, ihp hj, ihf hj]
  | box τ ih => intro j j' hj; simp only [Ty.open, ih hj]
  | adt T αs τs ih =>
      intro j j' hj
      simp only [Ty.open, hlist τs ih hj, List.map_map, Function.comp_def,
        LftVar.openLft_comm hj]
  | cons T n τs υs ihτ ihυ =>
      intro j j' hj
      simp only [Ty.open, hlist τs ihτ hj, hlist υs ihυ hj]
  | bot τ ih => intro j j' hj; simp only [Ty.open, ih hj]
  | fnPtr n C τs τ ihs ih =>
      intro j j' hj
      have hj1 : j + 1 ≠ j' + 1 := by omega
      simp only [Ty.open, hlist τs ihs hj1, ih hj1, LftVarConstraint.open,
        List.map_map, Function.comp_def, LftVar.openLft_comm hj1]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro j j' hj; simp only [Ty.open, ih₀ hj, ih₁ hj]
  | variants T τs V ihτ ihV =>
      intro j j' hj
      simp only [Ty.open_variants, hlist τs ihτ hj]
      rw [Variants.map_optMap_comm fun υs hυs => hlist υs (ihV υs hυs) hj]


/-- Lifetime maps do not change shapes. -/
theorem Ty.shape_mapOptLifetimes (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Ty, (τ.mapOptLifetimes g).shape = τ.shape := by
  intro τ
  induction τ using Ty.induct with
  | lit | var | symbolic => simp only [Ty.mapOptLifetimes, Ty.shape]
  | tuple τs ih =>
      simp only [Ty.mapOptLifetimes, Ty.shape, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | mutBorrow α τ_p τ_c ihp ihc => simp only [Ty.mapOptLifetimes, Ty.shape, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih | bot τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.shape, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.mapOptLifetimes, Ty.shape, ihc]
  | resBorrow α p β f ihp ihf => simp only [Ty.mapOptLifetimes, Ty.shape, ihp, ihf]
  | adt T αs τs ih =>
      simp only [Ty.mapOptLifetimes, Ty.shape, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | cons T n τs υs ihτ ihυ =>
      simp only [Ty.mapOptLifetimes, Ty.shape, List.map_map]
      exact congrArg _ (List.map_congr_left ihτ)
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.mapOptLifetimes, Ty.shape, List.map_map, Function.comp_def, ih]
      rw [List.map_congr_left ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Ty.mapOptLifetimes, Ty.shape, ih₀]
  | variants T τs V ihτ _ =>
      simp only [Ty.mapOptLifetimes_variants, Ty.shape, List.map_map]
      exact congrArg _ (List.map_congr_left ihτ)


/-- Opening with no lifetimes leaves a lifetime unchanged. -/
theorem LftVar.openLft_nil (k : Nat) (x : Option LftVar) : x.bind (LftVar.open [] k) = x := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · by_cases hd : d = k
    · simp [LftVar.open, hd]
    · simp [LftVar.open, hd]

/-- Opening with no lifetimes leaves a type unchanged. -/
theorem Ty.openLft_nil (τ : Ty) : ∀ {k : Nat}, τ.open [] k = τ := by
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, ∀ {k : Nat}, τ.open [] k = τ) →
      ∀ {k : Nat}, τs.map (Ty.open [] k) = τs := by
    intro τs ih k
    conv_rhs => rw [← List.map_id τs]
    exact List.map_congr_left (fun τ hτ => ih τ hτ)
  have hC : ∀ (C : List LftVarConstraint) (k : Nat), LftVarConstraint.open [] k C = C := by
    intro C k
    simp [LftVarConstraint.open, LftVar.openLft_nil]
  induction τ using Ty.induct with
  | lit | var | symbolic => intro k; simp only [Ty.open]
  | tuple τs ih => intro k; simp only [Ty.open, hlist τs ih]
  | mutBorrow α p c ihp ihc => intro k; simp only [Ty.open, LftVar.openLft_nil, ihp, ihc]
  | shrBorrow α τ ih => intro k; simp only [Ty.open, LftVar.openLft_nil, ih]
  | mutLoan α τ ih => intro k; simp only [Ty.open, LftVar.openLft_nil, ih]
  | shrLoan α τ ih => intro k; simp only [Ty.open, LftVar.openLft_nil, ih]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Ty.open, LftVar.openLft_nil, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => intro k; simp only [Ty.open, LftVar.openLft_nil, ihp, ihf]
  | box τ ih => intro k; simp only [Ty.open, ih]
  | adt T αs τs ih =>
      intro k
      simp only [Ty.open, hlist τs ih, LftVar.openLft_nil, List.map_id']
  | cons T n τs υs ihτ ihυ => intro k; simp only [Ty.open, hlist τs ihτ, hlist υs ihυ]
  | bot τ ih => intro k; simp only [Ty.open, ih]
  | fnPtr n C τs τ ihs ih => intro k; simp only [Ty.open, hlist τs ihs, ih, hC]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => intro k; simp only [Ty.open, ih₀, ih₁]
  | variants T τs V ihτ ihV =>
      intro k
      simp only [Ty.open_variants, hlist τs ihτ]
      rw [Variants.map_optMap_id fun υs hυs => hlist υs (ihV υs hυs)]


theorem LftVar.openLft_shift_succ {c k : Nat} (hk : k ≤ c) (a : List (Option Lifetime))
    (x : Option LftVar) :
    (x.map (LftVar.shift (c + 1))).bind (LftVar.open a k) =
      (x.bind (LftVar.open a k)).map (LftVar.shift (c + 1)) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · by_cases hcd : c + 1 ≤ d
    · have hd : d ≠ k := by omega
      have hd1 : d + 1 ≠ k := by omega
      simp [LftVar.shift, LftVar.open, hcd, hd, hd1]
    · by_cases hd : d = k
      · subst hd
        rcases ha : a[i]? with _ | e
        · simp [LftVar.shift, LftVar.open, ha, hcd]
        · rcases e with _ | e
          · simp [LftVar.shift, LftVar.open, ha, hcd, LftVar.ofOpt]
          · simp [LftVar.shift, LftVar.open, ha, hcd, LftVar.ofOpt]
      · simp [LftVar.shift, LftVar.open, hcd, hd]

theorem LftVarConstraint.openLft_shift_succ {c k : Nat} (hk : k ≤ c)
    (a : List (Option Lifetime)) (C : List LftVarConstraint) :
    LftVarConstraint.open a k (LftVarConstraint.shift (c + 1) C) =
      LftVarConstraint.shift (c + 1) (LftVarConstraint.open a k C) := by
  simp only [LftVarConstraint.open, LftVarConstraint.shift, List.map_map, Function.comp_def,
    LftVar.openLft_shift_succ hk]

theorem Ty.openLft_shiftLft_succ (a : List (Option Lifetime)) (τ : Ty) :
    ∀ {c k : Nat}, k ≤ c →
      (τ.shiftLft (c + 1)).open a k = (τ.open a k).shiftLft (c + 1) := by
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, ∀ {c k : Nat}, k ≤ c →
      (τ.shiftLft (c + 1)).open a k = (τ.open a k).shiftLft (c + 1)) →
      ∀ {c k : Nat}, k ≤ c → (τs.map (Ty.shiftLft (c + 1))).map (Ty.open a k) =
        (τs.map (Ty.open a k)).map (Ty.shiftLft (c + 1)) := by
    intro τs ih c k hk
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ hk)
  induction τ using Ty.induct with
  | lit | var | symbolic => intro c k _; simp only [Ty.shiftLft, Ty.open]
  | tuple τs ih => intro c k hk; simp only [Ty.shiftLft, Ty.open, hlist τs ih hk]
  | mutBorrow α p q ihp ihq =>
      intro c k hk
      simp only [Ty.shiftLft, Ty.open, LftVar.openLft_shift_succ hk, ihp hk, ihq hk]
  | shrBorrow α τ ih =>
      intro c k hk; simp only [Ty.shiftLft, Ty.open, LftVar.openLft_shift_succ hk, ih hk]
  | mutLoan α τ ih =>
      intro c k hk; simp only [Ty.shiftLft, Ty.open, LftVar.openLft_shift_succ hk, ih hk]
  | shrLoan α τ ih =>
      intro c k hk; simp only [Ty.shiftLft, Ty.open, LftVar.openLft_shift_succ hk, ih hk]
  | resLoan α p q β f ihp ihq ihf =>
      intro c k hk
      simp only [Ty.shiftLft, Ty.open, LftVar.openLft_shift_succ hk, ihp hk, ihq hk,
        ihf hk]
  | resBorrow α p β f ihp ihf =>
      intro c k hk
      simp only [Ty.shiftLft, Ty.open, LftVar.openLft_shift_succ hk, ihp hk, ihf hk]
  | box τ ih => intro c k hk; simp only [Ty.shiftLft, Ty.open, ih hk]
  | adt T αs τs ih =>
      intro c k hk
      simp only [Ty.shiftLft, Ty.open, hlist τs ih hk, List.map_map,
        Function.comp_def, LftVar.openLft_shift_succ hk]
  | cons T n τs υs ihτ ihυ =>
      intro c k hk
      simp only [Ty.shiftLft, Ty.open, hlist τs ihτ hk, hlist υs ihυ hk]
  | bot τ ih => intro c k hk; simp only [Ty.shiftLft, Ty.open, ih hk]
  | fnPtr n C τs τ ihs ih =>
      intro c k hk
      have hk1 : k + 1 ≤ c + 1 := by omega
      simp only [Ty.shiftLft, Ty.open, hlist τs ihs hk1, ih hk1,
        LftVarConstraint.openLft_shift_succ hk1]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro c k hk; simp only [Ty.shiftLft, Ty.open, ih₀ hk, ih₁ hk]
  | variants T τs V ihτ ihV =>
      intro c k hk
      simp only [Ty.shiftLft_variants, Ty.open_variants, hlist τs ihτ hk]
      rw [Variants.map_optMap_comm fun υs hυs => hlist υs (ihV υs hυs) hk]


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
    (x.bind (LftVar.open (βs.map some) k)).map (LftVar.close βs k) = x := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · rfl
  · have hγ : γ ∉ βs := fun h => hx γ h (by simp)
    simp [LftVar.open, LftVar.close, List.idxOf?_eq_none_iff.mpr hγ]
  · by_cases hd : d = k
    · subst hd
      by_cases hi : i < βs.length
      · simp only [Option.bind_some, LftVar.open, ite_true, List.getElem?_map,
          List.getElem?_eq_getElem hi, Option.map_some, LftVar.ofOpt, LftVar.close]
        rw [List.idxOf?_eq_some_iff.mpr ⟨hi, rfl, fun j hj heq => by
          have := (hnd.getElem_inj_iff (hi := by omega) (hj := hi)).mp heq
          omega⟩]
      · simp [LftVar.open, LftVar.close, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    · simp [LftVar.open, LftVar.close, hd]

/-- `LftVar.closeLft_openLft` for constraints. -/
theorem LftVarConstraint.closeLft_openLft (k : Nat) {βs : List Lifetime} (hnd : βs.Nodup)
    (C : List LftVarConstraint) (hC : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C) :
    LftVarConstraint.close βs k (LftVarConstraint.open (βs.map some) k C) = C := by
  simp only [LftVarConstraint.close, LftVarConstraint.open, List.map_map, Function.comp_def]
  conv_rhs => rw [← List.map_id C]
  refine List.map_congr_left fun c hc => ?_
  rw [LftVar.closeLft_openLft k hnd c.shorter (fun β hβ h => hC β hβ
      (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl h⟩)),
    LftVar.closeLft_openLft k hnd c.longer (fun β hβ h => hC β hβ
      (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr h⟩))]
  rfl

/-- Closing at `β⃗` the type opened at `β⃗` gives it back, for pairwise distinct
    `β⃗` not occurring in it. -/
theorem Ty.closeLft_openLft {βs : List Lifetime} (hnd : βs.Nodup) (τ : Ty) :
    ∀ (k : Nat), (∀ β ∈ βs, β ∉ τ.fullLifetimes) →
      (τ.open (βs.map some) k).close βs k = τ := by
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, ∀ (k : Nat), (∀ β ∈ βs, β ∉ τ.fullLifetimes) →
      (τ.open (βs.map some) k).close βs k = τ) →
      ∀ (k : Nat), (∀ β ∈ βs, β ∉ τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅) →
        (τs.map (Ty.open (βs.map some) k)).map (Ty.close βs k) = τs := by
    intro τs ih k h
    simp only [List.map_map]
    conv_rhs => rw [← List.map_id τs]
    exact List.map_congr_left fun τ hτ => ih τ hτ k fun β hβ h' =>
      h β hβ (Tys.mem_foldl_fullLifetimes hτ h')
  have hl := fun (k : Nat) (x : Option LftVar) (hx : ∀ β ∈ βs, β ∉ LftVar.freeLifetimes x) =>
    LftVar.closeLft_openLft k hnd x hx
  induction τ using Ty.induct with
  | lit | var | symbolic => intro k _; simp only [Ty.open, Ty.close]
  | tuple τs ih =>
      intro k h
      simp only [Ty.fullLifetimes] at h
      simp only [Ty.open, Ty.close, hlist τs ih k h]
  | mutBorrow α p c ihp ihc =>
      intro k h
      simp only [Ty.fullLifetimes, Finset.mem_union, not_or] at h
      simp only [Ty.open, Ty.close, hl k α (fun β hβ => (h β hβ).1.1),
        ihp k (fun β hβ => (h β hβ).1.2), ihc k (fun β hβ => (h β hβ).2)]
  | shrBorrow α τ ih =>
      intro k h
      simp only [Ty.fullLifetimes, Finset.mem_union, not_or] at h
      simp only [Ty.open, Ty.close, hl k α (fun β hβ => (h β hβ).1),
        ih k (fun β hβ => (h β hβ).2)]
  | mutLoan α τ ih =>
      intro k h
      simp only [Ty.fullLifetimes, Finset.mem_union, not_or] at h
      simp only [Ty.open, Ty.close, hl k α (fun β hβ => (h β hβ).1),
        ih k (fun β hβ => (h β hβ).2)]
  | shrLoan α τ ih =>
      intro k h
      simp only [Ty.fullLifetimes, Finset.mem_union, not_or] at h
      simp only [Ty.open, Ty.close, hl k α (fun β hβ => (h β hβ).1),
        ih k (fun β hβ => (h β hβ).2)]
  | resLoan α p c β' f ihp ihc ihf =>
      intro k h
      simp only [Ty.fullLifetimes, Finset.mem_union, not_or] at h
      simp only [Ty.open, Ty.close, hl k α (fun β hβ => (h β hβ).1.1.1.1),
        hl k β' (fun β hβ => (h β hβ).1.2), ihp k (fun β hβ => (h β hβ).1.1.1.2),
        ihc k (fun β hβ => (h β hβ).1.1.2), ihf k (fun β hβ => (h β hβ).2)]
  | resBorrow α p β' f ihp ihf =>
      intro k h
      simp only [Ty.fullLifetimes, Finset.mem_union, not_or] at h
      simp only [Ty.open, Ty.close, hl k α (fun β hβ => (h β hβ).1.1.1),
        hl k β' (fun β hβ => (h β hβ).1.2), ihp k (fun β hβ => (h β hβ).1.1.2),
        ihf k (fun β hβ => (h β hβ).2)]
  | box τ ih =>
      intro k h
      simp only [Ty.fullLifetimes] at h
      simp only [Ty.open, Ty.close, ih k h]
  | bot τ ih =>
      intro k h
      simp only [Ty.fullLifetimes] at h
      simp only [Ty.open, Ty.close, ih k h]
  | adt T αs τs ih =>
      intro k h
      simp only [Ty.fullLifetimes, Finset.mem_union, not_or] at h
      simp only [Ty.open, Ty.close, hlist τs ih k (fun β hβ => (h β hβ).2),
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
      simp only [Ty.fullLifetimes, Finset.mem_union, not_or] at h
      simp only [Ty.open, Ty.close, hlist τs ihτ k (fun β hβ => (h β hβ).1),
        hlist υs ihυ k (fun β hβ => (h β hβ).2)]
  | fnPtr n C τs τ ihs ih =>
      intro k h
      simp only [Ty.fullLifetimes, Finset.mem_union, not_or] at h
      simp only [Ty.open, Ty.close,
        LftVarConstraint.closeLft_openLft (k + 1) hnd C (fun β hβ => (h β hβ).1.1),
        hlist τs ihs (k + 1) (fun β hβ => (h β hβ).1.2), ih (k + 1) (fun β hβ => (h β hβ).2)]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k h
      simp only [Ty.fullLifetimes, Finset.mem_union, not_or] at h
      simp only [Ty.open, Ty.close, ih₀ k (fun β hβ => (h β hβ).1),
        ih₁ k (fun β hβ => (h β hβ).2)]
  | variants T τs V ihτ ihV =>
      intro k h
      simp only [Ty.open_variants, Ty.close_variants, hlist τs ihτ k fun β hβ hm =>
        h β hβ (Ty.mem_fullLifetimes_variants.mpr (Or.inl hm))]
      rw [Variants.map_optMap_map, Variants.map_optMap_id fun υs hυs => by
        rw [← List.map_map]
        exact hlist υs (ihV υs hυs) k fun β hβ hm => h β hβ (Ty.mem_fullLifetimes_variants.mpr
          (Or.inr ⟨υs, hυs, by simpa using (Tys.mem_foldl_fullLifetimes_iff.mp hm)⟩))]

/-- `Ty.closeLft_openLft` at the outermost binder. -/
theorem Ty.closeBody_openBody {βs : List Lifetime} (hnd : βs.Nodup) {τ : Ty}
    (h : ∀ β ∈ βs, β ∉ τ.fullLifetimes) : (τ.open (βs.map some)).close βs = τ :=
  Ty.closeLft_openLft hnd τ 0 h

/-- `LftVarConstraint.closeLft_openLft` at the outermost binder. -/
theorem LftVarConstraint.closeBody_openBody {βs : List Lifetime} (hnd : βs.Nodup)
    {C : List LftVarConstraint} (h : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C) :
    LftVarConstraint.close βs 0 (LftVarConstraint.open (βs.map some) 0 C) = C :=
  LftVarConstraint.closeLft_openLft 0 hnd C h


/-- Closing a binder does not change the shape. -/
theorem Ty.shape_closeLft (βs : List Lifetime) (τ : Ty) :
    ∀ k, (τ.close βs k).shape = τ.shape := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ k, (τ.close βs k).shape = τ.shape)
    (motive_2 := fun τs => ∀ k, (τs.map (Ty.close βs k)).map Ty.shape =
      τs.map Ty.shape)
    (motive_3 := fun _ => True) (motive_4 := fun _ => True)
    (t := τ)
  case lit | var | symbolic => intros; simp only [Ty.close]
  case tuple =>
    intro τs ih k
    simp only [Ty.close, Ty.shape, ih]
  case mutBorrow =>
    intro α p q ihp ihq k
    simp only [Ty.close, Ty.shape, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan | box | bot =>
    intros
    rename_i ih k
    simp only [Ty.close, Ty.shape, ih]
  case resBorrow =>
    intro α p β f ihp ihf k
    simp only [Ty.close, Ty.shape, ihp, ihf]
  case resLoan =>
    intro α p q β f _ ihq _ k
    simp only [Ty.close, Ty.shape, ihq]
  case adt =>
    intro T αs τs ih k
    simp only [Ty.close, Ty.shape, ih]
  case cons =>
    intro T n τs υs ih _ k
    simp only [Ty.close, Ty.shape, ih]
  case fnPtr =>
    intro n C τs τ ihs ih k
    simp only [Ty.close, Ty.shape, ihs, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ _ k
    simp only [Ty.close, Ty.shape, ih₀]
  case variants =>
    intro T τs V ih _ k
    simp only [Ty.close_variants, Ty.shape, ih]
  case nil => intro k; rfl
  case cons =>
    intro τ τs ih ihs k
    simp only [List.map_cons, ih, ihs]
  case nil => trivial
  case cons => intros; trivial
  case none => trivial
  case some => intros; trivial

@[simp] theorem Ty.shape_closeBody (βs : List Lifetime) (τ : Ty) :
    (τ.close βs).shape = τ.shape :=
  Ty.shape_closeLft βs τ 0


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
