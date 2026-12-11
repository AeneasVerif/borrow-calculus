/-
  BorrowCheck.BC.Proofs.HR.LCvSubst — local closure outside the layout
  annotations (`Ty.LCv`) is preserved by shifting and by declaration
  substitution; instantiated field types are closed outside the layout
  annotations. Split from `HR/LayoutRename.lean` so that it can be used
  before `BC.Proofs.Transitivity`.
-/
module

public import BorrowCheck.BC.Proofs.HR.LCv
public import BorrowCheck.BC.Proofs.Substitution

@[expose] public section

namespace BorrowCheck.BC

private theorem TypeDecl.LC_substLftVar' {T_d : TypeDecl} {A : List Nat}
    {αs : List (Option LftVar)} {a : Option LftVar}
    (ha : LftVar.ClosedIn A a) (hαs : ∀ α ∈ αs, LftVar.ClosedIn A α) :
    LftVar.ClosedIn A (T_d.substLftVar αs a) := by
  rcases a with _ | ⟨α⟩ | b
  · trivial
  · simp only [TypeDecl.substLftVar]
    rcases TypeDecl.lftArg_eq_none_or_mem (T_d := T_d) (αs := αs) (α := α) with h | h
    · rw [h]; trivial
    · exact hαs _ h
  · exact ha

/-- `Ty.LC_shiftLft` outside the layout annotations. -/
theorem Ty.LCv_shiftLft (τ : Ty) :
    ∀ (A : List Nat) (c m : Nat), τ.LCv A → (τ.shiftLft c).LCv (A.insertIdx c m) := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (A : List Nat) (c m : Nat), τ.LCv A →
      (τ.shiftLft c).LCv (A.insertIdx c m))
    (motive_2 := fun τs => ∀ (A : List Nat) (c m : Nat), Tys.LCv A τs →
      Tys.LCv (A.insertIdx c m) (τs.map (Ty.shiftLft c)))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ (A : List Nat) (c m : Nat), Tys.LCv A υs →
      Tys.LCv (A.insertIdx c m) (υs.map (Ty.shiftLft c)))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ (A : List Nat) (c m : Nat), Tys.LCv A υs →
      Tys.LCv (A.insertIdx c m) (υs.map (Ty.shiftLft c)))
    (t := τ)
  case lit | var | symbolic | bot => intros; simp only [Ty.shiftLft, Ty.LCv]
  case tuple =>
    intro τs ih A c m h
    simp only [Ty.shiftLft, Ty.LCv] at h ⊢
    exact ih A c m h
  case mutBorrow =>
    intro α p q ihp ihq A c m h
    simp only [Ty.shiftLft, Ty.LCv] at h ⊢
    exact ⟨LftVar.LC_map_shift h.1, ihp A c m h.2.1, ihq A c m h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A c m h
    simp only [Ty.shiftLft, Ty.LCv] at h ⊢
    exact ⟨LftVar.LC_map_shift h.1, ih A c m h.2⟩
  case box =>
    intro τ ih A c m h
    simp only [Ty.shiftLft, Ty.LCv] at h ⊢
    exact ih A c m h
  case resBorrow =>
    intro α p β f ihp ihf A c m h
    simp only [Ty.shiftLft, Ty.LCv] at h ⊢
    exact ⟨LftVar.LC_map_shift h.1, ihp A c m h.2.1, LftVar.LC_map_shift h.2.2.1,
      ihf A c m h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A c m h
    simp only [Ty.shiftLft, Ty.LCv] at h ⊢
    exact ⟨LftVar.LC_map_shift h.1, ihp A c m h.2.1, ihq A c m h.2.2.1,
      LftVar.LC_map_shift h.2.2.2.1, ihf A c m h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A c m h
    simp only [Ty.shiftLft, Ty.LCv, List.mem_map] at h ⊢
    refine ⟨?_, ih A c m h.2⟩
    rintro _ ⟨a, ha, rfl⟩
    exact LftVar.LC_map_shift (h.1 a ha)
  case cons =>
    intro T n τs υs _ ihυ A c m h
    simp only [Ty.shiftLft, Ty.LCv] at h ⊢
    exact ihυ A c m h
  case fnPtr =>
    intro n C τs τ ihs ih A c m h
    simp only [Ty.shiftLft, Ty.LCv, LftVarConstraint.shift, List.mem_map] at h ⊢
    refine ⟨?_, ihs (n :: A) (c + 1) m h.2.1, ih (n :: A) (c + 1) m h.2.2⟩
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨LftVar.LC_map_shift (A := n :: A) (h.1 γ hγ).1,
      LftVar.LC_map_shift (A := n :: A) (h.1 γ hγ).2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A c m h
    simp only [Ty.shiftLft, Ty.LCv] at h ⊢
    exact ⟨ih₀ A c m h.1, ih₁ A c m h.2⟩
  case variants =>
    intro T τs V _ ihV A c m h
    rw [Ty.shiftLft_variants]
    simp only [Ty.LCv, Variants.LCv_iff] at h ⊢
    intro υs' hυs' υ' hυ'
    obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
    obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
    exact Tys.LCv_iff.mp (ihV υs h₀ A c m (Tys.LCv_iff.mpr (h υs h₀))) _ (List.mem_map_of_mem hυ)
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A c m h
    exact ⟨ih A c m h.1, ihs A c m h.2⟩
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- `Ty.LCv_substDecl` with lifetime arguments closed under the binders `A`. -/
private theorem Ty.LCv_substDecl_gen {T_d : TypeDecl} (τ : Ty) :
    ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Ty),
      τ.LCv A → (∀ α ∈ αs, LftVar.ClosedIn A α) → Tys.LCv A τs →
        (τ.substDecl T_d αs τs).LCv A := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Ty),
      τ.LCv A → (∀ α ∈ αs, LftVar.ClosedIn A α) → Tys.LCv A τs →
        (τ.substDecl T_d αs τs).LCv A)
    (motive_2 := fun vs => ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Ty),
      Tys.LCv A vs → (∀ α ∈ αs, LftVar.ClosedIn A α) → Tys.LCv A τs →
        Tys.LCv A (vs.map (Ty.substDecl T_d αs τs)))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ (A : List Nat) (αs : List (Option LftVar))
                            (τs : List Ty),
      Tys.LCv A υs → (∀ α ∈ αs, LftVar.ClosedIn A α) → Tys.LCv A τs →
        Tys.LCv A (υs.map (Ty.substDecl T_d αs τs)))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ (A : List Nat) (αs : List (Option LftVar))
                              (τs : List Ty),
      Tys.LCv A υs → (∀ α ∈ αs, LftVar.ClosedIn A α) → Tys.LCv A τs →
        Tys.LCv A (υs.map (Ty.substDecl T_d αs τs)))
    (t := τ)
  case lit | symbolic => intros; simp only [Ty.substDecl, Ty.LCv]
  case var =>
    intro a A αs τs _ _ hτs
    simp only [Ty.substDecl, TypeDecl.tyArg]
    split
    · rename_i j _
      cases hj : τs[j]? with
      | none => simp only [Option.getD_none, Ty.LCv]
      | some τ' =>
          simpa only [Option.getD_some] using
            Tys.LCv_iff.mp hτs τ' (List.mem_of_getElem? hj)
    · trivial
  case tuple =>
    intro vs ih A αs τs h hα hτ
    simp only [Ty.LCv] at h
    simp only [Ty.substDecl, Ty.LCv]
    exact ih A αs τs h hα hτ
  case mutBorrow =>
    intro α p q ihp ihq A αs τs h hα hτ
    simp only [Ty.LCv] at h
    simp only [Ty.substDecl, Ty.LCv]
    exact ⟨TypeDecl.LC_substLftVar' h.1 hα, ihp A αs τs h.2.1 hα hτ,
      ihq A αs τs h.2.2 hα hτ⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A αs τs h hα hτ
    simp only [Ty.LCv] at h
    simp only [Ty.substDecl, Ty.LCv]
    exact ⟨TypeDecl.LC_substLftVar' h.1 hα, ih A αs τs h.2 hα hτ⟩
  case box =>
    intro τ ih A αs τs h hα hτ
    simp only [Ty.LCv] at h
    simp only [Ty.substDecl, Ty.LCv]
    exact ih A αs τs h hα hτ
  case bot => intros; simp only [Ty.substDecl, Ty.LCv]
  case resBorrow =>
    intro α p β f ihp ihf A αs τs h hα hτ
    simp only [Ty.LCv] at h
    simp only [Ty.substDecl, Ty.LCv]
    exact ⟨TypeDecl.LC_substLftVar' h.1 hα, ihp A αs τs h.2.1 hα hτ,
      TypeDecl.LC_substLftVar' h.2.2.1 hα, ihf A αs τs h.2.2.2 hα hτ⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A αs τs h hα hτ
    simp only [Ty.LCv] at h
    simp only [Ty.substDecl, Ty.LCv]
    exact ⟨TypeDecl.LC_substLftVar' h.1 hα, ihp A αs τs h.2.1 hα hτ,
      ihq A αs τs h.2.2.1 hα hτ, TypeDecl.LC_substLftVar' h.2.2.2.1 hα,
      ihf A αs τs h.2.2.2.2 hα hτ⟩
  case adt =>
    intro T βs vs ih A αs τs h hα hτ
    simp only [Ty.LCv] at h
    simp only [Ty.substDecl, Ty.LCv, List.mem_map]
    refine ⟨?_, ih A αs τs h.2 hα hτ⟩
    rintro _ ⟨b, hb, rfl⟩
    exact TypeDecl.LC_substLftVar' (h.1 b hb) hα
  case cons =>
    intro T n vs υs _ ihυ A αs τs h hα hτ
    simp only [Ty.LCv] at h
    simp only [Ty.substDecl, Ty.LCv]
    exact ihυ A αs τs h hα hτ
  case fnPtr =>
    intro n C vs τ ihs ih A αs τs h hα hτ
    simp only [Ty.LCv] at h
    have hα' : ∀ α ∈ αs.map (·.map (LftVar.shift 0)), LftVar.ClosedIn (n :: A) α := by
      simp only [List.mem_map]
      rintro _ ⟨a, ha, rfl⟩
      exact LftVar.LC_map_shift (c := 0) (m := n) (hα a ha)
    have hτ' : Tys.LCv (n :: A) (τs.map (Ty.shiftLft 0)) := by
      rw [Tys.LCv_iff] at hτ ⊢
      simp only [List.mem_map]
      rintro _ ⟨v, hv, rfl⟩
      exact Ty.LCv_shiftLft v A 0 n (hτ v hv)
    simp only [Ty.substDecl, Ty.LCv, TypeDecl.substConstraints, List.mem_map]
    refine ⟨?_, ihs (n :: A) _ _ h.2.1 hα' hτ', ih (n :: A) _ _ h.2.2 hα' hτ'⟩
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨TypeDecl.LC_substLftVar' (h.1 γ hγ).1 hα', TypeDecl.LC_substLftVar' (h.1 γ hγ).2 hα'⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A αs τs h hα hτ
    simp only [Ty.LCv] at h
    simp only [Ty.substDecl, Ty.LCv]
    exact ⟨ih₀ A αs τs h.1 hα hτ, ih₁ A αs τs h.2 hα hτ⟩
  case variants =>
    intro T vs V _ ihV A αs τs h hα hτ
    rw [Ty.substDecl_variants]
    simp only [Ty.LCv, Variants.LCv_iff] at h ⊢
    intro υs' hυs' υ' hυ'
    obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
    obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
    exact Tys.LCv_iff.mp (ihV υs h₀ A αs τs (Tys.LCv_iff.mpr (h υs h₀)) hα hτ) _
      (List.mem_map_of_mem hυ)
  case nil => intros; trivial
  case cons =>
    intro v vs ih ihs A αs τs h hα hτ
    simp only [Tys.LCv] at h
    simp only [List.map_cons]
    exact ⟨ih A αs τs h.1 hα hτ, ihs A αs τs h.2 hα hτ⟩
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- Instantiating a declared type closed outside the layout annotations with
    arguments closed outside the layout annotations gives a type closed outside
    the layout annotations. -/
theorem Ty.LCv_substDecl {T_d : TypeDecl} (τ : Ty) :
    ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Ty),
      τ.LCv A → (∀ α ∈ αs, LftVar.Closed α) → Tys.LCv A τs →
        (τ.substDecl T_d αs τs).LCv A := by
  intro A αs τs hτ hα hτs
  refine Ty.LCv_substDecl_gen τ A αs τs hτ (fun α hα' => ?_) hτs
  have hc := hα α hα'
  rcases α with _ | ⟨γ⟩ | ⟨d, i⟩
  · trivial
  · trivial
  · simp [LftVar.Closed, LftVar.ClosedIn] at hc

/-- The field types of a declared constructor, instantiated with closed
    lifetime arguments and type arguments closed outside the layout
    annotations, are closed outside the layout annotations. -/
theorem TypeDecl.fieldTypes_LCv {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} {n : Nat} {αs : List (Option Lifetime)} {τs : List Ty}
    (hd : D.HasTypeDecl T T_d) (hτ : Tys.LCv [] τs) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length), (T_d.fieldTypes n αs τs)[k].LCv [] := by
  intro k hk
  have hk' : k < (T_d.ctor n).types.length := by
    simpa [TypeDecl.fieldTypes_eq_substDecl] using hk
  have hmem : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hk' ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hk'; simp at hk'
    | some C => simpa using List.mem_of_getElem? hn
  have hfield := (hD.typeDecl hd).2.1.types hmem k hk'
  simp only [TypeDecl.fieldTypes_eq_substDecl, List.getElem_map]
  exact Ty.LCv_substDecl_gen _ [] (αs.map LftVar.ofOpt) τs
    (Ty.ClosedIn.toLCv hfield.closed) (fun α hα => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα
      exact LftVar.closedIn_ofOpt [] a) hτ

end BorrowCheck.BC

end
