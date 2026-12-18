module

public import BorrowCheck.BC.WellFormed
public import BorrowCheck.BC.Proofs.Shapes
public import BorrowCheck.BC.Proofs.SubstDeclSyntax

@[expose] public section

/-! Declared types as the translation sees them: the field types of the constructors of an instance, and a
    rank that makes unfolding terminate. BC's declarations, when stratified, are one instance. -/

namespace BorrowCheck.BC

mutual
/-- The depth of a type: an instance `T⟨αs, τs⟩` weighs `rank T + 1` above its type arguments; every other
    former takes the maximum of its components. -/
def Ty.depthWith (rank : String → Nat) : Ty → Nat
  | .lit _ | .var _ | .symbolic _ _ => 0
  | .mutBorrow _ p c => max (p.depthWith rank) (c.depthWith rank)
  | .mutLoan _ τ | .shrBorrow _ τ | .shrLoan _ τ | .box τ | .bot τ => τ.depthWith rank
  | .resBorrow _ p _ f => max (p.depthWith rank) (f.depthWith rank)
  | .resLoan _ p c _ f => max (max (p.depthWith rank) (c.depthWith rank)) (f.depthWith rank)
  | .tuple τs => Ty.depthsWith rank τs
  | .adt T _ τs => rank T + 1 + Ty.depthsWith rank τs
  | .cons _ _ τs υs => max (Ty.depthsWith rank τs) (Ty.depthsWith rank υs)
  | .fnPtr _ _ τs τ => max (Ty.depthsWith rank τs) (τ.depthWith rank)
  | .ifThenElse _ τ₀ τ₁ => max (τ₀.depthWith rank) (τ₁.depthWith rank)
  | .variants _ τs V => max (Ty.depthsWith rank τs) (Ty.variantsDepthWith rank V)

/-- The maximum of the depths of a list of types. -/
def Ty.depthsWith (rank : String → Nat) : List Ty → Nat
  | [] => 0
  | τ :: τs => max (τ.depthWith rank) (Ty.depthsWith rank τs)

/-- The maximum of the depths of the field types in a set of variants. -/
def Ty.variantsDepthWith (rank : String → Nat) : List (Option (List Ty)) → Nat
  | [] => 0
  | none :: V => Ty.variantsDepthWith rank V
  | some υs :: V => max (Ty.depthsWith rank υs) (Ty.variantsDepthWith rank V)
end

end BorrowCheck.BC

namespace BorrowCheck.BL

open BorrowCheck.BC

/-- Declared types as the translation sees them: the field types of every constructor of an instance, and
    a rank that makes unfolding terminate. An open interface: BC's declarations are one instance. -/
class Adts where
  /-- The field types of the constructors of `T⟨αs, τs⟩`, in order; `none` if `T` is not declared. -/
  ctors : String → List (Option LftVar) → List Ty → Option (List (List Ty))
  rank : String → Nat
  /-- The declarations themselves, read by the nominal unfolding (recursive ones included). -/
  decl : String → Option TypeDecl := fun _ => none
  /-- The declaration context: the servers of function-pointer types are read off its functions. -/
  decls : DeclCtx := ⟨[], []⟩

end BorrowCheck.BL

namespace BorrowCheck.BC

mutual
theorem Ty.shape_subst_congr : ∀ (τ : Ty) (σ σ' : Subst), (∀ a, (σ.tyVars a).shape = (σ'.tyVars a).shape) →
    (τ.subst σ).shape = (τ.subst σ').shape
  | .lit _, _, _, _ | .symbolic _ _, _, _, _ => by simp [Ty.subst, Ty.shape]
  | .var a, _, _, h => by simpa [Ty.subst] using h a
  | .mutBorrow _ p c, σ, σ', h => by
    simp [Ty.subst, Ty.shape, Ty.shape_subst_congr p σ σ' h, Ty.shape_subst_congr c σ σ' h]
  | .mutLoan _ τ, σ, σ', h | .shrBorrow _ τ, σ, σ', h | .shrLoan _ τ, σ, σ', h | .box τ, σ, σ', h
  | .bot τ, σ, σ', h => by simp [Ty.subst, Ty.shape, Ty.shape_subst_congr τ σ σ' h]
  | .resBorrow _ p _ f, σ, σ', h => by
    simp [Ty.subst, Ty.shape, Ty.shape_subst_congr p σ σ' h, Ty.shape_subst_congr f σ σ' h]
  | .resLoan _ _ c _ _, σ, σ', h => by simp [Ty.subst, Ty.shape, Ty.shape_subst_congr c σ σ' h]
  | .tuple τs, σ, σ', h => by simp [Ty.subst, Ty.shape, Ty.shapes_subst_congr τs σ σ' h]
  | .adt _ _ τs, σ, σ', h => by simp [Ty.subst, Ty.shape, Ty.shapes_subst_congr τs σ σ' h]
  | .cons _ _ τs _, σ, σ', h => by simp [Ty.subst, Ty.shape, Ty.shapes_subst_congr τs σ σ' h]
  | .fnPtr _ _ τs τ, σ, σ', h => by
    have h' : ∀ a, (σ.shift.tyVars a).shape = (σ'.shift.tyVars a).shape := fun a => by
      simpa [Subst.shift, Ty.shape_shiftLft] using h a
    simp [Ty.subst, Ty.shape, Ty.shapes_subst_congr τs _ _ h', Ty.shape_subst_congr τ _ _ h']
  | .ifThenElse _ τ₀ _, σ, σ', h => by simp [Ty.subst, Ty.shape, Ty.shape_subst_congr τ₀ σ σ' h]
  | .variants _ τs _, σ, σ', h => by simp [Ty.subst, Ty.shape, Ty.shapes_subst_congr τs σ σ' h]

theorem Ty.shapes_subst_congr : ∀ (τs : List Ty) (σ σ' : Subst), (∀ a, (σ.tyVars a).shape = (σ'.tyVars a).shape) →
    (τs.map (Ty.subst σ)).map Ty.shape = (τs.map (Ty.subst σ')).map Ty.shape
  | [], _, _, _ => rfl
  | τ :: τs, σ, σ', h => by
    simp only [List.map_cons, Ty.shape_subst_congr τ σ σ' h, Ty.shapes_subst_congr τs σ σ' h]
end

theorem LftVar.subst_comp {σ₁ σ₂ σ₃ : Subst} (hl : ∀ α, (σ₁.lftVars α).bind σ₂.lftVars = σ₃.lftVars α)
    (x : Option LftVar) : LftVar.subst σ₂ (LftVar.subst σ₁ x) = LftVar.subst σ₃ x := by
  rcases x with _ | ⟨α⟩ | b
  · rfl
  · have h := hl α
    simp only [LftVar.subst, LftVar.ofOpt]
    cases e : σ₁.lftVars α with
    | none => rw [e] at h; simp only [Option.bind_none] at h; rw [← h]; rfl
    | some β => rw [e] at h; simp only [Option.bind_some] at h; simp [h]
  · rfl

theorem Ty.subst_comp (τ : Ty) : ∀ (σ₁ σ₂ σ₃ : Subst), (∀ α, (σ₁.lftVars α).bind σ₂.lftVars = σ₃.lftVars α) →
    (∀ a, (σ₁.tyVars a).subst σ₂ = σ₃.tyVars a) → (τ.subst σ₁).subst σ₂ = τ.subst σ₃ := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (σ₁ σ₂ σ₃ : Subst), (∀ α, (σ₁.lftVars α).bind σ₂.lftVars = σ₃.lftVars α) →
      (∀ a, (σ₁.tyVars a).subst σ₂ = σ₃.tyVars a) → (τ.subst σ₁).subst σ₂ = τ.subst σ₃)
    (motive_2 := fun τs => ∀ (σ₁ σ₂ σ₃ : Subst), (∀ α, (σ₁.lftVars α).bind σ₂.lftVars = σ₃.lftVars α) →
      (∀ a, (σ₁.tyVars a).subst σ₂ = σ₃.tyVars a) → (τs.map (Ty.subst σ₁)).map (Ty.subst σ₂) = τs.map (Ty.subst σ₃))
    (motive_3 := fun V => ∀ (σ₁ σ₂ σ₃ : Subst), (∀ α, (σ₁.lftVars α).bind σ₂.lftVars = σ₃.lftVars α) →
      (∀ a, (σ₁.tyVars a).subst σ₂ = σ₃.tyVars a) →
      (V.map (Option.map (List.map (Ty.subst σ₁)))).map (Option.map (List.map (Ty.subst σ₂))) =
        V.map (Option.map (List.map (Ty.subst σ₃))))
    (motive_4 := fun υs? => ∀ (σ₁ σ₂ σ₃ : Subst), (∀ α, (σ₁.lftVars α).bind σ₂.lftVars = σ₃.lftVars α) →
      (∀ a, (σ₁.tyVars a).subst σ₂ = σ₃.tyVars a) →
      (υs?.map (List.map (Ty.subst σ₁))).map (List.map (Ty.subst σ₂)) =
        υs?.map (List.map (Ty.subst σ₃)))
    (t := τ)
  case lit | symbolic => intros; simp only [Ty.subst]
  case var => intro a σ₁ σ₂ σ₃ _ ht; simp only [Ty.subst, ht]
  case tuple => intro τs ih σ₁ σ₂ σ₃ hl ht; simp only [Ty.subst, ih σ₁ σ₂ σ₃ hl ht]
  case mutBorrow =>
    intro α p q ihp ihq σ₁ σ₂ σ₃ hl ht
    simp only [Ty.subst, ihp σ₁ σ₂ σ₃ hl ht, ihq σ₁ σ₂ σ₃ hl ht, LftVar.subst_comp hl]
  case shrBorrow | mutLoan | shrLoan =>
    intro α p ih σ₁ σ₂ σ₃ hl ht
    simp only [Ty.subst, ih σ₁ σ₂ σ₃ hl ht, LftVar.subst_comp hl]
  case box | bot => intro p ih σ₁ σ₂ σ₃ hl ht; simp only [Ty.subst, ih σ₁ σ₂ σ₃ hl ht]
  case resBorrow =>
    intro α p β f ihp ihf σ₁ σ₂ σ₃ hl ht
    simp only [Ty.subst, ihp σ₁ σ₂ σ₃ hl ht, ihf σ₁ σ₂ σ₃ hl ht, LftVar.subst_comp hl]
  case resLoan =>
    intro α p q β f ihp ihq ihf σ₁ σ₂ σ₃ hl ht
    simp only [Ty.subst, ihp σ₁ σ₂ σ₃ hl ht, ihq σ₁ σ₂ σ₃ hl ht, ihf σ₁ σ₂ σ₃ hl ht, LftVar.subst_comp hl]
  case adt =>
    intro T αs τs ih σ₁ σ₂ σ₃ hl ht
    simp only [Ty.subst, ih σ₁ σ₂ σ₃ hl ht, List.map_map, Function.comp_def, LftVar.subst_comp hl]
  case cons =>
    intro T n τs υs ih ihυ σ₁ σ₂ σ₃ hl ht
    simp only [Ty.subst, ih σ₁ σ₂ σ₃ hl ht, ihυ σ₁ σ₂ σ₃ hl ht]
  case fnPtr =>
    intro n C τs τ ihs ih σ₁ σ₂ σ₃ hl ht
    have ht' : ∀ a, (σ₁.shift.tyVars a).subst σ₂.shift = σ₃.shift.tyVars a := fun a => by
      show ((σ₁.tyVars a).shiftLft 0).subst σ₂.shift = (σ₃.tyVars a).shiftLft 0
      rw [Ty.shiftLft_subst (σ₁.tyVars a) 0 σ₂ σ₂.shift rfl (fun _ => rfl), ht]
    simp only [Ty.subst, ihs σ₁.shift σ₂.shift σ₃.shift hl ht', ih σ₁.shift σ₂.shift σ₃.shift hl ht',
      List.map_map, Function.comp_def, LftVar.subst_comp hl]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ σ₁ σ₂ σ₃ hl ht
    simp only [Ty.subst, ih₀ σ₁ σ₂ σ₃ hl ht, ih₁ σ₁ σ₂ σ₃ hl ht]
  case variants =>
    intro T τs V ihτ ihV σ₁ σ₂ σ₃ hl ht
    rw [Ty.subst_variants, Ty.subst_variants, Ty.subst_variants, ihτ σ₁ σ₂ σ₃ hl ht, ihV σ₁ σ₂ σ₃ hl ht]
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs σ₁ σ₂ σ₃ hl ht
    simp only [List.map_cons, ih σ₁ σ₂ σ₃ hl ht, ihs σ₁ σ₂ σ₃ hl ht]
  case nil => intros; rfl
  case cons =>
    intro υs? V ih ihV σ₁ σ₂ σ₃ hl ht
    simp only [List.map_cons, ih σ₁ σ₂ σ₃ hl ht, ihV σ₁ σ₂ σ₃ hl ht]
  case none => intros; rfl
  case some =>
    intro υs ih σ₁ σ₂ σ₃ hl ht
    simp only [Option.map_some, ih σ₁ σ₂ σ₃ hl ht]

theorem LftVar.toFree?_subst (σ : Subst) (a : Option LftVar) :
    (LftVar.toFree? a).bind σ.lftVars = LftVar.toFree? (LftVar.subst σ a) := by
  rcases a with _ | ⟨α⟩ | b
  · rfl
  · simp only [LftVar.subst, LftVar.toFree?, Option.bind_some]
    cases σ.lftVars α <;> rfl
  · rfl

/-! ### Facts about the instance -/

/-- The shapes of the instantiated fields depend only on the shapes of the type arguments, not on the lifetime
    arguments: they are those of PL's layout instantiation `substParams emptyLftArgs τs`. -/
theorem TypeDecl.fieldTypes_shape_congr (T_d : TypeDecl) (n : Nat) {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (h : τs.map Ty.shape = τs'.map Ty.shape) :
    (T_d.fieldTypes n αs τs).map Ty.shape = (T_d.fieldTypes n αs' τs').map Ty.shape := by
  simp only [TypeDecl.fieldTypes, List.map_map]
  refine List.map_congr_left fun f _ => Ty.shape_subst_congr f _ _ fun a => ?_
  simp only [TypeDecl.substParams, Subst.ofParams]
  split
  · rename_i j _
    have hl : τs.length = τs'.length := by simpa using congrArg List.length h
    have hj : ∀ (i : Nat) (hi : i < τs.length), τs[i].shape = τs'[i].shape := fun i hi => by
      have := congrArg (·[i]?) h
      simpa [List.getElem?_map, hi, hl ▸ hi] using this
    by_cases hi : j < τs.length
    · simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi), hj j hi]
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt hi), List.getElem?_eq_none (hl ▸ Nat.le_of_not_lt hi)]
  · rfl

/-! ### A computed rank -/

end BorrowCheck.BC

namespace BorrowCheck.BL

open BorrowCheck.BC

set_option linter.concreteInstances false in
/-- The depth of a type under the declared ranks. -/
abbrev _root_.BorrowCheck.BC.Ty.depth [Adts] : Ty → Nat := Ty.depthWith Adts.rank

/-- No declared type: the instance for programs without type declarations. -/
instance (priority := low) Adts.empty : Adts where
  ctors _ _ _ := Option.none
  rank _ := 0

/-- Any declarations, recursive ones included: only the nominal unfolding reads them; no instantiated
    constructors. -/
@[instance_reducible]
def Adts.ofDeclsNom (D : DeclCtx) : Adts where
  ctors _ _ _ := Option.none
  rank _ := 0
  decl T := D.types.find? (·.name = T)
  decls := D

end BorrowCheck.BL
