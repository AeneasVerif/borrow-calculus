module

public import BorrowCheck.BL.Spec.FromBC

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The interpretation `ι` of BC's types: lifetimes by atoms, type variables by shares, symbols by literals.
    `shareIn ι` is `shareOf` read through `ι`; on the core it is `(shareOf τ).map ι.lft`. -/

namespace BorrowCheck.BL

open BorrowCheck.BC (Shape)
open BorrowCheck.BC FromBC

variable [Adts]

/-- The semantic type arguments: a share per type variable, with the shape of its instance. -/
structure TyArgs (A : Type) where
  shp : String → Shape
  ty : String → Share A BCLeaf Shape
  ty_layout : ∀ a, (ty a).layout = Layout.ofShape (shp a)
  ty_over : ∀ a, (ty a).Over fun _ => True
  /-- The code of a variable instantiated at a BC type: its skeleton and its slot atoms (`none`: opaque). -/
  code : String → Option (Ty × List A) := fun _ => none
  /-- A code's atoms fill its skeleton's slots. -/
  code_len : ∀ a sk as, code a = some (sk, as) → as.length = sk.slots.length := by intros; simp_all

/-- The code skeleton of a variable: itself when it has no code. -/
def TyArgs.codeSk {A : Type} (t : TyArgs A) (a : String) : Ty := ((t.code a).map Prod.fst).getD (.var a)

/-- The code atoms of a variable: none when it has no code. -/
def TyArgs.codeAtoms {A : Type} (t : TyArgs A) (a : String) : List A := ((t.code a).map Prod.snd).getD []

theorem TyArgs.codeAtoms_length {A : Type} (t : TyArgs A) (a : String) :
    (t.codeAtoms a).length = (t.codeSk a).slots.length := by
  unfold TyArgs.codeAtoms TyArgs.codeSk
  cases h : t.code a with
  | none => simp [Ty.slots]
  | some p => simpa using t.code_len a p.1 p.2 h

/-- `ι`: lifetimes by atoms, type variables by shares, symbols by literals keyed by base sort. -/
structure Interp (A : Type) where
  lft : Option Lifetime → A
  args : TyArgs A
  sym : SymbolicId → Literal.Ty → Literal.Val

namespace Interp

variable {A : Type}

def shapeOf (ι : Interp A) (τ : Ty) : Shape := shapeSubst ι.args.shp τ.shape

def layoutOf (ι : Interp A) (τ : Ty) : Layout Shape := .ofShape (ι.shapeOf τ)

def setSym (ι : Interp A) (s : SymbolicId) (k : Literal.Ty) (c : Literal.Val) : Interp A :=
  { ι with sym := fun s' k' => if s' = s ∧ k' = k then c else ι.sym s' k' }

/-- The top level: no type argument, no symbol. -/
def ofLft (ρ : Option Lifetime → A) : Interp A where
  lft := ρ
  args := ⟨.var, fun a => .none (.base (.var a)), fun _ => by simp [Layout.ofShape], fun _ => .none _, fun _ => none, fun _ _ _ h => by simp at h⟩
  sym _ _ := default

end Interp

section AbsurdOfSem
variable {W A K B : Type} [Worlds W A] [Leaf K B] [LeafLe W K]

mutual
theorem Share.not_gap_absurdOf (d : A → Bool) : ∀ L : Layout B, ¬ (Share.absurdOf L : Share A K B).Gap d
  | .base _ => fun h => by
    simp only [Share.absurdOf] at h
    cases h with | variant ha _ _ => simp at ha
  | .ptr _ L => fun h => by simp only [Share.absurdOf] at h; cases h
  | .tuple Ls => fun h => by
    simp only [Share.absurdOf] at h
    cases h with | tuple hσ hg => exact Share.not_gap_absurdOfs d Ls _ hσ hg

theorem Share.not_gap_absurdOfs (d : A → Bool) : ∀ Ls : List (Layout B), ∀ σ ∈ (Share.absurdOfs Ls : List (Share A K B)), ¬ σ.Gap d
  | [] => by simp [Share.absurdOfs]
  | L :: Ls => by
    simp only [Share.absurdOfs, List.mem_cons, forall_eq_or_imp]
    exact ⟨Share.not_gap_absurdOf d L, Share.not_gap_absurdOfs d Ls⟩
end

mutual
theorem Share.not_mem_dues_absurdOf (d : A → Bool) {o : Share A K B × Share A K B} :
    ∀ L : Layout B, o ∉ (Share.absurdOf L : Share A K B).dues d
  | .base _ => by simp [Share.absurdOf]
  | .ptr _ L => by simp only [Share.absurdOf, Share.mem_dues_ptr]; exact Share.not_mem_dues_absurdOf d L
  | .tuple Ls => by
    simp only [Share.absurdOf, Share.mem_dues_tuple, not_exists, not_and]
    exact fun σ hσ => Share.not_mem_dues_absurdOfs d Ls σ hσ

theorem Share.not_mem_dues_absurdOfs (d : A → Bool) {o : Share A K B × Share A K B} :
    ∀ Ls : List (Layout B), ∀ σ ∈ (Share.absurdOfs Ls : List (Share A K B)), o ∉ σ.dues d
  | [] => by simp [Share.absurdOfs]
  | L :: Ls => by
    simp only [Share.absurdOfs, List.mem_cons, forall_eq_or_imp]
    exact ⟨Share.not_mem_dues_absurdOf d L, Share.not_mem_dues_absurdOfs d Ls⟩
end

@[simp] theorem Share.settles_absurdOf {v : W} (L : Layout B) : (Share.absurdOf L : Share A K B).Settles v :=
  fun _ ho => absurd ho (Share.not_mem_dues_absurdOf _ L)

@[simp] theorem Share.droppable_absurdOf {w : W} (L : Layout B) : (Share.absurdOf L : Share A K B).Droppable w :=
  Share.droppable_iff.2 fun _ _ => ⟨Share.settles_absurdOf L, Share.not_gap_absurdOf _ L⟩

end AbsurdOfSem

variable {A : Type}

/-- The share of a type read through `ι`; a declared type is the nominal node of its code. -/
def shareIn (ι : Interp A) : Ty → Share A BCLeaf Shape := shareR ι.lft ι.args.shp ι.args.codeSk ι.args.codeAtoms ι.args.ty ι.sym

/-! ### Equations -/

section Unfold
variable {ι : Interp A}

variable {τ τ_p τ_c τ₀ τ₁ : Ty} {τs : List Ty} {l : Literal.Ty}

@[simp] theorem shareIn_lit : shareIn ι (.lit l) = .val (.lit l) := rfl
@[simp] theorem shareIn_var {a : String} : shareIn ι (.var a) = ι.args.ty a := rfl
@[simp] theorem shareIn_symbolic {s : SymbolicId} : shareIn ι (.symbolic s l) = symLeaf (ι.sym s l.shape) l := rfl
theorem shareIn_ifThenElse {s : SymbolicId} :
    shareIn ι (.ifThenElse s τ₀ τ₁) = if τ₀.shape = τ₁.shape then
      (if ι.sym s .bool = .bool true then shareIn ι τ₀ else shareIn ι τ₁) else .empty (ι.layoutOf τ₀) := by
  simp only [shareIn, shareR]; rfl
@[simp] theorem shareIn_tuple : shareIn ι (.tuple τs) = .tuple (τs.map (shareIn ι)) := by
  simp only [shareIn, shareR, shareRs_eq]
@[simp] theorem shareIn_box : shareIn ι (.box τ) = .ptr (.box (ι.shapeOf τ)) (shareIn ι τ) := rfl
@[simp] theorem shareIn_mutLoan {γ : Option LftVar} :
    shareIn ι (.mutLoan γ τ) = .life .none (ι.lft (LftVar.toFree? γ)) (shareIn ι τ) := rfl
@[simp] theorem shareIn_mutBorrow {γ : Option LftVar} :
    shareIn ι (.mutBorrow γ τ_p τ_c) = .ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c))
      (.life (.edit (shareIn ι τ_c) (shareIn ι τ_p)) (ι.lft (LftVar.toFree? γ)) (.none (ι.layoutOf τ_c))) := rfl
@[simp] theorem shareIn_bot : shareIn ι (.bot τ) = .empty (ι.layoutOf τ) := rfl
@[simp] theorem shareIn_cons {T : String} {n : Nat} {υs : List Ty} :
    shareIn ι (.cons T n τs υs) = .con (.adt T (τs.map ι.shapeOf)) n (υs.map (shareIn ι)) := by
  simp only [shareIn, shareR, shareRs_eq]; rfl
@[simp] theorem shareIn_variants {T : String} {V : List (Option (List Ty))} :
    shareIn ι (.variants T τs V) =
      .variant (.adt T (τs.map ι.shapeOf))
        (shareVariants ι.lft ι.args.shp ι.args.codeSk ι.args.codeAtoms ι.args.ty ι.sym 0 V) := rfl
theorem shareIn_variants_singleton {T : String} {V : List (Option (List Ty))} {n : Nat} {υs : List Ty}
    (h : Variants.lookup V n = some υs) (hnone : ∀ n', n' ≠ n → Variants.lookup V n' = none) :
    shareIn ι (.variants T τs V) = shareIn ι (.cons T n τs υs) := by
  rw [shareIn_variants, shareIn_cons, Share.con, shareVariants_singleton h hnone]
  rfl
theorem shareIn_variants_empty {T : String} {V : List (Option (List Ty))}
    (hnone : ∀ n, Variants.lookup V n = none) :
    shareIn ι (.variants T τs V) = .variant (.adt T (τs.map ι.shapeOf)) [] := by
  rw [shareIn_variants, shareVariants_empty 0 hnone]
@[simp] theorem shareIn_resBorrow {γ δ : Option LftVar} {τ_f : Ty} :
    shareIn ι (.resBorrow γ τ_p δ τ_f) = .ptr (.mutBorrow (ι.shapeOf τ_f) (ι.shapeOf τ_p))
      (.life .none (ι.lft (LftVar.toFree? γ)) (.life (.edit (shareIn ι τ_p) (shareIn ι τ_f))
        (ι.lft (LftVar.toFree? δ)) (.none (ι.layoutOf τ_p)))) := rfl
theorem shareIn_resLoan {γ δ : Option LftVar} {τ_f : Ty} (h : τ_c.shape = τ_f.shape) :
    shareIn ι (.resLoan γ τ_p τ_c δ τ_f) = .life (.edit (shareIn ι τ_c) (shareIn ι τ_p)) (ι.lft (LftVar.toFree? γ))
      (.life .none (ι.lft (LftVar.toFree? δ)) (shareIn ι τ_f)) := by
  simp only [shareIn, shareR, h, if_true]
theorem shareIn_resLoan_ne {γ δ : Option LftVar} {τ_f : Ty} (h : ¬ τ_c.shape = τ_f.shape) :
    shareIn ι (.resLoan γ τ_p τ_c δ τ_f) = .absurdOf (ι.layoutOf τ_c) := by
  simp only [shareIn, shareR, h, if_false]; rfl

/-- The argument skeletons of a declared type read through `ι`'s symbols and codes. -/
abbrev Interp.argSks (ι : Interp A) (τs : List Ty) : List Ty := τs.map fun τ => (τ.resolve ι.sym).skelIn ι.args.codeSk

/-- The code atoms of the arguments of a declared type, in order. -/
abbrev Interp.argAtoms (ι : Interp A) (τs : List Ty) : List A :=
  τs.flatMap fun τ => (τ.resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms

/-- A declared type is the nominal node of its code `.adt T shapes` and the skeletons of its arguments; its atoms:
    `'static`, the lifetime arguments, then the code atoms of the arguments. -/
theorem shareIn_adt {T : String} {αs : List (Option LftVar)} :
    shareIn ι (.adt T αs τs) = .nom (.adt T (τs.map ι.shapeOf)) (.args (ι.argSks τs))
      (ι.lft none :: (αs.map fun α => ι.lft (LftVar.toFree? α)) ++ ι.argAtoms τs) (τs.map (shareIn ι)) := by
  simp only [shareIn, shareR, shareRs_eq]; rfl

end Unfold

/-! ### The core -/

/-! ### Layouts -/

section Layouts
variable {ι : Interp A}

theorem layout_symLeaf (c : Literal.Val) (l : Literal.Ty) :
    (symLeaf c l : Share A BCLeaf Shape).layout = Layout.base (.lit l.shape) := by
  unfold symLeaf
  split
  · rename_i h
    simp only [Share.layout_val, Leaf.lay, FromBC.layoutOf, Ty.shape, Literal.Ty.shape, Layout.ofShape]
    rcases h with h | h <;> subst h <;> cases c <;> rfl
  · rfl

theorem layout_shareR {lft : Option Lifetime → A} {shp : String → Shape} {ty : String → Share A BCLeaf Shape}
    {sym : SymbolicId → Literal.Ty → Literal.Val} (hty : ∀ a, (ty a).layout = Layout.ofShape (shp a)) (τ : Ty) :
    (shareR lft shp ck ca ty sym τ).layout = .ofShape (shapeSubst shp τ.shape) := by
  apply Ty.rec (motive_1 := fun τ => (shareR lft shp ck ca ty sym τ).layout = .ofShape (shapeSubst shp τ.shape))
    (motive_2 := fun τs => τs.map (fun τ => (shareR lft shp ck ca ty sym τ).layout) =
      τs.map fun τ => .ofShape (shapeSubst shp τ.shape))
    (motive_3 := fun _ => True) (motive_4 := fun _ => True) (t := τ)
  case lit => intro; simp [shareR, Ty.shape, shapeSubst, Leaf.lay, FromBC.layoutOf]
  case var => intro a; simp [shareR, Ty.shape, shapeSubst, hty]
  case symbolic => intro s l; simp [shareR, layout_symLeaf, Ty.shape, shapeSubst, Layout.ofShape]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    simp only [shareR]
    split
    · rename_i he
      split
      · rw [ih₀]; simp [Ty.shape]
      · rw [ih₁]; simp [Ty.shape, he]
    · simp [Ty.shape]
  case tuple =>
    intro τs ih
    simp only [shareR, shareRs_eq, Share.layout_tuple, List.map_map, Function.comp_def]
    rw [ih]; simp [Ty.shape, shapeSubst, Layout.ofShape, Function.comp_def]
  case mutLoan | shrLoan =>
    intro α τ ih; simp only [shareR, Share.layout_life, ih]; simp [Ty.shape]
  case box => intro τ ih; simp [shareR, ih, Ty.shape, shapeSubst, Layout.ofShape]
  case shrBorrow => intro α τ _; simp [shareR, Ty.shape, shapeSubst, Layout.ofShape]
  case mutBorrow => intro α p c _ _; simp [shareR, Ty.shape, shapeSubst, Layout.ofShape]
  case resBorrow => intro α p β f' _ _; simp [shareR, Ty.shape, shapeSubst, Layout.ofShape]
  case resLoan =>
    intro α p c β f' _ _ ihf
    simp only [shareR]
    split
    · rename_i h; simp only [Share.layout_life, ihf]; simp [Ty.shape, h]
    · simp [Ty.shape]
  case bot => intro τ _; simp [shareR, Ty.shape]
  case cons => intro T n τs υs _ _; simp [shareR, Ty.shape, shapeSubst, Layout.ofShape]
  case variants => intro T τs V _ _; simp [shareR, Ty.shape, shapeSubst, Layout.ofShape, Function.comp_def]
  case adt => intro T αs τs _; simp [shareR, Ty.shape, shapeSubst, Layout.ofShape, Share.layout, Function.comp_def]
  case fnPtr => intro n C τs τ _ _; simp [shareR, Share.layout, Ty.shape, shapeSubst, Layout.ofShape]
  case nil => rfl
  case cons => intro τ τs ih ihs; simp [ih, ihs]
  case nil => trivial
  case cons => intros; trivial
  case none => trivial
  case some => intros; trivial

theorem layout_shareIn (ι : Interp A) (τ : Ty) : (shareIn ι τ).layout = ι.layoutOf τ :=
  layout_shareR ι.args.ty_layout τ

end Layouts

section OfLft

mutual
theorem shapeSubst_var : ∀ s : Shape, shapeSubst Shape.var s = s
  | .var _ => rfl
  | .lit _ => rfl
  | .tuple ss => by rw [shapeSubst, shapeSubsts_var ss]
  | .mutBorrow p c => by rw [shapeSubst, shapeSubst_var p, shapeSubst_var c]
  | .shrBorrow s => by rw [shapeSubst, shapeSubst_var s]
  | .box s => by rw [shapeSubst, shapeSubst_var s]
  | .adt T ss => by rw [shapeSubst, shapeSubsts_var ss]
  | .fnPtr ss s => by rw [shapeSubst, shapeSubsts_var ss, shapeSubst_var s]

theorem shapeSubsts_var : ∀ ss : List Shape, shapeSubsts Shape.var ss = ss
  | [] => rfl
  | s :: ss => by rw [shapeSubsts, shapeSubst_var s, shapeSubsts_var ss]
end

@[simp] theorem Interp.layoutOf_ofLft (ρ : Option Lifetime → A) (τ : Ty) :
    (Interp.ofLft ρ).layoutOf τ = FromBC.layoutOf τ := by
  simp [Interp.layoutOf, Interp.shapeOf, Interp.ofLft, shapeSubst_var, FromBC.layoutOf]

theorem shareIn_ofLft_bot (ρ : Option Lifetime → A) (τ : Ty) :
    shareIn (Interp.ofLft ρ) (.bot τ) = (shareOf (.bot τ)).map ρ := by simp

end OfLft

section Sym
variable {ι : Interp A} {s : SymbolicId} {k : Literal.Ty} {c : Literal.Val}

@[simp] theorem Interp.setSym_lft : (ι.setSym s k c).lft = ι.lft := rfl
@[simp] theorem Interp.setSym_args : (ι.setSym s k c).args = ι.args := rfl
@[simp] theorem Interp.shapeOf_setSym (τ : Ty) : (ι.setSym s k c).shapeOf τ = ι.shapeOf τ := rfl
@[simp] theorem Interp.layoutOf_setSym (τ : Ty) : (ι.setSym s k c).layoutOf τ = ι.layoutOf τ := rfl
theorem Interp.setSym_sym_ne {s' : SymbolicId} (h : s' ≠ s) (k' : Literal.Ty) :
    (ι.setSym s k c).sym s' k' = ι.sym s' k' := by
  simp [Interp.setSym, h]
@[simp] theorem Interp.setSym_sym_self : (ι.setSym s k c).sym s k = c := by simp [Interp.setSym]

end Sym

end BorrowCheck.BL
