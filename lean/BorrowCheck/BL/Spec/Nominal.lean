module

public import BorrowCheck.BL.Spec.Congr
public import BorrowCheck.BL.Spec.Adts
public import BorrowCheck.BL.Spec.TyCode

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The raw translation `shareR` of BC's types (no fuel: a declared type is the nominal node `nom`) and the
    nominal unfolding of BC's declarations, which `instLeafLit` installs as `Leaf.unfold`. -/

namespace BorrowCheck.BL

open BorrowCheck.BC (Shape)
open BorrowCheck.BC

mutual
/-- BC's shapes as layouts. A pointer cell is tagged by the shape of its own type. -/
def Layout.ofShape : Shape → Layout Shape
  | .tuple ss => .tuple (Layout.ofShapes ss)
  | .box s => .ptr (.box s) (Layout.ofShape s)
  | .mutBorrow p c => .ptr (.mutBorrow p c) (Layout.ofShape c)
  | .shrBorrow s => .ptr (.shrBorrow s) (Layout.ofShape s)
  | s => .base s

def Layout.ofShapes : List Shape → List (Layout Shape)
  | [] => []
  | s :: ss => Layout.ofShape s :: Layout.ofShapes ss
end

mutual
def Layout.toShape : Layout Shape → Shape
  | .base s => s
  | .ptr b _ => b
  | .tuple Ls => .tuple (Layout.toShapes Ls)

def Layout.toShapes : List (Layout Shape) → List Shape
  | [] => []
  | L :: Ls => L.toShape :: Layout.toShapes Ls
end

namespace Layout

@[simp] theorem ofShapes_eq : ∀ ss : List Shape, ofShapes ss = ss.map ofShape
  | [] => rfl
  | s :: ss => by simp [ofShapes, ofShapes_eq ss]

@[simp] theorem ofShape_tuple {ss : List Shape} : ofShape (.tuple ss) = .tuple (ss.map ofShape) := by
  simp [ofShape]

mutual
theorem toShape_ofShape : ∀ s : Shape, (ofShape s).toShape = s
  | .tuple ss => by
    simp only [ofShape, toShape, toShape_ofShapes ss]
  | .lit _ | .var _ | .shrBorrow _ | .box _ | .mutBorrow _ _ | .adt _ _ | .fnPtr _ _ => by
    simp [ofShape, toShape]

theorem toShape_ofShapes : ∀ ss : List Shape, toShapes (ofShapes ss) = ss
  | [] => rfl
  | s :: ss => by simp only [ofShapes, toShapes, toShape_ofShape s, toShape_ofShapes ss]
end

theorem ofShape_injective : Function.Injective ofShape :=
  Function.LeftInverse.injective toShape_ofShape

end Layout

mutual
def shapeBeq : Shape → Shape → Bool
  | .lit l, .lit l' => decide (l = l')
  | .var x, .var x' => decide (x = x')
  | .tuple ss, .tuple ss' => shapeBeqs ss ss'
  | .mutBorrow p c, .mutBorrow p' c' => shapeBeq p p' && shapeBeq c c'
  | .shrBorrow s, .shrBorrow s' => shapeBeq s s'
  | .box s, .box s' => shapeBeq s s'
  | .adt T ss, .adt T' ss' => decide (T = T') && shapeBeqs ss ss'
  | .fnPtr ss s, .fnPtr ss' s' => shapeBeqs ss ss' && shapeBeq s s'
  | _, _ => false

def shapeBeqs : List Shape → List Shape → Bool
  | [], [] => true
  | s :: ss, s' :: ss' => shapeBeq s s' && shapeBeqs ss ss'
  | _, _ => false
end

mutual
theorem eq_of_shapeBeq : ∀ s s' : Shape, shapeBeq s s' → s = s'
  | .lit _, s' | .var _, s' => by cases s' <;> simp [shapeBeq]
  | .tuple ss, s' => by
    cases s' <;> simp only [shapeBeq, Bool.false_eq_true, false_imp_iff, Shape.tuple.injEq]
    exact eq_of_shapeBeqs ss _
  | .mutBorrow p c, s' => by
    cases s' <;> simp only [shapeBeq, Bool.false_eq_true, false_imp_iff, Shape.mutBorrow.injEq,
      Bool.and_eq_true]
    exact fun h => ⟨eq_of_shapeBeq p _ h.1, eq_of_shapeBeq c _ h.2⟩
  | .shrBorrow s, s' => by
    cases s' <;> simp only [shapeBeq, Bool.false_eq_true, false_imp_iff, Shape.shrBorrow.injEq]
    exact eq_of_shapeBeq s _
  | .box s, s' => by
    cases s' <;> simp only [shapeBeq, Bool.false_eq_true, false_imp_iff, Shape.box.injEq]
    exact eq_of_shapeBeq s _
  | .adt T ss, s' => by
    cases s' <;> simp only [shapeBeq, Bool.false_eq_true, false_imp_iff, Shape.adt.injEq,
      Bool.and_eq_true, decide_eq_true_eq]
    exact fun h => ⟨h.1, eq_of_shapeBeqs ss _ h.2⟩
  | .fnPtr ss s, s' => by
    cases s' <;> simp only [shapeBeq, Bool.false_eq_true, false_imp_iff, Shape.fnPtr.injEq,
      Bool.and_eq_true]
    exact fun h => ⟨eq_of_shapeBeqs ss _ h.1, eq_of_shapeBeq s _ h.2⟩

theorem eq_of_shapeBeqs : ∀ ss ss' : List Shape, shapeBeqs ss ss' → ss = ss'
  | [], ss' => by cases ss' <;> simp [shapeBeqs]
  | s :: ss, ss' => by
    cases ss' <;> simp only [shapeBeqs, Bool.false_eq_true, false_imp_iff, Bool.and_eq_true,
      List.cons.injEq]
    exact fun h => ⟨eq_of_shapeBeq s _ h.1, eq_of_shapeBeqs ss _ h.2⟩
end

mutual
theorem shapeBeq_self : ∀ s : Shape, shapeBeq s s
  | .lit _ | .var _ => by simp [shapeBeq]
  | .tuple ss => by simp only [shapeBeq]; exact shapeBeqs_self ss
  | .mutBorrow p c => by simp only [shapeBeq, Bool.and_eq_true]; exact ⟨shapeBeq_self p, shapeBeq_self c⟩
  | .shrBorrow s | .box s => by simp only [shapeBeq]; exact shapeBeq_self s
  | .adt _ ss => by simp only [shapeBeq, decide_true, Bool.true_and]; exact shapeBeqs_self ss
  | .fnPtr ss s => by simp only [shapeBeq, Bool.and_eq_true]; exact ⟨shapeBeqs_self ss, shapeBeq_self s⟩

theorem shapeBeqs_self : ∀ ss : List Shape, shapeBeqs ss ss
  | [] => rfl
  | s :: ss => by simp only [shapeBeqs, Bool.and_eq_true]; exact ⟨shapeBeq_self s, shapeBeqs_self ss⟩
end

instance : DecidableEq Shape := fun s s' =>
  decidable_of_iff (shapeBeq s s') ⟨eq_of_shapeBeq s s', fun h => h ▸ shapeBeq_self s⟩

mutual
/-- A shape with its type variables replaced. -/
def shapeSubst (f : String → Shape) : Shape → Shape
  | .var a => f a
  | .tuple ss => .tuple (shapeSubsts f ss)
  | .mutBorrow p c => .mutBorrow (shapeSubst f p) (shapeSubst f c)
  | .shrBorrow s => .shrBorrow (shapeSubst f s)
  | .box s => .box (shapeSubst f s)
  | .adt T ss => .adt T (shapeSubsts f ss)
  | .fnPtr ss s => .fnPtr (shapeSubsts f ss) (shapeSubst f s)
  | s => s

def shapeSubsts (f : String → Shape) : List Shape → List Shape
  | [] => []
  | s :: ss => shapeSubst f s :: shapeSubsts f ss
end

@[simp] theorem shapeSubsts_eq (f : String → Shape) : ∀ ss : List Shape, shapeSubsts f ss = ss.map (shapeSubst f)
  | [] => rfl
  | s :: ss => by simp [shapeSubsts, shapeSubsts_eq f ss]


/-- No pin, every atom in `P`. -/
inductive Share.Over {A K B : Type} (P : A → Prop) : Share A K B → Prop
  | val (k : K) : Share.Over P (.val k)
  | empty (L : Layout B) : Share.Over P (.empty L)
  | none (L : Layout B) : Share.Over P (.none L)
  | tuple {σs : List (Share A K B)} : (∀ σ ∈ σs, Share.Over P σ) → Share.Over P (.tuple σs)
  | variant {b : B} {alts : List (Nat × List (Share A K B))} : (∀ a ∈ alts, ∀ σ ∈ a.2, Share.Over P σ) →
      Share.Over P (.variant b alts)
  | ptr {b : B} {σ : Share A K B} : Share.Over P σ → Share.Over P (.ptr b σ)
  | loan {a : A} {σ : Share A K B} : P a → Share.Over P σ → Share.Over P (.life .none a σ)
  | edit {C P' : Share A K B} {a : A} {σ : Share A K B} : Share.Over P C → Share.Over P P' → P a →
      Share.Over P σ → Share.Over P (.life (.edit C P') a σ)
  | «show» {a : A} {σ : Share A K B} : P a → Share.Over P σ → Share.Over P (.life .show a σ)
  | read {T : Share A K B} {a : A} {σ : Share A K B} : Share.Over P T → P a → Share.Over P σ →
      Share.Over P (.life (.read T) a σ)
  | nom {b : B} {kc : K} {ats : List A} {σs : List (Share A K B)} : (∀ a ∈ ats, P a) → (∀ σ ∈ σs, Share.Over P σ) →
      Share.Over P (.nom b kc ats σs)
  | fn {n : FnNode K} {ats : List A} {b : B} : (∀ a ∈ ats, P a) → Share.Over P (.fn n ats b)
  | ex {ats : List A} {σ : Share A K B} : (∀ a ∈ ats, P a) → Share.Over P σ → Share.Over P (.ex ats σ)

mutual
/-- The share of layout `L` that holds no value: the empty variant at every leaf. -/
def Share.absurdOf {A K B : Type} : Layout B → Share A K B
  | .base b => .variant b []
  | .ptr b L => .ptr b (Share.absurdOf L)
  | .tuple Ls => .tuple (Share.absurdOfs Ls)

def Share.absurdOfs {A K B : Type} : List (Layout B) → List (Share A K B)
  | [] => []
  | L :: Ls => Share.absurdOf L :: Share.absurdOfs Ls
end

section AbsurdOf
variable {A A' K B : Type}

@[simp] theorem Share.absurdOfs_eq : ∀ Ls : List (Layout B), (Share.absurdOfs Ls : List (Share A K B)) = Ls.map Share.absurdOf
  | [] => rfl
  | L :: Ls => by simp [Share.absurdOfs, Share.absurdOfs_eq Ls]

theorem Share.absurdOf_tuple (Ls : List (Layout B)) :
    (Share.absurdOf (.tuple Ls) : Share A K B) = .tuple (Ls.map Share.absurdOf) := by
  simp [Share.absurdOf]

mutual
theorem Share.layout_absurdOf [Leaf K B] : ∀ L : Layout B, (Share.absurdOf L : Share A K B).layout = L
  | .base _ => rfl
  | .ptr b L => by simp only [Share.absurdOf, Share.layout, Share.layout_absurdOf L]
  | .tuple Ls => by simp only [Share.absurdOf, Share.layout, Share.layouts_absurdOfs Ls]

theorem Share.layouts_absurdOfs [Leaf K B] : ∀ Ls : List (Layout B), Share.layouts (Share.absurdOfs Ls : List (Share A K B)) = Ls
  | [] => rfl
  | L :: Ls => by simp only [Share.absurdOfs, Share.layouts, Share.layout_absurdOf L, Share.layouts_absurdOfs Ls]
end

attribute [simp] Share.layout_absurdOf

mutual
theorem Share.map_absurdOf (ρ : A → A') : ∀ L : Layout B, (Share.absurdOf L : Share A K B).map ρ = Share.absurdOf L
  | .base _ => by simp [Share.absurdOf]
  | .ptr b L => by simp only [Share.absurdOf, Share.map_ptr, Share.map_absurdOf ρ L]
  | .tuple Ls => by
    simp only [Share.absurdOf, Share.map_tuple]
    congr 1
    exact Share.map_absurdOfs ρ Ls

theorem Share.map_absurdOfs (ρ : A → A') : ∀ Ls : List (Layout B),
    (Share.absurdOfs Ls : List (Share A K B)).map (Share.map ρ) = Share.absurdOfs Ls
  | [] => rfl
  | L :: Ls => by simp only [Share.absurdOfs, List.map_cons, Share.map_absurdOf ρ L, Share.map_absurdOfs ρ Ls]
end

attribute [simp] Share.map_absurdOf

mutual
theorem Share.over_absurdOf {P : A → Prop} : ∀ L : Layout B, (Share.absurdOf L : Share A K B).Over P
  | .base _ => .variant (by simp)
  | .ptr _ L => .ptr (Share.over_absurdOf L)
  | .tuple Ls => .tuple (Share.over_absurdOfs Ls)

theorem Share.over_absurdOfs {P : A → Prop} : ∀ Ls : List (Layout B), ∀ σ ∈ (Share.absurdOfs Ls : List (Share A K B)), σ.Over P
  | [] => by simp [Share.absurdOfs]
  | L :: Ls => by
    simp only [Share.absurdOfs, List.mem_cons, forall_eq_or_imp]
    exact ⟨Share.over_absurdOf L, Share.over_absurdOfs Ls⟩
end

theorem Share.pinOf_absurdOf (L : Layout B) : (Share.absurdOf L : Share A K B).pinOf = Option.none := by
  cases L <;> rfl

end AbsurdOf

/-- The value types of BC: its literal types, and its pointer types, known by the shape of their cell; the codes of
    the function-pointer nodes: a function item `g` at the shapes of its type arguments, a pointer type by its
    skeleton; the code of a nominal node: the skeletons of its type arguments. -/
inductive FromBC.BCLeaf
  | lit (l : Literal.Ty)
  | fn (s : Shape)
  | item (g : String) (shs : List Shape)
  | ty (sk : Ty) (sh : Shape)
  | args (sks : List Ty)

open Classical in
/-- `Ty` has no decidable equality in BC; the codes compare classically. -/
noncomputable instance FromBC.BCLeaf.decEq : DecidableEq FromBC.BCLeaf
  | .lit l, .lit l' => if h : l = l' then isTrue (h ▸ rfl) else isFalse fun e => by cases e; exact h rfl
  | .fn s, .fn s' => if h : s = s' then isTrue (h ▸ rfl) else isFalse fun e => by cases e; exact h rfl
  | .item g shs, .item g' shs' =>
    if h : g = g' ∧ shs = shs' then isTrue (by rw [h.1, h.2]) else isFalse fun e => by cases e; exact h ⟨rfl, rfl⟩
  | .ty sk sh, .ty sk' sh' =>
    if h : sk = sk' ∧ sh = sh' then isTrue (by rw [h.1, h.2]) else isFalse fun e => by cases e; exact h ⟨rfl, rfl⟩
  | .args sks, .args sks' => if h : sks = sks' then isTrue (h ▸ rfl) else isFalse fun e => by cases e; exact h rfl
  | .lit _, .fn _ | .lit _, .item _ _ | .lit _, .ty _ _ | .fn _, .lit _ | .fn _, .item _ _ | .fn _, .ty _ _
  | .item _ _, .lit _ | .item _ _, .fn _ | .item _ _, .ty _ _ | .ty _ _, .lit _ | .ty _ _, .fn _ | .ty _ _, .item _ _
  | .args _, .lit _ | .args _, .fn _ | .args _, .item _ _ | .args _, .ty _ _
  | .lit _, .args _ | .fn _, .args _ | .item _ _, .args _ | .ty _ _, .args _ =>
    isFalse nofun

open FromBC (BCLeaf)

/-- The argument skeletons of a nominal code. -/
def FromBC.BCLeaf.argSks : FromBC.BCLeaf → List Ty
  | .args sks => sks
  | _ => []

/-- The leaf type of BC. -/
abbrev BCK := FromBC.BCLeaf

/-- `symbolic s l` when `s` stands for `c`: the singleton of `c` if `c` has type `l`, else no value. -/
def symLeaf {A : Type} (c : Literal.Val) (l : Literal.Ty) : Share A BCLeaf Shape :=
  if c.ty = l ∨ Literal.Ty.val c = l then .val (.lit (.val c)) else .variant (.lit l.shape) []


section Raw
variable {A : Type}

mutual
/-- The share of a type read through `lft` (lifetimes), `shp` / `ty` (type variables) and `sym` (symbols). -/
def shareR (lft : Option Lifetime → A) (shp : String → Shape) (ck : String → Ty) (ca : String → List A)
    (ty : String → Share A BCLeaf Shape) (sym : SymbolicId → Literal.Ty → Literal.Val) : Ty → Share A BCLeaf Shape
  | .lit l => .val (.lit l)
  | .var a => ty a
  | .symbolic s l => symLeaf (sym s l.shape) l
  | .ifThenElse s τ₀ τ₁ =>
      if τ₀.shape = τ₁.shape then
        (if sym s .bool = .bool true then shareR lft shp ck ca ty sym τ₀ else shareR lft shp ck ca ty sym τ₁)
      else .empty (.ofShape (shapeSubst shp τ₀.shape))
  | .tuple τs => .tuple (shareRs lft shp ck ca ty sym τs)
  | .box τ => .ptr (.box (shapeSubst shp τ.shape)) (shareR lft shp ck ca ty sym τ)
  | .mutLoan α τ => .life .none (lft (LftVar.toFree? α)) (shareR lft shp ck ca ty sym τ)
  | .mutBorrow α τ_p τ_c =>
      .ptr (.mutBorrow (shapeSubst shp τ_p.shape) (shapeSubst shp τ_c.shape))
        (.life (.edit (shareR lft shp ck ca ty sym τ_c) (shareR lft shp ck ca ty sym τ_p)) (lft (LftVar.toFree? α))
          (.none (.ofShape (shapeSubst shp τ_c.shape))))
  | .resBorrow α τ_p β τ_f =>
      .ptr (.mutBorrow (shapeSubst shp τ_f.shape) (shapeSubst shp τ_p.shape)) (.life .none (lft (LftVar.toFree? α))
        (.life (.edit (shareR lft shp ck ca ty sym τ_p) (shareR lft shp ck ca ty sym τ_f)) (lft (LftVar.toFree? β))
          (.none (.ofShape (shapeSubst shp τ_p.shape)))))
  | .resLoan α τ_p τ_c β τ_f =>
      if τ_c.shape = τ_f.shape then
        .life (.edit (shareR lft shp ck ca ty sym τ_c) (shareR lft shp ck ca ty sym τ_p)) (lft (LftVar.toFree? α))
          (.life .none (lft (LftVar.toFree? β)) (shareR lft shp ck ca ty sym τ_f))
      else .absurdOf (.ofShape (shapeSubst shp τ_c.shape))
  | .shrLoan α τ => .life .show (lft (LftVar.toFree? α)) (shareR lft shp ck ca ty sym τ)
  | .shrBorrow α τ =>
      .ptr (.shrBorrow (shapeSubst shp τ.shape))
        (.life (.read (shareR lft shp ck ca ty sym τ)) (lft (LftVar.toFree? α)) (.none (.ofShape (shapeSubst shp τ.shape))))
  | .bot τ => .empty (.ofShape (shapeSubst shp τ.shape))
  | .cons T n τs υs => .con (.adt T (τs.map fun τ => shapeSubst shp τ.shape)) n (shareRs lft shp ck ca ty sym υs)
  | .variants T τs V =>
      .variant (.adt T (τs.map fun τ => shapeSubst shp τ.shape)) (shareVariants lft shp ck ca ty sym 0 V)
  | .adt T αs τs => .nom (.adt T (τs.map fun τ => shapeSubst shp τ.shape)) (.args (τs.map fun τ => (τ.resolve sym).skelIn ck))
      (lft none :: (αs.map fun α => lft (LftVar.toFree? α)) ++ τs.flatMap fun τ => (τ.resolve sym).atomsIn lft ca)
      (shareRs lft shp ck ca ty sym τs)
  | .fnPtr n C τs τo => .fn (.ty (.ty (((Ty.fnPtr n C τs τo).resolve sym).skelIn ck) (shapeSubst shp (Ty.fnPtr n C τs τo).shape)))
      (((Ty.fnPtr n C τs τo).resolve sym).atomsIn lft ca) (shapeSubst shp (Ty.fnPtr n C τs τo).shape)

def shareRs (lft : Option Lifetime → A) (shp : String → Shape) (ck : String → Ty) (ca : String → List A)
    (ty : String → Share A BCLeaf Shape) (sym : SymbolicId → Literal.Ty → Literal.Val) : List Ty → List (Share A BCLeaf Shape)
  | [] => []
  | τ :: τs => shareR lft shp ck ca ty sym τ :: shareRs lft shp ck ca ty sym τs

def shareVariants (lft : Option Lifetime → A) (shp : String → Shape) (ck : String → Ty) (ca : String → List A)
    (ty : String → Share A BCLeaf Shape) (sym : SymbolicId → Literal.Ty → Literal.Val) (n : Nat) :
    List (Option (List Ty)) → List (Nat × List (Share A BCLeaf Shape))
  | [] => []
  | none :: V => shareVariants lft shp ck ca ty sym (n + 1) V
  | some υs :: V => (n, shareRs lft shp ck ca ty sym υs) :: shareVariants lft shp ck ca ty sym (n + 1) V
end

@[simp] theorem shareRs_eq {lft : Option Lifetime → A} {shp : String → Shape} {ty : String → Share A BCLeaf Shape}
    {sym : SymbolicId → Literal.Ty → Literal.Val} :
    ∀ τs : List Ty, shareRs lft shp ck ca ty sym τs = τs.map (shareR lft shp ck ca ty sym)
  | [] => rfl
  | τ :: τs => by simp [shareRs, shareRs_eq τs]

theorem mem_shareVariants_iff_aux {lft : Option Lifetime → A} {shp : String → Shape} {ck : String → Ty}
    {ca : String → List A} {ty : String → Share A BCLeaf Shape}
    {sym : SymbolicId → Literal.Ty → Literal.Val} {n : Nat} {σs : List (Share A BCLeaf Shape)} :
    ∀ (k : Nat) (V : List (Option (List Ty))),
      (n, σs) ∈ shareVariants lft shp ck ca ty sym k V ↔
        k ≤ n ∧ ∃ υs, Variants.lookup V (n - k) = some υs ∧ σs = υs.map (shareR lft shp ck ca ty sym)
  | k, [] => by simp [shareVariants, Variants.lookup]
  | k, none :: V => by
      rw [shareVariants, mem_shareVariants_iff_aux (k + 1) V]
      constructor
      · rintro ⟨hk, υs, hlu, hσ⟩
        refine ⟨by omega, υs, ?_, hσ⟩
        have hpos : n - k = (n - (k + 1)) + 1 := by omega
        simpa [Variants.lookup, hpos] using hlu
      · rintro ⟨hk, υs, hlu, hσ⟩
        by_cases hkn : k = n
        · subst hkn; simp [Variants.lookup] at hlu
        · refine ⟨by omega, υs, ?_, hσ⟩
          have hpos : n - k = (n - (k + 1)) + 1 := by omega
          simpa [Variants.lookup, hpos] using hlu
  | k, some υs₀ :: V => by
      rw [shareVariants, List.mem_cons, mem_shareVariants_iff_aux (k + 1) V, Prod.mk.injEq, shareRs_eq]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨hk, υs, hlu, hσ⟩)
        · exact ⟨Nat.le_refl _, υs₀, by simp [Variants.lookup], rfl⟩
        · refine ⟨by omega, υs, ?_, hσ⟩
          have hpos : n - k = (n - (k + 1)) + 1 := by omega
          simpa [Variants.lookup, hpos] using hlu
      · rintro ⟨hk, υs, hlu, hσ⟩
        by_cases hkn : k = n
        · subst hkn
          simp only [Nat.sub_self, Variants.lookup, List.getElem?_cons_zero, Option.join_some,
            Option.some.injEq] at hlu
          exact Or.inl ⟨rfl, hlu ▸ hσ⟩
        · refine Or.inr ⟨by omega, υs, ?_, hσ⟩
          have hpos : n - k = (n - (k + 1)) + 1 := by omega
          simpa [Variants.lookup, hpos] using hlu

theorem mem_shareVariants_iff {lft : Option Lifetime → A} {shp : String → Shape} {ck : String → Ty}
    {ca : String → List A} {ty : String → Share A BCLeaf Shape}
    {sym : SymbolicId → Literal.Ty → Literal.Val} {V : List (Option (List Ty))}
    {n : Nat} {σs : List (Share A BCLeaf Shape)} :
    (n, σs) ∈ shareVariants lft shp ck ca ty sym 0 V ↔
      ∃ υs, Variants.lookup V n = some υs ∧ σs = υs.map (shareR lft shp ck ca ty sym) := by
  simpa using mem_shareVariants_iff_aux (lft := lft) (shp := shp) (ck := ck) (ca := ca) (ty := ty)
    (sym := sym) (n := n) (σs := σs) 0 V

theorem shareVariants_pairwise_lt {lft : Option Lifetime → A} {shp : String → Shape} {ck : String → Ty}
    {ca : String → List A} {ty : String → Share A BCLeaf Shape}
    {sym : SymbolicId → Literal.Ty → Literal.Val} :
    ∀ (k : Nat) (V : List (Option (List Ty))),
      ((shareVariants lft shp ck ca ty sym k V).map Prod.fst).Pairwise (· < ·)
  | _, [] => List.Pairwise.nil
  | k, none :: V => shareVariants_pairwise_lt (k + 1) V
  | k, some υs :: V => by
      simp only [shareVariants, List.map_cons, List.pairwise_cons]
      refine ⟨fun m hm => ?_, shareVariants_pairwise_lt (k + 1) V⟩
      obtain ⟨⟨m', σs⟩, hmem, rfl⟩ := List.mem_map.mp hm
      have hge := ((mem_shareVariants_iff_aux (k + 1) V).mp hmem).1
      omega

theorem shareVariants_tags_nodup {lft : Option Lifetime → A} {shp : String → Shape} {ck : String → Ty}
    {ca : String → List A} {ty : String → Share A BCLeaf Shape}
    {sym : SymbolicId → Literal.Ty → Literal.Val} (k : Nat) (V : List (Option (List Ty))) :
    ((shareVariants lft shp ck ca ty sym k V).map Prod.fst).Nodup :=
  (shareVariants_pairwise_lt k V).imp fun h => Nat.ne_of_lt h

theorem shareVariants_empty {lft : Option Lifetime → A} {shp : String → Shape} {ck : String → Ty}
    {ca : String → List A} {ty : String → Share A BCLeaf Shape}
    {sym : SymbolicId → Literal.Ty → Literal.Val} :
    ∀ (k : Nat) {V : List (Option (List Ty))}, (∀ n, Variants.lookup V n = none) →
      shareVariants lft shp ck ca ty sym k V = []
  | _, [], _ => rfl
  | k, none :: V, h => shareVariants_empty (k + 1) fun n => by simpa [Variants.lookup] using h (n + 1)
  | _, some υs :: _, h => by have := h 0; simp [Variants.lookup] at this

theorem shareVariants_singleton_aux {lft : Option Lifetime → A} {shp : String → Shape} {ck : String → Ty}
    {ca : String → List A} {ty : String → Share A BCLeaf Shape}
    {sym : SymbolicId → Literal.Ty → Literal.Val} :
    ∀ (k : Nat) {V : List (Option (List Ty))} {n : Nat} {υs : List Ty},
      Variants.lookup V n = some υs → (∀ n', n' ≠ n → Variants.lookup V n' = none) →
      shareVariants lft shp ck ca ty sym k V = [(k + n, υs.map (shareR lft shp ck ca ty sym))]
  | _, [], _, _, h, _ => by simp [Variants.lookup] at h
  | k, none :: V, 0, _, h, _ => by simp [Variants.lookup] at h
  | k, none :: V, n + 1, υs, h, hnone => by
      simp only [shareVariants]
      have ih := shareVariants_singleton_aux (lft := lft) (shp := shp) (ck := ck) (ca := ca) (ty := ty)
        (sym := sym) (k + 1) (V := V) (n := n) (υs := υs)
        (by simpa [Variants.lookup] using h)
        (fun n' hne => by simpa [Variants.lookup] using hnone (n' + 1) (by omega))
      simpa [Nat.add_assoc, Nat.add_comm 1 n] using ih
  | k, some υs₀ :: V, 0, υs, h, hnone => by
      simp only [Variants.lookup, List.getElem?_cons_zero, Option.join_some, Option.some.injEq] at h
      subst h
      simp only [shareVariants, shareRs_eq, Nat.add_zero]
      rw [shareVariants_empty (k + 1) fun n' => by
        simpa [Variants.lookup] using hnone (n' + 1) (by omega)]
  | _, some _ :: _, n + 1, _, _, hnone => by
      have := hnone 0 (by omega)
      simp [Variants.lookup] at this

theorem shareVariants_singleton {lft : Option Lifetime → A} {shp : String → Shape} {ck : String → Ty}
    {ca : String → List A} {ty : String → Share A BCLeaf Shape}
    {sym : SymbolicId → Literal.Ty → Literal.Val} {V : List (Option (List Ty))} {n : Nat} {υs : List Ty}
    (h : Variants.lookup V n = some υs) (hnone : ∀ n', n' ≠ n → Variants.lookup V n' = none) :
    shareVariants lft shp ck ca ty sym 0 V = [(n, υs.map (shareR lft shp ck ca ty sym))] := by
  simpa using shareVariants_singleton_aux (lft := lft) (shp := shp) (ck := ck) (ca := ca) (ty := ty)
    (sym := sym) 0 h hnone

theorem shareVariants_map_optMap {lft₁ lft₂ : Option Lifetime → A} {shp₁ shp₂ : String → Shape}
    {ck₁ ck₂ : String → Ty} {ca₁ ca₂ : String → List A}
    {ty₁ ty₂ : String → Share A BCLeaf Shape} {sym₁ sym₂ : SymbolicId → Literal.Ty → Literal.Val}
    {f : Ty → Ty} :
    ∀ (k : Nat) (V : List (Option (List Ty))),
      (∀ υs, some υs ∈ V → ∀ υ ∈ υs, shareR lft₁ shp₁ ck₁ ca₁ ty₁ sym₁ (f υ) = shareR lft₂ shp₂ ck₂ ca₂ ty₂ sym₂ υ) →
      shareVariants lft₁ shp₁ ck₁ ca₁ ty₁ sym₁ k (V.map (Option.map (List.map f))) =
        shareVariants lft₂ shp₂ ck₂ ca₂ ty₂ sym₂ k V
  | _, [], _ => rfl
  | k, none :: V, h => shareVariants_map_optMap (k + 1) V fun υs hυs => h υs (List.mem_cons_of_mem _ hυs)
  | k, some υs :: V, h => by
      simp only [List.map_cons, Option.map_some, shareVariants, shareRs_eq, List.map_map,
        List.cons.injEq, Prod.mk.injEq, true_and]
      refine ⟨List.map_congr_left fun υ hυ => h υs List.mem_cons_self υ hυ,
        shareVariants_map_optMap (k + 1) V fun υs' hυs' => h υs' (List.mem_cons_of_mem _ hυs')⟩

theorem shareVariants_congr {lft₁ lft₂ : Option Lifetime → A} {shp₁ shp₂ : String → Shape}
    {ck₁ ck₂ : String → Ty} {ca₁ ca₂ : String → List A}
    {ty₁ ty₂ : String → Share A BCLeaf Shape} {sym₁ sym₂ : SymbolicId → Literal.Ty → Literal.Val} :
    ∀ (k : Nat) (V : List (Option (List Ty))),
      (∀ υs, some υs ∈ V → ∀ υ ∈ υs, shareR lft₁ shp₁ ck₁ ca₁ ty₁ sym₁ υ = shareR lft₂ shp₂ ck₂ ca₂ ty₂ sym₂ υ) →
      shareVariants lft₁ shp₁ ck₁ ca₁ ty₁ sym₁ k V = shareVariants lft₂ shp₂ ck₂ ca₂ ty₂ sym₂ k V
  | _, [], _ => rfl
  | k, none :: V, h => shareVariants_congr (k + 1) V fun υs hυs => h υs (List.mem_cons_of_mem _ hυs)
  | k, some υs :: V, h => by
      simp only [shareVariants, shareRs_eq, List.cons.injEq, Prod.mk.injEq, true_and]
      refine ⟨List.map_congr_left fun υ hυ => h υs List.mem_cons_self υ hυ,
        shareVariants_congr (k + 1) V fun υs' hυs' => h υs' (List.mem_cons_of_mem _ hυs')⟩

theorem shareVariants_eq_of_pointwise {lft₁ lft₂ : Option Lifetime → A} {shp₁ shp₂ : String → Shape}
    {ck₁ ck₂ : String → Ty} {ca₁ ca₂ : String → List A}
    {ty₁ ty₂ : String → Share A BCLeaf Shape} {sym₁ sym₂ : SymbolicId → Literal.Ty → Literal.Val} :
    ∀ (k : Nat) (V V' : List (Option (List Ty))),
      V.length = V'.length →
      (∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none) →
      (∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
        υs.map (shareR lft₁ shp₁ ck₁ ca₁ ty₁ sym₁) = υs'.map (shareR lft₂ shp₂ ck₂ ca₂ ty₂ sym₂)) →
      shareVariants lft₁ shp₁ ck₁ ca₁ ty₁ sym₁ k V = shareVariants lft₂ shp₂ ck₂ ca₂ ty₂ sym₂ k V'
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, hlen, _, _ | _, _ :: _, [], hlen, _, _ => by simp at hlen
  | k, none :: V, none :: V', hlen, hnone, hsome =>
      shareVariants_eq_of_pointwise (k + 1) V V' (by simpa using hlen)
        (fun n => by simpa [Variants.lookup] using hnone (n + 1))
        (fun n υs υs' h => hsome (n + 1) υs υs' (by simpa [Variants.lookup] using h))
  | _, none :: _, some _ :: _, _, hnone, _ => by
      have := (hnone 0).mp (by simp [Variants.lookup])
      simp [Variants.lookup] at this
  | _, some _ :: _, none :: _, _, hnone, _ => by
      have := (hnone 0).mpr (by simp [Variants.lookup])
      simp [Variants.lookup] at this
  | k, some υs :: V, some υs' :: V', hlen, hnone, hsome => by
      simp only [shareVariants, shareRs_eq, List.cons.injEq, Prod.mk.injEq, true_and]
      refine ⟨hsome 0 υs υs' ⟨by simp [Variants.lookup], by simp [Variants.lookup]⟩,
        shareVariants_eq_of_pointwise (k + 1) V V' (by simpa using hlen)
          (fun n => by simpa [Variants.lookup] using hnone (n + 1))
          (fun n υs₁ υs₂ h => hsome (n + 1) υs₁ υs₂ (by simpa [Variants.lookup] using h))⟩

theorem symLeaf_map {A' : Type} (h : A → A') (c : Literal.Val) (l : Literal.Ty) :
    (symLeaf c l : Share A BCLeaf Shape).map h = symLeaf c l := by
  unfold symLeaf; split <;> simp

mutual
/-- `shareR` commutes with a renaming of the atoms. -/
theorem shareR_map {A' : Type} {g : A → A'} {lft : Option Lifetime → A} {lft' : Option Lifetime → A'}
    {shp : String → Shape} {ck : String → Ty} {ca : String → List A} {ca' : String → List A'}
    {ty : String → Share A BCLeaf Shape} {ty' : String → Share A' BCLeaf Shape}
    {sym : SymbolicId → Literal.Ty → Literal.Val}
    (hl : ∀ a, lft' a = g (lft a)) (hc : ∀ a, ca' a = (ca a).map g) (ht : ∀ a, ty' a = (ty a).map g) :
    ∀ τ : Ty, shareR lft' shp ck ca' ty' sym τ = (shareR lft shp ck ca ty sym τ).map g
  | .lit _ => by simp [shareR]
  | .var a => by simp [shareR, ht]
  | .symbolic _ _ => by simp [shareR, symLeaf_map]
  | .bot _ => by simp [shareR]
  | .fnPtr n C τs τo => by
    have hl' : lft' = g ∘ lft := funext hl
    have hc' : ca' = fun a => (ca a).map g := funext hc
    simp only [shareR, Share.map_fn, hl', hc', Ty.atomsIn_map]
  | .ifThenElse _ τ₀ τ₁ => by
    simp only [shareR]
    split_ifs <;> simp [shareR_map hl hc ht τ₀, shareR_map hl hc ht τ₁]
  | .tuple τs => by
    simp only [shareR, Share.map_tuple]; rw [shareRs_map hl hc ht τs]
  | .box τ => by simp [shareR, shareR_map hl hc ht τ]
  | .mutLoan _ τ | .shrLoan _ τ => by simp [shareR, shareR_map hl hc ht τ, hl]
  | .shrBorrow _ τ => by simp [shareR, shareR_map hl hc ht τ, hl]
  | .mutBorrow _ p c => by simp [shareR, shareR_map hl hc ht p, shareR_map hl hc ht c, hl]
  | .resBorrow _ p _ q => by simp [shareR, shareR_map hl hc ht p, shareR_map hl hc ht q, hl]
  | .resLoan _ p c _ q => by
    simp only [shareR]
    split_ifs <;> simp [shareR_map hl hc ht p, shareR_map hl hc ht c, shareR_map hl hc ht q, hl]
  | .cons T n τs υs => by
    simp only [shareR, Share.con, Share.map_variant, List.map_cons, List.map_nil]
    rw [shareRs_map hl hc ht υs]
  | .variants T τs V => by
    simp only [shareR, Share.map_variant]
    rw [shareVariants_map hl hc ht 0 V]
  | .adt T αs τs => by
    have hl' : lft' = g ∘ lft := funext hl
    have hc' : ca' = fun a => (ca a).map g := funext hc
    simp only [shareR, Share.map_nom, List.map_cons, List.map_append, List.map_map, List.map_flatMap, hl]
    have e : (fun τ : Ty => (τ.resolve sym).atomsIn (g ∘ lft) (fun a => (ca a).map g)) =
        fun τ => ((τ.resolve sym).atomsIn lft ca).map g := funext fun τ => Ty.atomsIn_map g lft ca _
    rw [shareRs_map hl hc ht τs, hl', hc', e]
    rfl

theorem shareRs_map {A' : Type} {g : A → A'} {lft : Option Lifetime → A} {lft' : Option Lifetime → A'}
    {shp : String → Shape} {ck : String → Ty} {ca : String → List A} {ca' : String → List A'}
    {ty : String → Share A BCLeaf Shape} {ty' : String → Share A' BCLeaf Shape}
    {sym : SymbolicId → Literal.Ty → Literal.Val}
    (hl : ∀ a, lft' a = g (lft a)) (hc : ∀ a, ca' a = (ca a).map g) (ht : ∀ a, ty' a = (ty a).map g) :
    ∀ τs : List Ty, shareRs lft' shp ck ca' ty' sym τs = (shareRs lft shp ck ca ty sym τs).map (Share.map g)
  | [] => rfl
  | τ :: τs => by
    simp only [shareRs, List.map_cons]
    rw [shareR_map hl hc ht τ, shareRs_map hl hc ht τs]

theorem shareVariants_map {A' : Type} {g : A → A'} {lft : Option Lifetime → A} {lft' : Option Lifetime → A'}
    {shp : String → Shape} {ck : String → Ty} {ca : String → List A} {ca' : String → List A'}
    {ty : String → Share A BCLeaf Shape} {ty' : String → Share A' BCLeaf Shape}
    {sym : SymbolicId → Literal.Ty → Literal.Val}
    (hl : ∀ a, lft' a = g (lft a)) (hc : ∀ a, ca' a = (ca a).map g) (ht : ∀ a, ty' a = (ty a).map g) :
    ∀ (n : Nat) (V : List (Option (List Ty))),
      shareVariants lft' shp ck ca' ty' sym n V =
        (shareVariants lft shp ck ca ty sym n V).map fun a => (a.1, a.2.map (Share.map g))
  | _, [] => rfl
  | n, none :: V => shareVariants_map hl hc ht (n + 1) V
  | n, some υs :: V => by
      simp only [shareVariants, List.map_cons]
      rw [shareRs_map hl hc ht υs, shareVariants_map hl hc ht (n + 1) V]
end

end Raw

/-! ### The nominal unfolding of BC's declarations -/

section Unfold
variable {A : Type}

/-- The index of a declared type variable. -/
def _root_.BorrowCheck.BC.TypeDecl.tyIdx (T_d : TypeDecl) (a : String) : Option Nat :=
  (T_d.typeVars.map TyVarBinder.name).findIdx? fun b => decide (b = a)

/-- The index of a declared lifetime. -/
def _root_.BorrowCheck.BC.TypeDecl.lftIdx (T_d : TypeDecl) (β : Lifetime) : Option Nat :=
  (T_d.lifetimes.map LftBinder.name).findIdx? fun b => decide (b = β)

/-- A declaration's lifetimes read in the atoms `a₀ :: as` (`a₀` for `'static` and for what is not bound). -/
def declLft (T_d : TypeDecl) (a₀ : A) (as : List A) : Option Lifetime → A
  | none => a₀
  | some β => match T_d.lftIdx β with
    | some i => as.getD i a₀
    | none => a₀

/-- A declaration's type variables read in the argument shapes `ss`. -/
def declShp (T_d : TypeDecl) (ss : List Shape) (a : String) : Shape :=
  match T_d.tyIdx a with
  | some j => ss.getD j (.var a)
  | none => .var a

/-- A declaration's type variables read in the argument shares `σs`. -/
def declTy (T_d : TypeDecl) (ss : List Shape) (σs : List (Share A BCLeaf Shape)) (a : String) :
    Share A BCLeaf Shape :=
  match T_d.tyIdx a with
  | some j => σs.getD j (.none (.ofShape (declShp T_d ss a)))
  | none => .none (.ofShape (declShp T_d ss a))

/-- A declaration's type variables read in the argument skeletons `sks`. -/
def declCk (T_d : TypeDecl) (sks : List Ty) (a : String) : Ty :=
  match T_d.tyIdx a with
  | some j => sks.getD j (.var a)
  | none => .var a

/-- The number of code atoms of the argument skeletons `sks`. -/
def declCodeLen (sks : List Ty) : Nat := (sks.map fun sk => sk.slots.length).sum

/-- The lifetime atoms of a nominal node of argument skeletons `sks`: all but the last `declCodeLen sks`. -/
abbrev declLfts (sks : List Ty) (as : List A) : List A := as.take (as.length - declCodeLen sks)

/-- A declaration's type variables read in the code atoms: the blocks of the last `declCodeLen sks` atoms. -/
def declCa (T_d : TypeDecl) (sks : List Ty) (as : List A) (a : String) : List A :=
  match T_d.tyIdx a with
  | some j => (List.blocks (sks.map fun sk => sk.slots.length) (as.drop (as.length - declCodeLen sks))).getD j []
  | none => []

/-- The constructors of a declaration, its fields translated at the arguments. -/
def declAlts (T_d : TypeDecl) (ss : List Shape) (sks : List Ty) (a₀ : A) (as : List A)
    (σs : List (Share A BCLeaf Shape)) : List (Nat × List (Share A BCLeaf Shape)) :=
  T_d.constructors.mapIdx fun n C =>
    (n, C.types.map (shareR (declLft T_d a₀ (as.take (as.length - declCodeLen sks))) (declShp T_d ss) (declCk T_d sks)
      (declCa T_d sks as)
      (declTy T_d ss σs) fun _ _ => default))

/-- The index of an existential lifetime of a constructor. -/
def _root_.BorrowCheck.BC.Constructor.exIdx (C : Constructor) (β : Lifetime) : Option Nat :=
  C.exists.findIdx? fun γ => decide (γ = β)

/-- A declaration's lifetimes read in `Fin C.exists.length ⊕ A`: declared lifetime parameters map to
    `Sum.inr`, existential lifetimes `C.exists[l]` map to `Sum.inl ⟨l, _⟩`, and everything else maps
    to `Sum.inr a₀`. -/
def declLftEx (T_d : TypeDecl) (C : Constructor) (a₀ : A) (as : List A) :
    Option Lifetime → Fin C.exists.length ⊕ A
  | none => .inr a₀
  | some β => match T_d.lftIdx β with
    | some i => .inr (as.getD i a₀)
    | none => match C.exIdx β with
      | some l => if hl : l < C.exists.length then .inl ⟨l, hl⟩ else .inr a₀
      | none => .inr a₀

/-- A declaration's lifetimes read in `A` with concrete existential witnesses `γs : Fin C.exists.length → A`. -/
def declLftExists (T_d : TypeDecl) (C : Constructor) (a₀ : A) (as : List A)
    (γs : Fin C.exists.length → A) : Option Lifetime → A
  | none => a₀
  | some β => match T_d.lftIdx β with
    | some i => as.getD i a₀
    | none => match C.exIdx β with
      | some l => if hl : l < C.exists.length then γs ⟨l, hl⟩ else a₀
      | none => a₀

theorem elim_declLftEx (T_d : TypeDecl) (C : Constructor) (a₀ : A) (as : List A)
    (γs : Fin C.exists.length → A) (x : Option Lifetime) :
    Sum.elim γs id (declLftEx T_d C a₀ as x) = declLftExists T_d C a₀ as γs x := by
  cases x with
  | none => rfl
  | some β =>
    simp only [declLftEx, declLftExists]
    cases T_d.lftIdx β with
    | some i => rfl
    | none =>
      cases C.exIdx β with
      | none => rfl
      | some l => dsimp only; split_ifs <;> rfl

theorem declLftExists_zero (T_d : TypeDecl) (C : Constructor) (h0 : C.exists.length = 0)
    (a₀ : A) (as : List A) (γs : Fin C.exists.length → A) (x : Option Lifetime) :
    declLftExists T_d C a₀ as γs x = declLft T_d a₀ as x := by
  cases x with
  | none => rfl
  | some β =>
    simp only [declLftExists, declLft]
    cases T_d.lftIdx β with
    | some i => rfl
    | none =>
      cases C.exIdx β with
      | none => rfl
      | some l =>
        have hnl : ¬ l < C.exists.length := by omega
        simp [hnl]

/-- The constructors of a declaration as `NomAlt`s (with existential lifetimes bound in `Fin C.exists.length`). -/
def declAltsEx (T_d : TypeDecl) (ss : List Shape) (sks : List Ty) (a₀ : A) (as : List A)
    (σs : List (Share A BCLeaf Shape)) : List (NomAlt A BCLeaf Shape) :=
  T_d.constructors.mapIdx fun n C =>
    ⟨n, C.exists.length,
      C.types.map (shareR
        (declLftEx T_d C a₀ (as.take (as.length - declCodeLen sks)))
        (declShp T_d ss) (declCk T_d sks)
        (fun a => (declCa T_d sks as a).map Sum.inr)
        (fun a => (declTy T_d ss σs a).map Sum.inr)
        fun _ _ => default)⟩

/-- One unfolding of `T⟨a₀ :: as, σs⟩` at the code `.adt T ss`: its declaration's constructors as `NomAlt`s. -/
def nomUnfoldEx [Adts] : Shape → BCLeaf → List A → List (Share A BCLeaf Shape) →
    List (NomAlt A BCLeaf Shape)
  | .adt T ss, k, a₀ :: as, σs => match Adts.decl T with
    | some T_d => declAltsEx T_d ss k.argSks a₀ as σs
    | none => []
  | _, _, _, _ => []

theorem declAltsEx_getElem (T_d : TypeDecl) (ss : List Shape) (sks : List Ty) (a₀ : A) (as : List A)
    (σs : List (Share A BCLeaf Shape)) {n : Nat} (hn : n < T_d.constructors.length) :
    (declAltsEx T_d ss sks a₀ as σs)[n]'(by simp [declAltsEx, hn]) =
      ⟨n, T_d.constructors[n].exists.length,
        T_d.constructors[n].types.map (shareR
          (declLftEx T_d T_d.constructors[n] a₀ (as.take (as.length - declCodeLen sks)))
          (declShp T_d ss) (declCk T_d sks)
          (fun a => (declCa T_d sks as a).map Sum.inr)
          (fun a => (declTy T_d ss σs a).map Sum.inr)
          fun _ _ => default)⟩ := by
  simp [declAltsEx]

theorem declAltsEx_inst (T_d : TypeDecl) (ss : List Shape) (sks : List Ty) (a₀ : A) (as : List A)
    (σs : List (Share A BCLeaf Shape)) {n : Nat} (hn : n < T_d.constructors.length)
    (γs : Fin (T_d.constructors[n]).exists.length → A) :
    (⟨n, T_d.constructors[n].exists.length,
        T_d.constructors[n].types.map (shareR
          (declLftEx T_d T_d.constructors[n] a₀ (as.take (as.length - declCodeLen sks)))
          (declShp T_d ss) (declCk T_d sks)
          (fun a => (declCa T_d sks as a).map Sum.inr)
          (fun a => (declTy T_d ss σs a).map Sum.inr)
          fun _ _ => default)⟩ : NomAlt A BCLeaf Shape).inst γs =
      (T_d.constructors[n]).types.map (shareR
        (declLftExists T_d T_d.constructors[n] a₀ (as.take (as.length - declCodeLen sks)) γs)
        (declShp T_d ss) (declCk T_d sks) (declCa T_d sks as) (declTy T_d ss σs) fun _ _ => default) := by
  simp only [NomAlt.inst, List.map_map]
  refine List.map_congr_left fun υ _ => ?_
  change (shareR (declLftEx T_d T_d.constructors[n] a₀ (as.take (as.length - declCodeLen sks)))
      (declShp T_d ss) (declCk T_d sks)
      (fun a => (declCa T_d sks as a).map Sum.inr)
      (fun a => (declTy T_d ss σs a).map Sum.inr)
      (fun _ _ => default) υ).map (Sum.elim γs id) = _
  refine (shareR_map (g := Sum.elim γs id) (fun x => ?_) (fun a => ?_) (fun a => ?_) υ).symm
  · exact (elim_declLftEx T_d T_d.constructors[n] a₀ (as.take (as.length - declCodeLen sks)) γs x).symm
  · simp [List.map_map]
  · simp [Share.map_comp]

theorem declAltsEx_allZero_iff (T_d : TypeDecl) (ss : List Shape) (sks : List Ty) (a₀ : A) (as : List A)
    (σs : List (Share A BCLeaf Shape)) :
    NomAlt.allZero (declAltsEx T_d ss sks a₀ as σs) = true ↔ ∀ C ∈ T_d.constructors, C.exists = [] := by
  rw [NomAlt.allZero_iff]
  constructor
  · intro h C hC
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hC
    have hm : (declAltsEx T_d ss sks a₀ as σs)[n]'(by simp [declAltsEx, hn]) ∈ declAltsEx T_d ss sks a₀ as σs :=
      List.getElem_mem _
    have h0 := h _ hm
    simp only [declAltsEx, List.getElem_mapIdx] at h0
    exact List.eq_nil_of_length_eq_zero h0
  · intro h alt halt
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem halt
    have hn' : n < T_d.constructors.length := by simpa [declAltsEx] using hn
    simp only [declAltsEx, List.getElem_mapIdx]
    simp [h _ (List.getElem_mem hn')]

theorem declAltsEx_toPlain_eq (T_d : TypeDecl) (ss : List Shape) (sks : List Ty) (a₀ : A) (as : List A)
    (σs : List (Share A BCLeaf Shape)) (hz : ∀ C ∈ T_d.constructors, C.exists = []) :
    NomAlt.toPlain (declAltsEx T_d ss sks a₀ as σs) = declAlts T_d ss sks a₀ as σs := by
  have hgen : ∀ (k : Nat) (cs : List Constructor), (∀ C ∈ cs, C.exists = []) →
      NomAlt.toPlain (cs.mapIdx fun i C =>
        (⟨k + i, C.exists.length,
          C.types.map (shareR (declLftEx T_d C a₀ (as.take (as.length - declCodeLen sks)))
            (declShp T_d ss) (declCk T_d sks)
            (fun a => (declCa T_d sks as a).map Sum.inr)
            (fun a => (declTy T_d ss σs a).map Sum.inr)
            fun _ _ => default)⟩ : NomAlt A BCLeaf Shape)) =
      cs.mapIdx fun i C =>
        (k + i, C.types.map (shareR (declLft T_d a₀ (as.take (as.length - declCodeLen sks)))
          (declShp T_d ss) (declCk T_d sks) (declCa T_d sks as) (declTy T_d ss σs) fun _ _ => default)) := by
    intro k cs
    induction cs generalizing k with
    | nil => intro _; rfl
    | cons C cs ih =>
      intro hcs
      have h0 : C.exists.length = 0 := by simp [hcs C (List.mem_cons_self ..)]
      simp only [List.mapIdx_cons, NomAlt.toPlain, List.filterMap_cons, h0, ↓reduceDIte, List.cons.injEq]
      refine ⟨?_, ?_⟩
      · simp only [Prod.mk.injEq, true_and, NomAlt.inst0, NomAlt.inst, List.map_map]
        refine List.map_congr_left fun υ _ => ?_
        let γ0 : Fin C.exists.length → A := fun i => (h0 ▸ i).elim0
        change (shareR (declLftEx T_d C a₀ (as.take (as.length - declCodeLen sks)))
            (declShp T_d ss) (declCk T_d sks)
            (fun a => (declCa T_d sks as a).map Sum.inr)
            (fun a => (declTy T_d ss σs a).map Sum.inr)
            (fun _ _ => default) υ).map (Sum.elim γ0 id) = _
        refine (shareR_map (g := Sum.elim γ0 id) (fun x => ?_) (fun a => ?_) (fun a => ?_) υ).symm
        · exact (elim_declLftEx T_d C a₀ (as.take (as.length - declCodeLen sks)) γ0 x).trans
            (declLftExists_zero T_d C h0 a₀ (as.take (as.length - declCodeLen sks)) γ0 x) |>.symm
        · simp [List.map_map]
        · simp [Share.map_comp]
      · have h1 : ∀ i : Nat, k + (i + 1) = (k + 1) + i := fun i => by omega
        have hL : List.mapIdx (fun i C' =>
            (⟨k + (i + 1), C'.exists.length,
              C'.types.map (shareR (declLftEx T_d C' a₀ (as.take (as.length - declCodeLen sks)))
                (declShp T_d ss) (declCk T_d sks)
                (fun a => (declCa T_d sks as a).map Sum.inr)
                (fun a => (declTy T_d ss σs a).map Sum.inr)
                fun _ _ => default)⟩ : NomAlt A BCLeaf Shape)) cs =
          List.mapIdx (fun i C' =>
            (⟨(k + 1) + i, C'.exists.length,
              C'.types.map (shareR (declLftEx T_d C' a₀ (as.take (as.length - declCodeLen sks)))
                (declShp T_d ss) (declCk T_d sks)
                (fun a => (declCa T_d sks as a).map Sum.inr)
                (fun a => (declTy T_d ss σs a).map Sum.inr)
                fun _ _ => default)⟩ : NomAlt A BCLeaf Shape)) cs := by
          refine List.ext_getElem (by simp) fun i _ _ => by simp [h1 i]
        have hR : List.mapIdx (fun i C' =>
            (k + (i + 1), C'.types.map (shareR (declLft T_d a₀ (as.take (as.length - declCodeLen sks)))
              (declShp T_d ss) (declCk T_d sks) (declCa T_d sks as) (declTy T_d ss σs) fun _ _ => default))) cs =
          List.mapIdx (fun i C' =>
            ((k + 1) + i, C'.types.map (shareR (declLft T_d a₀ (as.take (as.length - declCodeLen sks)))
              (declShp T_d ss) (declCk T_d sks) (declCa T_d sks as) (declTy T_d ss σs) fun _ _ => default))) cs := by
          refine List.ext_getElem (by simp) fun i _ _ => by simp [h1 i]
        rw [hL, hR]
        exact ih (k + 1) fun C' hC' => hcs C' (List.mem_cons_of_mem _ hC')
  simpa [declAltsEx, declAlts] using hgen 0 T_d.constructors hz

theorem declAltsEx_map {A' : Type} (ρ : A → A') (T_d : TypeDecl) (ss : List Shape) (sks : List Ty) (a₀ : A)
    (as : List A) (σs : List (Share A BCLeaf Shape)) :
    declAltsEx T_d ss sks (ρ a₀) (as.map ρ) (σs.map (Share.map ρ)) =
      (declAltsEx T_d ss sks a₀ as σs).map (NomAlt.map ρ) := by
  unfold declAltsEx
  refine List.ext_getElem (by simp) fun n h₁ h₂ => ?_
  simp only [List.getElem_mapIdx, List.getElem_map]
  refine congrArg (NomAlt.mk n T_d.constructors[n].exists.length) ?_
  simp only [List.map_map]
  refine List.map_congr_left fun υ _ => shareR_map (g := Sum.map id ρ) (fun x => ?_) (fun a => ?_) (fun a => ?_) υ
  · rcases x with _ | β
    · rfl
    · simp only [declLftEx, List.length_map, ← List.map_take]
      cases T_d.lftIdx β with
      | some i =>
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (List.take _ as)[i]? <;> rfl
      | none =>
        cases T_d.constructors[n].exIdx β with
        | none => rfl
        | some l => dsimp only; split_ifs <;> rfl
  · simp only [declCa, List.length_map]
    split
    · rw [← List.map_drop, List.blocks_map]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.map_map]
      rename_i j _; cases (List.blocks _ _)[j]? <;> simp [Function.comp_def]
    · simp
  · simp only [declTy]
    split
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Share.map_comp]
      rename_i j _; cases σs[j]? with
      | none => simp [Share.map_none]
      | some σ =>
        simp only [Option.map_some, Option.getD_some, Share.map_comp]
        rfl
    · simp [Share.map_none]

theorem nomUnfoldEx_map [Adts] {A' : Type} (ρ : A → A') (b : Shape) (k : BCLeaf) (as : List A)
    (σs : List (Share A BCLeaf Shape)) :
    nomUnfoldEx b k (as.map ρ) (σs.map (Share.map ρ)) = (nomUnfoldEx b k as σs).map (NomAlt.map ρ) := by
  rcases b with _ | _ | _ | _ | _ | _ | ⟨T, ss⟩ | _ <;> rcases as with _ | ⟨a₀, as⟩ <;> try rfl
  simp only [nomUnfoldEx, List.map_cons]
  split <;> [exact declAltsEx_map ρ _ _ _ _ _ _; rfl]

/-- One unfolding of `T⟨a₀ :: as, σs⟩` at the code `.adt T ss`: its declaration's constructors (legacy plain form). -/
def nomUnfold [Adts] : Shape → BCLeaf → List A → List (Share A BCLeaf Shape) →
    List (Nat × List (Share A BCLeaf Shape))
  | .adt T ss, k, a₀ :: as, σs => match Adts.decl T with
    | some T_d => declAlts T_d ss k.argSks a₀ as σs
    | none => []
  | _, _, _, _ => []

theorem declAlts_map {A' : Type} (ρ : A → A') (T_d : TypeDecl) (ss : List Shape) (sks : List Ty) (a₀ : A)
    (as : List A) (σs : List (Share A BCLeaf Shape)) :
    declAlts T_d ss sks (ρ a₀) (as.map ρ) (σs.map (Share.map ρ)) =
      (declAlts T_d ss sks a₀ as σs).map fun a => (a.1, a.2.map (Share.map ρ)) := by
  unfold declAlts
  refine List.ext_getElem (by simp) fun n h₁ h₂ => ?_
  simp only [List.getElem_mapIdx, List.getElem_map, List.map_map, Prod.mk.injEq, true_and]
  refine List.map_congr_left fun υ _ => shareR_map (fun x => ?_) (fun a => ?_) (fun a => ?_) υ
  · rcases x with _ | β
    · rfl
    · simp only [declLft, List.length_map, ← List.map_take]; split
      · rename_i i _; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases (List.take _ as)[i]? <;> rfl
      · rfl
  · simp only [declCa, List.length_map]; split
    · rw [← List.map_drop, List.blocks_map]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      rename_i j _; cases (List.blocks _ _)[j]? <;> simp
    · simp
  · simp only [declTy]; split
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      rename_i j _; cases σs[j]? <;> simp
    · simp

theorem nomUnfold_map [Adts] {A' : Type} (ρ : A → A') (b : Shape) (k : BCLeaf) (as : List A)
    (σs : List (Share A BCLeaf Shape)) :
    nomUnfold b k (as.map ρ) (σs.map (Share.map ρ)) = (nomUnfold b k as σs).map fun a => (a.1, a.2.map (Share.map ρ)) := by
  rcases b with _ | _ | _ | _ | _ | _ | ⟨T, ss⟩ | _ <;> rcases as with _ | ⟨a₀, as⟩ <;> try rfl
  simp only [nomUnfold, List.map_cons]
  split <;> [exact declAlts_map ρ _ _ _ _ _ _; rfl]

end Unfold

/-- The value types of BC: a literal type or a pointer type, whose layout is that of its type; a declared type
    unfolds to the constructors of its declaration. -/
instance FromBC.instLeafBC [Adts] : Leaf BCLeaf Shape where
  lay
    | .lit l => .ofShape (Ty.lit l).shape
    | .fn s => .ofShape s
    | .item _ _ => .ofShape (Ty.tuple []).shape
    | .ty _ sh => .ofShape sh
    | .args _ => .ofShape (Ty.tuple []).shape
  unfoldEx := nomUnfoldEx
  unfoldEx_map := nomUnfoldEx_map
  isRef | .box _ => false | _ => true

@[simp] theorem FromBC.isRef_box [Adts] (s : Shape) : Leaf.isRef (K := BCLeaf) (Shape.box s) = false := rfl
@[simp] theorem FromBC.isRef_shrBorrow [Adts] (s : Shape) : Leaf.isRef (K := BCLeaf) (Shape.shrBorrow s) = true := rfl
@[simp] theorem FromBC.isRef_mutBorrow [Adts] (s s' : Shape) :
    Leaf.isRef (K := BCLeaf) (Shape.mutBorrow s s') = true := rfl

end BorrowCheck.BL
