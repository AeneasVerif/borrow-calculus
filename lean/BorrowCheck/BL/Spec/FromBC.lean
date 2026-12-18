module

public import BorrowCheck.BL.Spec.Congr
public import BorrowCheck.BL.Spec.Nominal
public import BorrowCheck.BL.Spec.FnCode
public import BorrowCheck.BC.Proofs.Lifetime
public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.Shapes
public import BorrowCheck.BL.Spec.Adts
public import BorrowCheck.BC.Proofs.OpenClose

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL

open Worlds (dead)

section Generic

theorem forall₂_of_getElem {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (hl : l₁.length = l₂.length) (h : ∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), R l₁[i] l₂[i]) :
    List.Forall₂ R l₁ l₂ :=
  List.forall₂_of_length_eq_of_get hl fun i h₁ h₂ => by simpa using h i h₁ h₂

end Generic

open BorrowCheck.BC (Shape)

namespace FromBC

open BorrowCheck.BC

/-! ### The frame of lifetime contexts -/

variable {Γ Γ' : LftCtx} {α β : Option Lifetime}

theorem killOpt_live_inv (h : LftLe (Γ.killOpt α) β γ) (hl : LftLiveOpt (Γ.killOpt α) β) :
    LftLe Γ β γ := by
  cases α
  exacts [h, h.killSet_live_inv hl]

/-! ### The core fragment and its translation -/

def layoutOf (τ : Ty) : Layout Shape := .ofShape τ.shape

theorem layoutOf_eq_iff {τ τ' : Ty} : layoutOf τ = layoutOf τ' ↔ τ.shape = τ'.shape :=
  Layout.ofShape_injective.eq_iff

theorem layoutOf_eq_of_compat {D} {τ τ' : Ty} (h : Compat D τ τ') : layoutOf τ = layoutOf τ' :=
  layoutOf_eq_iff.2 h.toShape

theorem layoutOf_lit_val (c : Literal.Val) : layoutOf (.lit (.val c)) = layoutOf (.lit c.ty) := by
  cases c <;> simp [layoutOf, Ty.shape, Literal.Ty.shape, Literal.Val.ty]

variable [Adts]

/-- A singleton is below the base type of its value; a pointer type is known by its shape. -/
def BCLeaf.leAll : BCLeaf → BCLeaf → Prop
  | .lit l, .lit l' => l = l' ∨ ∃ c : Literal.Val, l = .val c ∧ l' = c.ty
  | .fn s, .fn s' => s = s'
  | .item g shs, .item g' shs' => g = g' ∧ shs = shs'
  | .ty sk sh, .ty sk' sh' => sk = sk' ∧ sh = sh'
  | .args sks, .args sks' => sks = sks'
  | _, _ => False

theorem BCLeaf.leAll_refl : ∀ k : BCLeaf, BCLeaf.leAll k k
  | .lit _ => .inl rfl
  | .fn _ => rfl
  | .item _ _ => ⟨rfl, rfl⟩
  | .ty _ _ => ⟨rfl, rfl⟩
  | .args _ => rfl

theorem BCLeaf.leAll_trans {k₁ k₂ k₃ : BCLeaf} (h₁ : BCLeaf.leAll k₁ k₂) (h₂ : BCLeaf.leAll k₂ k₃) :
    BCLeaf.leAll k₁ k₃ := by
  cases k₁ <;> cases k₂ <;> simp only [BCLeaf.leAll] at h₁ <;> cases k₃ <;> simp only [BCLeaf.leAll] at h₂ ⊢
  case lit.lit.lit =>
    rcases h₁ with rfl | ⟨c, rfl, rfl⟩ <;> rcases h₂ with rfl | ⟨c', h, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨c', h, rfl⟩
    · exact .inr ⟨c, rfl, rfl⟩
    · cases c <;> cases h
  case item.item.item => exact ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  case ty.ty.ty => exact ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  all_goals exact h₁.trans h₂

theorem BCLeaf.leAll_lay {k k' : BCLeaf} (h : BCLeaf.leAll k k') : Leaf.lay k = Leaf.lay k' := by
  cases k <;> cases k' <;> simp only [BCLeaf.leAll] at h
  case lit.lit =>
    rcases h with rfl | ⟨c, rfl, rfl⟩
    · rfl
    · exact layoutOf_lit_val c
  case item.item => rfl
  case ty.ty => simp only [Leaf.lay]; rw [h.2]
  all_goals rw [show _ = _ from h]

/-- The order does not depend on the world. -/
noncomputable instance instLeafLeBC {W : Type*} {A : Type} [Worlds W A] : LeafLe W BCLeaf where
  le _ := BCLeaf.leAll
  refl _ := BCLeaf.leAll_refl
  trans := BCLeaf.leAll_trans
  mono _ h := h
  lay_eq := BCLeaf.leAll_lay
  serves := servesBC
  serves_atoms := servesBC_atoms
  serves_dec _ _ _ _ _ := Classical.dec _
  incl_dec _ _ _ _ _ := Classical.dec _

theorem lit_le_iff {W : Type*} {A : Type} [Worlds W A] {w : W} {k k' : Literal.Ty} :
    LeafLe.le w (BCLeaf.lit k) (.lit k') ↔ k = k' ∨ ∃ c : Literal.Val, k = .val c ∧ k' = c.ty := Iff.rfl

mutual
/-- The share of a type, an instance `T⟨αs, τs⟩` being given by `f`. -/
def shareWith (f : String → List (Option LftVar) → List Ty → Share (Option Lifetime) BCLeaf Shape) :
    Ty → Share (Option Lifetime) BCLeaf Shape
  | .lit l => .val (.lit l)
  | .tuple τs => .tuple (shareWiths f τs)
  | .box τ => .ptr (.box τ.shape) (shareWith f τ)
  | .mutLoan α τ => .life .none (LftVar.toFree? α) (shareWith f τ)
  | .mutBorrow α τ_p τ_c =>
      .ptr (.mutBorrow τ_p.shape τ_c.shape)
        (.life (.edit (shareWith f τ_c) (shareWith f τ_p)) (LftVar.toFree? α) (.none (layoutOf τ_c)))
  | .resBorrow α τ_p β τ_f =>
      .ptr (.mutBorrow τ_f.shape τ_p.shape) (.life .none (LftVar.toFree? α)
        (.life (.edit (shareWith f τ_p) (shareWith f τ_f)) (LftVar.toFree? β) (.none (layoutOf τ_p))))
  | .resLoan α τ_p τ_c β τ_f =>
      if τ_c.shape = τ_f.shape then
        .life (.edit (shareWith f τ_c) (shareWith f τ_p)) (LftVar.toFree? α)
          (.life .none (LftVar.toFree? β) (shareWith f τ_f))
      else .none (layoutOf τ_c)
  | .shrLoan α τ => .life .show (LftVar.toFree? α) (shareWith f τ)
  | .shrBorrow α τ =>
      .ptr (.shrBorrow τ.shape) (.life (.read (shareWith f τ)) (LftVar.toFree? α) (.none (layoutOf τ)))
  | .bot τ => .empty (layoutOf τ)
  | .cons T n τs υs => .con (.adt T (τs.map Ty.shape)) n (shareWiths f υs)
  | .variants T τs V => .variant (.adt T (τs.map Ty.shape)) (shareWithVariants f 0 V)
  | .adt T αs τs => f T αs τs
  | τ => .none (layoutOf τ)

def shareWiths (f : String → List (Option LftVar) → List Ty → Share (Option Lifetime) BCLeaf Shape) :
    List Ty → List (Share (Option Lifetime) BCLeaf Shape)
  | [] => []
  | τ :: τs => shareWith f τ :: shareWiths f τs

def shareWithVariants (f : String → List (Option LftVar) → List Ty → Share (Option Lifetime) BCLeaf Shape)
    (n : Nat) : List (Option (List Ty)) → List (Nat × List (Share (Option Lifetime) BCLeaf Shape))
  | [] => []
  | none :: V => shareWithVariants f (n + 1) V
  | some υs :: V => (n, shareWiths f υs) :: shareWithVariants f (n + 1) V
end

/-- The share of a folded type, its fields given by `g`: the variant of all its constructors. -/
def adtShare (g : Ty → Share (Option Lifetime) BCLeaf Shape) (T : String) (αs : List (Option LftVar))
    (τs : List Ty) : Share (Option Lifetime) BCLeaf Shape :=
  match Adts.ctors T αs τs with
  | some cs => .variant (.adt T (τs.map Ty.shape)) (cs.mapIdx fun n fs => (n, fs.map g))
  | none => .none (layoutOf (.adt T αs τs))

/-- The share with `k` unfoldings of folded types. -/
def shareOfN : Nat → Ty → Share (Option Lifetime) BCLeaf Shape
  | 0 => shareWith fun T αs τs => .none (layoutOf (.adt T αs τs))
  | k + 1 => shareWith (adtShare (shareOfN k))

/-- The share of a type: enough unfoldings for its depth. -/
def shareOf (τ : Ty) : Share (Option Lifetime) BCLeaf Shape := shareOfN (τ.depth + 1) τ

section Eqns
variable {τ τ_p τ_c : Ty} {τs : List Ty} {l : Literal.Ty}

private theorem shareOf_un {τ : Ty} {k : Nat} (hk : k = τ.depth + 1) :
    shareOf τ = shareOfN k τ := by subst hk; rfl

private theorem shareOfN_succ (k : Nat) : shareOfN (k + 1) = shareWith (adtShare (shareOfN k)) := rfl

@[simp] theorem toFree?_do : LftVar.toFree? (do let a ← α; pure (LftVar.free a)) = α := by
  cases α <;> rfl
@[simp] theorem shareOf_bot : shareOf (.bot τ) = .empty (layoutOf τ) := by
  rw [shareOf_un rfl, shareOfN_succ]; rfl
end Eqns

/-- The declarations read by the nominal unfolding, and the declaration context, are those of `D`. -/
class AdtsDecls (D : DeclCtx) [Adts] : Prop where
  decl_eq : ∀ T, Adts.decl T = D.types.find? (·.name = T)
  decls_eq : Adts.decls = D

theorem AdtsDecls.decl_of {D : DeclCtx} [AdtsDecls D] {T : String} {T_d : TypeDecl} (h : D.HasTypeDecl T T_d) :
    Adts.decl T = some T_d := (AdtsDecls.decl_eq T).trans h

instance AdtsDecls.ofDeclsNom (D : DeclCtx) : @AdtsDecls D (Adts.ofDeclsNom D) := @AdtsDecls.mk D (Adts.ofDeclsNom D) (fun _ => rfl) rfl

theorem getElem_fieldTypes {T_d : TypeDecl} {n : Nat} {αs : List (Option Lifetime)} {τs : List Ty} {k : Nat}
    (hk : k < (T_d.fieldTypes n αs τs).length) (hk' : k < (T_d.ctor n).fields.length) :
    (T_d.fieldTypes n αs τs)[k] = Ty.subst (T_d.substParams αs τs) (T_d.ctor n).fields[k] := by
  simp [TypeDecl.fieldTypes, Constructor.types]

theorem shapes_eq {τs τs' : List Ty} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), τs[i].shape = τs'[i].shape) :
    τs.map Ty.shape = τs'.map Ty.shape :=
  List.ext_getElem (by simpa using hlen) fun i h₁ _ => by simpa using h i (by simpa using h₁)

/-! ### Worlds that model a lifetime context -/

section Models
variable {W : Type*} {A : Type} [Worlds W A]

variable {ρ : Option Lifetime → A} {w v : W}

theorem Models.killOpt (h : Models ρ Γ w) (hv : w ≤ v) (hβ : Worlds.dead v (ρ β)) :
    Models ρ (Γ.killOpt β) v := by
  have hd : ∀ {α}, LftDead (Γ.killOpt β) α → Worlds.dead v (ρ α) := fun {α} hα => by
    by_cases h' : LftDead Γ α
    · exact Worlds.dead_mono hv (h.dead h')
    obtain ⟨a, rfl, ha⟩ := LftLiveOpt.iff_exists.1 (LftLiveOpt.of_not_dead h')
    exact h.le (LftLive.le_of_not_live_kill ha hα.not_live) v hv hβ
  refine ⟨fun {α γ} hl u hu hγ => ?_, hd⟩
  by_cases h' : LftDead (Γ.killOpt β) α
  · exact Worlds.dead_mono hu (hd h')
  · exact h.le (killOpt_live_inv hl (LftLiveOpt.of_not_dead h')) u (hv.trans hu) hγ

end Models

section EndSound
variable {W : Type*} {A : Type} [Worlds W A] {ρ : Option Lifetime → A} {w : W}

theorem Models.endLft {Γ : LftCtx} (hm : Models ρ Γ w) (α : Option Lifetime) :
    ∀ v, w ≤ v → (Worlds.dead v (ρ (Γ.endLft α)) ↔ Worlds.dead v (ρ α)) := fun v hv => by
  unfold LftCtx.endLft
  split_ifs with h
  · exact iff_of_true (Worlds.dead_mono hv (hm.dead (.emptyDead rfl))) (Worlds.dead_mono hv (hm.dead h))
  · exact Iff.rfl

end EndSound

/-! ### The atoms seen by a core type -/

section Atoms
variable {B : Type} {ρ ρ' : Option Lifetime → B} {Γ : LftCtx}

theorem Ty.lifetimes_of_validLifetimes {τ : Ty} (h : Ty.ValidLifetimes Γ τ) : ∀ α ∈ τ.lifetimes, α ∈ Γ.live :=
  fun α hα => by
    have := (Ty.allLifetimes_iff_lifetimes (.inl rfl) (fun _ => trivial) τ).1 h α hα
    simpa [LftValid, LftVar.toFree?, LftLiveOpt] using this

end Atoms

end FromBC

end BorrowCheck.BL
