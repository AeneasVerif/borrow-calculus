module

public import BorrowCheck.BL.Spec.World
public import BorrowCheck.BL.Spec.Syntax
public import Mathlib.Order.FixedPoints

@[expose] public section

namespace BorrowCheck.BL

universe u v w x

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A]

open Worlds (dead)

abbrev Rel (W : Type u) (A : Type v) (K : Type x) (B : Type w) :=
  W → Share A K B → Share A K B → Prop

section Forall₂
variable {α β γ : Type*} {R S T : α → β → Prop}

theorem forall₂_imp_mem : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
    (∀ a ∈ l₁, ∀ b ∈ l₂, R a b → S a b) → List.Forall₂ S l₁ l₂
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, .cons h t, H =>
    .cons (H _ (by simp) _ (by simp) h)
      (forall₂_imp_mem t fun a ha b hb => H a (by simp [ha]) b (by simp [hb]))

theorem forall₂_getElem? {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) {i : Nat} {a : α}
    (e : l₁[i]? = some a) : ∃ b, l₂[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at e
  | cons h _ ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at e; subst e; exact ⟨_, rfl, h⟩
    | succ i => simpa using ih (by simpa using e)

theorem forall₂_trans_mem {S : β → γ → Prop} {T : α → γ → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} {l₃ : List γ},
      List.Forall₂ R l₁ l₂ → List.Forall₂ S l₂ l₃ →
      (∀ a ∈ l₁, ∀ b ∈ l₂, ∀ c ∈ l₃, R a b → S b c → T a c) →
      List.Forall₂ T l₁ l₃
  | [], [], [], _, _, _ => .nil
  | _ :: _, _ :: _, _ :: _, .cons h t, .cons h' t', H =>
    .cons (H _ (by simp) _ (by simp) _ (by simp) h h')
      (forall₂_trans_mem t t' fun a ha b hb c hc =>
        H a (by simp [ha]) b (by simp [hb]) c (by simp [hc]))

theorem forall₂_refl_mem {R : α → α → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, R a a) → List.Forall₂ R l l
  | [], _ => .nil
  | _ :: _, H => .cons (H _ (by simp)) (forall₂_refl_mem fun a ha => H a (by simp [ha]))

theorem forall₂_imp_left {P : α → Prop} {Q : β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      (∀ a ∈ l₁, ∀ b ∈ l₂, R a b → Q b → P a) →
    (∀ b ∈ l₂, Q b) → ∀ a ∈ l₁, P a
  | [], [], _, _, _ => by simp
  | _ :: _, _ :: _, .cons h t, H, hq => by
    simp only [List.mem_cons, forall_eq_or_imp] at hq ⊢
    exact ⟨H _ (by simp) _ (by simp) h hq.1,
      forall₂_imp_left t (fun a ha b hb => H a (by simp [ha]) b (by simp [hb])) hq.2⟩

def decForall₂ [∀ a b, Decidable (R a b)] :
    ∀ l₁ l₂, Decidable (List.Forall₂ R l₁ l₂)
  | [], [] => isTrue .nil
  | a :: l₁, b :: l₂ =>
    have := decForall₂ l₁ l₂
    decidable_of_iff (R a b ∧ List.Forall₂ R l₁ l₂) List.forall₂_cons.symm
  | [], _ :: _ => isFalse (by simp)
  | _ :: _, [] => isFalse (by simp)

instance [∀ a b, Decidable (R a b)] (l₁ l₂) : Decidable (List.Forall₂ R l₁ l₂) :=
  decForall₂ l₁ l₂

end Forall₂

section Chain
variable {S : Type*}

/-- `Chain R H C P`: `C ⇢ P` is derivable from `R` and the arrows of `H` (the preorder they generate). -/
inductive Chain (R : S → S → Prop) (H : Set (S × S)) : S → S → Prop
  | base {C P : S} : R C P → Chain R H C P
  | step {C C' P' P : S} : R C C' → (C', P') ∈ H → Chain R H P' P → Chain R H C P

namespace Chain
variable {R R' : S → S → Prop} {H K : Set (S × S)} {x y z : S}

theorem imp_of (p : S → Prop) (hR : ∀ x y, p x → p y → R x y → R' x y)
    (hH : ∀ o ∈ H, p o.1 ∧ p o.2) (h : Chain R H x y) (hx : p x) (hy : p y) : Chain R' H x y := by
  induction h with
  | base r => exact base (hR _ _ hx hy r)
  | step r hm _ ih => exact step (hR _ _ hx (hH _ hm).1 r) hm (ih (hH _ hm).2 hy)

theorem mono_rel (hR : ∀ x y, R x y → R' x y) (h : Chain R H x y) : Chain R' H x y :=
  imp_of (fun _ => True) (fun x y _ _ => hR x y) (fun _ _ => ⟨trivial, trivial⟩) h trivial trivial

theorem mono (hHK : ∀ o ∈ H, o ∈ K) (h : Chain R H x y) : Chain R K x y := by
  induction h with
  | base r => exact base r
  | step r hm _ ih => exact step r (hHK _ hm) ih

variable (ht : ∀ {x y z}, R x y → R y z → R x z)
include ht

theorem head (r : R x y) (h : Chain R H y z) : Chain R H x z := by
  cases h with
  | base r' => exact base (ht r r')
  | step r' hm h' => exact step (ht r r') hm h'

theorem trans (h₁ : Chain R H x y) (h₂ : Chain R H y z) : Chain R H x z := by
  induction h₁ with
  | base r => exact head ht r h₂
  | step r hm _ ih => exact step r hm (ih h₂)

/-- `Chain R` is a closure: arrows derivable from `K` may be used as arrows. -/
theorem closure (hK : ∀ o ∈ H, Chain R K o.1 o.2) (h : Chain R H x y) : Chain R K x y := by
  induction h with
  | base r => exact base r
  | step r hm _ ih => exact trans ht (head ht r (hK _ hm)) ih

end Chain

theorem Chain.of_mem {R : S → S → Prop} {H : Set (S × S)} (hr : ∀ x, R x x) {o : S × S} (ho : o ∈ H) :
    Chain R H o.1 o.2 :=
  .step (hr _) ho (.base (hr _))

end Chain

def Share.isNone : Share A K B → Bool
  | .none _ => true
  | _ => false

@[simp] theorem Share.isNone_none {L : Layout B} : (Share.none L : Share A K B).isNone = true := rfl
@[simp] theorem Share.isNone_life {π : Access A K B} {a : A} {σ : Share A K B} :
    (Share.life π a σ).isNone = false := rfl
@[simp] theorem Share.isNone_ptr {b : B} {σ : Share A K B} : (Share.ptr b σ).isNone = false := rfl
@[simp] theorem Share.isNone_pin {x : Nat} {σ : Share A K B} : (Share.pin x σ).isNone = false := rfl
@[simp] theorem Share.isNone_ex {as : List A} {σ : Share A K B} : (Share.ex as σ).isNone = false := rfl

inductive GStep | tup (i : Nat) | alt (n j : Nat) | content
  deriving DecidableEq

/-- The alternatives a position sits under: for each variant node above it, the node's path and the tag. -/
abbrev Guard := List (List GStep × Nat)

def Guard.push (s : GStep) (g : Guard) : Guard := g.map fun x => (s :: x.1, x.2)

section Dues
variable [Leaf K B]

/-- `σ.Due d o`: `o` is the pair (content, promise) of a borrow whose atom is dead when `d` holds the dead
    atoms, at a position settlement visits. -/
inductive Share.Due (d : A → Bool) : Share A K B → Share A K B × Share A K B → Prop
  | tuple {σs : List (Share A K B)} {σ o} : σ ∈ σs → Due d σ o → Due d (.tuple σs) o
  | variant {b : B} {alts : List (Nat × List (Share A K B))} {a σ o} :
      a ∈ alts → σ ∈ a.2 → Due d σ o → Due d (.variant b alts) o
  | ptr {b : B} {σ o} : Due d σ o → Due d (.ptr b σ) o
  | pin {x : Nat} {σ o} : Due d σ o → Due d (.pin x σ) o
  | cont {π : Access A K B} {a : A} {σ o} : Due d σ o → Due d (.life π a σ) o
  | here {C P : Share A K B} {a : A} {σ} : d a → Due d (.life (.edit C P) a σ) (C, P)
  | hereTop {C P : Share A K B} {a : A} {σ} : d a → σ.isNone = false →
      Due d (.life (.edit C P) a σ) (C, .none C.layout)
  | content {C P : Share A K B} {a : A} {σ o} : Due d C o → Due d (.life (.edit C P) a σ) o
  | ex {as : List A} {σ o} : Due d σ o → Due d (.ex as σ) o
  | nom {b : B} {kc : K} {as : List A} {σs : List (Share A K B)} {alt : NomAlt A K B}
      {γs : Fin alt.exCount → A} {σ o} :
      alt ∈ Leaf.unfoldEx b kc as σs → σ ∈ alt.inst γs → Due d σ o → Due d (.nom b kc as σs) o

/-- The dues of a share. -/
def Share.dues (d : A → Bool) (σ : Share A K B) : Set (Share A K B × Share A K B) := {o | σ.Due d o}

/-- The dues of an access whose atom is dead when `dead` holds; `own` when its continuation is not `none`. -/
def Access.dues (d : A → Bool) (dead own : Bool) : Access A K B → Set (Share A K B × Share A K B)
  | .edit C P => {o | (dead = true ∧ o = (C, P)) ∨ (dead = true ∧ own = true ∧ o = (C, .none C.layout)) ∨
      o ∈ C.dues d}
  | _ => ∅

variable {d : A → Bool} {σ C P : Share A K B} {σs : List (Share A K B)} {π : Access A K B} {a : A} {b : B}
  {L : Layout B} {o : Share A K B × Share A K B} {dd oo : Bool}

namespace Share

@[simp] theorem mem_dues_val {k : K} : o ∈ (val k : Share A K B).dues d ↔ False :=
  ⟨fun h => (by cases h), False.elim⟩
@[simp] theorem mem_dues_empty : o ∈ (empty L : Share A K B).dues d ↔ False :=
  ⟨fun h => (by cases h), False.elim⟩
@[simp] theorem mem_dues_none : o ∈ (none L : Share A K B).dues d ↔ False :=
  ⟨fun h => (by cases h), False.elim⟩
@[simp] theorem mem_dues_fn {n : FnNode K} {as : List A} : o ∈ (fn n as b : Share A K B).dues d ↔ False :=
  ⟨fun h => (by cases h), False.elim⟩
@[simp] theorem mem_dues_tuple : o ∈ (tuple σs).dues d ↔ ∃ σ ∈ σs, o ∈ σ.dues d :=
  ⟨fun h => by cases h with | tuple h₁ h₂ => exact ⟨_, h₁, h₂⟩, fun ⟨_, h₁, h₂⟩ => .tuple h₁ h₂⟩
@[simp] theorem mem_dues_variant {alts : List (Nat × List (Share A K B))} :
    o ∈ (variant b alts).dues d ↔ ∃ a ∈ alts, ∃ σ ∈ a.2, o ∈ σ.dues d :=
  ⟨fun h => by cases h with | variant h₁ h₂ h₃ => exact ⟨_, h₁, _, h₂, h₃⟩,
    fun ⟨_, h₁, _, h₂, h₃⟩ => .variant h₁ h₂ h₃⟩
@[simp] theorem mem_dues_ptr : o ∈ (ptr b σ).dues d ↔ o ∈ σ.dues d :=
  ⟨fun h => by cases h with | ptr h => exact h, .ptr⟩
@[simp] theorem mem_dues_pin {x : Nat} : o ∈ (pin x σ).dues d ↔ o ∈ σ.dues d :=
  ⟨fun h => by cases h with | pin h => exact h, .pin⟩
@[simp] theorem mem_dues_ex {as : List A} : o ∈ (ex as σ).dues d ↔ o ∈ σ.dues d :=
  ⟨fun h => by cases h with | ex h => exact h, .ex⟩
@[simp] theorem mem_dues_life :
    o ∈ (life π a σ).dues d ↔ o ∈ π.dues d (d a) (!σ.isNone) ∨ o ∈ σ.dues d := by
  constructor
  · intro h
    cases h with
    | cont h => exact .inr h
    | here h => exact .inl (.inl ⟨h, rfl⟩)
    | hereTop h hn => exact .inl (.inr (.inl ⟨h, by simp [hn], rfl⟩))
    | content h => exact .inl (.inr (.inr h))
  · rintro (h | h)
    · cases π with
      | edit C P =>
        rcases h with ⟨h, rfl⟩ | ⟨h, hn, rfl⟩ | h
        · exact .here h
        · exact .hereTop h (by simpa using hn)
        · exact .content h
      | _ => exact absurd h (Set.notMem_empty _)
    · exact .cont h

@[simp] theorem dues_val {k : K} : (val k : Share A K B).dues d = ∅ := Set.ext fun _ => mem_dues_val
@[simp] theorem dues_empty : (empty L : Share A K B).dues d = ∅ := Set.ext fun _ => mem_dues_empty
@[simp] theorem dues_none : (none L : Share A K B).dues d = ∅ := Set.ext fun _ => mem_dues_none
@[simp] theorem dues_fn {n : FnNode K} {as : List A} : (fn n as b : Share A K B).dues d = ∅ :=
  Set.ext fun _ => mem_dues_fn
@[simp] theorem dues_ptr : (ptr b σ).dues d = σ.dues d := Set.ext fun _ => mem_dues_ptr
@[simp] theorem dues_pin {x : Nat} : (pin x σ).dues d = σ.dues d := Set.ext fun _ => mem_dues_pin
@[simp] theorem dues_ex {as : List A} : (ex as σ).dues d = σ.dues d := Set.ext fun _ => mem_dues_ex

end Share

@[simp] theorem Access.mem_dues_edit :
    o ∈ (Access.edit C P).dues d dd oo ↔ (dd = true ∧ o = (C, P)) ∨
      (dd = true ∧ oo = true ∧ o = (C, .none C.layout)) ∨ o ∈ C.dues d := Iff.rfl

@[simp] theorem Access.dues_none : (Access.none : Access A K B).dues d dd oo = ∅ := rfl
@[simp] theorem Access.dues_show : (Access.show : Access A K B).dues d dd oo = ∅ := rfl
@[simp] theorem Access.dues_read {T : Share A K B} : (Access.read T).dues d dd oo = ∅ := rfl

theorem Share.nomFree_of_mem_dues {σ : Share A K B} {o} (h : o ∈ σ.dues d) (hn : σ.NomFree) :
    o.1.NomFree ∧ o.2.NomFree := by
  induction h with
  | tuple hm _ ih => simp only [NomFree, nomFree, nomFrees_iff] at hn; exact ih (hn _ hm)
  | variant ha hm _ ih => simp only [NomFree, nomFree, nomFreeAlts_iff] at hn; exact ih (hn _ ha _ hm)
  | ptr _ ih | pin _ ih | ex _ ih => exact ih (by simpa [NomFree, nomFree] using hn)
  | cont _ ih => simp only [NomFree, nomFree, Bool.and_eq_true] at hn; exact ih hn.2
  | here =>
    simp only [NomFree, nomFree, Access.nomFree, Bool.and_eq_true] at hn; exact ⟨hn.1.1, hn.1.2⟩
  | hereTop =>
    simp only [NomFree, nomFree, Access.nomFree, Bool.and_eq_true] at hn; exact ⟨hn.1.1, rfl⟩
  | content _ ih =>
    simp only [NomFree, nomFree, Access.nomFree, Bool.and_eq_true] at hn; exact ih hn.1.1
  | nom => simp [NomFree, nomFree] at hn

theorem Share.size_dues {σ : Share A K B} {o} (h : o ∈ σ.dues d) (hn : σ.NomFree) :
    o.1.size < σ.size ∧ o.2.size < σ.size := by
  induction h with
  | tuple hm _ ih =>
    simp only [NomFree, nomFree, nomFrees_iff] at hn
    have := ih (hn _ hm); have := size_lt_of_mem hm; omega
  | @variant b' _ _ _ _ ha hm _ ih =>
    simp only [NomFree, nomFree, nomFreeAlts_iff] at hn
    have := ih (hn _ ha _ hm)
    have := size_lt_of_mem_variant (b := b') (show (_, _) ∈ _ from ha) hm; omega
  | ptr _ ih | pin _ ih | ex _ ih => have := ih (by simpa [NomFree, nomFree] using hn); simp only [size]; omega
  | cont _ ih =>
    simp only [NomFree, nomFree, Bool.and_eq_true] at hn; have := ih hn.2; simp only [size]; omega
  | here => simp only [size, Access.size]; omega
  | hereTop => simp only [size, Access.size]; omega
  | content _ ih =>
    simp only [NomFree, nomFree, Access.nomFree, Bool.and_eq_true] at hn
    have := ih hn.1.1; simp only [size, Access.size]; omega
  | nom => simp [NomFree, nomFree] at hn

/-- `σ.DueG d (g, o)`: the due `o` of `σ` with its guard `g`, the alternatives of the variants above it. -/
inductive Share.DueG (d : A → Bool) : Share A K B → Guard × (Share A K B × Share A K B) → Prop
  | tuple {σs : List (Share A K B)} {i : Nat} {σ g o} : σs[i]? = some σ → DueG d σ (g, o) →
      DueG d (.tuple σs) (g.push (.tup i), o)
  | variant {b : B} {alts : List (Nat × List (Share A K B))} {n : Nat} {σs : List (Share A K B)} {j : Nat} {σ g o} :
      (n, σs) ∈ alts → σs[j]? = some σ → DueG d σ (g, o) → DueG d (.variant b alts) (([], n) :: g.push (.alt n j), o)
  | nom {b : B} {kc : K} {as : List A} {ts : List (Share A K B)} {alt : NomAlt A K B}
      {γs : Fin alt.exCount → A} {j : Nat} {σ g o} :
      alt ∈ Leaf.unfoldEx b kc as ts → (alt.inst γs)[j]? = some σ → DueG d σ (g, o) →
      DueG d (.nom b kc as ts) (([], alt.tag) :: g.push (.alt alt.tag j), o)
  | ptr {b : B} {σ x} : DueG d σ x → DueG d (.ptr b σ) x
  | pin {y : Nat} {σ x} : DueG d σ x → DueG d (.pin y σ) x
  | ex {as : List A} {σ x} : DueG d σ x → DueG d (.ex as σ) x
  | cont {π : Access A K B} {a : A} {σ x} : DueG d σ x → DueG d (.life π a σ) x
  | here {C P : Share A K B} {a : A} {σ} : d a → DueG d (.life (.edit C P) a σ) ([], (C, P))
  | hereTop {C P : Share A K B} {a : A} {σ} : d a → σ.isNone = false →
      DueG d (.life (.edit C P) a σ) ([], (C, .none C.layout))
  | content {C P : Share A K B} {a : A} {σ g o} : DueG d C (g, o) →
      DueG d (.life (.edit C P) a σ) (g.push .content, o)

def Share.duesG (d : A → Bool) (σ : Share A K B) : Set (Guard × (Share A K B × Share A K B)) := {x | σ.DueG d x}

/-- The dues of `τ` that sit under a subset of the alternatives `g`. -/
def Share.duesUnder (d : A → Bool) (g : Guard) (τ : Share A K B) : Set (Share A K B × Share A K B) :=
  {o | ∃ g', g' ⊆ g ∧ (g', o) ∈ τ.duesG d}

def Access.duesG (d : A → Bool) (dead own : Bool) : Access A K B → Set (Guard × (Share A K B × Share A K B))
  | .edit C P => {x | (dead = true ∧ x = ([], (C, P))) ∨ (dead = true ∧ own = true ∧ x = ([], (C, .none C.layout))) ∨
      ∃ g, (g, x.2) ∈ C.duesG d ∧ x.1 = g.push .content}
  | _ => ∅

section Guarded
variable {g g' : Guard} {x : Guard × (Share A K B × Share A K B)} {τ : Share A K B} {τs : List (Share A K B)}
  {alts : List (Nat × List (Share A K B))} {n j i : Nat}

theorem Guard.push_subset {s : GStep} {g g' : Guard} (h : g ⊆ g') : g.push s ⊆ g'.push s := by
  intro y hy
  simp only [Guard.push, List.mem_map] at hy ⊢
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨z, h hz, rfl⟩

namespace Share

@[simp] theorem mem_duesG_val {k : K} : x ∈ (val k : Share A K B).duesG d ↔ False := ⟨fun h => (by cases h), False.elim⟩
@[simp] theorem mem_duesG_empty : x ∈ (empty L : Share A K B).duesG d ↔ False := ⟨fun h => (by cases h), False.elim⟩
@[simp] theorem mem_duesG_none : x ∈ (none L : Share A K B).duesG d ↔ False := ⟨fun h => (by cases h), False.elim⟩
@[simp] theorem mem_duesG_fn {nd : FnNode K} {as : List A} : x ∈ (fn nd as b : Share A K B).duesG d ↔ False :=
  ⟨fun h => (by cases h), False.elim⟩
@[simp] theorem mem_duesG_variant : (g, o) ∈ (variant b alts).duesG d ↔
    ∃ (n : Nat) (σs : List (Share A K B)) (j : Nat) (σ : Share A K B) (g' : Guard), (n, σs) ∈ alts ∧
      σs[j]? = some σ ∧ (g', o) ∈ σ.duesG d ∧ g = ([], n) :: g'.push (.alt n j) :=
  ⟨fun h => by cases h with | variant h₁ h₂ h₃ => exact ⟨_, _, _, _, _, h₁, h₂, h₃, rfl⟩,
    fun ⟨_, _, _, _, _, h₁, h₂, h₃, e⟩ => by subst e; exact .variant h₁ h₂ h₃⟩
@[simp] theorem mem_duesG_nom {kc : K} {as : List A} : (g, o) ∈ (nom b kc as σs).duesG d ↔
    ∃ (alt : NomAlt A K B) (γs : Fin alt.exCount → A) (j : Nat) (σ : Share A K B) (g' : Guard),
      alt ∈ Leaf.unfoldEx b kc as σs ∧ (alt.inst γs)[j]? = some σ ∧ (g', o) ∈ σ.duesG d ∧
      g = ([], alt.tag) :: g'.push (.alt alt.tag j) :=
  ⟨fun h => by cases h with | nom h₁ h₂ h₃ => exact ⟨_, _, _, _, _, h₁, h₂, h₃, rfl⟩,
    fun ⟨_, _, _, _, _, h₁, h₂, h₃, e⟩ => by subst e; exact .nom h₁ h₂ h₃⟩
@[simp] theorem mem_duesG_ptr : x ∈ (ptr b σ).duesG d ↔ x ∈ σ.duesG d :=
  ⟨fun h => by cases h with | ptr h => exact h, .ptr⟩
@[simp] theorem mem_duesG_pin {y : Nat} : x ∈ (pin y σ).duesG d ↔ x ∈ σ.duesG d :=
  ⟨fun h => by cases h with | pin h => exact h, .pin⟩
@[simp] theorem mem_duesG_ex {as : List A} : x ∈ (ex as σ).duesG d ↔ x ∈ σ.duesG d :=
  ⟨fun h => by cases h with | ex h => exact h, .ex⟩
@[simp] theorem mem_duesG_life : x ∈ (life π a σ).duesG d ↔ x ∈ π.duesG d (d a) (!σ.isNone) ∨ x ∈ σ.duesG d := by
  obtain ⟨g, o⟩ := x
  constructor
  · intro h
    cases h with
    | cont h => exact .inr h
    | here h => exact .inl (.inl ⟨h, rfl⟩)
    | hereTop h hn => exact .inl (.inr (.inl ⟨h, by simp [hn], rfl⟩))
    | content h => exact .inl (.inr (.inr ⟨_, h, rfl⟩))
  · rintro (h | h)
    · cases π with
      | edit C P =>
        rcases h with ⟨h, e⟩ | ⟨h, hn, e⟩ | ⟨g', h, e⟩
        · cases e; exact .here h
        · cases e; exact .hereTop h (by simpa using hn)
        · cases e; exact .content h
      | _ => exact absurd h (Set.notMem_empty _)
    · exact .cont h

@[simp] theorem duesG_ptr : (ptr b σ).duesG d = σ.duesG d := Set.ext fun _ => mem_duesG_ptr
@[simp] theorem duesG_pin {y : Nat} : (pin y σ).duesG d = σ.duesG d := Set.ext fun _ => mem_duesG_pin
@[simp] theorem duesG_ex {as : List A} : (ex as σ).duesG d = σ.duesG d := Set.ext fun _ => mem_duesG_ex
@[simp] theorem duesG_life : (life π a σ).duesG d = π.duesG d (d a) (!σ.isNone) ∪ σ.duesG d :=
  Set.ext fun _ => mem_duesG_life

theorem DueG.due (h : σ.DueG d x) : σ.Due d x.2 := by
  induction h with
  | tuple hi _ ih => exact .tuple (List.mem_of_getElem? hi) ih
  | variant ha hj _ ih => exact .variant ha (List.mem_of_getElem? hj) ih
  | nom ha hj _ ih => exact .nom ha (List.mem_of_getElem? hj) ih
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | ex _ ih => exact .ex ih
  | cont _ ih => exact .cont ih
  | here h => exact .here h
  | hereTop h hn => exact .hereTop h hn
  | content _ ih => exact .content ih

/-- The bridge: the dues are the guarded dues with their guards forgotten. -/
theorem mem_dues_iff : o ∈ σ.dues d ↔ ∃ g, (g, o) ∈ σ.duesG d := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => DueG.due h⟩
  induction h with
  | tuple hm _ ih =>
    obtain ⟨g, hg⟩ := ih; obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm; exact ⟨_, .tuple hi hg⟩
  | variant ha hm _ ih =>
    obtain ⟨g, hg⟩ := ih; obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm; exact ⟨_, .variant ha hj hg⟩
  | nom ha hm _ ih =>
    obtain ⟨g, hg⟩ := ih; obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm; exact ⟨_, .nom ha hj hg⟩
  | ptr _ ih => obtain ⟨g, hg⟩ := ih; exact ⟨g, .ptr hg⟩
  | pin _ ih => obtain ⟨g, hg⟩ := ih; exact ⟨g, .pin hg⟩
  | ex _ ih => obtain ⟨g, hg⟩ := ih; exact ⟨g, .ex hg⟩
  | cont _ ih => obtain ⟨g, hg⟩ := ih; exact ⟨g, .cont hg⟩
  | here h => exact ⟨[], .here h⟩
  | hereTop h hn => exact ⟨[], .hereTop h hn⟩
  | content _ ih => obtain ⟨g, hg⟩ := ih; exact ⟨_, .content hg⟩

theorem mem_dues_of_duesG (h : (g, o) ∈ σ.duesG d) : o ∈ σ.dues d := mem_dues_iff.2 ⟨g, h⟩

theorem mem_dues_of_duesG' (h : x ∈ σ.duesG d) : x.2 ∈ σ.dues d := mem_dues_iff.2 ⟨x.1, h⟩

theorem forall_duesG_iff {p : Share A K B × Share A K B → Prop} :
    (∀ x ∈ σ.duesG d, p x.2) ↔ ∀ o ∈ σ.dues d, p o :=
  ⟨fun h o ho => let ⟨g, hg⟩ := mem_dues_iff.1 ho; h (g, o) hg, fun h x hx => h x.2 (mem_dues_of_duesG' hx)⟩

theorem duesUnder_self (h : (g, o) ∈ τ.duesG d) : o ∈ τ.duesUnder d g := ⟨g, List.Subset.refl _, h⟩

theorem duesUnder_nil (h : ([], o) ∈ τ.duesG d) : o ∈ τ.duesUnder d g := ⟨[], List.nil_subset _, h⟩

theorem dues_of_duesUnder (h : o ∈ τ.duesUnder d g) : o ∈ τ.dues d :=
  let ⟨_, _, h⟩ := h; mem_dues_of_duesG h

theorem duesUnder_mono (hg : g ⊆ g') (h : o ∈ τ.duesUnder d g) : o ∈ τ.duesUnder d g' :=
  let ⟨g'', h₁, h₂⟩ := h; ⟨g'', List.Subset.trans h₁ hg, h₂⟩

@[simp] theorem duesUnder_ptr : (ptr b τ).duesUnder d g = τ.duesUnder d g := by simp [duesUnder]
@[simp] theorem duesUnder_pin {y : Nat} : (pin y τ).duesUnder d g = τ.duesUnder d g := by simp [duesUnder]
@[simp] theorem duesUnder_ex {as : List A} : (ex as τ).duesUnder d g = τ.duesUnder d g := by simp [duesUnder]
@[simp] theorem duesUnder_loan : (life .none a τ).duesUnder d g = τ.duesUnder d g := by
  ext; simp [duesUnder, Access.duesG]
@[simp] theorem duesUnder_val {k : K} : (val k : Share A K B).duesUnder d g = ∅ := by ext; simp [duesUnder]
@[simp] theorem duesUnder_empty : (empty L : Share A K B).duesUnder d g = ∅ := by ext; simp [duesUnder]

theorem duesUnder_cont (h : o ∈ τ.duesUnder d g) : o ∈ (life π a τ).duesUnder d g :=
  let ⟨g', h₁, h₂⟩ := h; ⟨g', h₁, .cont h₂⟩

theorem duesUnder_here (h : d a = true) : (C, P) ∈ (life (.edit C P) a τ).duesUnder d g := duesUnder_nil (.here h)

theorem duesUnder_hereTop (h : d a = true) (hn : τ.isNone = false) :
    (C, .none C.layout) ∈ (life (.edit C P) a τ).duesUnder d g := duesUnder_nil (.hereTop h hn)

theorem duesUnder_content (h : o ∈ C.duesUnder d g) : o ∈ (life (.edit C P) a τ).duesUnder d (g.push .content) :=
  let ⟨_, h₁, h₂⟩ := h; ⟨_, Guard.push_subset h₁, .content h₂⟩

theorem duesUnder_tuple (hi : τs[i]? = some τ) (h : o ∈ τ.duesUnder d g) :
    o ∈ (tuple τs).duesUnder d (g.push (.tup i)) :=
  let ⟨_, h₁, h₂⟩ := h; ⟨_, Guard.push_subset h₁, .tuple hi h₂⟩

theorem duesUnder_variant (ha : (n, τs) ∈ alts) (hj : τs[j]? = some τ) (h : o ∈ τ.duesUnder d g) :
    o ∈ (variant b alts).duesUnder d (([], n) :: g.push (.alt n j)) :=
  let ⟨_, h₁, h₂⟩ := h; ⟨_, List.cons_subset_cons _ (Guard.push_subset h₁), .variant ha hj h₂⟩

theorem duesUnder_nom {kc : K} {as : List A} {ts : List (Share A K B)} {alt : NomAlt A K B}
    {γs : Fin alt.exCount → A} (ha : alt ∈ Leaf.unfoldEx b kc as ts)
    (hj : (alt.inst γs)[j]? = some τ) (h : o ∈ τ.duesUnder d g) :
    o ∈ (nom b kc as ts).duesUnder d (([], alt.tag) :: g.push (.alt alt.tag j)) :=
  let ⟨_, h₁, h₂⟩ := h; ⟨_, List.cons_subset_cons _ (Guard.push_subset h₁), .nom ha hj h₂⟩

end Share

@[simp] theorem Access.duesG_none : (Access.none : Access A K B).duesG d dd oo = ∅ := rfl
@[simp] theorem Access.duesG_show : (Access.show : Access A K B).duesG d dd oo = ∅ := rfl
@[simp] theorem Access.duesG_read {T : Share A K B} : (Access.read T).duesG d dd oo = ∅ := rfl

end Guarded

end Dues

/-- Atoms with the same deaths in every future of `v`. -/
def AtomsEq {W A : Type*} [Worlds W A] (v : W) (as as' : List A) : Prop :=
  List.Forall₂ (fun a a' => ∀ u, v ≤ u → dead u a = dead u a') as as'

section AtomsEq
variable {W A : Type*} [Worlds W A]

theorem AtomsEq.refl (v : W) : ∀ as : List A, AtomsEq v as as := fun _ => List.forall₂_same.2 fun _ _ _ _ => rfl

theorem AtomsEq.symm {v : W} : ∀ {as as' : List A}, AtomsEq v as as' → AtomsEq v as' as
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h t => .cons (fun u hu => (h u hu).symm) (AtomsEq.symm t)

theorem AtomsEq.trans {v : W} : ∀ {as₁ as₂ as₃ : List A}, AtomsEq v as₁ as₂ → AtomsEq v as₂ as₃ → AtomsEq v as₁ as₃
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h t, .cons h' t' =>
    .cons (fun u hu => (h u hu).trans (h' u hu)) (AtomsEq.trans t t')

theorem AtomsEq.mono {w v : W} {as as' : List A} (h : AtomsEq w as as') (hv : w ≤ v) : AtomsEq v as as' :=
  h.imp fun _ _ h u hu => h u (le_trans hv hu)

theorem AtomsEq.map {A₀ : Type*} {v : W} {f₁ f₂ : A₀ → A} (hf : ∀ u, v ≤ u → ∀ a, dead u (f₁ a) = dead u (f₂ a))
    (as : List A₀) : AtomsEq v (as.map f₁) (as.map f₂) :=
  List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a _ u hu => hf u hu a))

theorem AtomsEq.length_eq {v : W} {as as' : List A} (h : AtomsEq v as as') : as.length = as'.length :=
  List.Forall₂.length_eq h

theorem AtomsEq.all_dead_eq {v u : W} (hv : v ≤ u) {as as' : List A} (h : AtomsEq v as as') :
    as.all (fun a => !dead u a) = as'.all (fun a => !dead u a) := by
  induction h with
  | nil => rfl
  | cons ha _ ih => simp only [List.all_cons, ha u hv, ih]

theorem List.ofFn_cast {α : Type*} {m n : Nat} (h : m = n) (f : Fin m → α) :
    List.ofFn (h ▸ f) = List.ofFn f := by
  subst h; rfl

end AtomsEq

/-- The servers of pointer types: `serves w k as k' as'`, the function item of code `k` at the atoms `as` serves the
    pointer type of code `k'` at the atoms `as'` in `w`. Abstract: atoms with the same future deaths serve alike
    (`serves_atoms`); decidable. -/
class FnServe (W : Type*) (K : Type*) {A : outParam (Type*)} [Worlds W A] where
  serves : W → K → List A → K → List A → Prop
  serves_atoms : ∀ {v : W} {k : K} {as as₁ : List A} {k' : K} {as' as₁' : List A},
    AtomsEq v as as₁ → AtomsEq v as' as₁' → serves v k as k' as' → serves v k as₁ k' as₁'
  serves_dec : ∀ (v : W) (k : K) (as : List A) (k' : K) (as' : List A), Decidable (serves v k as k' as')
  incl_dec : ∀ (v : W) (k : K) (as : List A) (k' : K) (as' : List A),
    Decidable (∀ k₀ as₀, serves v k₀ as₀ k as → serves v k₀ as₀ k' as')
  atoms_dec : ∀ (v : W) (as as' : List A), Decidable (AtomsEq v as as')

/-- The order on value types: a preorder that later worlds keep, between types of one layout; and the servers of
    pointer types (none unless the instance says so). -/
class LeafLe (W : Type*) (K : Type*) {A B : outParam (Type*)} [Worlds W A] [Leaf K B] extends FnServe W K where
  le : W → K → K → Prop
  refl : ∀ w k, le w k k
  trans : ∀ {w k₁ k₂ k₃}, le w k₁ k₂ → le w k₂ k₃ → le w k₁ k₃
  mono : ∀ {w v k₁ k₂}, w ≤ v → le w k₁ k₂ → le v k₁ k₂
  lay_eq : ∀ {w k₁ k₂}, le w k₁ k₂ → Leaf.lay k₁ = Leaf.lay k₂
  serves _ _ _ _ _ := False
  serves_atoms := by intros; simp_all
  serves_dec := by intros; exact instDecidableFalse
  incl_dec := by intros; exact isTrue fun _ _ h => h
  atoms_dec := fun _ _ _ => Classical.dec _

set_option warn.classDefReducibility false in
attribute [instance] FnServe.serves_dec FnServe.incl_dec FnServe.atoms_dec

/-- The pointer nodes' order: constant in the recursive order. A witness `decl k` is below itself (atoms equal in
    every future) and the types it serves; a type is below the types served by more; never below a witness. -/
def FnNode.Le [FnServe W K] (v : W) : FnNode K → List A → FnNode K → List A → Prop
  | .decl k, as, .decl k', as' => k = k' ∧ AtomsEq v as as'
  | .decl k, as, .ty k', as' => FnServe.serves v k as k' as'
  | .ty k, as, .ty k', as' => ∀ k₀ as₀, FnServe.serves v k₀ as₀ k as → FnServe.serves v k₀ as₀ k' as'
  | .ty _, _, .decl _, _ => False

theorem FnNode.le_refl [FnServe W K] (v : W) (n : FnNode K) (as : List A) : FnNode.Le v n as n as := by
  cases n
  · exact ⟨rfl, AtomsEq.refl v as⟩
  · exact fun _ _ h => h

theorem FnNode.le_trans [FnServe W K] {v : W} {n₁ n₂ n₃ : FnNode K} {as₁ as₂ as₃ : List A}
    (h₁ : FnNode.Le v n₁ as₁ n₂ as₂) (h₂ : FnNode.Le v n₂ as₂ n₃ as₃) : FnNode.Le v n₁ as₁ n₃ as₃ := by
  cases n₁ <;> cases n₂ <;> cases n₃ <;> simp only [FnNode.Le] at h₁ h₂ ⊢
  · exact ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  · obtain ⟨rfl, e⟩ := h₁; exact FnServe.serves_atoms e.symm (AtomsEq.refl v _) h₂
  · exact h₂ _ _ h₁
  · exact fun k₀ as₀ h => h₂ k₀ as₀ (h₁ k₀ as₀ h)

/-- The pointer nodes' order under a renaming of their atoms by atoms with the same future deaths. -/
theorem FnNode.le_map [FnServe W K] {A₀ : Type*} {v : W} {f₁ f₂ g₁ g₂ : A₀ → A}
    (hf : ∀ u, v ≤ u → ∀ a, dead u (f₁ a) = dead u (f₂ a)) (hg : ∀ u, v ≤ u → ∀ a, dead u (g₁ a) = dead u (g₂ a))
    {n n' : FnNode K} {as as' : List A₀} (m : FnNode.Le v n (as.map f₁) n' (as'.map g₁)) :
    FnNode.Le v n (as.map f₂) n' (as'.map g₂) := by
  have ef := AtomsEq.map hf as
  have eg := AtomsEq.map hg as'
  cases n <;> cases n' <;> simp only [FnNode.Le] at m ⊢
  · exact ⟨m.1, ef.symm.trans (m.2.trans eg)⟩
  · exact FnServe.serves_atoms ef eg m
  · exact fun k₀ as₀ s => FnServe.serves_atoms (AtomsEq.refl v _) eg
      (m k₀ as₀ (FnServe.serves_atoms (AtomsEq.refl v _) ef.symm s))

instance FnNode.le_dec [FnServe W K] [DecidableEq K] (v : W) (n n' : FnNode K) (as as' : List A) :
    Decidable (FnNode.Le v n as n' as') := by
  cases n <;> cases n' <;> simp only [FnNode.Le] <;> infer_instance

/-- Scalars: equality. -/
noncomputable instance LeafLe.eq {W A B : Type*} [Worlds W A] : LeafLe W B where
  le _ a b := a = b
  refl _ _ := rfl
  trans := Eq.trans
  mono _ h := h
  lay_eq h := congrArg _ h

instance LeafLe.decEq {W A B : Type*} [Worlds W A] [DecidableEq B] (w : W) (k k' : B) :
    Decidable (LeafLe.le w k k') :=
  inferInstanceAs (Decidable (k = k'))

variable [Leaf K B] [LeafLe W K]

def Head.isAbsurd : Head A K B → Bool
  | .absurd _ => true
  | _ => false

/-- The structural clauses of the read-only order. -/
def Head.MatchS (le : Rel W A K B) (v : W) : Head A K B → Head A K B → Prop
  | .absurd L, h => h.layout = L
  | h, .absurd L => h.isAbsurd ∧ h.layout = L
  | .val k, .val k' => LeafLe.le v k k'
  | .tuple σs, .tuple τs => List.Forall₂ (le v) σs τs
  | .variant b alts, .variant b' alts' =>
      b = b' ∧ ∀ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ List.Forall₂ (le v) a.2 a'.2
  | .ptr b σ, .ptr b' τ => b = b' ∧ (τ.pinOf = Option.none ∨ σ.pinOf = τ.pinOf) ∧
      (le v σ τ ∨ (Leaf.isRef (K := K) b' = true ∧ τ.hollow (dead v) ∧ σ.layout = τ.layout))
  | .edit C P a σ L, .edit C' P' a' σ' L' =>
      L = L' ∧ le v C C' ∧ P.layout = P'.layout ∧ le v σ σ' ∧ ∀ u, v ≤ u → dead u a → dead u a'
  | .read T L, .read T' L' => L = L' ∧ le v T T'
  | .fn n as b, .fn n' as' b' => b = b' ∧ FnNode.Le v n as n' as'
  | .ex as b alts, .ex as' b' alts' =>
      b = b' ∧ AtomsEq v as as' ∧ ∀ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ List.Forall₂ (le v) a.2 a'.2
  | .ex as b alts, .nom b' nalts =>
      b = b' ∧ ∀ a ∈ alts, ∃ alt ∈ nalts, a.1 = alt.tag ∧ as.length = alt.exCount ∧ 0 < alt.exCount ∧
        ∃ γs : Fin alt.exCount → A, AtomsEq v as (List.ofFn γs) ∧ List.Forall₂ (le v) a.2 (alt.inst γs)
  | .variant b alts, .nom b' nalts =>
      b = b' ∧ ∀ a ∈ alts, ∃ alt ∈ nalts, a.1 = alt.tag ∧ ∃ h0 : alt.exCount = 0,
        List.Forall₂ (le v) a.2 (alt.inst0 h0)
  | .nom b nalts, .nom b' nalts' =>
      b = b' ∧ ∀ alt ∈ nalts, ∃ alt' ∈ nalts', alt.tag = alt'.tag ∧
        ∃ hm : alt.exCount = alt'.exCount, ∀ γs : Fin alt.exCount → A,
          List.Forall₂ (le v) (alt.inst γs) (alt'.inst (hm ▸ γs))
  | _, _ => False

/-- `h.MatchR le v h'`: a reader of `h'` may read `h`. Where nothing can be read, the layout. -/
def Head.MatchR (le : Rel W A K B) (v : W) (h h' : Head A K B) : Prop :=
  (h'.hollow (dead v) ∧ h.layout = h'.layout) ∨ h.MatchS le v h'

def leRN : ℕ → Rel W A K B
  | 0, _, _, _ => False
  | n + 1, w, σ, τ => ∀ v, w ≤ v → (σ.hdR (dead v)).MatchR (leRN n) v (τ.hdR (dead v))

theorem Head.matchS_mono {le le' : Rel W A K B} (hle : ∀ v x y, le v x y → le' v x y) {v : W}
    {h h' : Head A K B} (m : h.MatchS le v h') : h.MatchS le' v h' := by
  cases h <;> cases h' <;> simp only [Head.MatchS] at m ⊢
  case tuple.tuple => exact m.imp (hle v)
  case variant.variant => exact ⟨m.1, fun a ha => (m.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp (hle v)⟩⟩
  case ptr.ptr => exact ⟨m.1, m.2.1, m.2.2.imp_left (hle v _ _)⟩
  case edit.edit => exact ⟨m.1, hle _ _ _ m.2.1, m.2.2.1, hle _ _ _ m.2.2.2.1, m.2.2.2.2⟩
  case read.read => exact ⟨m.1, hle _ _ _ m.2⟩
  case ex.ex => exact ⟨m.1, m.2.1, fun a ha => (m.2.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp (hle v)⟩⟩
  case ex.nom =>
    exact ⟨m.1, fun a ha => (m.2 a ha).imp fun _ h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.imp fun _ g => ⟨g.1, g.2.imp (hle v)⟩⟩⟩
  case variant.nom =>
    exact ⟨m.1, fun a ha => (m.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp fun _ f => f.imp (hle v)⟩⟩
  case nom.nom =>
    exact ⟨m.1, fun a ha => (m.2 a ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp fun _ f γs => (f γs).imp (hle v)⟩⟩
  all_goals exact m

theorem Head.matchR_mono {le le' : Rel W A K B} (hle : ∀ v x y, le v x y → le' v x y) {v : W}
    {h h' : Head A K B} (m : h.MatchR le v h') : h.MatchR le' v h' :=
  m.imp_right (Head.matchS_mono hle)

theorem Head.matchS_imp_on {le₁ le₂ : Rel W A K B} {v : W} {h h' : Head A K B}
    (H : ∀ x y, h.Comp x → h'.Comp y → le₁ v x y → le₂ v x y) (m : h.MatchS le₁ v h') :
    h.MatchS le₂ v h' := by
  cases h <;> cases h' <;> simp only [Head.MatchS] at m ⊢
  all_goals first
    | exact m
    | exact forall₂_imp_mem m fun x hx y hy r => H x y hx hy r
    | exact ⟨m.1, m.2.1, m.2.2.imp_left (H _ _ rfl rfl)⟩
    | exact ⟨m.1, H _ _ (.inl rfl) (.inl rfl) m.2.1, m.2.2.1, H _ _ (.inr (.inr rfl)) (.inr (.inr rfl)) m.2.2.2.1,
        m.2.2.2.2⟩
    | exact ⟨m.1, H _ _ rfl rfl m.2⟩
    | exact ⟨m.1, fun a ha => (m.2 a ha).imp fun a' h => ⟨h.1, h.2.1,
        forall₂_imp_mem h.2.2 fun x hx y hy r => H x y ⟨a, ha, hx⟩ ⟨a', h.1, hy⟩ r⟩⟩
    | exact ⟨m.1, m.2.1, fun a ha => (m.2.2 a ha).imp fun a' h => ⟨h.1, h.2.1,
        forall₂_imp_mem h.2.2 fun x hx y hy r => H x y ⟨a, ha, hx⟩ ⟨a', h.1, hy⟩ r⟩⟩
    | exact ⟨m.1, fun a ha => (m.2 a ha).imp fun alt h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        h.2.2.2.2.imp fun γs g => ⟨g.1,
          forall₂_imp_mem g.2 fun x hx y hy r => H x y ⟨a, ha, hx⟩ ⟨alt, h.1, γs, hy⟩ r⟩⟩⟩
    | exact ⟨m.1, fun a ha => (m.2 a ha).imp fun alt h => ⟨h.1, h.2.1,
        h.2.2.imp fun h0 f =>
          forall₂_imp_mem f fun x hx y hy r => H x y ⟨a, ha, hx⟩ ⟨alt, h.1, _, hy⟩ r⟩⟩
    | exact ⟨m.1, fun alt ha => (m.2 alt ha).imp fun alt' h => ⟨h.1, h.2.1,
        h.2.2.imp fun hm f γs =>
          forall₂_imp_mem (f γs) fun x hx y hy r => H x y ⟨alt, ha, γs, hx⟩ ⟨alt', h.1, hm ▸ γs, hy⟩ r⟩⟩

theorem Head.matchR_imp_on {le₁ le₂ : Rel W A K B} {v : W} {h h' : Head A K B}
    (H : ∀ x y, h.Comp x → h'.Comp y → le₁ v x y → le₂ v x y) (m : h.MatchR le₁ v h') :
    h.MatchR le₂ v h' :=
  m.imp_right (Head.matchS_imp_on H)

/-- One step of the read-only order. -/
def StepR (le : Rel W A K B) : Rel W A K B := fun w σ τ =>
  ∀ v, w ≤ v → (σ.hdR (dead v)).MatchR le v (τ.hdR (dead v))

theorem StepR.mono : Monotone (StepR (W := W) (A := A) (K := K) (B := B)) :=
  fun _ _ hle _ _ _ h v hv => Head.matchR_mono (fun v x y => @hle v x y) (h v hv)

/-- The read-only order `w ⊩ σ ≤ʳ τ`: what a reader of `τ` may read, `σ` provides. No settlement.
    The greatest fixed point of `StepR`. -/
def LeR : Rel W A K B := OrderHom.gfp ⟨StepR, StepR.mono⟩

@[inherit_doc] notation:50 w:51 " ⊩ " σ:51 " ≤ʳ " τ:51 => LeR w σ τ

/-- `h.Match le v h'`: the head `h` may stand where `h'` is expected. -/
def Head.Match (le : Rel W A K B) (v : W) : Head A K B → Head A K B → Prop
  | .absurd L, h => h.layout = L
  | h, .absurd L => h.isAbsurd ∧ h.layout = L
  | h, .empty L => h.complete (dead v) ∧ h.layout = L
  | h, .none L => h.layout = L
  | h, .show T L => h.layout = L ∧ (h.silent (dead v) → T.hollow (dead v))
  | .val k, .val k' => LeafLe.le v k k'
  | .tuple σs, .tuple τs => List.Forall₂ (le v) σs τs
  | .variant b alts, .variant b' alts' =>
      b = b' ∧ ∀ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ List.Forall₂ (le v) a.2 a'.2
  | .ptr b σ, .ptr b' τ => b = b' ∧ (τ.pinOf = Option.none ∨ σ.pinOf = τ.pinOf) ∧
      (le v σ τ ∨ (Leaf.isRef (K := K) b' = true ∧ τ.silent (dead v) ∧ σ.layout = τ.layout))
  | h, .ptr b τ => Leaf.isRef (K := K) b = true ∧ τ.pinOf = Option.none ∧ h.complete (dead v) ∧
      τ.silent (dead v) ∧ h.layout = .ptr b τ.layout
  | .edit C P a σ L, .edit C' P' a' σ' L' =>
      L = L' ∧ le v C C' ∧ le v P' P ∧ le v σ σ' ∧ ∀ u, v ≤ u → dead u a → dead u a'
  | .read T L, .read T' L' => L = L' ∧ LeR v T T'
  | .fn n as b, .fn n' as' b' => b = b' ∧ FnNode.Le v n as n' as'
  | .ex as b alts, .ex as' b' alts' =>
      b = b' ∧ AtomsEq v as as' ∧ ∀ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ List.Forall₂ (le v) a.2 a'.2
  | .ex as b alts, .nom b' nalts =>
      b = b' ∧ ∀ a ∈ alts, ∃ alt ∈ nalts, a.1 = alt.tag ∧ as.length = alt.exCount ∧ 0 < alt.exCount ∧
        ∃ γs : Fin alt.exCount → A, AtomsEq v as (List.ofFn γs) ∧ List.Forall₂ (le v) a.2 (alt.inst γs)
  | .variant b alts, .nom b' nalts =>
      b = b' ∧ ∀ a ∈ alts, ∃ alt ∈ nalts, a.1 = alt.tag ∧ ∃ h0 : alt.exCount = 0,
        List.Forall₂ (le v) a.2 (alt.inst0 h0)
  | .nom b nalts, .nom b' nalts' =>
      b = b' ∧ ∀ alt ∈ nalts, ∃ alt' ∈ nalts', alt.tag = alt'.tag ∧
        ∃ hm : alt.exCount = alt'.exCount, ∀ γs : Fin alt.exCount → A,
          List.Forall₂ (le v) (alt.inst γs) (alt'.inst (hm ▸ γs))
  | _, _ => False

namespace Head
variable {le : Rel W A K B} {v : W} {h : Head A K B} {σ' τ' C' P' T' : Share A K B}
  {τs : List (Share A K B)}
  {b : B} {L L' : Layout B}

@[simp] theorem absurd_match {h : Head A K B} : (Head.absurd L).Match le v h ↔ h.layout = L := by
  cases h <;> simp [Match]
@[simp] theorem match_absurd : h.Match le v (.absurd L) ↔ h = .absurd L := by
  (cases h <;> simp [Match, layout, isAbsurd]); exact eq_comm
@[simp] theorem match_val {k' : K} :
    h.Match le v (.val k') ↔ (∃ k, h = .val k ∧ LeafLe.le v k k') ∨ ∃ L, h = .absurd L ∧ L = Leaf.lay k' := by
  (cases h <;> simp [Match, layout]); aesop
@[simp] theorem match_empty : h.Match le v (.empty L) ↔ h.complete (dead v) ∧ h.layout = L := by
  (cases h <;> simp [Match, layout, complete, Head.Gap]); exact eq_comm
@[simp] theorem match_none : h.Match le v (.none L) ↔ h.layout = L := by
  (cases h <;> simp [Match, layout]); exact eq_comm
@[simp] theorem match_show :
    h.Match le v (.show T' L) ↔ (∃ L₀, h = .absurd L₀ ∧ L₀ = L) ∨ (h.layout = L ∧
      (h.silent (dead v) → T'.hollow (dead v))) := by
  (cases h <;> simp [Match, layout]); aesop
@[simp] theorem match_read : h.Match le v (.read T' L') ↔ (∃ T, h = .read T L' ∧ v ⊩ T ≤ʳ T') ∨
    ∃ L, h = .absurd L ∧ L = L' := by
  (cases h <;> simp [Match, layout]); aesop
@[simp] theorem match_edit {a' : A} :
    h.Match le v (.edit C' P' a' σ' L') ↔ (∃ C P a σ, h = .edit C P a σ L' ∧ le v C C' ∧ le v P' P ∧
      le v σ σ' ∧ ∀ u, v ≤ u → dead u a → dead u a') ∨ ∃ L, h = .absurd L ∧ L = L' := by
  (cases h <;> simp [Match, layout]); aesop
@[simp] theorem match_tuple :
    h.Match le v (.tuple τs) ↔ (∃ σs, h = .tuple σs ∧ List.Forall₂ (le v) σs τs) ∨
      ∃ L, h = .absurd L ∧ L = .tuple (τs.map Share.layout) := by
  (cases h <;> simp [Match, layout]); aesop
@[simp] theorem match_variant {alts' : List (Nat × List (Share A K B))} :
    h.Match le v (.variant b alts') ↔ (∃ alts, h = .variant b alts ∧
      ∀ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ List.Forall₂ (le v) a.2 a'.2) ∨
      ∃ L, h = .absurd L ∧ L = .base b := by
  cases h with
  | variant b' alts =>
    simp only [Match, Head.variant.injEq]
    constructor
    · rintro ⟨rfl, h⟩; exact .inl ⟨alts, ⟨rfl, rfl⟩, h⟩
    · rintro (⟨_, ⟨rfl, rfl⟩, h⟩ | ⟨_, h, _⟩)
      · exact ⟨rfl, h⟩
      · cases h
  | absurd _ => simp [Match, layout, eq_comm]
  | _ => simp [Match]
@[simp] theorem match_ptr :
    h.Match le v (.ptr b τ') ↔ (∃ σ, h = .ptr b σ ∧ (τ'.pinOf = Option.none ∨ σ.pinOf = τ'.pinOf) ∧
      (le v σ τ' ∨ (Leaf.isRef (K := K) b = true ∧ τ'.silent (dead v) ∧ σ.layout = τ'.layout))) ∨
      (Leaf.isRef (K := K) b = true ∧ τ'.pinOf = Option.none ∧ h.complete (dead v) ∧ τ'.silent (dead v) ∧
        h.layout = .ptr b τ'.layout) ∨ ∃ L, h = .absurd L ∧ L = .ptr b τ'.layout := by
  cases h <;> simp [Match, layout] <;> aesop

omit [Leaf K B] in
@[simp] theorem isAbsurd_iff : h.isAbsurd ↔ ∃ L, h = .absurd L := by cases h <;> simp [isAbsurd]

theorem match_val' {k' : K} (ha : h.isAbsurd = false) :
    h.Match le v (.val k') ↔ ∃ k, h = .val k ∧ LeafLe.le v k k' := by
  cases h <;> simp_all [isAbsurd]
theorem match_fn' {n' : FnNode K} {as' : List A} (ha : h.isAbsurd = false) :
    h.Match le v (.fn n' as' b) ↔ ∃ n as, h = .fn n as b ∧ FnNode.Le v n as n' as' := by
  cases h <;> simp_all [isAbsurd, Match, eq_comm]
theorem match_show' (ha : h.isAbsurd = false) :
    h.Match le v (.show T' L) ↔ h.layout = L ∧ (h.silent (dead v) → T'.hollow (dead v)) := by
  cases h <;> simp_all [isAbsurd]
theorem match_read' (ha : h.isAbsurd = false) :
    h.Match le v (.read T' L') ↔ ∃ T, h = .read T L' ∧ v ⊩ T ≤ʳ T' := by
  cases h <;> simp_all [isAbsurd]
theorem match_edit' {a' : A} (ha : h.isAbsurd = false) :
    h.Match le v (.edit C' P' a' σ' L') ↔ ∃ C P a σ, h = .edit C P a σ L' ∧ le v C C' ∧ le v P' P ∧
      le v σ σ' ∧ ∀ u, v ≤ u → dead u a → dead u a' := by
  cases h <;> simp_all [isAbsurd]
theorem match_tuple' (ha : h.isAbsurd = false) :
    h.Match le v (.tuple τs) ↔ ∃ σs, h = .tuple σs ∧ List.Forall₂ (le v) σs τs := by
  cases h <;> simp_all [isAbsurd]
theorem match_variant' {alts' : List (Nat × List (Share A K B))} (ha : h.isAbsurd = false) :
    h.Match le v (.variant b alts') ↔ ∃ alts, h = .variant b alts ∧
      ∀ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ List.Forall₂ (le v) a.2 a'.2 := by
  cases h <;> simp_all [isAbsurd]
theorem match_ex' {as' : List A} {alts' : List (Nat × List (Share A K B))} (ha : h.isAbsurd = false) :
    h.Match le v (.ex as' b alts') ↔ ∃ as alts, h = .ex as b alts ∧ AtomsEq v as as' ∧
      ∀ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ List.Forall₂ (le v) a.2 a'.2 := by
  cases h with
  | ex as b₀ alts =>
    simp only [Match, Head.ex.injEq]
    constructor
    · rintro ⟨rfl, has, h⟩; exact ⟨as, alts, ⟨rfl, rfl, rfl⟩, has, h⟩
    · rintro ⟨_, _, ⟨rfl, rfl, rfl⟩, has, h⟩; exact ⟨rfl, has, h⟩
  | absurd => simp [isAbsurd] at ha
  | _ => simp [Match]
theorem match_nom' {nalts' : List (NomAlt A K B)} (ha : h.isAbsurd = false) :
    h.Match le v (.nom b nalts') ↔
      (∃ as alts, h = .ex as b alts ∧
        ∀ a ∈ alts, ∃ alt ∈ nalts', a.1 = alt.tag ∧ as.length = alt.exCount ∧ 0 < alt.exCount ∧
          ∃ γs : Fin alt.exCount → A, AtomsEq v as (List.ofFn γs) ∧ List.Forall₂ (le v) a.2 (alt.inst γs)) ∨
      (∃ alts, h = .variant b alts ∧
        ∀ a ∈ alts, ∃ alt ∈ nalts', a.1 = alt.tag ∧ ∃ h0 : alt.exCount = 0,
          List.Forall₂ (le v) a.2 (alt.inst0 h0)) ∨
      (∃ nalts, h = .nom b nalts ∧
        ∀ alt ∈ nalts, ∃ alt' ∈ nalts', alt.tag = alt'.tag ∧
          ∃ hm : alt.exCount = alt'.exCount, ∀ γs : Fin alt.exCount → A,
            List.Forall₂ (le v) (alt.inst γs) (alt'.inst (hm ▸ γs))) := by
  cases h with
  | ex as b₀ alts =>
    simp only [Match, Head.ex.injEq, reduceCtorEq, false_and, exists_false, or_false]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨as, alts, ⟨rfl, rfl, rfl⟩, h⟩
    · rintro ⟨_, _, ⟨rfl, rfl, rfl⟩, h⟩; exact ⟨rfl, h⟩
  | variant b₀ alts =>
    simp only [Match, Head.variant.injEq, reduceCtorEq, false_and, exists_false, false_or, or_false]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨alts, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨_, ⟨rfl, rfl⟩, h⟩; exact ⟨rfl, h⟩
  | nom b₀ nalts =>
    simp only [Match, Head.nom.injEq, reduceCtorEq, false_and, exists_false, false_or]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨nalts, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨_, ⟨rfl, rfl⟩, h⟩; exact ⟨rfl, h⟩
  | absurd => simp [isAbsurd] at ha
  | _ => simp [Match]
theorem match_ptr' (ha : h.isAbsurd = false) :
    h.Match le v (.ptr b τ') ↔ (∃ σ, h = .ptr b σ ∧ (τ'.pinOf = Option.none ∨ σ.pinOf = τ'.pinOf) ∧
      (le v σ τ' ∨ (Leaf.isRef (K := K) b = true ∧ τ'.silent (dead v) ∧ σ.layout = τ'.layout))) ∨
      (Leaf.isRef (K := K) b = true ∧ τ'.pinOf = Option.none ∧ h.complete (dead v) ∧ τ'.silent (dead v) ∧
        h.layout = .ptr b τ'.layout) := by
  cases h <;> simp_all [isAbsurd]

theorem match_imp_of (hh : h.size ≤ m) (hh' : h'.size ≤ m)
    (H : ∀ σ τ : Share A K B, σ.size < m → τ.size < m → le₁ v σ τ → le₂ v σ τ) :
    h.Match le₁ v h' → h.Match le₂ v h' := by
  by_cases hab : h.isAbsurd
  · obtain ⟨L, rfl⟩ := isAbsurd_iff.1 hab; simp only [absurd_match]; exact id
  have ha : h.isAbsurd = false := Bool.eq_false_iff.2 hab
  cases h' with
  | absurd L => simp only [match_absurd]; exact id
  | empty L => simp only [match_empty]; exact id
  | none L => simp only [match_none]; exact id
  | «show» T L => simp only [match_show' ha]; exact id
  | read T L => simp only [match_read' ha]; exact id
  | val k => simp only [match_val' ha]; exact id
  | fn n as b => simp only [match_fn' ha]; exact id
  | tuple τs =>
    simp only [match_tuple' ha]
    rintro ⟨σs, rfl, hf⟩
    simp only [Head.size] at hh hh'
    exact ⟨σs, rfl, forall₂_imp_mem hf fun x hx y hy => H x y
      (by have := Share.size_le_sizes hx; omega) (by have := Share.size_le_sizes hy; omega)⟩
  | variant b alts' =>
    simp only [match_variant' ha]
    rintro ⟨alts, rfl, hf⟩
    simp only [Head.size] at hh hh'
    refine ⟨alts, rfl, fun a ha => ?_⟩
    obtain ⟨a', ha', e, f⟩ := hf a ha
    exact ⟨a', ha', e, forall₂_imp_mem f fun x hx y hy => H x y
      (by have := Share.size_le_sizes hx; have := Share.sizes_le_altsSize (show (a.1, a.2) ∈ alts from ha)
          omega)
      (by have := Share.size_le_sizes hy; have := Share.sizes_le_altsSize (show (a'.1, a'.2) ∈ alts' from ha')
          omega)⟩
  | ptr b τ =>
    simp only [match_ptr' ha]
    rintro (⟨σ, rfl, p, l | l⟩ | r)
    · simp only [Head.size] at hh hh'; exact .inl ⟨σ, rfl, p, .inl (H _ _ (by omega) (by omega) l)⟩
    · exact .inl ⟨σ, rfl, p, .inr l⟩
    · exact .inr r
  | edit C' P' a' σ' L' =>
    simp only [match_edit' ha]
    rintro ⟨C, P, a, σ, rfl, h1, h2, h3, h4⟩
    simp only [Head.size] at hh hh'
    exact ⟨C, P, a, σ, rfl, H _ _ (by omega) (by omega) h1, H _ _ (by omega) (by omega) h2,
      H _ _ (by omega) (by omega) h3, h4⟩
  | ex as' b alts' =>
    simp only [match_ex' ha]
    rintro ⟨as, alts, rfl, has, hf⟩
    refine ⟨as, alts, rfl, has, fun a ha' => ?_⟩
    obtain ⟨a', ha'', e, f⟩ := hf a ha'
    exact ⟨a', ha'', e, forall₂_imp_mem f fun x hx y hy => H x y
      (by have := Head.size_lt_of_mem_ex (as := as) (b := b) (show (a.1, a.2) ∈ alts from ha') hx; omega)
      (by have := Head.size_lt_of_mem_ex (as := as') (b := b) (show (a'.1, a'.2) ∈ alts' from ha'') hy; omega)⟩
  | nom b nalts' =>
    simp only [match_nom' ha]
    rintro (⟨as, alts, rfl, hf⟩ | ⟨alts, rfl, hf⟩ | ⟨nalts, rfl, hf⟩)
    · refine .inl ⟨as, alts, rfl, fun a ha' => ?_⟩
      obtain ⟨alt, halt, e, hl, hpos, γs, has, f⟩ := hf a ha'
      exact ⟨alt, halt, e, hl, hpos, γs, has, forall₂_imp_mem f fun x hx y hy => H x y
        (by have := Head.size_lt_of_mem_ex (as := as) (b := b) (show (a.1, a.2) ∈ alts from ha') hx; omega)
        (by have := Head.size_lt_of_mem_nom (b := b) halt hy; omega)⟩
    · refine .inr (.inl ⟨alts, rfl, fun a ha' => ?_⟩)
      obtain ⟨alt, halt, e, h0, f⟩ := hf a ha'
      exact ⟨alt, halt, e, h0, forall₂_imp_mem f fun x hx y hy => H x y
        (by have := Head.size_lt_of_mem_variant (b := b) (show (a.1, a.2) ∈ alts from ha') hx; omega)
        (by have := Head.size_lt_of_mem_nom (b := b) halt hy; omega)⟩
    · refine .inr (.inr ⟨nalts, rfl, fun alt halt => ?_⟩)
      obtain ⟨alt', halt', e, hm, f⟩ := hf alt halt
      exact ⟨alt', halt', e, hm, fun γs => forall₂_imp_mem (f γs) fun x hx y hy => H x y
        (by have := Head.size_lt_of_mem_nom (b := b) halt hx; omega)
        (by have := Head.size_lt_of_mem_nom (b := b) halt' hy; omega)⟩

theorem match_imp_on (p : Share A K B → Prop) (hh : ∀ x, h.Comp x → p x) (hh' : ∀ x, h'.Comp x → p x)
    (H : ∀ σ τ : Share A K B, p σ → p τ → le₁ v σ τ → le₂ v σ τ) :
    h.Match le₁ v h' → h.Match le₂ v h' := by
  by_cases hab : h.isAbsurd
  · obtain ⟨L, rfl⟩ := isAbsurd_iff.1 hab; simp only [absurd_match]; exact id
  have ha : h.isAbsurd = false := Bool.eq_false_iff.2 hab
  cases h' with
  | absurd L => simp only [match_absurd]; exact id
  | empty L => simp only [match_empty]; exact id
  | none L => simp only [match_none]; exact id
  | «show» T L => simp only [match_show' ha]; exact id
  | read T L => simp only [match_read' ha]; exact id
  | val k => simp only [match_val' ha]; exact id
  | fn n as b => simp only [match_fn' ha]; exact id
  | tuple τs =>
    simp only [match_tuple' ha]
    rintro ⟨σs, rfl, hf⟩
    exact ⟨σs, rfl, forall₂_imp_mem hf fun x hx y hy => H x y (hh x hx) (hh' y hy)⟩
  | variant b alts' =>
    simp only [match_variant' ha]
    rintro ⟨alts, rfl, hf⟩
    refine ⟨alts, rfl, fun a ha => ?_⟩
    obtain ⟨a', ha', e, f⟩ := hf a ha
    exact ⟨a', ha', e, forall₂_imp_mem f fun x hx y hy => H x y (hh x ⟨a, ha, hx⟩) (hh' y ⟨a', ha', hy⟩)⟩
  | ptr b τ =>
    simp only [match_ptr' ha]
    rintro (⟨σ, rfl, p', l | l⟩ | r)
    · exact .inl ⟨σ, rfl, p', .inl (H _ _ (hh _ rfl) (hh' _ rfl) l)⟩
    · exact .inl ⟨σ, rfl, p', .inr l⟩
    · exact .inr r
  | edit C' P' a' σ' L' =>
    simp only [match_edit' ha]
    rintro ⟨C, P, a, σ, rfl, h1, h2, h3, h4⟩
    exact ⟨C, P, a, σ, rfl, H _ _ (hh _ (.inl rfl)) (hh' _ (.inl rfl)) h1,
      H _ _ (hh' _ (.inr (.inl rfl))) (hh _ (.inr (.inl rfl))) h2,
      H _ _ (hh _ (.inr (.inr rfl))) (hh' _ (.inr (.inr rfl))) h3, h4⟩
  | ex as' b alts' =>
    simp only [match_ex' ha]
    rintro ⟨as, alts, rfl, has, hf⟩
    refine ⟨as, alts, rfl, has, fun a ha' => ?_⟩
    obtain ⟨a', ha'', e, f⟩ := hf a ha'
    exact ⟨a', ha'', e, forall₂_imp_mem f fun x hx y hy => H x y (hh x ⟨a, ha', hx⟩) (hh' y ⟨a', ha'', hy⟩)⟩
  | nom b nalts' =>
    simp only [match_nom' ha]
    rintro (⟨as, alts, rfl, hf⟩ | ⟨alts, rfl, hf⟩ | ⟨nalts, rfl, hf⟩)
    · refine .inl ⟨as, alts, rfl, fun a ha' => ?_⟩
      obtain ⟨alt, halt, e, hl, hpos, γs, has, f⟩ := hf a ha'
      exact ⟨alt, halt, e, hl, hpos, γs, has, forall₂_imp_mem f fun x hx y hy =>
        H x y (hh x ⟨a, ha', hx⟩) (hh' y ⟨alt, halt, γs, hy⟩)⟩
    · refine .inr (.inl ⟨alts, rfl, fun a ha' => ?_⟩)
      obtain ⟨alt, halt, e, h0, f⟩ := hf a ha'
      exact ⟨alt, halt, e, h0, forall₂_imp_mem f fun x hx y hy =>
        H x y (hh x ⟨a, ha', hx⟩) (hh' y ⟨alt, halt, _, hy⟩)⟩
    · refine .inr (.inr ⟨nalts, rfl, fun alt halt => ?_⟩)
      obtain ⟨alt', halt', e, hm, f⟩ := hf alt halt
      exact ⟨alt', halt', e, hm, fun γs => forall₂_imp_mem (f γs) fun x hx y hy =>
        H x y (hh x ⟨alt, halt, γs, hx⟩) (hh' y ⟨alt', halt', hm ▸ γs, hy⟩)⟩

end Head

/-- One step of the order. -/
def Step (le : Rel W A K B) : Rel W A K B := fun w σ τ => ∀ v, w ≤ v →
  (σ.hd (dead v)).Match le v (τ.hd (dead v)) ∧
  (σ.hdR (dead v)).MatchR LeR v (τ.hdR (dead v)) ∧
  ∀ x ∈ σ.duesG (dead v), Chain (le v) (τ.duesUnder (dead v) x.1) x.2.1 x.2.2

theorem Head.match_mono {le le' : Rel W A K B} (hle : ∀ v x y, le v x y → le' v x y) {v : W}
    {h h' : Head A K B} (m : h.Match le v h') : h.Match le' v h' :=
  Head.match_imp_of (m := h.size + h'.size) (by omega) (by omega) (fun _ _ _ _ => hle v _ _) m

theorem Step.mono : Monotone (Step (W := W) (A := A) (K := K) (B := B)) :=
  fun _ _ hle _ _ _ h v hv => ⟨Head.match_mono (fun v x y => @hle v x y) (h v hv).1, (h v hv).2.1,
    fun o ho => ((h v hv).2.2 o ho).mono_rel fun x y => @hle v x y⟩

/-- The order. A due of `σ` is a formal arrow `C ⇢ P` (content, promise) of a dead borrow; `σ ≤ τ`
    when the owner's heads match, the reader's heads match, and every due of `σ` is derivable from the order and
    the dues of `τ`.
    The greatest fixed point of `Step`. -/
def Le : Rel W A K B := OrderHom.gfp ⟨Step, Step.mono⟩

@[inherit_doc] notation:50 w:51 " ⊩ " σ:51 " ≤ " τ:51 => Le w σ τ

/-- Settlement: the holder of `σ` may arrive at `v`; its dues there are in the order. -/
def Share.Settles (v : W) (σ : Share A K B) : Prop := ∀ o ∈ σ.dues (dead v), v ⊩ o.1 ≤ o.2

section Equations
variable {v : W} {σ τ C P : Share A K B} {σs : List (Share A K B)} {π : Access A K B} {a : A} {b : B}
  {L : Layout B} {oo : Bool}

namespace Share
@[simp] theorem settles_val {k : K} : (val k : Share A K B).Settles v ↔ True := by simp [Settles]
@[simp] theorem settles_variant {alts : List (Nat × List (Share A K B))} :
    (variant b alts).Settles v ↔ ∀ a ∈ alts, ∀ σ ∈ a.2, σ.Settles v := by
  simp only [Settles, mem_dues_variant, forall_exists_index, and_imp]
  exact ⟨fun h a ha σ hσ o ho => h o a ha σ hσ ho, fun h o a ha σ hσ ho => h a ha σ hσ o ho⟩
end Share

end Equations

section Fix

/-- The read-only order, unfolded once. -/
theorem leR_iff {w : W} {σ τ : Share A K B} :
    w ⊩ σ ≤ʳ τ ↔ ∀ v, w ≤ v → (σ.hdR (dead v)).MatchR LeR v (τ.hdR (dead v)) :=
  Iff.of_eq (congrFun (congrFun (congrFun
    (OrderHom.map_gfp (⟨StepR, StepR.mono⟩ : Rel W A K B →o Rel W A K B)).symm w) σ) τ)

theorem LeR.coind (R : Rel W A K B) (h : ∀ w σ τ, R w σ τ → StepR R w σ τ) {w : W} {σ τ : Share A K B}
    (hr : R w σ τ) : w ⊩ σ ≤ʳ τ :=
  OrderHom.le_gfp (⟨StepR, StepR.mono⟩ : Rel W A K B →o Rel W A K B) (fun w σ τ => h w σ τ) w σ τ hr

/-- The ledger order, unfolded once. -/
theorem le_iff {w : W} {σ τ : Share A K B} :
    w ⊩ σ ≤ τ ↔ ∀ v, w ≤ v →
      (σ.hd (dead v)).Match Le v (τ.hd (dead v)) ∧
      (σ.hdR (dead v)).MatchR LeR v (τ.hdR (dead v)) ∧
      ∀ x ∈ σ.duesG (dead v), Chain (Le v) (τ.duesUnder (dead v) x.1) x.2.1 x.2.2 :=
  Iff.of_eq (congrFun (congrFun (congrFun
    (OrderHom.map_gfp (⟨Step, Step.mono⟩ : Rel W A K B →o Rel W A K B)).symm w) σ) τ)

theorem Le.coind (R : Rel W A K B) (h : ∀ w σ τ, R w σ τ → Step R w σ τ) {w : W} {σ τ : Share A K B}
    (hr : R w σ τ) : w ⊩ σ ≤ τ :=
  OrderHom.le_gfp (⟨Step, Step.mono⟩ : Rel W A K B →o Rel W A K B) (fun w σ τ => h w σ τ) w σ τ hr

end Fix

section FuelR

private theorem leRN_step {n : ℕ} {le : Rel W A K B} {w : W} {σ τ : Share A K B}
    (hσ : σ.NomFree) (hτ : τ.NomFree)
    (H : ∀ v C P, C.NomFree → P.NomFree → C.size + P.size < σ.size + τ.size → (leRN n v C P ↔ le v C P)) :
    leRN (n + 1) w σ τ ↔ ∀ v, w ≤ v → (σ.hdR (dead v)).MatchR le v (τ.hdR (dead v)) := by
  refine forall_congr' fun v => imp_congr_right fun _ => ?_
  have K : ∀ x y, (σ.hdR (dead v)).Comp x → (τ.hdR (dead v)).Comp y → (leRN n v x y ↔ le v x y) :=
    fun x y hx hy => H v x y (σ.comp_hdR _ hσ x hx) (τ.comp_hdR _ hτ y hy) (by
      have := Head.size_comp hx; have := Head.size_comp hy
      have := σ.size_hdR (dead v) hσ; have := τ.size_hdR (dead v) hτ; omega)
  exact ⟨Head.matchR_imp_on fun x y hx hy => (K x y hx hy).1, Head.matchR_imp_on fun x y hx hy => (K x y hx hy).2⟩

/-- On finite shares the read-only order is its approximant at the size. -/
theorem leRN_iff {n : ℕ} {w : W} {σ τ : Share A K B} (h : σ.size + τ.size ≤ n) (hσ : σ.NomFree)
    (hτ : τ.NomFree) : leRN n w σ τ ↔ w ⊩ σ ≤ʳ τ := by
  induction n generalizing w σ τ with
  | zero => have := σ.one_le_size; omega
  | succ n ih =>
    rw [leR_iff]
    exact leRN_step hσ hτ fun v C P hC hP h' => ih (by omega) hC hP

end FuelR

section Decidable

variable (le : Rel W A K B) [∀ w σ τ, Decidable (le w σ τ)] (v : W)
variable [DecidableEq B] [DecidableEq K] [∀ (v : W) (k k' : K), Decidable (LeafLe.le v k k')]
variable [Fintype W] [DecidableLE W]

noncomputable instance (h h' : Head A K B) : Decidable (h.MatchS le v h') :=
  Classical.dec _

noncomputable instance (h h' : Head A K B) : Decidable (h.MatchR le v h') := by
  unfold Head.MatchR; infer_instance

noncomputable instance decLeRN : ∀ n w σ τ, Decidable (leRN (W := W) (A := A) (K := K) (B := B) n w σ τ)
  | 0, _, _, _ => instDecidableFalse
  | n + 1, _, _, _ =>
    have := decLeRN n
    Fintype.decidableForallFintype

noncomputable instance (w : W) (σ τ : Share A K B) : Decidable (w ⊩ σ ≤ʳ τ) :=
  if h : σ.NomFree ∧ τ.NomFree then decidable_of_iff _ (leRN_iff le_rfl h.1 h.2) else Classical.dec _

noncomputable instance (h h' : Head A K B) : Decidable (h.Match le v h') :=
  Classical.dec _

end Decidable

end BorrowCheck.BL
