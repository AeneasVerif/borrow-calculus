module

public import BorrowCheck.BL.Spec.Pay
public import BorrowCheck.BL.Spec.PayCongr

@[expose] public section

/-! The list form of `Share.duesP` on nom-free codes and the paying clause at one world on it (`PaysAt`). -/

namespace BorrowCheck.BL.PayTests

universe u x w

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A]

open Worlds (dead)

abbrev PDue (A : Type) (K : Type x) (B : Type w) := List PStep × DKind × (Share A K B × Share A K B)

section Dues
variable [Leaf K B]

variable {d : A → Bool}

mutual
def duesPL (d : A → Bool) : Share A K B → List (PDue A K B)
  | .tuple σs => duesPLs d 0 σs
  | .variant _ alts => duesPAlts d alts
  | .ptr _ σ => (duesPL d σ).map fun x => (.ptr :: x.1, x.2)
  | .life π a σ => duesPAcc d (d a) (!σ.isNone) π ++ duesPL d σ
  | .pin _ σ => duesPL d σ
  | .ex as σ => (duesPL d σ).map fun x => (.ex (as.all fun a => !d a) :: x.1, x.2)
  | .val _ | .empty _ | .none _ | .nom _ _ _ _ | .fn _ _ _ => []

def duesPAcc (d : A → Bool) (dd own : Bool) : Access A K B → List (PDue A K B)
  | .none | .show | .read _ => []
  | .edit C P => (if dd then [([], .here, (C, P))] else []) ++
      (if dd && own then [([], .top, (C, Share.none C.layout))] else []) ++
      (duesPL d C).map fun x => (.content :: x.1, x.2)

def duesPLs (d : A → Bool) (i : Nat) : List (Share A K B) → List (PDue A K B)
  | [] => []
  | σ :: σs => (duesPL d σ).map (fun x => (.tup i :: x.1, x.2)) ++ duesPLs d (i + 1) σs

def duesPAlts (d : A → Bool) : List (Nat × List (Share A K B)) → List (PDue A K B)
  | [] => []
  | (n, σs) :: alts => duesPFs d n 0 σs ++ duesPAlts d alts

def duesPFs (d : A → Bool) (n j : Nat) : List (Share A K B) → List (PDue A K B)
  | [] => []
  | σ :: σs => (duesPL d σ).map (fun x => (.alt n j :: x.1, x.2)) ++ duesPFs d n (j + 1) σs
end

theorem mem_duesPLs : ∀ (i : Nat) (σs : List (Share A K B)) (x : PDue A K B),
    x ∈ duesPLs d i σs ↔ ∃ (k : Nat) (σ : Share A K B) (π : List PStep), σs[k]? = some σ ∧
      (π, x.2) ∈ duesPL d σ ∧ x.1 = .tup (i + k) :: π
  | _, [], _ => by simp [duesPLs]
  | i, σ :: σs, x => by
    simp only [duesPLs, List.mem_append, List.mem_map, mem_duesPLs (i + 1) σs]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨k, τ, π, hk, hg, e⟩)
      · exact ⟨0, σ, y.1, rfl, hy, by simp⟩
      · exact ⟨k + 1, τ, π, by simpa using hk, hg, by rw [e, show i + 1 + k = i + (k + 1) by omega]⟩
    · rintro ⟨k, τ, π, hk, hg, e⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
        exact .inl ⟨(π, x.2), hg, Prod.ext (by simp [e]) rfl⟩
      | succ k => exact .inr ⟨k, τ, π, by simpa using hk, hg, by rw [e, show i + (k + 1) = i + 1 + k by omega]⟩

theorem mem_duesPFs : ∀ (n j : Nat) (σs : List (Share A K B)) (x : PDue A K B),
    x ∈ duesPFs d n j σs ↔ ∃ (k : Nat) (σ : Share A K B) (π : List PStep), σs[k]? = some σ ∧
      (π, x.2) ∈ duesPL d σ ∧ x.1 = .alt n (j + k) :: π
  | _, _, [], _ => by simp [duesPFs]
  | n, j, σ :: σs, x => by
    simp only [duesPFs, List.mem_append, List.mem_map, mem_duesPFs n (j + 1) σs]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨k, τ, π, hk, hg, e⟩)
      · exact ⟨0, σ, y.1, rfl, hy, by simp⟩
      · exact ⟨k + 1, τ, π, by simpa using hk, hg, by rw [e, show j + 1 + k = j + (k + 1) by omega]⟩
    · rintro ⟨k, τ, π, hk, hg, e⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
        exact .inl ⟨(π, x.2), hg, Prod.ext (by simp [e]) rfl⟩
      | succ k => exact .inr ⟨k, τ, π, by simpa using hk, hg, by rw [e, show j + (k + 1) = j + 1 + k by omega]⟩

theorem mem_duesPAlts : ∀ (alts : List (Nat × List (Share A K B))) (x : PDue A K B),
    x ∈ duesPAlts d alts ↔ ∃ (n : Nat) (σs : List (Share A K B)), (n, σs) ∈ alts ∧ x ∈ duesPFs d n 0 σs
  | [], _ => by simp [duesPAlts]
  | (n, σs) :: alts, x => by
    simp only [duesPAlts, List.mem_append, mem_duesPAlts alts, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨m, τs, h₁, h₂⟩)
      · exact ⟨n, σs, .inl ⟨rfl, rfl⟩, h⟩
      · exact ⟨m, τs, .inr h₁, h₂⟩
    · rintro ⟨m, τs, ⟨rfl, rfl⟩ | h₁, h₂⟩
      · exact .inl h₂
      · exact .inr ⟨m, τs, h₁, h₂⟩

theorem dueP_tuple_iff {σs : List (Share A K B)} {x : PDue A K B} :
    Share.DueP d (.tuple σs) x ↔ ∃ (k : Nat) (σ : Share A K B) (π : List PStep), σs[k]? = some σ ∧
      Share.DueP d σ (π, x.2) ∧ x.1 = .tup k :: π := by
  constructor
  · intro h; cases h with | tuple hi h => exact ⟨_, _, _, hi, h, rfl⟩
  · rintro ⟨k, σ, π, hk, h, e⟩; obtain ⟨p, q⟩ := x; simp only at e; subst e; exact .tuple hk h

theorem dueP_variant_iff {b : B} {alts : List (Nat × List (Share A K B))} {x : PDue A K B} :
    Share.DueP d (.variant b alts) x ↔ ∃ (n : Nat) (σs : List (Share A K B)), (n, σs) ∈ alts ∧
      ∃ (k : Nat) (σ : Share A K B) (π : List PStep), σs[k]? = some σ ∧ Share.DueP d σ (π, x.2) ∧ x.1 = .alt n k :: π := by
  constructor
  · intro h; cases h with | variant ha hj h => exact ⟨_, _, ha, _, _, _, hj, h, rfl⟩
  · rintro ⟨n, σs, ha, k, σ, π, hk, h, e⟩; obtain ⟨p, q⟩ := x; simp only at e; subst e; exact .variant ha hk h

theorem dueP_ptr_iff {b : B} {σ : Share A K B} {x : PDue A K B} :
    Share.DueP d (.ptr b σ) x ↔ ∃ π, Share.DueP d σ (π, x.2) ∧ x.1 = .ptr :: π := by
  constructor
  · intro h; cases h with | ptr h => exact ⟨_, h, rfl⟩
  · rintro ⟨π, h, e⟩; obtain ⟨p, q⟩ := x; simp only at e; subst e; exact .ptr h

theorem dueP_pin_iff {y : Nat} {σ : Share A K B} {x : PDue A K B} : Share.DueP d (.pin y σ) x ↔ Share.DueP d σ x :=
  ⟨fun h => by cases h with | pin h => exact h, .pin⟩

theorem dueP_ex_iff {as : List A} {σ : Share A K B} {x : PDue A K B} :
    Share.DueP d (.ex as σ) x ↔ ∃ π, Share.DueP d σ (π, x.2) ∧ x.1 = .ex (as.all fun a => !d a) :: π := by
  constructor
  · intro h; cases h with | ex h => exact ⟨_, h, rfl⟩
  · rintro ⟨π, h, e⟩; obtain ⟨p, q⟩ := x; simp only at e; subst e; exact .ex h

def accDueP (d : A → Bool) (a : A) (σ : Share A K B) : Access A K B → Set (PDue A K B)
  | .edit C P => {x | (d a = true ∧ x = ([], .here, (C, P))) ∨
      (d a = true ∧ σ.isNone = false ∧ x = ([], .top, (C, .none C.layout))) ∨
      ∃ π', Share.DueP d C (π', x.2) ∧ x.1 = .content :: π'}
  | _ => ∅

theorem dueP_life_iff {π : Access A K B} {a : A} {σ : Share A K B} {x : PDue A K B} :
    Share.DueP d (.life π a σ) x ↔ x ∈ accDueP d a σ π ∨ Share.DueP d σ x := by
  constructor
  · intro h
    cases h with
    | cont h => exact .inr h
    | here h => exact .inl (.inl ⟨h, rfl⟩)
    | hereTop h hn => exact .inl (.inr (.inl ⟨h, hn, rfl⟩))
    | content h => exact .inl (.inr (.inr ⟨_, h, rfl⟩))
  · rintro (h | h)
    · cases π with
      | edit C P =>
        rcases h with ⟨h, rfl⟩ | ⟨h, hn, rfl⟩ | ⟨π', h, e⟩
        · exact .here h
        · exact .hereTop h hn
        · obtain ⟨p, q⟩ := x; simp only at e; subst e; exact .content h
      | _ => exact h.elim
    · exact .cont h

theorem mem_duesPL_iff : ∀ (σ : Share A K B), σ.NomFree → ∀ x, Share.DueP d σ x ↔ x ∈ duesPL d σ := by
  intro σ
  induction h : σ.size using Nat.strong_induction_on generalizing σ with
  | _ m ih =>
  subst h
  intro hn x
  obtain ⟨p, q⟩ := x
  cases σ with
  | val | empty | none | fn => simp only [duesPL, List.not_mem_nil, iff_false]; intro h; cases h
  | nom => simp [Share.NomFree, Share.nomFree] at hn
  | tuple σs =>
    simp only [Share.NomFree, Share.nomFree, Share.nomFrees_iff] at hn
    simp only [dueP_tuple_iff, duesPL, mem_duesPLs, Nat.zero_add]
    refine exists_congr fun i => exists_congr fun σ => exists_congr fun π => ⟨fun ⟨h₁, h₂, h₃⟩ => ?_, fun ⟨h₁, h₂, h₃⟩ => ?_⟩
    · have hm := List.mem_of_getElem? h₁
      exact ⟨h₁, (ih _ (Share.size_lt_of_mem hm) σ rfl (hn _ hm) _).1 h₂, h₃⟩
    · have hm := List.mem_of_getElem? h₁
      exact ⟨h₁, (ih _ (Share.size_lt_of_mem hm) σ rfl (hn _ hm) _).2 h₂, h₃⟩
  | variant b alts =>
    simp only [Share.NomFree, Share.nomFree, Share.nomFreeAlts_iff] at hn
    simp only [dueP_variant_iff, duesPL, mem_duesPAlts, mem_duesPFs, Nat.zero_add]
    refine exists_congr fun n => exists_congr fun σs => and_congr_right fun ha => exists_congr fun j =>
      exists_congr fun σ => exists_congr fun π => ⟨fun ⟨h₁, h₂, h₃⟩ => ?_, fun ⟨h₁, h₂, h₃⟩ => ?_⟩
    · have hm := List.mem_of_getElem? h₁
      exact ⟨h₁, (ih _ (Share.size_lt_of_mem_variant (b := b) ha hm) σ rfl (hn _ ha _ hm) _).1 h₂, h₃⟩
    · have hm := List.mem_of_getElem? h₁
      exact ⟨h₁, (ih _ (Share.size_lt_of_mem_variant (b := b) ha hm) σ rfl (hn _ ha _ hm) _).2 h₂, h₃⟩
  | ptr b τ =>
    have hτ := ih τ.size (by simp [Share.size]) τ rfl (by simpa [Share.NomFree, Share.nomFree] using hn)
    simp only [dueP_ptr_iff, duesPL, List.mem_map]
    constructor
    · rintro ⟨π, h, e⟩; exact ⟨(π, q), (hτ _).1 h, by simp [e]⟩
    · rintro ⟨y, hy, e⟩; simp only [Prod.mk.injEq] at e
      exact ⟨y.1, (hτ _).2 (by rw [← e.2]; exact hy), e.1.symm⟩
  | pin y τ =>
    simp only [dueP_pin_iff, duesPL]
    exact ih τ.size (by simp [Share.size]) τ rfl (by simpa [Share.NomFree, Share.nomFree] using hn) _
  | ex as τ =>
    have hτ := ih τ.size (by simp [Share.size]) τ rfl (by simpa [Share.NomFree, Share.nomFree] using hn)
    simp only [dueP_ex_iff, duesPL, List.mem_map]
    constructor
    · rintro ⟨π, h, e⟩; exact ⟨(π, q), (hτ _).1 h, by simp [e]⟩
    · rintro ⟨y, hy, e⟩; simp only [Prod.mk.injEq] at e
      exact ⟨y.1, (hτ _).2 (by rw [← e.2]; exact hy), e.1.symm⟩
  | life π a τ =>
    simp only [Share.NomFree, Share.nomFree, Bool.and_eq_true] at hn
    simp only [dueP_life_iff, duesPL, List.mem_append]
    refine or_congr ?_ (ih τ.size (by simp only [Share.size]; omega) τ rfl hn.2 _)
    cases π with
    | edit C P =>
      simp only [Access.nomFree, Bool.and_eq_true] at hn
      have hC := ih C.size (by simp only [Share.size, Access.size]; omega) C rfl hn.1.1
      simp only [accDueP, duesPAcc, Set.mem_ofPred_eq, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩ | ⟨π', h₁, h₂⟩)
        · simp [h₁, h₂]
        · simp [h₁, h₂, h₃]
        · exact .inr ⟨(π', q), (hC _).1 h₁, by simp [h₂]⟩
      · rintro ((h | h) | ⟨y, hy, e⟩)
        · split at h
          · simp only [List.mem_singleton] at h; exact .inl ⟨by assumption, h⟩
          · simp at h
        · split at h
          · simp only [List.mem_singleton] at h
            rename_i hh; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hh; exact .inr (.inl ⟨hh.1, hh.2, h⟩)
          · simp at h
        · simp only [Prod.mk.injEq] at e
          exact .inr (.inr ⟨y.1, (hC _).2 (by rw [← e.2]; exact hy), e.1.symm⟩)
    | _ => simp [accDueP, duesPAcc]

theorem duesP_eq (σ : Share A K B) (hn : σ.NomFree) : Share.duesP d σ = {x | x ∈ duesPL d σ} :=
  Set.ext fun x => mem_duesPL_iff σ hn x

theorem dueP_nomFree {σ : Share A K B} {x : PDue A K B} (h : Share.DueP d σ x) (hn : σ.NomFree) :
    x.2.2.1.NomFree ∧ x.2.2.2.NomFree := by
  obtain ⟨π, k, o⟩ := x; exact Share.nomFree_of_mem_dues h.due hn

theorem dueP_size {σ : Share A K B} {x : PDue A K B} (h : Share.DueP d σ x) (hn : σ.NomFree) :
    x.2.2.1.size < σ.size ∧ x.2.2.2.size < σ.size := by
  obtain ⟨π, k, o⟩ := x; exact Share.size_dues h.due hn

end Dues

section Order
variable [Leaf K B] [LeafLe W K]

/-- The paying clause at one world, on the list form. -/
def PaysAt (le : Rel W A K B) (v : W) (σ τ : Share A K B) : Prop :=
  ∀ x ∈ duesPL (dead v) σ, le v x.2.2.1 x.2.2.2 ∨
    ∃ y ∈ duesPL (dead v) τ, y.1 = x.1 ∧ y.2.1 = x.2.1 ∧ le v x.2.2.1 y.2.2.1 ∧ le v y.2.2.2 x.2.2.2

section Decidable

variable [DecidableEq B] [DecidableEq K] [∀ (v : W) (k k' : K), Decidable (LeafLe.le v k k')]
variable [Fintype W] [DecidableLE W]

instance decPaysAt (le : Rel W A K B) [∀ w σ τ, Decidable (le w σ τ)] (v : W) (σ τ : Share A K B) :
    Decidable (PaysAt le v σ τ) := by
  unfold PaysAt; infer_instance

end Decidable

end Order

end BorrowCheck.BL.PayTests
