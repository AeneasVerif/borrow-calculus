module

public import BorrowCheck.BL.Spec.Congr

@[expose] public section

/-! Plain codes: values, empty cells, tuples, variants, pointers, pins, reader leaves and lenders of plain
    contents — no loan, no borrower node, no `none`, no nominal node. A position of a plain code that is
    reader-vacant at one time stays so later. `PlainN`: the codes of plain types, declared types unfolded. -/

namespace BorrowCheck.BL

universe u x w

variable {W : Type u} {A : Type} {K : Type x} {B : Type w}

inductive Share.PlainCode : Share A K B → Prop
  | val (k : K) : PlainCode (.val k)
  | empty (L : Layout B) : PlainCode (.empty L)
  | tuple {σs : List (Share A K B)} : (∀ σ ∈ σs, PlainCode σ) → PlainCode (.tuple σs)
  | variant {b : B} {alts : List (Nat × List (Share A K B))} : (∀ a ∈ alts, ∀ σ ∈ a.2, PlainCode σ) →
      PlainCode (.variant b alts)
  | ptr {b : B} {σ : Share A K B} : PlainCode σ → PlainCode (.ptr b σ)
  | rd {U : Share A K B} {a : A} {L : Layout B} : PlainCode (.life (.read U) a (.none L))
  | pin {x : Nat} {σ : Share A K B} : PlainCode σ → PlainCode (.pin x σ)
  | lender {a : A} {σ : Share A K B} : PlainCode σ → PlainCode (.life .show a σ)
  | fn (n : FnNode K) (as : List A) (b : B) : PlainCode (.fn n as b)
  | ex {as : List A} {σ : Share A K B} : PlainCode σ → PlainCode (.ex as σ)

section Inversions
variable [Worlds W A] [Leaf K B] [LeafLe W K] {w : W} {ρ b b' σ τ C P U : Share A K B}
  {σs τs : List (Share A K B)} {a : A} {L : Layout B} {x : Nat} {t t' : B}
open Worlds (dead)

/-- (iii) Tuples: the components are read-below at `w`. -/
theorem leR_tuple_tuple (h : w ⊩ .tuple σs ≤ʳ .tuple τs) : List.Forall₂ (LeR w) σs τs := by
  have m := leR_iff.1 h w le_rfl
  simp only [Share.hdR] at m
  rcases m with ⟨m, -⟩ | m
  · simp [Head.hollow] at m
  · exact m

/-- (iii) Variants: the tags agree and each alternative is read-below one of the bound's at `w`. -/
theorem leR_variant_variant {alts alts' : List (Nat × List (Share A K B))} (hne : alts ≠ [])
    (h : w ⊩ .variant t alts ≤ʳ .variant t' alts') :
    t = t' ∧ ∀ a ∈ alts, ∃ a' ∈ alts', a.1 = a'.1 ∧ List.Forall₂ (LeR w) a.2 a'.2 := by
  have m := leR_iff.1 h w le_rfl
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  cases alts' with
  | nil =>
    simp only [Share.hdR] at m
    rcases m with ⟨m, -⟩ | m <;> simp [Head.hollow, Head.MatchS, Head.isAbsurd] at m
  | cons y ys =>
    simp only [Share.hdR] at m
    rcases m with ⟨m, -⟩ | m
    · simp [Head.hollow] at m
    · exact m

/-- (iii) Pointers: the bound is reader-vacant at `w`, or the tags agree, the pins are compatible and the
    pointee is read-below at `w` or the bound's pointee is reader-vacant at `w`. -/
theorem leR_ptr_ptr (h : w ⊩ .ptr t σ ≤ʳ .ptr t' τ) :
    (Share.ptr t' τ).hollow (dead w) = true ∨
      (t = t' ∧ (τ.pinOf = Option.none ∨ σ.pinOf = τ.pinOf) ∧
        (w ⊩ σ ≤ʳ τ ∨ (Leaf.isRef (K := K) t' = true ∧ τ.hollow (dead w) = true))) := by
  have m := leR_iff.1 h w le_rfl
  simp only [Share.hdR] at m
  rcases m with ⟨m, -⟩ | ⟨e, hp, m⟩
  · exact .inl (by simpa [Head.hollow, Share.hollow] using m)
  · exact .inr ⟨e, hp, m.imp_right fun x => ⟨x.1, x.2.1⟩⟩

/-- (iii) Through a lender in the bound: the relation to its content, at every world. -/
theorem leR_show_iff : w ⊩ ρ ≤ʳ .life .show a b' ↔ w ⊩ ρ ≤ʳ b' :=
  ⟨fun h => leR_iff.2 fun v hv => by simpa using leR_iff.1 h v hv,
   fun h => leR_iff.2 fun v hv => by simpa using leR_iff.1 h v hv⟩

theorem show_leR_iff : w ⊩ .life .show a ρ ≤ʳ b ↔ w ⊩ ρ ≤ʳ b :=
  ⟨fun h => leR_iff.2 fun v hv => by simpa using leR_iff.1 h v hv,
   fun h => leR_iff.2 fun v hv => by simpa using leR_iff.1 h v hv⟩

theorem pin_leR_iff : w ⊩ .pin x ρ ≤ʳ b ↔ w ⊩ ρ ≤ʳ b :=
  ⟨fun h => leR_iff.2 fun v hv => by simpa using leR_iff.1 h v hv,
   fun h => leR_iff.2 fun v hv => by simpa using leR_iff.1 h v hv⟩

end Inversions

end BorrowCheck.BL
