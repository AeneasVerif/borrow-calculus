module

public import BorrowCheck.BL.Spec.Congr

@[expose] public section

/-! Inversion of the order: what a share below a type of a given shape looks like at a world. A share
    is seen through its WRAPPERS (pins, and lives whose atom is dead: `Share.hd` is transparent for both);
    under them its SURFACE has the expected shape, or its head is absurd. -/

namespace BorrowCheck.BL

universe u x w

variable {α β : Type _}

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead dead_mono)

/-- `σ` reaches `σ'` through pins and lives whose atom is dead under `d`. -/
inductive Share.Unwraps (d : A → Bool) : Share A K B → Share A K B → Prop
  | refl (σ : Share A K B) : Unwraps d σ σ
  | pin {x : Nat} {σ σ' : Share A K B} : Unwraps d σ σ' → Unwraps d (.pin x σ) σ'
  | dead {π : Access A K B} {a : A} {σ σ' : Share A K B} : d a = true → Unwraps d σ σ' →
      Unwraps d (.life π a σ) σ'

/-- No wrapper on top. -/
def Share.Surface (d : A → Bool) : Share A K B → Prop
  | .pin _ _ => False
  | .life _ a _ => d a = false
  | _ => True

variable {d : A → Bool}

theorem Share.Unwraps.hd_eq {σ σ' : Share A K B} (h : σ.Unwraps d σ') : σ.hd d = σ'.hd d := by
  induction h with
  | refl => rfl
  | pin _ ih => simpa [Share.hd] using ih
  | dead ha _ ih => rw [Share.hd_dead ha]; exact ih

omit [Leaf K B] in
/-- Every share unwraps to a surface with the same head. -/
theorem Share.unwraps_surface : ∀ σ : Share A K B, ∃ σ', σ.Unwraps d σ' ∧ σ'.Surface d
  | .pin x σ => let ⟨σ', h, hs⟩ := Share.unwraps_surface σ; ⟨σ', .pin h, hs⟩
  | .life π a σ => by
    cases ha : d a
    · exact ⟨_, .refl _, ha⟩
    · obtain ⟨σ', h, hs⟩ := Share.unwraps_surface σ
      exact ⟨σ', .dead ha h, hs⟩
  | .val _ => ⟨_, .refl _, trivial⟩
  | .empty _ => ⟨_, .refl _, trivial⟩
  | .tuple _ => ⟨_, .refl _, trivial⟩
  | .variant _ _ => ⟨_, .refl _, trivial⟩
  | .ptr _ _ => ⟨_, .refl _, trivial⟩
  | .none _ => ⟨_, .refl _, trivial⟩
  | .nom _ _ _ _ => ⟨_, .refl _, trivial⟩
  | .fn _ _ _ => ⟨_, .refl _, trivial⟩
  | .ex _ _ => ⟨_, .refl _, trivial⟩

/-- A surface whose head is that of a live mutable borrow is a live mutable borrow. -/
theorem Share.surface_edit {σ C P σ₁ : Share A K B} {a : A} {L : Layout B} (hs : σ.Surface d)
    (h : σ.hd d = .edit C P a σ₁ L) : σ = .life (.edit C P) a σ₁ ∧ d a = false ∧ σ₁.silent d = true := by
  cases σ with
  | life π a' τ =>
    simp only [Share.Surface] at hs
    rw [Share.hd_alive hs] at h
    cases π with
    | edit C' P' =>
      simp only [Access.head] at h
      split at h
      · cases h; exact ⟨rfl, hs, by assumption⟩
      · cases h
    | _ => simp [Access.head] at h
  | pin => exact hs.elim
  | variant b alts => cases alts <;> simp [Share.hd] at h
  | nom b kc as σs =>
    simp only [Share.hd] at h
    cases eh : Leaf.unfoldEx b kc as σs with
    | nil => rw [eh] at h; simp [Head.ofNomAlts] at h
    | cons _ _ => rw [eh] at h; simp only [Head.ofNomAlts] at h; split_ifs at h
  | ex as τ =>
    simp only [Share.hd] at h
    cases eh : τ.hd d <;> rw [eh] at h <;> simp only [Head.ofEx] at h <;> cases h
  | _ => simp [Share.hd] at h

variable {w : W} {σ τ C P σ₀ : Share A K B} {σs τs : List (Share A K B)} {a : A} {b : B} {k : K}

/-- Below a live mutable borrow: a live mutable borrow (under wrappers) with a content below, a promise
    above, a continuation below and an atom that dies no later; or an absurd head. -/
theorem le_edit_inv (h : w ⊩ σ ≤ .life (.edit C P) a σ₀) (ha : dead w a = false)
    (hs : σ₀.silent (dead w) = true) :
    ∃ σ', σ.Unwraps (dead w) σ' ∧
      ((∃ C' P' a' σ₁, σ' = .life (.edit C' P') a' σ₁ ∧ dead w a' = false ∧ w ⊩ C' ≤ C ∧ w ⊩ P ≤ P' ∧
          w ⊩ σ₁ ≤ σ₀ ∧ ∀ u, w ≤ u → dead u a' → dead u a) ∨
        σ'.hd (dead w) = .absurd σ₀.layout) := by
  obtain ⟨σ', hu, hsf⟩ := σ.unwraps_surface (d := dead w)
  refine ⟨σ', hu, ?_⟩
  have m := (le_iff.1 h w le_rfl).1
  rw [hu.hd_eq, Share.hd_alive ha] at m
  simp only [Access.head, hs, ↓reduceIte] at m
  rcases Head.match_edit.1 m with ⟨C', P', a', σ₁, e, h₁, h₂, h₃, h₄⟩ | ⟨L, e, rfl⟩
  · obtain ⟨rfl, ha', -⟩ := Share.surface_edit hsf e
    exact .inl ⟨C', P', a', σ₁, rfl, ha', h₁, h₂, h₃, h₄⟩
  · exact .inr e

/-- Below a tuple: a tuple (under wrappers) with fields below; or an absurd head. -/
theorem le_tuple_inv (h : w ⊩ σ ≤ .tuple τs) :
    ∃ σ', σ.Unwraps (dead w) σ' ∧ ((∃ σs, σ' = .tuple σs ∧ List.Forall₂ (fun x y => w ⊩ x ≤ y) σs τs) ∨
      σ'.hd (dead w) = .absurd (.tuple (τs.map Share.layout))) := by
  obtain ⟨σ', hu, hsf⟩ := σ.unwraps_surface (d := dead w)
  refine ⟨σ', hu, ?_⟩
  have m := (le_iff.1 h w le_rfl).1
  rw [hu.hd_eq, Share.hd_tuple] at m
  rcases Head.match_tuple.1 m with ⟨σs, e, h₁⟩ | ⟨L, e, rfl⟩
  · refine .inl ⟨σs, ?_, h₁⟩
    cases σ' with
    | tuple => simpa [Share.hd] using e
    | pin => exact hsf.elim
    | life π a' τ =>
      simp only [Share.Surface] at hsf
      rw [Share.hd_alive hsf] at e
      cases π <;> simp only [Access.head] at e <;> (try split at e) <;> cases e
    | variant b alts => cases alts <;> simp [Share.hd] at e
    | nom b kc as σs =>
      simp only [Share.hd] at e
      cases eh : Leaf.unfoldEx b kc as σs with
      | nil => rw [eh] at e; simp [Head.ofNomAlts] at e
      | cons _ _ => rw [eh] at e; simp only [Head.ofNomAlts] at e; split_ifs at e
    | ex as τ =>
      simp only [Share.hd] at e
      cases eh : τ.hd (dead w) <;> rw [eh] at e <;> simp only [Head.ofEx] at e <;> cases e
    | _ => simp [Share.hd] at e
  · exact .inr e

/-- Below a value leaf: a value leaf (under wrappers) below it; or an absurd head. -/
theorem le_val_inv (h : w ⊩ σ ≤ .val k) :
    ∃ σ', σ.Unwraps (dead w) σ' ∧ ((∃ k', σ' = .val k' ∧ LeafLe.le w k' k) ∨
      σ'.hd (dead w) = .absurd (Leaf.lay k)) := by
  obtain ⟨σ', hu, hsf⟩ := σ.unwraps_surface (d := dead w)
  refine ⟨σ', hu, ?_⟩
  have m := (le_iff.1 h w le_rfl).1
  rw [hu.hd_eq, Share.hd_val] at m
  rcases Head.match_val.1 m with ⟨k', e, h₁⟩ | ⟨L, e, rfl⟩
  · refine .inl ⟨k', ?_, h₁⟩
    cases σ' with
    | val => simpa [Share.hd] using e
    | pin => exact hsf.elim
    | life π a' τ =>
      simp only [Share.Surface] at hsf
      rw [Share.hd_alive hsf] at e
      cases π <;> simp only [Access.head] at e <;> (try split at e) <;> cases e
    | variant b alts => cases alts <;> simp [Share.hd] at e
    | nom b kc as σs =>
      simp only [Share.hd] at e
      cases eh : Leaf.unfoldEx b kc as σs with
      | nil => rw [eh] at e; simp [Head.ofNomAlts] at e
      | cons _ _ => rw [eh] at e; simp only [Head.ofNomAlts] at e; split_ifs at e
    | ex as τ =>
      simp only [Share.hd] at e
      cases eh : τ.hd (dead w) <;> rw [eh] at e <;> simp only [Head.ofEx] at e <;> cases e
    | _ => simp [Share.hd] at e
  · exact .inr e

/-- A node of `Dup` other than a lender's `show`, the parts read by `P`: value types, tuples, variants, shared
    references, function pointers, and a declared type through its unfolding. -/
inductive Share.CopyStep (P : Share A K B → Prop) : Share A K B → Prop
  | val (k : K) : CopyStep P (.val k)
  | tuple {σs : List (Share A K B)} : (∀ σ ∈ σs, P σ) → CopyStep P (.tuple σs)
  | variant {b : B} {alts : List (Nat × List (Share A K B))} : (∀ a ∈ alts, ∀ σ ∈ a.2, P σ) →
      CopyStep P (.variant b alts)
  /-- A shared reference: the pointer and a persistent view. -/
  | rd {b : B} {T : Share A K B} {a : A} {L : Layout B} : Leaf.isRef (K := K) b = true →
      CopyStep P (.ptr b (.life (.read T) a (.none L)))
  | fn (n : FnNode K) (as : List A) (b : B) : CopyStep P (.fn n as b)
  | nom {b : B} {kc : K} {as : List A} {σs : List (Share A K B)} :
      NomAlt.allZero (Leaf.unfoldEx b kc as σs) = true →
      (∀ a ∈ Leaf.unfold b kc as σs, ∀ σ ∈ a.2, P σ) →
      CopyStep P (.nom b kc as σs)

/-- Every owned pointer reachable without crossing a `life` records its address: `ptr b (pin x σ)`. -/
inductive Share.DeepPinned : Share A K B → Prop
  | val (k : K) : DeepPinned (.val k)
  | empty (L : Layout B) : DeepPinned (.empty L)
  | none (L : Layout B) : DeepPinned (.none L)
  | tuple {σs : List (Share A K B)} : (∀ σ ∈ σs, DeepPinned σ) → DeepPinned (.tuple σs)
  | variant {b : B} {alts : List (Nat × List (Share A K B))} : (∀ a ∈ alts, ∀ σ ∈ a.2, DeepPinned σ) →
      DeepPinned (.variant b alts)
  | ptr {b : B} {x : Nat} {σ : Share A K B} : DeepPinned σ → DeepPinned (.ptr b (.pin x σ))
  | pin {x : Nat} {σ : Share A K B} : DeepPinned σ → DeepPinned (.pin x σ)
  | life (π : Access A K B) (a : A) (σ : Share A K B) : DeepPinned (.life π a σ)
  | fn (n : FnNode K) (as : List A) (b : B) : DeepPinned (.fn n as b)
  | nom (b : B) (kc : K) (as : List A) (σs : List (Share A K B)) : DeepPinned (.nom b kc as σs)
  | ex {as : List A} {σ : Share A K B} : DeepPinned σ → DeepPinned (.ex as σ)

/-! ## Normal forms -/

/-- Shapes nobody is made as: an empty variant, a declared type, a shared borrow whose continuation is not a
    plain `none`. -/
def Share.Void : Share A K B → Prop
  | .variant _ [] => True
  | .nom _ _ _ _ => True
  | .life (.read _) _ (.none _) => False
  | .life (.read _) _ _ => True
  | .ex _ (.variant _ (_ :: _)) => False
  | .ex _ _ => True
  | _ => False

/-- A live borrower over a continuation that is not vacant: its head is absurd, nobody is there at such a time. -/
def Share.OwnerGap (d : A → Bool) : Share A K B → Prop
  | .life (.edit _ _) a σ => d a = false ∧ σ.silent d = false
  | _ => False

/-- A loan or a lender whose atom is dead under the pins on top: it must be pulled. -/
def Share.LoanTop (d : A → Bool) (σ : Share A K B) : Prop :=
  match σ.unpin with
  | .life .none a _ => d a = true
  | .life .show a _ => d a = true
  | _ => False

/-- Head-normal: a surface, or nobody there (a dead borrow over `none`). -/
def Share.Whnf (d : A → Bool) (σ : Share A K B) : Prop :=
  (σ.Surface d ∨ σ.silent d = true) ∧ ¬ σ.OwnerGap d

omit [Leaf K B] in
theorem Share.Unwraps.of_surface {σ σ' : Share A K B} (h : σ.Unwraps d σ') (hs : σ.Surface d) : σ' = σ := by
  cases h with
  | refl => rfl
  | pin => exact hs.elim
  | dead ha _ => simp only [Share.Surface] at hs; simp_all

theorem Share.void_of_absurd {σ : Share A K B} {L : Layout B} (hs : σ.Surface d) (hg : ¬ σ.OwnerGap d)
    (h : σ.hd d = .absurd L) : σ.Void := by
  cases σ with
  | variant b alts => cases alts <;> simp_all [Share.hd, Share.Void]
  | nom => trivial
  | pin => exact hs.elim
  | life π a σ' =>
    simp only [Share.Surface] at hs
    rw [Share.hd_alive hs] at h
    cases π with
    | none => simp at h
    | edit C P =>
      simp only [Access.head] at h; split at h
      · cases h
      · exact (hg ⟨hs, by simp_all⟩).elim
    | «show» => simp at h
    | read => cases σ' <;> simp_all
  | ex as τ =>
    cases τ with
    | variant b alts => cases alts <;> simp_all [Share.hd, Head.ofEx, Share.Void]
    | _ => trivial
  | _ => simp [Share.hd] at h

/-- A head-normal share reached through wrappers to a head with somebody there is that surface itself. -/
theorem Share.Whnf.unwraps {σ σ' : Share A K B} (hw : σ.Whnf d) (hu : σ.Unwraps d σ')
    (hn : (σ'.hd d).silent d = false) : σ' = σ ∧ σ.Surface d := by
  rcases hw.1 with hs | hs
  · exact ⟨hu.of_surface hs, hs⟩
  · rw [← hu.hd_eq, hd_silent] at hn; simp_all

/-- A head-normal share below a tuple is a tuple, or made as nobody. -/
theorem whnf_le_tuple (h : w ⊩ σ ≤ .tuple τs) (hw : σ.Whnf (dead w)) :
    σ.Void ∨ ∃ σs, σ = .tuple σs := by
  obtain ⟨σ', hu, hc | ha⟩ := le_tuple_inv h
  · obtain ⟨σs, rfl, -⟩ := hc
    exact .inr ⟨σs, (hw.unwraps hu rfl).1.symm⟩
  · obtain ⟨rfl, hs⟩ := hw.unwraps hu (by rw [ha]; rfl)
    exact .inl (Share.void_of_absurd hs hw.2 ha)

theorem Share.surface_ptr {σ σ' : Share A K B} (hs : σ.Surface d) (h : σ.hd d = .ptr b σ') : σ = .ptr b σ' := by
  cases σ with
  | ptr => simp only [Share.hd] at h; cases h; rfl
  | pin => exact hs.elim
  | life π a τ =>
    simp only [Share.Surface] at hs
    rw [Share.hd_alive hs] at h
    cases π <;> simp only [Access.head] at h <;> (try split at h) <;> cases h
  | variant b alts => cases alts <;> simp [Share.hd] at h
  | nom b kc as σs =>
    simp only [Share.hd] at h
    cases eh : Leaf.unfoldEx b kc as σs with
    | nil => rw [eh] at h; simp [Head.ofNomAlts] at h
    | cons _ _ => rw [eh] at h; simp only [Head.ofNomAlts] at h; split_ifs at h
  | ex as τ =>
    simp only [Share.hd] at h
    cases eh : τ.hd d <;> rw [eh] at h <;> simp only [Head.ofEx] at h <;> cases h
  | _ => simp [Share.hd] at h

/-- A head-normal share below a box whose pointee is not `none`-headed is a box with a pointee below, or
    made as nobody. -/
theorem whnf_le_ptr {τ : Share A K B} (h : w ⊩ σ ≤ .ptr b τ) (hn : τ.silent (dead w) = false)
    (hw : σ.Whnf (dead w)) :
    σ.Void ∨ ∃ σ', σ = .ptr b σ' ∧ (τ.pinOf = Option.none ∨ σ'.pinOf = τ.pinOf) ∧ w ⊩ σ' ≤ τ := by
  have m := le_match h le_rfl
  rw [Share.hd_ptr, Head.match_ptr] at m
  rcases hw.1 with hs | hs
  · rcases m with ⟨σ', e, hp, hl | ⟨-, hn', -⟩⟩ | ⟨-, -, -, hn', -⟩ | ⟨L, e, -⟩
    · exact .inr ⟨σ', Share.surface_ptr hs e, hp, hl⟩
    · simp_all
    · simp_all
    · exact .inl (Share.void_of_absurd hs hw.2 e)
  · have hσ : (σ.hd (dead w)).silent (dead w) = true := by rw [Share.hd_silent]; exact hs
    rcases m with ⟨σ', e, -⟩ | ⟨-, -, -, hn', -⟩ | ⟨L, e, -⟩
    · simp [e, Head.silent] at hσ
    · simp_all
    · simp [e, Head.silent] at hσ

/-- A head-normal share below a box is a box with a pointee below, or made as nobody: no premise on the pointee. -/
theorem whnf_le_ptr_box {τ : Share A K B} (hk : Leaf.isRef (K := K) b = false) (h : w ⊩ σ ≤ .ptr b τ)
    (hw : σ.Whnf (dead w)) :
    σ.Void ∨ ∃ σ', σ = .ptr b σ' ∧ (τ.pinOf = Option.none ∨ σ'.pinOf = τ.pinOf) ∧ w ⊩ σ' ≤ τ := by
  have m := le_match h le_rfl
  rw [Share.hd_ptr, Head.match_ptr] at m
  rcases hw.1 with hs | hs
  · rcases m with ⟨σ', e, hp, hl | ⟨hr, -, -⟩⟩ | ⟨hr, -⟩ | ⟨L, e, -⟩
    · exact .inr ⟨σ', Share.surface_ptr hs e, hp, hl⟩
    · simp [hk] at hr
    · simp [hk] at hr
    · exact .inl (Share.void_of_absurd hs hw.2 e)
  · have hσ : (σ.hd (dead w)).silent (dead w) = true := by rw [Share.hd_silent]; exact hs
    rcases m with ⟨σ', e, -⟩ | ⟨hr, -⟩ | ⟨L, e, -⟩
    · simp [e, Head.silent] at hσ
    · simp [hk] at hr
    · simp [e, Head.silent] at hσ

theorem Share.surface_variant {σ : Share A K B} {alts : List (Nat × List (Share A K B))} (hs : σ.Surface d)
    (h : σ.hd d = .variant b alts) : σ = .variant b alts ∨ σ.Void := by
  cases σ with
  | variant b' alts' => cases alts' <;> simp [Share.hd] at h; exact .inl (by rw [h.1, h.2])
  | nom => exact .inr trivial
  | pin => exact hs.elim
  | life π a τ =>
    simp only [Share.Surface] at hs
    rw [Share.hd_alive hs] at h
    cases π <;> simp only [Access.head] at h <;> (try split at h) <;> cases h
  | ex as τ =>
    simp only [Share.hd] at h
    cases eh : τ.hd d <;> rw [eh] at h <;> simp only [Head.ofEx] at h <;> cases h
  | _ => simp [Share.hd] at h

/-- A head-normal share below a variant is a variant, or made as nobody. -/
theorem whnf_le_variant {alts' : List (Nat × List (Share A K B))} (h : w ⊩ σ ≤ .variant b alts')
    (hw : σ.Whnf (dead w)) : σ.Void ∨ ∃ alts, σ = .variant b alts := by
  have m := le_match h le_rfl
  have hh : (∃ alts, σ.hd (dead w) = .variant b alts) ∨ ∃ L, σ.hd (dead w) = .absurd L := by
    cases alts' with
    | nil =>
      simp only [Share.hd_variant_nil] at m
      exact .inr (Head.isAbsurd_iff.1 (by cases e : σ.hd (dead w) <;> simp_all [Head.Match, Head.isAbsurd]))
    | cons x xs =>
      rw [Share.hd_variant_cons, Head.match_variant] at m
      rcases m with ⟨alts, e, -⟩ | ⟨L, e, -⟩
      · exact .inl ⟨alts, e⟩
      · exact .inr ⟨L, e⟩
  rcases hw.1 with hs | hs
  · rcases hh with ⟨alts, e⟩ | ⟨L, e⟩
    · exact (Share.surface_variant hs e).elim (fun e' => .inr ⟨alts, e'⟩) .inl
    · exact .inl (Share.void_of_absurd hs hw.2 e)
  · have hσ : (σ.hd (dead w)).silent (dead w) = true := by rw [Share.hd_silent]; exact hs
    rcases hh with ⟨alts, e⟩ | ⟨L, e⟩ <;> simp [e, Head.silent] at hσ

/-! ## Droppable and funded shares, constructor by constructor -/

theorem forall₂_set {R : α → β → Prop} {x : α} {y : β} (hxy : R x y) :
    ∀ {l₁ : List α} {l₂ : List β} {i : Nat}, List.Forall₂ R l₁ l₂ → List.Forall₂ R (l₁.set i x) (l₂.set i y)
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, 0, .cons _ t => .cons hxy t
  | _ :: _, _ :: _, _ + 1, .cons h t => .cons h (forall₂_set hxy t)

section FnNode
variable {d : A → Bool} {v : W} {n : FnNode K} {ats : List A} {b₀ : B}

@[simp] theorem Share.layout_fn : (Share.fn n ats b₀ : Share A K B).layout = .base b₀ := rfl
@[simp] theorem Share.hollow_fn : (Share.fn n ats b₀ : Share A K B).hollow d = false := rfl
@[simp] theorem Share.silent_fn : (Share.fn n ats b₀ : Share A K B).silent d = false := rfl

end FnNode

end BorrowCheck.BL
