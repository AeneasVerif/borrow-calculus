module

public import BorrowCheck.BL.Sem.RawI
public import BorrowCheck.BL.Sem.HeadRealLoc
public import BorrowCheck.BL.Logic.IslandsFz

@[expose] public noncomputable section

/-! L4: the node at the head of a share (through pins and owners over a continuation); a content whose head is a loan
    or a lender holds exactly one end that is not a key (`rawI_headFp`); the certified head chain (`ChX`) and its next
    member at a head end (`ChX.next`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B]

/-- `ν` is at the head of `σ`: through pins and owners over a continuation. -/
inductive HeadAt : Share CAtom K B → Share CAtom K B → Prop
  | here {σ : Share CAtom K B} : HeadAt σ σ
  | pin {x : Nat} {σ ν : Share CAtom K B} : HeadAt σ ν → HeadAt (.pin x σ) ν
  | owner {C P σ ν : Share CAtom K B} {a : CAtom} : (∀ L, σ ≠ .none L) → HeadAt σ ν →
      HeadAt (.life (.edit C P) a σ) ν

theorem atHead_headAt {w : World} {σ : Share CAtom K B} {e : Islands2.End (IslandsReal.Code K B)}
    (h : IslandsReal.AtHead w σ e) :
    (∀ y T, e = .claim y T → HeadAt σ (.life .none y T)) ∧ (∀ y T, e = .show y T → HeadAt σ (.life .show y T)) := by
  induction h with
  | pin _ ih => exact ⟨fun y T he => .pin (ih.1 y T he), fun y T he => .pin (ih.2 y T he)⟩
  | @owner C P a σ e _ h ih =>
    have hn : ∀ L, σ ≠ .none L := by intro L hL; subst hL; cases h
    exact ⟨fun y T he => .owner hn (ih.1 y T he), fun y T he => .owner hn (ih.2 y T he)⟩
  | claim => exact ⟨fun y T he => (by cases he; exact .here), fun _ _ he => (by cases he)⟩
  | «show» => exact ⟨fun _ _ he => (by cases he), fun y T he => (by cases he; exact .here)⟩

/-- A content whose head is a loan or a lender holds one end that is not a key: the loan's claim, the lender's show
    key at a code cut to the node. -/
def HeadFp (c : LCode Loc K B) (f : Finset (Islands2.End (LCode Loc K B))) : Prop :=
  (∀ m P, HeadAt c.1 (.life .none m P) → Islands2.End.claim m ((P, c.2) : LCode Loc K B) ∈ f ∧
    ∀ e ∈ f, (∀ t md k p, e ≠ .key t md k p) → e = .claim m (P, c.2)) ∧
  (∀ m X, HeadAt c.1 (.life .show m X) → ∃ σ : Share CAtom K B, Share.Cut σ X ∧
    Islands2.End.show m ((σ, c.2) : LCode Loc K B) ∈ f ∧
    ∀ e ∈ f, (∀ t md k p, e ≠ .key t md k p) → e = .show m (σ, c.2))

theorem headFp_triv {σ : Share CAtom K B} (h1 : ∀ m P, σ ≠ .life .none m P) (h2 : ∀ m X, σ ≠ .life .show m X)
    (h3 : ∀ x σ', σ ≠ .pin x σ') (h4 : ∀ C P a σ', σ = .life (.edit C P) a σ' → ∃ L, σ' = .none L) (ℓ : Loc)
    (f : Finset (Islands2.End (LCode Loc K B))) : HeadFp ((σ, ℓ) : LCode Loc K B) f := by
  constructor
  · intro m P h
    cases h with
    | here => exact absurd rfl (h1 m P)
    | pin _ => exact absurd rfl (h3 _ _)
    | owner hn _ => obtain ⟨L, hL⟩ := h4 _ _ _ _ rfl; exact absurd hL (hn L)
  · intro m X h
    cases h with
    | here => exact absurd rfl (h2 m X)
    | pin _ => exact absurd rfl (h3 _ _)
    | owner hn _ => obtain ⟨L, hL⟩ := h4 _ _ _ _ rfl; exact absurd hL (hn L)

theorem headFp_pin {x : Nat} {σ : Share CAtom K B} {ℓ : Loc} {f : Finset (Islands2.End (LCode Loc K B))}
    (h : HeadFp ((σ, ℓ) : LCode Loc K B) f) : HeadFp ((.pin x σ, ℓ) : LCode Loc K B) f := by
  constructor
  · intro m P h'
    cases h' with
    | pin h' => exact h.1 m P h'
  · intro m X h'
    cases h' with
    | pin h' => exact h.2 m X h'

theorem headFp_owner {C P σ : Share CAtom K B} {a : CAtom} {ℓ : Loc} {s : Slot}
    {f : Finset (Islands2.End (LCode Loc K B))} (h : HeadFp ((σ, ℓ) : LCode Loc K B) f) :
    HeadFp ((.life (.edit C P) a σ, ℓ) : LCode Loc K B)
      ({Islands2.End.key s .own ((C, ℓ) : LCode Loc K B) (P, ℓ)} ∪ f) := by
  have hk : ∀ e ∈ ({Islands2.End.key s .own ((C, ℓ) : LCode Loc K B) (P, ℓ)} ∪ f),
      (∀ t md k p, e ≠ .key t md k p) → e ∈ f := fun e he hk =>
    (Finset.mem_union.1 he).resolve_left fun h' => hk _ _ _ _ (Finset.mem_singleton.1 h')
  constructor
  · intro m P' h'
    cases h' with
    | owner _ h' =>
      obtain ⟨hm, hu⟩ := h.1 m P' h'
      exact ⟨Finset.mem_union_right _ hm, fun e he hke => hu e (hk e he hke) hke⟩
  · intro m X h'
    cases h' with
    | owner _ h' =>
      obtain ⟨σ', hc, hm, hu⟩ := h.2 m X h'
      exact ⟨σ', hc, Finset.mem_union_right _ hm, fun e he hke => hu e (hk e he hke) hke⟩

local notation "T" => tProp GF (LCode Loc K B)

variable [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

theorem liftI_atH {X : IProp GF} {w : World} {f : Finset (Islands2.End (LCode Loc K B))} :
    (liftI X : T) w f ⊢ ⌜f = ∅⌝ := and_elim_l

theorem liftI_sep_atH {X : IProp GF} {Q : T} {w : World} {f : Finset (Islands2.End (LCode Loc K B))} :
    (iprop(liftI X ∗ Q) : T) w f ⊢ Q w f :=
  Graded.sep_elim_at fun f₁ f₂ hf _ => by
    iintro ⟨H1, H2⟩
    icases (liftI_atH (X := X) (w := w) (f := f₁)) $$ H1 with %h1
    subst h1 hf
    rw [Finset.empty_union]
    iexact H2

theorem pure_sep_pureH {φ ψ χ : Prop} (h : φ → ψ → χ) : (iprop(⌜φ⌝ ∗ ⌜ψ⌝) : IProp GF) ⊢ ⌜χ⌝ := by
  iintro ⟨%a, %b⟩
  ipureintro
  exact h a b

theorem rawI_headFp_aux : ∀ (n : Nat) (σ : Share CAtom K B) (ℓ : Loc) (w : World)
    (f : Finset (Islands2.End (LCode Loc K B))), σ.size < n →
    (rawI (GF := GF) σ ℓ : T) w f ⊢ ⌜HeadFp ((σ, ℓ) : LCode Loc K B) f⌝
  | 0, _, _, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, σ, ℓ, w, f, hn => by
    by_cases e1 : ∃ m P, σ = .life .none m P
    · obtain ⟨a, P, rfl⟩ := e1
      rw [rawI_loan]
      refine liftI_sep_atH.trans (and_elim_l.trans (pure_mono ?_))
      intro hf
      subst hf
      constructor
      · intro m P' h
        cases h
        exact ⟨Finset.mem_singleton_self _, fun e he _ => Finset.mem_singleton.1 he⟩
      · intro m X h
        cases h
    by_cases e2 : ∃ m X, σ = .life .show m X
    · obtain ⟨a, X, rfl⟩ := e2
      rw [rawI_show]
      refine exists_at₂.1.trans (exists_elim fun pk => and_elim_l.trans (pure_mono fun hf => ?_))
      subst hf
      constructor
      · intro m P h
        cases h
      · intro m X' h
        cases h
        exact ⟨X, .refl, Finset.mem_singleton_self _, fun e he _ => Finset.mem_singleton.1 he⟩
    by_cases e3 : ∃ x σ', σ = .pin x σ'
    · obtain ⟨x, σ', rfl⟩ := e3
      have hn' : σ'.size < n := by simp only [Share.size] at hn; omega
      rw [rawI]
      exact and_elim_r.trans ((rawI_headFp_aux n σ' ℓ w f hn').trans (pure_mono headFp_pin))
    by_cases e4 : ∃ C P a σ', σ = .life (.edit C P) a σ' ∧ ∀ L, σ' ≠ .none L
    · obtain ⟨C, P, a, σ', rfl, hnn⟩ := e4
      have hn' : σ'.size < n := by simp only [Share.size, Access.size] at hn; omega
      rw [rawI_owner hnn]
      refine liftI_sep_atH.trans ?_
      refine Graded.sep_elim_at fun f₁ f₂ hf _ => ?_
      refine (sep_mono and_elim_l ((ownerK_rawI (s := a) w f₂).trans (rawI_headFp_aux n σ' ℓ w f₂ hn'))).trans
        (pure_sep_pureH fun h₁ H => ?_)
      subst h₁ hf
      exact headFp_owner H
    refine pure_intro (headFp_triv (fun m P h => e1 ⟨m, P, h⟩) (fun m X h => e2 ⟨m, X, h⟩)
      (fun x σ' h => e3 ⟨x, σ', h⟩) (fun C P a σ' h => ?_) ℓ f)
    by_contra hc
    push Not at hc
    exact e4 ⟨C, P, a, σ', h, hc⟩

/-- A content whose head is a loan or a lender holds exactly one end that is not a key. -/
theorem rawI_headFp (σ : Share CAtom K B) (ℓ : Loc) (w : World) (f : Finset (Islands2.End (LCode Loc K B))) :
    (rawI (GF := GF) σ ℓ : T) w f ⊢ ⌜HeadFp ((σ, ℓ) : LCode Loc K B) f⌝ :=
  rawI_headFp_aux _ σ ℓ w f (Nat.lt_succ_self _)

theorem strip_headFp {σ : Share CAtom K B} {ℓ : Loc} {g : Finset (Islands2.End (LCode Loc K B))} :
    stripAt g (rawI (GF := GF) σ ℓ) ⊢@{T} ⌜HeadFp ((σ, ℓ) : LCode Loc K B) g⌝ :=
  entails_iff₂.mpr fun w _ => by rw [stripAt_at]; exact and_elim_r.trans (rawI_headFp σ ℓ w g)

/-! ## The certified head chain -/

end BorrowCheck.BL.RawI
