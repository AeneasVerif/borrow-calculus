module

public import BorrowCheck.BL.Sem.RawI

@[expose] public noncomputable section

/-! Narrowing a reference by what a read observes (BC's `match` through `&`): the exact subterm a reference
    reaches has, at a variant position, the single alternative whose tag the cell holds; the reference is then
    a reference at the type with that variant narrowed to the alternative, at its ROOT. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL

variable {A K B : Type} [Leaf K B]

/-- A step of a narrowing path: a tuple field, a constructor field, through a box. -/
inductive NStep
  | field (i : Nat)
  | cfield (n i : Nat)
  | box

/-- `U'` is `U` with the variant reached by `p` replaced by one of its alternatives, of tag `k`. -/
inductive Share.NarrowAt : Share A K B → List NStep → Nat → Share A K B → Prop
  | here {b : B} {alts : List (Nat × List (Share A K B))} {k : Nat} {σs : List (Share A K B)} :
      (k, σs) ∈ alts → NarrowAt (.variant b alts) [] k (.variant b [(k, σs)])
  | nom {b : B} {kc : K} {ats : List A} {σs : List (Share A K B)} {p : List NStep} {k : Nat} {U' : Share A K B} :
      NomAlt.allZero (Leaf.unfoldEx b kc ats σs) = true →
      NarrowAt (.variant b (Leaf.unfold b kc ats σs)) p k U' → NarrowAt (.nom b kc ats σs) p k U'
  | field {σs : List (Share A K B)} {i : Nat} {p : List NStep} {k : Nat} {σ' : Share A K B} (h : i < σs.length) :
      NarrowAt σs[i] p k σ' → NarrowAt (.tuple σs) (.field i :: p) k (.tuple (σs.set i σ'))
  | cfield {b : B} {n : Nat} {σs : List (Share A K B)} {i : Nat} {p : List NStep} {k : Nat} {σ' : Share A K B}
      (h : i < σs.length) :
      NarrowAt σs[i] p k σ' → NarrowAt (.variant b [(n, σs)]) (.cfield n i :: p) k (.variant b [(n, σs.set i σ')])
  | box {b : B} {τ : Share A K B} {p : List NStep} {k : Nat} {τ' : Share A K B} :
      NarrowAt τ p k τ' → NarrowAt (.ptr b τ) (.box :: p) k (.ptr b τ')
  | shr {b : B} {T : Share A K B} {a : A} {L : Layout B} {p : List NStep} {k : Nat} {T' : Share A K B} :
      NarrowAt T p k T' → NarrowAt (.ptr b (.life (.read T) a (.none L))) (.box :: p) k
        (.ptr b (.life (.read T') a (.none L)))
  | edit {b : B} {C P : Share A K B} {a : A} {L : Layout B} {p : List NStep} {k : Nat} {C' : Share A K B} :
      NarrowAt C p k C' → NarrowAt (.ptr b (.life (.edit C P) a (.none L))) (.box :: p) k
        (.ptr b (.life (.edit C' P) a (.none L)))
  | ended {m : A} {σ : Share A K B} {p : List NStep} {k : Nat} {σ' : Share A K B} :
      NarrowAt σ p k σ' → NarrowAt (.life .none m σ) p k (.life .none m σ')
  | shown {m : A} {σ : Share A K B} {p : List NStep} {k : Nat} {σ' : Share A K B} :
      NarrowAt σ p k σ' → NarrowAt (.life .show m σ) p k (.life .show m σ')
  | owner {C P κ : Share A K B} {a : A} {p : List NStep} {k : Nat} {C' : Share A K B} :
      NarrowAt C p k C' → NarrowAt (.life (.edit C P) a κ) p k (.life (.edit C' P) a κ)

/-- `a` is the atom of a reference a narrowing path goes through. -/
inductive Share.ReadAtom : Share A K B → List NStep → A → Prop
  | here {b : B} {T : Share A K B} {a : A} {L : Layout B} {p : List NStep} :
      ReadAtom (.ptr b (.life (.read T) a (.none L))) (.box :: p) a
  | shr {b : B} {T : Share A K B} {a a' : A} {L : Layout B} {p : List NStep} :
      ReadAtom T p a' → ReadAtom (.ptr b (.life (.read T) a (.none L))) (.box :: p) a'
  | nom {b : B} {kc : K} {ats : List A} {σs : List (Share A K B)} {p : List NStep} {a' : A} :
      ReadAtom (.variant b (Leaf.unfold b kc ats σs)) p a' → ReadAtom (.nom b kc ats σs) p a'
  | field {σs : List (Share A K B)} {i : Nat} {p : List NStep} {a' : A} (h : i < σs.length) :
      ReadAtom σs[i] p a' → ReadAtom (.tuple σs) (.field i :: p) a'
  | cfield {b : B} {n : Nat} {σs : List (Share A K B)} {i : Nat} {p : List NStep} {a' : A} (h : i < σs.length) :
      ReadAtom σs[i] p a' → ReadAtom (.variant b [(n, σs)]) (.cfield n i :: p) a'
  | box {b : B} {τ : Share A K B} {p : List NStep} {a' : A} : ReadAtom τ p a' → ReadAtom (.ptr b τ) (.box :: p) a'
  | editHere {b : B} {C P : Share A K B} {a : A} {L : Layout B} {p : List NStep} :
      ReadAtom (.ptr b (.life (.edit C P) a (.none L))) (.box :: p) a
  | edit {b : B} {C P : Share A K B} {a a' : A} {L : Layout B} {p : List NStep} :
      ReadAtom C p a' → ReadAtom (.ptr b (.life (.edit C P) a (.none L))) (.box :: p) a'
  | ended {m a' : A} {σ : Share A K B} {p : List NStep} : ReadAtom σ p a' → ReadAtom (.life .none m σ) p a'
  | shown {m a' : A} {σ : Share A K B} {p : List NStep} : ReadAtom σ p a' → ReadAtom (.life .show m σ) p a'
  | ownerHere {C P κ : Share A K B} {a : A} {p : List NStep} : ReadAtom (.life (.edit C P) a κ) p a
  | owner {C P κ : Share A K B} {a a' : A} {p : List NStep} :
      ReadAtom C p a' → ReadAtom (.life (.edit C P) a κ) p a'

/-- `m` is the atom of a lender a narrowing path crosses. -/
inductive Share.LoanAtom : Share A K B → List NStep → A → Prop
  | here {m : A} {σ : Share A K B} {p : List NStep} : LoanAtom (.life .none m σ) p m
  | ended {m a' : A} {σ : Share A K B} {p : List NStep} : LoanAtom σ p a' → LoanAtom (.life .none m σ) p a'
  | shown {m a' : A} {σ : Share A K B} {p : List NStep} : LoanAtom σ p a' → LoanAtom (.life .show m σ) p a'
  | shr {b : B} {T : Share A K B} {a a' : A} {L : Layout B} {p : List NStep} :
      LoanAtom T p a' → LoanAtom (.ptr b (.life (.read T) a (.none L))) (.box :: p) a'
  | nom {b : B} {kc : K} {ats : List A} {σs : List (Share A K B)} {p : List NStep} {a' : A} :
      LoanAtom (.variant b (Leaf.unfold b kc ats σs)) p a' → LoanAtom (.nom b kc ats σs) p a'
  | field {σs : List (Share A K B)} {i : Nat} {p : List NStep} {a' : A} (h : i < σs.length) :
      LoanAtom σs[i] p a' → LoanAtom (.tuple σs) (.field i :: p) a'
  | cfield {b : B} {n : Nat} {σs : List (Share A K B)} {i : Nat} {p : List NStep} {a' : A} (h : i < σs.length) :
      LoanAtom σs[i] p a' → LoanAtom (.variant b [(n, σs)]) (.cfield n i :: p) a'
  | box {b : B} {τ : Share A K B} {p : List NStep} {a' : A} : LoanAtom τ p a' → LoanAtom (.ptr b τ) (.box :: p) a'
  | edit {b : B} {C P : Share A K B} {a a' : A} {L : Layout B} {p : List NStep} :
      LoanAtom C p a' → LoanAtom (.ptr b (.life (.edit C P) a (.none L))) (.box :: p) a'
  | owner {C P κ : Share A K B} {a a' : A} {p : List NStep} :
      LoanAtom C p a' → LoanAtom (.life (.edit C P) a κ) p a'

end BorrowCheck.BL

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI BigSepL
open Islands2 (Codes)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)
local notation "Tk" => IslandsG.Tk (interp := interpI (GF := GF) (Loc := Loc) (K := K) (B := B))

/-- The place reached from `ℓ` along `p` in the state `S`: fields by location, a box by the pointer its cell
    holds. -/
inductive Reach (S : Mem.St GF) : Loc → List NStep → Loc → Prop
  | nil {ℓ : Loc} : Reach S ℓ [] ℓ
  | field {ℓ ℓk : Loc} {i : Nat} {p : List NStep} : Reach S (Mem.field GF ℓ i) p ℓk → Reach S ℓ (.field i :: p) ℓk
  | cfield {ℓ ℓk : Loc} {n i : Nat} {p : List NStep} :
      Reach S (Mem.cfield GF ℓ n i) p ℓk → Reach S ℓ (.cfield n i :: p) ℓk
  | box {ℓ ℓ' ℓk : Loc} {v : Val} {b : B} {L : Layout B} {p : List NStep} :
      Mem.reads S ℓ v → Mem.IsPtr (GF := GF) v b ℓ' L → Reach S ℓ' p ℓk → Reach S ℓ (.box :: p) ℓk

variable {σ τ U : Share CAtom K B} {a : Atom} {ℓ : Loc} {b : B} {L : Layout B}

/-- The references a narrowing path goes through are alive in `w`, the lenders it crosses ended. -/
def _root_.BorrowCheck.BL.Share.LiveOn (U : Share CAtom K B) (p : List NStep) (w : World) : Prop :=
  (∀ a, U.ReadAtom p a → a.atom ∉ w.dead) ∧ ∀ a, U.LoanAtom p a → a.atom ∈ w.dead

/-- The references a narrowing path goes through are alive now, the lenders it crosses ended. -/
def readLiveN (U : Share CAtom K B) (p : List NStep) : T := now fun w => U.LiveOn p w

instance readLiveN_persistent {U : Share CAtom K B} {p : List NStep} :
    Persistent (readLiveN (GF := GF) (Loc := Loc) U p) := by unfold readLiveN; infer_instance

instance readLiveN_affine {U : Share CAtom K B} {p : List NStep} :
    Affine (readLiveN (GF := GF) (Loc := Loc) U p) := by unfold readLiveN; infer_instance

private instance : Nonempty CAtom := ⟨⟨0, 0⟩⟩

theorem readLiveN_of {P Q : Atom → Prop} {U : Share CAtom K B} {p : List NStep} (h : ∀ a, U.ReadAtom p a → P a.atom)
    (hd : ∀ a, U.LoanAtom p a → Q a.atom) :
    iprop(□ (∀ a, ⌜P a⌝ → alive a) ∗ □ (∀ a, ⌜Q a⌝ → dead a)) ⊢@{T} readLiveN U p := by
  unfold readLiveN Share.LiveOn
  refine (sep_mono ((forall_intro fun a => ?_).trans (now_forall (ν := fun a (w : World) => U.ReadAtom p a → a.atom ∉ w.dead)).2)
    ((forall_intro fun a => ?_).trans (now_forall (ν := fun a (w : World) => U.LoanAtom p a → a.atom ∈ w.dead)).2)).trans
    (now_sep_now (ν := fun w : World => ∀ a, U.ReadAtom p a → a.atom ∉ w.dead) (μ := fun w : World => ∀ a, U.LoanAtom p a → a.atom ∈ w.dead))
  · iintro #H
    by_cases hr : U.ReadAtom p a
    · ihave Ha := H $$ %a.atom %(h a hr)
      iapply (now_mono (ν := fun w : World => a.atom ∉ w.dead) (μ := fun w : World => U.ReadAtom p a → a.atom ∉ w.dead)
        fun _ h' _ => h' : now (fun w : World => a.atom ∉ w.dead) ⊢@{T} _)
      unfold alive; iexact Ha
    · iapply (now_intro (ν := fun w : World => U.ReadAtom p a → a.atom ∉ w.dead) fun _ h' => absurd h' hr : emp ⊢@{T} _)
      iempintro
  · iintro #H
    by_cases hr : U.LoanAtom p a
    · ihave Ha := H $$ %a.atom %(hd a hr)
      iapply (now_mono (ν := fun w : World => a.atom ∈ w.dead) (μ := fun w : World => U.LoanAtom p a → a.atom ∈ w.dead)
        fun _ h' _ => h' : now (fun w : World => a.atom ∈ w.dead) ⊢@{T} _)
      unfold dead; iexact Ha
    · iapply (now_intro (ν := fun w : World => U.LoanAtom p a → a.atom ∈ w.dead) fun _ h' => absurd h' hr : emp ⊢@{T} _)
      iempintro

end BorrowCheck.BL.RawI
