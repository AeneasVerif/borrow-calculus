module

public import BorrowCheck.BL.Sem.CodeLoc

@[expose] public noncomputable section

/-! Deep normal form, now: no loan nor lender at a dead atom in the owned structure of a share (through tuples, the
    alternatives of a variant, owned pointers and pins; not into a borrow's key nor into a loan's promise). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL

variable {A K B : Type} [Leaf K B]

mutual
/-- No loan nor lender at an atom `d` says dead in the owned structure of a share. -/
def Share.dnf (d : A → Bool) : Share A K B → Bool
  | .tuple σs => Share.dnfs d σs
  | .variant _ alts => Share.dnfAlts d alts
  | .ptr _ σ => σ.dnf d
  | .pin _ σ => σ.dnf d
  | .ex _ σ => σ.dnf d
  | .life .none a _ => !d a
  | .life .show a _ => !d a
  | .life (.edit _ _) _ (.none _) => true
  | .life (.edit _ _) a σ => !d a && σ.silent d
  | _ => true

def Share.dnfs (d : A → Bool) : List (Share A K B) → Bool
  | [] => true
  | σ :: σs => σ.dnf d && Share.dnfs d σs

def Share.dnfAlts (d : A → Bool) : List (Nat × List (Share A K B)) → Bool
  | [] => true
  | (_, σs) :: alts => Share.dnfs d σs && Share.dnfAlts d alts
end

mutual
/-- The registry's test: as `dnf`, through dead borrowers over a continuation. -/
def Share.dnfG (d : A → Bool) : Share A K B → Bool
  | .tuple σs => Share.dnfGs d σs
  | .variant _ alts => Share.dnfGAlts d alts
  | .ptr _ σ => σ.dnfG d
  | .pin _ σ => σ.dnfG d
  | .ex _ σ => σ.dnfG d
  | .life .none a _ => !d a
  | .life .show a _ => !d a
  | .life (.edit _ _) _ (.none _) => true
  | .life (.edit _ _) a σ => !d a || σ.dnfG d
  | _ => true

def Share.dnfGs (d : A → Bool) : List (Share A K B) → Bool
  | [] => true
  | σ :: σs => σ.dnfG d && Share.dnfGs d σs

def Share.dnfGAlts (d : A → Bool) : List (Nat × List (Share A K B)) → Bool
  | [] => true
  | (_, σs) :: alts => Share.dnfGs d σs && Share.dnfGAlts d alts
end

end BorrowCheck.BL

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K]
  [DecidableEq B]

local notation "T" => tProp GF (LCode Loc K B)

variable {σ P : Share CAtom K B} {σs : List (Share CAtom K B)} {a : CAtom} {b : B} {n x : Nat}

/-- `σ` is deeply normal now. -/
def dnfN (σ : Share CAtom K B) : T := now fun w => σ.dnf (Worlds.dead w) = true


/-- The fields `σs` are deeply normal now. -/
def dnfsN (σs : List (Share CAtom K B)) : T := now fun w => Share.dnfs (Worlds.dead w) σs = true

instance dnfN_persistent : Persistent (dnfN (GF := GF) (Loc := Loc) σ) := now_persistent
instance dnfN_affine : Affine (dnfN (GF := GF) (Loc := Loc) σ) := now_affine
instance dnfsN_persistent : Persistent (dnfsN (GF := GF) (Loc := Loc) σs) := now_persistent
instance dnfsN_affine : Affine (dnfsN (GF := GF) (Loc := Loc) σs) := now_affine

theorem dnfN_of (h : ∀ d, σ.dnf d = true) : emp ⊢@{T} dnfN σ := now_intro fun _ => h _

theorem dnfN_tuple : dnfN (.tuple σs) ⊣⊢@{T} dnfsN σs := by
  unfold dnfN dnfsN; simp only [Share.dnf]; exact .rfl

theorem dnfN_variant1 {σs : List (Share CAtom K B)} : dnfN (.variant b [(n, σs)]) ⊣⊢@{T} dnfsN σs := by
  unfold dnfN dnfsN; simp only [Share.dnf, Share.dnfAlts, Bool.and_true]; exact .rfl

theorem dnfN_ptr : dnfN (.ptr b σ) ⊣⊢@{T} dnfN σ := by unfold dnfN; simp only [Share.dnf]; exact .rfl

theorem dnfN_pin : dnfN (.pin x σ) ⊣⊢@{T} dnfN σ := by unfold dnfN; simp only [Share.dnf]; exact .rfl

theorem dnfN_ex {ats : List CAtom} : dnfN (.ex ats σ) ⊣⊢@{T} dnfN σ := by
  unfold dnfN; simp only [Share.dnf]; exact .rfl

theorem dnfN_loan : dnfN (.life .none a P) ⊣⊢@{T} alive a.atom := by
  unfold dnfN alive
  constructor <;> refine now_mono fun w h => ?_
  · simp only [Share.dnf, Bool.not_eq_eq_eq_not, Bool.not_true] at h; exact alive_iff.2 h
  · simp only [Share.dnf, Bool.not_eq_eq_eq_not, Bool.not_true]; exact alive_iff.1 h

theorem dnfN_show : dnfN (.life .show a P) ⊣⊢@{T} alive a.atom := by
  unfold dnfN alive
  constructor <;> refine now_mono fun w h => ?_
  · simp only [Share.dnf, Bool.not_eq_eq_eq_not, Bool.not_true] at h; exact alive_iff.2 h
  · simp only [Share.dnf, Bool.not_eq_eq_eq_not, Bool.not_true]; exact alive_iff.1 h

theorem dnfsN_nil : emp ⊢@{T} dnfsN ([] : List (Share CAtom K B)) := now_intro fun _ => rfl

theorem dnfsN_cons_intro : dnfN σ ∗ dnfsN σs ⊢@{T} dnfsN (σ :: σs) :=
  now_sep_now.trans (now_mono fun _ h => by simp only [Share.dnfs, h.1, h.2, Bool.and_self])

theorem dnfsN_head : dnfsN (σ :: σs) ⊢@{T} dnfN σ :=
  now_mono fun _ h => by simp only [Share.dnfs, Bool.and_eq_true] at h; exact h.1

theorem dnfsN_tail : dnfsN (σ :: σs) ⊢@{T} dnfsN σs :=
  now_mono fun _ h => by simp only [Share.dnfs, Bool.and_eq_true] at h; exact h.2

theorem dnfN_loan_dead : dnfN (.life .none a P) ∗ Timed.dead a.atom ⊢@{T} False :=
  (sep_mono_left dnfN_loan.1).trans (sep_symm.trans dead_alive)

theorem dnfN_show_dead : dnfN (.life .show a P) ∗ Timed.dead a.atom ⊢@{T} False :=
  (sep_mono_left dnfN_show.1).trans (sep_symm.trans dead_alive)

/-- `σ` passes the registry's test now. -/
def dnfGN (σ : Share CAtom K B) : T := now fun w => σ.dnfG (Worlds.dead w) = true

def dnfGsN (σs : List (Share CAtom K B)) : T := now fun w => Share.dnfGs (Worlds.dead w) σs = true

instance dnfGN_persistent : Persistent (dnfGN (GF := GF) (Loc := Loc) σ) := now_persistent
instance dnfGN_affine : Affine (dnfGN (GF := GF) (Loc := Loc) σ) := now_affine
instance dnfGsN_persistent : Persistent (dnfGsN (GF := GF) (Loc := Loc) σs) := now_persistent
instance dnfGsN_affine : Affine (dnfGsN (GF := GF) (Loc := Loc) σs) := now_affine

theorem dnfGN_of (h : ∀ d, σ.dnfG d = true) : emp ⊢@{T} dnfGN σ := now_intro fun _ => h _

theorem dnfGN_tuple : dnfGN (.tuple σs) ⊣⊢@{T} dnfGsN σs := by
  unfold dnfGN dnfGsN; simp only [Share.dnfG]; exact .rfl

theorem dnfGN_variant1 {σs : List (Share CAtom K B)} : dnfGN (.variant b [(n, σs)]) ⊣⊢@{T} dnfGsN σs := by
  unfold dnfGN dnfGsN; simp only [Share.dnfG, Share.dnfGAlts, Bool.and_true]; exact .rfl

theorem dnfGN_ptr : dnfGN (.ptr b σ) ⊣⊢@{T} dnfGN σ := by unfold dnfGN; simp only [Share.dnfG]; exact .rfl

theorem dnfGN_pin : dnfGN (.pin x σ) ⊣⊢@{T} dnfGN σ := by unfold dnfGN; simp only [Share.dnfG]; exact .rfl

theorem dnfGN_ex {ats : List CAtom} : dnfGN (.ex ats σ) ⊣⊢@{T} dnfGN σ := by
  unfold dnfGN; simp only [Share.dnfG]; exact .rfl

theorem dnfGN_loan : dnfGN (.life .none a P) ⊣⊢@{T} alive a.atom := by
  unfold dnfGN alive
  constructor <;> refine now_mono fun w h => ?_
  · simp only [Share.dnfG, Bool.not_eq_eq_eq_not, Bool.not_true] at h; exact alive_iff.2 h
  · simp only [Share.dnfG, Bool.not_eq_eq_eq_not, Bool.not_true]; exact alive_iff.1 h

theorem dnfGN_show : dnfGN (.life .show a P) ⊣⊢@{T} alive a.atom := by
  unfold dnfGN alive
  constructor <;> refine now_mono fun w h => ?_
  · simp only [Share.dnfG, Bool.not_eq_eq_eq_not, Bool.not_true] at h; exact alive_iff.2 h
  · simp only [Share.dnfG, Bool.not_eq_eq_eq_not, Bool.not_true]; exact alive_iff.1 h

theorem dnfGsN_nil : emp ⊢@{T} dnfGsN ([] : List (Share CAtom K B)) := now_intro fun _ => rfl

theorem dnfGsN_cons_intro : dnfGN σ ∗ dnfGsN σs ⊢@{T} dnfGsN (σ :: σs) :=
  now_sep_now.trans (now_mono fun _ h => by simp only [Share.dnfGs, h.1, h.2, Bool.and_self])

theorem dnfGsN_head : dnfGsN (σ :: σs) ⊢@{T} dnfGN σ :=
  now_mono fun _ h => by simp only [Share.dnfGs, Bool.and_eq_true] at h; exact h.1

theorem dnfGsN_tail : dnfGsN (σ :: σs) ⊢@{T} dnfGsN σs :=
  now_mono fun _ h => by simp only [Share.dnfGs, Bool.and_eq_true] at h; exact h.2

theorem dnfGN_edit_alive {C P : Share CAtom K B} : alive a.atom ⊢@{T} dnfGN (.life (.edit C P) a σ) :=
  now_mono fun _ h => by cases σ <;> simp [Share.dnfG, alive_iff.1 h]

theorem dnfGN_edit_cont {C P : Share CAtom K B} : dnfGN σ ⊢@{T} dnfGN (.life (.edit C P) a σ) :=
  now_mono fun _ h => by cases σ <;> simp_all [Share.dnfG]

theorem dnfGN_edit_dead {C P : Share CAtom K B} : dnfGN (.life (.edit C P) a σ) ∗ Timed.dead a.atom ⊢@{T} dnfGN σ :=
  now_sep_now.trans <| now_mono fun _ ⟨h, ha⟩ => by
    cases σ <;> simp_all [Share.dnfG, IslandsReal.dead_iff.2 ha]

/-- A deeply normal live borrower over a continuation: the continuation is vacant. -/
theorem dnfN_edit_alive {C P : Share CAtom K B} :
    alive a.atom ∗ vacantN σ ⊢@{T} dnfN (.life (.edit C P) a σ) :=
  now_sep_now.trans <| now_mono fun _ ⟨h, hs⟩ => by cases σ <;> simp_all [Share.dnf, alive_iff.1 h]

theorem dnfN_edit_dead {C P : Share CAtom K B} (hn : ∀ L, σ ≠ .none L) :
    dnfN (.life (.edit C P) a σ) ∗ Timed.dead a.atom ⊢@{T} False :=
  now_sep_now.trans <| (now_elim (φ := False) fun _ ⟨h, ha⟩ => by
    cases σ <;> simp_all [Share.dnf, IslandsReal.dead_iff.2 ha]).trans (pure_elim' False.elim)

theorem dnfN_edit_alive_vacant {C P : Share CAtom K B} (hn : ∀ L, σ ≠ .none L) :
    dnfN (.life (.edit C P) a σ) ⊢@{T} vacantN σ :=
  now_mono fun _ h => by cases σ <;> simp_all [Share.dnf]

/-- The test of `dnfGN`, for the registry's normalisation. -/
def dnfT (w : World) (c : LCode Loc K B) : Prop := c.1.dnfG (Worlds.dead w) = true

end BorrowCheck.BL.RawI
