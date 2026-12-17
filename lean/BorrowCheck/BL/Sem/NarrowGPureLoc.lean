module

public import BorrowCheck.BL.Sem.NarrowPPureLoc

@[expose] public noncomputable section

/-! The narrowing's path with the bound's lender step `shr` (`SStepG`, `GetAtG`, `SetAtG`) and the walk `STKg`: the
    bound's key / owner atoms alive (K2), its crossed loans dead, the witness's owners alive and hollow (FACE).
    `STKgQ` asks `Q` of the bound's owner continuation: `STKg` nothing, `STKg4` the built K4. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL

open BorrowCheck.BC FromBC
open Worlds (dead dead_mono)

inductive SStepG where
  | tup (i : Nat)
  | con (n j : Nat)
  | box
  | ref
  | loan
  | shr
  | key
  | own

section Path

variable {A K B : Type} [Leaf K B]

inductive GetAtG (old : Share A K B) : Share A K B → List SStepG → Prop
  | nil : GetAtG old old []
  | tup {Us : List (Share A K B)} {i : Nat} {u : Share A K B} {P : List SStepG} :
      Us[i]? = some u → GetAtG old u P → GetAtG old (.tuple Us) (.tup i :: P)
  | con {b : B} {n : Nat} {us : List (Share A K B)} {j : Nat} {u : Share A K B} {P : List SStepG} :
      us[j]? = some u → GetAtG old u P → GetAtG old (.variant b [(n, us)]) (.con n j :: P)
  | box {b : B} {u : Share A K B} {P : List SStepG} : Leaf.isRef (K := K) b = false → u.pinOf = Option.none →
      GetAtG old u P → GetAtG old (.ptr b u) (.box :: P)
  | ref {b : B} {u : Share A K B} {P : List SStepG} : Leaf.isRef (K := K) b = true → u.pinOf = Option.none →
      GetAtG old u P → GetAtG old (.ptr b u) (.ref :: P)
  | loan {m : A} {u : Share A K B} {P : List SStepG} : GetAtG old u P → GetAtG old (.life .none m u) (.loan :: P)
  | shr {m : A} {u : Share A K B} {P : List SStepG} : GetAtG old u P → GetAtG old (.life .show m u) (.shr :: P)
  | key {a : A} {C P₁ : Share A K B} {L : Layout B} {P : List SStepG} :
      GetAtG old C P → GetAtG old (.life (.edit C P₁) a (.none L)) (.key :: P)
  | own {a m : A} {C P₁ F : Share A K B} {P : List SStepG} : GetAtG old C P →
      GetAtG old (.life (.edit C P₁) a (.life .none m F)) (.own :: P)

inductive SetAtG (old new : Share A K B) : Share A K B → List SStepG → Share A K B → Prop
  | nil : SetAtG old new old [] new
  | tup {Us : List (Share A K B)} {i : Nat} {u u' : Share A K B} {P : List SStepG} :
      Us[i]? = some u → SetAtG old new u P u' → SetAtG old new (.tuple Us) (.tup i :: P) (.tuple (Us.set i u'))
  | con {b : B} {n : Nat} {us : List (Share A K B)} {j : Nat} {u u' : Share A K B} {P : List SStepG} :
      us[j]? = some u → SetAtG old new u P u' →
      SetAtG old new (.variant b [(n, us)]) (.con n j :: P) (.variant b [(n, us.set j u')])
  | box {b : B} {u u' : Share A K B} {P : List SStepG} : Leaf.isRef (K := K) b = false → u.pinOf = Option.none →
      SetAtG old new u P u' → SetAtG old new (.ptr b u) (.box :: P) (.ptr b u')
  | ref {b : B} {u u' : Share A K B} {P : List SStepG} : Leaf.isRef (K := K) b = true → u.pinOf = Option.none →
      SetAtG old new u P u' → SetAtG old new (.ptr b u) (.ref :: P) (.ptr b u')
  | loan {m : A} {u u' : Share A K B} {P : List SStepG} :
      SetAtG old new u P u' → SetAtG old new (.life .none m u) (.loan :: P) (.life .none m u')
  | shr {m : A} {u u' : Share A K B} {P : List SStepG} :
      SetAtG old new u P u' → SetAtG old new (.life .show m u) (.shr :: P) (.life .show m u')
  | key {a : A} {C C' P₁ : Share A K B} {L : Layout B} {P : List SStepG} :
      SetAtG old new C P C' →
      SetAtG old new (.life (.edit C P₁) a (.none L)) (.key :: P) (.life (.edit C' P₁) a (.none L))
  | own {a m : A} {C C' P₁ F : Share A K B} {P : List SStepG} : SetAtG old new C P C' →
      SetAtG old new (.life (.edit C P₁) a (.life .none m F)) (.own :: P) (.life (.edit C' P₁) a (.life .none m F))

theorem SetAtG.getAtG {old new U U' : Share A K B} {P : List SStepG} (h : SetAtG old new U P U') :
    GetAtG old U P := by
  induction h with
  | nil => exact .nil
  | tup hu _ ih => exact .tup hu ih
  | con hu _ ih => exact .con hu ih
  | box hk hp _ ih => exact .box hk hp ih
  | ref hk hp _ ih => exact .ref hk hp ih
  | loan _ ih => exact .loan ih
  | shr _ ih => exact .shr ih
  | key _ ih => exact .key ih
  | own _ ih => exact .own ih

theorem SetAtG.pinOf {old new U U' : Share A K B} {P : List SStepG} (h : SetAtG old new U P U')
    (hp : new.pinOf = old.pinOf) : U'.pinOf = U.pinOf := by
  cases h with
  | nil => exact hp
  | _ => rfl

theorem SetAtG.layout {old new U U' : Share A K B} {P : List SStepG} (h : SetAtG old new U P U')
    (hl : new.layout = old.layout) : U'.layout = U.layout := by
  induction h with
  | nil => exact hl
  | @tup Us i u u' P hu _ ih =>
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    simp only [Share.layout, Share.layouts_eq, List.map_set, ih]
    rw [← List.getElem_map Share.layout (h := by simpa using hi), List.set_getElem_self]
  | con => rfl
  | box _ _ _ ih => simp only [Share.layout, ih]
  | ref _ _ _ ih => simp only [Share.layout, ih]
  | loan _ ih => simp only [Share.layout, ih]
  | shr _ ih => simp only [Share.layout, ih]
  | key => rfl
  | own => rfl

theorem SetAtG.hollow {old new U U' : Share A K B} {P : List SStepG} (h : SetAtG old new U P U')
    (hp : new.pinOf = old.pinOf) (hs : ∀ d, new.hollow d = old.hollow d) (d : A → Bool) :
    U'.hollow d = U.hollow d := by
  induction h with
  | nil => exact hs d
  | box _ _ h' ih => simp only [Share.hollow, ih, h'.pinOf hp]
  | ref _ _ h' ih => simp only [Share.hollow, ih, h'.pinOf hp]
  | loan _ ih => simp only [Share.hollow, ih]
  | shr _ ih => simp only [Share.hollow, ih]
  | key => simp [Share.hollow]
  | own => simp [Share.hollow]
  | _ => rfl

theorem SetAtG.silent {old new U U' : Share A K B} {P : List SStepG} (h : SetAtG old new U P U')
    (hp : new.pinOf = old.pinOf) (hh : ∀ d, new.hollow d = old.hollow d) (hs : ∀ d, new.silent d = old.silent d)
    (d : A → Bool) : U'.silent d = U.silent d := by
  induction h with
  | nil => exact hs d
  | loan _ ih => simp only [Share.silent, ih]
  | shr h' ih => simp only [Share.silent, ih, h'.hollow hp hh]
  | key => simp [Share.silent]
  | own => simp [Share.silent]
  | _ => rfl

/-- Where the owner's head of `U` is vacant, so is that of `U'`; where it is a lender, `U'`'s is a lender of the same
    layout and hollowness. -/
theorem SetAtG.hd_open {old new U U' : Share A K B} {P : List SStepG} (h : SetAtG old new U P U')
    (hl : new.layout = old.layout) (hp : new.pinOf = old.pinOf) (hh : ∀ d, new.hollow d = old.hollow d)
    (ho : ∀ d, (∀ L, old.hd d ≠ .none L) ∧ ∀ T L, old.hd d ≠ .show T L) (d : A → Bool) :
    (∀ L, U.hd d = .none L → U'.hd d = .none L) ∧
      ∀ T L, U.hd d = .show T L → ∃ T', U'.hd d = .show T' L ∧ T'.hollow d = T.hollow d := by
  induction h with
  | nil => exact ⟨fun L e => ((ho d).1 L e).elim, fun T L e => ((ho d).2 T L e).elim⟩
  | tup | box | ref => simp
  | con => simp [Share.hd]
  | @loan m u u' P hS ih =>
    cases hm : d m
    · rw [Share.hd_alive hm, Share.hd_alive hm]; simp [hS.layout hl]
    · rw [Share.hd_dead hm, Share.hd_dead hm]; exact ih
  | @shr m u u' P hS ih =>
    cases hm : d m
    · rw [Share.hd_alive hm, Share.hd_alive hm]
      refine ⟨fun L e => by simp at e, fun T L e => ?_⟩
      simp only [Access.head, Head.show.injEq] at e ⊢
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨u', ⟨rfl, hS.layout hl⟩, hS.hollow hp hh d⟩
    · rw [Share.hd_dead hm, Share.hd_dead hm]; exact ih
  | @key a C C' P₁ L P _ _ =>
    cases ha : d a
    · rw [Share.hd_alive ha, Share.hd_alive ha]
      simp only [Access.head]
      constructor <;> intros <;> split_ifs at *
    · rw [Share.hd_dead ha, Share.hd_dead ha]; exact ⟨fun _ e => e, fun T L e => ⟨T, e, rfl⟩⟩
  | @own a m C C' P₁ F P _ _ =>
    cases ha : d a
    · rw [Share.hd_alive ha, Share.hd_alive ha]
      simp only [Access.head]
      constructor <;> intros <;> split_ifs at *
    · rw [Share.hd_dead ha, Share.hd_dead ha]; exact ⟨fun _ e => e, fun T L e => ⟨T, e, rfl⟩⟩

end Path

section Walk

variable {W A K B : Type} [Worlds W A] [Leaf K B]

/-- The walk of the witness against the bound along a path, to the witness's part `z` at the path's end. -/
inductive STKgQ (w : W) (N : A → Prop) (Q : Share A K B → Prop) :
    Share A K B → Share A K B → List SStepG → Share A K B → Prop
  | pin {x : Nat} {σ U : Share A K B} {P : List SStepG} {z : Share A K B} :
      STKgQ w N Q σ U P z → STKgQ w N Q (.pin x σ) U P z
  | lend {a : A} {σ U : Share A K B} {P : List SStepG} {z : Share A K B} :
      STKgQ w N Q σ U P z → STKgQ w N Q (.life .show a σ) U P z
  | nil {x U : Share A K B} : STKgQ w N Q x U [] x
  | tup {ys Us : List (Share A K B)} {i : Nat} {u : Share A K B} {P : List SStepG} {z : Share A K B}
      (hi : i < ys.length) (hu : Us[i]? = some u) :
      STKgQ w N Q ys[i] u P z → STKgQ w N Q (.tuple ys) (.tuple Us) (.tup i :: P) z
  | con {b : B} {n : Nat} {ys us : List (Share A K B)} {j : Nat} {u : Share A K B} {P : List SStepG}
      {z : Share A K B} (hj : j < ys.length) (hu : us[j]? = some u) :
      STKgQ w N Q ys[j] u P z → STKgQ w N Q (.variant b [(n, ys)]) (.variant b [(n, us)]) (.con n j :: P) z
  | box {b : B} {y u : Share A K B} {P : List SStepG} {z : Share A K B} (hk : Leaf.isRef (K := K) b = false) :
      STKgQ w N Q y u P z → STKgQ w N Q (.ptr b y) (.ptr b u) (.box :: P) z
  | ref {b : B} {y u : Share A K B} {P : List SStepG} {z : Share A K B} (hk : Leaf.isRef (K := K) b = true) :
      STKgQ w N Q y u P z → STKgQ w N Q (.ptr b y) (.ptr b u) (.ref :: P) z
  | cont {C P₁ σ U : Share A K B} {e : A} {P : List SStepG} {z : Share A K B} :
      N e → STKgQ w N Q σ U P z → STKgQ w N Q (.life (.edit C P₁) e σ) U P z
  | loan {m : A} {y u : Share A K B} {P : List SStepG} {z : Share A K B} :
      dead w m = true → STKgQ w N Q y u P z → STKgQ w N Q y (.life .none m u) (.loan :: P) z
  | shr {m : A} {y u : Share A K B} {P : List SStepG} {z : Share A K B} :
      STKgQ w N Q y u P z → STKgQ w N Q y (.life .show m u) (.shr :: P) z
  | key {a a' : A} {C C_U P₁ P_U : Share A K B} {L₀ L : Layout B} {P : List SStepG} {z : Share A K B} :
      dead w a' = false → dead w a = false → STKgQ w N Q C C_U P z →
      STKgQ w N Q (.life (.edit C P₁) a (.none L₀)) (.life (.edit C_U P_U) a' (.none L)) (.key :: P) z
  | own {a a' m : A} {C C_U P₁ P_U κ F : Share A K B} {P : List SStepG} {z : Share A K B} :
      dead w a' = false → dead w a = false → κ.hollow (dead w) = true → Q (.life .none m F) →
      STKgQ w N Q C C_U P z →
      STKgQ w N Q (.life (.edit C P₁) a κ) (.life (.edit C_U P_U) a' (.life .none m F)) (.own :: P) z

/-- The walk of the paper (C7): no condition on the bound's owner continuation. -/
abbrev STKg (w : W) (N : A → Prop) : Share A K B → Share A K B → List SStepG → Share A K B → Prop :=
  STKgQ w N (fun _ => True)

variable {w : W} {N : A → Prop} {Q Q' : Share A K B → Prop}

theorem STKgQ.not_none {x U z : Share A K B} {P : List SStepG} (h : STKgQ w N Q x U P z)
    (hz : z.isNone = false) : x.isNone = false := by
  induction h with
  | nil => exact hz
  | loan _ _ ih => exact ih hz
  | shr _ ih => exact ih hz
  | _ => rfl

/-- The bound is not hollow at `w` along the walk when `old` is not. -/
theorem STKgQ.bound_hollow {old new : Share A K B} (ho : old.hollow (dead w) = false) {x U z : Share A K B}
    {P : List SStepG} (hK : STKgQ w N Q x U P z) : ∀ {U'}, SetAtG old new U P U' → U.hollow (dead w) = false := by
  induction hK with
  | pin _ ih => exact ih
  | lend _ ih => exact ih
  | cont _ _ ih => exact ih
  | nil => intro U' hS; cases hS; exact ho
  | tup => intro U' hS; rfl
  | con => intro U' hS; rfl
  | box hk _ ih => intro U' hS; simp [Share.hollow, hk]
  | ref hk _ ih =>
    intro U' hS
    cases hS with
    | ref _ _ hS' => simp [Share.hollow, ih hS']
  | loan hm _ ih =>
    intro U' hS
    cases hS with
    | loan hS' => simp [Share.hollow, hm, ih hS']
  | shr _ ih =>
    intro U' hS
    cases hS with
    | shr hS' => simp [Share.hollow, ih hS']
  | key ha' => intro U' hS; simp [Share.hollow, ha']
  | own ha' => intro U' hS; simp [Share.hollow, ha']

end Walk

end BorrowCheck.BL
