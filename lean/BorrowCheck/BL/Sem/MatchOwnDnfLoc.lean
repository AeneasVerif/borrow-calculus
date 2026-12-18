module

public import BorrowCheck.BL.Sem.MatchOwnHandLoc

@[expose] public noncomputable section

/-! L4, located: C23 on the DEEP normal form. The owner's witness is normalised by the registry's `norm` / `normS`
    at `dnf` (`own_dnfP`, `own_dnfS`, through `matchOwn_split`): no dead lender, no dead claim and no dead owner over a
    continuation in the owned structure, so the walk in hand meets the dead rows only inside a key's or an owner's
    content. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI
open Islands2 (Codes)
open Worlds (dead dead_mono)

section Pure

variable {A K B : Type} [Leaf K B]

theorem dnf_lend {d : A → Bool} {s : A} {X : Share A K B} (h : (Share.life .show s X).dnf d = true) :
    d s = false := by
  simpa [Share.dnf] using h

theorem dnf_claim {d : A → Bool} {t : A} {P : Share A K B} (h : (Share.life .none t P).dnf d = true) :
    d t = false := by
  simpa [Share.dnf] using h

theorem dnf_owner {d : A → Bool} {C P κ : Share A K B} {e : A} (hk : ∀ L, κ ≠ .none L)
    (h : (Share.life (.edit C P) e κ).dnf d = true) : d e = false ∧ κ.silent d = true := by
  cases κ with
  | none L => exact absurd rfl (hk L)
  | _ => simp only [Share.dnf, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h

theorem dnf_pin {d : A → Bool} {y : Nat} {σ : Share A K B} (h : (Share.pin y σ).dnf d = true) : σ.dnf d = true := by
  simpa [Share.dnf] using h

theorem dnf_ptr {d : A → Bool} {b : B} {σ : Share A K B} (h : (Share.ptr b σ).dnf d = true) : σ.dnf d = true := by
  simpa [Share.dnf] using h

theorem dnfs_get {d : A → Bool} : ∀ {σs : List (Share A K B)} {i : Nat} (hi : i < σs.length),
    Share.dnfs d σs = true → σs[i].dnf d = true
  | σ :: σs, 0, _, h => by simp only [Share.dnfs, Bool.and_eq_true] at h; exact h.1
  | σ :: σs, i + 1, hi, h => by
    simp only [Share.dnfs, Bool.and_eq_true] at h
    exact dnfs_get (Nat.lt_of_succ_lt_succ hi) h.2

theorem dnf_tup {d : A → Bool} {σs : List (Share A K B)} {i : Nat} (hi : i < σs.length)
    (h : (Share.tuple σs).dnf d = true) : σs[i].dnf d = true :=
  dnfs_get hi (by simpa [Share.dnf] using h)

theorem dnf_con {d : A → Bool} {b : B} {n : Nat} {σs : List (Share A K B)} {i : Nat} (hi : i < σs.length)
    (h : (Share.variant b [(n, σs)]).dnf d = true) : σs[i].dnf d = true :=
  dnfs_get hi (by simpa [Share.dnf, Share.dnfAlts] using h)

end Pure

end BorrowCheck.BL.ResCore
