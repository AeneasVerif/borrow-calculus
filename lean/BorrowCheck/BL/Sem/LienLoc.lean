module

public import BorrowCheck.BL.Sem.ResCoreUpLoc
public import BorrowCheck.BL.Sem.CodeLoc

@[expose] public noncomputable section

/-! L4, located: what the lodger's liens need of the real codes (`lodger-r12.md` §4.2). `ResPos c q`: `q` is at a
    position `Res⁻` enters from `c`; `claimsS` the claims there; `TopX` / `FitsX` the exact top with the lender
    clause (X); the claim law under `FitsX`; (RES-C); and the claim law FAILS at today's `fits`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris
open RawI (LCode EndL LocOK)

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K]
  [DecidableEq B]

/-- `ResPos c q`: `q` is at a position `Res⁻` enters from `c` (fields, one-alternative fields, pinned pointees, pins,
    edit contents and continuations, lender contents); never a promise, an unpinned pointee, a read annotation. -/
inductive ResPos : LCode Loc K B → LCode Loc K B → Prop
  | refl {c : LCode Loc K B} : ResPos c c
  | tuple {c : LCode Loc K B} {σs : List (Share CAtom K B)} {ℓ : Loc} (i : Nat) (h : i < σs.length) :
      ResPos c (.tuple σs, ℓ) → ResPos c (σs[i], LocGeom.field ℓ i)
  | con {c : LCode Loc K B} {b : B} {n : Nat} {σs : List (Share CAtom K B)} {ℓ : Loc} (i : Nat) (h : i < σs.length) :
      ResPos c (.variant b [(n, σs)], ℓ) → ResPos c (σs[i], LocGeom.cfield ℓ n i)
  | ptr {c : LCode Loc K B} {b : B} {y : Nat} {σ : Share CAtom K B} {ℓ ℓ' : Loc} :
      LocGeom.addr ℓ' = y → ResPos c (.ptr b (.pin y σ), ℓ) → ResPos c (σ, ℓ')
  | pin {c : LCode Loc K B} {y : Nat} {σ : Share CAtom K B} {ℓ : Loc} : ResPos c (.pin y σ, ℓ) → ResPos c (σ, ℓ)
  | ex {c : LCode Loc K B} {ats : List CAtom} {b : B} {n : Nat} {σs : List (Share CAtom K B)} {ℓ : Loc}
      (i : Nat) (h : i < σs.length) :
      ResPos c (.ex ats (.variant b [(n, σs)]), ℓ) → ResPos c (σs[i], LocGeom.cfield ℓ n i)
  | content {c : LCode Loc K B} {C P σ : Share CAtom K B} {e : Slot} {ℓ : Loc} :
      ResPos c (.life (.edit C P) e σ, ℓ) → ResPos c (C, ℓ)
  | cont {c : LCode Loc K B} {C P σ : Share CAtom K B} {e : Slot} {ℓ : Loc} :
      ResPos c (.life (.edit C P) e σ, ℓ) → ResPos c (σ, ℓ)
  | lend {c : LCode Loc K B} {s : Slot} {X : Share CAtom K B} {ℓ : Loc} :
      ResPos c (.life .show s X, ℓ) → ResPos c (X, ℓ)

/-- The claims of `c` at the positions `Res⁻` enters, with their promise located where the claim sits. -/
def claimsS (c : LCode Loc K B) (t : Slot) (P : LCode Loc K B) : Prop := ResPos c (.life .none t P.1, P.2)

/-- The positions of `TopX` (no edit content, no lender content). -/
inductive TopPath : LCode Loc K B → LCode Loc K B → Prop
  | refl {c : LCode Loc K B} : TopPath c c
  | tuple {c : LCode Loc K B} {σs : List (Share CAtom K B)} {ℓ : Loc} (i : Nat) (h : i < σs.length) :
      TopPath c (.tuple σs, ℓ) → TopPath c (σs[i], LocGeom.field ℓ i)
  | con {c : LCode Loc K B} {b : B} {n : Nat} {σs : List (Share CAtom K B)} {ℓ : Loc} (i : Nat) (h : i < σs.length) :
      TopPath c (.variant b [(n, σs)], ℓ) → TopPath c (σs[i], LocGeom.cfield ℓ n i)
  | ptr {c : LCode Loc K B} {b : B} {y : Nat} {σ : Share CAtom K B} {ℓ ℓ' : Loc} :
      LocGeom.addr ℓ' = y → TopPath c (.ptr b (.pin y σ), ℓ) → TopPath c (σ, ℓ')
  | pin {c : LCode Loc K B} {y : Nat} {σ : Share CAtom K B} {ℓ : Loc} : TopPath c (.pin y σ, ℓ) → TopPath c (σ, ℓ)
  | ex {c : LCode Loc K B} {ats : List CAtom} {b : B} {n : Nat} {σs : List (Share CAtom K B)} {ℓ : Loc}
      (i : Nat) (h : i < σs.length) :
      TopPath c (.ex ats (.variant b [(n, σs)]), ℓ) → TopPath c (σs[i], LocGeom.cfield ℓ n i)
  | cont {c : LCode Loc K B} {C P σ : Share CAtom K B} {e : Slot} {ℓ : Loc} :
      TopPath c (.life (.edit C P) e σ, ℓ) → TopPath c (σ, ℓ)

/-- The code an end carries. -/
def endCodeL : EndL Loc K B → Option (LCode Loc K B)
  | .key _ _ c _ => some c
  | .show _ c => some c
  | _ => none

theorem SameX.endCode {e e' : EndL Loc K B} (h : SameX e' e) : endCodeL e' = endCodeL e := by
  rcases e' with ⟨s', m', c', p'⟩ | ⟨s', c'⟩ | ⟨s', p'⟩ | s' <;>
    rcases e with ⟨s, m, c, p⟩ | ⟨s, c⟩ | ⟨s, p⟩ | s <;> simp_all [SameX, endCodeL]

theorem SameX.claim_eq {e' : EndL Loc K B} {t : Slot} {P : LCode Loc K B} (h : SameX e' (.claim t P)) :
    e' = .claim t P := by
  rcases e' with ⟨s', m', c', p'⟩ | ⟨s', c'⟩ | ⟨s', p'⟩ | s' <;> simp_all [SameX]

theorem TopPath.top {c q : LCode Loc K B} (h : TopPath c q) {e : EndL Loc K B} (ht : TopX q.1 q.2 e) :
    TopX c.1 c.2 e := by
  induction h with
  | refl => exact ht
  | tuple i hi _ ih => exact ih (.tuple i hi ht)
  | con i hi _ ih => exact ih (.con i hi ht)
  | ptr hy _ ih => exact ih (.ptr hy ht)
  | pin _ ih => exact ih (.pin ht)
  | ex i hi _ ih => exact ih (.ex i hi ht)
  | cont _ ih => exact ih (.cont ht)

/-- A position `Res⁻` enters is at the top, or inside the code an end at the top carries. -/
theorem ResPos.split {c q : LCode Loc K B} (h : ResPos c q) :
    TopPath c q ∨ ∃ e ce, TopX c.1 c.2 e ∧ endCodeL e = some ce ∧ ResPos ce q := by
  induction h with
  | refl => exact .inl .refl
  | tuple i hi _ ih =>
    rcases ih with h | ⟨e, ce, ht, he, hp⟩
    · exact .inl (.tuple i hi h)
    · exact .inr ⟨e, ce, ht, he, .tuple i hi hp⟩
  | con i hi _ ih =>
    rcases ih with h | ⟨e, ce, ht, he, hp⟩
    · exact .inl (.con i hi h)
    · exact .inr ⟨e, ce, ht, he, .con i hi hp⟩
  | ptr hy _ ih =>
    rcases ih with h | ⟨e, ce, ht, he, hp⟩
    · exact .inl (.ptr hy h)
    · exact .inr ⟨e, ce, ht, he, .ptr hy hp⟩
  | pin _ ih =>
    rcases ih with h | ⟨e, ce, ht, he, hp⟩
    · exact .inl (.pin h)
    · exact .inr ⟨e, ce, ht, he, .pin hp⟩
  | ex i hi _ ih =>
    rcases ih with h | ⟨e, ce, ht, he, hp⟩
    · exact .inl (.ex i hi h)
    · exact .inr ⟨e, ce, ht, he, .ex i hi hp⟩
  | @content C P σ a ℓ _ ih =>
    rcases ih with h | ⟨e, ce, ht, he, hp⟩
    · exact .inr ⟨.key a .edit (C, ℓ) (P, ℓ), (C, ℓ), h.top (.key .edit nofun), rfl, .refl⟩
    · exact .inr ⟨e, ce, ht, he, .content hp⟩
  | cont _ ih =>
    rcases ih with h | ⟨e, ce, ht, he, hp⟩
    · exact .inl (.cont h)
    · exact .inr ⟨e, ce, ht, he, .cont hp⟩
  | @lend s X ℓ _ ih =>
    rcases ih with h | ⟨e, ce, ht, he, hp⟩
    · exact .inr ⟨.show s (X, ℓ), (X, ℓ), h.top .show, rfl, .refl⟩
    · exact .inr ⟨e, ce, ht, he, .lend hp⟩

/-- (CL-PROM) step (b) at the exact `fits`: a claim of a fitted code is a claim end of the footprint or lies in the
    code a footprint end carries. -/
theorem claims_fitsX {c : LCode Loc K B} {f : Finset (EndL Loc K B)} {t : Slot} {P : LCode Loc K B}
    (hf : FitsX c f) (hc : claimsS c t P) :
    Islands2.End.claim t P ∈ f ∨ ∃ e ∈ f, ∃ ce, endCodeL e = some ce ∧ claimsS ce t P := by
  rcases ResPos.split hc with h | ⟨e, ce, ht, he, hp⟩
  · obtain ⟨e', he', hs⟩ := hf.2 _ (h.top .claim)
    exact .inl (hs.claim_eq ▸ he')
  · obtain ⟨e', he', hs⟩ := hf.2 e ht
    exact .inr ⟨e', he', ce, hs.endCode.trans he, hp⟩

/-- (RES-C), at any reading of a claim's `Sat` that gives a `Res` below the promise. -/
theorem resC_of_res {S : LCode Loc K B → Prop} {w : World} {L : Slot → LCode Loc K B → Prop} {D : Atom → Prop}
    (hS : ∀ c, S c → ∀ t (P : LCode Loc K B), claimsS c t P → ∀ c', L t c' → D t.atom →
      S c' ∧ ∃ R₀, Res L D c' R₀ ∧ w ⊩ R₀ ≤ₕ P.1)
    {c : LCode Loc K B} {R : Share CAtom K B} (hc : S c) (hu : ResS L D c R) : ResC w L D c R := by
  have key : ∀ {q : LCode Loc K B} {R₁ : Share CAtom K B}, ResF false L D q R₁ →
      ∀ c₀, S c₀ → ResPos c₀ q → ResC w L D q R₁ := by
    intro q R₁ h
    induction h with
    | keep => intros; exact .keep
    | tuple hl _ ih => exact fun c₀ h₀ hp => .tuple hl fun i h₁ h₂ => ih i h₁ h₂ c₀ h₀ (.tuple i h₁ hp)
    | con hl _ ih => exact fun c₀ h₀ hp => .con hl fun i h₁ h₂ => ih i h₁ h₂ c₀ h₀ (.con i h₁ hp)
    | ptr hy _ ih => exact fun c₀ h₀ hp => .ptr hy (ih c₀ h₀ (.ptr hy hp))
    | pin _ ih => exact fun c₀ h₀ hp => .pin (ih c₀ h₀ (.pin hp))
    | ex hl _ ih => exact fun c₀ h₀ hp => .ex hl fun i h₁ h₂ => ih i h₁ h₂ c₀ h₀ (.ex i h₁ hp)
    | edit _ ih => exact fun c₀ h₀ hp => .edit (ih c₀ h₀ (.content hp))
    | editD hd _ _ ih ih' => exact fun c₀ h₀ hp => .editD hd (ih c₀ h₀ (.content hp)) (ih' c₀ h₀ (.cont hp))
    | @claim t P R₁ c' ℓ hd hL hl hlay hn _ ih =>
      intro c₀ h₀ hp
      obtain ⟨hS', hR⟩ := hS c₀ h₀ t (P, ℓ) hp c' hL hd
      exact .claim hd hL hl hlay hn (ih c' hS' .refl) hR
    | lend _ ih => exact fun c₀ h₀ hp => .lend (ih c₀ h₀ (.lend hp))
    | rd hf => cases hf
  exact key hu c hc .refl

/-- (RES-C): a `Res⁻` derivation from a code of a set closed under the logged contents of its claims, each below the
    claim's promise, is consistent. -/
theorem resC_of_claims {S : LCode Loc K B → Prop} {w : World} {L : Slot → LCode Loc K B → Prop} {D : Atom → Prop}
    (hS : ∀ c, S c → ∀ t P, claimsS c t P → ∀ c', L t c' → D t.atom →
      S c' ∧ Islands2.Sat (W := World) L D w c' P)
    {c R : LCode Loc K B} (hc : S c) (hu : unfS L D c R) : R.2 = c.2 ∧ ResC w L D c R.1 :=
  ⟨hu.1, resC_of_res (fun c₀ h₀ t P hp c' hL hd => (hS c₀ h₀ t P hp c' hL hd).imp_right
    fun ⟨R', hR', hle⟩ => ⟨R'.1, hR'.2, hle.2⟩) hc hu.2⟩

end BorrowCheck.BL.ResCore
