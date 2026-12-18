module

public import BorrowCheck.BL.Sem.NarrowGPureLoc
public import BorrowCheck.BL.Sem.ShrNarrowLoc

@[expose] public noncomputable section

/-! L4, located: the look's path from a narrowing path — `NarrowPathL` (nom only at the end), L0 (`toZ`), L2
    (`NarrowPathL.lookPath`) and its failure for `NarrowPathZ`; L3 (READS-REACH) and L4 (`Reach.append`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL

def SStepG.flat : SStepG → List NStep
  | .tup i => [.field i]
  | .con n j => [.cfield n j]
  | .box => [.box]
  | .ref => [.box]
  | .loan | .shr | .key | .own => []

/-- `⌊ss⌋`. -/
def SStepG.flatL (ss : List SStepG) : List NStep := ss.flatMap SStepG.flat

theorem SStepG.flatL_append (ss tt : List SStepG) : SStepG.flatL (ss ++ tt) = SStepG.flatL ss ++ SStepG.flatL tt := by
  simp [SStepG.flatL]

theorem SStepG.flatL_cons (s : SStepG) (ss : List SStepG) : SStepG.flatL (s :: ss) = s.flat ++ SStepG.flatL ss := by
  simp [SStepG.flatL]

section Path

variable {A K B : Type} [Leaf K B]

/-- `NarrowPathZ` with a declared type unfolded only at the end. -/
inductive Share.NarrowPathL : Share A K B → List NStep → Prop
  | here {b : B} {alts : List (Nat × List (Share A K B))} : alts ≠ [] → (alts.map Prod.fst).Nodup →
      NarrowPathL (.variant b alts) []
  | nom {b : B} {kc : K} {ats : List A} {σs : List (Share A K B)} :
      NomAlt.allZero (Leaf.unfoldEx b kc ats σs) = true →
      Leaf.unfold b kc ats σs ≠ [] → ((Leaf.unfold b kc ats σs).map Prod.fst).Nodup → NarrowPathL (.nom b kc ats σs) []
  | field {σs : List (Share A K B)} {i : Nat} {p : List NStep} (h : i < σs.length) :
      NarrowPathL σs[i] p → NarrowPathL (.tuple σs) (.field i :: p)
  | cfield {b : B} {n : Nat} {σs : List (Share A K B)} {i : Nat} {p : List NStep} (h : i < σs.length) :
      NarrowPathL σs[i] p → NarrowPathL (.variant b [(n, σs)]) (.cfield n i :: p)
  | box {b : B} {τ : Share A K B} {p : List NStep} : Leaf.isRef (K := K) b = false → τ.pinOf = Option.none →
      NarrowPathL τ p → NarrowPathL (.ptr b τ) (.box :: p)
  | shr {b : B} {T : Share A K B} {a : A} {L : Layout B} {p : List NStep} :
      Leaf.isRef (K := K) b = true → NarrowPathL T p → NarrowPathL (.ptr b (.life (.read T) a (.none L))) (.box :: p)
  | edit {b : B} {C P : Share A K B} {a : A} {L : Layout B} {p : List NStep} :
      Leaf.isRef (K := K) b = true → NarrowPathL C p →
        NarrowPathL (.ptr b (.life (.edit C P) a (.none L))) (.box :: p)
  | ended {m : A} {σ : Share A K B} {p : List NStep} : NarrowPathL σ p → NarrowPathL (.life .none m σ) p
  | shown {m : A} {σ : Share A K B} {p : List NStep} : NarrowPathL σ p → NarrowPathL (.life .show m σ) p
  | owner {C P F : Share A K B} {a m : A} {p : List NStep} :
      NarrowPathL C p → NarrowPathL (.life (.edit C P) a (.life .none m F)) p

def Share.IsCell : Share A K B → Prop
  | .variant _ alts => alts ≠ []
  | .nom b kc ats σs => NomAlt.allZero (Leaf.unfoldEx b kc ats σs) = true ∧ Leaf.unfold b kc ats σs ≠ []
  | _ => False

end Path

section Look

variable {K B : Type} [Leaf K B]

/-- C6's domain on the bound: crossed loans dead, keys and owner nodes alive. -/
inductive LiveP (w : World) : Share CAtom K B → List SStepG → Prop
  | nil {U : Share CAtom K B} : LiveP w U []
  | tup {Us : List (Share CAtom K B)} {i : Nat} {u : Share CAtom K B} {P : List SStepG} :
      Us[i]? = some u → LiveP w u P → LiveP w (.tuple Us) (.tup i :: P)
  | con {b : B} {n : Nat} {us : List (Share CAtom K B)} {j : Nat} {u : Share CAtom K B} {P : List SStepG} :
      us[j]? = some u → LiveP w u P → LiveP w (.variant b [(n, us)]) (.con n j :: P)
  | box {b : B} {u : Share CAtom K B} {P : List SStepG} : LiveP w u P → LiveP w (.ptr b u) (.box :: P)
  | ref {b : B} {u : Share CAtom K B} {P : List SStepG} : LiveP w u P → LiveP w (.ptr b u) (.ref :: P)
  | loan {m : CAtom} {u : Share CAtom K B} {P : List SStepG} :
      m.atom ∈ w.dead → LiveP w u P → LiveP w (.life .none m u) (.loan :: P)
  | shr {m : CAtom} {u : Share CAtom K B} {P : List SStepG} : LiveP w u P → LiveP w (.life .show m u) (.shr :: P)
  | key {a : CAtom} {C P' : Share CAtom K B} {L : Layout B} {P : List SStepG} :
      a.atom ∉ w.dead → LiveP w C P → LiveP w (.life (.edit C P') a (.none L)) (.key :: P)
  | own {a m : CAtom} {C P' F : Share CAtom K B} {P : List SStepG} :
      a.atom ∉ w.dead → LiveP w C P → LiveP w (.life (.edit C P') a (.life .none m F)) (.own :: P)

end Look

end BorrowCheck.BL

namespace BorrowCheck.BL.RawI

open Iris

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B]

/-- The reads along a bound path `ss` (`ReadsPLP` with the lender step `shr`). -/
inductive ReadsPLG (S : Mem.St GF) : Loc → Share CAtom K B → List SStepG → Val → Prop
  | nil {ℓ : Loc} {U : Share CAtom K B} {v : Val} : Mem.reads S ℓ v → ReadsPLG S ℓ U [] v
  | tup {ℓ : Loc} {us : List Val} {Us : List (Share CAtom K B)} {i : Nat} {u : Share CAtom K B}
      {P : List SStepG} {v : Val} : Mem.reads S ℓ (Mem.tup GF us) → i < us.length → Us[i]? = some u →
      ReadsPLG S (Mem.field GF ℓ i) u P v → ReadsPLG S ℓ (.tuple Us) (.tup i :: P) v
  | con {ℓ : Loc} {w : Val} {b : B} {n : Nat} {vs : List Val} {us : List (Share CAtom K B)} {j : Nat}
      {u : Share CAtom K B} {P : List SStepG} {v : Val} :
      Mem.reads S ℓ w → Mem.IsCon (GF := GF) (Loc := Loc) w b n vs → j < vs.length → us[j]? = some u →
      ReadsPLG S (Mem.cfield GF ℓ n j) u P v → ReadsPLG S ℓ (.variant b [(n, us)]) (.con n j :: P) v
  | box {ℓ ℓ' : Loc} {w : Val} {b : B} {L : Layout B} {u : Share CAtom K B} {P : List SStepG} {v : Val} :
      Mem.reads S ℓ w → Mem.IsPtr (GF := GF) w b ℓ' L →
      (∀ v', Mem.reads S ℓ' v' → Mem.Fits (GF := GF) (Loc := Loc) v' L) →
      ReadsPLG S ℓ' u P v → ReadsPLG S ℓ (.ptr b u) (.box :: P) v
  | ref {ℓ ℓ' : Loc} {w : Val} {b : B} {L : Layout B} {u : Share CAtom K B} {P : List SStepG} {v : Val} :
      Mem.reads S ℓ w → Mem.IsPtr (GF := GF) w b ℓ' L →
      (∀ v', Mem.reads S ℓ' v' → Mem.Fits (GF := GF) (Loc := Loc) v' L) →
      ReadsPLG S ℓ' u P v → ReadsPLG S ℓ (.ptr b u) (.ref :: P) v
  | loan {ℓ : Loc} {m : CAtom} {u : Share CAtom K B} {P : List SStepG} {v : Val} :
      ReadsPLG S ℓ u P v → ReadsPLG S ℓ (.life .none m u) (.loan :: P) v
  | shr {ℓ : Loc} {m : CAtom} {u : Share CAtom K B} {P : List SStepG} {v : Val} :
      ReadsPLG S ℓ u P v → ReadsPLG S ℓ (.life .show m u) (.shr :: P) v
  | key {ℓ : Loc} {a : CAtom} {C P' : Share CAtom K B} {L : Layout B} {P : List SStepG} {v : Val} :
      ReadsPLG S ℓ C P v → ReadsPLG S ℓ (.life (.edit C P') a (.none L)) (.key :: P) v
  | own {ℓ : Loc} {a : CAtom} {C P' κ : Share CAtom K B} {P : List SStepG} {v : Val} :
      ReadsPLG S ℓ C P v → ReadsPLG S ℓ (.life (.edit C P') a κ) (.own :: P) v

/-- L3 (READS-REACH). -/
theorem ReadsPLG.reach {S : Mem.St GF} {ℓ : Loc} {U : Share CAtom K B} {ss : List SStepG} {v : Val}
    (h : ReadsPLG S ℓ U ss v) : ∃ ℓk, Reach S ℓ (SStepG.flatL ss) ℓk ∧ Mem.reads S ℓk v := by
  induction h with
  | nil h => exact ⟨_, .nil, h⟩
  | tup _ _ _ _ ih =>
    obtain ⟨ℓk, h₁, h₂⟩ := ih
    exact ⟨ℓk, by rw [SStepG.flatL_cons]; exact .field h₁, h₂⟩
  | con _ _ _ _ _ ih =>
    obtain ⟨ℓk, h₁, h₂⟩ := ih
    exact ⟨ℓk, by rw [SStepG.flatL_cons]; exact .cfield h₁, h₂⟩
  | box hr hp _ _ ih =>
    obtain ⟨ℓk, h₁, h₂⟩ := ih
    exact ⟨ℓk, by rw [SStepG.flatL_cons]; exact .box hr hp h₁, h₂⟩
  | ref hr hp _ _ ih =>
    obtain ⟨ℓk, h₁, h₂⟩ := ih
    exact ⟨ℓk, by rw [SStepG.flatL_cons]; exact .box hr hp h₁, h₂⟩
  | loan _ ih => simpa [SStepG.flatL_cons, SStepG.flat] using ih
  | shr _ ih => simpa [SStepG.flatL_cons, SStepG.flat] using ih
  | key _ ih => simpa [SStepG.flatL_cons, SStepG.flat] using ih
  | own _ ih => simpa [SStepG.flatL_cons, SStepG.flat] using ih

/-- L4. -/
theorem Reach.append {S : Mem.St GF} {ℓ ℓm ℓk : Loc} {p q : List NStep} (h₁ : Reach S ℓ p ℓm)
    (h₂ : Reach S ℓm q ℓk) : Reach S ℓ (p ++ q) ℓk := by
  induction h₁ with
  | nil => exact h₂
  | field _ ih => exact .field (ih h₂)
  | cfield _ ih => exact .cfield (ih h₂)
  | box hr hp _ ih => exact .box hr hp (ih h₂)

end BorrowCheck.BL.RawI
