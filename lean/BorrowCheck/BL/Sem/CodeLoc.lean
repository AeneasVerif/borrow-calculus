module

public import BorrowCheck.BL.Sem.IslandsReal
public import BorrowCheck.BL.Logic.Islands
public import BorrowCheck.BL.Logic.IslandsInert
public import BorrowCheck.BL.Spec.Congr
public import BorrowCheck.BL.Spec.InvertLe
public import BorrowCheck.BL.Spec.SettleOnAbsent
public import BorrowCheck.BL.Sem.ResCoreLoc
public import BorrowCheck.BL.Logic.IslandsLog
public import BorrowCheck.BL.Logic.IslandsDerived
public import BorrowCheck.BL.Logic.IslandsEx

@[expose] public noncomputable section

/-! Located codes: a share at a location. The instance of the codes and their laws (from the bare
    instance of `Sem/IslandsReal`), and the order lifted to world-free statements over `leF`. This file
    is the only place where the order on located codes is unfolded. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open Islands2 (Codes Laws Ready ReadyNew)

variable {Loc K B : Type} [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B]

/-- A code: a share at a location. -/
abbrev LCode (Loc K B : Type) := Share CAtom K B × Loc

/-- The head of a share is a cell of its own. -/
inductive CellHead : Share CAtom K B → Prop
  | val (k : K) : CellHead (.val k)
  | empty (L : Layout B) : CellHead (.empty L)
  | tuple (σs : List (Share CAtom K B)) : CellHead (.tuple σs)
  | variant (b : B) (n : Nat) (σs : List (Share CAtom K B)) : CellHead (.variant b [(n, σs)])
  | ptr (b : B) (σ : Share CAtom K B) : CellHead (.ptr b σ)
  | fn (k : K) (ats : List CAtom) (b : B) : CellHead (.fn (.decl k) ats b)
  | edit {C P σ : Share CAtom K B} {a : CAtom} : CellHead σ → CellHead (.life (.edit C P) a σ)
  | pin {x : Nat} {σ : Share CAtom K B} : CellHead σ → CellHead (.pin x σ)
  | ex {ats : List CAtom} {σ : Share CAtom K B} : CellHead σ → CellHead (.ex ats σ)

theorem cellHead_ex_inv {ats : List CAtom} {σ : Share CAtom K B} (h : CellHead (.ex ats σ)) : CellHead σ := by
  cases h; assumption

/-- The end at the structural head of a share at `ℓ`: through addresses and owner edits, the claim of a loan or the
    show key of a lender, of any slot at the node's atom. -/
inductive HeadL : Share CAtom K B → Loc → Islands2.End (LCode Loc K B) → Prop
  | pin {x : Nat} {σ : Share CAtom K B} {ℓ : Loc} {e : Islands2.End (LCode Loc K B)} :
      HeadL σ ℓ e → HeadL (.pin x σ) ℓ e
  | owner {C P σ : Share CAtom K B} {a : CAtom} {ℓ : Loc} {e : Islands2.End (LCode Loc K B)} :
      HeadL σ ℓ e → HeadL (.life (.edit C P) a σ) ℓ e
  | claim {a : CAtom} {T : Share CAtom K B} {ℓ : Loc} : HeadL (.life .none a T) ℓ (.claim a (T, ℓ))
  | «show» {a : CAtom} {σ R : Share CAtom K B} {ℓ : Loc} :
      Share.Cut σ R → HeadL (.life .show a R) ℓ (.show a (σ, ℓ))

theorem HeadL.not_cell {σ : Share CAtom K B} {ℓ : Loc} {e : Islands2.End (LCode Loc K B)} (h : HeadL σ ℓ e) :
    ¬ CellHead σ := by
  induction h with
  | pin _ ih => intro hc; cases hc with | pin hc => exact ih hc
  | owner _ ih => intro hc; cases hc with | edit hc => exact ih hc
  | claim => nofun
  | «show» => nofun

theorem headL_pin_inv {x : Nat} {σ : Share CAtom K B} {ℓ : Loc} {e : Islands2.End (LCode Loc K B)}
    (h : HeadL (.pin x σ) ℓ e) : HeadL σ ℓ e := by cases h; assumption

theorem headL_owner_inv {C P σ : Share CAtom K B} {a : CAtom} {ℓ : Loc} {e : Islands2.End (LCode Loc K B)}
    (h : HeadL (.life (.edit C P) a σ) ℓ e) : HeadL σ ℓ e := by cases h; assumption

theorem headL_not_key {σ : Share CAtom K B} {ℓ : Loc} {e : Islands2.End (LCode Loc K B)} (h : HeadL σ ℓ e) :
    ∀ s m c p, e ≠ .key s m c p := by
  induction h with
  | pin _ ih => exact ih
  | owner _ ih => exact ih
  | claim => intro _ _ _ _ h; cases h
  | «show» => intro _ _ _ _ h; cases h

theorem headL_not_none {σ : Share CAtom K B} {ℓ : Loc} {e : Islands2.End (LCode Loc K B)} (h : HeadL σ ℓ e) :
    ∀ L, σ ≠ .none L := by
  intro L hL; subst hL; cases h

instance seatCodesLoc : Islands2.Seat.SeatCodes (LCode Loc K B) Loc where
  seat c := c.2
  celled c := (∀ L, c.1 ≠ .none L) ∧ ∀ ρ a L, c.1 ≠ .life (.read ρ) a (.none L)
  cellAt x c := x = c.2 ∧ CellHead c.1
  headE c e := HeadL c.1 c.2 e

/-- The registry's names at located codes, for the statements of L4: ends, slots, celled codes. -/
abbrev EndL (Loc K B : Type) := Islands2.End (LCode Loc K B)
abbrev SlotL := Slot
abbrev celledL (c : LCode Loc K B) : Prop := Islands2.Seat.SeatCodes.celled c

/-- A key presents its content and its promise at the same place. -/
def LocOK : Islands2.End (LCode Loc K B) → Prop
  | .key _ _ c p => c.2 = p.2
  | _ => True

end BorrowCheck.BL.RawI

namespace BorrowCheck.BL.ResCore
open RawI (LCode EndL)
variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B]

/-- `TopL` with the exact lender clause (X): a lender's show end carries the lender's content. -/
inductive TopX : Share CAtom K B → Loc → EndL Loc K B → Prop
  | tuple {σs : List (Share CAtom K B)} {ℓ : Loc} {e : EndL Loc K B} (i : Nat) (h : i < σs.length) :
      TopX σs[i] (LocGeom.field ℓ i) e → TopX (.tuple σs) ℓ e
  | con {b : B} {n : Nat} {σs : List (Share CAtom K B)} {ℓ : Loc} {e : EndL Loc K B} (i : Nat) (h : i < σs.length) :
      TopX σs[i] (LocGeom.cfield ℓ n i) e → TopX (.variant b [(n, σs)]) ℓ e
  | ptr {b : B} {y : Nat} {σ : Share CAtom K B} {ℓ ℓ' : Loc} {e : EndL Loc K B} :
      LocGeom.addr ℓ' = y → TopX σ ℓ' e → TopX (.ptr b (.pin y σ)) ℓ e
  | pin {x : Nat} {σ : Share CAtom K B} {ℓ : Loc} {e : EndL Loc K B} : TopX σ ℓ e → TopX (.pin x σ) ℓ e
  | ex {ats : List CAtom} {b : B} {n : Nat} {σs : List (Share CAtom K B)} {ℓ : Loc} {e : EndL Loc K B}
      (i : Nat) (h : i < σs.length) :
      TopX σs[i] (LocGeom.cfield ℓ n i) e → TopX (.ex ats (.variant b [(n, σs)])) ℓ e
  | cont {C P σ : Share CAtom K B} {a : CAtom} {ℓ : Loc} {e : EndL Loc K B} :
      TopX σ ℓ e → TopX (.life (.edit C P) a σ) ℓ e
  | key {C P σ : Share CAtom K B} {a : CAtom} {ℓ : Loc} (m : Islands2.Mode) (hm : m = .own → σ.isNone = false) :
      TopX (.life (.edit C P) a σ) ℓ (.key a m (C, ℓ) (P, ℓ))
  | claim {a : CAtom} {T : Share CAtom K B} {ℓ : Loc} : TopX (.life .none a T) ℓ (.claim a (T, ℓ))
  | «show» {a : CAtom} {R : Share CAtom K B} {ℓ : Loc} : TopX (.life .show a R) ℓ (.show a (R, ℓ))

/-- Two ends at the same place: equal, a key's mode aside. -/
def SameX : EndL Loc K B → EndL Loc K B → Prop
  | .key s _ c p, .key s' _ c' p' => s = s' ∧ c = c' ∧ p = p'
  | .show s c, .show s' c' => s = s' ∧ c = c'
  | .claim s p, .claim s' p' => s = s' ∧ p = p'
  | .busy s, .busy s' => s = s'
  | _, _ => False

/-- The exact `fits`: `f` is the ends at the `TopX` positions of `c`, a key's mode free. -/
def FitsX (c : LCode Loc K B) (f : Finset (EndL Loc K B)) : Prop :=
  (∀ e ∈ f, TopX c.1 c.2 e) ∧ ∀ e, TopX c.1 c.2 e → ∃ e' ∈ f, SameX e' e

theorem TopX.ne_busy {σ : Share CAtom K B} {ℓ : Loc} {e : EndL Loc K B} (h : TopX σ ℓ e) (s : Slot) :
    e ≠ .busy s := by
  induction h <;> simp_all

/-- Path-local existential-safe `TopX`: identical to `TopX`, except crossing `.ex ats` requires
    no atom of `ats` to satisfy the forbidden-death predicate `D`. -/
inductive TopXSafe (D : Atom → Prop) : Share CAtom K B → Loc → EndL Loc K B → Prop
  | tuple {σs : List (Share CAtom K B)} {ℓ : Loc} {e : EndL Loc K B} (i : Nat) (h : i < σs.length) :
      TopXSafe D σs[i] (LocGeom.field ℓ i) e → TopXSafe D (.tuple σs) ℓ e
  | con {b : B} {n : Nat} {σs : List (Share CAtom K B)} {ℓ : Loc} {e : EndL Loc K B} (i : Nat) (h : i < σs.length) :
      TopXSafe D σs[i] (LocGeom.cfield ℓ n i) e → TopXSafe D (.variant b [(n, σs)]) ℓ e
  | ptr {b : B} {y : Nat} {σ : Share CAtom K B} {ℓ ℓ' : Loc} {e : EndL Loc K B} :
      LocGeom.addr ℓ' = y → TopXSafe D σ ℓ' e → TopXSafe D (.ptr b (.pin y σ)) ℓ e
  | pin {x : Nat} {σ : Share CAtom K B} {ℓ : Loc} {e : EndL Loc K B} :
      TopXSafe D σ ℓ e → TopXSafe D (.pin x σ) ℓ e
  | ex {ats : List CAtom} {b : B} {n : Nat} {σs : List (Share CAtom K B)} {ℓ : Loc} {e : EndL Loc K B}
      (hal : ∀ x ∈ ats, ¬ D x.atom) (i : Nat) (h : i < σs.length) :
      TopXSafe D σs[i] (LocGeom.cfield ℓ n i) e → TopXSafe D (.ex ats (.variant b [(n, σs)])) ℓ e
  | cont {C P σ : Share CAtom K B} {a : CAtom} {ℓ : Loc} {e : EndL Loc K B} :
      TopXSafe D σ ℓ e → TopXSafe D (.life (.edit C P) a σ) ℓ e
  | key {C P σ : Share CAtom K B} {a : CAtom} {ℓ : Loc} (m : Islands2.Mode) (hm : m = .own → σ.isNone = false) :
      TopXSafe D (.life (.edit C P) a σ) ℓ (.key a m (C, ℓ) (P, ℓ))
  | claim {a : CAtom} {T : Share CAtom K B} {ℓ : Loc} : TopXSafe D (.life .none a T) ℓ (.claim a (T, ℓ))
  | «show» {a : CAtom} {R : Share CAtom K B} {ℓ : Loc} : TopXSafe D (.life .show a R) ℓ (.show a (R, ℓ))

theorem TopXSafe.mono {D₁ D₂ : Atom → Prop} (hD : ∀ a, D₁ a → D₂ a) {σ : Share CAtom K B} {ℓ : Loc}
    {e : EndL Loc K B} (h : TopXSafe D₂ σ ℓ e) : TopXSafe D₁ σ ℓ e := by
  induction h with
  | tuple i hi _ ih => exact .tuple i hi ih
  | con i hi _ ih => exact .con i hi ih
  | ptr hy _ ih => exact .ptr hy ih
  | pin _ ih => exact .pin ih
  | ex hal i hi _ ih => exact .ex (fun x hx hd => hal x hx (hD _ hd)) i hi ih
  | cont _ ih => exact .cont ih
  | key m hm => exact .key m hm
  | claim => exact .claim
  | «show» => exact .show

end BorrowCheck.BL.ResCore

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open Islands2 (Codes Laws Ready ReadyNew)

variable {Loc K B : Type} [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B]

variable [LocGeom Loc]

noncomputable instance : Codes World (LCode Loc K B) where
  unf L D c R := R.2 = c.2 ∧ ResCore.Res L D c R.1
  le w r q := r.2 = q.2 ∧ Codes.le w r.1 q.1
  ler w r q := r.2 = q.2 ∧ Codes.ler w r.1 q.1
  settles v c := Codes.settles v c.1
  settlesOn v N c := Codes.settlesOn v N c.1
  fits c f := ResCore.FitsX c f
  supp c := Codes.supp (W := World) c.1
  req r q := r.2 = q.2 ∧ Codes.req (W := World) r.1 q.1

open Classical in
theorem topX_readyNewX {L : Slot → LCode Loc K B → Prop} {D : Atom → Prop} {v : World} {N : Atom → Prop}
    {σ : Share CAtom K B} {ℓ : Loc} {e : EndL Loc K B} (ht : ResCore.TopX σ ℓ e) {R : Share CAtom K B}
    (hR : ResCore.Res L D (σ, ℓ) R) (hs : R.SettlesOnKH v fun s => decide (N s.atom)) :
    Islands2.ReadyNewX L D v N e := by
  induction ht generalizing R with
  | tuple i hi _ ih =>
    obtain ⟨ρs, rfl, hl, hρ⟩ := ResCore.ResF.inv_tuple hR
    exact ih (hρ i hi (by omega)) fun o ho => hs o (.tuple (List.getElem_mem _) ho)
  | @con b n σs ℓ e i hi _ ih =>
    obtain ⟨ρs, rfl, hl, hρ⟩ := ResCore.ResF.inv_con hR
    exact ih (hρ i hi (by omega)) fun o ho =>
      hs o (.variant (a := (n, ρs)) (List.mem_singleton_self _) (List.getElem_mem _) ho)
  | ptr hy _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResCore.ResF.inv_ptrAt hy hR
    exact ih h' fun o ho => hs o (.ptr (.pin ho))
  | pin _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResCore.ResF.inv_pin hR
    exact ih h' fun o ho => hs o (.pin ho)
  | @ex ats b n σs ℓ e i hi _ ih =>
    obtain ⟨ρs, rfl, hl, hρ⟩ := ResCore.ResF.inv_exCon hR
    exact ih (hρ i hi (by omega)) fun o ho =>
      hs o (.ex (.variant (a := (n, ρs)) (List.mem_singleton_self _) (List.getElem_mem _) ho))
  | cont _ ih =>
    rcases ResCore.ResF.inv_edit hR with rfl | ⟨R_C, rfl, -⟩ | ⟨R_C, R_σ, rfl, -, -, hσ⟩
    · exact ih .keep fun o ho => hs o (.cont (by simp) ho)
    · exact ih .keep fun o ho => hs o (.cont (by simp) ho)
    · exact ih hσ fun o ho => hs o (.cont (by simp) ho)
  | @key C P σ a ℓ m hm =>
    obtain ⟨R_C, κ, rfl, hC, hκ⟩ : ∃ R_C κ, R = .life (.edit R_C P) a κ ∧ ResCore.Res L D (C, ℓ) R_C ∧
        (σ.isNone = false → κ.isNone = false) := by
      rcases ResCore.ResF.inv_edit hR with rfl | ⟨R_C, rfl, hC⟩ | ⟨R_C, R_σ, rfl, -, hC, hσ⟩
      · exact ⟨C, σ, rfl, .keep, id⟩
      · exact ⟨R_C, σ, rfl, hC, id⟩
      · refine ⟨R_C, R_σ, rfl, hC, fun h => ?_⟩
        cases hr : R_σ.isNone
        · rfl
        · rw [ResCore.ResF.none_inv hσ hr] at h; exact absurd h (by simp)
    cases m
    · exact ⟨(R_C, ℓ), ⟨rfl, hC⟩, fun o ho => hs o (.content ho),
        fun ha => ⟨rfl, hs _ (.here (by simpa using ha))⟩⟩
    · trivial
    · exact ⟨(R_C, ℓ), ⟨rfl, hC⟩, fun o ho => hs o (.content ho), fun ha =>
        ⟨⟨rfl, hs _ (.here (by simpa using ha))⟩,
          (leHf_none_iff.1 (hs _ (.hereTop (by simpa using ha) (hκ (hm rfl))))).2⟩⟩
  | claim => trivial
  | «show» =>
    obtain ⟨ρ, rfl, h'⟩ := ResCore.ResF.inv_show hR
    exact ⟨(ρ, _), ⟨rfl, h'⟩, fun o ho => hs o (.cont (by simp) ho)⟩

instance : Laws World (LCode Loc K B) where
  le_refl w c := ⟨rfl, Laws.le_refl (W := World) (C := IslandsReal.Code K B) w c.1⟩
  le_trans h₁ h₂ := ⟨h₁.1.trans h₂.1, Laws.le_trans (W := World) (C := IslandsReal.Code K B) h₁.2 h₂.2⟩
  le_mono hv h := ⟨h.1, Laws.le_mono (W := World) (C := IslandsReal.Code K B) hv h.2⟩
  ler_trans h₁ h₂ := ⟨h₁.1.trans h₂.1, Laws.ler_trans (W := World) (C := IslandsReal.Code K B) h₁.2 h₂.2⟩
  ler_mono hv h := ⟨h.1, Laws.ler_mono (W := World) (C := IslandsReal.Code K B) hv h.2⟩
  ler_of_le h := ⟨h.1, Laws.ler_of_le (W := World) (C := IslandsReal.Code K B) h.2⟩
  settle_antitone h hv hs := Laws.settle_antitone (W := World) (C := IslandsReal.Code K B) h.2 hv hs
  settlesOn_of_settles hN hs := Laws.settlesOn_of_settles (W := World) (C := IslandsReal.Code K B) hN hs
  settlesOn_mono hN h := Laws.settlesOn_mono (W := World) (C := IslandsReal.Code K B) hN h
  fits_readyOnX {L D v N c R f} _ hf hR hs e he := by
    obtain ⟨σ, ℓ⟩ := c
    obtain ⟨ρ, ℓ'⟩ := R
    obtain ⟨e', hR⟩ := hR
    dsimp only at e' hR
    subst e'
    exact topX_readyNewX (hf.1 e he) hR hs
  unf_refl _ _ _ := ResCore.unfF_refl
  unf_mono hL hD h := ResCore.unfF_mono hL hD h
  unf_fin h := let ⟨Ds, hD, h'⟩ := ResCore.resF_fin h.2; ⟨Ds, hD, h.1, h'⟩
  fits_nobusy s hf h := (hf.1 _ h).ne_busy s rfl
  settlesOn_supp h := Laws.settlesOn_supp (W := World) (C := IslandsReal.Code K B) h
  supp_finite c := Laws.supp_finite (W := World) (C := IslandsReal.Code K B) c.1
  req_refl c := ⟨rfl, Laws.req_refl (W := World) (C := IslandsReal.Code K B) c.1⟩
  req_symm h := ⟨h.1.symm, Laws.req_symm (W := World) (C := IslandsReal.Code K B) h.2⟩
  req_trans h k := ⟨h.1.trans k.1, Laws.req_trans (W := World) (C := IslandsReal.Code K B) h.2 k.2⟩
  req_ler' h := .inr ⟨h.1, Laws.req_ler (W := World) (C := IslandsReal.Code K B) h.2⟩

/-! ## Direct existential ownership (`ExInOwn`, `exAtoms`), `ExCodes`, and `ExLaws` -/

/-- `ExInOwn P σ`: an owned `.ex xs _` node directly owned by `rawI σ ℓ` (reachable through tuples,
    variants, pointers, pins, `.ex`, and non-loan/non-show continuations — never entering `.show` or
    `.none` loans, nor `.edit` contents/promises) packs an atom satisfying `P`. -/
inductive ExInOwn (P : CAtom → Prop) : Share CAtom K B → Prop
  | here {xs : List CAtom} {σ : Share CAtom K B} : (∃ x ∈ xs, P x) → ExInOwn P (.ex xs σ)
  | ex {xs : List CAtom} {σ : Share CAtom K B} : ExInOwn P σ → ExInOwn P (.ex xs σ)
  | tuple {σs : List (Share CAtom K B)} {σ : Share CAtom K B} : σ ∈ σs → ExInOwn P σ → ExInOwn P (.tuple σs)
  | variant {b : B} {alts : List (Nat × List (Share CAtom K B))} {p : Nat × List (Share CAtom K B)}
      {σ : Share CAtom K B} : p ∈ alts → σ ∈ p.2 → ExInOwn P σ → ExInOwn P (.variant b alts)
  | ptr {b : B} {σ : Share CAtom K B} : ExInOwn P σ → ExInOwn P (.ptr b σ)
  | pin {x : Nat} {σ : Share CAtom K B} : ExInOwn P σ → ExInOwn P (.pin x σ)
  | cont {π : Access CAtom K B} {x : CAtom} {σ : Share CAtom K B} :
      π ≠ .none → π ≠ .show → ExInOwn P σ → ExInOwn P (.life π x σ)

omit [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [LocGeom Loc] in
theorem ExInOwn.mono {P Q : CAtom → Prop} (hPQ : ∀ s, P s → Q s) {σ : Share CAtom K B}
    (h : ExInOwn P σ) : ExInOwn Q σ := by
  induction h with
  | here hex => obtain ⟨x, hx, hp⟩ := hex; exact .here ⟨x, hx, hPQ x hp⟩
  | ex _ ih => exact .ex ih
  | tuple hm _ ih => exact .tuple hm ih
  | variant hp hm _ ih => exact .variant hp hm ih
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | cont h1 h2 _ ih => exact .cont h1 h2 ih

omit [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [LocGeom Loc] in
theorem ExInOwn.toExIn {P : CAtom → Prop} {σ : Share CAtom K B} (h : ExInOwn P σ) : ExIn P σ := by
  induction h with
  | here hex => exact .here hex
  | ex _ ih => exact .ex ih
  | tuple hm _ ih => exact .tuple hm ih
  | variant hp hm _ ih => exact .variant hp hm ih
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | cont hπ _ _ ih => exact .cont hπ ih

omit [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [LocGeom Loc] in
theorem replaceAt_exInOwn_self {P : CAtom → Prop} {p : SharePath} {xs : List CAtom}
    {σ σ_sub τ : Share CAtom K B} (h : Share.ReplaceAt σ_sub (.ex xs σ_sub) p σ τ)
    (hx : ∃ x ∈ xs, P x) : ExInOwn P τ := by
  induction h with
  | empty => exact .here hx
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | tup _ _ _ hτ _ _ ih => exact .tuple (List.mem_of_getElem? hτ) ih
  | con _ _ _ hτ _ _ ih => exact .variant (List.mem_singleton_self _) (List.mem_of_getElem? hτ) ih
  | ex _ ih => exact .ex ih

omit [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [LocGeom Loc] in
theorem replaceAt_exInOwn_mono {P : CAtom → Prop} {p : SharePath} {xs : List CAtom}
    {σ σ_sub τ : Share CAtom K B} (h : Share.ReplaceAt σ_sub (.ex xs σ_sub) p σ τ)
    (hex : ExInOwn P σ) : ExInOwn P τ := by
  induction h with
  | empty => exact .ex hex
  | ptr _ ih => cases hex with | ptr h' => exact .ptr (ih h')
  | pin _ ih => cases hex with | pin h' => exact .pin (ih h')
  | @tup p' i σs τs σ' τ' _ hi hσ hτ hother _ ih =>
    cases hex with
    | tuple hmem h' =>
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hmem
      by_cases hji : j = i
      · subst hji
        have e : σs[j] = σ' := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hσ)
        exact .tuple (List.mem_of_getElem? hτ) (ih (e ▸ h'))
      · have he := hother j hji
        rw [List.getElem?_eq_getElem hj] at he
        exact .tuple (List.mem_of_getElem? he.symm) h'
  | @con p' b n f υs υs' σ' τ' _ hf hσ hτ hother _ ih =>
    cases hex with
    | variant hp hmem h' =>
      rw [List.mem_singleton] at hp; subst hp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hmem
      by_cases hjf : j = f
      · subst hjf
        have e : υs[j] = σ' := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hσ)
        exact .variant (List.mem_singleton_self _) (List.mem_of_getElem? hτ) (ih (e ▸ h'))
      · have he := hother j hjf
        rw [List.getElem?_eq_getElem hj] at he
        exact .variant (List.mem_singleton_self _) (List.mem_of_getElem? he.symm) h'
  | ex _ ih =>
    cases hex with
    | here h' => exact .here h'
    | ex h' => exact .ex (ih h')

mutual
/-- Collect all existential atoms directly owned by `σ` (exact computational mirror of `ExInOwn`). -/
def exAtoms : Share CAtom K B → List Atom
  | .tuple σs => exAtomsList σs
  | .variant _ alts => exAtomsAlts alts
  | .ptr _ σ => exAtoms σ
  | .pin _ σ => exAtoms σ
  | .ex xs σ => xs.map (fun s => s.atom) ++ exAtoms σ
  | .life (.edit _ _) _ σ => exAtoms σ
  | .life (.read _) _ σ => exAtoms σ
  | _ => []
termination_by σ => 3 * σ.size
decreasing_by all_goals simp only [Share.size, Access.size]; omega

def exAtomsList : List (Share CAtom K B) → List Atom
  | [] => []
  | σ :: σs => exAtoms σ ++ exAtomsList σs
termination_by σs => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

def exAtomsAlts : List (Nat × List (Share CAtom K B)) → List Atom
  | [] => []
  | (_, σs) :: alts => exAtomsList σs ++ exAtomsAlts alts
termination_by alts => 3 * Share.altsSize alts + 2
decreasing_by all_goals simp only [Share.altsSize]; omega
end

mutual
theorem mem_exAtoms_iff {a : Atom} :
    ∀ {σ : Share CAtom K B}, a ∈ exAtoms σ ↔ ExInOwn (fun s => s.atom = a) σ
  | .val _ => ⟨fun h => by simp [exAtoms] at h, fun h => by cases h⟩
  | .empty _ => ⟨fun h => by simp [exAtoms] at h, fun h => by cases h⟩
  | .none _ => ⟨fun h => by simp [exAtoms] at h, fun h => by cases h⟩
  | .fn _ _ _ => ⟨fun h => by simp [exAtoms] at h, fun h => by cases h⟩
  | .nom _ _ _ _ => ⟨fun h => by simp [exAtoms] at h, fun h => by cases h⟩
  | .tuple σs => by
    rw [exAtoms, mem_exAtomsList_iff]
    exact ⟨fun ⟨σ, hσ, h⟩ => .tuple hσ h, fun h => by cases h with | tuple hσ h => exact ⟨_, hσ, h⟩⟩
  | .variant b alts => by
    rw [exAtoms, mem_exAtomsAlts_iff]
    exact ⟨fun ⟨p, hp, σ, hσ, h⟩ => .variant hp hσ h,
      fun h => by cases h with | variant hp hσ h => exact ⟨_, hp, _, hσ, h⟩⟩
  | .ptr _ σ => by
    rw [exAtoms, mem_exAtoms_iff]
    exact ⟨.ptr, fun h => by cases h with | ptr h => exact h⟩
  | .pin _ σ => by
    rw [exAtoms, mem_exAtoms_iff]
    exact ⟨.pin, fun h => by cases h with | pin h => exact h⟩
  | .ex xs σ => by
    rw [exAtoms, List.mem_append, List.mem_map, mem_exAtoms_iff]
    constructor
    · rintro (⟨x, hx, rfl⟩ | h)
      · exact .here ⟨x, hx, rfl⟩
      · exact .ex h
    · intro h; cases h with
      | here hex => exact .inl hex
      | ex h => exact .inr h
  | .life π x σ => by
    cases π with
    | none => exact ⟨fun h => by simp [exAtoms] at h, fun h => by cases h with | cont hne _ _ => exact (hne rfl).elim⟩
    | «show» => exact ⟨fun h => by simp [exAtoms] at h, fun h => by cases h with | cont _ hns _ => exact (hns rfl).elim⟩
    | edit C P =>
      rw [exAtoms, mem_exAtoms_iff]
      exact ⟨.cont (by simp) (by simp), fun h => by cases h with | cont _ _ h => exact h⟩
    | read U =>
      rw [exAtoms, mem_exAtoms_iff]
      exact ⟨.cont (by simp) (by simp), fun h => by cases h with | cont _ _ h => exact h⟩
termination_by σ => 3 * σ.size
decreasing_by all_goals simp only [Share.size, Access.size]; omega

theorem mem_exAtomsList_iff {a : Atom} :
    ∀ {σs : List (Share CAtom K B)}, a ∈ exAtomsList σs ↔ ∃ σ ∈ σs, ExInOwn (fun s => s.atom = a) σ
  | [] => by simp [exAtomsList]
  | σ :: σs => by
    rw [exAtomsList, List.mem_append, mem_exAtoms_iff, mem_exAtomsList_iff]
    simp only [List.mem_cons, exists_eq_or_imp]
termination_by σs => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega

theorem mem_exAtomsAlts_iff {a : Atom} :
    ∀ {alts : List (Nat × List (Share CAtom K B))},
      a ∈ exAtomsAlts alts ↔ ∃ p ∈ alts, ∃ σ ∈ p.2, ExInOwn (fun s => s.atom = a) σ
  | [] => by simp [exAtomsAlts]
  | (n, σs) :: alts => by
    rw [exAtomsAlts, List.mem_append, mem_exAtomsList_iff, mem_exAtomsAlts_iff]
    simp only [List.mem_cons, exists_eq_or_imp]
termination_by alts => 3 * Share.altsSize alts + 2
decreasing_by all_goals simp only [Share.altsSize]; omega
end

open Classical in
instance instExCodesLCode : Islands2.ExCodes World (LCode Loc K B) where
  exIn c a := ExInOwn (fun s => s.atom = a) c.1
  settlesOnLive v N c := c.1.SettlesOnLiveH v (fun s => decide (N s.atom))
  settlesLive v c := c.1.SettlesLiveH v
  exSafe D c e := ResCore.TopXSafe D c.1 c.2 e

private theorem dueP_atom_of_exAlive {v : World} {σ : Share CAtom K B}
    {x : List PStep × DKind × (Share CAtom K B × Share CAtom K B)}
    (hDue : σ.DueP (Worlds.dead v) x) (hEx : PStep.ExAlive x.1) :
    ∃ s ∈ σ.atomsL, Worlds.dead v s = true ∧
      ∀ w₀ : World, w₀ ≤ v → Worlds.dead w₀ s = true → σ.DueP (Worlds.dead w₀) x := by
  induction hDue with
  | tuple hi _ ih =>
    obtain ⟨s, hs, hdv, hw⟩ := ih hEx
    exact ⟨s, by simpa [Share.atomsL] using ⟨_, List.mem_of_getElem? hi, hs⟩, hdv,
      fun w₀ hw₀ hds => .tuple hi (hw w₀ hw₀ hds)⟩
  | variant ha hj _ ih =>
    obtain ⟨s, hs, hdv, hw⟩ := ih hEx
    exact ⟨s, by simpa [Share.atomsL] using ⟨_, _, ha, _, List.mem_of_getElem? hj, hs⟩, hdv,
      fun w₀ hw₀ hds => .variant ha hj (hw w₀ hw₀ hds)⟩
  | ptr _ ih =>
    obtain ⟨s, hs, hdv, hw⟩ := ih hEx
    exact ⟨s, by simpa [Share.atomsL] using hs, hdv, fun w₀ hw₀ hds => .ptr (hw w₀ hw₀ hds)⟩
  | pin _ ih =>
    obtain ⟨s, hs, hdv, hw⟩ := ih hEx
    exact ⟨s, by simpa [Share.atomsL] using hs, hdv, fun w₀ hw₀ hds => .pin (hw w₀ hw₀ hds)⟩
  | cont _ ih =>
    obtain ⟨s, hs, hdv, hw⟩ := ih hEx
    exact ⟨s, by simp [Share.atomsL, hs], hdv, fun w₀ hw₀ hds => .cont (hw w₀ hw₀ hds)⟩
  | @here C P a σ' hda =>
    exact ⟨a, by simp [Share.atomsL], hda, fun _ _ hds => .here hds⟩
  | @hereTop C P a σ' hda hnn =>
    exact ⟨a, by simp [Share.atomsL], hda, fun _ _ hds => .hereTop hds hnn⟩
  | content _ ih =>
    obtain ⟨s, hs, hdv, hw⟩ := ih hEx
    exact ⟨s, by simp [Share.atomsL, Access.atomsL, hs], hdv, fun w₀ hw₀ hds => .content (hw w₀ hw₀ hds)⟩
  | @ex ats σ' π k o _ ih =>
    obtain ⟨hall, hEx'⟩ := hEx
    obtain ⟨s, hs, hdv, hw⟩ := ih hEx'
    refine ⟨s, by simp [Share.atomsL, hs], hdv, fun w₀ hw₀ hds => ?_⟩
    have heq : (ats.all fun a => !Worlds.dead w₀ a) = (ats.all fun a => !Worlds.dead v a) := by
      rw [hall, List.all_eq_true]
      intro a ha
      have h1 := List.all_eq_true.1 hall a ha
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h1 ⊢
      cases hd0 : Worlds.dead w₀ a
      · rfl
      · have := Worlds.dead_mono hw₀ hd0; rw [h1] at this; cases this
    rw [← heq]
    exact .ex (hw w₀ hw₀ hds)
  | @nom0 b kc ats ts alt j σ' π k o halt h0 hj _ ih =>
    obtain ⟨s, hs, hdv, hw⟩ := ih hEx
    have hmem : σ' ∈ alt.inst (fun i => (h0 ▸ i).elim0) := by
      rw [NomAlt.inst0] at hj; exact List.mem_of_getElem? hj
    refine ⟨s, ?_, hdv, fun w₀ hw₀ hds => .nom0 halt h0 hj (hw w₀ hw₀ hds)⟩
    rcases Leaf.unfoldEx_inst_atoms b kc ats ts halt (fun i => (h0 ▸ i).elim0) hmem hs with
      h | ⟨τ₀, hτ₀, h⟩ | ⟨i, _⟩
    · simp [Share.atomsL, h]
    · simpa [Share.atomsL] using .inr ⟨τ₀, hτ₀, h⟩
    · exact ((h0 ▸ i) : Fin 0).elim0
  | @nomEx b kc ats ts alt γs j σ' π k o halt hpos hj _ ih =>
    obtain ⟨hall, hEx'⟩ := hEx
    obtain ⟨s, hs, hdv, hw⟩ := ih hEx'
    have hmem : σ' ∈ alt.inst γs := List.mem_of_getElem? hj
    have hsin : s ∈ (Share.nom b kc ats ts).atomsL := by
      rcases Leaf.unfoldEx_inst_atoms b kc ats ts halt γs hmem hs with h | ⟨τ₀, hτ₀, h⟩ | ⟨i, rfl⟩
      · simp [Share.atomsL, h]
      · simpa [Share.atomsL] using .inr ⟨τ₀, hτ₀, h⟩
      · have h1 := List.all_eq_true.1 hall (γs i) (List.mem_ofFn.2 ⟨i, rfl⟩)
        simp [hdv] at h1
    refine ⟨s, hsin, hdv, fun w₀ hw₀ hds => ?_⟩
    have heq : ((List.ofFn γs).all fun a => !Worlds.dead w₀ a) =
        ((List.ofFn γs).all fun a => !Worlds.dead v a) := by
      rw [hall, List.all_eq_true]
      intro a ha
      have h1 := List.all_eq_true.1 hall a ha
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h1 ⊢
      cases hd0 : Worlds.dead w₀ a
      · rfl
      · have := Worlds.dead_mono hw₀ hd0; rw [h1] at this; cases this
    rw [← heq]
    exact .nomEx halt hpos hj (hw w₀ hw₀ hds)

theorem topXSafe_readyLiveX {L : Slot → LCode Loc K B → Prop} {D : Atom → Prop} {v : World} {N : Atom → Prop}
    (hN : ∀ a, N a → Islands.IWorld.dead v a)
    {σ : Share CAtom K B} {ℓ : Loc} {e : EndL Loc K B}
    (ht : ResCore.TopXSafe (Islands.IWorld.dead v) σ ℓ e) {R : Share CAtom K B}
    (hR : ResCore.Res L D (σ, ℓ) R) (hs : R.SettlesLiveH v) :
    Islands2.ReadyLiveX L D v N e := by
  induction ht generalizing R with
  | tuple i hi _ ih =>
    obtain ⟨ρs, rfl, hl, hρ⟩ := ResCore.ResF.inv_tuple hR
    exact ih (hρ i hi (by omega)) fun π k C P hD hEx =>
      hs (.tup i :: π) k C P (.tuple (List.getElem?_eq_getElem (by omega)) hD) hEx
  | @con b n σs ℓ e i hi _ ih =>
    obtain ⟨ρs, rfl, hl, hρ⟩ := ResCore.ResF.inv_con hR
    exact ih (hρ i hi (by omega)) fun π k C P hD hEx =>
      hs (.alt n i :: π) k C P (.variant (List.mem_singleton_self _) (List.getElem?_eq_getElem (by omega)) hD) hEx
  | ptr hy _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResCore.ResF.inv_ptrAt hy hR
    exact ih h' fun π k C P hD hEx => hs (.ptr :: π) k C P (.ptr (.pin hD)) hEx
  | pin _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResCore.ResF.inv_pin hR
    exact ih h' fun π k C P hD hEx => hs π k C P (.pin hD) hEx
  | @ex ats b n σs ℓ e hal i hi _ ih =>
    obtain ⟨ρs, rfl, hl, hρ⟩ := ResCore.ResF.inv_exCon hR
    have hall : ∀ s ∈ ats, Worlds.dead v s = false := fun s hs' => by
      cases hd : Worlds.dead v s
      · rfl
      · exact absurd (IslandsReal.dead_iff.1 hd) (hal s hs')
    have hs' := (Share.settlesLiveH_ex_iff hall).1 hs
    exact ih (hρ i hi (by omega)) fun π k C P hD hEx =>
      hs' (.alt n i :: π) k C P (.variant (List.mem_singleton_self _) (List.getElem?_eq_getElem (by omega)) hD) hEx
  | cont _ ih =>
    have hs_cont : ∀ {C P κ : Share CAtom K B} {a : CAtom},
        (Share.life (.edit C P) a κ).SettlesLiveH v → κ.SettlesLiveH v :=
      fun h π k C' P' hD hEx => h π k C' P' (.cont hD) hEx
    rcases ResCore.ResF.inv_edit hR with rfl | ⟨R_C, rfl, -⟩ | ⟨R_C, R_σ, rfl, -, -, hσ⟩
    · exact ih .keep (hs_cont hs)
    · exact ih .keep (hs_cont hs)
    · exact ih hσ (hs_cont hs)
  | @key C P σ a ℓ m hm =>
    obtain ⟨R_C, κ, rfl, hC, hκ⟩ : ∃ R_C κ, R = .life (.edit R_C P) a κ ∧ ResCore.Res L D (C, ℓ) R_C ∧
        (σ.isNone = false → κ.isNone = false) := by
      rcases ResCore.ResF.inv_edit hR with rfl | ⟨R_C, rfl, hC⟩ | ⟨R_C, R_σ, rfl, -, hC, hσ⟩
      · exact ⟨C, σ, rfl, .keep, id⟩
      · exact ⟨R_C, σ, rfl, hC, id⟩
      · refine ⟨R_C, R_σ, rfl, hC, fun h => ?_⟩
        cases hr : R_σ.isNone
        · rfl
        · rw [ResCore.ResF.none_inv hσ hr] at h; exact absurd h (by simp)
    have hsC : R_C.SettlesLiveH v := fun π k C' P' hD hEx => hs (.content :: π) k C' P' (.content hD) hEx
    cases m
    · exact ⟨(R_C, ℓ), ⟨rfl, hC⟩, hsC,
        fun ha => ⟨rfl, hs [] .here R_C P (.here (IslandsReal.dead_iff.2 (hN a.atom ha))) trivial⟩⟩
    · trivial
    · exact ⟨(R_C, ℓ), ⟨rfl, hC⟩, hsC, fun ha =>
        ⟨⟨rfl, hs [] .here R_C P (.here (IslandsReal.dead_iff.2 (hN a.atom ha))) trivial⟩,
          (leHf_none_iff.1 (hs [] .top R_C (.none R_C.layout)
            (.hereTop (IslandsReal.dead_iff.2 (hN a.atom ha)) (hκ (hm rfl))) trivial)).2⟩⟩
  | claim =>
    cases hR with
    | keep => exact .inl fun π k C' P' hD hEx => hs π k C' P' (.cont hD) hEx
    | claim hd hlt hc2 _ _ hR' => exact .inr ⟨hd, _, (R, _), hlt, ⟨hc2.symm, hR'⟩, hs⟩
  | «show» =>
    obtain ⟨ρ, rfl, h'⟩ := ResCore.ResF.inv_show hR
    exact ⟨(ρ, _), ⟨rfl, h'⟩, fun π k C' P' hD hEx => hs π k C' P' (.cont hD) hEx⟩

open Classical in
theorem topX_readyOnLiveX {L : Slot → LCode Loc K B → Prop} {D : Atom → Prop} {v : World} {N : Atom → Prop}
    {σ : Share CAtom K B} {ℓ : Loc} {e : EndL Loc K B}
    (hnex : ∀ b, Islands.IWorld.dead v b → ¬ ExInOwn (fun s => s.atom = b) σ)
    (ht : ResCore.TopX σ ℓ e) {R : Share CAtom K B}
    (hR : ResCore.Res L D (σ, ℓ) R) (hs : R.SettlesOnLiveH v fun s => decide (N s.atom)) :
    Islands2.ReadyOnLiveX L D v N e := by
  induction ht generalizing R with
  | tuple i hi _ ih =>
    obtain ⟨ρs, rfl, hl, hρ⟩ := ResCore.ResF.inv_tuple hR
    exact ih (fun b hb h => hnex b hb (.tuple (List.getElem_mem hi) h))
      (hρ i hi (by omega)) fun o ho => hs o (.tuple (List.getElem_mem _) ho)
  | @con b n σs ℓ e i hi _ ih =>
    obtain ⟨ρs, rfl, hl, hρ⟩ := ResCore.ResF.inv_con hR
    exact ih (fun b' hb h => hnex b' hb (.variant (List.mem_singleton_self _) (List.getElem_mem hi) h))
      (hρ i hi (by omega)) fun o ho =>
        hs o (.variant (a := (n, ρs)) (List.mem_singleton_self _) (List.getElem_mem _) ho)
  | ptr hy _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResCore.ResF.inv_ptrAt hy hR
    exact ih (fun b' hb h => hnex b' hb (.ptr (.pin h))) h' fun o ho => hs o (.ptr (.pin ho))
  | pin _ ih =>
    obtain ⟨ρ, rfl, h'⟩ := ResCore.ResF.inv_pin hR
    exact ih (fun b' hb h => hnex b' hb (.pin h)) h' fun o ho => hs o (.pin ho)
  | @ex ats b n σs ℓ e i hi _ ih =>
    obtain ⟨ρs, rfl, hl, hρ⟩ := ResCore.ResF.inv_exCon hR
    have hall : ∀ s ∈ ats, Worlds.dead v s = false := fun s hs' => by
      cases hd : Worlds.dead v s
      · rfl
      · exact absurd (.here ⟨s, hs', rfl⟩) (hnex s.atom (IslandsReal.dead_iff.1 hd))
    exact ih (fun b' hb h => hnex b' hb (.ex (.variant (List.mem_singleton_self _) (List.getElem_mem hi) h)))
      (hρ i hi (by omega)) fun o ho =>
        hs o (.ex hall (.variant (a := (n, ρs)) (List.mem_singleton_self _) (List.getElem_mem _) ho))
  | cont _ ih =>
    have hnex' : ∀ b', Islands.IWorld.dead v b' → ¬ ExInOwn (fun s => s.atom = b') _ :=
      fun b' hb h => hnex b' hb (.cont (by simp) (by simp) h)
    rcases ResCore.ResF.inv_edit hR with rfl | ⟨R_C, rfl, -⟩ | ⟨R_C, R_σ, rfl, -, -, hσ⟩
    · exact ih hnex' .keep fun o ho => hs o (.cont (by simp) ho)
    · exact ih hnex' .keep fun o ho => hs o (.cont (by simp) ho)
    · exact ih hnex' hσ fun o ho => hs o (.cont (by simp) ho)
  | @key C P σ a ℓ m hm =>
    obtain ⟨R_C, κ, rfl, hC, hκ⟩ : ∃ R_C κ, R = .life (.edit R_C P) a κ ∧ ResCore.Res L D (C, ℓ) R_C ∧
        (σ.isNone = false → κ.isNone = false) := by
      rcases ResCore.ResF.inv_edit hR with rfl | ⟨R_C, rfl, hC⟩ | ⟨R_C, R_σ, rfl, -, hC, hσ⟩
      · exact ⟨C, σ, rfl, .keep, id⟩
      · exact ⟨R_C, σ, rfl, hC, id⟩
      · refine ⟨R_C, R_σ, rfl, hC, fun h => ?_⟩
        cases hr : R_σ.isNone
        · rfl
        · rw [ResCore.ResF.none_inv hσ hr] at h; exact absurd h (by simp)
    cases m
    · exact ⟨(R_C, ℓ), ⟨rfl, hC⟩, fun o ho => hs o (.content ho),
        fun ha => ⟨rfl, hs _ (.here (by simpa using ha))⟩⟩
    · trivial
    · exact ⟨(R_C, ℓ), ⟨rfl, hC⟩, fun o ho => hs o (.content ho), fun ha =>
        ⟨⟨rfl, hs _ (.here (by simpa using ha))⟩,
          (leHf_none_iff.1 (hs _ (.hereTop (by simpa using ha) (hκ (hm rfl))))).2⟩⟩
  | claim => trivial
  | «show» =>
    obtain ⟨ρ, rfl, h'⟩ := ResCore.ResF.inv_show hR
    exact ⟨(ρ, _), ⟨rfl, h'⟩, fun o ho => hs o (.cont (by simp) ho)⟩

instance instExLawsLCode : Islands2.ExLaws World (LCode Loc K B) where
  settlesOnLive_of_settles {v N c} hN hs := by
    classical
    exact Share.settlesOnLiveH_of_settlesH
      (fun a ha => IslandsReal.dead_iff.2 (hN a.atom (by simpa using ha))) hs
  settlesOnLive_of_funded {v N c} hN hs := by
    classical
    exact Share.settlesOnLiveH_of_funded
      (fun a ha => IslandsReal.dead_iff.2 (hN a.atom (by simpa using ha))) hs
  settlesOnLive_of_settlesLive {v N c} hN hs := by
    classical
    exact Share.settlesOnLiveH_of_settlesLiveH
      (fun a ha => IslandsReal.dead_iff.2 (hN a.atom (by simpa using ha))) hs
  fits_readyOnLiveX {L D v N c R f} _ hnex hf hR hs e he := by
    obtain ⟨σ, ℓ⟩ := c
    obtain ⟨ρ, ℓ'⟩ := R
    obtain ⟨e', hR⟩ := hR
    dsimp only at e' hR
    subst e'
    exact topX_readyOnLiveX hnex (hf.1 e he) hR hs
  settlesLive_of_settles hs := Share.SettlesH.settlesLiveH hs
  settlesLive_antitone hle hwv hs := Share.settleLive_antitoneH hle.2 hwv hs
  settlesLive_of_atoms {v c} h := by
    intro π k C P hDue hEx
    obtain ⟨s, hs, hdv, hw⟩ := dueP_atom_of_exAlive hDue hEx
    obtain ⟨w₀, hw₀v, hdw₀, hset⟩ := h s.atom ⟨s, hs, rfl⟩ (IslandsReal.dead_iff.1 hdv)
    exact leHf_mono (hset π k C P (hw w₀ hw₀v (IslandsReal.dead_iff.2 hdw₀)) hEx) hw₀v
  fits_readyLiveX {L D v N c R f} hN _ hR hs e _ hsafe := by
    obtain ⟨σ, ℓ⟩ := c
    obtain ⟨ρ, ℓ'⟩ := R
    obtain ⟨e', hR⟩ := hR
    dsimp only at e' hR
    subst e'
    exact topXSafe_readyLiveX hN hsafe hR hs
  exSafe_mono hD hsafe := hsafe.mono hD

theorem readyOnLiveX_of_readyNewX {L : Slot → LCode Loc K B → Prop} {D : Atom → Prop}
    {v : World} {N : Atom → Prop} {e : EndL Loc K B}
    (h : Islands2.ReadyNewX L D v N e) : Islands2.ReadyOnLiveX L D v N e := by
  cases e with
  | key s m c p =>
    cases m with
    | edit =>
      obtain ⟨R, hR, hs, hle⟩ := h
      exact ⟨R, hR, Share.settlesOnLiveH_of_settlesOnKH hs, hle⟩
    | inert => trivial
    | own =>
      obtain ⟨R, hR, hs, hle⟩ := h
      exact ⟨R, hR, Share.settlesOnLiveH_of_settlesOnKH hs, hle⟩
  | «show» s c =>
    obtain ⟨R, hR, hs⟩ := h
    exact ⟨R, hR, Share.settlesOnLiveH_of_settlesOnKH hs⟩
  | claim _ _ => trivial
  | busy _ => exact h

theorem readyOnLiveX_of_supp {L : Slot → LCode Loc K B → Prop} {D : Atom → Prop}
    {v : World} {N : Atom → Prop} {e : EndL Loc K B}
    (h : ∀ a, N a → ¬ e.supp (W := World) a) : Islands2.ReadyOnLiveX L D v N e := by
  cases e with
  | key s m c p =>
    cases m with
    | edit =>
      refine ⟨c, Laws.unf_refl _ _ c,
        Share.settlesOnLiveH_of_settlesOnKH (Laws.settlesOn_supp fun a ha hs => h a ha (.inr (.inl hs))),
        fun ha => (h s.atom ha (.inl rfl)).elim⟩
    | inert => trivial
    | own =>
      refine ⟨c, Laws.unf_refl _ _ c,
        Share.settlesOnLiveH_of_settlesOnKH (Laws.settlesOn_supp fun a ha hs => h a ha (.inr (.inl hs))),
        fun ha => (h s.atom ha (.inl rfl)).elim⟩
  | «show» s c =>
    exact ⟨c, Laws.unf_refl _ _ c,
      Share.settlesOnLiveH_of_settlesOnKH (Laws.settlesOn_supp fun a ha hs => h a ha (.inr hs))⟩
  | claim _ _ => trivial
  | busy s => exact fun ha => h s.atom ha rfl

theorem readyOnLiveX_world_mono {L : Slot → LCode Loc K B → Prop} {w v : World} {a : Atom}
    {e : EndL Loc K B} (hwv : w ≤ v)
    (h : Islands2.ReadyOnLiveX L (Islands.IWorld.dead w) (killT {a} w) (· = a) e) :
    Islands2.ReadyOnLiveX L (Islands.IWorld.dead v) (killT {a} v) (· = a) e := by
  have hk : killT {a} w ≤ killT {a} v := killT_mono hwv
  cases e with
  | key s m c p =>
    cases m with
    | edit =>
      obtain ⟨R, hR, hs, hle⟩ := h
      exact ⟨R, Laws.unf_mono (fun _ _ g => g) (fun _ hd => Islands.IWorld.dead_mono hwv hd) hR,
        Share.settlesOnLiveH_world_mono hk hs, fun ha => Laws.le_mono hk (hle ha)⟩
    | inert => trivial
    | own =>
      obtain ⟨R, hR, hs, hle⟩ := h
      exact ⟨R, Laws.unf_mono (fun _ _ g => g) (fun _ hd => Islands.IWorld.dead_mono hwv hd) hR,
        Share.settlesOnLiveH_world_mono hk hs,
        fun ha => ⟨Laws.le_mono hk (hle ha).1, fun v' hv' => (hle ha).2 v' (hk.trans hv')⟩⟩
  | «show» s c =>
    obtain ⟨R, hR, hs⟩ := h
    exact ⟨R, Laws.unf_mono (fun _ _ g => g) (fun _ hd => Islands.IWorld.dead_mono hwv hd) hR,
      Share.settlesOnLiveH_world_mono hk hs⟩
  | claim _ _ => trivial
  | busy _ => exact h

/-! ## The order, world-free -/

variable {GF : BundledGFunctors} {σ τ υ : Share CAtom K B} {ℓ ℓ' : Loc}

local notation "T" => tProp GF (LCode Loc K B)

/-- The order relates codes at the same place. -/
theorem leF_loc {r q : LCode Loc K B} : leF r q ⊢@{T} ⌜r.2 = q.2⌝ := fact_elim.trans (now_elim fun _ h => h.1)

/-- The order keeps the layout. -/
theorem leF_layout {r q : LCode Loc K B} : leF r q ⊢@{T} ⌜r.1.layout = q.1.layout⌝ :=
  fact_elim.trans (now_elim fun _ h => layout_eq_of_leHf h.2)

theorem leF_of_spec {r q : LCode Loc K B} (h : ∀ w : World, w ⊩ r.1 ≤ₕ q.1) (hl : r.2 = q.2) :
    emp ⊢@{T} leF r q :=
  (now_intro fun w => (⟨hl, h w⟩ : Codes.le w r q)).trans
    (fact_of_stable fun _ _ hv h => Laws.le_mono hv h)

/-- Once its atom is dead, a loan is below its type (BC: the lender's type once the borrow has ended). -/
theorem leF_loan_dead {a : CAtom} : Timed.dead a.atom ⊢@{T} leF (.life .none a τ, ℓ) (τ, ℓ) :=
  stable_dead.trans <| hence_mono <| now_mono fun w h =>
    (show Codes.le w ((.life .none a τ, ℓ) : LCode Loc K B) (τ, ℓ) from
      ⟨rfl, (loan_leHf_dead (IslandsReal.dead_iff.2 h)).2 (leHf_refl w τ)⟩)

/-- A field of a tuple may be replaced by a smaller one. -/
theorem leF_tuple_set {σs : List (Share CAtom K B)} {i : Nat} :
    leF (σ, ℓ') (υ, ℓ') ⊢@{T} leF (.tuple (σs.set i σ), ℓ) (.tuple (σs.set i υ), ℓ) :=
  fact_mono fun w h => ⟨rfl, leHf_tuple (by
    induction σs generalizing i with
    | nil => exact .nil
    | cons x xs ih =>
      cases i with
      | zero => exact .cons h.2 (List.forall₂_same.2 fun y _ => leHf_refl w y)
      | succ i => exact .cons (leHf_refl w x) ih)⟩

/-- A pointee may be replaced by a smaller one with the same pin. -/
theorem leF_ptr {b : B} (hp : τ.pinOf = Option.none ∨ σ.pinOf = τ.pinOf) :
    leF (σ, ℓ') (τ, ℓ') ⊢@{T} leF (.ptr b σ, ℓ) (.ptr b τ, ℓ) :=
  fact_mono fun _ h => ⟨rfl, leHf_ptr h.2 hp⟩

theorem leF_unpin : emp ⊢@{T} leF (σ.unpin, ℓ) (σ, ℓ) := leF_of_spec (fun _ => unpin_leHf σ) rfl

/-- Once its atom is dead, a type is below its loan. -/
theorem leF_loan_dead_r {a : CAtom} : Timed.dead a.atom ⊢@{T} leF (τ, ℓ) (.life .none a τ, ℓ) :=
  stable_dead.trans <| hence_mono <| now_mono fun w h =>
    (show Codes.le w ((τ, ℓ) : LCode Loc K B) (.life .none a τ, ℓ) from
      ⟨rfl, (leHf_loan_dead (IslandsReal.dead_iff.2 h)).2 (leHf_refl w τ)⟩)

theorem isNone_eq_false {σ : Share CAtom K B} (h : ∀ L, σ ≠ .none L) : σ.isNone = false := by
  cases σ <;> first | rfl | exact absurd rfl (h _)

theorem leF_tuple_len {σs τs : List (Share CAtom K B)} :
    leF (.tuple σs, ℓ) (.tuple τs, ℓ) ⊢@{T} ⌜σs.length = τs.length⌝ :=
  fact_elim.trans (now_elim fun _ h => (leHf_tuple_tuple h.2).length_eq)

theorem leF_tuple_get {σs τs : List (Share CAtom K B)} {i : Nat} (h₁ : i < σs.length) (h₂ : i < τs.length) :
    leF (.tuple σs, ℓ) (.tuple τs, ℓ) ⊢@{T} leF (σs[i], ℓ') (τs[i], ℓ') :=
  fact_mono fun _ h => ⟨rfl, (leHf_tuple_tuple h.2).get h₁ h₂⟩

theorem leF_tuple_set₂ {σs τs : List (Share CAtom K B)} {i : Nat} :
    leF (.tuple σs, ℓ) (.tuple τs, ℓ) ⊢@{T} leF (.tuple (σs.set i υ), ℓ) (.tuple (τs.set i υ), ℓ) :=
  fact_mono fun w h => ⟨rfl, leHf_tuple (forall₂_set (leHf_refl w υ) (leHf_tuple_tuple h.2))⟩

/-! ## Normal forms, now -/

/-- `σ` is head-normal now: a surface, or nobody there. -/
def whnfN (σ : Share CAtom K B) : T := now fun w => σ.Whnf (Worlds.dead w)

/-- Under the pins and the dead borrowers over a continuation that is not vacant. -/
def stripD (d : CAtom → Bool) : Share CAtom K B → Share CAtom K B
  | .pin _ σ => stripD d σ
  | .life (.edit C P) a σ => if d a = true ∧ σ.silent d = false then stripD d σ else .life (.edit C P) a σ
  | σ => σ

instance whnfN_persistent : Persistent (whnfN (GF := GF) (Loc := Loc) σ) := now_persistent
instance whnfN_affine : Affine (whnfN (GF := GF) (Loc := Loc) σ) := now_affine

theorem now_sep_now {ν μ : World → Prop} : now ν ∗ now μ ⊢@{T} now (fun w => ν w ∧ μ w) :=
  now_sep.mp.trans fun _ _ => pure_elim_left fun h₁ => pure_elim_left fun ⟨hf, h₂⟩ =>
    and_intro (pure_intro ⟨hf, h₁, h₂⟩) .rfl

theorem alive_iff {w : World} {a : CAtom} : a.atom ∉ w.dead ↔ Worlds.dead w a = false := by
  constructor
  · intro h; cases hd : Worlds.dead w a
    · rfl
    · exact absurd (IslandsReal.dead_iff.1 hd) h
  · intro h hd; have := IslandsReal.dead_iff.2 hd; simp_all

/-- Somebody may be at the top of `σ` now (it is not vacant). -/
def fullN (σ : Share CAtom K B) : T := now fun w => σ.silent (Worlds.dead w) = false

/-- Nobody is at the top of `σ` now. -/
def vacantN (σ : Share CAtom K B) : T := now fun w => σ.silent (Worlds.dead w) = true

instance vacantN_persistent : Persistent (vacantN (GF := GF) (Loc := Loc) σ) := now_persistent
instance vacantN_affine : Affine (vacantN (GF := GF) (Loc := Loc) σ) := now_affine

instance fullN_persistent : Persistent (fullN (GF := GF) (Loc := Loc) σ) := now_persistent
instance fullN_affine : Affine (fullN (GF := GF) (Loc := Loc) σ) := now_affine

theorem full_or_vacant : emp ⊢@{T} fullN σ ∨ vacantN σ :=
  (now_intro (ν := fun w => σ.silent (Worlds.dead w) = false ∨ σ.silent (Worlds.dead w) = true)
    fun w => by cases σ.silent (Worlds.dead w) <;> simp).trans now_or.mp

theorem fullN_loan {b' : CAtom} {U : Share CAtom K B} : fullN (.life .none b' U) ⊢@{T} Timed.dead b'.atom :=
  now_mono fun w h => by simp [Share.silent] at h; exact IslandsReal.dead_iff.1 h.1

/-- Below a tuple, a head-normal share is a tuple or made as nobody. -/
theorem leF_tuple_whnf {τs : List (Share CAtom K B)} :
    leF (σ, ℓ) (.tuple τs, ℓ) ∗ whnfN σ ⊢@{T} ⌜σ.Void ∨ ∃ σs, σ = .tuple σs⌝ :=
  (sep_mono_left fact_elim).trans <| now_sep_now.trans <| now_elim fun w h => whnf_le_tuple (W := World) (w := w) (leHf_le h.1.2) h.2

/-- Below a live mutable borrow, a head-normal share is a live mutable borrow (its content below, the way
    back for any content) or made as nobody. -/
theorem leF_edit_whnf {C P : Share CAtom K B} {a : CAtom} {L : Layout B} :
    alive a.atom ∗ leF (σ, ℓ) (.life (.edit C P) a (.none L), ℓ) ∗ whnfN σ ⊢@{T}
      ⌜σ.Void⌝ ∨ ∃ C' P' a' σ₁, ⌜σ = .life (.edit C' P') a' σ₁ ∧ σ₁.layout = L⌝ ∧
        (alive a'.atom ∗ leF (C', ℓ) (C, ℓ) ∗ fundedF (σ₁, ℓ) ∗
          ∀ C'', leF (.life (.edit C'' P') a' (.none L), ℓ) (.life (.edit C'' P) a (.none L), ℓ)) := by
  have key : ∀ w : World, (a.atom ∉ w.dead ∧ (Codes.le w ((σ, ℓ) : LCode Loc K B) (.life (.edit C P) a (.none L), ℓ) ∧
      σ.Whnf (Worlds.dead w))) → _ := fun w h => whnf_leHf_edit (W := World) (w := w) h.2.1.2 (alive_iff.1 h.1) h.2.2
  refine (sep_mono_right ((sep_mono_left fact_elim).trans now_sep_now)).trans now_sep_now |>.trans ?_
  refine pure_elim (σ.Void ∨ ∃ C' P' a' σ₁, σ = .life (.edit C' P') a' σ₁ ∧ σ₁.layout = L)
    (now_elim fun w h => (key w h).imp id fun ⟨C', P', a', σ₁, e, hl, _⟩ => ⟨C', P', a', σ₁, e, hl⟩) fun hc => ?_
  iintro #HN
  rcases hc with hv | ⟨C', P', a', σ₁, rfl, hl₁⟩
  · ileft; ipureintro; exact hv
  have ext : ∀ w : World, (a.atom ∉ w.dead ∧ (Codes.le w ((Share.life (.edit C' P') a' σ₁, ℓ) : LCode Loc K B)
      (.life (.edit C P) a (.none L), ℓ) ∧ (Share.life (.edit C' P') a' σ₁).Whnf (Worlds.dead w))) →
      Worlds.dead w a' = false ∧ w ⊩ C' ≤ₕ C ∧ w ⊩ P ≤ₕ P' ∧ (∀ u, w ≤ u → Worlds.dead u a' → Worlds.dead u a) ∧
        w ⊩ σ₁ ≤ₕ .none L :=
    fun w h => match key w h with
      | .inl hv => absurd hv (by simp [Share.Void])
      | .inr ⟨_, _, _, _, e, _, r⟩ => by cases e; exact r
  iright; iexists C', P', a', σ₁
  isplit
  · ipureintro; exact ⟨rfl, hl₁⟩
  isplitl []
  · have hA : (now fun w => a.atom ∉ w.dead ∧ (Codes.le w ((Share.life (.edit C' P') a' σ₁, ℓ) : LCode Loc K B)
        (.life (.edit C P) a (.none L), ℓ) ∧ (Share.life (.edit C' P') a' σ₁).Whnf (Worlds.dead w))) ⊢@{T}
        alive a'.atom := by unfold alive; exact now_mono fun w h => alive_iff.2 (ext w h).1
    iapply hA; iexact HN
  isplitl []
  · iapply ((now_mono (μ := fun w => Codes.le w ((C', ℓ) : LCode Loc K B) (C, ℓ)) fun w h => ⟨rfl, (ext w h).2.1⟩).trans
      (fact_of_stable fun _ _ hv h => Laws.le_mono hv h) : _ ⊢@{T} leF (C', ℓ) (C, ℓ))
    iexact HN
  isplitl []
  · iapply ((now_mono (μ := fun w => ∀ v, w ≤ v → Codes.settles v ((σ₁, ℓ) : LCode Loc K B))
        fun w h => (leHf_none_iff.1 (ext w h).2.2.2.2).2).trans
      ((fact_of_stable fun _ _ hwv h u hu => h u (hwv.trans hu)).trans (fact_mono fun w h => h w le_rfl)) :
        _ ⊢@{T} fundedF (σ₁, ℓ))
    iexact HN
  · iintro %C''
    iapply ((now_mono (μ := fun w => ∀ v, w ≤ v → Codes.le v ((Share.life (.edit C'' P') a' (.none L), ℓ) : LCode Loc K B)
        (.life (.edit C'' P) a (.none L), ℓ)) fun w h v hv =>
        ⟨rfl, leHf_edit (leHf_refl _ _) (leHf_mono (ext w h).2.2.1 hv) fun u hu => (ext w h).2.2.2.1 u (hv.trans hu)⟩).trans
      ((fact_of_stable fun _ _ hwv h u hu => h u (hwv.trans hu)).trans (fact_mono fun w h => h w le_rfl)) :
        _ ⊢@{T} leF (.life (.edit C'' P') a' (.none L), ℓ) (.life (.edit C'' P) a (.none L), ℓ))
    iexact HN

/-- Below an openable mutable borrow, a head-normal share is an openable mutable borrow (its content below,
    the way back for any content) or made as nobody. Uses `World.hid_down` to transport non-sealedness. -/
theorem leF_edit_whnf_open {C P : Share CAtom K B} {a : CAtom} {L : Layout B} :
    openable a.atom ∗ leF (σ, ℓ) (.life (.edit C P) a (.none L), ℓ) ∗ whnfN σ ⊢@{T}
      ⌜σ.Void⌝ ∨ ∃ C' P' a' σ₁, ⌜σ = .life (.edit C' P') a' σ₁ ∧ σ₁.layout = L⌝ ∧
        (openable a'.atom ∗ leF (C', ℓ) (C, ℓ) ∗ fundedF (σ₁, ℓ) ∗
          ∀ C'', leF (.life (.edit C'' P') a' (.none L), ℓ) (.life (.edit C'' P) a (.none L), ℓ)) := by
  have key : ∀ w : World, ((a.atom ∉ w.dead ∧ a.atom ∉ w.hid) ∧
      (Codes.le w ((σ, ℓ) : LCode Loc K B) (.life (.edit C P) a (.none L), ℓ) ∧
        σ.Whnf (Worlds.dead w))) → _ :=
    fun w h => whnf_leHf_edit (W := World) (w := w) h.2.1.2 (alive_iff.1 h.1.1) h.2.2
  refine (sep_mono_right ((sep_mono_left fact_elim).trans now_sep_now)).trans now_sep_now |>.trans ?_
  refine pure_elim (σ.Void ∨ ∃ C' P' a' σ₁, σ = .life (.edit C' P') a' σ₁ ∧ σ₁.layout = L)
    (now_elim fun w h => (key w h).imp id fun ⟨C', P', a', σ₁, e, hl, _⟩ => ⟨C', P', a', σ₁, e, hl⟩) fun hc => ?_
  iintro #HN
  rcases hc with hv | ⟨C', P', a', σ₁, rfl, hl₁⟩
  · ileft; ipureintro; exact hv
  have ext : ∀ w : World, ((a.atom ∉ w.dead ∧ a.atom ∉ w.hid) ∧
      (Codes.le w ((Share.life (.edit C' P') a' σ₁, ℓ) : LCode Loc K B)
        (.life (.edit C P) a (.none L), ℓ) ∧ (Share.life (.edit C' P') a' σ₁).Whnf (Worlds.dead w))) →
      Worlds.dead w a' = false ∧ w ⊩ C' ≤ₕ C ∧ w ⊩ P ≤ₕ P' ∧
        (∀ u, w ≤ u → Worlds.dead u a' → Worlds.dead u a) ∧ w ⊩ σ₁ ≤ₕ .none L :=
    fun w h => match key w h with
      | .inl hv => absurd hv (by simp [Share.Void])
      | .inr ⟨_, _, _, _, e, _, r⟩ => by cases e; exact r
  iright; iexists C', P', a', σ₁
  isplit
  · ipureintro; exact ⟨rfl, hl₁⟩
  isplitl []
  · have hA : (now fun w => (a.atom ∉ w.dead ∧ a.atom ∉ w.hid) ∧
        (Codes.le w ((Share.life (.edit C' P') a' σ₁, ℓ) : LCode Loc K B)
          (.life (.edit C P) a (.none L), ℓ) ∧ (Share.life (.edit C' P') a' σ₁).Whnf (Worlds.dead w))) ⊢@{T}
        openable a'.atom := by
      unfold openable
      refine now_mono fun w h => ?_
      have he := ext w h
      refine ⟨alive_iff.2 he.1, fun ha'h => ?_⟩
      have hda : a.atom ∈ (w.kill {a'.atom}).dead :=
        IslandsReal.dead_iff.1 (he.2.2.2.1 (w.kill {a'.atom}) (w.le_kill {a'.atom})
          (IslandsReal.dead_iff.2 ⟨a'.atom, .inr rfl, w.le_refl _⟩))
      obtain ⟨c, hc | hc, hac⟩ := hda
      · exact h.1.1 (w.dead_down hac hc)
      · exact h.1.2 (w.hid_down hac (hc ▸ ha'h))
    iapply hA; iexact HN
  isplitl []
  · iapply ((now_mono (μ := fun w => Codes.le w ((C', ℓ) : LCode Loc K B) (C, ℓ)) fun w h => ⟨rfl, (ext w h).2.1⟩).trans
      (fact_of_stable fun _ _ hv h => Laws.le_mono hv h) : _ ⊢@{T} leF (C', ℓ) (C, ℓ))
    iexact HN
  isplitl []
  · iapply ((now_mono (μ := fun w => ∀ v, w ≤ v → Codes.settles v ((σ₁, ℓ) : LCode Loc K B))
        fun w h => (leHf_none_iff.1 (ext w h).2.2.2.2).2).trans
      ((fact_of_stable fun _ _ hwv h u hu => h u (hwv.trans hu)).trans (fact_mono fun w h => h w le_rfl)) :
        _ ⊢@{T} fundedF (σ₁, ℓ))
    iexact HN
  · iintro %C''
    iapply ((now_mono (μ := fun w => ∀ v, w ≤ v → Codes.le v ((Share.life (.edit C'' P') a' (.none L), ℓ) : LCode Loc K B)
        (.life (.edit C'' P) a (.none L), ℓ)) fun w h v hv =>
        ⟨rfl, leHf_edit (leHf_refl _ _) (leHf_mono (ext w h).2.2.1 hv) fun u hu => (ext w h).2.2.2.1 u (hv.trans hu)⟩).trans
      ((fact_of_stable fun _ _ hwv h u hu => h u (hwv.trans hu)).trans (fact_mono fun w h => h w le_rfl)) :
        _ ⊢@{T} leF (.life (.edit C'' P') a' (.none L), ℓ) (.life (.edit C'' P) a (.none L), ℓ))
    iexact HN

/-- Below a variant, a head-normal share is a variant or made as nobody. -/
theorem leF_variant_whnf {b : B} {alts' : List (Nat × List (Share CAtom K B))} :
    leF (σ, ℓ) (.variant b alts', ℓ) ∗ whnfN σ ⊢@{T} ⌜σ.Void ∨ ∃ alts, σ = .variant b alts⌝ :=
  (sep_mono_left fact_elim).trans <| now_sep_now.trans <|
    now_elim fun w h => whnf_le_variant (W := World) (w := w) (leHf_le h.1.2) h.2

/-- An alternative of a variant below another has an alternative with the same tag above it, fieldwise. -/
theorem leF_variant_alt {b : B} {alts alts' : List (Nat × List (Share CAtom K B))} {n : Nat}
    {σs : List (Share CAtom K B)} (hm : (n, σs) ∈ alts) :
    leF (.variant b alts, ℓ) (.variant b alts', ℓ) ⊢@{T}
      ∃ τs, ⌜(n, τs) ∈ alts'⌝ ∧ leF (.tuple σs, ℓ') (.tuple τs, ℓ') := by
  refine fact_elim.trans <| (now_mono (μ := fun w => ∃ τs, (n, τs) ∈ alts' ∧ ∀ v, w ≤ v →
      Codes.le v ((Share.tuple σs, ℓ') : LCode Loc K B) (.tuple τs, ℓ')) fun w h => ?_).trans <|
    now_exists.mp.trans <| exists_mono fun τs => now_and.mp.trans <| and_mono (now_elim fun _ h => h) <|
      (fact_of_stable fun _ _ hwv h u hu => h u (hwv.trans hu)).trans (fact_mono fun w h => h w le_rfl)
  obtain ⟨-, hv⟩ := leHf_variant_iff.1 h.2
  obtain ⟨⟨n', τs⟩, hm', e, hf⟩ := hv _ hm
  cases e
  exact ⟨τs, hm', fun v hv => ⟨rfl, leHf_mono (leHf_tuple hf) hv⟩⟩

/-- A constructor whose fields are below an alternative is below the variant. -/
theorem leF_con_variant {b : B} {alts' : List (Nat × List (Share CAtom K B))} {n : Nat}
    {σs τs : List (Share CAtom K B)} (hm : (n, τs) ∈ alts') :
    leF (.tuple σs, ℓ') (.tuple τs, ℓ') ⊢@{T} leF (.variant b [(n, σs)], ℓ) (.variant b alts', ℓ) :=
  fact_mono fun _ h => ⟨rfl, con_leHf_variant hm (leHf_tuple_tuple h.2)⟩

omit [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [LocGeom Loc] in
theorem leHf_ex_con {w : World} {ats : List CAtom} {b : B} {n : Nat} {σs τs : List (Share CAtom K B)}
    (h : List.Forall₂ (LeHf w) σs τs) :
    w ⊩ .ex ats (.variant b [(n, σs)]) ≤ₕ .ex ats (.variant b [(n, τs)]) := by
  refine leHf_iff.2 ⟨fun v hv => ?_, fun v hv π k C P hm => ?_⟩
  · simp only [Share.hd, Share.hdR, Head.ofEx]
    refine ⟨(Head.match_ex' rfl).2 ⟨ats, [(n, σs)], rfl, AtomsEq.refl v ats, fun a ha => ?_⟩,
      .inr ⟨rfl, AtomsEq.refl v ats, fun a ha => ?_⟩⟩
    · rw [List.mem_singleton] at ha; subst ha
      exact ⟨(n, τs), List.mem_singleton_self _, rfl, h.imp fun _ _ g => leHf_mono g hv⟩
    · rw [List.mem_singleton] at ha; subst ha
      exact ⟨(n, τs), List.mem_singleton_self _, rfl, h.imp fun _ _ g => leHf_leF (leHf_mono g hv)⟩
  · cases hm with
    | ex hm1 =>
      cases hm1 with
      | variant ha hj hm2 =>
        rw [List.mem_singleton] at ha; cases ha
        obtain ⟨τ, hτ, hle⟩ := forall₂_getElem? h hj
        rcases (leHf_iff.1 hle).2 v hv _ k C P hm2 with hpaid | ⟨C', P', hm', h1, h2⟩
        · exact .inl hpaid
        · exact .inr ⟨C', P', .ex (.variant (List.mem_singleton_self _) hτ hm'), h1, h2⟩

omit [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [LocGeom Loc] in
theorem leHf_ex_con_inv {w : World} {ats ats' : List CAtom} {b b' : B} {n n' : Nat}
    {σs τs : List (Share CAtom K B)}
    (h : w ⊩ .ex ats (.variant b [(n, σs)]) ≤ₕ .ex ats' (.variant b' [(n', τs)])) :
    b = b' ∧ n = n' ∧ AtomsEq w ats ats' ∧ List.Forall₂ (LeHf w) σs τs := by
  have m := ((leHf_iff.1 h).1 w le_rfl).1
  simp only [Share.hd, Head.ofEx] at m
  obtain ⟨_, _, e, has, hv⟩ := (Head.match_ex' rfl).1 m
  cases e
  obtain ⟨_, ha', en, hf⟩ := hv (n, σs) (List.mem_singleton_self _)
  rw [List.mem_singleton] at ha'; subst ha'
  exact ⟨rfl, en, has, hf⟩

theorem leF_ex_con {ats : List CAtom} {b : B} {n : Nat} {σs τs : List (Share CAtom K B)} :
    leF (.tuple σs, ℓ') (.tuple τs, ℓ') ⊢@{T}
      leF (.ex ats (.variant b [(n, σs)]), ℓ) (.ex ats (.variant b [(n, τs)]), ℓ) :=
  fact_mono fun _ h => ⟨rfl, leHf_ex_con (leHf_tuple_tuple h.2)⟩

theorem leF_ex_con_inv {ats ats' : List CAtom} {b : B} {n : Nat} {σs τs : List (Share CAtom K B)} :
    leF (.ex ats (.variant b [(n, σs)]), ℓ) (.ex ats' (.variant b [(n, τs)]), ℓ) ⊢@{T}
      leF (.variant b [(n, σs)], ℓ) (.variant b [(n, τs)], ℓ) :=
  fact_mono fun _ h => ⟨rfl, con_leHf_variant (List.mem_singleton_self _) (leHf_ex_con_inv h.2).2.2.2⟩

/-! ## Droppable and funded shares -/

/-- `σ` may be forgotten, from now on (BC's `Forgettable … false`): below `empty` of its layout. -/
def dropF (σ : Share CAtom K B) : T := fact fun w => σ.DroppableH w

instance dropF_persistent : Persistent (dropF (GF := GF) (Loc := Loc) σ) := fact_persistent
instance dropF_affine : Affine (dropF (GF := GF) (Loc := Loc) σ) := fact_affine

theorem leF_dropF {L : Layout B} : leF (σ, ℓ) (.empty L, ℓ) ⊢@{T} dropF σ :=
  fact_mono fun _ h => by
    have hl := layout_eq_of_leHf h.2
    simp only [Share.layout_empty] at hl
    rw [Share.DroppableH, hl]; exact h.2

theorem dropF_tuple_head {σs : List (Share CAtom K B)} : dropF (.tuple (σ :: σs)) ⊢@{T} dropF σ :=
  fact_mono fun _ h => Share.droppableH_tuple.1 h σ List.mem_cons_self

theorem dropF_tuple_tail {σs : List (Share CAtom K B)} : dropF (.tuple (σ :: σs)) ⊢@{T} dropF (.tuple σs) :=
  fact_mono fun _ h => Share.droppableH_tuple.2 fun τ hτ => Share.droppableH_tuple.1 h τ (List.mem_cons_of_mem _ hτ)

theorem dropF_alts_head {b : B} {n : Nat} {σs : List (Share CAtom K B)} {alts : List (Nat × List (Share CAtom K B))} :
    dropF (.variant b ((n, σs) :: alts)) ⊢@{T} dropF (.tuple σs) :=
  fact_mono fun _ h => Share.droppableH_tuple.2 fun τ hτ => Share.droppableH_variant.1 h _ List.mem_cons_self τ hτ

theorem dropF_ptr {b : B} : dropF (.ptr b σ) ⊢@{T} fundedF (σ, ℓ') :=
  fact_mono fun w h => Share.droppableH_ptr.1 h w le_rfl

theorem dropF_pin {x : Nat} : dropF (.pin x σ) ⊢@{T} dropF σ := fact_mono fun _ h => Share.droppableH_pin.1 h

theorem dropF_ex {ats : List CAtom} {b : B} {a : Nat × List (Share CAtom K B)}
    {alts : List (Nat × List (Share CAtom K B))} :
    dropF (.ex ats (.variant b (a :: alts))) ⊢@{T} dropF (.variant b (a :: alts)) :=
  fact_mono fun _ h => Share.droppableH_iff.2 fun v hv =>
    ⟨Share.complete_ex_variant.1 (Share.droppableH_iff.1 h v hv).1,
      by have hs := (Share.droppableH_iff.1 h v hv).2; simpa [Share.settlesH_iff] using hs⟩

theorem dropF_loan_dead {a : CAtom} : dropF (.life .none a τ) ⊢@{T} Timed.dead a.atom :=
  fact_elim.trans (now_mono fun _ h => IslandsReal.dead_iff.1 h.dead_of_loan)

theorem dropF_show_alive {a : CAtom} : dropF (.life .show a τ) ∗ alive a.atom ⊢@{T} False :=
  (sep_mono_left fact_elim).trans <| now_sep_now.trans <|
    (now_elim (φ := False) fun w h =>
      h.1.complete (.live (fun _ _ h => by cases h) (alive_iff.1 h.2))).trans (pure_elim' False.elim)

theorem dropF_none {L : Layout B} : dropF (.none L) ⊢@{T} False :=
  fact_elim.trans ((now_elim (φ := False) fun _ h => Share.not_droppableH_none h).trans (pure_elim' False.elim))

theorem dropF_edit_none {C P : Share CAtom K B} {a : CAtom} {L : Layout B} :
    dropF (.life (.edit C P) a (.none L)) ⊢@{T} False :=
  fact_elim.trans ((now_elim (φ := False) fun _ h => Share.not_droppableH_edit_none h).trans (pure_elim' False.elim))

theorem dropF_edit_alive {C P : Share CAtom K B} {a : CAtom} :
    dropF (.life (.edit C P) a σ) ∗ alive a.atom ⊢@{T} fullN σ :=
  (sep_mono_left fact_elim).trans <| now_sep_now.trans <| now_mono fun w ⟨h, ha⟩ => by
    have hc := h.complete
    cases hs : σ.silent (Worlds.dead w)
    · rfl
    · exact (hc (.liveEdit (alive_iff.1 ha) hs)).elim

theorem dropF_read_none {U : Share CAtom K B} {a : CAtom} {L : Layout B} :
    dropF (.life (.read U) a (.none L)) ⊢@{T} False :=
  fact_elim.trans ((now_elim (φ := False) fun _ h => Share.not_droppableH_read_none h).trans (pure_elim' False.elim))

theorem fundedF_tuple_head {σs : List (Share CAtom K B)} : fundedF (.tuple (σ :: σs), ℓ) ⊢@{T} fundedF (σ, ℓ') :=
  fact_mono fun _ h => Share.settlesH_tuple.1 h σ List.mem_cons_self

theorem fundedF_tuple_tail {σs : List (Share CAtom K B)} :
    fundedF (.tuple (σ :: σs), ℓ) ⊢@{T} fundedF (.tuple σs, ℓ') :=
  fact_mono fun _ h => Share.settlesH_tuple.2 fun τ hτ => Share.settlesH_tuple.1 h τ (List.mem_cons_of_mem _ hτ)

theorem fundedF_alts_head {b : B} {n : Nat} {σs : List (Share CAtom K B)} {alts : List (Nat × List (Share CAtom K B))} :
    fundedF (.variant b ((n, σs) :: alts), ℓ) ⊢@{T} fundedF (.tuple σs, ℓ') :=
  fact_mono fun _ h => Share.settlesH_tuple.2 fun τ hτ => Share.settlesH_variant.1 h _ List.mem_cons_self τ hτ

theorem fundedF_ptr {b : B} : fundedF (.ptr b σ, ℓ) ⊢@{T} fundedF (σ, ℓ') :=
  fact_mono fun _ h => Share.settlesH_ptr.1 h

theorem fundedF_pin {x : Nat} : fundedF (.pin x σ, ℓ) ⊢@{T} fundedF (σ, ℓ) :=
  fact_mono fun _ h => Share.settlesH_pin.1 h

theorem fundedF_ex {ats : List CAtom} : fundedF (.ex ats σ, ℓ) ⊣⊢@{T} fundedF (σ, ℓ) :=
  ⟨fact_mono fun _ (h : (Share.ex ats σ).SettlesH _) => show σ.SettlesH _ from by simpa [Share.settlesH_iff] using h,
    fact_mono fun _ (h : σ.SettlesH _) => show (Share.ex ats σ).SettlesH _ from by simpa [Share.settlesH_iff] using h⟩

theorem fundedF_loan {a : CAtom} : fundedF (.life .none a τ, ℓ) ⊢@{T} fundedF (τ, ℓ) :=
  fact_mono fun _ h => (Share.settlesH_life.1 h).2

theorem fundedF_show {a : CAtom} : fundedF (.life .show a τ, ℓ) ⊢@{T} fundedF (τ, ℓ) :=
  fact_mono fun _ h => (Share.settlesH_life.1 h).2

/-- A funded borrow is an inert key: its content settles and, once dead, is below its promise, for ever. -/
theorem fundedF_inert {C P : Share CAtom K B} {a : CAtom} {L : Layout B} {s : Slot} (hs : s = a) :
    fundedF (.life (.edit C P) a (.none L), ℓ) ⊢@{T} inert s (C, ℓ) (P, ℓ) :=
  fact_mono fun _ h => by
    have := Access.settlesH_edit.1 (Share.settlesH_life.1 h).1
    exact ⟨this.1, fun hd => ⟨rfl, this.2.1 (hs ▸ IslandsReal.dead_iff.2 hd)⟩⟩

/-- The content of a borrower over any continuation may be replaced by a smaller one. -/
theorem leF_edit_content {a : CAtom} {C P : Share CAtom K B} :
    leF (σ, ℓ) (C, ℓ) ⊢@{T} leF (.life (.edit σ P) a τ, ℓ) (.life (.edit C P) a τ, ℓ) :=
  fact_mono fun _ h => ⟨rfl, leHf_edit_of h.2 (leHf_refl _ _) (leHf_refl _ _) (fun _ _ h => h) id⟩

/-- A funded owner over any continuation: its key is inert. -/
theorem fundedF_owner_inert {C P σ' : Share CAtom K B} {a : CAtom} {s : Slot} (hs : s = a) :
    fundedF (.life (.edit C P) a σ', ℓ) ⊢@{T} inert s (C, ℓ) (P, ℓ) :=
  fact_mono fun _ h => by
    have := Access.settlesH_edit.1 (Share.settlesH_life.1 h).1
    exact ⟨this.1, fun hd => ⟨rfl, this.2.1 (hs ▸ IslandsReal.dead_iff.2 hd)⟩⟩

/-- A funded owner's continuation is funded. -/
theorem fundedF_owner_cont {C P σ' : Share CAtom K B} {a : CAtom} :
    fundedF (.life (.edit C P) a σ', ℓ) ⊢@{T} fundedF (σ', ℓ) :=
  fact_mono fun _ h => (Share.settlesH_life.1 h).2

/-! ## The order without locations, and completeness now -/

/-- `σ` is below `τ` from now on (for values, which have no place). -/
def leS (σ τ : Share CAtom K B) : T := fact fun w => w ⊩ σ ≤ₕ τ

instance leS_persistent : Persistent (leS (GF := GF) (Loc := Loc) σ τ) := fact_persistent
instance leS_affine : Affine (leS (GF := GF) (Loc := Loc) σ τ) := fact_affine

theorem leF_leS : leF (σ, ℓ) (τ, ℓ) ⊢@{T} leS σ τ := fact_mono fun _ h => h.2
theorem leS_leF : leS σ τ ⊢@{T} leF (σ, ℓ) (τ, ℓ) := fact_mono fun _ h => ⟨rfl, h⟩

theorem leS_layout : leS σ τ ⊢@{T} ⌜σ.layout = τ.layout⌝ := fact_elim.trans (now_elim fun _ h => layout_eq_of_leHf h)

theorem leS_refl : emp ⊢@{T} leS σ σ :=
  (now_intro fun w => leHf_refl w σ).trans (fact_of_stable fun _ _ hv h => leHf_mono h hv)

theorem leS_trans : leS σ τ ∗ leS τ υ ⊢@{T} leS σ υ :=
  hence_sep.trans <| hence_mono <| now_sep_now.trans <| now_mono fun _ h => leHf_trans h.1 h.2

theorem leS_ptr_pin {b : B} {x : Nat} (hp : σ.pinOf = Option.none) : emp ⊢@{T} leS (.ptr b (.pin x σ)) (.ptr b σ) :=
  (now_intro fun _ => leHf_ptr pin_leHf (.inl hp)).trans (fact_of_stable fun _ _ hv h => leHf_mono h hv)

theorem leS_ptr_pin_l {b : B} {x : Nat} (hp : τ.pinOf = Option.none) :
    leS (.ptr b τ) υ ⊢@{T} leS (.ptr b (.pin x τ)) υ :=
  emp_sep.mpr.trans ((sep_mono_left (leS_ptr_pin (b := b) (x := x) hp)).trans leS_trans)

theorem leS_pin {x : Nat} : emp ⊢@{T} leS σ (.pin x σ) :=
  (now_intro fun w => leHf_pin (x := x) (w := w) (σ := σ)).trans (fact_of_stable fun _ _ hv h => leHf_mono h hv)

theorem leS_tuple_nil : emp ⊢@{T} leS (.tuple []) (.tuple []) := leS_refl

theorem leS_tuple_cons {σ' : Share CAtom K B} {σs σs' : List (Share CAtom K B)} :
    leS σ' σ ∗ leS (.tuple σs') (.tuple σs) ⊢@{T} leS (.tuple (σ' :: σs')) (.tuple (σ :: σs)) :=
  hence_sep.trans <| hence_mono <| now_sep_now.trans <| now_mono fun _ h =>
    leHf_tuple (.cons h.1 (leHf_tuple_tuple h.2))

theorem leS_tuple_len {σs σs' : List (Share CAtom K B)} : leS (.tuple σs') (.tuple σs) ⊢@{T} ⌜σs'.length = σs.length⌝ :=
  fact_elim.trans (now_elim fun _ h => (leHf_tuple_tuple h).length_eq)

theorem leS_con_variant {b : B} {n : Nat} {σs σs' : List (Share CAtom K B)} {alts : List (Nat × List (Share CAtom K B))}
    (hm : (n, σs) ∈ alts) : leS (.tuple σs') (.tuple σs) ⊢@{T} leS (.variant b [(n, σs')]) (.variant b alts) :=
  fact_mono fun _ h => con_leHf_variant hm (leHf_tuple_tuple h)

theorem leS_ex_con {ats : List CAtom} {b : B} {n : Nat} {σs σs' : List (Share CAtom K B)} :
    leS (.tuple σs') (.tuple σs) ⊢@{T} leS (.ex ats (.variant b [(n, σs')])) (.ex ats (.variant b [(n, σs)])) :=
  fact_mono fun _ h => leHf_ex_con (leHf_tuple_tuple h)

theorem leS_tuple_uncons {σ' : Share CAtom K B} {σs σs' : List (Share CAtom K B)} :
    leS (.tuple (σ' :: σs')) (.tuple (σ :: σs)) ⊢@{T} leS σ' σ ∗ leS (.tuple σs') (.tuple σs) :=
  persistent_sep_dup_mp.trans (sep_mono (fact_mono fun _ h => (List.forall₂_cons.1 (leHf_tuple_tuple h)).1)
    (fact_mono fun _ h => leHf_tuple (List.forall₂_cons.1 (leHf_tuple_tuple h)).2))

/-- The order on tuples is the order on their fields. -/
theorem leS_tuple_fields : ∀ {σs τs : List (Share CAtom K B)},
    leS (.tuple σs) (.tuple τs) ⊣⊢@{T} [∗list] σ;τ ∈ σs;τs, leS σ τ
  | [], [] => ⟨Affine.affine, leS_tuple_nil⟩
  | [], _ :: _ => ⟨leS_tuple_len.trans (pure_elim' fun h => by simp at h), false_elim⟩
  | _ :: _, [] => ⟨leS_tuple_len.trans (pure_elim' fun h => by simp at h), false_elim⟩
  | _ :: _, _ :: _ => ⟨leS_tuple_uncons.trans (sep_mono_right leS_tuple_fields.1),
      (sep_mono_right leS_tuple_fields.2).trans leS_tuple_cons⟩

/-- The located order on tuples is the order on their fields, at any places of the fields. -/
theorem leF_tuple_fields {σs τs : List (Share CAtom K B)} (f : Nat → Loc) :
    leF (.tuple σs, ℓ) (.tuple τs, ℓ) ⊣⊢@{T} [∗list] i ↦ σ;τ ∈ σs;τs, leF (σ, f i) (τ, f i) :=
  ⟨leF_leS.trans (leS_tuple_fields.1.trans (BigSepL2.bigSepL2_mono_of_forall leS_leF)),
    (BigSepL2.bigSepL2_mono_of_forall leF_leS).trans (leS_tuple_fields.2.trans leS_leF)⟩

section SatV

variable [IslandsTok GF (LCode Loc K B)]

/-- `σ` is below `τ` from now on at every place, once the claims of ended, logged islands are unfolded. -/
def SatV (σ τ : Share CAtom K B) : T :=
  iprop(∃ (R : Share CAtom K B) (Zs : List (Slot × LCode Loc K B × Finset (Islands2.End (LCode Loc K B))))
      (Ds : List Atom),
    ⌜∀ ℓ : Loc, Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σ, ℓ) : LCode Loc K B) (R, ℓ)⌝ ∧
      (evLog Zs Ds ∗ leS R τ))

instance satV_affine : Affine (SatV (GF := GF) (Loc := Loc) σ τ) :=
  ⟨exists_elim fun _ => exists_elim fun _ => exists_elim fun _ => and_elim_r.trans
    ((sep_mono evLog_drop Affine.affine).trans emp_sep.1)⟩

theorem leS_satV : leS σ τ ⊢@{T} SatV σ τ :=
  exists3_intro' σ [] [] (and_intro (pure_intro fun ℓ => Laws.unf_refl (W := World) _ _ ((σ, ℓ) : LCode Loc K B))
    (emp_sep.2.trans (sep_mono_left evLog_nil)))

end SatV

theorem leF_ptr_leS {b : B} (hp : τ.pinOf = Option.none) : leF (σ, ℓ') (τ, ℓ') ⊢@{T} leS (.ptr b σ) (.ptr b τ) :=
  fact_mono fun _ h => leHf_ptr h.2 (.inl hp)

/-- The reference's witness below the reserved type, given `a ⊑ b`. -/
theorem leF_res_ref {a b : CAtom} {P U : Share CAtom K B} {L : Layout B} :
    incl a.atom b.atom ⊢@{T} leF (.life (.edit (.life .none a P) U) b (.none L), ℓ) (.life .none a (.life (.edit P U) b (.none L)), ℓ) :=
  stable_incl.trans <| hence_mono <| now_mono fun _ hab => ⟨rfl, res_ref_leHf fun v hv hb =>
    IslandsReal.dead_iff.2 (v.dead_down (hv.1 _ _ hab) (IslandsReal.dead_iff.1 hb))⟩

theorem leF_pin_l {x : Nat} {σ₁ τ₁ : Share CAtom K B} :
    leF (σ₁, ℓ) (τ₁, ℓ) ⊢@{T} leF (.pin x σ₁, ℓ) (τ₁, ℓ) :=
  fact_mono fun _ hl => ⟨hl.1, leHf_trans pin_leHf hl.2⟩

/-- `σ` has no gap now: nothing in it is missing or lent at a live atom. -/
def completeN (σ : Share CAtom K B) : T := now fun w => σ.complete (Worlds.dead w)

instance completeN_persistent : Persistent (completeN (GF := GF) (Loc := Loc) σ) := now_persistent
instance completeN_affine : Affine (completeN (GF := GF) (Loc := Loc) σ) := now_affine

/-- Completeness now passes down the order. -/
theorem completeN_le : leS σ τ ∗ completeN τ ⊢@{T} completeN σ :=
  (sep_mono_left fact_elim).trans <| now_sep_now.trans <| now_mono fun _ h => complete_of_leHf h.1 h.2

theorem completeN_tuple_head {σs : List (Share CAtom K B)} : completeN (.tuple (σ :: σs)) ⊢@{T} completeN σ :=
  now_mono fun _ h => Share.complete_tuple.1 h σ List.mem_cons_self

theorem completeN_tuple_tail {σs : List (Share CAtom K B)} : completeN (.tuple (σ :: σs)) ⊢@{T} completeN (.tuple σs) :=
  now_mono fun _ h => Share.complete_tuple.2 fun τ hτ => Share.complete_tuple.1 h τ (List.mem_cons_of_mem _ hτ)

theorem completeN_alts_head {b : B} {n : Nat} {σs : List (Share CAtom K B)} {alts : List (Nat × List (Share CAtom K B))} :
    completeN (.variant b ((n, σs) :: alts)) ⊢@{T} completeN (.tuple σs) :=
  now_mono fun _ h => Share.complete_tuple.2 fun τ hτ => Share.complete_variant.1 h _ List.mem_cons_self τ hτ

theorem completeN_pin {x : Nat} : completeN (.pin x σ) ⊢@{T} completeN σ := now_mono fun _ h => Share.complete_pin.1 h

theorem completeN_ex {ats : List CAtom} {b : B} {a : Nat × List (Share CAtom K B)}
    {alts : List (Nat × List (Share CAtom K B))} :
    completeN (.ex ats (.variant b (a :: alts))) ⊢@{T} completeN (.variant b (a :: alts)) :=
  now_mono fun _ h => Share.complete_ex_variant.1 h

theorem completeN_loan {a : CAtom} : completeN (.life .none a τ) ⊢@{T} Timed.dead a.atom ∧ completeN τ := by
  refine (now_mono (μ := fun w => a.atom ∈ w.dead ∧ τ.complete (Worlds.dead w)) fun w h => ?_).trans now_and.mp
  have := Share.complete_life_iff.1 h
  exact ⟨IslandsReal.dead_iff.1 this.1, this.2⟩

theorem completeN_none {L : Layout B} : completeN (.none L) ⊢@{T} ⌜False⌝ :=
  now_elim fun _ h => Share.not_complete_none h

theorem completeN_read_none {U : Share CAtom K B} {a : CAtom} {L : Layout B} :
    completeN (.life (.read U) a (.none L)) ⊢@{T} ⌜False⌝ :=
  now_elim fun w h => by
    cases hd : Worlds.dead w a
    · exact h (.live (fun _ _ e => by cases e) hd)
    · exact h (.dead hd .none)

theorem completeN_show {a : CAtom} : completeN (.life .show a τ) ⊢@{T} Timed.dead a.atom ∧ completeN τ := by
  refine (now_mono (μ := fun w => a.atom ∈ w.dead ∧ τ.complete (Worlds.dead w)) fun w h => ?_).trans now_and.mp
  have := Share.complete_life_iff.1 h
  exact ⟨IslandsReal.dead_iff.1 this.1, this.2⟩

theorem completeN_edit_alive {C P : Share CAtom K B} {a : CAtom} :
    completeN (.life (.edit C P) a σ) ∗ alive a.atom ⊢@{T} fullN σ :=
  now_sep_now.trans <| now_mono fun _ ⟨h, ha⟩ => by
    rcases Share.complete_life_iff.1 h with ⟨h', -⟩ | ⟨-, h'⟩
    · exact absurd h' (by simp [alive_iff.1 ha])
    · exact h'

theorem full_vacant : fullN σ ∗ vacantN σ ⊢@{T} False :=
  now_sep_now.trans <| (now_elim (φ := False) fun _ ⟨h₁, h₂⟩ => by simp_all).trans (pure_elim' False.elim)

theorem completeN_edit_none {C P : Share CAtom K B} {a : CAtom} {L : Layout B} :
    completeN (.life (.edit C P) a (.none L)) ⊢@{T} ⌜False⌝ :=
  now_elim fun _ h => by
    rcases Share.complete_life_iff.1 h with ⟨-, h'⟩ | ⟨-, h'⟩
    · exact Share.not_complete_none h'
    · cases h'

/-- Somebody is at `τ` now: its head is not `none`. -/
def solidN (τ : Share CAtom K B) : T := now fun w => τ.silent (Worlds.dead w) = false

instance solidN_persistent : Persistent (solidN (GF := GF) (Loc := Loc) τ) := now_persistent
instance solidN_affine : Affine (solidN (GF := GF) (Loc := Loc) τ) := now_affine

/-- Below a box whose pointee is solid, a head-normal share is a box with a pointee below, or made as
    nobody. -/
theorem leF_ptr_whnf {b : B} :
    solidN τ ∗ leF (σ, ℓ) (.ptr b τ, ℓ) ∗ whnfN σ ⊢@{T}
      ⌜σ.Void⌝ ∨ ∃ σ', ⌜σ = .ptr b σ'⌝ ∧ ∀ ℓ', leF (σ', ℓ') (τ, ℓ') := by
  have key : ∀ w : World, (τ.silent (Worlds.dead w) = false ∧ (Codes.le w ((σ, ℓ) : LCode Loc K B) (.ptr b τ, ℓ) ∧
      σ.Whnf (Worlds.dead w))) → _ := fun w h => whnf_leHf_ptr (W := World) (w := w) h.2.1.2 h.1 h.2.2
  refine (sep_mono_right ((sep_mono_left fact_elim).trans now_sep_now)).trans now_sep_now |>.trans ?_
  refine pure_elim (σ.Void ∨ ∃ σ', σ = .ptr b σ')
    (now_elim fun w h => (key w h).imp id fun ⟨σ', e, _⟩ => ⟨σ', e⟩) fun hc => ?_
  iintro #HN
  rcases hc with hv | ⟨σ', rfl⟩
  · ileft; ipureintro; exact hv
  iright; iexists σ'
  isplit
  · ipureintro; rfl
  iintro %ℓ'
  iapply ((now_mono (μ := fun w => Codes.le w ((σ', ℓ') : LCode Loc K B) (τ, ℓ')) fun w h =>
      ⟨rfl, match key w h with
        | .inl hv => absurd hv (by simp [Share.Void])
        | .inr ⟨_, e, _, r⟩ => by cases e; exact r⟩).trans
    (fact_of_stable fun _ _ hv h => Laws.le_mono hv h) : _ ⊢@{T} leF (σ', ℓ') (τ, ℓ'))
  iexact HN

/-- Below a box, a head-normal share is a box with a pointee below, or made as nobody: no premise on the pointee. -/
theorem leF_ptr_whnf_box {b : B} (hk : Leaf.isRef (K := K) b = false) :
    leF (σ, ℓ) (.ptr b τ, ℓ) ∗ whnfN σ ⊢@{T}
      ⌜σ.Void⌝ ∨ ∃ σ', ⌜σ = .ptr b σ'⌝ ∧ ∀ ℓ', leF (σ', ℓ') (τ, ℓ') := by
  have key : ∀ w : World, (Codes.le w ((σ, ℓ) : LCode Loc K B) (.ptr b τ, ℓ) ∧ σ.Whnf (Worlds.dead w)) → _ :=
    fun w h => whnf_leHf_ptr_box (W := World) (w := w) hk h.1.2 h.2
  refine ((sep_mono_left fact_elim).trans now_sep_now) |>.trans ?_
  refine pure_elim (σ.Void ∨ ∃ σ', σ = .ptr b σ')
    (now_elim fun w h => (key w h).imp id fun ⟨σ', e, _⟩ => ⟨σ', e⟩) fun hc => ?_
  iintro #HN
  rcases hc with hv | ⟨σ', rfl⟩
  · ileft; ipureintro; exact hv
  iright; iexists σ'
  isplit
  · ipureintro; rfl
  iintro %ℓ'
  iapply ((now_mono (μ := fun w => Codes.le w ((σ', ℓ') : LCode Loc K B) (τ, ℓ')) fun w h =>
      ⟨rfl, match key w h with
        | .inl hv => absurd hv (by simp [Share.Void])
        | .inr ⟨_, e, _, r⟩ => by cases e; exact r⟩).trans
    (fact_of_stable fun _ _ hv h => Laws.le_mono hv h) : _ ⊢@{T} leF (σ', ℓ') (τ, ℓ'))
  iexact HN

/-! ## `ExIn` and `SettlesLiveH` bridges -/

/-- Any `DueK`-reachable existential atom of an unfolding comes from the source share or a dead logged entry. -/
theorem resF_exInK_sub {f : Bool} {L : Slot → LCode Loc K B → Prop} {D : Atom → Prop}
    {P : CAtom → Prop} {c : LCode Loc K B} {R : Share CAtom K B}
    (h : ResCore.ResF f L D c R)
    (hc : ¬ ExInK P c.1)
    (hL : ∀ t c', D t.atom → L t c' → ¬ ExInK P c'.1) :
    ¬ ExInK P R := by
  revert hc
  induction h with
  | keep => exact id
  | @tuple σs ρs ℓ hl _ ih =>
    intro hc hR
    cases hR with
    | tuple hm hρ =>
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
      exact ih i (by omega) hi (fun h => hc (.tuple (List.getElem_mem _) h)) hρ
  | @con σs ρs b n ℓ hl _ ih =>
    intro hc hR
    cases hR with
    | variant ha hm hρ =>
      rw [List.mem_singleton] at ha; subst ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
      have hi' : i < σs.length := by simpa [hl] using hi
      exact ih i hi' hi (fun h => hc (.variant (List.mem_singleton_self _) (List.getElem_mem hi') h)) hρ
  | ptr _ _ ih =>
    intro hc hR
    cases hR with
    | ptr h1 => cases h1 with | pin h2 => exact ih (fun h => hc (.ptr (.pin h))) h2
  | pin _ ih =>
    intro hc hR
    cases hR with
    | pin h1 => exact ih (fun h => hc (.pin h)) h1
  | @ex ats σs ρs b n ℓ hl _ ih =>
    intro hc hR
    cases hR with
    | here hex => exact hc (.here hex)
    | ex h1 =>
      cases h1 with
      | variant ha hm hρ =>
        rw [List.mem_singleton] at ha; subst ha
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
        have hi' : i < σs.length := by simpa [hl] using hi
        exact ih i hi' hi (fun h => hc (.ex (.variant (List.mem_singleton_self _) (List.getElem_mem hi') h))) hρ
  | edit _ ih =>
    intro hc hR
    cases hR with
    | cont _ h1 => exact hc (.cont (by simp) h1)
    | content h1 => exact ih (fun h => hc (.content h)) h1
  | editD _ _ _ ihC ihσ =>
    intro hc hR
    cases hR with
    | cont _ h1 => exact ihσ (fun h => hc (.cont (by simp) h)) h1
    | content h1 => exact ihC (fun h => hc (.content h)) h1
  | claim hd hlt _ _ _ _ ih =>
    intro _
    exact ih (hL _ _ hd hlt)
  | lend _ ih =>
    intro hc hR
    cases hR with
    | cont hπ h1 => exact ih (fun h => hc (.cont hπ h)) h1
  | rd _ _ _ =>
    intro _ hR
    cases hR with
    | cont _ h1 => cases h1

/-- `σ` settles its live-existential dues now. -/
def settlesLiveN (σ : Share CAtom K B) : T := now fun w => σ.SettlesLiveH w

/-- `c` settles its live-existential dues once `A` is dead. -/
def settledLiveAfter (A : Finset Atom) (c : LCode Loc K B) : T :=
  now fun w => c.1.SettlesLiveH (killT A w)

/-- No `DueK`-reachable existential atom of `σ` is dead once `A` is dead. -/
def exAliveAfter (A : Finset Atom) (σ : Share CAtom K B) : T :=
  now fun w => ¬ ExInK (fun a => Worlds.dead (killT A w) a = true) σ

instance settlesLiveN_persistent : Persistent (settlesLiveN (GF := GF) (Loc := Loc) σ) := now_persistent
instance settlesLiveN_affine : Affine (settlesLiveN (GF := GF) (Loc := Loc) σ) := now_affine
instance settledLiveAfter_persistent {A : Finset Atom} {c : LCode Loc K B} :
    Persistent (settledLiveAfter (GF := GF) A c) := now_persistent
instance settledLiveAfter_affine {A : Finset Atom} {c : LCode Loc K B} :
    Affine (settledLiveAfter (GF := GF) A c) := now_affine
instance exAliveAfter_persistent {A : Finset Atom} : Persistent (exAliveAfter (GF := GF) (Loc := Loc) A σ) :=
  now_persistent
instance exAliveAfter_affine {A : Finset Atom} : Affine (exAliveAfter (GF := GF) (Loc := Loc) A σ) :=
  now_affine

theorem settledAfter_to_live (A : Finset Atom) {c : LCode Loc K B} :
    settledAfter (GF := GF) A c ⊢@{T} settledLiveAfter A c :=
  now_mono fun _ h => Share.SettlesH.settlesLiveH h

theorem settledLiveAfter_antitone (A : Finset Atom) {r q : LCode Loc K B} :
    leF (GF := GF) r q ∗ settledLiveAfter A q ⊢@{T} settledLiveAfter A r :=
  (sep_mono_left fact_elim).trans <| now_sep_now.trans <| now_mono fun w ⟨hle, hq⟩ =>
    Share.settleLive_antitoneH hle.2 (killT_infl A w) hq

theorem settledLiveAfter_on (A : Finset Atom) :
    settledLiveAfter (GF := GF) A (σ, ℓ) ∗ exAliveAfter A σ ⊢@{T} settledOnF A (σ, ℓ) :=
  now_sep_now.trans <| now_mono fun w ⟨hs, hnex⟩ => by
    classical
    exact Share.settlesOnKH_of_settlesLiveH
      (fun a h => IslandsReal.dead_iff.2 (of_decide_eq_true h).1) hnex hs

theorem settledOnF_of_settlesLiveN (A : Finset Atom) :
    settlesLiveN (GF := GF) (Loc := Loc) τ ∗ leF (σ, ℓ) (τ, ℓ) ∗
      now (fun w => ∀ a ∈ τ.atomsL, Worlds.dead w a = false → Worlds.dead (killT A w) a = false) ∗
      exAliveAfter A σ ⊢@{T} settledOnF A (σ, ℓ) := by
  refine (sep_mono_right (sep_mono_left fact_elim)).trans ?_
  refine (sep_mono_right (sep_mono_right now_sep_now)).trans ?_
  refine (sep_mono_right now_sep_now).trans (now_sep_now.trans (now_mono fun w ⟨hs, hle, hno, hnex⟩ => ?_))
  classical
  exact Share.leHf_settlesOn_of_max_absent hle.2 (killT_infl A w)
    (fun a h => IslandsReal.dead_iff.2 (of_decide_eq_true h).1) hno hs hnex

/-! ## Abstraction-safe helpers for `RawI.lean` (`openables_now`, `ExBindPred`, `readyOrSealedAt`) -/

theorem openables_now_list : ∀ {l : List Atom},
    ([∗list] a ∈ l, Timed.openable (ι := EndL Loc K B) (PROP := IProp GF) a) ⊢@{T}
      now (fun w => ∀ a ∈ l, a ∉ w.dead ∧ a ∉ w.hid)
  | [] => (BigSepL.bigSepL_nil (Φ := fun _ a => (Timed.openable a : T))).1.trans (now_intro fun _ _ h => nomatch h)
  | _ :: _ =>
    (BigSepL.bigSepL_cons (Φ := fun _ a => (Timed.openable a : T))).1.trans <|
      (sep_mono_right openables_now_list).trans <| now_sep_now.trans <| now_mono fun _ ⟨hx, hxs⟩ a ha =>
        (List.mem_cons.1 ha).elim (fun h => h ▸ hx) (hxs a)

theorem openables_now {A : Finset Atom} :
    ([∗list] a ∈ A.toList, Timed.openable (ι := EndL Loc K B) (PROP := IProp GF) a) ⊢@{T}
      now (fun w => ∀ a ∈ A, a ∉ w.dead ∧ a ∉ w.hid) :=
  openables_now_list.trans (now_mono fun _ h a ha => h a (Finset.mem_toList.2 ha))

section ExBindHelpers

variable [IslandsExTok GF]

/-- Per-end binding witness parameterized by minimum enclosing set `B_min`, atom membership predicate
    `P_atom`, and path-safety predicate `P_safe`, used to prove both `ExBindInterp` and `BindsSub`
    cleanly inside `RawI.lean`. -/
def exBindAtom (B_min : Finset Atom) (P_atom : Atom → Prop)
    (P_safe : (Atom → Prop) → EndL Loc K B → Prop) : EndL Loc K B → IProp GF
  | e@(.key s _ _ _) =>
      iprop(∃ B' : Finset Atom, ⌜B_min ⊆ B' ∧ (∀ b ∈ B', P_atom b) ∧ (∀ D, (∀ b ∈ B', ¬ D b) → P_safe D e)⌝ ∗
        IslandsExTok.SlotBind s B')
  | e@(.show s _) =>
      iprop(∃ B' : Finset Atom, ⌜B_min ⊆ B' ∧ (∀ b ∈ B', P_atom b) ∧ (∀ D, (∀ b ∈ B', ¬ D b) → P_safe D e)⌝ ∗
        IslandsExTok.SlotBind s B')
  | e@(.claim s _) =>
      iprop(∃ B' : Finset Atom, ⌜B_min ⊆ B' ∧ (∀ b ∈ B', P_atom b) ∧ (∀ D, (∀ b ∈ B', ¬ D b) → P_safe D e)⌝ ∗
        IslandsExTok.ClaimBind s B')
  | .busy _ => emp

/-- Abstraction-safe binding predicate on `tProp` for `rawI_at` and `rawI_half_at`. -/
def ExBindPred (B_min : Finset Atom) (P_atom : Atom → Prop)
    (P_safe : (Atom → Prop) → EndL Loc K B → Prop) (P : T) : Prop :=
  ∀ w f, P w f ⊢ ([∗list] e ∈ f.toList, exBindAtom (GF := GF) B_min P_atom P_safe e) ∗ True

private theorem bigSepL_exBind_mono {B₁ B₂ : Finset Atom} {P₁ P₂ : Atom → Prop}
    {S₁ S₂ : (Atom → Prop) → EndL Loc K B → Prop}
    (hB : B₂ ⊆ B₁) (hP : ∀ b, P₁ b → P₂ b)
    (hS : ∀ D e, (∀ b ∈ B₁, ¬ D b) → S₁ D e → S₂ D e) :
    ∀ (l : List (EndL Loc K B)),
      ([∗list] e ∈ l, exBindAtom (GF := GF) B₁ P₁ S₁ e) ⊢
        [∗list] e ∈ l, exBindAtom (GF := GF) B₂ P₂ S₂ e
  | [] => .rfl
  | e :: l =>
    (BigSepL.bigSepL_cons (Φ := fun _ x => exBindAtom (GF := GF) B₁ P₁ S₁ x)).1.trans <|
      (sep_mono (by
        cases e with
        | key _ _ _ _ =>
          exact exists_mono fun _ => sep_mono_left (pure_mono fun ⟨hsub, h1, h2⟩ =>
            ⟨hB.trans hsub, fun b hb => hP b (h1 b hb),
             fun D hD => hS D _ (fun b hb => hD b (hsub hb)) (h2 D hD)⟩)
        | «show» _ _ =>
          exact exists_mono fun _ => sep_mono_left (pure_mono fun ⟨hsub, h1, h2⟩ =>
            ⟨hB.trans hsub, fun b hb => hP b (h1 b hb),
             fun D hD => hS D _ (fun b hb => hD b (hsub hb)) (h2 D hD)⟩)
        | claim _ _ =>
          exact exists_mono fun _ => sep_mono_left (pure_mono fun ⟨hsub, h1, h2⟩ =>
            ⟨hB.trans hsub, fun b hb => hP b (h1 b hb),
             fun D hD => hS D _ (fun b hb => hD b (hsub hb)) (h2 D hD)⟩)
        | busy _ => exact .rfl) (bigSepL_exBind_mono hB hP hS l)).trans
      (BigSepL.bigSepL_cons (Φ := fun _ x => exBindAtom (GF := GF) B₂ P₂ S₂ x)).2

private theorem bigSepL_exBind_perm {B_min : Finset Atom} {P_atom : Atom → Prop}
    {P_safe : (Atom → Prop) → EndL Loc K B → Prop} {l₁ l₂ : List (EndL Loc K B)} (hp : l₁.Perm l₂) :
    ([∗list] e ∈ l₁, exBindAtom (GF := GF) B_min P_atom P_safe e) ⊢
      [∗list] e ∈ l₂, exBindAtom (GF := GF) B_min P_atom P_safe e := by
  induction hp with
  | nil => exact .rfl
  | cons _ _ ih =>
    exact (BigSepL.bigSepL_cons (Φ := fun _ x => exBindAtom (GF := GF) B_min P_atom P_safe x)).1.trans <|
      (sep_mono_right ih).trans
        (BigSepL.bigSepL_cons (Φ := fun _ x => exBindAtom (GF := GF) B_min P_atom P_safe x)).2
  | swap _ _ _ =>
    exact (BigSepL.bigSepL_cons (Φ := fun _ x => exBindAtom (GF := GF) B_min P_atom P_safe x)).1.trans <|
      (sep_mono_right (BigSepL.bigSepL_cons (Φ := fun _ x => exBindAtom (GF := GF) B_min P_atom P_safe x)).1).trans <|
      sep_left_comm.1.trans <|
      (sep_mono_right (BigSepL.bigSepL_cons (Φ := fun _ x => exBindAtom (GF := GF) B_min P_atom P_safe x)).2).trans
        (BigSepL.bigSepL_cons (Φ := fun _ x => exBindAtom (GF := GF) B_min P_atom P_safe x)).2
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem bigSepL_exBind_append {B_min : Finset Atom} {P_atom : Atom → Prop}
    {P_safe : (Atom → Prop) → EndL Loc K B → Prop} :
    ∀ (l₁ l₂ : List (EndL Loc K B)),
      ([∗list] e ∈ l₁, exBindAtom (GF := GF) B_min P_atom P_safe e) ∗
        ([∗list] e ∈ l₂, exBindAtom (GF := GF) B_min P_atom P_safe e) ⊢
        [∗list] e ∈ l₁ ++ l₂, exBindAtom (GF := GF) B_min P_atom P_safe e
  | [], _ => emp_sep.1
  | _ :: l₁, l₂ =>
    (sep_mono_left (BigSepL.bigSepL_cons (Φ := fun _ x => exBindAtom (GF := GF) B_min P_atom P_safe x)).1).trans <|
      sep_assoc.1.trans <|
      (sep_mono_right (bigSepL_exBind_append l₁ l₂)).trans
        (BigSepL.bigSepL_cons (Φ := fun _ x => exBindAtom (GF := GF) B_min P_atom P_safe x)).2

theorem ExBindPred.mono {B₁ B₂ : Finset Atom} {P₁ P₂ : Atom → Prop}
    {S₁ S₂ : (Atom → Prop) → EndL Loc K B → Prop}
    {Q : T} (hB : B₂ ⊆ B₁) (hP : ∀ b, P₁ b → P₂ b)
    (hS : ∀ D e, (∀ b ∈ B₁, ¬ D b) → S₁ D e → S₂ D e) (h : ExBindPred B₁ P₁ S₁ Q) :
    ExBindPred B₂ P₂ S₂ Q := fun w f =>
  (h w f).trans (sep_mono_left (bigSepL_exBind_mono hB hP hS f.toList))

theorem ExBindPred.congr {B_min : Finset Atom} {P_atom : Atom → Prop}
    {P_safe : (Atom → Prop) → EndL Loc K B → Prop}
    {Q₁ Q₂ : T} (h12 : Q₂ ⊢ Q₁) (h : ExBindPred B_min P_atom P_safe Q₁) :
    ExBindPred B_min P_atom P_safe Q₂ :=
  fun w f => (h12 w f).trans (h w f)

theorem ExBindPred.of_affine {B_min : Finset Atom} {P_atom : Atom → Prop}
    {P_safe : (Atom → Prop) → EndL Loc K B → Prop}
    {Q : T} [Affine Q] : ExBindPred B_min P_atom P_safe Q := fun w f => by
  have h0 : Q w f ⊢ iprop(⌜f = ∅⌝ ∧ emp) := Affine.affine (P := Q) w f
  refine h0.trans ?_
  iintro ⟨%hf, -⟩
  subst hf
  rw [Finset.toList_empty]
  isplitl []
  · iempintro
  · ipureintro; trivial

theorem ExBindPred.of_false {B_min : Finset Atom} {P_atom : Atom → Prop}
    {P_safe : (Atom → Prop) → EndL Loc K B → Prop} :
    ExBindPred (GF := GF) B_min P_atom P_safe iprop(False) := fun _ _ => false_elim

theorem ExBindPred.keyIn {P_atom : Atom → Prop} {P_safe : (Atom → Prop) → EndL Loc K B → Prop}
    {B₀ : Finset Atom} {s : Slot} {m : KMode} {c p : LCode Loc K B}
    (hB : ∀ b ∈ B₀, P_atom b) (hS : ∀ D, (∀ b ∈ B₀, ¬ D b) → P_safe D (keyEnd s m c p)) :
    ExBindPred B₀ P_atom P_safe (KeyIn (GF := GF) B₀ s m c p) := fun _ f => by
  show iprop(⌜f = {keyEnd s m c p}⌝ ∧ IslandsExTok.SlotBind s B₀) ⊢ _
  iintro ⟨%hf, Hsb⟩
  subst hf
  simp only [Finset.toList_singleton]
  isplitl [Hsb]
  · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => exBindAtom (GF := GF) B₀ P_atom P_safe e)).2
    cases m with
    | edit =>
      simp only [keyEnd, exBindAtom]
      iexists B₀; iframe Hsb; ipureintro; exact ⟨Finset.Subset.rfl, hB, hS⟩
    | «show» =>
      simp only [keyEnd, exBindAtom]
      iexists B₀; iframe Hsb; ipureintro; exact ⟨Finset.Subset.rfl, hB, hS⟩
  · ipureintro; trivial

theorem ExBindPred.keyOIn {P_atom : Atom → Prop} {P_safe : (Atom → Prop) → EndL Loc K B → Prop}
    {B₀ : Finset Atom} {s : Slot} {c p : LCode Loc K B}
    (hB : ∀ b ∈ B₀, P_atom b) (hS : ∀ D, (∀ b ∈ B₀, ¬ D b) → P_safe D (.key s .own c p)) :
    ExBindPred B₀ P_atom P_safe (KeyOIn (GF := GF) B₀ s c p) := fun _ f => by
  show iprop(⌜f = {.key s .own c p}⌝ ∧ IslandsExTok.SlotBind s B₀) ⊢ _
  iintro ⟨%hf, Hsb⟩
  subst hf
  simp only [Finset.toList_singleton]
  isplitl [Hsb]
  · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => exBindAtom (GF := GF) B₀ P_atom P_safe e)).2
    simp only [exBindAtom]
    iexists B₀; iframe Hsb; ipureintro; exact ⟨Finset.Subset.rfl, hB, hS⟩
  · ipureintro; trivial

theorem ExBindPred.claimIn {P_atom : Atom → Prop} {P_safe : (Atom → Prop) → EndL Loc K B → Prop}
    {B₀ : Finset Atom} {s : Slot} {p : LCode Loc K B}
    (hB : ∀ b ∈ B₀, P_atom b) (hS : ∀ D, (∀ b ∈ B₀, ¬ D b) → P_safe D (.claim s p)) :
    ExBindPred B₀ P_atom P_safe (ClaimIn (GF := GF) B₀ s p) := fun _ f => by
  show iprop(⌜f = {.claim s p}⌝ ∧ IslandsExTok.ClaimBind s B₀) ⊢ _
  iintro ⟨%hf, Hcb⟩
  subst hf
  simp only [Finset.toList_singleton]
  isplitl [Hcb]
  · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => exBindAtom (GF := GF) B₀ P_atom P_safe e)).2
    simp only [exBindAtom]
    iexists B₀; iframe Hcb; ipureintro; exact ⟨Finset.Subset.rfl, hB, hS⟩
  · ipureintro; trivial

theorem ExBindPred.sep {B_min : Finset Atom} {P_atom : Atom → Prop}
    {P_safe : (Atom → Prop) → EndL Loc K B → Prop}
    {Q₁ Q₂ : T} (h₁ : ExBindPred B_min P_atom P_safe Q₁) (h₂ : ExBindPred B_min P_atom P_safe Q₂) :
    ExBindPred B_min P_atom P_safe iprop(Q₁ ∗ Q₂) := fun w f =>
  Graded.sep_elim_at fun f₁ f₂ hf hd => by
    have hperm : (f₁.toList ++ f₂.toList).Perm f.toList := by
      rw [hf]
      refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).2 fun e => by
        simp [Finset.mem_union]
      exact List.nodup_append.2 ⟨Finset.nodup_toList _, Finset.nodup_toList _,
        fun e₁ he₁ e₂ he₂ heq =>
          Finset.disjoint_left.1 hd (Finset.mem_toList.1 he₁) (heq ▸ Finset.mem_toList.1 he₂)⟩
    refine (sep_mono (h₁ w f₁) (h₂ w f₂)).trans ?_
    iintro ⟨⟨H1, -⟩, ⟨H2, -⟩⟩
    isplitl [H1 H2]
    · iapply (bigSepL_exBind_perm hperm)
      iapply (bigSepL_exBind_append f₁.toList f₂.toList)
      iframe H1 H2
    · ipureintro; trivial

theorem ExBindPred.exists {α : Sort*} {B_min : Finset Atom} {P_atom : Atom → Prop}
    {P_safe : (Atom → Prop) → EndL Loc K B → Prop}
    {Φ : α → T} (h : ∀ x, ExBindPred B_min P_atom P_safe (Φ x)) :
    ExBindPred B_min P_atom P_safe iprop(∃ x, Φ x) := fun w f =>
  exists_at₂.1.trans (exists_elim fun x => h x w f)

theorem ExBindPred.or {B_min : Finset Atom} {P_atom : Atom → Prop}
    {P_safe : (Atom → Prop) → EndL Loc K B → Prop}
    {Q₁ Q₂ : T} (h₁ : ExBindPred B_min P_atom P_safe Q₁) (h₂ : ExBindPred B_min P_atom P_safe Q₂) :
    ExBindPred B_min P_atom P_safe iprop(Q₁ ∨ Q₂) := fun w f =>
  or_elim (h₁ w f) (h₂ w f)

theorem ExBindPred.pure_and {φ : Prop} {B_min : Finset Atom} {P_atom : Atom → Prop}
    {P_safe : (Atom → Prop) → EndL Loc K B → Prop}
    {Q : T} (h : φ → ExBindPred B_min P_atom P_safe Q) :
    ExBindPred B_min P_atom P_safe iprop(⌜φ⌝ ∧ Q) := fun w f =>
  pure_elim_left fun hφ => h hφ w f

theorem ExBindPred.toExBindInterp {interp : LCode Loc K B → T}
    (h : ∀ c, ExBindPred ∅ (fun b => Islands2.ExCodes.exIn (W := World) c b)
      (fun D e => Islands2.ExCodes.exSafe (W := World) D c e) (interp c)) :
    IslandsI.ExBindInterp interp := fun c w f =>
  (h c w f).trans (sep_mono_left (BigSepL.bigSepL_mono fun {_ e} _ => by
    cases e <;> first
      | exact exists_mono fun _ => sep_mono_left (pure_mono fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩)
      | exact .rfl))

theorem ExBindPred.toBindsSub {H B_min : Finset Atom} {P_atom : Atom → Prop}
    {P_safe : (Atom → Prop) → EndL Loc K B → Prop} {Q : T}
    (hH : ∀ b, P_atom b → b ∈ H) (h : ExBindPred B_min P_atom P_safe Q) :
    IslandsI.BindsSub H Q := fun w f => by
  refine (h w f).trans (sep_mono_left ?_)
  exact BigSepL.bigSepL_mono fun {_ e} _ => by
    cases e <;> first
      | exact exists_mono fun _ => sep_mono_left (pure_mono fun ⟨_, h1, _⟩ b hb => hH b (h1 b hb))
      | exact .rfl

/-! ### Abstraction-safe `readyOrSealedAt` helpers for `RawI.lean` -/
section ReadyOrSealedHelpers

variable [IslandsTok GF (LCode Loc K B)]

theorem readyOrSealedAt_affine {step : World → World}
    {Zs : List (Slot × LCode Loc K B × Finset (EndL Loc K B))} {S : Finset Atom}
    {P : T} [Affine P] : P ⊢@{T} readyOrSealedAt step Zs S P := fun w f => by
  refine and_intro .rfl ?_
  have h0 : P w f ⊢ iprop(⌜f = ∅⌝ ∧ emp) := Affine.affine (P := P) w f
  refine h0.trans ?_
  iintro ⟨%hf, -⟩
  subst hf
  simp only [Finset.toList_empty]
  isplitl []
  · iempintro
  · ipureintro; trivial

theorem readyOrSealedAt_false {step : World → World}
    {Zs : List (Slot × LCode Loc K B × Finset (EndL Loc K B))} {S : Finset Atom} :
    (iprop(False) : T) ⊢ readyOrSealedAt step Zs S iprop(False) := fun _ _ => false_elim

theorem readyOrSealedAt_or {step : World → World}
    {Zs : List (Slot × LCode Loc K B × Finset (EndL Loc K B))} {S : Finset Atom}
    {P Q : T} :
    iprop(readyOrSealedAt step Zs S P ∨ readyOrSealedAt step Zs S Q) ⊢@{T}
      readyOrSealedAt step Zs S iprop(P ∨ Q) := fun _ _ =>
  or_elim (and_intro (and_elim_l.trans or_intro_l) and_elim_r)
    (and_intro (and_elim_l.trans or_intro_r) and_elim_r)

theorem readyOrSealedAt_pure_and {φ : Prop} {step : World → World}
    {Zs : List (Slot × LCode Loc K B × Finset (EndL Loc K B))} {S : Finset Atom}
    {P : T} :
    iprop(⌜φ⌝ ∧ readyOrSealedAt step Zs S P) ⊢@{T} readyOrSealedAt step Zs S iprop(⌜φ⌝ ∧ P) := fun _ _ =>
  pure_elim_left fun hφ => and_intro (and_intro (pure_intro hφ) and_elim_l) and_elim_r

theorem readyOrSealedAt_congr {step : World → World}
    {Zs : List (Slot × LCode Loc K B × Finset (EndL Loc K B))} {S : Finset Atom}
    {P Q : T} (h : P ⊢ Q) :
    readyOrSealedAt step Zs S P ⊢@{T} readyOrSealedAt step Zs S Q := fun w f =>
  and_intro (and_elim_l.trans (h w f)) and_elim_r

theorem tick_sep_eq {F : World → World} {P Q : T} :
    tick F iprop(P ∗ Q) = iprop(tick F P ∗ tick F Q) := rfl

theorem tick_and_eq {F : World → World} {P Q : T} :
    tick F iprop(P ∧ Q) = iprop(tick F P ∧ tick F Q) := rfl

theorem tick_or_eq {F : World → World} {P Q : T} :
    tick F iprop(P ∨ Q) = iprop(tick F P ∨ tick F Q) := rfl

theorem tick_pure_eq {F : World → World} {φ : Prop} :
    tick F (iprop(⌜φ⌝) : T) = iprop(⌜φ⌝) := rfl

theorem tick_emp_eq {F : World → World} :
    tick F (emp : T) = emp := rfl

theorem tick_liftI_eq {F : World → World} {R : IProp GF} :
    tick F (liftI R : T) = liftI R := rfl

theorem tick_exists_eq {α : Sort*} {F : World → World} {Φ : α → T} :
    tick F iprop(∃ x, Φ x) = iprop(∃ x, tick F (Φ x)) :=
  BI.equiv_iff.2 ⟨fun w f => (exists_at₂ (w := F w) (f := f)).1.trans (exists_at₂ (Φ := fun x => tick F (Φ x)) (w := w) (f := f)).2,
    fun w f => (exists_at₂ (Φ := fun x => tick F (Φ x)) (w := w) (f := f)).1.trans (exists_at₂ (w := F w) (f := f)).2⟩

theorem tick_now_eq {F : World → World} {ν : World → Prop} :
    tick F (now ν : T) = now (fun w => ν (F w)) := rfl

instance tick_affine {F : World → World} {P : T} [Affine P] : Affine (tick F P) :=
  ⟨fun w => Affine.affine (P := P) (F w)⟩

/-- `c` unfolds through `(Zs, dead (step w))` to a share `R` such that at `∅` and every `{a}` (`a ∈ S`),
    either some enclosing atom in `B₀` dies at `killT K (step w)` or `R.SettlesLiveH (killT K (step w))`. -/
def settledOrSealedAt (step : World → World)
    (Zs : List (Slot × LCode Loc K B × Finset (EndL Loc K B))) (S B₀ : Finset Atom)
    (c : LCode Loc K B) : T :=
  now fun w => ∃ R, ResCore.Res (finOf Zs) (Islands.IWorld.dead (step w)) c R ∧
    ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) →
      (∃ b ∈ B₀, Islands.IWorld.dead (killT K (step w)) b) ∨ R.SettlesLiveH (killT K (step w))

instance settledOrSealedAt_persistent {step : World → World}
    {Zs : List (Slot × LCode Loc K B × Finset (EndL Loc K B))} {S B₀ : Finset Atom}
    {c : LCode Loc K B} : Persistent (settledOrSealedAt (GF := GF) step Zs S B₀ c) := now_persistent

instance settledOrSealedAt_affine {step : World → World}
    {Zs : List (Slot × LCode Loc K B × Finset (EndL Loc K B))} {S B₀ : Finset Atom}
    {c : LCode Loc K B} : Affine (settledOrSealedAt (GF := GF) step Zs S B₀ c) := now_affine

theorem settledOrSealedAt_tuple {step : World → World}
    {Zs : List (Slot × LCode Loc K B × Finset (EndL Loc K B))} {S B₀ : Finset Atom}
    {σs : List (Share CAtom K B)} {ℓ : Loc} {i : Nat} (hi : i < σs.length) :
    settledOrSealedAt (GF := GF) step Zs S B₀ (.tuple σs, ℓ) ⊢@{T}
      settledOrSealedAt step Zs S B₀ (σs[i], LocGeom.field ℓ i) :=
  now_mono fun _ ⟨_, hR, hs⟩ => by
    obtain ⟨ρs, rfl, hl, hρ⟩ := ResCore.ResF.inv_tuple hR
    exact ⟨ρs[i]'(by omega), hρ i hi (by omega),
      fun K hK => (hs K hK).imp id fun h π k C' P' hD hEx =>
        h (.tup i :: π) k C' P' (.tuple (List.getElem?_eq_getElem (by omega)) hD) hEx⟩

theorem settledOrSealedAt_con {step : World → World}
    {Zs : List (Slot × LCode Loc K B × Finset (EndL Loc K B))} {S B₀ : Finset Atom}
    {b : B} {n : Nat} {σs : List (Share CAtom K B)} {ℓ : Loc} {i : Nat} (hi : i < σs.length) :
    settledOrSealedAt (GF := GF) step Zs S B₀ (.variant b [(n, σs)], ℓ) ⊢@{T}
      settledOrSealedAt step Zs S B₀ (σs[i], LocGeom.cfield ℓ n i) :=
  now_mono fun _ ⟨_, hR, hs⟩ => by
    obtain ⟨ρs, rfl, hl, hρ⟩ := ResCore.ResF.inv_con hR
    exact ⟨ρs[i]'(by omega), hρ i hi (by omega),
      fun K hK => (hs K hK).imp id fun h π k C' P' hD hEx =>
        h (.alt n i :: π) k C' P' (.variant (List.mem_singleton_self _) (List.getElem?_eq_getElem (by omega)) hD) hEx⟩

theorem settledOrSealedAt_ex {step : World → World}
    {Zs : List (Slot × LCode Loc K B × Finset (EndL Loc K B))} {S B₀ : Finset Atom}
    {xs : List CAtom} {b : B} {n : Nat} {σs : List (Share CAtom K B)} {ℓ : Loc} :
    settledOrSealedAt (GF := GF) step Zs S B₀ (.ex xs (.variant b [(n, σs)]), ℓ) ⊢@{T}
      settledOrSealedAt step Zs S (B₀ ∪ (xs.map (·.atom)).toFinset) (.variant b [(n, σs)], ℓ) :=
  now_mono fun w ⟨_, hR, hs⟩ => by
    obtain ⟨ρs, rfl, hl, hρ⟩ := ResCore.ResF.inv_exCon hR
    refine ⟨.variant b [(n, ρs)], .con hl hρ, fun K hK => ?_⟩
    rcases hs K hK with ⟨a, haB, hda⟩ | hset
    · exact .inl ⟨a, Finset.mem_union_left _ haB, hda⟩
    · by_cases hd : ∃ x ∈ xs, Islands.IWorld.dead (killT K (step w)) x.atom
      · obtain ⟨x, hx, hdx⟩ := hd
        exact .inl ⟨x.atom, Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)), hdx⟩
      · refine .inr ((Share.settlesLiveH_ex_iff fun x hx => ?_).1 hset)
        cases hdx : Worlds.dead (killT K (step w)) x
        · rfl
        · exact absurd ⟨x, hx, IslandsReal.dead_iff.1 hdx⟩ hd

theorem settledOrSealedAt_ptr {step : World → World}
    {Zs : List (Slot × LCode Loc K B × Finset (EndL Loc K B))} {S B₀ : Finset Atom}
    {b : B} {σ : Share CAtom K B} {ℓ ℓ' : Loc} (hpin : σ.pinOf = some (LocGeom.addr ℓ')) :
    settledOrSealedAt (GF := GF) step Zs S B₀ (.ptr b σ, ℓ) ⊢@{T}
      settledOrSealedAt step Zs S B₀ (σ, ℓ') :=
  now_mono fun _ ⟨_, hR, hs⟩ => by
    cases σ with
    | pin y σ₀ =>
      have hy : LocGeom.addr ℓ' = y := (Option.some.inj hpin).symm
      obtain ⟨ρ, rfl, h'⟩ := ResCore.ResF.inv_ptrAt hy hR
      exact ⟨.pin y ρ, .pin h', fun K hK => (hs K hK).imp id fun h π k C' P' hD hEx =>
        h (.ptr :: π) k C' P' (.ptr hD) hEx⟩
    | _ => simp [Share.pinOf] at hpin

theorem settledOrSealedAt_pin {step : World → World}
    {Zs : List (Slot × LCode Loc K B × Finset (EndL Loc K B))} {S B₀ : Finset Atom}
    {x : Nat} {σ : Share CAtom K B} {ℓ : Loc} :
    settledOrSealedAt (GF := GF) step Zs S B₀ (.pin x σ, ℓ) ⊢@{T}
      settledOrSealedAt step Zs S B₀ (σ, ℓ) :=
  now_mono fun _ ⟨_, hR, hs⟩ => by
    obtain ⟨ρ, rfl, h'⟩ := ResCore.ResF.inv_pin hR
    exact ⟨ρ, h', fun K hK => (hs K hK).imp id fun h π k C' P' hD hEx => h π k C' P' (.pin hD) hEx⟩

theorem settledOrSealedAt_owner_cont {step : World → World}
    {Zs : List (Slot × LCode Loc K B × Finset (EndL Loc K B))} {S B₀ : Finset Atom}
    {C P σ : Share CAtom K B} {s : Slot} {ℓ : Loc} :
    settledOrSealedAt (GF := GF) step Zs S B₀ (.life (.edit C P) s σ, ℓ) ⊢@{T}
      settledOrSealedAt step Zs S B₀ (σ, ℓ) :=
  now_mono fun _ ⟨_, hR, hs⟩ => by
    have hcont : ∀ {C' P' κ : Share CAtom K B} {a : CAtom} {v : World},
        (Share.life (.edit C' P') a κ).SettlesLiveH v → κ.SettlesLiveH v :=
      fun h π k C₀ P₀ hD hEx => h π k C₀ P₀ (.cont hD) hEx
    rcases ResCore.ResF.inv_edit hR with rfl | ⟨R_C, rfl, -⟩ | ⟨R_C, R_σ, rfl, -, -, hσ⟩
    · exact ⟨σ, .keep, fun K hK => (hs K hK).imp id hcont⟩
    · exact ⟨σ, .keep, fun K hK => (hs K hK).imp id hcont⟩
    · exact ⟨R_σ, hσ, fun K hK => (hs K hK).imp id hcont⟩

theorem settledOrSealedAt_keyIn_edit {step : World → World}
    {Zs : List (Slot × LCode Loc K B × Finset (EndL Loc K B))} {S B₀ : Finset Atom}
    {C P : Share CAtom K B} {s : Slot} {L : Layout B} {ℓ : Loc} {F : World → World} :
    settledOrSealedAt (GF := GF) step Zs S B₀ (.life (.edit C P) s (.none L), ℓ) ∗
      tick F (KeyIn B₀ s .edit (C, ℓ) (P, ℓ)) ⊢@{T}
      readyOrSealedAt step Zs S (tick F (KeyIn B₀ s .edit (C, ℓ) (P, ℓ))) := by
  refine (sep_mono_left (now_mono fun w ⟨_, hR, hs⟩ K hK => ?_)).trans readyOrSealedAt_keyIn
  rcases hs K hK with hseal | hset
  · exact .inr hseal
  · exact .inl (topXSafe_readyLiveX (fun _ hN => hN.1) (.key .edit (fun h => nomatch h)) hR hset)

theorem settledOrSealedAt_keyOIn {step : World → World}
    {Zs : List (Slot × LCode Loc K B × Finset (EndL Loc K B))} {S B₀ : Finset Atom}
    {C P σ : Share CAtom K B} {s : Slot} {ℓ : Loc} {F : World → World} (hnn : ∀ L, σ ≠ .none L) :
    settledOrSealedAt (GF := GF) step Zs S B₀ (.life (.edit C P) s σ, ℓ) ∗
      tick F (KeyOIn B₀ s (C, ℓ) (P, ℓ)) ⊢@{T}
      readyOrSealedAt step Zs S (tick F (KeyOIn B₀ s (C, ℓ) (P, ℓ))) := by
  refine (sep_mono_left (now_mono fun w ⟨_, hR, hs⟩ K hK => ?_)).trans readyOrSealedAt_keyOIn
  rcases hs K hK with hseal | hset
  · exact .inr hseal
  · exact .inl (topXSafe_readyLiveX (fun _ hN => hN.1) (.key .own (fun _ => isNone_eq_false hnn)) hR hset)

theorem settledOrSealedAt_claimIn {step : World → World}
    {Zs : List (Slot × LCode Loc K B × Finset (EndL Loc K B))} {S B₀ : Finset Atom}
    {s : Slot} {P : Share CAtom K B} {ℓ : Loc} {F : World → World} :
    settledOrSealedAt (GF := GF) step Zs S B₀ (.life .none s P, ℓ) ∗
      tick F (ClaimIn B₀ s (P, ℓ)) ⊢@{T}
      readyOrSealedAt step Zs S (tick F (ClaimIn B₀ s (P, ℓ))) := by
  refine (sep_mono_left (now_mono fun w ⟨_, hR, hs⟩ K hK => ?_)).trans readyOrSealedAt_claimIn
  rcases hs K hK with hseal | hset
  · exact .inr hseal
  · exact .inl (topXSafe_readyLiveX (fun _ hN => hN.1) .claim hR hset)

theorem settledOrSealedAt_keyIn_show {step : World → World}
    {Zs : List (Slot × LCode Loc K B × Finset (EndL Loc K B))} {S B₀ : Finset Atom}
    {s : Slot} {R : Share CAtom K B} {p : LCode Loc K B} {ℓ : Loc} {F : World → World} :
    settledOrSealedAt (GF := GF) step Zs S B₀ (.life .show s R, ℓ) ∗
      tick F (KeyIn B₀ s .show (R, ℓ) p) ⊢@{T}
      readyOrSealedAt step Zs S (tick F (KeyIn B₀ s .show (R, ℓ) p)) := by
  refine (sep_mono_left (now_mono fun w ⟨_, hR, hs⟩ K hK => ?_)).trans readyOrSealedAt_keyIn
  rcases hs K hK with hseal | hset
  · exact .inr hseal
  · exact .inl (topXSafe_readyLiveX (fun _ hN => hN.1) .show hR hset)

end ReadyOrSealedHelpers

end ExBindHelpers

end BorrowCheck.BL.RawI
