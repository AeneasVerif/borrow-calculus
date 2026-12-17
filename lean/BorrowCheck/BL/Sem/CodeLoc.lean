module

public import BorrowCheck.BL.Sem.IslandsReal
public import BorrowCheck.BL.Logic.Islands
public import BorrowCheck.BL.Logic.IslandsInert
public import BorrowCheck.BL.Spec.Congr
public import BorrowCheck.BL.Spec.InvertLe
public import BorrowCheck.BL.Sem.ResCoreLoc
public import BorrowCheck.BL.Logic.IslandsLog
public import BorrowCheck.BL.Logic.IslandsDerived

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
  (now_intro fun w => leHf_ptr pin_leHf (.inl hp)).trans (fact_of_stable fun _ _ hv h => leHf_mono h hv)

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
  stable_incl.trans <| hence_mono <| now_mono fun w hab => ⟨rfl, res_ref_leHf fun v hv hb =>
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

end BorrowCheck.BL.RawI
