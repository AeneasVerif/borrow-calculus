module

public import BorrowCheck.BL.Sem.MatchRefHandSLoc
public import BorrowCheck.BL.Sem.MatchOwnHandELoc

@[expose] public noncomputable section

/-! L4, located: the walk in hand at the real unfolding, shared by cases 3 and 4. The code in hand carries an
    unfolding `R` through a held log, read-below the bound; an opened content is put in deep normal form with its
    own `SatF` (`guardR_dnfS`, from `own_dnfS`); the walk returns a code of the same shape (`Reshape`) and an
    unfolding of it, through a held log, below `R` (`OutR`). -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI
open Islands2 (Codes)
open Worlds (dead dead_mono)

section Reshape

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B]

/-- The walk's change of the code in hand: contents of edit nodes replaced, the shape kept. -/
inductive Reshape : Share CAtom K B → Share CAtom K B → Prop
  | refl {σ : Share CAtom K B} : Reshape σ σ
  | pin {y : Nat} {σ σ' : Share CAtom K B} : Reshape σ σ' → Reshape (.pin y σ) (.pin y σ')
  | tup {σs : List (Share CAtom K B)} {i : Nat} {σ' : Share CAtom K B} (hi : i < σs.length) :
      Reshape σs[i] σ' → Reshape (.tuple σs) (.tuple (σs.set i σ'))
  | con {σs : List (Share CAtom K B)} {b : B} {n i : Nat} {σ' : Share CAtom K B} (hi : i < σs.length) :
      Reshape σs[i] σ' → Reshape (.variant b [(n, σs)]) (.variant b [(n, σs.set i σ')])
  | ptr {b : B} {y : Nat} {σ σ' : Share CAtom K B} : Reshape σ σ' → Reshape (.ptr b (.pin y σ)) (.ptr b (.pin y σ'))
  | edit {C C' P κ : Share CAtom K B} {a : CAtom} : Reshape (.life (.edit C P) a κ) (.life (.edit C' P) a κ)

theorem Reshape.not_none {σ σ' : Share CAtom K B} (h : Reshape σ σ') (hσ : ∀ L, σ ≠ .none L) :
    ∀ L, σ' ≠ .none L := by
  cases h with
  | refl => exact hσ
  | _ => intro L e; cases e

theorem Reshape.refPointee {σ σ' : Share CAtom K B} (h : Reshape σ σ') : σ'.RefPointee = σ.RefPointee := by
  induction h with
  | refl => rfl
  | pin _ ih => simpa [Share.RefPointee] using ih
  | @edit C C' P κ a => cases κ <;> rfl
  | _ => rfl

theorem Reshape.cellHead {σ σ' : Share CAtom K B} (h : Reshape σ σ') (hc : CellHead σ) : CellHead σ' := by
  induction h with
  | refl => exact hc
  | pin _ ih => cases hc with | pin hc => exact .pin (ih hc)
  | tup => exact .tuple _
  | con => exact .variant _ _ _
  | ptr => exact .ptr _ _
  | edit => cases hc with | edit hc => exact .edit hc

theorem Reshape.headL {σ σ' : Share CAtom K B} {ℓ : Loc} {e : Islands2.End (LCode Loc K B)} (h : Reshape σ σ')
    (hH : HeadL σ ℓ e) : HeadL σ' ℓ e := by
  induction h with
  | refl => exact hH
  | pin _ ih => cases hH with | pin hH => exact .pin (ih hH)
  | tup => cases hH
  | con => cases hH
  | ptr => cases hH
  | edit => cases hH with | owner hH => exact .owner hH

theorem Reshape.not_read {σ σ' : Share CAtom K B} (h : Reshape σ σ')
    (hσ : ∀ ρ a L, σ ≠ .life (.read ρ) a (.none L)) : ∀ ρ a L, σ' ≠ .life (.read ρ) a (.none L) := by
  cases h with
  | refl => exact hσ
  | _ => intro ρ a L e; cases e

theorem Reshape.celled {σ σ' : Share CAtom K B} {ℓ : Loc} (h : Reshape σ σ')
    (hc : celledL ((σ, ℓ) : LCode Loc K B)) : celledL ((σ', ℓ) : LCode Loc K B) := by
  have hc' : (∀ L, σ ≠ .none L) ∧ ∀ ρ a L, σ ≠ .life (.read ρ) a (.none L) := hc
  exact And.intro (h.not_none hc'.1) (h.not_read hc'.2)

end Reshape

section Pure

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] {w : World}

theorem leR_ptr_live {b t' : B} {y : Nat} {ρ τ : Share CAtom K B} (hτ : τ.hollow (dead w) = false)
    (h : w ⊩ .ptr b (.pin y ρ) ≤ʳ .ptr t' τ) : b = t' ∧ w ⊩ ρ ≤ʳ τ := by
  rcases leR_ptr_ptr h with hh | ⟨e, -, r | ⟨-, hh⟩⟩
  · simp [Share.hollow, hτ] at hh
  · exact ⟨e, pin_leR_iff.1 r⟩
  · rw [hτ] at hh; cases hh

/-- A live edit node's unfolding keeps the node and unfolds the content. -/
theorem res_edit_live {L : Slot → (Share CAtom K B × Loc) → Prop} {Ds : List Atom}
    (hD : ∀ a ∈ Ds, a ∈ w.dead) {C P κ R : Share CAtom K B} {e : CAtom} {ℓ : Loc} (he : dead w e = false)
    (h : Res L (· ∈ Ds) (.life (.edit C P) e κ, ℓ) R) :
    ∃ R_C, R = .life (.edit R_C P) e κ ∧ Res L (· ∈ Ds) (C, ℓ) R_C :=
  ResF.kinds_live (fun hd => by rw [dead_of_D (fun a h => hD a h) hd] at he; cases he) h

end Pure

section Walk

open BorrowCheck.BC FromBC

variable [Adts]
variable {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val Shape] [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK Shape)] [IslandsIdxTok0 GF (LCode Loc BCK Shape)] [IslandsExTok GF]
  [IslandsTokBind GF (LCode Loc BCK Shape)] [LeafI GF BCK]
  [IslandsG GF (LCode Loc BCK Shape) interpI]
  [IslandsO GF (LCode Loc BCK Shape) interpI] [IslandsEx GF (LCode Loc BCK Shape) interpI]
  [SeatReads GF (LCode Loc BCK Shape) Loc interpI]
  [IslandsIdxTok GF (LCode Loc BCK Shape) interpI] [IslandsIdx GF (LCode Loc BCK Shape) interpI]
  [IslandsFin GF (LCode Loc BCK Shape) interpI] [IslandsIdxW GF (LCode Loc BCK Shape) interpI]
  [IslandsIdxHead GF (LCode Loc BCK Shape) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

local notation "TP" => tProp GF (LCode Loc BCK Shape)

/-- The walk's new code `σ'` at `ℓ`: an unfolding of it through a held log is below `R`. -/
def OutR (w : World) (ℓ : Loc) (R σ' : Share CAtom BCK Shape) : TP :=
  iprop(∃ (R' : Share CAtom BCK Shape) (Zs : SLog Loc BCK Shape) (Ds : List Atom),
    ⌜Res (finOf Zs) (· ∈ Ds) (σ', ℓ) R' ∧ w ⊩ R' ≤ₕ R⌝ ∧ evLog (GF := GF) Zs Ds)

theorem outR_keep {w : World} {σ R : Share CAtom BCK Shape} {ℓ : Loc} {Zs : SLog Loc BCK Shape} {Ds : List Atom}
    (hR : Res (finOf Zs) (· ∈ Ds) (σ, ℓ) R) : evLog (GF := GF) Zs Ds ⊢@{TP} OutR (GF := GF) w ℓ R σ := by
  unfold OutR
  iintro Hl
  iexists R, Zs, Ds
  isplit
  · ipureintro; exact ⟨hR, leHf_refl _ _⟩
  · iexact Hl

theorem outR_le {w : World} {R₀ R σ' : Share CAtom BCK Shape} {ℓ : Loc} (h : w ⊩ R₀ ≤ₕ R) :
    OutR (GF := GF) w ℓ R₀ σ' ⊢@{TP} OutR (GF := GF) w ℓ R σ' := by
  unfold OutR
  iintro ⟨%R', %Zs, %Ds, %⟨hR, hle⟩, Hl⟩
  iexists R', Zs, Ds
  isplit
  · ipureintro; exact ⟨hR, leHf_trans hle h⟩
  · iexact Hl

theorem outR_pin {w : World} {y : Nat} {ρ σ' : Share CAtom BCK Shape} {ℓ : Loc} :
    OutR (GF := GF) w ℓ ρ σ' ⊢@{TP} OutR (GF := GF) w ℓ (.pin y ρ) (.pin y σ') := by
  unfold OutR
  iintro ⟨%R', %Zs, %Ds, %⟨hR, hle⟩, Hl⟩
  iexists .pin y R', Zs, Ds
  isplit
  · ipureintro; exact ⟨.pin hR, leHf_trans pin_leHf (leHf_trans hle leHf_pin)⟩
  · iexact Hl

theorem outR_edit {w : World} {R_C C₁ P κ : Share CAtom BCK Shape} {a : CAtom} {ℓ : Loc} :
    OutR (GF := GF) w ℓ R_C C₁ ⊢@{TP} OutR (GF := GF) w ℓ (.life (.edit R_C P) a κ) (.life (.edit C₁ P) a κ) := by
  unfold OutR
  iintro ⟨%R', %Zs, %Ds, %⟨hR, hle⟩, Hl⟩
  iexists .life (.edit R' P) a κ, Zs, Ds
  isplit
  · ipureintro
    exact ⟨.edit hR, leHf_edit_of hle (leHf_refl _ _) (leHf_refl _ _) (fun _ _ => id) id⟩
  · iexact Hl

theorem outR_ptr {w : World} {b : Shape} {y : Nat} {ρ σ' : Share CAtom BCK Shape} {ℓ ℓ' : Loc}
    (hy : LocGeom.addr ℓ' = y) :
    OutR (GF := GF) w ℓ' ρ σ' ⊢@{TP} OutR (GF := GF) w ℓ (.ptr b (.pin y ρ)) (.ptr b (.pin y σ')) := by
  unfold OutR
  iintro ⟨%R', %Zs, %Ds, %⟨hR, hle⟩, Hl⟩
  iexists .ptr b (.pin y R'), Zs, Ds
  isplit
  · ipureintro; exact ⟨.ptr hy hR, leHf_ptr (leHf_trans pin_leHf (leHf_trans hle leHf_pin)) (.inr rfl)⟩
  · iexact Hl

private theorem res_set {Zs Zs' : SLog Loc BCK Shape} {Ds Ds' : List Atom}
    {σs ρs : List (Share CAtom BCK Shape)} {i : Nat} {σ' R' : Share CAtom BCK Shape} {g : Nat → Loc}
    (hR : ∀ j (h₁ : j < σs.length) (h₂ : j < ρs.length), Res (finOf Zs) (· ∈ Ds) (σs[j], g j) ρs[j])
    (hR' : Res (finOf Zs') (· ∈ Ds') (σ', g i) R') :
    ∀ j (h₁ : j < (σs.set i σ').length) (h₂ : j < (ρs.set i R').length),
      Res (finOf (Zs ++ Zs')) (· ∈ Ds ++ Ds') ((σs.set i σ')[j], g j) (ρs.set i R')[j] := by
  intro j h₁ h₂
  simp only [List.getElem_set]
  split_ifs with h
  · subst h
    exact hR'.mono (fun t c h => by rw [finOf_app]; exact .inr h) (fun e h => List.mem_append_right _ h)
  · exact (hR j (by simpa using h₁) (by simpa using h₂)).mono (fun t c h => by rw [finOf_app]; exact .inl h)
      (fun e h => List.mem_append_left _ h)

theorem outR_tup {w : World} {σs ρs : List (Share CAtom BCK Shape)} {i : Nat} {ρ σ' : Share CAtom BCK Shape}
    {ℓ : Loc} {Zs : SLog Loc BCK Shape} {Ds : List Atom} (hl : ρs.length = σs.length) (hρ : ρs[i]? = some ρ)
    (hR : ∀ j (h₁ : j < σs.length) (h₂ : j < ρs.length), Res (finOf Zs) (· ∈ Ds) (σs[j], LocGeom.field ℓ j) ρs[j]) :
    evLog (GF := GF) Zs Ds ∗ OutR (GF := GF) w (LocGeom.field ℓ i) ρ σ' ⊢@{TP}
      OutR (GF := GF) w ℓ (.tuple ρs) (.tuple (σs.set i σ')) := by
  unfold OutR
  iintro ⟨Hl, %R', %Zs', %Ds', %⟨hR', hle⟩, Hl'⟩
  iexists .tuple (ρs.set i R'), Zs ++ Zs', Ds ++ Ds'
  isplit
  · ipureintro
    exact ⟨.tuple (by simp [hl]) (res_set (g := LocGeom.field ℓ) hR hR'),
      leHf_tuple (forall₂_set_self hρ hle)⟩
  · iapply (evLog_app (GF := GF) (C := LCode Loc BCK Shape)); isplitl [Hl]; iexact Hl; iexact Hl'

theorem outR_con {w : World} {σs ρs : List (Share CAtom BCK Shape)} {b : Shape} {k j : Nat}
    {ρ σ' : Share CAtom BCK Shape} {ℓ : Loc} {Zs : SLog Loc BCK Shape} {Ds : List Atom}
    (hl : ρs.length = σs.length) (hρ : ρs[j]? = some ρ)
    (hR : ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length),
      Res (finOf Zs) (· ∈ Ds) (σs[i], LocGeom.cfield ℓ k i) ρs[i]) :
    evLog (GF := GF) Zs Ds ∗ OutR (GF := GF) w (LocGeom.cfield ℓ k j) ρ σ' ⊢@{TP}
      OutR (GF := GF) w ℓ (.variant b [(k, ρs)]) (.variant b [(k, σs.set j σ')]) := by
  unfold OutR
  iintro ⟨Hl, %R', %Zs', %Ds', %⟨hR', hle⟩, Hl'⟩
  iexists .variant b [(k, ρs.set j R')], Zs ++ Zs', Ds ++ Ds'
  isplit
  · ipureintro
    exact ⟨.con (by simp [hl]) (res_set (g := LocGeom.cfield ℓ k) hR hR'),
      leHf_con (forall₂_set_self hρ hle)⟩
  · iapply (evLog_app (GF := GF) (C := LCode Loc BCK Shape)); isplitl [Hl]; iexact Hl; iexact Hl'

theorem satF_of_res {w : World} {C R : Share CAtom BCK Shape} {ℓ : Loc} {Zs : SLog Loc BCK Shape} {Ds : List Atom}
    (hR : Res (finOf Zs) (· ∈ Ds) (C, ℓ) R) :
    now (· = w) ∗ evLog (GF := GF) Zs Ds ⊢@{TP} SatF ((C, ℓ) : LCode Loc BCK Shape) (R, ℓ) := by
  unfold SatF
  iintro ⟨Hw, Hl⟩
  iexists (R, ℓ), Zs, Ds
  isplit
  · ipureintro; exact (⟨rfl, hR⟩ : ℓ = ℓ ∧ Res (finOf Zs) (· ∈ Ds) (C, ℓ) R)
  · isplitl [Hl]; iexact Hl
    iapply (leF_of_at (GF := GF) (Loc := Loc) (ℓ := ℓ) (leHf_refl _ _ : w ⊩ R ≤ₕ R)); iexact Hw

/-- A guarded content put in deep normal form, with its own `SatF` below any bound of the content. -/
theorem guardR_dnfS {l : ℚ} {C τ : Share CAtom BCK Shape} {ℓ : Loc} :
    SatF ((C, ℓ) : LCode Loc BCK Shape) (τ, ℓ) ∗ GuardR l C ℓ ⊢@{TP} upd (interp := interpI)
      iprop(∃ C₀, SatF ((C₀, ℓ) : LCode Loc BCK Shape) (τ, ℓ) ∗ dnfN C₀ ∗ GuardR l C₀ ℓ) := by
  unfold GuardR GuardC
  iintro ⟨Hs, %-, HS⟩
  imod (own_dnfS (GF := GF) (σ := C) (τ := τ) (ℓ := ℓ) (l := l)) $$ [Hs HS] with ⟨%σ, Hσ, #HD, HS⟩
  · isplitl [Hs]; iexact Hs; iexact HS
  ihave ⟨%hc, HS⟩ := rawI_seated_celled (GF := GF) (σ := σ) (ℓ := ℓ) (l := l) (ℓ' := ℓ) $$ HS
  imodintro
  iexists σ
  isplitl [Hσ]; iexact Hσ
  isplitl []; iexact HD
  isplit
  · ipureintro; exact ⟨hc, rfl⟩
  · iexact HS

theorem rawI_ptr_refPointeeG {b : Shape} {σ : Share CAtom BCK Shape} {ℓ : Loc} :
    rawI (.ptr b σ) ℓ ⊢@{TP} ⌜Leaf.isRef (K := BCK) b = true → σ.RefPointee = true⌝ := by
  rw [rawI_ptr]
  exact exists_elim fun _ => sep_elim_right.trans <| sep_elim_right.trans <| and_elim_l.trans <|
    pure_mono fun h => h.2

/-- A node made in hand is realised: one alternative, no `nom`, pinned pointers, read nodes over `none`, and a live
    owner's continuation is a live claim. -/
theorem rawI_nodeOk {w : World} {σ : Share CAtom BCK Shape} {ℓ : Loc} :
    now (· = w) ∗ rawI σ ℓ ⊢@{TP} ⌜NodeOk w σ⌝ := by
  match σ with
  | .variant b [] => rw [rawI, rawAltsI]; exact sep_elim_right.trans false_elim
  | .variant b [(n, σs)] => exact pure_intro ⟨n, σs, rfl⟩
  | .variant b (_ :: _ :: _) => rw [rawI, rawAltsI]; exact sep_elim_right.trans false_elim
  | .nom _ _ _ _ => rw [rawI]; exact sep_elim_right.trans false_elim
  | .ptr b τ =>
    rw [rawI_ptr]
    refine sep_elim_right.trans (exists_elim fun ℓ' => sep_elim_right.trans <| sep_elim_right.trans <|
      and_elim_l.trans <| pure_mono fun h => ?_)
    cases τ with
    | pin y X => exact ⟨y, X, rfl⟩
    | _ => cases h.1
  | .life (.read ρ) a κ =>
    cases κ with
    | none L => exact pure_intro ⟨L, rfl⟩
    | _ =>
      rw [rawI]
      · exact sep_elim_right.trans false_elim
      · intro L h; cases h
  | .life (.edit C P) e κ =>
    by_cases hκ : ∃ L, κ = .none L
    · obtain ⟨L, rfl⟩ := hκ; exact pure_intro fun _ => by simp [Share.hollow]
    · rw [rawI_owner (fun L h => hκ ⟨L, h⟩)]
      unfold ownerK
      iintro ⟨#Hw, -, -, (⟨#Hd, -⟩ | ⟨%t, %U, %lt, %ls, %⟨ht, -⟩, #Hi, -⟩)⟩
      · ihave %h := (dead_now_true (GF := GF) (Loc := Loc) (w := w) (a := e)) $$ [Hd Hw]
        · isplitl []; iexact Hd; iexact Hw
        ipureintro; intro h'; rw [h] at h'; cases h'
      · subst ht
        by_cases hdt : dead w t = true
        · have hdn : now (· = w) ⊢@{TP} Timed.dead t.atom :=
            now_mono fun w' (h : w' = w) => h ▸ World.dead_iff.1 hdt
          ihave #Hdt := hdn $$ Hw
          ihave #Hde := (Timed.incl_dead (a := e.atom) (b := t.atom) : _ ⊢@{TP} _) $$ [Hi Hdt]
          · isplitl []; iexact Hi; iexact Hdt
          ihave %h := (dead_now_true (GF := GF) (Loc := Loc) (w := w) (a := e)) $$ [Hde Hw]
          · isplitl []; iexact Hde; iexact Hw
          ipureintro; intro h'; rw [h] at h'; cases h'
        · ipureintro; intro _; simp [Share.hollow, hdt]
  | .val _ | .empty _ | .tuple _ | .none _ | .pin _ _ | .life .none _ _ | .life .show _ _ | .fn _ _ _ =>
    exact pure_intro trivial
  | .ex ats τ =>
    match τ with
    | .variant b [] => rw [rawI_ex_variant, rawAltsI_at]; exact sep_elim_right.trans (sep_elim_right.trans false_elim)
    | .variant b [(n, σs)] => exact pure_intro ⟨b, n, σs, rfl⟩
    | .variant b (_ :: _ :: _) => rw [rawI_ex_variant, rawAltsI_at]; exact sep_elim_right.trans (sep_elim_right.trans false_elim)
    | .val _ | .empty _ | .tuple _ | .ptr _ _ | .none _ | .life _ _ _ | .pin _ _ | .nom _ _ _ _ | .fn _ _ _
    | .ex _ _ => rw [rawI_ex_other (by intro _ _ e; cases e)]; exact sep_elim_right.trans false_elim

/-- The walk in hand at the real unfolding, with output `O`: from the code `c` with the unfolding `R` through the
    held log, to a code of the same shape with an unfolding below `R`. -/
abbrev WalkG (n : Nat) (w : World) (S : Mem.St GF) (Zs : SLog Loc BCK Shape) (Ds : List Atom)
    (R : Share CAtom BCK Shape) (c : Share CAtom BCK Shape × Loc) (O : Share CAtom BCK Shape × Loc → TP) : Prop :=
  (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗
      evLog (GF := GF) Zs Ds ∗ rawI c.1 c.2 ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      ∃ σ', ⌜Reshape c.1 σ'⌝ ∧ (OutR (GF := GF) w c.2 R σ' ∗ rawI σ' c.2 ∗ O (σ', c.2)))) ∧
  ∀ e : EndL Loc BCK Shape, HeadL c.1 c.2 e →
    (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗
        evLog (GF := GF) Zs Ds ∗ holdsE e (rawI c.1 c.2) ⊢
      upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
        ∃ σ', ⌜Reshape c.1 σ'⌝ ∧ (OutR (GF := GF) w c.2 R σ' ∗ holdsE e (rawI σ' c.2) ∗ O (σ', c.2))))

variable {n : Nat} {w : World} {S : Mem.St GF} {Zs : SLog Loc BCK Shape} {Ds : List Atom}

theorem walkG_of_B {R : Share CAtom BCK Shape} {c : Share CAtom BCK Shape × Loc}
    {O : Share CAtom BCK Shape × Loc → TP} (hR : Res (finOf Zs) (· ∈ Ds) c R)
    (h : (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗
        evLog (GF := GF) Zs Ds ∗ rawI c.1 c.2 ⊢
      upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
        rawI c.1 c.2 ∗ O c)) ∧
    ∀ e : EndL Loc BCK Shape, HeadL c.1 c.2 e →
      (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗
          evLog (GF := GF) Zs Ds ∗ holdsE e (rawI c.1 c.2) ⊢
        upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
          holdsE e (rawI c.1 c.2) ∗ O c))) :
    WalkG (Val := Val) n w S Zs Ds R c O := by
  obtain ⟨σ, ℓ⟩ := c
  have hk := outR_keep (GF := GF) (w := w) hR
  constructor
  · iintro ⟨HR, #Hw, HS, #Hl, HX⟩
    imod h.1 $$ [HR HS HX] with ⟨HR, HS, HX, HO⟩
    · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hl; iexact HX
    imodintro
    isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
    iexists σ
    isplit; ipureintro; exact .refl
    isplitl []; iapply hk; iexact Hl
    isplitl [HX]; iexact HX; iexact HO
  · intro e hH
    iintro ⟨HR, #Hw, HS, #Hl, HX⟩
    imod (h.2 e hH) $$ [HR HS HX] with ⟨HR, HS, HX, HO⟩
    · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hl; iexact HX
    imodintro
    isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
    iexists σ
    isplit; ipureintro; exact .refl
    isplitl []; iapply hk; iexact Hl
    isplitl [HX]; iexact HX; iexact HO

theorem walkG_mapO {R : Share CAtom BCK Shape} {c : Share CAtom BCK Shape × Loc}
    {O O' : Share CAtom BCK Shape × Loc → TP} (h : WalkG (Val := Val) n w S Zs Ds R c O)
    (hO : ∀ σ', O (σ', c.2) ⊢ O' (σ', c.2)) : WalkG (Val := Val) n w S Zs Ds R c O' := by
  refine ⟨h.1.trans (IslandsG.upd_mono ?_), fun e hH => (h.2 e hH).trans (IslandsG.upd_mono ?_)⟩ <;>
  · iintro ⟨HR, HS, %σ', %hσ', Ho, HX, HO⟩
    isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
    iexists σ'
    isplit; ipureintro; exact hσ'
    isplitl [Ho]; iexact Ho
    isplitl [HX]; iexact HX
    iapply (hO σ'); iexact HO

theorem walkG_bad {R σ : Share CAtom BCK Shape} {ℓ : Loc} {O : Share CAtom BCK Shape × Loc → TP}
    (hok : ¬ NodeOk w σ) : WalkG (Val := Val) n w S Zs Ds R (σ, ℓ) O := by
  refine ⟨?_, fun e _ => ?_⟩
  · iintro ⟨HR, #Hw, HS, -, HX⟩
    ihave %h := (rawI_nodeOk (GF := GF) (Val := Val) (w := w) (σ := σ) (ℓ := ℓ)) $$ [Hw HX]
    · isplitl []; iexact Hw; iexact HX
    exact absurd h hok
  · iintro ⟨HR, #Hw, HS, -, HE⟩
    ihave HX := (holdsE_elim (GF := GF) (C := LCode Loc BCK Shape) (e := e) (P := rawI σ ℓ)) $$ HE
    ihave %h := (rawI_nodeOk (GF := GF) (Val := Val) (w := w) (σ := σ) (ℓ := ℓ)) $$ [Hw HX]
    · isplitl []; iexact Hw; iexact HX
    exact absurd h hok

theorem walkG_of_nodeOk {R σ : Share CAtom BCK Shape} {ℓ : Loc} {O : Share CAtom BCK Shape × Loc → TP}
    (h : NodeOk w σ → WalkG (Val := Val) n w S Zs Ds R (σ, ℓ) O) : WalkG (Val := Val) n w S Zs Ds R (σ, ℓ) O := by
  by_cases hok : NodeOk w σ
  · exact h hok
  · exact walkG_bad hok

theorem walkG_pin {y : Nat} {σ ρ : Share CAtom BCK Shape} {ℓ : Loc} {O O' : Share CAtom BCK Shape × Loc → TP}
    (ih : WalkG (Val := Val) n w S Zs Ds ρ (σ, ℓ) O) (hO : ∀ σ', O (σ', ℓ) ⊢ O' (.pin y σ', ℓ)) :
    WalkG (Val := Val) n w S Zs Ds (.pin y ρ) (.pin y σ, ℓ) O' := by
  refine ⟨?_, fun e₀ hH => ?_⟩
  · iintro ⟨HR, #Hw, HS, #Hl, HX⟩
    ihave ⟨%hy, HX⟩ := (rawI_pin_out (GF := GF) (Loc := Loc) (y := y) (σ := σ) (ℓ := ℓ)) $$ HX
    imod ih.1 $$ [HR HS HX] with ⟨HR, HS, %σ', %hσ', Ho, HX, HO⟩
    · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hl; iexact HX
    imodintro
    isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
    iexists .pin y σ'
    isplit; ipureintro; exact .pin hσ'
    isplitl [Ho]; iapply (outR_pin (GF := GF) (w := w) (y := y) (ℓ := ℓ) (ρ := ρ) (σ' := σ')); iexact Ho
    isplitl [HX]
    · iapply (rawI_pin_in (GF := GF) (Loc := Loc)); isplit; ipureintro; exact hy; iexact HX
    · iapply (hO σ'); iexact HO
  · cases hH with | pin hH' =>
    iintro ⟨HR, #Hw, HS, #Hl, HE⟩
    ihave HE := (holdsE_mono (GF := GF) (C := LCode Loc BCK Shape) (e := e₀)
      (rawI_pin_out (GF := GF) (Loc := Loc) (y := y) (σ := σ) (ℓ := ℓ))) $$ HE
    ihave ⟨%hy, HE⟩ := (holdsE_pure (GF := GF) (e := e₀) (φ := Mem.addr GF ℓ = y) (P := rawI σ ℓ)) $$ HE
    imod (ih.2 e₀ hH') $$ [HR HS HE] with ⟨HR, HS, %σ', %hσ', Ho, HE, HO⟩
    · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hl; iexact HE
    imodintro
    isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
    iexists .pin y σ'
    isplit; ipureintro; exact .pin hσ'
    isplitl [Ho]; iapply (outR_pin (GF := GF) (w := w) (y := y) (ℓ := ℓ) (ρ := ρ) (σ' := σ')); iexact Ho
    isplitl [HE]
    · iapply (holdsE_mono (GF := GF) (C := LCode Loc BCK Shape) (e := e₀)
        ((and_intro (pure_intro hy) .rfl).trans (rawI_pin_in (GF := GF) (Loc := Loc))))
      iexact HE
    · iapply (hO σ'); iexact HO

theorem walkG_tup {σs ρs : List (Share CAtom BCK Shape)} {i : Nat} {ρ : Share CAtom BCK Shape} {ℓ : Loc}
    {O O' : Share CAtom BCK Shape × Loc → TP} (hi : i < σs.length) (hl : ρs.length = σs.length)
    (hρ : ρs[i]? = some ρ)
    (hR : ∀ j (h₁ : j < σs.length) (h₂ : j < ρs.length), Res (finOf Zs) (· ∈ Ds) (σs[j], LocGeom.field ℓ j) ρs[j])
    (ih : WalkG (Val := Val) n w S Zs Ds ρ (σs[i], LocGeom.field ℓ i) O)
    (hO : ∀ vs : List Val, vs.length = σs.length → Mem.reads S ℓ (Mem.tup GF vs) →
      ∀ σ', O (σ', LocGeom.field ℓ i) ⊢ O' (.tuple (σs.set i σ'), ℓ)) :
    WalkG (Val := Val) n w S Zs Ds (.tuple ρs) (.tuple σs, ℓ) O' := by
  refine ⟨?_, fun e₀ hH => by cases hH⟩
  iintro ⟨HR, #Hw, HS, #Hl, HX⟩
  ihave ⟨Hn, HX, HQ⟩ := (rawI_tuple_cellN (GF := GF) (Val := Val) (σs := σs) (ℓ := ℓ) hi) $$ HX
  ihave ⟨%hφ, HS, Hn⟩ := (obs_keep (K := BCK) (B := Shape) (obs_node (GF := GF) (Loc := Loc) (K := BCK)
    (B := Shape) (S := S) (ℓ := ℓ) (n := σs.length))) $$ [HS Hn]
  · isplitl [HS]; iexact HS; iexact Hn
  obtain ⟨vs, hvs, hrd⟩ := hφ
  imod ih.1 $$ [HR HS HX] with ⟨HR, HS, %σ', %hσ', Ho, HX, HO⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hl; iexact HX
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
  iexists .tuple (σs.set i σ')
  isplit; ipureintro; exact .tup hi hσ'
  isplitl [Ho]
  · iapply (outR_tup (GF := GF) (w := w) (i := i) (ρ := ρ) (σ' := σ') (ℓ := ℓ) hl hρ hR); isplitl []; iexact Hl; iexact Ho
  isplitl [HQ HX Hn]
  · ispecialize HQ $$ %σ' HX Hn; iexact HQ
  · iapply (hO vs hvs hrd σ'); iexact HO

theorem walkG_con {σs ρs : List (Share CAtom BCK Shape)} {b : Shape} {k j : Nat} {ρ : Share CAtom BCK Shape}
    {ℓ : Loc} {O O' : Share CAtom BCK Shape × Loc → TP} (hj : j < σs.length) (hl : ρs.length = σs.length)
    (hρ : ρs[j]? = some ρ)
    (hR : ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length),
      Res (finOf Zs) (· ∈ Ds) (σs[i], LocGeom.cfield ℓ k i) ρs[i])
    (ih : WalkG (Val := Val) n w S Zs Ds ρ (σs[j], LocGeom.cfield ℓ k j) O)
    (hO : ∀ (v : Val) (vs : List Val), vs.length = σs.length → Mem.IsCon (GF := GF) (Loc := Loc) v b k vs →
      Mem.reads S ℓ v → ∀ σ', O (σ', LocGeom.cfield ℓ k j) ⊢ O' (.variant b [(k, σs.set j σ')], ℓ)) :
    WalkG (Val := Val) n w S Zs Ds (.variant b [(k, ρs)]) (.variant b [(k, σs)], ℓ) O' := by
  refine ⟨?_, fun e₀ hH => by cases hH⟩
  iintro ⟨HR, #Hw, HS, #Hl, HX⟩
  ihave ⟨Hn, HX, HQ⟩ := (rawI_con_cellN (GF := GF) (Val := Val) (b := b) (σs := σs) (n := k) (ℓ := ℓ) hj) $$ HX
  ihave ⟨%hφ, HS, Hn⟩ := (obs_keep (K := BCK) (B := Shape) (obs_cnode (GF := GF) (Loc := Loc) (K := BCK)
    (B := Shape) (S := S) (ℓ := ℓ) (b := b) (n := k) (m := σs.length))) $$ [HS Hn]
  · isplitl [HS]; iexact HS; iexact Hn
  obtain ⟨v₀, vs, hvs, hc, hrd⟩ := hφ
  imod ih.1 $$ [HR HS HX] with ⟨HR, HS, %σ', %hσ', Ho, HX, HO⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hl; iexact HX
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
  iexists .variant b [(k, σs.set j σ')]
  isplit; ipureintro; exact .con hj hσ'
  isplitl [Ho]
  · iapply (outR_con (GF := GF) (w := w) (b := b) (k := k) (j := j) (ρ := ρ) (σ' := σ') (ℓ := ℓ) hl hρ hR); isplitl []; iexact Hl; iexact Ho
  isplitl [HQ HX Hn]
  · ispecialize HQ $$ %σ' HX Hn; iexact HQ
  · iapply (hO v₀ vs hvs hc hrd σ'); iexact HO

theorem walkG_ptr {b : Shape} {y : Nat} {σ ρ : Share CAtom BCK Shape} {ℓ : Loc}
    {O O' : Share CAtom BCK Shape × Loc → TP}
    (hρ : ∀ ℓ', LocGeom.addr ℓ' = y → Res (finOf Zs) (· ∈ Ds) (σ, ℓ') ρ)
    (ih : ∀ ℓ', LocGeom.addr ℓ' = y → (Leaf.isRef (K := BCK) b = true → σ.RefPointee = true) →
      WalkG (Val := Val) n w S Zs Ds ρ (σ, ℓ') O)
    (hO : ∀ ℓ', LocGeom.addr ℓ' = y → ∀ v₀ : Val, Mem.reads S ℓ v₀ → Mem.IsPtr (GF := GF) v₀ b ℓ' σ.layout →
      (∀ v', Mem.reads S ℓ' v' → Mem.Fits (GF := GF) (Loc := Loc) v' σ.layout) →
      ∀ σ', O (σ', ℓ') ⊢ O' (.ptr b (.pin y σ'), ℓ)) :
    WalkG (Val := Val) n w S Zs Ds (.ptr b (.pin y ρ)) (.ptr b (.pin y σ), ℓ) O' := by
  refine ⟨?_, fun e₀ hH => by cases hH⟩
  iintro ⟨HR, #Hw, HS, #Hl, HX⟩
  ihave ⟨%hrp, HX⟩ := (and_intro (rawI_ptr_refPointeeG (GF := GF) (Val := Val) (b := b) (σ := .pin y σ) (ℓ := ℓ))
    .rfl) $$ HX
  ihave ⟨%ℓ', %hy, HX⟩ := (rawI_ptr_loc (GF := GF) (b := b) (y := y) (σ := σ) (ℓ := ℓ)) $$ HX
  have ih' := (ih ℓ' hy (fun h => by simpa [Share.RefPointee] using hrp h)).1
  have hρ' := hρ ℓ' hy
  ihave ⟨Hp, HX, HQ⟩ := (rawI_ptr_cellN (GF := GF) (Val := Val) (b := b) (ℓ := ℓ) (ℓ' := ℓ') (σ₂ := σ) hy) $$ HX
  ihave ⟨%hφ, HS, Hp⟩ := (obs_keep (K := BCK) (B := Shape) (RawI.obs_ptrP (GF := GF) (Loc := Loc) (S := S) (ℓ := ℓ)
    (ℓ' := ℓ') (b := b) (L := σ.layout))) $$ [HS Hp]
  · isplitl [HS]; iexact HS; iexact Hp
  obtain ⟨v₀, hrd, hp, hf⟩ := hφ
  imod ih' $$ [HR HS HX] with ⟨HR, HS, %σ', %hσ', Ho, HX, HO⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hl; iexact HX
  have hlay : OutR (GF := GF) w ℓ' ρ σ' ⊢@{TP} ⌜σ'.layout = σ.layout⌝ := by
    unfold OutR
    iintro ⟨%R', %Zs', %Ds', %⟨hR', hle⟩, -⟩
    ipureintro
    exact (ResF.layout hR').trans ((layout_eq_of_leHf hle).trans (ResF.layout hρ').symm)
  ihave ⟨%hL, Ho⟩ := (and_intro hlay .rfl) $$ Ho
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
  iexists .ptr b (.pin y σ')
  isplit; ipureintro; exact .ptr hσ'
  isplitl [Ho]; iapply (outR_ptr (GF := GF) (w := w) (b := b) (ρ := ρ) (σ' := σ') (ℓ := ℓ) hy); iexact Ho
  isplitl [HQ HX Hp]
  · ispecialize HQ $$ %σ' %⟨hL, hσ'.refPointee⟩ HX Hp; iexact HQ
  · iapply (hO ℓ' hy v₀ hrd hp hf σ'); iexact HO

theorem guard_walkG {l : ℚ} {R C : Share CAtom BCK Shape} {ℓ : Loc} {O : Share CAtom BCK Shape × Loc → TP}
    (h : WalkG (Val := Val) n w S Zs Ds R (C, ℓ) O) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗
      evLog (GF := GF) Zs Ds ∗ GuardR l C ℓ ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      ∃ C', ⌜Reshape C C'⌝ ∧ (OutR (GF := GF) w ℓ R C' ∗ GuardR l C' ℓ ∗ O (C', ℓ))) := by
  unfold GuardR GuardC SeatedC
  iintro ⟨HR, #Hw, HS, #Hl, %hc, (⟨%hcell, HX⟩ | ⟨%e, %l', %p', %he, HE, HL⟩)⟩
  · have hcell' : ℓ = ℓ ∧ CellHead C := hcell
    imod h.1 $$ [HR HS HX] with ⟨HR, HS, %C', %hC, Ho, HX, HO⟩
    · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hl; iexact HX
    imodintro
    isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
    iexists C'
    isplit; ipureintro; exact hC
    isplitl [Ho]; iexact Ho
    isplitl [HX]
    · isplit; ipureintro; exact ⟨hC.celled hc.1, rfl⟩
      ileft; isplit; ipureintro; exact (⟨rfl, hC.cellHead hcell'.2⟩ : ℓ = ℓ ∧ CellHead C'); iexact HX
    · iexact HO
  · imod (h.2 e he.1) $$ [HR HS HE] with ⟨HR, HS, %C', %hC, Ho, HE, HO⟩
    · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hl; iexact HE
    imodintro
    isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
    iexists C'
    isplit; ipureintro; exact hC
    isplitl [Ho]; iexact Ho
    isplitl [HE HL]
    · isplit; ipureintro; exact ⟨hC.celled hc.1, rfl⟩
      iright; iexists e, l', p'; isplit; ipureintro; exact ⟨hC.headL he.1, he.2⟩
      isplitl [HE]; iexact HE; iexact HL
    · iexact HO

/-- An opened content: normalised with its own `SatF` below its unfolding, walked under its guard, the hole
    closed with the walked content. -/
theorem hole_walkG {l : ℚ} {C R_C : Share CAtom BCK Shape} {ℓ : Loc} {O : Share CAtom BCK Shape × Loc → TP}
    {Q : Share CAtom BCK Shape → TP} (hRC : Res (finOf Zs) (· ∈ Ds) (C, ℓ) R_C)
    (h : ∀ (C₀ R₀ : Share CAtom BCK Shape) (Zs₀ : SLog Loc BCK Shape) (Ds₀ : List Atom), (∀ a ∈ Ds₀, a ∈ w.dead) →
      Res (finOf Zs₀) (· ∈ Ds₀) (C₀, ℓ) R₀ → w ⊩ R₀ ≤ₕ R_C → C₀.dnf (dead w) = true →
      WalkG (Val := Val) n w S Zs₀ Ds₀ R₀ (C₀, ℓ) O) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗
      evLog (GF := GF) Zs Ds ∗ GuardR l C ℓ ∗
      HoleQ l ℓ iprop(∀ C', GuardR l C' ℓ -∗ upd (interp := interpI) (Q C')) ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      ∃ C₁, OutR (GF := GF) w ℓ R_C C₁ ∗ Q C₁ ∗ O (C₁, ℓ)) := by
  iintro ⟨HR, #Hw, HS, #Hl, HG, HQ⟩
  ihave HF := (satF_of_res (GF := GF) (w := w) hRC) $$ [Hw Hl]
  · isplitl []; iexact Hw; iexact Hl
  imod (guardR_dnfS (GF := GF) (l := l) (C := C) (τ := R_C) (ℓ := ℓ)) $$ [HF HG] with ⟨%C₀, HF, #HD, HG⟩
  · isplitl [HF]; iexact HF; iexact HG
  have hsr := satF_satFR (GF := GF) (σ := C₀) (τ := R_C) (ℓ := ℓ)
  unfold SatFR at hsr
  ihave ⟨%R₀, %Zs₀, %Ds₀, %hR₀, #Hl₀, #Hle⟩ := hsr $$ HF
  ihave %hD₀ := (hD_of (GF := GF) (w := w) (Zs := Zs₀) (Ds := Ds₀)) $$ [Hw Hl₀]
  · isplitl []; iexact Hw; iexact Hl₀
  ihave %hle := (leF_atw (GF := GF) (w := w) (c := ((R₀, ℓ) : LCode Loc BCK Shape)) (c' := (R_C, ℓ))) $$ [Hw Hle]
  · isplitl []; iexact Hw; iexact Hle
  ihave %hd := (dnfN_at (GF := GF) (Loc := Loc) (w := w) (σ := C₀)) $$ [Hw HD]
  · isplitl []; iexact Hw; iexact HD
  imod (guard_walkG (Val := Val) (l := l) (h C₀ R₀ Zs₀ Ds₀ hD₀ hR₀ hle.2 hd)) $$ [HR HS HG]
    with ⟨HR, HS, %C₁, -, Ho, HG, HO⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hl₀; iexact HG
  ihave HQ := (holeQ_elim (GF := GF) (l := l) (ℓ := ℓ) (φ := fun x => x = ℓ) (g := none)
    (W := iprop(∀ C', GuardR l C' ℓ -∗ upd (interp := interpI) (Q C'))) (Or.inl rfl)) $$ HQ
  ihave HQ := (quietBy_elim (GF := GF) (φ := fun x => x = ℓ) (g := none)
    (P := iprop(∀ C', GuardR l C' ℓ -∗ upd (interp := interpI) (Q C')))) $$ HQ
  ispecialize HQ $$ %C₁ HG
  imod HQ with HX
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
  iexists C₁
  isplitl [Ho]; iapply (outR_le (GF := GF) (w := w) (ℓ := ℓ) (σ' := C₁) hle.2); iexact Ho
  isplitl [HX]; iexact HX; iexact HO

/-- A live edit node in hand (a key over `none`, or an owner): its content opened, normalised and walked. -/
theorem walkG_edit [IslandsOpenTriv GF (LCode Loc BCK Shape) interpI]
    {C P κ R_C : Share CAtom BCK Shape} {a : CAtom} {ℓ : Loc}
    {O O' : Share CAtom BCK Shape × Loc → TP} (ha : dead w a = false) (hah : a.atom ∉ w.hid)
    (hRC : Res (finOf Zs) (· ∈ Ds) (C, ℓ) R_C)
    (h : ∀ (C₀ R₀ : Share CAtom BCK Shape) (Zs₀ : SLog Loc BCK Shape) (Ds₀ : List Atom), (∀ a ∈ Ds₀, a ∈ w.dead) →
      Res (finOf Zs₀) (· ∈ Ds₀) (C₀, ℓ) R₀ → w ⊩ R₀ ≤ₕ R_C → C₀.dnf (dead w) = true →
      WalkG (Val := Val) n w S Zs₀ Ds₀ R₀ (C₀, ℓ) O)
    (hO : ∀ C₁, O (C₁, ℓ) ⊢ O' (.life (.edit C₁ P) a κ, ℓ)) :
    WalkG (Val := Val) n w S Zs Ds (.life (.edit R_C P) a κ) (.life (.edit C P) a κ, ℓ) O' := by
  have hal : now (· = w) ⊢@{TP} openable a.atom := openable_at (GF := GF) (Loc := Loc) (K := BCK) (B := Shape)
    (fun h => by have := World.dead_iff.2 h; rw [ha] at this; cases this) hah
  refine ⟨?_, fun e hH => ?_⟩
  · iintro ⟨HR, #Hw, HS, #Hl, HX⟩
    ihave #Ha := hal $$ Hw
    imod (rawI_editQ (GF := GF) (a := a) (C := C) (P := P) (σ' := κ) (ℓ := ℓ)) $$ [HX] with ⟨%l, HG, HQ⟩
    · isplitl []; iexact Ha; iexact HX
    imod (hole_walkG (Val := Val) (l := l) (Q := fun C' => rawI (.life (.edit C' P) a κ) ℓ) hRC h)
      $$ [HR HS HG HQ] with ⟨HR, HS, %C₁, Ho, HX, HO⟩
    · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hl
      isplitl [HG]; iexact HG; iexact HQ
    imodintro
    isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
    iexists .life (.edit C₁ P) a κ
    isplit; ipureintro; exact .edit
    isplitl [Ho]; iapply (outR_edit (GF := GF) (w := w) (ℓ := ℓ) (R_C := R_C) (C₁ := C₁) (P := P) (a := a) (κ := κ)); iexact Ho
    isplitl [HX]; iexact HX
    iapply (hO C₁); iexact HO
  · have hek := hH.not_key
    cases hH with | owner hκH =>
    have hσ : ∀ L, κ ≠ .none L := by intro L h; subst h; cases hκH
    iintro ⟨HR, #Hw, HS, #Hl, HE⟩
    ihave #Ha := hal $$ Hw
    imod (ownerR_openQE (GF := GF) (C := C) (P := P) (a := a) (ℓ := ℓ) hσ hek) $$ [HE] with ⟨%l, HG, HQ⟩
    · isplitl []; iexact Ha; iexact HE
    imod (hole_walkG (Val := Val) (l := l) (Q := fun C' => holdsE e (rawI (.life (.edit C' P) a κ) ℓ)) hRC h)
      $$ [HR HS HG HQ] with ⟨HR, HS, %C₁, Ho, HX, HO⟩
    · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hl
      isplitl [HG]; iexact HG; iexact HQ
    imodintro
    isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
    iexists .life (.edit C₁ P) a κ
    isplit; ipureintro; exact .edit
    isplitl [Ho]; iapply (outR_edit (GF := GF) (w := w) (ℓ := ℓ) (R_C := R_C) (C₁ := C₁) (P := P) (a := a) (κ := κ)); iexact Ho
    isplitl [HX]; iexact HX
    iapply (hO C₁); iexact HO

theorem hand_walkONR {R : Share CAtom BCK Shape}
    {g : Option ℚ} {c : Share CAtom BCK Shape × Loc} {O : Share CAtom BCK Shape × Loc → TP}
    (h : WalkG (Val := Val) n w S Zs Ds R c O) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗
      evLog (GF := GF) Zs Ds ∗ rawO g c.1 c.2 ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      ∃ σ', ⌜Reshape c.1 σ'⌝ ∧ (OutR (GF := GF) w c.2 R σ' ∗ rawO g σ' c.2 ∗ O (σ', c.2))) := by
  cases g with
  | none => exact h.1
  | some l => obtain ⟨C, ℓ⟩ := c; exact guard_walkG (Val := Val) (l := l) h

end Walk

end BorrowCheck.BL.ResCore
