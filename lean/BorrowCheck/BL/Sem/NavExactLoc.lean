module

public import BorrowCheck.BL.Sem.DeadOwnCertLoc

@[expose] public noncomputable section

/-! L4, located: (NAV) along a LITERAL path from a root token (`SubL`): no unfolding is taken on the way, so the stored
    content of a dead owner met on the path is the path's content, and the registry's unfolding of it comes out
    (`root_deadOwn_resR`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI (LCode LeafI rawI interpI ownerK)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

/-- A literal path from `q` through the log, extended at its end; `d` collects the atoms of the live keys entered. -/
inductive SubL (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop) (q : Share CAtom K B × Loc) :
    Finset Atom → (Share CAtom K B × Loc) → Prop
  | here : SubL L D q ∅ q
  | fld {d : Finset Atom} {σs : List (Share CAtom K B)} {ℓ : Loc} {i : Nat} (h : i < σs.length) :
      SubL L D q d (.tuple σs, ℓ) → SubL L D q d (σs[i], LocGeom.field ℓ i)
  | pin {d : Finset Atom} {σ : Share CAtom K B} {y : Nat} {ℓ : Loc} :
      SubL L D q d (.pin y σ, ℓ) → SubL L D q d (σ, ℓ)
  | cfld {d : Finset Atom} {σs : List (Share CAtom K B)} {b : B} {m : Nat} {ℓ : Loc} {i : Nat} (h : i < σs.length) :
      SubL L D q d (.variant b [(m, σs)], ℓ) → SubL L D q d (σs[i], LocGeom.cfield ℓ m i)
  | deref {d : Finset Atom} {σ : Share CAtom K B} {b : B} {y : Nat} {ℓ ℓ' : Loc} : LocGeom.addr ℓ' = y →
      SubL L D q d (.ptr b (.pin y σ), ℓ) → SubL L D q d (σ, ℓ')
  | shw {d : Finset Atom} {s : Slot} {X : Share CAtom K B} {ℓ : Loc} :
      SubL L D q d (.life .show s X, ℓ) → SubL L D q d (X, ℓ)
  | content {d : Finset Atom} {C P κ : Share CAtom K B} {e : Slot} {ℓ : Loc} :
      SubL L D q d (.life (.edit C P) e κ, ℓ) → SubL L D q (insert e.atom d) (C, ℓ)
  | cont {d : Finset Atom} {C P κ : Share CAtom K B} {e : Slot} {ℓ : Loc} :
      SubL L D q d (.life (.edit C P) e κ, ℓ) → SubL L D q d (κ, ℓ)
  | claim {d : Finset Atom} {t : Slot} {P : Share CAtom K B} {ℓ : Loc} {c' : Share CAtom K B × Loc} :
      D t.atom → L t c' → SubL L D q d (.life .none t P, ℓ) → SubL L D q d c'

section Nav

variable [IslandsG GF (LCode Loc K B) interpI] [SeatReads GF (LCode Loc K B) Loc interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsFin GF (LCode Loc K B) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

local notation "Nv" => NavSt (GF := GF)

/-- (NAV) along a literal path. -/
theorem nav_subL [RdrSwitch GF Loc Val K B interpI] {n : Nat} {u : Finset Atom} {Zs : SLog Loc K B}
    {Ds : List Atom} {q : Share CAtom K B × Loc} {d : Finset Atom} {c : Share CAtom K B × Loc}
    (hp : SubL (finOf Zs) (· ∈ Ds) q d c) :
    aliveD u ∗ evLog (GF := GF) Zs Ds ∗ coversF (GF := GF) u d ∗ Nv n u q.1 q.2 ⊢
      upd (interp := interpI) (Nv n u c.1 c.2) := by
  induction hp with
  | here =>
    iintro ⟨-, -, -, HN⟩; imodintro; iexact HN
  | @fld d σs ℓ i hi _ ih =>
    iintro ⟨#Ha, #Hl, #Hc, HN⟩
    imod ih $$ [Ha Hl Hc HN] with HN
    · isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc; iexact HN
    ihave HN := (nav_lens (GF := GF) (n := n) (u := u) (lens_tuple (GF := GF) (ℓ := ℓ) hi)) $$ HN
    imodintro; iexact HN
  | @pin d σ y ℓ _ ih =>
    iintro ⟨#Ha, #Hl, #Hc, HN⟩
    imod ih $$ [Ha Hl Hc HN] with HN
    · isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc; iexact HN
    ihave HN := (nav_lens (GF := GF) (n := n) (u := u) (lens_pin (GF := GF) (σ := σ) (y := y) (ℓ := ℓ))) $$ HN
    imodintro; iexact HN
  | @cfld d σs b m ℓ i hi _ ih =>
    iintro ⟨#Ha, #Hl, #Hc, HN⟩
    imod ih $$ [Ha Hl Hc HN] with HN
    · isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc; iexact HN
    ihave HN := (nav_lens (GF := GF) (n := n) (u := u) (lens_con (GF := GF) (b := b) (m := m) (ℓ := ℓ) hi)) $$ HN
    imodintro; iexact HN
  | @deref d σ b y ℓ ℓ' hy _ ih =>
    iintro ⟨#Ha, #Hl, #Hc, HN⟩
    imod ih $$ [Ha Hl Hc HN] with HN
    · isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc; iexact HN
    ihave HN := (nav_lens (GF := GF) (n := n) (u := u) (lens_ptr (GF := GF) (σ := σ) (b := b) (ℓ := ℓ) hy)) $$ HN
    imodintro; iexact HN
  | @shw d s X ℓ _ ih =>
    iintro ⟨#Ha, #Hl, #Hc, HN⟩
    imod ih $$ [Ha Hl Hc HN] with HN
    · isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc; iexact HN
    iapply (nav_show (GF := GF) (n := n) (u := u) (s := s) (X := X) (ℓ := ℓ))
    isplitl []; iexact Ha; iexact HN
  | @content d C P κ e ℓ _ ih =>
    iintro ⟨#Ha, #Hl, #Hc, HN⟩
    have hc' : coversF u (insert e.atom d) ⊢@{T} coversF u d := coversF_sub (Finset.subset_insert _ _)
    ihave #Hc' := hc' $$ Hc
    imod ih $$ [Ha Hl Hc' HN] with HN
    · isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc'; iexact HN
    iapply (nav_key (GF := GF) (n := n) (u := u) (d₁ := d) (C := C) (P := P) (κ := κ) (e := e) (ℓ := ℓ))
    isplitl []; iexact Ha; isplitl []; iexact Hc; iexact HN
  | @cont d C P κ e ℓ _ ih =>
    iintro ⟨#Ha, #Hl, #Hc, HN⟩
    imod ih $$ [Ha Hl Hc HN] with HN
    · isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc; iexact HN
    ihave HN := (nav_lens (GF := GF) (n := n) (u := u)
      (lens_cont (GF := GF) (C := C) (P := P) (κ := κ) (e := e) (ℓ := ℓ))) $$ HN
    imodintro; iexact HN
  | @claim d t P ℓ c' hd hc _ ih =>
    iintro ⟨#Ha, #Hl, #Hc, HN⟩
    imod ih $$ [Ha Hl Hc HN] with HN
    · isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc; iexact HN
    iapply (nav_claim (GF := GF) (n := n) (u := u) (P := P) (ℓ := ℓ) hd hc)
    isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN

/-- The root token opens its island at the literal code. -/
theorem root_nav {n : Nat} {u : Finset Atom} {s : Slot} {X : Share CAtom K B} {ℓ : Loc}
    {f : Finset (Islands2.End (LCode Loc K B))} :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ aliveD u ∗ coversF (GF := GF) u {s.atom} ∗
      liftI (IslandsIdxTok.FzRoot (GF := GF) (interp := interpI) n s ((X, ℓ) : LCode Loc K B) f) ⊢
      upd (interp := interpI) (Nv n u X ℓ) := by
  have hz : (liftI (IslandsIdxTok.FzRoot (GF := GF) (interp := interpI) n s ((X, ℓ) : LCode Loc K B) f) : T) ⊢
      liftI (IslandsIdxTok.FzRN (GF := GF) (interp := interpI) n s {s.atom} ((X, ℓ) : LCode Loc K B) f) :=
    liftI_mono (IslandsIdx.root_cert (interp := interpI))
  iintro ⟨HR, #Ha, #Hc, #Hr⟩
  ihave #Hz := hz $$ Hr
  imod (IslandsIdx.isl_open (GF := GF) (interp := interpI) (n := n) (t := s) (u := u) (c := ((X, ℓ) : LCode Loc K B))
    (f := f)) $$ [HR Ha Hz Hc] with ⟨HS, HB⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; unfold FzN; iexists {s.atom}; isplitl []; iexact Hz; iexact Hc
  imodintro
  iapply (navSt_unfold (GF := GF) (n := n) (u := u) (σ := X) (ℓ := ℓ)).2
  iexists s, {s.atom}, ((X, ℓ) : LCode Loc K B), f, f
  isplit
  · ipureintro; exact subset_rfl
  isplitl []; iexact Hz; isplitl []; iexact Hc; isplitl [HS]; iexact HS; iexact HB

/-- DEAD-SELF at a dead owner met on a literal path from the root token: the registry's unfolding of the path's
    content. -/
theorem root_deadOwn_resR [RdrSwitch GF Loc Val K B interpI] [IslandsIdxDead GF (LCode Loc K B) interpI]
    {n : Nat} {u : Finset Atom} {s : Slot} {X : Share CAtom K B} {ℓ : Loc}
    {f : Finset (Islands2.End (LCode Loc K B))} {Zs : SLog Loc K B} {Ds : List Atom} {d₀ : Finset Atom}
    {C P κ : Share CAtom K B} {e : Slot} {ℓ' : Loc}
    (hp : SubL (finOf Zs) (· ∈ Ds) (X, ℓ) d₀ (.life (.edit C P) e κ, ℓ')) (hκ : ∀ L₀, κ ≠ .none L₀) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ aliveD u ∗ coversF (GF := GF) u (insert s.atom d₀) ∗
      dead e.atom ∗ liftI (IslandsIdxTok.FzRoot (GF := GF) (interp := interpI) n s ((X, ℓ) : LCode Loc K B) f) ∗
      evLog (GF := GF) Zs Ds ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
      ∃ (R : Share CAtom K B) (Zs₁ : SLog Loc K B) (Ds₁ : List Atom), ⌜Res (finOf Zs₁) (· ∈ Ds₁) (C, ℓ') R⌝ ∧
        (evLog (GF := GF) Zs₁ Ds₁ ∗ fact fun v => Islands.IWorld.dead v e.atom → v ⊩ R ≤ₕ P ∧ R.FundedH v)) := by
  have c1 : coversF u (insert s.atom d₀) ⊢@{T} coversF u {s.atom} := coversF_sub (by simp)
  have c2 : coversF u (insert s.atom d₀) ⊢@{T} coversF u d₀ := coversF_sub (Finset.subset_insert _ _)
  iintro ⟨HR, #Ha, #Hc, #Hd, #Hr, #Hl⟩
  ihave #Hc1 := c1 $$ Hc
  ihave #Hc2 := c2 $$ Hc
  imod (root_nav (GF := GF) (n := n) (u := u) (s := s) (X := X) (ℓ := ℓ) (f := f)) $$ [HR Ha Hc1 Hr] with HN
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; isplitl []; iexact Hc1; iexact Hr
  imod (nav_subL (GF := GF) (Val := Val) (n := n) (u := u) hp) $$ [Ha Hl Hc2 HN] with HN
  · isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc2; iexact HN
  ihave HN := (navSt_unfold (GF := GF) (n := n) (u := u) (σ := .life (.edit C P) e κ) (ℓ := ℓ')).1 $$ HN
  icases HN with ⟨%t₀, %d, %c, %f₁, %g, %hg, #Hf, #Hcv, HS, HW⟩
  have hm : stripAt g (rawI (GF := GF) (.life (.edit C P) e κ) ℓ') ⊢@{T}
      ⌜Islands2.End.key e .own ((C, ℓ') : LCode Loc K B) (P, ℓ') ∈ g⌝ := by
    rw [RawI.rawI_owner hκ]; exact strip_cell_tok_mem
  ihave ⟨%hm, HS⟩ := (pure_keep hm) $$ HS
  ispecialize HW $$ HS
  imod HW with HR
  ihave #HaD := (aliveD_covers (GF := GF) (C := LCode Loc K B) (u := u) (d := d)) $$ [Ha Hcv]
  · isplitl []; iexact Ha; iexact Hcv
  imod (deadKey_resR (GF := GF) (Val := Val) (n := n) (s := t₀) (d := d) (c := c) (f := f₁) (hg hm))
    $$ [HR Hd HaD Hf] with ⟨HR, %R, %Zs₁, %Ds₁, %hR, HL, HF⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hd; isplitl []; iexact HaD; iexact Hf
  imodintro
  isplitl [HR]; iexact HR
  iexists R, Zs₁, Ds₁
  isplit
  · ipureintro; exact hR
  · isplitl [HL]; iexact HL; iexact HF

end Nav

end BorrowCheck.BL.ResCore
