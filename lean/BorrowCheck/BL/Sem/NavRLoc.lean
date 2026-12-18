module

public import BorrowCheck.BL.Sem.RdrSwitchLoc
public import BorrowCheck.BL.Sem.ResCoreUpLoc
public import BorrowCheck.BL.Logic.IslandsLens

@[expose] public noncomputable section

/-! L4, located: (NAV) of the new reader (`complete-proof-final.md` §1.8): a reader navigates the root's exact code
    through the islands it crosses — lender I-2, live key I-3, dead claim I-4 with I-8, I-6 at each island — with the
    judgement's `RdI n` returned at each step. The registry is any `IslandsIdx` instance over the reading `interpI`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI (LCode LeafI rawI rawsI rawAltsI interpI ownerK)
open Islands2 (Codes)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

section Lens

/-- `P` shows `Q`, with the way back. -/
def LensI (P Q : T) : Prop := P ⊢ Q ∗ (Q -∗ P)

theorem LensI.trans {P Q R : T} (h₁ : LensI P Q) (h₂ : LensI Q R) : LensI P R := by
  unfold LensI at *
  iintro HP
  ihave ⟨HQ, HW⟩ := h₁ $$ HP
  ihave ⟨HR, HW'⟩ := h₂ $$ HQ
  isplitl [HR]
  · iexact HR
  · iintro HR; iapply HW; iapply HW'; iexact HR

theorem LensI.right {A Q : T} : LensI iprop(A ∗ Q) Q := by
  unfold LensI; iintro ⟨HA, HQ⟩; isplitl [HQ]; iexact HQ; iintro HQ; isplitl [HA]; iexact HA; iexact HQ

theorem LensI.left {A Q : T} : LensI iprop(Q ∗ A) Q := by
  unfold LensI; iintro ⟨HQ, HA⟩; isplitl [HQ]; iexact HQ; iintro HQ; isplitl [HQ]; iexact HQ; iexact HA

theorem LensI.frame {A P Q : T} (h : LensI P Q) : LensI iprop(A ∗ P) Q := LensI.trans LensI.right h

theorem LensI.emp {P : T} : LensI P iprop(emp) := emp_sep.2.trans (sep_mono_right (wand_intro sep_emp.1))

theorem LensI.ent {P Q : T} (h : LensI P Q) : P ⊢ Q ∗ (Q -∗ P) := h

theorem LensI.pure {φ : Prop} {P : T} : LensI iprop(⌜φ⌝ ∧ P) P := by
  unfold LensI; iintro ⟨%h, HP⟩; isplitl [HP]; iexact HP; iintro HP; isplit; ipureintro; exact h; iexact HP

theorem rawsI_lens : ∀ (σs : List (Share CAtom K B)) (g : Nat → Loc) (k i : Nat) (h : i < σs.length),
    LensI (rawsI (GF := GF) σs g k) (rawI σs[i] (g (k + i)))
  | σ :: σs, g, k, 0, _ => by rw [rawsI]; exact LensI.left
  | σ :: σs, g, k, i + 1, h => by
    rw [rawsI]
    have := rawsI_lens σs g (k + 1) i (by simpa using h)
    rw [show k + 1 + i = k + (i + 1) by omega] at this
    exact LensI.frame this

theorem lens_tuple {σs : List (Share CAtom K B)} {ℓ : Loc} {i : Nat} (h : i < σs.length) :
    LensI (rawI (GF := GF) (.tuple σs) ℓ) (rawI σs[i] (LocGeom.field ℓ i)) := by
  rw [RawI.rawI_tuple]
  have := rawsI_lens (GF := GF) σs (Mem.field GF ℓ) 0 i h
  rw [Nat.zero_add] at this
  exact LensI.frame this

theorem lens_con {σs : List (Share CAtom K B)} {b : B} {m : Nat} {ℓ : Loc} {i : Nat} (h : i < σs.length) :
    LensI (rawI (GF := GF) (.variant b [(m, σs)]) ℓ) (rawI σs[i] (LocGeom.cfield ℓ m i)) := by
  rw [rawI, rawAltsI]
  have := rawsI_lens (GF := GF) σs (Mem.cfield GF ℓ m) 0 i h
  rw [Nat.zero_add] at this
  exact LensI.frame this

theorem lens_pin {σ : Share CAtom K B} {y : Nat} {ℓ : Loc} :
    LensI (rawI (GF := GF) (.pin y σ) ℓ) (rawI σ ℓ) := by
  rw [rawI]; exact LensI.pure

theorem lens_ptr {σ : Share CAtom K B} {b : B} {y : Nat} {ℓ ℓ' : Loc} (hy : LocGeom.addr ℓ' = y) :
    LensI (rawI (GF := GF) (.ptr b (.pin y σ)) ℓ) (rawI σ ℓ') := by
  rw [RawI.rawI_ptr]
  unfold LensI
  iintro ⟨%ℓ'', Hp, Hb, %⟨hpin, hr⟩, Hr⟩
  have e : ℓ'' = ℓ' := Mem.addr_inj (GF := GF) (by
    simp only [Share.pinOf, Option.some.injEq] at hpin; exact hpin.symm.trans hy.symm)
  subst e
  ihave ⟨HQ, HW⟩ := (LensI.ent (lens_pin (GF := GF) (σ := σ) (y := y) (ℓ := ℓ''))) $$ Hr
  isplitl [HQ]
  · iexact HQ
  · iintro HQ
    iexists ℓ''
    isplitl [Hp]; iexact Hp
    isplitl [Hb]; iexact Hb
    isplit
    · ipureintro; exact ⟨hpin, hr⟩
    · iapply HW; iexact HQ

theorem lens_ownerK {a : Atom} {s : Slot} {P σ : Share CAtom K B} {ℓ : Loc} :
    LensI (ownerK (GF := GF) a s P σ ℓ) (rawI σ ℓ) := by
  unfold LensI ownerK
  iintro (⟨#Hd, H⟩ | ⟨%t, %U, %lt, %ls, %⟨rfl, hl⟩, Hi, Hla, Hc, Hl₁, Hl₂⟩)
  · isplitl [H]; iexact H
    iintro H; ileft; isplitl []; iexact Hd; iexact H
  · rw [RawI.rawI_loan]
    isplitl [Hla Hc]
    · isplitl [Hla]; iexact Hla; iexact Hc
    · iintro ⟨Hla, Hc⟩
      iright
      iexists t, U, lt, ls
      isplit
      · ipureintro; exact ⟨rfl, hl⟩
      · isplitl [Hi]; iexact Hi
        isplitl [Hla]; iexact Hla
        isplitl [Hc]; iexact Hc
        isplitl [Hl₁]; iexact Hl₁; iexact Hl₂

/-- A dead edit node shows its continuation in the same island. -/
theorem lens_cont {C P κ : Share CAtom K B} {e : Slot} {ℓ : Loc} :
    LensI (rawI (GF := GF) (.life (.edit C P) e κ) ℓ) (rawI κ ℓ) := by
  by_cases hκ : ∃ L₀, κ = .none L₀
  · obtain ⟨L₀, rfl⟩ := hκ
    rw [RawI.rawI_none (GF := GF) (L := L₀) (ℓ := ℓ)]
    exact LensI.emp
  · push Not at hκ
    rw [RawI.rawI_owner hκ]
    exact LensI.frame (LensI.frame lens_ownerK)

end Lens

section Heads

variable {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

theorem ResF.step_tuple {r_c : Share CAtom K B} {ℓ : Loc} {σs : List (Share CAtom K B)}
    (h : ResF f L D (r_c, ℓ) (.tuple σs)) (hn : NoClaimTop r_c (.tuple σs)) :
    ∃ ρs, r_c = .tuple ρs ∧ ∀ i (_ : i < σs.length), ∃ h' : i < ρs.length,
      ResF f L D (ρs[i], LocGeom.field ℓ i) σs[i] := by
  cases h with
  | keep => exact ⟨σs, rfl, fun i h => ⟨h, .keep⟩⟩
  | tuple hl hc => exact ⟨_, rfl, fun i h => ⟨by omega, hc i (by omega) h⟩⟩
  | claim => cases hn _ _ rfl

theorem ResF.step_con {r_c : Share CAtom K B} {ℓ : Loc} {b : B} {m : Nat} {σs : List (Share CAtom K B)}
    (h : ResF f L D (r_c, ℓ) (.variant b [(m, σs)])) (hn : NoClaimTop r_c (.variant b [(m, σs)])) :
    ∃ ρs, r_c = .variant b [(m, ρs)] ∧ ∀ i (_ : i < σs.length), ∃ h' : i < ρs.length,
      ResF f L D (ρs[i], LocGeom.cfield ℓ m i) σs[i] := by
  cases h with
  | keep => exact ⟨σs, rfl, fun i h => ⟨h, .keep⟩⟩
  | con hl hc => exact ⟨_, rfl, fun i h => ⟨by omega, hc i (by omega) h⟩⟩
  | claim => cases hn _ _ rfl

theorem ResF.step_pin {r_c ρ : Share CAtom K B} {ℓ : Loc} {y : Nat}
    (h : ResF f L D (r_c, ℓ) (.pin y ρ)) (hn : NoClaimTop r_c (.pin y ρ)) :
    ∃ σ, r_c = .pin y σ ∧ ResF f L D (σ, ℓ) ρ := by
  cases h with
  | keep => exact ⟨ρ, rfl, .keep⟩
  | pin h => exact ⟨_, rfl, h⟩
  | claim => cases hn _ _ rfl

theorem ResF.step_ptr {r_c X : Share CAtom K B} {ℓ ℓ' : Loc} {b : B} {y : Nat} (hy : LocGeom.addr ℓ' = y)
    (h : ResF f L D (r_c, ℓ) (.ptr b (.pin y X))) (hn : NoClaimTop r_c (.ptr b (.pin y X))) :
    ∃ X_c, r_c = .ptr b (.pin y X_c) ∧ ResF f L D (X_c, ℓ') X := by
  cases h with
  | keep => exact ⟨X, rfl, .keep⟩
  | ptr hy' h => exact ⟨_, rfl, LocGeom.addr_inj (hy'.trans hy.symm) ▸ h⟩
  | claim => cases hn _ _ rfl

theorem ResF.step_show {r_c ρ : Share CAtom K B} {ℓ : Loc} {s : Slot}
    (h : ResF f L D (r_c, ℓ) (.life .show s ρ)) (hn : NoClaimTop r_c (.life .show s ρ)) :
    ∃ X, r_c = .life .show s X ∧ ResF f L D (X, ℓ) ρ := by
  cases h with
  | keep => exact ⟨ρ, rfl, .keep⟩
  | lend h => exact ⟨_, rfl, h⟩
  | claim => cases hn _ _ rfl

theorem ResF.step_cont {r_c C P κ : Share CAtom K B} {ℓ : Loc} {e : Slot}
    (h : ResF f L D (r_c, ℓ) (.life (.edit C P) e κ)) (hn : NoClaimTop r_c (.life (.edit C P) e κ)) :
    ∃ C_c κ_c, r_c = .life (.edit C_c P) e κ_c ∧ ResF f L D (κ_c, ℓ) κ := by
  cases h with
  | keep => exact ⟨C, κ, rfl, .keep⟩
  | edit _ => exact ⟨_, κ, rfl, .keep⟩
  | editD _ _ h => exact ⟨_, _, rfl, h⟩
  | claim => cases hn _ _ rfl

end Heads

section Nav

variable [IslandsG GF (LCode Loc K B) interpI] [SeatReads GF (LCode Loc K B) Loc interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsFin GF (LCode Loc K B) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

section Ends

theorem strip_tok_mem {g : Finset (Islands2.End (LCode Loc K B))} {e : Islands2.End (LCode Loc K B)}
    {R : IProp GF} {Q : T} : stripAt g iprop(tokT e R ∗ Q) ⊢ ⌜e ∈ g⌝ := by
  refine stripAt_sep.1.trans (exists_elim fun f₁ => exists_elim fun f₂ => pure_elim_left fun ⟨hg, _⟩ => ?_)
  refine (sep_mono_left (stripAt_tok (f := f₁) (e := e) (R := R)).1).trans ?_
  iintro ⟨⟨%h, -⟩, -⟩
  ipureintro; subst h; rw [hg]; exact Finset.mem_union_left _ (Finset.mem_singleton_self e)

theorem strip_cell_tok_mem {g : Finset (Islands2.End (LCode Loc K B))} {e : Islands2.End (LCode Loc K B)}
    {A : IProp GF} {R : IProp GF} {Q : T} : stripAt g iprop(liftI A ∗ tokT e R ∗ Q) ⊢ ⌜e ∈ g⌝ :=
  (IslandsI.stripAt_cell (GF := GF) (C := LCode Loc K B)).1.trans <| by
    iintro ⟨-, H⟩; iapply (strip_tok_mem (g := g) (e := e) (R := R) (Q := Q)); iexact H

theorem strip_cell_tok_mem' {g : Finset (Islands2.End (LCode Loc K B))} {e : Islands2.End (LCode Loc K B)}
    {A : IProp GF} {R : IProp GF} : stripAt g iprop(liftI A ∗ tokT e R) ⊢@{T} ⌜e ∈ g⌝ :=
  (stripAt_mono (sep_mono_right sep_emp.2)).trans strip_cell_tok_mem

theorem pure_keep {P : T} {φ : Prop} (h : P ⊢ ⌜φ⌝) : P ⊢ ⌜φ⌝ ∧ P := and_intro h .rfl

theorem strip_claim_mem {g : Finset (Islands2.End (LCode Loc K B))} {t : Slot} {P : Share CAtom K B} {ℓ : Loc} :
    stripAt g (rawI (GF := GF) (.life .none t P) ℓ) ⊢ ⌜Islands2.End.claim t ((P, ℓ) : LCode Loc K B) ∈ g⌝ := by
  rw [RawI.rawI_loan]; exact strip_cell_tok_mem'

theorem strip_edit_mem {g : Finset (Islands2.End (LCode Loc K B))} {C P κ : Share CAtom K B} {e : Slot} {ℓ : Loc} :
    stripAt g (rawI (GF := GF) (.life (.edit C P) e κ) ℓ) ⊢
      ⌜∃ m, Islands2.End.key e m ((C, ℓ) : LCode Loc K B) (P, ℓ) ∈ g⌝ := by
  by_cases hκ : ∃ L₀, κ = .none L₀
  · obtain ⟨L₀, rfl⟩ := hκ
    rw [RawI.rawI_edit]
    exact strip_cell_tok_mem'.trans (pure_mono fun h => ⟨_, h⟩)
  · push Not at hκ
    rw [RawI.rawI_owner hκ]
    exact strip_cell_tok_mem.trans (pure_mono fun h => ⟨_, h⟩)

end Ends

/-- At `(σ, ℓ)` inside an island certified at index `n` (deadline covered by `u`): the strip of `σ`'s meaning and
    the way back to `RdI n`. -/
def NavSt (n : Nat) (u : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop(∃ (t : Slot) (d : Finset Atom) (c : LCode Loc K B) (f g : Finset (Islands2.End (LCode Loc K B))),
    ⌜g ⊆ f⌝ ∧ (liftI (IslandsIdxTok.FzRN (GF := GF) (interp := interpI) n t d c f) ∗ coversF (GF := GF) u d ∗
      stripAt g (rawI σ ℓ) ∗ (stripAt g (rawI σ ℓ) -∗ upd (interp := interpI) (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n))))

local notation "Nv" => NavSt (GF := GF)

theorem nav_lens {n : Nat} {u : Finset Atom} {σ σ₁ : Share CAtom K B} {ℓ ℓ₁ : Loc}
    (h : LensI (rawI (GF := GF) σ ℓ) (rawI σ₁ ℓ₁)) : Nv n u σ ℓ ⊢ Nv n u σ₁ ℓ₁ := by
  unfold NavSt
  iintro ⟨%t, %d, %c, %f, %g, %hg, #Hf, #Hc, HS, HW⟩
  ihave HS := (stripAt_mono h) $$ HS
  ihave HS := (IslandsI.stripAt_acc (GF := GF) (C := LCode Loc K B)) $$ HS
  icases HS with ⟨%g', %hg', HQ, HB⟩
  iexists t, d, c, f, g'
  isplit
  · ipureintro; exact hg'.trans hg
  isplitl []; iexact Hf
  isplitl []; iexact Hc
  isplitl [HQ]; iexact HQ
  iintro HQ; iapply HW; iapply HB; iexact HQ

/-- Close the island at hand, step by a law of the registry with `RdI n` returned, open the target by I-6. -/
theorem nav_jump {n : Nat} {u : Finset Atom} {t : Slot} {k : LCode Loc K B} :
    aliveD u ∗ upd (interp := interpI) (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n) ∗
      (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n -∗ upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
        ∃ (d : Finset Atom) (ft : Finset (Islands2.End (LCode Loc K B))),
          liftI (IslandsIdxTok.FzRN (GF := GF) (interp := interpI) n t d k ft) ∗ coversF (GF := GF) u d)) ⊢
      upd (interp := interpI) (Nv n u k.1 k.2) := by
  iintro ⟨#Ha, HU, HW⟩
  imod HU
  ispecialize HW $$ HU
  imod HW with ⟨HR, %d, %ft, #Hf, #Hc⟩
  imod ((IslandsIdx.isl_open (GF := GF) (interp := interpI) (n := n) (t := t) (u := u) (c := k) (f := ft))) $$ [HR Ha Hf Hc]
    with ⟨HS, HB⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; unfold FzN; iexists d; isplitl []; iexact Hf; iexact Hc
  imodintro
  unfold NavSt
  iexists t, d, k, ft, ft
  isplit
  · ipureintro; exact subset_rfl
  isplitl []; iexact Hf
  isplitl []; iexact Hc
  isplitl [HS]; iexact HS
  iexact HB

theorem navSt_unfold {n : Nat} {u : Finset Atom} {σ : Share CAtom K B} {ℓ : Loc} :
    Nv n u σ ℓ ⊣⊢ iprop(∃ (t : Slot) (d : Finset Atom) (c : LCode Loc K B) (f g : Finset (Islands2.End (LCode Loc K B))),
      ⌜g ⊆ f⌝ ∧ (liftI (IslandsIdxTok.FzRN (GF := GF) (interp := interpI) n t d c f) ∗ coversF (GF := GF) u d ∗
        stripAt g (rawI σ ℓ) ∗
        (stripAt g (rawI σ ℓ) -∗ upd (interp := interpI) (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n)))) := by
  unfold NavSt; exact .rfl

theorem evLog_dead {Zs : SLog Loc K B} {Ds : List Atom} {m : Atom} (h : m ∈ Ds) :
    evLog (GF := GF) Zs Ds ⊢@{T} dead m := by
  unfold evLog
  iintro ⟨-, H⟩
  iapply (BigSepL.bigSepL_mem (Φ := fun (m : Atom) => (dead m : T)) h); iexact H

theorem evLog_fin {Zs : SLog Loc K B} {Ds : List Atom} {t : Slot} {c : LCode Loc K B}
    {f : Finset (Islands2.End (LCode Loc K B))} (h : (t, c, f) ∈ Zs) :
    evLog (GF := GF) Zs Ds ⊢@{T} liftI (IslandsTok.FinR t c f) := by
  unfold evLog
  iintro ⟨H, -⟩
  iapply (evFin_mem (GF := GF) (C := LCode Loc K B) h); iexact H

theorem coversF_insert {u d d₁ : Finset Atom} {a : Atom} :
    coversF u d ∗ coversF u (insert a d₁) ⊢@{T} coversF u (insert a d) :=
  fact_sep'.trans (fact_mono fun _ h hu b hb => by
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact h.2 hu _ (Finset.mem_insert_self _ _)
    · exact h.1 hu b hb)

theorem coversF_sub {u d d' : Finset Atom} (h : d' ⊆ d) : coversF u d ⊢@{T} coversF u d' :=
  fact_mono fun _ h' hu b hb => h' hu b (h hb)

/-- A dead claim on the path: I-4 gives the island's final certificate, `fin_agree` equates it with the log's entry. -/
theorem nav_claim {n : Nat} {u : Finset Atom} {Zs : SLog Loc K B} {Ds : List Atom} {t : Slot}
    {P : Share CAtom K B} {ℓ : Loc} {c' : LCode Loc K B} (hd : t.atom ∈ Ds) (hc : finOf Zs t c') :
    aliveD u ∗ evLog (GF := GF) Zs Ds ∗ Nv n u (.life .none t P) ℓ ⊢ upd (interp := interpI) (Nv n u c'.1 c'.2) := by
  obtain ⟨f', hf'⟩ := hc
  iintro ⟨#Ha, #Hl, HN⟩
  ihave HN := (navSt_unfold (GF := GF) (n := n) (u := u) (σ := .life .none t P) (ℓ := ℓ)).1 $$ HN
  icases HN with ⟨%t₀, %d, %c, %f, %g, %hg, #Hf, #Hc, HS, HW⟩
  ihave ⟨%he, HS⟩ := (pure_keep (strip_claim_mem (GF := GF) (g := g) (t := t) (P := P) (ℓ := ℓ))) $$ HS
  ihave #Hd := (evLog_dead (GF := GF) (Zs := Zs) hd) $$ Hl
  ihave #Hfin := (evLog_fin (GF := GF) (Zs := Zs) (Ds := Ds) hf') $$ Hl
  ihave #Had := (aliveD_covers (GF := GF) (C := LCode Loc K B)) $$ [Ha Hc]
  · isplitl []; iexact Ha; iexact Hc
  ispecialize HW $$ HS
  iapply (nav_jump (GF := GF) (t := t) (k := c'))
  isplitl []; iexact Ha
  isplitl [HW]; iexact HW
  iintro HR
  have hl := IslandsIdx.fz_claimS (GF := GF) (interp := interpI) (n := n) (s := t₀) (d := d) (c := c) (K := .rdI n) (hg he) rfl
  simp only [Cap.tok] at hl
  imod hl $$ [HR Hd Had Hf]
    with ⟨HR, %ct, %ft, -, #HFin, #Hz⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hd; isplitl []; iexact Had; iexact Hf
  imod (IslandsFin.fin_agree (GF := GF) (interp := interpI) (t := t) (c := ct) (c' := c') (f := ft) (f' := f'))
    $$ [HFin Hfin] with Hag
  · isplitl []; iexact HFin; iexact Hfin
  ihave %hag := (liftI_pure_out (GF := GF) (C := LCode Loc K B)) $$ Hag
  obtain ⟨e₁, -⟩ := hag
  subst e₁
  imodintro
  isplitl [HR]; iexact HR
  iexists d, ft
  isplitl []; iexact Hz; iexact Hc

theorem strip_show_mem [RdrSwitch GF Loc Val K B interpI] {g : Finset (Islands2.End (LCode Loc K B))} {s : Slot}
    {X : Share CAtom K B} {ℓ : Loc} :
    stripAt g (rawI (GF := GF) (.life .show s X) ℓ) ⊢ ⌜Islands2.End.show s ((X, ℓ) : LCode Loc K B) ∈ g⌝ := by
  rw [RdrSwitch.hX (GF := GF) (interp := interpI)]
  refine stripAt_exists.1.trans (exists_elim fun p => ?_)
  unfold IslandsI.Key tokT
  exact (stripAt_tok (f := g)).1.trans (pure_elim_left fun h => pure_intro (by rw [h]; exact Finset.mem_singleton_self _))

/-- A lender on the path: I-2, then I-6 at the shown island. -/
theorem nav_show [RdrSwitch GF Loc Val K B interpI] {n : Nat} {u : Finset Atom} {s : Slot} {X : Share CAtom K B}
    {ℓ : Loc} : aliveD u ∗ Nv n u (.life .show s X) ℓ ⊢ upd (interp := interpI) (Nv n u X ℓ) := by
  iintro ⟨#Ha, HN⟩
  ihave HN := (navSt_unfold (GF := GF) (n := n) (u := u) (σ := .life .show s X) (ℓ := ℓ)).1 $$ HN
  icases HN with ⟨%t₀, %d, %c, %f, %g, %hg, #Hf, #Hc, HS, HW⟩
  ihave ⟨%he, HS⟩ := (pure_keep (strip_show_mem (GF := GF) (g := g) (s := s) (X := X) (ℓ := ℓ))) $$ HS
  ihave #Had := (aliveD_covers (GF := GF) (C := LCode Loc K B)) $$ [Ha Hc]
  · isplitl []; iexact Ha; iexact Hc
  ispecialize HW $$ HS
  iapply (nav_jump (GF := GF) (t := s) (k := (X, ℓ)))
  isplitl []; iexact Ha
  isplitl [HW]; iexact HW
  iintro HR
  have hl := IslandsIdx.fz_show (GF := GF) (interp := interpI) (n := n) (s := t₀) (d := d) (c := c) (K := .rdI n) (hg he) rfl
  simp only [Cap.tok] at hl
  imod hl $$ [HR Had Hf]
    with ⟨HR, %ft, #Hz⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Had; iexact Hf
  imodintro
  isplitl [HR]; iexact HR
  iexists d, ft
  isplitl []; iexact Hz; iexact Hc

/-- A live key on the path: I-3 (its atom alive by the cover), then I-6 at the key's island. -/
theorem nav_key {n : Nat} {u d₁ : Finset Atom} {C P κ : Share CAtom K B} {e : Slot} {ℓ : Loc} :
    aliveD u ∗ coversF (GF := GF) u (insert e.atom d₁) ∗ Nv n u (.life (.edit C P) e κ) ℓ ⊢
      upd (interp := interpI) (Nv n u C ℓ) := by
  iintro ⟨#Ha, #He, HN⟩
  ihave HN := (navSt_unfold (GF := GF) (n := n) (u := u) (σ := .life (.edit C P) e κ) (ℓ := ℓ)).1 $$ HN
  icases HN with ⟨%t₀, %d, %c, %f, %g, %hg, #Hf, #Hc, HS, HW⟩
  ihave ⟨%he, HS⟩ := (pure_keep (strip_edit_mem (GF := GF) (g := g) (C := C) (P := P) (κ := κ) (e := e) (ℓ := ℓ))) $$ HS
  obtain ⟨m, he⟩ := he
  ihave #Had := (aliveD_covers (GF := GF) (C := LCode Loc K B)) $$ [Ha Hc]
  · isplitl []; iexact Ha; iexact Hc
  ihave #Hae := (aliveD_covers (GF := GF) (C := LCode Loc K B)) $$ [Ha He]
  · isplitl []; iexact Ha; iexact He
  ihave #Hal := (aliveD_alive (GF := GF) (C := LCode Loc K B) (Finset.mem_insert_self e.atom d₁)) $$ Hae
  have hci : coversF u d ∗ coversF u (insert e.atom d₁) ⊢@{T} coversF u (insert e.atom d) := coversF_insert
  ihave #Hc' := hci $$ [Hc He]
  · isplitl []; iexact Hc; iexact He
  ispecialize HW $$ HS
  iapply (nav_jump (GF := GF) (t := e) (k := (C, ℓ)))
  isplitl []; iexact Ha
  isplitl [HW]; iexact HW
  iintro HR
  have hl := IslandsIdx.fz_key (GF := GF) (interp := interpI) (n := n) (s := t₀) (d := d) (c := c) (K := .rdI n) (hg he) rfl
  simp only [Cap.tok] at hl
  imod hl $$ [HR Hal Had Hf]
    with ⟨HR, %ft, #Hz⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hal; isplitl []; iexact Had; iexact Hf
  imodintro
  isplitl [HR]; iexact HR
  iexists insert e.atom d, ft
  isplitl []; iexact Hz; iexact Hc'

theorem nav_stay {n : Nat} {u : Finset Atom} {Zs : SLog Loc K B} {Ds : List Atom} {c : Share CAtom K B × Loc}
    {W : Share CAtom K B} (h : Res (finOf Zs) (· ∈ Ds) c W) (hn : NoClaimTop c.1 W) :
    aliveD u ∗ evLog (GF := GF) Zs Ds ∗ Nv n u c.1 c.2 ⊢ upd (interp := interpI)
      iprop(∃ σ, ⌜Res (finOf Zs) (· ∈ Ds) (σ, c.2) W ∧ NoClaimTop σ W⌝ ∧ Nv n u σ c.2) := by
  iintro ⟨-, -, HN⟩
  imodintro
  iexists c.1
  isplit
  · ipureintro; exact ⟨h, hn⟩
  · iexact HN

/-- Every dead claim at the position is crossed: the stored part reached unfolds to `W` without a top claim step. -/
theorem nav_norm {n : Nat} {u : Finset Atom} {Zs : SLog Loc K B} {Ds : List Atom} :
    ∀ {c : Share CAtom K B × Loc} {W : Share CAtom K B}, Res (finOf Zs) (· ∈ Ds) c W →
    aliveD u ∗ evLog (GF := GF) Zs Ds ∗ Nv n u c.1 c.2 ⊢ upd (interp := interpI)
      iprop(∃ σ, ⌜Res (finOf Zs) (· ∈ Ds) (σ, c.2) W ∧ NoClaimTop σ W⌝ ∧ Nv n u σ c.2) := by
  intro c W h
  have h₂ := h
  induction h with
  | @claim t P R₁ c' ℓ hd hc hl _ _ _ ih =>
    subst hl
    iintro ⟨#Ha, #Hl, HN⟩
    imod (nav_claim (GF := GF) (n := n) (u := u) (P := P) (ℓ := c'.2) hd hc) $$ [Ha Hl HN] with HN
    · isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN
    iapply (ih (by assumption))
    isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN
  | keep => exact nav_stay h₂ fun _ _ e => e
  | _ => exact nav_stay h₂ fun _ _ e => by cases e

/-- The path induction of (NAV). -/
theorem nav_sub [RdrSwitch GF Loc Val K B interpI] {n : Nat} {u : Finset Atom} {Zs : SLog Loc K B} {Ds : List Atom} :
    ∀ {c : Share CAtom K B × Loc} {π : List SubStep} {d₀ : Finset Atom} {c₀ : Share CAtom K B × Loc},
    Sub (· ∈ Ds) c π d₀ c₀ → ∀ σ, Res (finOf Zs) (· ∈ Ds) (σ, c.2) c.1 →
    aliveD u ∗ evLog (GF := GF) Zs Ds ∗ coversF (GF := GF) u d₀ ∗ Nv n u σ c.2 ⊢ upd (interp := interpI)
      iprop(∃ r_c, ⌜Res (finOf Zs) (· ∈ Ds) (r_c, c₀.2) c₀.1 ∧ NoClaimTop r_c c₀.1⌝ ∧ Nv n u r_c c₀.2) := by
  intro c π d₀ c₀ hs
  induction hs with
  | here =>
    intro σ h
    iintro ⟨#Ha, #Hl, -, HN⟩
    iapply (nav_norm (GF := GF) (n := n) (u := u) h)
    isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN
  | @fld σs ℓ i π d c₀ hi _ ih =>
    intro σ h
    iintro ⟨#Ha, #Hl, #Hc, HN⟩
    imod (nav_norm (GF := GF) (n := n) (u := u) h) $$ [Ha Hl HN] with ⟨%σ', %⟨h', hn⟩, HN⟩
    · isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN
    obtain ⟨ρs, rfl, hρ⟩ := ResF.step_tuple h' hn
    obtain ⟨hi', hr⟩ := hρ _ hi
    ihave HN := (nav_lens (GF := GF) (n := n) (u := u) (lens_tuple (GF := GF) (ℓ := ℓ) hi')) $$ HN
    iapply (ih _ hr)
    isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc; iexact HN
  | @pin σ₀ y ℓ π d c₀ _ ih =>
    intro σ h
    iintro ⟨#Ha, #Hl, #Hc, HN⟩
    imod (nav_norm (GF := GF) (n := n) (u := u) h) $$ [Ha Hl HN] with ⟨%σ', %⟨h', hn⟩, HN⟩
    · isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN
    obtain ⟨σ₁, rfl, hr⟩ := ResF.step_pin h' hn
    ihave HN := (nav_lens (GF := GF) (n := n) (u := u) (lens_pin (GF := GF) (σ := σ₁) (y := y) (ℓ := ℓ))) $$ HN
    iapply (ih _ hr)
    isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc; iexact HN
  | @cfld σs b m ℓ i π d c₀ hi _ ih =>
    intro σ h
    iintro ⟨#Ha, #Hl, #Hc, HN⟩
    imod (nav_norm (GF := GF) (n := n) (u := u) h) $$ [Ha Hl HN] with ⟨%σ', %⟨h', hn⟩, HN⟩
    · isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN
    obtain ⟨ρs, rfl, hρ⟩ := ResF.step_con h' hn
    obtain ⟨hi', hr⟩ := hρ _ hi
    ihave HN := (nav_lens (GF := GF) (n := n) (u := u) (lens_con (GF := GF) (b := b) (m := m) (ℓ := ℓ) hi')) $$ HN
    iapply (ih _ hr)
    isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc; iexact HN
  | @deref σ₀ b y ℓ ℓ' π d c₀ hy _ ih =>
    intro σ h
    iintro ⟨#Ha, #Hl, #Hc, HN⟩
    imod (nav_norm (GF := GF) (n := n) (u := u) h) $$ [Ha Hl HN] with ⟨%σ', %⟨h', hn⟩, HN⟩
    · isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN
    obtain ⟨X_c, rfl, hr⟩ := ResF.step_ptr hy h' hn
    ihave HN := (nav_lens (GF := GF) (n := n) (u := u) (lens_ptr (GF := GF) (σ := X_c) (b := b) (ℓ := ℓ) hy)) $$ HN
    iapply (ih _ hr)
    isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc; iexact HN
  | @shw s X₀ ℓ π d c₀ _ ih =>
    intro σ h
    iintro ⟨#Ha, #Hl, #Hc, HN⟩
    imod (nav_norm (GF := GF) (n := n) (u := u) h) $$ [Ha Hl HN] with ⟨%σ', %⟨h', hn⟩, HN⟩
    · isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN
    obtain ⟨X, rfl, hr⟩ := ResF.step_show h' hn
    imod (nav_show (GF := GF) (n := n) (u := u) (s := s) (X := X) (ℓ := ℓ)) $$ [Ha HN] with HN
    · isplitl []; iexact Ha; iexact HN
    iapply (ih _ hr)
    isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc; iexact HN
  | @content C P κ e ℓ π d c₀ hne _ ih =>
    intro σ h
    iintro ⟨#Ha, #Hl, #Hc, HN⟩
    imod (nav_norm (GF := GF) (n := n) (u := u) h) $$ [Ha Hl HN] with ⟨%σ', %⟨h', hn⟩, HN⟩
    · isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN
    obtain ⟨C_c, rfl, hr⟩ := ResF.head_edit h' hn hne
    imod (nav_key (GF := GF) (n := n) (u := u) (d₁ := d) (C := C_c) (P := P) (κ := κ) (e := e) (ℓ := ℓ)) $$ [Ha Hc HN] with HN
    · isplitl []; iexact Ha; isplitl []; iexact Hc; iexact HN
    have hc' : coversF u (insert e.atom d) ⊢@{T} coversF u d := coversF_sub (Finset.subset_insert _ _)
    ihave #Hc' := hc' $$ Hc
    iapply (ih _ hr)
    isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc'; iexact HN
  | @cont C P κ e ℓ π d c₀ _ _ ih =>
    intro σ h
    iintro ⟨#Ha, #Hl, #Hc, HN⟩
    imod (nav_norm (GF := GF) (n := n) (u := u) h) $$ [Ha Hl HN] with ⟨%σ', %⟨h', hn⟩, HN⟩
    · isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN
    obtain ⟨C_c, κ_c, rfl, hr⟩ := ResF.step_cont h' hn
    ihave HN := (nav_lens (GF := GF) (n := n) (u := u) (lens_cont (GF := GF) (C := C_c) (P := P) (κ := κ_c) (e := e) (ℓ := ℓ))) $$ HN
    iapply (ih _ hr)
    isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc; iexact HN

/-- (NAV) up to the navigation state: the stored part reached, with the certificate's log. -/
theorem nav_st [RdrSwitch GF Loc Val K B interpI] {n : Nat} {u : Finset Atom} {ℓ : Loc} {r : Share CAtom K B} :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ aliveD u ∗ CertAtTN (interp := interpI) n u ℓ r ⊢
      upd (interp := interpI) iprop(∃ (r_c : Share CAtom K B) (Zs : SLog Loc K B) (Ds : List Atom),
        ⌜Res (finOf Zs) (· ∈ Ds) (r_c, ℓ) r ∧ NoClaimTop r_c r⌝ ∧ (evLog (GF := GF) Zs Ds ∗ Nv n u r_c ℓ)) := by
  unfold CertAtTN CertAtG
  iintro ⟨HR, #Ha, %r₀, %m, %q, %f, %Zs, %Ds, %d₀, %⟨hm, hR⟩, #Hr, #Hc, #Hl⟩
  obtain rfl := hm n rfl
  obtain ⟨W, π, hW, hs⟩ := hR
  have hz : (liftI (IslandsIdxTok.FzRoot (GF := GF) (interp := interpI) m r₀ q f) : T) ⊢
      liftI (IslandsIdxTok.FzRN (GF := GF) (interp := interpI) m r₀ {r₀.atom} q f) :=
    liftI_mono (IslandsIdx.root_cert (interp := interpI))
  ihave #Hz := hz $$ Hr
  have hc₀ : coversF u (insert r₀.atom d₀) ⊢@{T} coversF u {r₀.atom} := coversF_sub (by simp)
  have hd₀ : coversF u (insert r₀.atom d₀) ⊢@{T} coversF u d₀ := coversF_sub (Finset.subset_insert _ _)
  ihave #Hc₀ := hc₀ $$ Hc
  ihave #Hd₀ := hd₀ $$ Hc
  imod (IslandsIdx.isl_open (GF := GF) (interp := interpI) (n := m) (t := r₀) (u := u) (c := q) (f := f)) $$ [HR Ha Hz Hc₀]
    with ⟨HS, HB⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; unfold FzN; iexists {r₀.atom}; isplitl []; iexact Hz; iexact Hc₀
  imod (nav_sub (GF := GF) (n := m) (u := u) hs q.1 hW) $$ [Ha Hl Hd₀ HS HB] with ⟨%r_c, %⟨hr, hn⟩, HN⟩
  · isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hd₀
    iapply (navSt_unfold (GF := GF) (n := m) (u := u) (σ := q.1) (ℓ := q.2)).2
    iexists r₀, {r₀.atom}, q, f, f
    isplit
    · ipureintro; exact subset_rfl
    isplitl []; iexact Hz; isplitl []; iexact Hc₀; isplitl [HS]; iexact HS; iexact HB
  imodintro
  iexists r_c, Zs, Ds
  isplit
  · ipureintro; exact ⟨hr, hn⟩
  isplitl []; iexact Hl
  iexact HN

/-- **(NAV)**: `RdI n ∗ aliveD u ∗ CertAtₙ u ℓ r ⊢ upd (∃ g r_c L D, ⌜Res L D (r_c,ℓ) r ∧ NoClaimTop r_c r⌝ ∧
    (evLog L D ∗ stripAt g (rawI r_c ℓ) ∗ (stripAt g (rawI r_c ℓ) -∗ upd (RdI n))))`; `L`, `D` are the certificate's. -/
theorem nav [RdrSwitch GF Loc Val K B interpI] {n : Nat} {u : Finset Atom} {ℓ : Loc} {r : Share CAtom K B} :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ aliveD u ∗ CertAtTN (interp := interpI) n u ℓ r ⊢
      upd (interp := interpI) iprop(∃ (g : Finset (Islands2.End (LCode Loc K B))) (r_c : Share CAtom K B)
        (Zs : SLog Loc K B) (Ds : List Atom),
        ⌜Res (finOf Zs) (· ∈ Ds) (r_c, ℓ) r ∧ NoClaimTop r_c r⌝ ∧
        (evLog (GF := GF) Zs Ds ∗ stripAt g (rawI r_c ℓ) ∗
          (stripAt g (rawI r_c ℓ) -∗ upd (interp := interpI) (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n)))) := by
  iintro H
  imod (nav_st (GF := GF) (n := n) (u := u) (ℓ := ℓ) (r := r)) $$ H with ⟨%r_c, %Zs, %Ds, %⟨hr, hn⟩, #Hl, HN⟩
  ihave HN := (navSt_unfold (GF := GF) (n := n) (u := u) (σ := r_c) (ℓ := ℓ)).1 $$ HN
  icases HN with ⟨%t₀, %d, %c, %f₁, %g, %hg, -, -, HS, HW⟩
  imodintro
  iexists g, r_c, Zs, Ds
  isplit
  · ipureintro; exact ⟨hr, hn⟩
  isplitl []; iexact Hl
  isplitl [HS]; iexact HS
  iexact HW

theorem res_claim_top {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop} {r_c P : Share CAtom K B}
    {t : Slot} {ℓ : Loc} (h : Res L D (r_c, ℓ) (.life .none t P)) (hn : NoClaimTop r_c (.life .none t P)) :
    r_c = .life .none t P := by
  cases h with
  | keep => rfl
  | claim => exact (hn _ _ rfl).symm

/-- **(NAV-CLAIM)**: `RdI n ∗ aliveD u ∗ †t ∗ CertAtₙ u ℓ (▷t P) ⊢ upd (RdI n ∗ ∃ c_t f_t, ⌜c_t.2 = ℓ⌝ ∧
    (FinR t c_t f_t ∗ SatF c_t (P,ℓ)))`. -/
theorem nav_claim_dead [RdrSwitch GF Loc Val K B interpI] {n : Nat} {u : Finset Atom} {ℓ : Loc} {t : Slot}
    {P : Share CAtom K B} :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ aliveD u ∗ dead t.atom ∗
      CertAtTN (interp := interpI) n u ℓ (.life .none t P) ⊢
      upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
        ∃ (c_t : LCode Loc K B) (f_t : Finset (Islands2.End (LCode Loc K B))),
          ⌜c_t.2 = ℓ⌝ ∧ (liftI (IslandsTok.FinR t c_t f_t) ∗ SatF c_t ((P, ℓ) : LCode Loc K B))) := by
  iintro ⟨HR, #Ha, #Hd, Hc⟩
  imod (nav_st (GF := GF) (n := n) (u := u) (ℓ := ℓ) (r := .life .none t P)) $$ [HR Ha Hc]
    with ⟨%r_c, %Zs, %Ds, %⟨hr, hn⟩, -, HN⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact Hc
  obtain rfl := res_claim_top hr hn
  ihave HN := (navSt_unfold (GF := GF) (n := n) (u := u) (σ := .life .none t P) (ℓ := ℓ)).1 $$ HN
  icases HN with ⟨%t₀, %d, %c, %f, %g, %hg, #Hf, #Hc, HS, HW⟩
  ihave ⟨%he, HS⟩ := (pure_keep (strip_claim_mem (GF := GF) (g := g) (t := t) (P := P) (ℓ := ℓ))) $$ HS
  ihave #Had := (aliveD_covers (GF := GF) (C := LCode Loc K B)) $$ [Ha Hc]
  · isplitl []; iexact Ha; iexact Hc
  ispecialize HW $$ HS
  imod HW with HR
  have hl := IslandsIdx.fz_claimS (GF := GF) (interp := interpI) (n := n) (s := t₀) (d := d) (c := c) (K := .rdI n)
    (hg he) rfl
  simp only [Cap.tok] at hl
  imod hl $$ [HR Hd Had Hf] with ⟨HR, %ct, %ft, HSat, #HFin, -⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hd; isplitl []; iexact Had; iexact Hf
  unfold SatF
  icases HSat with ⟨%R, %Zs', %Ds', %hu, #Hl', #Hle⟩
  have hfe : leF (GF := GF) R ((P, ℓ) : LCode Loc K B) ⊢ now (fun w => Codes.le (W := World) w R ((P, ℓ) : LCode Loc K B)) :=
    fact_elim
  ihave Hw := hfe $$ Hle
  ihave %hloc := (now_elim (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF)
    (ν := fun w => Codes.le (W := World) w R ((P, ℓ) : LCode Loc K B)) (φ := R.2 = ℓ) fun _ h => h.1) $$ Hw
  have hu' := ((RdrSwitch.hU (GF := GF) (Val := Val) (interp := interpI) _ _ _ _).1 hu).1
  imodintro
  isplitl [HR]; iexact HR
  iexists ct, ft
  isplit
  · ipureintro; exact hu'.symm.trans hloc
  isplitl []; iexact HFin
  iexists R, Zs', Ds'
  isplit
  · ipureintro; exact hu
  isplitl []; iexact Hl'; iexact Hle

section Rows

variable {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

theorem strip_cell_lens {g : Finset (Islands2.End (LCode Loc K B))} {A : IProp GF} {Q : T} :
    stripAt g iprop(liftI A ∗ Q) ⊢ liftI A ∗ (liftI A -∗ stripAt g iprop(liftI A ∗ Q)) := by
  iintro H
  ihave ⟨HA, HQ⟩ := (IslandsI.stripAt_cell (GF := GF) (C := LCode Loc K B) (f := g) (A := A) (R := Q)).1 $$ H
  isplitl [HA]; iexact HA
  iintro HA
  iapply (IslandsI.stripAt_cell (GF := GF) (C := LCode Loc K B) (f := g) (A := A) (R := Q)).2
  isplitl [HA]; iexact HA; iexact HQ

/-- (NAV-T). -/
theorem row_tuple {g : Finset (Islands2.End (LCode Loc K B))} {r_c : Share CAtom K B} {ρs : List (Share CAtom K B)}
    {ℓ : Loc} (h : Res L D (r_c, ℓ) (.tuple ρs)) (hn : NoClaimTop r_c (.tuple ρs)) :
    stripAt g (rawI (GF := GF) r_c ℓ) ⊢ ∃ ρs_c, ⌜r_c = .tuple ρs_c ∧ ρs_c.length = ρs.length⌝ ∧
      (liftI (Mem.node ℓ ρs.length) ∗ (liftI (Mem.node ℓ ρs.length) -∗ stripAt g (rawI r_c ℓ))) := by
  obtain ⟨ρs_c, rfl, hl⟩ := ResF.head_tuple h hn
  rw [RawI.rawI_tuple, hl]
  iintro H
  iexists ρs_c
  isplit
  · ipureintro; exact ⟨rfl, hl⟩
  · iapply (strip_cell_lens (GF := GF) (g := g) (A := Mem.node ℓ ρs.length)
      (Q := rawsI ρs_c (Mem.field GF ℓ) 0)); iexact H

/-- (NAV-V): one alternative and its tag cell. -/
theorem row_variant {g : Finset (Islands2.End (LCode Loc K B))} {r_c : Share CAtom K B} {b : B}
    {alts : List (Nat × List (Share CAtom K B))} {ℓ : Loc} (h : Res L D (r_c, ℓ) (.variant b alts))
    (hn : NoClaimTop r_c (.variant b alts)) :
    stripAt g (rawI (GF := GF) r_c ℓ) ⊢ ∃ (m : Nat) (σs : List (Share CAtom K B)),
      ⌜r_c = .variant b [(m, σs)] ∧ alts.map Prod.fst = [m]⌝ ∧
      (liftI (Mem.cnode ℓ b m σs.length) ∗ (liftI (Mem.cnode ℓ b m σs.length) -∗ stripAt g (rawI r_c ℓ))) := by
  obtain ⟨alts_c, rfl, hf⟩ := ResF.head_variant h hn
  rcases alts_c with _ | ⟨⟨m, σs⟩, _ | ⟨a, rest⟩⟩
  · rw [rawI, rawAltsI]; exact (IslandsI.stripAt_false (GF := GF) (C := LCode Loc K B)).trans false_elim
  · rw [rawI, rawAltsI]
    iintro H
    iexists m, σs
    isplit
    · ipureintro; exact ⟨rfl, hf.symm⟩
    · iapply (strip_cell_lens (GF := GF) (g := g) (A := Mem.cnode ℓ b m σs.length)
        (Q := rawsI σs (Mem.cfield GF ℓ m) 0)); iexact H
  · rw [rawI, rawAltsI]; exact (IslandsI.stripAt_false (GF := GF) (C := LCode Loc K B)).trans false_elim

theorem strip_pure_r {g : Finset (Islands2.End (LCode Loc K B))} {A R : T} {φ : Prop} :
    stripAt g iprop(A ∗ (⌜φ⌝ ∧ R)) ⊢ ⌜φ⌝ := by
  refine stripAt_sep.1.trans (exists_elim fun f₁ => exists_elim fun f₂ => pure_elim_left fun _ => ?_)
  refine (sep_mono_right (stripAt_pure_and (f := f₂) (φ := φ) (P := R)).1).trans ?_
  iintro ⟨-, %h, -⟩
  ipureintro; exact h

/-- (NAV-P): the pointer cell, its target at the pin's address. -/
theorem row_ptr {g : Finset (Islands2.End (LCode Loc K B))} {r_c X : Share CAtom K B} {b : B} {y : Nat} {ℓ : Loc}
    (h : Res L D (r_c, ℓ) (.ptr b (.pin y X))) (hn : NoClaimTop r_c (.ptr b (.pin y X))) :
    stripAt g (rawI (GF := GF) r_c ℓ) ⊢ ∃ (X_c : Share CAtom K B) (ℓ' : Loc),
      ⌜r_c = .ptr b (.pin y X_c) ∧ X_c.layout = X.layout ∧ LocGeom.addr ℓ' = y⌝ ∧
      (liftI (Mem.ptr ℓ b ℓ' (Share.pin y X_c).layout) ∗
        (liftI (Mem.ptr ℓ b ℓ' (Share.pin y X_c).layout) -∗ stripAt g (rawI r_c ℓ))) := by
  obtain ⟨X_c, rfl, hl⟩ := ResF.head_ptr h hn
  rw [RawI.rawI_ptr]
  iintro H
  ihave H := (stripAt_exists (f := g) (Φ := fun ℓ' => iprop(liftI (Mem.ptr ℓ b ℓ' (Share.pin y X_c).layout) ∗ RawI.boxTok (GF := GF) (K := K) b ℓ' ∗ (⌜(Share.pin y X_c).pinOf = some (Mem.addr GF ℓ') ∧ (Leaf.isRef (K := K) b = true → (Share.pin y X_c).RefPointee = true)⌝ ∧ rawI (GF := GF) (Share.pin y X_c) ℓ')))).1 $$ H
  icases H with ⟨%ℓ', H⟩
  ihave ⟨HA, HQ⟩ := (IslandsI.stripAt_cell (GF := GF) (C := LCode Loc K B) (f := g)
    (A := Mem.ptr ℓ b ℓ' (Share.pin y X_c).layout)).1 $$ H
  ihave ⟨%hp, HQ⟩ := (pure_keep (strip_pure_r (GF := GF) (g := g))) $$ HQ
  iexists X_c, ℓ'
  isplit
  · ipureintro
    refine ⟨rfl, hl, ?_⟩
    have := hp.1
    simp only [Share.pinOf, Option.some.injEq] at this
    exact this.symm
  isplitl [HA]; iexact HA
  iintro HA
  iapply (stripAt_exists (f := g) (Φ := fun ℓ' => iprop(liftI (Mem.ptr ℓ b ℓ' (Share.pin y X_c).layout) ∗ RawI.boxTok (GF := GF) (K := K) b ℓ' ∗ (⌜(Share.pin y X_c).pinOf = some (Mem.addr GF ℓ') ∧ (Leaf.isRef (K := K) b = true → (Share.pin y X_c).RefPointee = true)⌝ ∧ rawI (GF := GF) (Share.pin y X_c) ℓ')))).2
  iexists ℓ'
  iapply (IslandsI.stripAt_cell (GF := GF) (C := LCode Loc K B) (f := g)
    (A := Mem.ptr ℓ b ℓ' (Share.pin y X_c).layout)).2
  isplitl [HA]; iexact HA; iexact HQ

/-- (NAV-R), the shape: a read node with the stored annotation `ρ_c`, equal to `ρ` or unfolding to it. -/
theorem row_read {r_c ρ σ : Share CAtom K B} {a : Slot} {ℓ : Loc} (h : Res L D (r_c, ℓ) (.life (.read ρ) a σ))
    (hn : NoClaimTop r_c (.life (.read ρ) a σ)) :
    ∃ ρ_c, r_c = .life (.read ρ_c) a σ ∧ (ρ_c = ρ ∨ Res L D (ρ_c, ℓ) ρ) := ResF.head_read h hn

/-- Contents read off a strip. -/
def StripOut (P : T) : Prop := ∀ f, stripAt f P ⊢ P

theorem so_liftI {A : IProp GF} : StripOut (liftI A : T) := fun _ => stripAt_liftI.1.trans and_elim_r

theorem so_now {ν} : StripOut (now ν : T) := fun _ => stripAt_now.1.trans and_elim_r

theorem so_fact {φ} : StripOut (fact φ : T) := fun _ => stripAt_fact.1.trans and_elim_r

theorem so_sep {P Q : T} (hP : StripOut P) (hQ : StripOut Q) : StripOut iprop(P ∗ Q) := fun _ =>
  stripAt_sep.1.trans (exists_elim fun _ => exists_elim fun _ => pure_elim_left fun _ => sep_mono (hP _) (hQ _))

theorem so_exists {α : Sort _} {Φ : α → T} (h : ∀ a, StripOut (Φ a)) : StripOut iprop(∃ a, Φ a) := fun _ =>
  stripAt_exists.1.trans (exists_elim fun a => (h a _).trans (exists_intro (Ψ := Φ) a))

theorem so_or {P Q : T} (hP : StripOut P) (hQ : StripOut Q) : StripOut iprop(P ∨ Q) := fun _ =>
  stripAt_or.1.trans (or_elim ((hP _).trans or_intro_l) ((hQ _).trans or_intro_r))

theorem so_pure_and {P : T} {φ : Prop} (hP : StripOut P) : StripOut iprop(⌜φ⌝ ∧ P) := fun _ =>
  stripAt_pure_and.1.trans (and_mono .rfl (hP _))

theorem so_emp : StripOut (emp : T) := fun _ => (stripAt_mono now_emp.2).trans ((so_now _).trans now_emp.1)

theorem so_bigSepL {α : Type} {Φ : α → T} (h : ∀ x, StripOut (Φ x)) : ∀ l : List α, StripOut ([∗list] x ∈ l, Φ x)
  | [] => so_emp
  | x :: l => so_sep (h x) (so_bigSepL h l)

theorem so_evLog {Zs : SLog Loc K B} {Ds : List Atom} : StripOut (evLog (GF := GF) Zs Ds) := by
  unfold evLog evFin
  exact so_sep (so_bigSepL (fun _ => so_liftI) _) (so_bigSepL (fun _ => so_now) _)

theorem so_certAtG {tol : Bool} {n? : Option Nat} {u : Finset Atom} {ℓ : Loc} {r : Share CAtom K B} :
    StripOut (CertAtG (interp := interpI (GF := GF) (Loc := Loc) (K := K) (B := B)) tol n? u ℓ r) := by
  unfold CertAtG coversF
  exact so_exists fun _ => so_exists fun _ => so_exists fun _ => so_exists fun _ => so_exists fun _ =>
    so_exists fun _ => so_exists fun _ => so_pure_and (so_sep so_liftI (so_sep so_fact so_evLog))

/-- **I-11** `read_persist` over `CertAt⁺`: a stored shared reference keeps a copy of its exact interpretation. -/
theorem read_persistR [RdrSwitch GF Loc Val K B interpI] {g : Finset (Islands2.End (LCode Loc K B))}
    {ρ : Share CAtom K B} {a : Slot} {L₀ : Layout B} {ℓ : Loc} :
    stripAt g (rawI (GF := GF) (.life (.read ρ) a (.none L₀)) ℓ) ⊢
      iprop(†a.atom ∨ CertAtR (interp := interpI) {a.atom} ℓ ρ) ∗ stripAt g (rawI (.life (.read ρ) a (.none L₀)) ℓ) := by
  refine persistent_entails_right ?_
  rw [RawI.rawI_read, RdrSwitch.hC (GF := GF) (Val := Val) (interp := interpI)]
  exact so_or so_now so_certAtG g

/-- (NAV-R): the stored annotation and, by I-11, `†a ∨ CertAt⁺ {a} ℓ ρ_c`. -/
theorem row_readR [RdrSwitch GF Loc Val K B interpI] {g : Finset (Islands2.End (LCode Loc K B))}
    {r_c ρ : Share CAtom K B} {a : Slot} {L₀ : Layout B} {ℓ : Loc}
    (h : Res L D (r_c, ℓ) (.life (.read ρ) a (.none L₀))) (hn : NoClaimTop r_c (.life (.read ρ) a (.none L₀))) :
    stripAt g (rawI (GF := GF) r_c ℓ) ⊢ ∃ ρ_c, ⌜r_c = .life (.read ρ_c) a (.none L₀) ∧ (ρ_c = ρ ∨ Res L D (ρ_c, ℓ) ρ)⌝ ∧
      (iprop(†a.atom ∨ CertAtR (interp := interpI) {a.atom} ℓ ρ_c) ∗ stripAt g (rawI r_c ℓ)) := by
  obtain ⟨ρ_c, rfl, hρ⟩ := row_read h hn
  iintro H
  iexists ρ_c
  isplit
  · ipureintro; exact ⟨rfl, hρ⟩
  · iapply (read_persistR (GF := GF) (Val := Val) (g := g) (ρ := ρ_c) (a := a) (L₀ := L₀) (ℓ := ℓ)); iexact H

theorem strip_sep_in {f f₁ f₂ : Finset (Islands2.End (LCode Loc K B))} {P Q : T}
    (h : f = f₁ ∪ f₂ ∧ Disjoint f₁ f₂) : stripAt f₁ P ∗ stripAt f₂ Q ⊢ stripAt f iprop(P ∗ Q) :=
  ((and_intro (pure_intro h) .rfl).trans (exists_intro (Ψ := fun b => iprop(⌜f = f₁ ∪ b ∧ Disjoint f₁ b⌝ ∧
    (stripAt f₁ P ∗ stripAt b Q))) f₂)).trans ((exists_intro (Ψ := fun a => iprop(∃ b, ⌜f = a ∪ b ∧ Disjoint a b⌝ ∧
    (stripAt a P ∗ stripAt b Q))) f₁).trans stripAt_sep.2)

theorem strip_or_in {f : Finset (Islands2.End (LCode Loc K B))} {P Q : T} : stripAt f Q ⊢ stripAt f iprop(P ∨ Q) :=
  or_intro_r.trans stripAt_or.2

theorem strip_ex_in {f : Finset (Islands2.End (LCode Loc K B))} {α : Sort _} {Φ : α → T} :
    (∃ a, stripAt f (Φ a)) ⊢ stripAt f iprop(∃ a, Φ a) := stripAt_exists.2

theorem strip_pure_in {f : Finset (Islands2.End (LCode Loc K B))} {P : T} {φ : Prop} (h : φ) :
    stripAt f P ⊢ stripAt f iprop(⌜φ⌝ ∧ P) := (and_intro (pure_intro h) .rfl).trans stripAt_pure_and.2

theorem strip_incl {f : Finset (Islands2.End (LCode Loc K B))} {a b : Atom} :
    stripAt f (incl a b) ⊢@{T} incl a b ∗ stripAt f (incl a b) := persistent_entails_right (so_now f)

theorem ownerK_alive {f : Finset (Islands2.End (LCode Loc K B))} {s : Slot} {P κ : Share CAtom K B} {ℓ : Loc} :
    alive s.atom ∗ stripAt f (RawI.ownerK (GF := GF) s.atom s P κ ℓ) ⊢
      ∃ (t : CAtom) (U : Share CAtom K B), ⌜κ = .life .none t U⌝ ∧
        (incl s.atom t.atom ∗ stripAt f (RawI.ownerK (GF := GF) s.atom s P κ ℓ)) := by
  unfold RawI.ownerK
  refine (sep_mono_right stripAt_or.1).trans (sep_or_left.1.trans (or_elim ?_ ?_))
  · refine Entails.trans ?_ false_elim
    refine (sep_mono_right stripAt_sep.1).trans (sep_exists_left.1.trans (exists_elim fun f₁ => sep_exists_left.1.trans
      (exists_elim fun f₂ => (sep_mono_right and_elim_r).trans ?_)))
    refine (sep_mono_right (sep_mono_left ((so_now (GF := GF) (Loc := Loc) (K := K) (B := B) f₁ : stripAt f₁ (dead s.atom) ⊢ dead s.atom)))).trans ?_
    have hda : now (fun x : World => s.atom ∈ x.dead) ∗ alive s.atom ⊢@{T} False := dead_alive
    iintro ⟨#Ha, Hd, -⟩
    iapply hda
    isplitl [Hd]; iexact Hd; iexact Ha
  · refine (sep_mono_right stripAt_exists.1).trans (sep_exists_left.1.trans (exists_elim fun t => ?_))
    refine (sep_mono_right stripAt_exists.1).trans (sep_exists_left.1.trans (exists_elim fun U => ?_))
    refine (sep_mono_right stripAt_exists.1).trans (sep_exists_left.1.trans (exists_elim fun lt => ?_))
    refine (sep_mono_right stripAt_exists.1).trans (sep_exists_left.1.trans (exists_elim fun ls => ?_))
    refine (sep_mono_right stripAt_pure_and.1).trans ?_
    refine (sep_mono_right (and_mono_right stripAt_sep.1)).trans ?_
    iintro ⟨-, %hκ, %f₁, %f₂, %hf, Hi, HR⟩
    ihave ⟨#Hi', Hi⟩ := (strip_incl (GF := GF) (Loc := Loc) (K := K) (B := B) (f := f₁) (a := s.atom) (b := t.atom)) $$ Hi
    iexists t, U
    isplit
    · ipureintro; exact hκ.1
    isplitl []; iexact Hi'
    iapply (strip_or_in (GF := GF) (Loc := Loc) (K := K) (B := B) (P := iprop(†s.atom ∗ rawI κ ℓ)))
    iapply (strip_ex_in (GF := GF) (Loc := Loc) (K := K) (B := B)); iexists t
    iapply (strip_ex_in (GF := GF) (Loc := Loc) (K := K) (B := B)); iexists U
    iapply (strip_ex_in (GF := GF) (Loc := Loc) (K := K) (B := B)); iexists lt
    iapply (strip_ex_in (GF := GF) (Loc := Loc) (K := K) (B := B)); iexists ls
    iapply (strip_pure_in (GF := GF) (Loc := Loc) (K := K) (B := B) hκ)
    iapply (strip_sep_in (GF := GF) (Loc := Loc) (K := K) (B := B) hf)
    isplitl [Hi]; iexact Hi; iexact HR

/-- (NAV-O), `e` alive: `κ = ▷t U` and `incl e t`. -/
theorem row_owner_alive {g : Finset (Islands2.End (LCode Loc K B))} {r_c C P κ : Share CAtom K B} {e : Slot} {ℓ : Loc}
    (h : Res L D (r_c, ℓ) (.life (.edit C P) e κ)) (hn : NoClaimTop r_c (.life (.edit C P) e κ)) (he : ¬ D e.atom)
    (hκ : ∀ L₀, κ ≠ .none L₀) :
    alive e.atom ∗ stripAt g (rawI (GF := GF) r_c ℓ) ⊢ ∃ (t : CAtom) (U : Share CAtom K B),
      ⌜κ = .life .none t U⌝ ∧ (incl e.atom t.atom ∗ stripAt g (rawI r_c ℓ)) := by
  obtain ⟨C_c, rfl, -⟩ := ResF.head_edit h hn he
  rw [RawI.rawI_owner hκ]
  refine (sep_mono_right stripAt_sep.1).trans (sep_exists_left.1.trans (exists_elim fun f₁ => sep_exists_left.1.trans
    (exists_elim fun f₂ => ?_)))
  refine (sep_mono_right (and_mono_right (sep_mono_right stripAt_sep.1))).trans ?_
  iintro ⟨#Ha, %hf, H1, %f₃, %f₄, %hf', H3, H4⟩
  ihave H4 := (ownerK_alive (GF := GF) (f := f₄) (s := e) (P := P) (κ := κ) (ℓ := ℓ)) $$ [H4]
  · isplitl []; iexact Ha; iexact H4
  icases H4 with ⟨%t, %U, %hκ', #Hi, H4⟩
  iexists t, U
  isplit
  · ipureintro; exact hκ'
  isplitl []; iexact Hi
  iapply (strip_sep_in (GF := GF) (Loc := Loc) (K := K) (B := B) hf)
  isplitl [H1]; iexact H1
  iapply (strip_sep_in (GF := GF) (Loc := Loc) (K := K) (B := B) hf')
  isplitl [H3]; iexact H3; iexact H4

end Rows

end Nav

end BorrowCheck.BL.ResCore
