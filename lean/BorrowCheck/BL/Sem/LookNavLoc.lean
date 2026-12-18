module

public import BorrowCheck.BL.Sem.NavRLoc
public import BorrowCheck.BL.Sem.SeatLoc
public import BorrowCheck.BL.Sem.LookAccPureLoc

@[expose] public noncomputable section

/-! L4, located: the look's tools at the resource level (XC). The plain claim law `cert_resT`; (NAV) with a frame
    (`nav_use`); the reads of a cell (`ptr_readsL`, `strip_read`); SHAPE's realised node from the strip
    (`strip_nodeOk`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI (LCode LeafI rawI rawsI rawAltsI interpI ownerK keep_reads)
open Islands2 (Codes)
open Worlds (dead dead_mono)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

attribute [local instance] IslandsIdxTok.root_persistent IslandsG.fin_persistent

/-- The plain claim law: a plain certificate passes to every unfolding of its share, through a held log. -/
theorem cert_resT {interp : LCode Loc K B → T} [IslandsG GF (LCode Loc K B) interp]
    [IslandsIdxTok GF (LCode Loc K B) interp]
    {n? : Option Nat} {u : Finset Atom} {ℓ : Loc} {r r' : Share CAtom K B} {Zs : SLog Loc K B}
    {Ds : List Atom} (hRes : Res (finOf Zs) (· ∈ Ds) (r, ℓ) r') :
    aliveD u ∗ evLog Zs Ds ∗ CertAtG (interp := interp) false n? u ℓ r ⊢
      CertAtG (interp := interp) false n? u ℓ r' := by
  unfold CertAtG
  iintro ⟨#Ha, #Hl, %r₀, %n, %q, %f, %Zs₀, %Ds₀, %d₀, %⟨hn, hR⟩, #Hr, #Hc, #Hl₀⟩
  ihave #Hl' := (evLog_app (GF := GF) (C := LCode Loc K B)) $$ [Hl₀ Hl]
  · isplitl [Hl₀]; iexact Hl₀; iexact Hl
  ihave #Hn := (evLog_now (GF := GF) (C := LCode Loc K B)) $$ Hl'
  ihave #Hv := (aliveD_covers (GF := GF) (C := LCode Loc K B)) $$ [Ha Hc]
  · isplitl []; iexact Ha; iexact Hc
  ihave %h₁ := (alive_not_dead (GF := GF) (C := LCode Loc K B)) $$ [Hv Hn]
  · isplitl []; iexact Hv; iexact Hn
  iexists r₀, n, q, f, Zs₀ ++ Zs, Ds₀ ++ Ds, d₀
  isplit
  · ipureintro
    refine ⟨hn, ?_⟩
    have := Reads.res hRes (fun a ha h => h₁ a (Finset.mem_insert_of_mem ha) (List.mem_append.2 h)) hR
    show Reads _ _ _ _ _
    rw [finOf_app, memD_app]
    exact this
  · isplitl [Hr]; iexact Hr; isplitl []; iexact Hc; iexact Hl'

theorem ptr_readsL {S : Mem.St GF} {ℓ ℓ' : Loc} {b : B} {L : Layout B} :
    Mem.state S ∗ Mem.ptr (GF := GF) ℓ b ℓ' L ⊢
      ⌜∃ v, Mem.reads S ℓ v ∧ Mem.IsPtr (GF := GF) v b ℓ' L ∧
        ∀ v', Mem.reads S ℓ' v' → Mem.Fits (GF := GF) (Loc := Loc) v' L⌝ := by
  have h1 : Mem.state S ∗ Mem.ptr (GF := GF) ℓ b ℓ' L ⊢ ⌜∃ v, Mem.reads S ℓ v ∧ Mem.IsPtr (GF := GF) v b ℓ' L⌝ := by
    unfold Mem.ptr
    iintro ⟨HS, %v, Hpt, %hp, -⟩
    icases Mem.pt_reads (S := S) (ℓ := ℓ) (v := v) $$ [HS Hpt] with %hr
    · iframe
    ipureintro
    exact ⟨v, hr, hp⟩
  have h2 : Mem.state S ∗ Mem.ptr (GF := GF) ℓ b ℓ' L ⊢
      ⌜∀ v', Mem.reads S ℓ' v' → Mem.Fits (GF := GF) (Loc := Loc) v' L⌝ :=
    (sep_mono_right Mem.ptr_laid).trans Mem.laid_fits
  refine (and_intro h1 h2).trans ?_
  iintro ⟨%a, %c⟩
  ipureintro
  obtain ⟨v, x, y⟩ := a
  exact ⟨v, x, y, c⟩

theorem keepL {S : Mem.St GF} {A : IProp GF} {φ : Prop} (h : Mem.state S ∗ A ⊢ ⌜φ⌝) :
    liftI (Mem.state S) ∗ liftI A ⊢@{T} ⌜φ⌝ ∧ (liftI (Mem.state S) ∗ liftI A) :=
  and_intro (liftI_sep.2.trans ((liftI_mono h).trans (liftI_pure_out (C := LCode Loc K B)))) .rfl

/-- A cell read off a strip, the strip kept. -/
theorem strip_read {S : Mem.St GF} {Q : T} {α : Type}
    {ψ : α → Prop} {A : α → IProp GF} {φ : α → Prop}
    (hrow : Q ⊢ ∃ x, ⌜ψ x⌝ ∧ (liftI (A x) ∗ (liftI (A x) -∗ Q)))
    (hA : ∀ x, ψ x → Mem.state S ∗ A x ⊢ ⌜φ x⌝) :
    liftI (Mem.state S) ∗ Q ⊢ ⌜∃ x, ψ x ∧ φ x⌝ ∧ (liftI (Mem.state S) ∗ Q) := by
  iintro ⟨HS, HQ⟩
  ihave ⟨%x, %hx, HA, HW⟩ := hrow $$ HQ
  ihave H := (keepL (K := K) (A := A x) (hA x hx)) $$ [HS HA]
  · isplitl [HS]; iexact HS; iexact HA
  icases H with ⟨%hφ, HS, HA⟩
  isplit
  · ipureintro; exact ⟨x, hx, hφ⟩
  · isplitl [HS]; iexact HS
    iapply HW; iexact HA

section Nav

variable [IslandsG GF (LCode Loc K B) interpI] [SeatReads GF (LCode Loc K B) Loc interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsFin GF (LCode Loc K B) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent

/-- (NAV) used for a pure fact, a frame `F` carried through. -/
theorem nav_use [RdrSwitch GF Loc Val K B interpI] {n : Nat} {u : Finset Atom} {ℓ : Loc} {r : Share CAtom K B}
    {F : T} {φ : Prop}
    (h : ∀ (g : Finset (Islands2.End (LCode Loc K B))) (r_c : Share CAtom K B) (Zs : SLog Loc K B) (Ds : List Atom),
      Res (finOf Zs) (· ∈ Ds) (r_c, ℓ) r → NoClaimTop r_c r →
      evLog (GF := GF) Zs Ds ∗ F ∗ stripAt g (rawI r_c ℓ) ⊢ ⌜φ⌝ ∧ (F ∗ stripAt g (rawI r_c ℓ))) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ aliveD u ∗ CertAtTN (interp := interpI) n u ℓ r ∗ F ⊢
      upd (interp := interpI) iprop(⌜φ⌝ ∧ (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ F)) := by
  iintro ⟨HR, #Ha, #Hc, HF⟩
  imod (nav (GF := GF) (n := n) (u := u) (ℓ := ℓ) (r := r)) $$ [HR Ha Hc]
    with ⟨%g, %r_c, %Zs, %Ds, %⟨hr, hn⟩, #Hl, HS, HW⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact Hc
  ihave H := (h g r_c Zs Ds hr hn) $$ [HF HS]
  · isplitl []; iexact Hl; isplitl [HF]; iexact HF; iexact HS
  icases H with ⟨%hφ, HF, HS⟩
  ispecialize HW $$ HS
  imod HW with HR
  imodintro
  isplit
  · ipureintro; exact hφ
  · isplitl [HR]; iexact HR; iexact HF

private theorem strip_false' {g : Finset (Islands2.End (LCode Loc K B))} {P : T} (h : P ⊢ False) {Q : T} :
    stripAt g P ⊢ Q :=
  (stripAt_mono h).trans ((IslandsI.stripAt_false (GF := GF) (C := LCode Loc K B)).trans false_elim)

private theorem keep_strip {g : Finset (Islands2.End (LCode Loc K B))} {P : T} {φ : Prop} (h : φ) :
    stripAt g P ⊢ ⌜φ⌝ ∧ stripAt g P := and_intro (pure_intro h) .rfl

/-- SHAPE's realised node, read off the strip of the stored code: a node the look passes, or `NodeOk`. -/
theorem strip_nodeOk {w : World} {g : Finset (Islands2.End (LCode Loc K B))} {r_c σ : Share CAtom K B} {ℓ : Loc}
    {Zs : SLog Loc K B} {Ds : List Atom} (hD : ∀ a ∈ Ds, a ∈ w.dead)
    (hr : Res (finOf Zs) (· ∈ Ds) (r_c, ℓ) σ) (hn : NoClaimTop r_c σ) :
    now (· = w) ∗ stripAt g (rawI (GF := GF) r_c ℓ) ⊢
      ⌜Transp w σ ∨ NodeOk w σ⌝ ∧ stripAt g (rawI (GF := GF) r_c ℓ) := by
  match σ, hr, hn with
  | .variant b alts, hr, hn =>
    refine sep_elim_right.trans ?_
    iintro HS
    ihave ⟨%m, %σs, %⟨-, hf⟩, HA, HB⟩ := (row_variant (GF := GF) hr hn) $$ HS
    isplit
    · ipureintro
      refine .inr ?_
      match alts, hf with
      | [a], hf => exact ⟨a.1, a.2, rfl⟩
    · iapply HB; iexact HA
  | .nom b kc ats σs, hr, hn =>
    have e : r_c = .nom b kc ats σs := by
      cases hr with
      | keep => rfl
      | claim => exact absurd (hn _ _ rfl) (by simp)
    subst e
    exact sep_elim_right.trans (strip_false' (RawI.rawI_void (GF := GF) (σ := .nom b kc ats σs) (ℓ := ℓ) trivial))
  | .ex ats σ', hr, hn =>
    by_cases hv : ∃ b n ρs, σ' = .variant b [(n, ρs)]
    · exact sep_elim_right.trans (keep_strip (.inr hv))
    · push Not at hv
      have e : r_c = .ex ats σ' := by
        cases hr with
        | keep => rfl
        | claim => exact absurd (hn _ _ rfl) (by simp)
        | ex => exact absurd rfl (hv _ _ _)
      subst e
      refine sep_elim_right.trans (strip_false' ?_)
      cases σ' with
      | variant b alts =>
        cases alts with
        | nil => rw [RawI.rawI_ex_variant, RawI.rawAltsI_at]; exact sep_elim_right
        | cons p rest =>
          cases rest with
          | nil => exact absurd rfl (hv b p.1 p.2)
          | cons _ _ => rw [RawI.rawI_ex_variant, RawI.rawAltsI_at]; exact sep_elim_right
      | _ => rw [RawI.rawI_ex_other (by intro _ _ e; cases e)]
  | .ptr b τ, hr, hn =>
    by_cases hp : ∃ y X, τ = .pin y X
    · exact sep_elim_right.trans (keep_strip (.inr hp))
    · push Not at hp
      have e : r_c = .ptr b τ := by
        cases hr with
        | keep => rfl
        | claim => exact absurd (hn _ _ rfl) (by simp)
        | ptr => exact absurd rfl (hp _ _)
      subst e
      refine sep_elim_right.trans (strip_false' ?_)
      rw [RawI.rawI_ptr]
      iintro ⟨%ℓ', -, -, %⟨h, -⟩, -⟩
      cases τ with
      | pin y X => exact absurd rfl (hp y X)
      | _ => simp [Share.pinOf] at h
  | .life (.read ρ) a κ, hr, hn =>
    by_cases hκ : ∃ L₀, κ = .none L₀
    · exact sep_elim_right.trans (keep_strip (.inr hκ))
    · push Not at hκ
      obtain ⟨ρ_c, rfl, -⟩ := ResF.head_read hr hn
      refine sep_elim_right.trans (strip_false' (RawI.rawI_void (GF := GF) ?_))
      cases κ with
      | none L₀ => exact absurd rfl (hκ L₀)
      | _ => trivial
  | .life (.edit C P) e κ, hr, hn =>
    cases he : dead w e
    · by_cases hκ : ∃ L₀, κ = .none L₀
      · obtain ⟨L₀, rfl⟩ := hκ
        exact sep_elim_right.trans (keep_strip (.inr fun _ => rfl))
      · push Not at hκ
        have hnD : ¬ (e.atom ∈ Ds) := fun h => by rw [World.dead_iff.2 (hD _ h)] at he; cases he
        have hae : now (· = w) ⊢@{T} alive e.atom :=
          now_mono fun _ e' h => by subst e'; rw [World.dead_iff.2 h] at he; cases he
        iintro ⟨#Hw, HS⟩
        ihave #Hae := hae $$ Hw
        ihave ⟨%t, %U, %hκ', #Hi, HS⟩ := (row_owner_alive (GF := GF) hr hn hnD hκ) $$ [Hae HS]
        · isplitl []; iexact Hae; iexact HS
        have hi : incl e.atom t.atom ⊢@{T} now (fun w' => w'.le e.atom t.atom) := .rfl
        ihave #Hi := hi $$ Hi
        ihave %hle := ((log_now_sep_now (GF := GF) (C := LCode Loc K B) (ν := (· = w))
          (μ := fun w' => w'.le e.atom t.atom)).trans (now_elim fun w' h => by
            obtain ⟨e', h⟩ := h; subst e'; exact h)) $$ [Hw Hi]
        · isplitl []; iexact Hw; iexact Hi
        isplit
        · ipureintro
          refine .inr fun _ => ?_
          subst hκ'
          have ht : dead w t = false := Bool.eq_false_iff.2 fun h => by
            rw [World.dead_iff.2 (w.dead_down hle (World.dead_iff.1 h))] at he; cases he
          simp [Share.hollow, ht]
        · iexact HS
    · exact sep_elim_right.trans (keep_strip (.inl he))
  | .life .none t P, _, _ =>
    refine sep_elim_right.trans (keep_strip ?_)
    cases ht : dead w t
    · exact .inr trivial
    · exact .inl ht
  | .life .show s X, _, _ => exact sep_elim_right.trans (keep_strip (.inl trivial))
  | .pin y X, _, _ => exact sep_elim_right.trans (keep_strip (.inl trivial))
  | .val _, _, _ | .empty _, _, _ | .none _, _, _ | .tuple _, _, _ | .fn _ _ _, _, _ =>
    exact sep_elim_right.trans (keep_strip (.inr trivial))

end Nav

end BorrowCheck.BL.ResCore
