module

public import BorrowCheck.BL.Sem.NavExactLoc
public import BorrowCheck.BL.Sem.RunPayPureLoc
public import BorrowCheck.BL.Sem.LookLoc

@[expose] public noncomputable section

/-! L4, located: the pay pass. A second pass over the look's finished run, navigating literally from the root token,
    puts the registry's datum at each crossed dead owner (`run_pay`: `LookDom` ⟹ `LookDomS` at a larger log). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI (LCode LeafI rawI interpI)
open Worlds (dead dead_mono)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

section Pay

variable [IslandsG GF (LCode Loc K B) interpI] [SeatReads GF (LCode Loc K B) Loc interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsFin GF (LCode Loc K B) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

/-- The pay pass's output: the run with the registry's data at a larger log. -/
def PayOut (n : Nat) (w : World) (Zs : SLog Loc K B) (Ds : List Atom) (E : Share CAtom K B × Loc → Prop)
    (c : Share CAtom K B × Loc) (U : Share CAtom K B) (ss : List SStepG) : T :=
  iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ ∃ (Zs' : SLog Loc K B) (Ds' : List Atom),
    ⌜(∀ t c', finOf Zs t c' → finOf Zs' t c') ∧ (∀ a ∈ Ds, a ∈ Ds') ∧ LookDomS w (finOf Zs') (· ∈ Ds') E c U ss⌝ ∧
      evLog (GF := GF) Zs' Ds')

theorem payOut_map {n : Nat} {w : World} {Zs : SLog Loc K B} {Ds : List Atom} {E : Share CAtom K B × Loc → Prop}
    {c c' : Share CAtom K B × Loc} {U U' : Share CAtom K B} {ss ss' : List SStepG}
    (h : ∀ (Zs' : SLog Loc K B) (Ds' : List Atom), (∀ t c₀, finOf Zs t c₀ → finOf Zs' t c₀) → (∀ a ∈ Ds, a ∈ Ds') →
      LookDomS w (finOf Zs') (· ∈ Ds') E c' U' ss' → LookDomS w (finOf Zs') (· ∈ Ds') E c U ss) :
    PayOut (GF := GF) n w Zs Ds E c' U' ss' ⊢ PayOut (GF := GF) n w Zs Ds E c U ss := by
  unfold PayOut
  exact sep_mono_right (exists_mono fun Zs' => exists_mono fun Ds' =>
    and_mono_left (pure_mono fun ⟨a, b, c⟩ => ⟨a, b, h _ _ a b c⟩))

theorem aliveD_ext {w : World} {u : Finset Atom} {e : Slot} (he : dead w e = false) :
    aliveD u ∗ now (· = w) ⊢@{T} aliveD (u ∪ {e.atom}) :=
  (log_now_sep_now (GF := GF) (C := LCode Loc K B)).trans (now_mono fun w' ⟨h, e'⟩ a ha => by
    subst e'
    rcases Finset.mem_union.1 ha with ha | ha
    · exact h a ha
    · rw [Finset.mem_singleton.1 ha]; intro hd; rw [World.dead_iff.2 hd] at he; cases he)

/-- The resources passed into a live key's content: the deadline takes the key's atom. -/
theorem pay_content {n : Nat} {w : World} {s : Slot} {X : Share CAtom K B} {ℓ : Loc}
    {f : Finset (Islands2.End (LCode Loc K B))} {Zs : SLog Loc K B} {Ds : List Atom} {u d₀ : Finset Atom} {e : Slot}
    (he : dead w e = false) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ aliveD u ∗
      coversF (GF := GF) u (insert s.atom d₀) ∗
      liftI (IslandsIdxTok.FzRoot (GF := GF) (interp := interpI) n s ((X, ℓ) : LCode Loc K B) f) ∗
      evLog (GF := GF) Zs Ds ⊢
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ aliveD (u ∪ {e.atom}) ∗
      coversF (GF := GF) (u ∪ {e.atom}) (insert s.atom (insert e.atom d₀)) ∗
      liftI (IslandsIdxTok.FzRoot (GF := GF) (interp := interpI) n s ((X, ℓ) : LCode Loc K B) f) ∗
      evLog (GF := GF) Zs Ds := by
  have hcov : coversF u (insert s.atom d₀) ⊢@{T} coversF (u ∪ {e.atom}) (insert s.atom (insert e.atom d₀)) :=
    (coversF_part (GF := GF) (C := LCode Loc K B) (d := {e.atom})).trans
      (coversF_sub (fun x hx => by simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢; tauto))
  iintro ⟨HR, #Hw, #Ha, #Hc, #Hr, #Hl⟩
  ihave #Ha' := (aliveD_ext (GF := GF) (Loc := Loc) (K := K) (B := B) (u := u) he) $$ [Ha Hw]
  · isplitl []; iexact Ha; iexact Hw
  ihave #Hc' := hcov $$ Hc
  isplitl [HR]; iexact HR
  isplitl []; iexact Hw; isplitl []; iexact Ha'; isplitl []; iexact Hc'; isplitl []; iexact Hr; iexact Hl

/-- THE PAY PASS: along the look's finished run, navigating literally from the root token, each crossed dead owner
    gets the registry's unfolding of its content (self-paying and funded at `w`). -/
theorem run_pay [RdrSwitch GF Loc Val K B interpI] [IslandsIdxDead GF (LCode Loc K B) interpI]
    {n : Nat} {w : World} {s : Slot} {X : Share CAtom K B} {ℓ : Loc} {f : Finset (Islands2.End (LCode Loc K B))}
    {Zs : SLog Loc K B} {Ds : List Atom} {E : Share CAtom K B × Loc → Prop}
    {c : Share CAtom K B × Loc} {U : Share CAtom K B} {ss : List SStepG}
    (hrun : LookDom w (finOf Zs) (· ∈ Ds) E c U ss) :
    ∀ {d₀ u : Finset Atom}, SubL (finOf Zs) (· ∈ Ds) (X, ℓ) d₀ c →
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ aliveD u ∗
      coversF (GF := GF) u (insert s.atom d₀) ∗
      liftI (IslandsIdxTok.FzRoot (GF := GF) (interp := interpI) n s ((X, ℓ) : LCode Loc K B) f) ∗
      evLog (GF := GF) Zs Ds ⊢ upd (interp := interpI) (PayOut (GF := GF) n w Zs Ds E c U ss) := by
  induction hrun with
  | stop he =>
    intro d₀ u _
    unfold PayOut
    iintro ⟨HR, -, -, -, -, #Hl⟩
    imodintro
    isplitl [HR]; iexact HR
    iexists Zs, Ds
    isplit
    · ipureintro; exact ⟨fun _ _ h => h, fun _ h => h, .stop he⟩
    · iexact Hl
  | pin _ ih =>
    intro d₀ u hp
    exact (ih (SubL.pin hp)).trans (IslandsG.upd_mono (payOut_map fun _ _ _ _ h => .pin h))
  | lend _ ih =>
    intro d₀ u hp
    exact (ih (SubL.shw hp)).trans (IslandsG.upd_mono (payOut_map fun _ _ _ _ h => .lend h))
  | claim hd hc hcl hsat _ ih =>
    intro d₀ u hp
    exact (ih (SubL.claim hd hc hp)).trans (IslandsG.upd_mono (payOut_map fun _ _ hZ hD h =>
      .claim (hD _ hd) (hZ _ _ hc) hcl (hsat.mono hZ hD) h))
  | @cont C P σ U ss e ℓ' hde _ ih =>
    intro d₀ u hp
    by_cases hσ : ∀ L₀, σ ≠ .none L₀
    · have ih' := ih (u := u) (SubL.cont hp)
      unfold PayOut at ih' ⊢
      iintro ⟨HR, #Hw, #Ha, #Hc, #Hr, #Hl⟩
      ihave #Hd := (evLog_dead (GF := GF) (Zs := Zs) (m := e.atom) hde) $$ Hl
      ihave %hD := (hD_of (GF := GF) (w := w) (Zs := Zs) (Ds := Ds)) $$ [Hw Hl]
      · isplitl []; iexact Hw; iexact Hl
      imod (root_deadOwn_resR (GF := GF) (Val := Val) (n := n) (u := u) (s := s) (f := f) hp hσ)
        $$ [HR Ha Hc Hd Hr Hl] with ⟨HR, %R, %Zs₁, %Ds₁, %hR, #HL₁, HF⟩
      · isplitl [HR]; iexact HR; isplitl []; iexact Ha; isplitl []; iexact Hc; isplitl []; iexact Hd
        isplitl []; iexact Hr; iexact Hl
      ihave HF := (fact_hence (GF := GF) (Loc := Loc) (K := K) (B := B)) $$ HF
      ihave HF := (fact_elim (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF)) $$ HF
      ihave %hw := ((log_now_sep_now (GF := GF) (C := LCode Loc K B) (ν := (· = w))).trans
        (now_elim fun w' h => by obtain ⟨e', h⟩ := h; exact e' ▸ h)) $$ [Hw HF]
      · isplitl []; iexact Hw; iexact HF
      imod ih' $$ [HR Hw Ha Hc Hr Hl] with ⟨HR, %Zs', %Ds', %⟨hZ, hDD, hrun'⟩, #HL'⟩
      · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl []; iexact Ha; isplitl []; iexact Hc
        isplitl []; iexact Hr; iexact Hl
      ihave #HL := (evLog_app (GF := GF) (C := LCode Loc K B)) $$ [HL' HL₁]
      · isplitl []; iexact HL'; iexact HL₁
      imodintro
      isplitl [HR]; iexact HR
      iexists Zs' ++ Zs₁, Ds' ++ Ds₁
      isplit
      · ipureintro
        have hZ' : ∀ t c₀, finOf Zs' t c₀ → finOf (Zs' ++ Zs₁) t c₀ := fun _ _ ⟨g, h⟩ => ⟨g, by simp [h]⟩
        have hZ₁ : ∀ t c₀, finOf Zs₁ t c₀ → finOf (Zs' ++ Zs₁) t c₀ := fun _ _ ⟨g, h⟩ => ⟨g, by simp [h]⟩
        have hD' : ∀ a ∈ Ds', a ∈ Ds' ++ Ds₁ := fun _ h => by simp [h]
        have hD₁ : ∀ a ∈ Ds₁, a ∈ Ds' ++ Ds₁ := fun _ h => by simp [h]
        have he : e.atom ∈ w.dead := hD _ hde
        refine ⟨fun t c₀ h => hZ' t c₀ (hZ t c₀ h), fun a h => hD' a (hDD a h),
          .cont (hD' _ (hDD _ hde)) (fun _ => ⟨R, hR.mono hZ₁ hD₁, fun v hv => (hw v hv (Islands.IWorld.dead_mono hv he)).1,
            (hw w le_rfl he).2⟩) (hrun'.mono hZ' hD')⟩
      · iexact HL
    · exact (ih (SubL.cont hp)).trans (IslandsG.upd_mono (payOut_map fun _ _ _ hD h =>
        .cont (hD _ hde) (fun h' => absurd h' hσ) h))
  | loan hm _ ih =>
    intro d₀ u hp
    exact (ih hp).trans (IslandsG.upd_mono (payOut_map fun _ _ _ _ h => .loan hm h))
  | shr _ ih =>
    intro d₀ u hp
    exact (ih hp).trans (IslandsG.upd_mono (payOut_map fun _ _ _ _ h => .shr h))
  | tup hi hu _ ih =>
    intro d₀ u hp
    exact (ih (SubL.fld hi hp)).trans (IslandsG.upd_mono (payOut_map fun _ _ _ _ h => .tup hi hu h))
  | con hj hu _ ih =>
    intro d₀ u hp
    exact (ih (SubL.cfld hj hp)).trans (IslandsG.upd_mono (payOut_map fun _ _ _ _ h => .con hj hu h))
  | box hk hy _ ih =>
    intro d₀ u hp
    exact (ih (SubL.deref hy hp)).trans (IslandsG.upd_mono (payOut_map fun _ _ _ _ h => .box hk hy h))
  | ref hk hy _ ih =>
    intro d₀ u hp
    exact (ih (SubL.deref hy hp)).trans (IslandsG.upd_mono (payOut_map fun _ _ _ _ h => .ref hk hy h))
  | key he' ha' _ ih =>
    intro d₀ u hp
    exact (pay_content (Val := Val) he').trans ((ih (SubL.content hp)).trans
      (IslandsG.upd_mono (payOut_map fun _ _ _ _ h => .key he' ha' h)))
  | own he' ha' hκ _ ih =>
    intro d₀ u hp
    exact (pay_content (Val := Val) he').trans ((ih (SubL.content hp)).trans
      (IslandsG.upd_mono (payOut_map fun _ _ _ _ h => .own he' ha' hκ h)))

end Pay

end BorrowCheck.BL.ResCore
