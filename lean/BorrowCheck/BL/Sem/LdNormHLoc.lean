module

public import BorrowCheck.BL.Sem.LdSplitHLoc
public import BorrowCheck.BL.Sem.LdWalkResLoc

@[expose] public noncomputable section

/-! L4, located: a segment of the walk starts by normalising its code over the head spine (`normH`) with the
    payload at its start; the payload then yields an unfolding of the normal code below the start's (`payA_resolve`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open ResCore
open Worlds (dead)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]

local notation "T" => tProp GF (LCode Loc K B)

attribute [local instance] IslandsG.fin_persistent

/-- The payload at the start of a segment, from an unfolding through the log in hand. -/
theorem payA_start {w : World} {τ σ R : Share CAtom K B} {ℓ : Loc} {Zs : SLog Loc K B} {Ds : List Atom}
    (hR : ResCore.Res (finOf Zs) (· ∈ Ds) (σ, ℓ) R) (hF : LeF LeHf w R τ) :
    now (· = w) ∗ evLog Zs Ds ⊢@{T} PayA w τ (σ, ℓ) (σ, ℓ) := by
  iintro ⟨#Hw, HE⟩
  unfold PayA PayR
  isplitl []; iexact Hw
  ileft; iexists Zs, Ds
  isplit
  · ipureintro; exact ⟨(R, ℓ), ⟨rfl, hR⟩, hF⟩
  isplitl [HE]; iexact HE
  iapply (nle_refl (GF := GF) (c := ((σ, ℓ) : LCode Loc K B))); iempintro

variable [Mem GF Loc Val B] [IslandsExTok GF] [LeafI GF K] [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [IslandsIdxUA GF (LCode Loc K B) interpI] [IslandsIdxA GF (LCode Loc K B) interpI] [IslandsFin GF (LCode Loc K B) interpI]

/-- THE SEGMENT'S NORMALISATION at a type not hollow, unguarded or seated. -/
theorem normH {w : World} {τ : Share CAtom K B} (hT : τ.hollow (dead w) = false) {u : LCode Loc K B}
    {σ : Share CAtom K B} {ℓ : Loc} (g : Option ℚ) :
    PayA w τ u (σ, ℓ) ∗ PosR (Val := Val) g σ ℓ ⊢@{T} upd (interp := interpI (Val := Val)) iprop(∃ (σ₀ : Share CAtom K B) (Zs : SLog Loc K B)
      (Ds : List Atom), ⌜same (finOf Zs) (· ∈ Ds) (σ, ℓ) (σ₀, ℓ) ∧ HeadG w false σ₀⌝ ∧
        (evLog Zs Ds ∗ PayA w τ u (σ₀, ℓ) ∗ PosR (Val := Val) g σ₀ ℓ)) := by
  cases g with
  | none =>
    iintro ⟨HA, HP⟩
    imod (IslandsIdxUA.normUA (c := ((σ, ℓ) : LCode Loc K B)) (PayA w τ u) (fun v c => HeadG v false c.1)
      (rawI_headUA_split hT)) $$ [HA HP] with ⟨%c₀, %Zs, %Ds, %hs, HE, #HG, HA, HP⟩
    · isplitl [HA]; iexact HA; iapply (show PosR (Val := Val) none σ ℓ ⊢@{T} interpI (σ, ℓ) from .rfl); iexact HP
    obtain ⟨σ₀, ℓ₀⟩ := c₀
    have e₀ : ℓ = ℓ₀ := same_loc hs
    subst e₀
    unfold PayA
    icases HA with ⟨#Hw, HA'⟩
    ihave %hg := (now_sep_now (GF := GF) (Loc := Loc) (K := K) (B := B)).trans
      (now_elim (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF) (ν := fun v => v = w ∧ HeadG v false σ₀)
        fun _ ⟨e, h⟩ => e ▸ h) $$ [Hw HG]
    · isplitl []; iexact Hw; iexact HG
    imodintro
    iexists σ₀, Zs, Ds
    isplit; ipureintro; exact ⟨hs, hg⟩
    isplitl [HE]; iexact HE
    isplitl [HA']
    · isplitl []; iexact Hw; iexact HA'
    iapply (show interpI (σ₀, ℓ) ⊢@{T} PosR (Val := Val) none σ₀ ℓ from .rfl); iexact HP
  | some l =>
    iintro ⟨HA, HP⟩
    imod (IslandsIdxA.normSUA (c := ((σ, ℓ) : LCode Loc K B)) (PayA w τ u) (fun v c => HeadG v false c.1)
      (rawI_headSUA_split hT l)) $$ [HA HP] with ⟨%c₀, %Zs, %Ds, %hs, HE, #HG, HA, HP⟩
    · isplitl [HA]; iexact HA; iapply (show PosR (Val := Val) (some l) σ ℓ ⊢@{T} SeatR l σ ℓ from .rfl); iexact HP
    obtain ⟨σ₀, ℓ₀⟩ := c₀
    have e₀ : ℓ = ℓ₀ := same_loc hs
    subst e₀
    unfold PayA
    icases HA with ⟨#Hw, HA'⟩
    ihave %hg := (now_sep_now (GF := GF) (Loc := Loc) (K := K) (B := B)).trans
      (now_elim (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF) (ν := fun v => v = w ∧ HeadG v false σ₀)
        fun _ ⟨e, h⟩ => e ▸ h) $$ [Hw HG]
    · isplitl []; iexact Hw; iexact HG
    imodintro
    iexists σ₀, Zs, Ds
    isplit; ipureintro; exact ⟨hs, hg⟩
    isplitl [HE]; iexact HE
    isplitl [HA']
    · isplitl []; iexact Hw; iexact HA'
    iapply (show SeatR (Val := Val) l σ₀ ℓ ⊢@{T} PosR (Val := Val) (some l) σ₀ ℓ from .rfl); iexact HP

/-- THE PAYLOAD RESOLVED: an unfolding of the normal code below the start's, at a single-valued log grown from the
    logs in hand. -/
theorem payA_resolve {w : World} {τ R : Share CAtom K B} {u c : LCode Loc K B} {Zs Zs₁ : SLog Loc K B}
    {Ds Ds₁ : List Atom} (hu : ResCore.Res (finOf Zs) (· ∈ Ds) u R) :
    now (· = w) ∗ evLog Zs Ds ∗ evLog Zs₁ Ds₁ ∗ PayA w τ u c ⊢@{T} upd (interp := interpI (Val := Val)) iprop(∃ (Zs' : SLog Loc K B)
      (Ds' : List Atom) (R₀ : Share CAtom K B),
      ⌜FunL (finOf Zs') ∧ (∀ x, x ∈ Zs ++ Zs₁ → x ∈ Zs') ∧ (∀ m, m ∈ Ds ++ Ds₁ → m ∈ Ds') ∧
        (∀ m ∈ Ds', m ∈ w.dead) ∧ ResCore.Res (finOf Zs') (· ∈ Ds') c R₀ ∧ ∀ v, w ≤ v → v ⊩ R₀ ≤ₕ R⌝ ∧
      evLog Zs' Ds') := by
  have : ∀ (Z : SLog Loc K B) (D : List Atom), Persistent (evLog (GF := GF) Z D : T) := fun _ _ => by
    unfold evLog evFin; infer_instance
  unfold PayA PayR Incon NLe
  iintro ⟨#Hw, #HE, #HE₁, -, (⟨%Zs₃, %Ds₃, %_hr, #_HE₃, %Zs₄, %Ds₄, #HE₄, #HU⟩ | ⟨⟨%Zi, %Di, %hn, #HEi⟩, HTr⟩)⟩
  · ihave %hU := fact_now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) (φ := fun v => IslandsI.UnfLe (finOf Zs₄) (· ∈ Ds₄) v c u) $$ [Hw HU]
    · isplitl []; iexact Hw; iexact HU
    ihave #HE' := (ResCore.evLog_app (GF := GF) (C := LCode Loc K B)) $$ [HE HE₁]
    · isplitl []; iexact HE; iexact HE₁
    ihave #HE' := (ResCore.evLog_app (GF := GF) (C := LCode Loc K B)) $$ [HE' HE₄]
    · isplitl []; iexact HE'; iexact HE₄
    ihave %hd := evLog_deads_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) $$ [Hw HE']
    · isplitl []; iexact Hw; iexact HE'
    imod (ResCore.evLog_fun (GF := GF) (interp := interpI) (C := LCode Loc K B)) $$ HE' with #Hf
    ihave %hfun := (now_elim (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF) fun _ h => h) $$ Hf
    let L : Slot → LCode Loc K B → Prop := finOf (Zs ++ Zs₁ ++ Zs₄)
    let D : Atom → Prop := (· ∈ Ds ++ Ds₁ ++ Ds₄)
    have hRu : Islands2.Codes.unf (W := World) L D u (R, u.2) :=
      ⟨rfl, ResF.mono (fun _ _ ⟨f, hf⟩ => ⟨f, List.mem_append_left _ (List.mem_append_left _ hf)⟩)
        (fun _ h => List.mem_append_left _ (List.mem_append_left _ h)) hu⟩
    obtain ⟨⟨R₀, ℓ₀⟩, ⟨hl₀, hR₀⟩, hle⟩ := hU L D (fun _ _ ⟨f, hf⟩ => ⟨f, List.mem_append_right _ hf⟩) hfun
      (fun _ h => List.mem_append_right _ h) hd _ hRu
    imodintro
    iexists Zs ++ Zs₁ ++ Zs₄, Ds ++ Ds₁ ++ Ds₄, R₀
    isplit
    · ipureintro
      exact ⟨hfun, fun _ h => List.mem_append_left _ h, fun _ h => List.mem_append_left _ h, hd, hR₀,
        fun v hv => (hle v hv).2⟩
    · iexact HE'
  · imod (ResCore.evLog_fun (GF := GF) (interp := interpI) (C := LCode Loc K B)) $$ HEi with #Hf
    ihave %hfun := (now_elim (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF) fun _ h => h) $$ Hf
    exact (hn hfun).elim

end BorrowCheck.BL.RawI
