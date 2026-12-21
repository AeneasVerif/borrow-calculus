module

public import BorrowCheck.BL.Typing.FieldsI
public import BorrowCheck.BL.Typing.Invariants
public import BorrowCheck.BL.Typing.InvFormed
public import BorrowCheck.BL.Typing.InvWf
public import BorrowCheck.BL.Typing.InvShape
public import BorrowCheck.BL.Typing.CrossedPL
public import BorrowCheck.BL.Sem.NoBusyLoc
public import BorrowCheck.BL.Sem.FocusOI
public import BorrowCheck.BL.Sem.ResOwnerI
public import BorrowCheck.BL.Sem.OpenAdtI
public import BorrowCheck.BL.Sem.ForgetI
public import BorrowCheck.BL.Sem.CellLoc
public import BorrowCheck.BL.Spec.InterpSubst

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: the reorganisations on the new stack, one lemma per field of `ReorgLawsI`. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI BorrowCheck.BL.Timed
open BorrowCheck.PL.Logic (PLHeapGS WpGS)
open Iris Iris.BI
open LftCtx (kill)

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env} {η : String → PLoc} {ι ι' : Interp CAtom} {F : Iface}
  {J : tProp GF CI}

/-! ## Environments -/

theorem shapes_of_forall₂ {R : Ty → Ty → Prop} (hR : ∀ τ τ', R τ τ' → τ'.shape = τ.shape)
    {l l' : List (String × Ty)} (h : List.Forall₂ (fun p p' => p.1 = p'.1 ∧ R p.2 p'.2) l l') :
    ∀ x τ', (x, τ') ∈ l' → ∃ τ, (x, τ) ∈ l ∧ τ'.shape = τ.shape := fun x τ' hm => by
  obtain ⟨⟨y, τ⟩, hy, e, hr⟩ := Inv.forall₂_mem h hm
  cases e
  exact ⟨τ, hy, hR _ _ hr⟩

theorem envOwnI_stable : ∀ {l : List (String × Ty)}, Stable (envOwnI GF D η ι ⟨l⟩)
  | [] => stable_emp
  | _ :: _ => stable_sep (ownI_stable _ _) envOwnI_stable

theorem envOwnI_nil : envOwnI GF D η ι ⟨[]⟩ = emp := rfl

theorem envOwnI_noBusy : ∀ {l : List (String × Ty)}, NoBusyT (envOwnI GF D η ι ⟨l⟩)
  | [] => only_emp.2
  | _ :: _ => noBusyT_sep RawI.ownI_noBusy envOwnI_noBusy

/-- Each place passes to a larger type, under a persistent family of orders. -/
theorem envOwnI_rel {Φ : tProp GF CI} [Persistent Φ] [Affine Φ] {R : Ty → Ty → Prop}
    (hR : ∀ τ τ' ℓ, R τ τ' → Φ ⊢ leF (shareIn ι τ, ℓ) (shareIn ι' τ', ℓ)) :
    ∀ {l l' : List (String × Ty)}, List.Forall₂ (fun p p' => p.1 = p'.1 ∧ R p.2 p'.2) l l' →
      Φ ∗ envOwnI GF D η ι ⟨l⟩ ⊢ envOwnI GF D η ι' ⟨l'⟩
  | [], [], .nil => by rw [envOwnI_nil, envOwnI_nil]; exact sep_elim_right
  | (x, τ) :: l, (x', τ') :: l', .cons ⟨e, hr⟩ h => by
    simp only at e
    subst e
    exact (sep_mono_left persistent_sep_dup_mp).trans <| sep_sep_sep_comm.mp.trans <|
      sep_mono ((sep_mono_left (hR τ τ' (η x) hr)).trans (sub (GF := GF))) (envOwnI_rel hR h)

/-- Each place is ready for the death of `A` through a log held, under a persistent family of settlements: each
    place's log, concatenated (C26). -/
theorem envOwnI_readyX {Φ : tProp GF CI} [Persistent Φ] [Affine Φ] {A : Finset Atom} {Q : Ty → Prop}
    (hQ : ∀ τ ℓ, Q τ → Φ ⊢ settledAfter A (shareIn ι τ, ℓ)) :
    ∀ {l : List (String × Ty)}, (∀ p ∈ l, Q p.2) →
      Φ ∗ envOwnI GF D η ι ⟨l⟩ ⊢ ∃ Zs, evFin Zs ∗ readyX A Zs (envOwnI GF D η ι ⟨l⟩)
  | [], _ => sep_elim_right.trans (only_emp.mpr.trans ready_evReady)
  | (x, τ) :: _, h =>
    (sep_mono_left persistent_sep_dup_mp).trans <| sep_sep_sep_comm.mp.trans <|
      (sep_mono ((sep_mono_left (hQ τ (η x) (h _ List.mem_cons_self))).trans (ready_ownX (GF := GF) A))
        (envOwnI_readyX hQ fun p hp => h p (List.mem_cons_of_mem _ hp))).trans evReady_sep

theorem envOwnI_congr (h : ∀ p ∈ Ω.bindings, shareIn ι p.2 = shareIn ι' p.2) :
    envOwnI GF D η ι Ω = envOwnI GF D η ι' Ω := by
  obtain ⟨l⟩ := Ω
  induction l with
  | nil => exact envOwnI_nil.trans envOwnI_nil.symm
  | cons p l ih =>
    show iprop(RawI.ownI (shareIn ι p.2) (η p.1) ∗ envOwnI GF D η ι ⟨l⟩) =
      iprop(RawI.ownI (shareIn ι' p.2) (η p.1) ∗ envOwnI GF D η ι' ⟨l⟩)
    rw [h p List.mem_cons_self, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]

theorem envOwnI_map {f : Ty → Ty} (h : ∀ τ, shareIn ι' (f τ) = shareIn ι τ) :
    envOwnI GF D η ι' ⟨Ω.bindings.map fun (x, τ) => (x, f τ)⟩ = envOwnI GF D η ι Ω := by
  obtain ⟨l⟩ := Ω
  induction l with
  | nil => exact envOwnI_nil.trans envOwnI_nil.symm
  | cons p l ih =>
    show iprop(RawI.ownI (shareIn ι' (f p.2)) (η p.1) ∗ envOwnI GF D η ι' ⟨l.map fun (x, τ) => (x, f τ)⟩) =
      iprop(RawI.ownI (shareIn ι p.2) (η p.1) ∗ envOwnI GF D η ι ⟨l⟩)
    rw [h, ih]

theorem forall₂_and_wf {R : Ty → Ty → Prop} {P : Ty → Prop} : ∀ {l l' : List (String × Ty)},
    List.Forall₂ (fun p p' => p.1 = p'.1 ∧ R p.2 p'.2) l l' → (∀ x τ, (x, τ) ∈ l → P τ) →
    List.Forall₂ (fun p p' => p.1 = p'.1 ∧ (R p.2 p'.2 ∧ P p.2)) l l'
  | [], [], .nil, _ => .nil
  | (x, τ) :: _, _ :: _, .cons ⟨e, hr⟩ h, hP =>
    .cons ⟨e, hr, hP x τ (List.mem_cons_self ..)⟩ (forall₂_and_wf h fun y υ hy => hP y υ (List.mem_cons_of_mem _ hy))

theorem subtype_forall₂ : ∀ {l l' : List (String × Ty)}, Env.Subtype D Δ Γ ⟨l⟩ ⟨l'⟩ →
    List.Forall₂ (fun p p' => p.1 = p'.1 ∧ Subtype D Δ Γ ∅ p.2 p'.2) l l'
  | [], [], _ => .nil
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [Env.Subtype] at h
    exact .cons ⟨h.1, h.2.1⟩ (subtype_forall₂ h.2.2)
  | [], _ :: _, h => by simp [Env.Subtype] at h
  | _ :: _, [], h => by simp [Env.Subtype] at h

theorem relabel_substNamingI {σ : Lifetime → Lifetime} (hσ : Function.Injective σ) :
    ({ ι with lft := substNaming σ ι.lft } : Interp CAtom).relabel σ = ι := by
  cases ι
  simp only [Interp.relabel, Interp.mk.injEq, and_true]
  funext a
  exact substNaming_map hσ a

/-- The end of a reorganisation: the clock reached, the interface kept. -/
theorem reorg_done {X : Interp CAtom → tProp GF CI} (hk : F.Keeps ι ι') :
    ClG ι' F Γ' (X ι') ⊢ |==> ∃ ι'', ⌜F.Keeps ι ι''⌝ ∗ ClG ι'' F Γ' (X ι'') := by
  iintro H
  imodintro
  iexists ι'
  isplitr
  · ipureintro; exact hk
  · iexact H

/-- The registry of an environment and a frame, as a function of the interpretation. -/
abbrev envX (η : String → PLoc) (Ω : Env) (J : tProp GF CI) : Interp CAtom → tProp GF CI :=
  fun ι => iprop(envOwnI GF D η ι Ω ∗ J)

/-! ## The fields -/

theorem reorgI_refl : SemReorgI GF D Δ Γ Ω Γ Ω :=
  ⟨fun _ τ hm => ⟨τ, hm, rfl⟩, fun η _ _ _ J _ _ _ => reorg_done (X := envX η Ω J) .refl⟩

theorem reorgI_trans (hD : D.WellFormed) {Γ₁ : LftCtx} {Ω₁ : Env} (a : Reorg D Δ Γ Ω Γ₁ Ω₁) (_ : Reorg D Δ Γ₁ Ω₁ Γ' Ω')
    (iha : SemReorgI GF D Δ Γ Ω Γ₁ Ω₁) (ihb : SemReorgI GF D Δ Γ₁ Ω₁ Γ' Ω') : SemReorgI GF D Δ Γ Ω Γ' Ω' := by
  refine ⟨fun x τ' hm => let ⟨τ₁, h₁, e₁⟩ := ihb.1 x τ' hm; let ⟨τ, h, e⟩ := iha.1 x τ₁ h₁; ⟨τ, h, e₁.trans e⟩, fun η σ ι F J hA hJ hok => ?_⟩
  iintro H
  imod (iha.2 η σ ι F J hA hJ hok) $$ H with ⟨%ι₁, %hk₁, H⟩
  imod (ihb.2 η σ ι₁ F J (hA.keeps hk₁) hJ ⟨Inv.reorg_valid a hok.1, Inv.reorg_formed hD a hok.2.2, Inv.reorg_wf hD a hok.2.2⟩) $$ H with ⟨%ι₂, %hk₂, H⟩
  iapply (reorg_done (X := envX η Ω' J) (hk₁.trans hk₂))
  iexact H

theorem reorgI_equiv (h₁ : LftCtx.Le Γ Γ') (h₂ : LftCtx.Le Γ' Γ) : SemReorgI GF D Δ Γ Ω Γ' Ω :=
  ⟨fun _ τ hm => ⟨τ, hm, rfl⟩, fun η _ _ _ J _ _ _ => (clG_equiv h₁ h₂).trans (reorg_done (X := envX η Ω J) .refl)⟩

theorem reorgI_addConstraint {α β : Lifetime} (hα : LftLive Γ α) (hβ : LftLive Γ β) :
    SemReorgI GF D Δ Γ Ω (Γ.addConstraint ⟨α, β⟩) Ω := by
  refine ⟨fun _ τ hm => ⟨τ, hm, rfl⟩, fun η _ ι F J _ hJ _ => ?_⟩
  obtain ⟨l⟩ := Ω
  exact (clG_constrainS hα hβ (stable_sep envOwnI_stable hJ.1)).trans
    ((BIUpdate.mono (reorg_done (X := envX η ⟨l⟩ J) .refl)).trans BIUpdate.trans)

theorem reorgI_subtype (ts : TypeSound D) (hs : Env.Subtype D Δ Γ Ω Ω') (_ : Env.ValidLifetimes Γ Ω') :
    SemReorgI GF D Δ Γ Ω Γ Ω' := by
  obtain ⟨l⟩ := Ω
  obtain ⟨l'⟩ := Ω'
  refine ⟨shapes_of_forall₂ (fun _ _ h => h.toShape.symm) (subtype_forall₂ hs), fun η _ ι F J hA _ hok => ?_⟩
  exact (clG_subtype ts hA).trans <| (clG_mono (sep_assoc.mpr.trans (sep_mono_left
    (envOwnI_rel (R := fun τ τ' => Subtype D Δ Γ ∅ τ τ' ∧ τ.WellFormed D Δ)
      (fun τ τ' ℓ h => (intuitionistically_elim.trans (forall_elim (τ, τ', ℓ))).trans
      (pure_imp_elim h)) (forall₂_and_wf (subtype_forall₂ hs) fun x τ h => hok.wf x τ h))))).trans (reorg_done (X := envX η ⟨l'⟩ J) .refl)

theorem reorgI_endLifetimes [RdIEmpty GF CI] (ts : TypeSound D) {Α : Finset Lifetime} (hno : NoOutliveFrozen Γ Α)
    (hend : Env.Endable D Δ (kill Γ Α) Ω) (hel : Env.EndLifetimes D (kill Γ Α) Ω Ω') (e : Γ' = kill Γ Α) :
    SemReorgI GF D Δ Γ Ω Γ' Ω' := by
  subst e
  obtain ⟨l⟩ := Ω
  obtain ⟨l'⟩ := Ω'
  refine ⟨shapes_of_forall₂ (fun _ _ h => Ty.EndLifetimes.shape h) hel, fun η _ ι F J hA hJ hok => ?_⟩
  let l'map : List (Ty × PLoc) := l.map fun p => (p.2, η p.1)
  have heq : envOwnI GF D η ι ⟨l⟩ ⊣⊢@{tProp GF CI}
      [∗list] p ∈ l'map, RawI.ownI (GF := GF) (shareIn ι p.1) p.2 :=
    bigSepL_map_eq (fun p : String × Ty => (p.2, η p.1)) (fun q => RawI.ownI (GF := GF) (shareIn ι q.1) q.2) l
  have hl : ∀ p ∈ l'map, Ty.Endable D Δ (kill Γ Α) p.1 ∧ p.1.WellFormed D Δ := by
    intro p hp
    obtain ⟨⟨x, τ⟩, hmem, rfl⟩ := List.mem_map.mp hp
    exact ⟨hend x τ hmem, hok.wf x τ hmem⟩
  have h₄ : iprop(□ (∀ (x : Ty × Ty × PLoc), ⌜Ty.EndLifetimes D (kill Γ Α) x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ →
      leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2)) ∗ envOwnI GF D η ι ⟨l⟩) ⊢ envOwnI GF D η ι ⟨l'⟩ :=
    envOwnI_rel (R := fun τ τ' => Ty.EndLifetimes D (kill Γ Α) τ τ' ∧ τ.WellFormed D Δ)
      (fun τ τ' ℓ h => (intuitionistically_elim.trans (forall_elim (τ, τ', ℓ))).trans (pure_imp_elim h))
      (forall₂_and_wf hel fun x τ h => hok.wf x τ h)
  iintro HCl
  ihave HCl := clG_mono (sep_mono_left heq.1) $$ HCl
  imod (clG_endList (GF := GF) (Loc := PLoc) (Val := PL.Value) (interpL := interpI) ts hA hno hJ l'map hl)
    $$ HCl with HCl
  ihave HCl := clG_mono (sep_mono_left heq.2) $$ HCl
  ihave HCl := clG_endLft (GF := GF) (ι := ι) (F := F) (Γ := kill Γ Α)
    (PL := iprop(envOwnI GF D η ι ⟨l⟩ ∗ J)) ts hA $$ HCl
  ihave HCl := clG_mono (sep_assoc.mpr.trans (sep_mono_left h₄)) $$ HCl
  iapply (reorg_done (X := envX η ⟨l'⟩ J) .refl)
  iexact HCl

theorem reorgI_freshLifetime {α : Lifetime} (hα : α ∉ Γ) : SemReorgI GF D Δ Γ Ω (Γ.addLive α) Ω := by
  refine ⟨fun _ τ hm => ⟨τ, hm, rfl⟩, fun η _ ι F J _ _ hok => ?_⟩
  refine (clG_freshK hα).trans ((BIUpdate.mono ?_).trans BIUpdate.trans)
  iintro ⟨%a, %hk, H⟩
  iapply (reorg_done (X := envX η Ω J) hk)
  simp only [envX]
  rw [envOwnI_congr (ι' := ι) fun p hp => shareIn_lft_congr_all (Function.update_of_ne (by simp) _ _)
    fun β hβ => Function.update_of_ne (fun e => hα (by
      obtain rfl := Option.some_inj.mp e
      exact Ty.lifetimes_of_validLifetimes (hok.1 p.1 p.2 hp) _ hβ)) _ _]
  iexact H

theorem reorgI_collapseLifetimes {σ : Lifetime → Lifetime} {α β : Lifetime} (hmap : σ α = β)
    (heq : LftEq Γ (some α) (some β)) (hfr : α ∉ Γ.frozen) (hfix : ∀ α' ≠ α, σ α' = α') :
    SemReorgI GF D Δ Γ Ω (LftCtx.substLifetimes σ Γ) (Env.substLifetimes σ Ω) := by
  refine ⟨fun x τ' hm => ?_, fun η _ ι F J _ _ _ => ?_⟩
  · obtain ⟨⟨y, τ⟩, hm₀, e⟩ := List.mem_map.mp hm
    cases e
    exact ⟨τ, hm₀, Ty.shape_substLifetimes _ _⟩
  obtain ⟨l⟩ := Ω
  have hrel : List.Forall₂ (fun p p' => p.1 = p'.1 ∧ p'.2 = p.2.substLifetimes σ) l
      (l.map fun (x, τ) => (x, τ.substLifetimes σ)) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl⟩)
  have h₂ := envOwnI_rel (GF := GF) (D := D) (η := η) (ι := ι) (ι' := { ι with lft := collapseNaming α β ι.lft })
    (Φ := iprop(□ (∀ (x : Ty × PLoc), leF (shareIn ι x.1, x.2)
      (shareIn { ι with lft := collapseNaming α β ι.lft } (x.1.substLifetimes σ), x.2))))
    (R := fun τ τ' => τ' = τ.substLifetimes σ)
    (fun τ τ' ℓ h => by subst h; exact intuitionistically_elim.trans (forall_elim (τ, ℓ))) hrel
  refine (clG_collapse_le hmap heq hfix).trans <| (clG_mono (sep_assoc.mpr.trans (sep_mono_left h₂))).trans <|
    (clG_collapseK hmap heq hfr hfix).trans <| (BIUpdate.mono ?_).trans BIUpdate.trans
  iintro ⟨%hk, H⟩
  iapply (reorg_done (X := envX η (Env.substLifetimes σ ⟨l⟩) J) hk)
  simp only [envX, Env.substLifetimes]
  iexact H

theorem reorgI_eliminateLifetime {α : Lifetime} (hfr : α ∉ Γ.frozen) (hα : α ∉ Ω.lifetimes)
    (hΓ : Γ' = Γ.remove α)
    (hcons : ∀ β γ : Lifetime, β ≠ α → γ ≠ α →
      LftLe Γ (some β) (some γ) → LftLe Γ' (some β) (some γ)) :
    SemReorgI GF D Δ Γ Ω Γ' Ω := by
  subst hΓ
  refine ⟨fun _ τ hm => ⟨τ, hm, rfl⟩, fun η _ ι F J _ _ _ => ?_⟩
  refine (clG_eliminateK hfr hcons).trans ((BIUpdate.mono ?_).trans BIUpdate.trans)
  iintro ⟨%hk, H⟩
  iapply (reorg_done (X := envX η Ω J) hk)
  simp only [envX]
  rw [envOwnI_congr (ι' := ι) fun p hp => shareIn_lft_congr_all (elimNaming_none (α := α))
    fun β hβ => elimNaming_of_ne (α := α) fun e => hα (Inv.mem_envLifetimes_iff.mpr ⟨p, hp, e ▸ hβ⟩)]
  iexact H

theorem reorgI_substLifetimes {σ : Lifetime → Lifetime} (hinj : Function.Injective σ)
    (hf : ∀ α ∈ Γ.frozen, σ α = α) (hΓ : LftCtx.substLifetimes σ Γ = Γ') (hΩ : Env.substLifetimes σ Ω = Ω') :
    SemReorgI GF D Δ Γ Ω Γ' Ω' := by
  subst hΓ hΩ
  refine ⟨fun x τ' hm => ?_, fun η _ ι F J _ _ _ => ?_⟩
  · obtain ⟨⟨y, τ⟩, hm₀, e⟩ := List.mem_map.mp hm
    cases e
    exact ⟨τ, hm₀, Ty.shape_substLifetimes _ _⟩
  refine (clG_substK hinj hf).trans ?_
  iintro ⟨%hk, H⟩
  iapply (reorg_done (X := envX η (Env.substLifetimes σ Ω) J) hk)
  simp only [envX]
  rw [show envOwnI GF D η { ι with lft := substNaming σ ι.lft } (Env.substLifetimes σ Ω) =
      envOwnI GF D η ι Ω from envOwnI_map fun τ => by
        rw [shareIn_substLifetimes_all, relabel_substNamingI hinj]]
  iexact H

/-! ## Share-level mutable focus (polymorphic in fresh existential lifetime extensions) -/

section FocusShare

local notation "T" => tProp GF CI

/-- Extract `openable (ι.lft (some α)).atom` from `Lives ι Γ`. -/
theorem lives_openable {Γ : LftCtx} {α : Lifetime} (hα : LftLive Γ α) :
    Lives (GF := GF) (C := CI) ι Γ ⊢@{T} Timed.openable (ι.lft (some α)).atom := by
  unfold Lives
  iintro ⟨#H, -⟩
  iapply H; ipureintro; exact hα

/-- Extract `alive (ι.lft (some α)).atom` from `Lives ι Γ`. -/
theorem lives_alive {Γ : LftCtx} {α : Lifetime} (hα : LftLive Γ α) :
    Lives (GF := GF) (C := CI) ι Γ ⊢@{T} Timed.alive (ι.lft (some α)).atom :=
  (lives_openable hα).trans Timed.openable_alive

/-- Extract `†(ι.lft a).atom` from `Lives ι Γ`. -/
theorem lives_dead {Γ : LftCtx} {a : Option Lifetime} (ha : LftDead Γ a) :
    Lives (GF := GF) (C := CI) ι Γ ⊢@{T} †(ι.lft a).atom := by
  unfold Lives
  iintro ⟨-, #H⟩
  iapply H; ipureintro; exact ha

private theorem mem_lifetimes_of_mem_list {τ : Ty} {τs : List Ty} (h : τ ∈ τs) {α : Lifetime}
    (hα : α ∈ τ.lifetimes) : α ∈ Tys.lifetimes τs := by
  induction τs with
  | nil => cases h
  | cons υ τs ih =>
    simp only [Tys.lifetimes, List.foldl_cons]
    have hfold : ∀ (acc : Finset Lifetime) (l : List Ty),
        acc ⊆ l.foldl (fun s t => s ∪ t.lifetimes) acc := by
      intro acc l
      induction l generalizing acc with
      | nil => exact Finset.Subset.refl _
      | cons t ts iht => exact Finset.subset_union_left.trans (iht _)
    have hfold_sub : ∀ (a b : Finset Lifetime) (l : List Ty),
        a ⊆ b → l.foldl (fun s t => s ∪ t.lifetimes) a ⊆ l.foldl (fun s t => s ∪ t.lifetimes) b := by
      intro a b l hab
      induction l generalizing a b with
      | nil => exact hab
      | cons t ts iht => exact iht _ _ (Finset.union_subset_union_left hab)
    rcases List.mem_cons.1 h with rfl | h'
    · exact hfold (∅ ∪ τ.lifetimes) τs (Finset.mem_union_right _ hα)
    · exact hfold_sub ∅ (∅ ∪ υ.lifetimes) τs (Finset.empty_subset _) (ih h')

private theorem ty_write_nil_inv {τ τn τo : Ty} (h : Ty.Write τ [] τn τo) : τo = τn := by
  cases h <;> simp_all

private theorem ty_write_box_inv {τ τn τo : Ty} {Pi : PathElems}
    (h : Ty.Write (.box τ) (.deref :: Pi) τn τo) :
    ∃ τ₁, τo = .box τ₁ ∧ Ty.Write τ Pi τn τ₁ := by
  cases h with
  | derefBox e₁ e₂ e₃ hw => cases e₁; cases e₂; exact ⟨_, e₃, hw⟩
  | _ => simp_all

private theorem ty_write_mutBorrow_inv {α : Option LftVar} {τ_p τ_c τn τo : Ty} {Pi : PathElems}
    (h : Ty.Write (.mutBorrow α τ_p τ_c) (.deref :: Pi) τn τo) :
    ∃ τ₁, τo = .mutBorrow α τ_p τ₁ ∧ Ty.Write τ_c Pi τn τ₁ := by
  cases h with
  | mutBorrow e₁ e₂ e₃ hw => cases e₁; cases e₂; exact ⟨_, e₃, hw⟩
  | _ => simp_all

private theorem ty_write_mutLoan_inv {α : Option LftVar} {τ τn τo : Ty} {Pi : PathElems}
    (h : Ty.Write (.mutLoan α τ) (.loan :: Pi) τn τo) :
    ∃ τ₁, τo = .mutLoan α τ₁ ∧ Ty.Write τ Pi τn τ₁ := by
  cases h with
  | mutLoan e₁ e₂ e₃ hw => cases e₁; cases e₂; exact ⟨_, e₃, hw⟩
  | _ => simp_all

private theorem ty_write_resLoan_inv {α β : Option LftVar} {τ_p τ_c τ_f τn τo : Ty} {Pi : PathElems}
    (h : Ty.Write (.resLoan α τ_p τ_c β τ_f) (.loan :: Pi) τn τo) :
    ∃ τ₁, τo = .resLoan α τ_p τ₁ β τ_f ∧ Ty.Write τ_c Pi τn τ₁ := by
  cases h with
  | resLoan e₁ e₂ e₃ hw => cases e₁; cases e₂; exact ⟨_, e₃, hw⟩
  | _ => simp_all

private theorem ty_write_tuple_inv {τs : List Ty} {i : Nat} {Pi : PathElems} {τn τo : Ty}
    (hi : i < τs.length) (h : Ty.Write (.tuple τs) (.field i :: Pi) τn τo) :
    ∃ τ₁, τo = .tuple (τs.set i τ₁) ∧ Ty.Write τs[i] Pi τn τ₁ := by
  cases h with
  | fieldTuple e₁ e₂ e₃ e₄ hw =>
    cases e₁; cases e₃
    rw [List.getElem?_eq_getElem hi] at e₂
    cases e₂
    exact ⟨_, e₄, hw⟩
  | _ => simp_all

private theorem ty_write_cons_inv {T_name : String} {n : Nat} {τs υs : List Ty} {f : Nat} {Pi : PathElems}
    {τn τo : Ty} (hf : f < υs.length) (h : Ty.Write (.cons T_name n τs υs) (.field f :: Pi) τn τo) :
    ∃ υ₁, τo = .cons T_name n τs (υs.set f υ₁) ∧ Ty.Write υs[f] Pi τn υ₁ := by
  cases h with
  | fieldCons e₁ e₂ e₃ e₄ hw =>
    cases e₁; cases e₃
    rw [List.getElem?_eq_getElem hf] at e₂
    cases e₂
    exact ⟨_, e₄, hw⟩
  | _ => simp_all

private theorem liftI_sepI {A B : IProp GF} : Timed.liftI iprop(A ∗ B) ⊣⊢@{T} Timed.liftI A ∗ Timed.liftI B :=
  Timed.liftI_sep

private theorem noBusyOnly_elim {P : T} : IslandsI.noBusyOnly P ⊢@{T} P := Timed.only_elim

private theorem holeQ_elim_any {l : ℚ} {ℓ : PLoc} {P : T} : RawI.HoleQ l ℓ P ⊢@{T} P :=
  (RawI.holeQ_elim (φ := fun _ => True) (g := none) (.inl trivial)).trans IslandsI.quietBy_elim

private theorem stable_forall_t {α : Sort _} {Φ : α → T} (h : ∀ a, Stable (Φ a)) :
    Stable iprop(∀ a, Φ a) := fun w f =>
  hence_intro_at fun _ hv =>
    (forall_at₂.mp.trans (forall_mono fun a => (at₂ (h a) w f).trans (hence_at_le hv))).trans forall_at₂.mpr

private theorem hence_of_stable {A B : T} (hA : Stable A) (h : A ⊢@{T} B) : A ⊢@{T} Timed.hence B :=
  hA.trans (Timed.hence_mono h)

private theorem hence_elimT {P : T} : Timed.hence P ⊢@{T} P := Timed.hence_elim

private theorem leF_stable {c p : CI} : Stable (leF (GF := GF) c p) := stable_fact

private theorem leS_stable {σ τ : Share CAtom BCK BC.Shape} : Stable (leS (GF := GF) (Loc := PLoc) σ τ) := stable_fact

private theorem claim_stable {s : SlotL} {p : CI} : Stable (IslandsI.Claim (GF := GF) s p) := stable_lift

private theorem whnfN_owner_of_alive_incl {C P U : Share CAtom BCK BC.Shape} {a t : CAtom} :
    Timed.alive a.atom ∗ Timed.incl a.atom t.atom ⊢@{T}
      whnfN (GF := GF) (Loc := PLoc) (.life (.edit C P) a (.life .none t U)) := by
  unfold Timed.alive Timed.incl whnfN
  refine now_sep_now.trans (now_mono fun v ⟨hal, hincl⟩ => ⟨.inl (alive_iff.1 hal), ?_⟩)
  simp only [Share.OwnerGap, Share.silent, alive_iff.1 (fun hd => hal (v.dead_down hincl hd)),
    Bool.not_false, Bool.true_or, Bool.true_eq_false, and_false, not_false_eq_true]

private theorem now_monoT {ν μ} (h : ∀ w, ν w → μ w) : (Timed.now ν : T) ⊢@{T} Timed.now μ :=
  Timed.now_mono h

private theorem holeB_stable {a : CAtom} {C P : Share CAtom BCK BC.Shape} {L : Layout BC.Shape}
    {ℓ : PLoc} {l : ℚ} : Stable (HoleB (GF := GF) a C P L ℓ l) := by
  unfold HoleB
  exact stable_sep stable_liftI (stable_sep stable_lift stable_liftI)

private theorem ownerGuard_stable {a : Atom} {σ : Share CAtom BCK BC.Shape} :
    Stable (ownerGuard (GF := GF) (Loc := PLoc) a σ) := by
  unfold ownerGuard
  exact stable_or stable_dead (stable_exists fun _ => stable_exists fun _ => stable_and stable_pure stable_incl)

private theorem rawsI_set_stable {f : Nat → PLoc} :
    ∀ {σs : List (Share CAtom BCK BC.Shape)} {k i : Nat} (_ : i < σs.length),
      rawsI (GF := GF) σs f k ⊢@{T}
        rawI (GF := GF) σs[i] (f (k + i)) ∗
        Timed.hence iprop(∀ σ', rawI (GF := GF) σ' (f (k + i)) -∗ rawsI (GF := GF) (σs.set i σ') f k)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: σs, k, 0, _ => by
    simp only [Nat.add_zero, List.getElem_cons_zero, List.set_cons_zero]
    rw [rawsI]
    refine sep_mono_right (hence_of_stable (rawsI_stable σs f (k + 1)) ?_)
    iintro Hrest %σ' H1
    rw [rawsI]; iframe
  | σ :: σs, k, i + 1, hi => by
    simp only [List.getElem_cons_succ, List.set_cons_succ]
    rw [rawsI]
    iintro ⟨H0, Hrest⟩
    have hi' : i < σs.length := Nat.lt_of_succ_lt_succ hi
    have hadd : k + 1 + i = k + (i + 1) := by omega
    icases (rawsI_set_stable (f := f) (k := k + 1) hi') $$ Hrest with ⟨Hi, Hback⟩
    isplitl [Hi]
    · rw [← hadd]; iexact Hi
    have hst : iprop(rawI (GF := GF) σ (f k) ∗
        Timed.hence iprop(∀ σ', rawI (GF := GF) σ' (f (k + 1 + i)) -∗ rawsI (GF := GF) (σs.set i σ') f (k + 1))) ⊢@{T}
        iprop(∀ σ', rawI (GF := GF) σ' (f (k + (i + 1))) -∗ rawsI (GF := GF) (σ :: σs.set i σ') f k) := by
      iintro ⟨H0, Hback⟩ %σ' H1
      rw [rawsI]
      isplitl [H0]; iexact H0
      ihave Hback := hence_elimT $$ Hback
      iapply Hback $$ %σ'
      rw [hadd]; iexact H1
    iapply (hence_of_stable (stable_sep (rawI_stable σ (f k)) stable_hence) hst)
    iframe

private theorem bigSepL2_satF_set_stable {f : Nat → PLoc} :
    ∀ {σs τs : List (Share CAtom BCK BC.Shape)} {i : Nat} (_ : i < σs.length) (_ : i < τs.length),
      ([∗list] j ↦ σ;τ ∈ σs;τs, SatF (GF := GF) ((σ, f j) : LCode PLoc BCK BC.Shape) (τ, f j)) ⊢@{T}
        SatF (GF := GF) ((σs[i], f i) : LCode PLoc BCK BC.Shape) (τs[i], f i) ∗
        Timed.hence iprop(∀ σ' υ,
          SatF (GF := GF) ((σ', f i) : LCode PLoc BCK BC.Shape) (υ, f i) -∗
          [∗list] j ↦ σ;τ ∈ σs.set i σ';τs.set i υ,
            SatF (GF := GF) ((σ, f j) : LCode PLoc BCK BC.Shape) (τ, f j)) := by
  have go : ∀ (k : Nat) (σs τs : List (Share CAtom BCK BC.Shape)) (i : Nat)
      (_ : i < σs.length) (_ : i < τs.length),
      ([∗list] j ↦ σ;τ ∈ σs;τs, SatF (GF := GF) ((σ, f (k + j)) : LCode PLoc BCK BC.Shape) (τ, f (k + j))) ⊢@{T}
        SatF (GF := GF) ((σs[i], f (k + i)) : LCode PLoc BCK BC.Shape) (τs[i], f (k + i)) ∗
        Timed.hence iprop(∀ σ' υ,
          SatF (GF := GF) ((σ', f (k + i)) : LCode PLoc BCK BC.Shape) (υ, f (k + i)) -∗
          [∗list] j ↦ σ;τ ∈ σs.set i σ';τs.set i υ,
            SatF (GF := GF) ((σ, f (k + j)) : LCode PLoc BCK BC.Shape) (τ, f (k + j))) := by
    intro k σs
    induction σs generalizing k with
    | nil => intro _ _ h; cases h
    | cons σ σs ih =>
      intro τs i h1 h2
      cases τs with
      | nil => cases h2
      | cons τ τs =>
        have hst : ∀ (m : Nat) (xs ys : List (Share CAtom BCK BC.Shape)),
            Stable ([∗list] j ↦ x;y ∈ xs;ys,
              SatF (GF := GF) ((x, f (m + j)) : LCode PLoc BCK BC.Shape) (y, f (m + j))) := by
          intro m xs
          induction xs generalizing m with
          | nil =>
            intro ys; cases ys with
            | nil => exact stable_emp
            | cons _ _ => exact stable_pure
          | cons x xs ihs =>
            intro ys; cases ys with
            | nil => exact stable_pure
            | cons y ys =>
              have hcons := (BigSepL2.bigSepL2_cons (Φ := fun j x y =>
                SatF (GF := GF) ((x, f (m + j)) : LCode PLoc BCK BC.Shape) (y, f (m + j)))
                (x1 := x) (x2 := y) (xs1 := xs) (xs2 := ys)).1
              have hcons' := (BigSepL2.bigSepL2_cons (Φ := fun j x y =>
                SatF (GF := GF) ((x, f (m + j)) : LCode PLoc BCK BC.Shape) (y, f (m + j)))
                (x1 := x) (x2 := y) (xs1 := xs) (xs2 := ys)).2
              refine hcons.trans ((stable_sep satF_stable ?_).trans (hence_mono hcons'))
              have := ihs (m + 1) ys
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
        cases i with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero, List.set_cons_zero]
          iintro H
          icases (BigSepL2.bigSepL2_cons (Φ := fun j x y =>
            SatF (GF := GF) ((x, f (k + j)) : LCode PLoc BCK BC.Shape) (y, f (k + j)))).1 $$ H with ⟨H0, Hrest⟩
          isplitl [H0]; iexact H0
          have hst_rest : Stable ([∗list] j ↦ x;y ∈ σs;τs,
              SatF (GF := GF) ((x, f (k + (j + 1))) : LCode PLoc BCK BC.Shape) (y, f (k + (j + 1)))) := by
            have := hst (k + 1) σs τs
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
          have hstep : ([∗list] j ↦ x;y ∈ σs;τs,
              SatF (GF := GF) ((x, f (k + (j + 1))) : LCode PLoc BCK BC.Shape) (y, f (k + (j + 1)))) ⊢@{T}
              iprop(∀ σ' υ, SatF (GF := GF) ((σ', f k) : LCode PLoc BCK BC.Shape) (υ, f k) -∗
                [∗list] j ↦ x;y ∈ σ' :: σs;υ :: τs,
                  SatF (GF := GF) ((x, f (k + j)) : LCode PLoc BCK BC.Shape) (y, f (k + j))) := by
            iintro Hrest %σ' %υ H1
            iapply (BigSepL2.bigSepL2_cons (Φ := fun j x y =>
              SatF (GF := GF) ((x, f (k + j)) : LCode PLoc BCK BC.Shape) (y, f (k + j)))).2
            iframe
          iapply (hence_of_stable hst_rest hstep) $$ Hrest
        | succ i =>
          simp only [List.getElem_cons_succ, List.set_cons_succ]
          iintro H
          icases (BigSepL2.bigSepL2_cons (Φ := fun j x y =>
            SatF (GF := GF) ((x, f (k + j)) : LCode PLoc BCK BC.Shape) (y, f (k + j)))).1 $$ H with ⟨H0, Hrest⟩
          have hadd : ∀ j, k + (j + 1) = k + 1 + j := fun j => by omega
          have hrest_eq : ([∗list] j ↦ x;y ∈ σs;τs,
              SatF (GF := GF) ((x, f (k + (j + 1))) : LCode PLoc BCK BC.Shape) (y, f (k + (j + 1)))) =
            ([∗list] j ↦ x;y ∈ σs;τs,
              SatF (GF := GF) ((x, f (k + 1 + j)) : LCode PLoc BCK BC.Shape) (y, f (k + 1 + j))) := by
            congr 1; funext j x y; rw [hadd]
          ihave Hrest : ([∗list] j ↦ x;y ∈ σs;τs,
              SatF (GF := GF) ((x, f (k + 1 + j)) : LCode PLoc BCK BC.Shape) (y, f (k + 1 + j))) $$ [Hrest]
          · rw [← hrest_eq]; iexact Hrest
          icases (ih (k + 1) τs i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)) $$ Hrest with ⟨Hi, Hback⟩
          have hki : k + 1 + i = k + (i + 1) := by omega
          isplitl [Hi]
          · rw [← hki]; iexact Hi
          have hstep : iprop(SatF (GF := GF) ((σ, f (k + 0)) : LCode PLoc BCK BC.Shape) (τ, f (k + 0)) ∗
              Timed.hence iprop(∀ σ' υ,
                SatF (GF := GF) ((σ', f (k + 1 + i)) : LCode PLoc BCK BC.Shape) (υ, f (k + 1 + i)) -∗
                [∗list] j ↦ x;y ∈ σs.set i σ';τs.set i υ,
                  SatF (GF := GF) ((x, f (k + 1 + j)) : LCode PLoc BCK BC.Shape) (y, f (k + 1 + j)))) ⊢@{T}
              iprop(∀ σ' υ,
                SatF (GF := GF) ((σ', f (k + (i + 1))) : LCode PLoc BCK BC.Shape) (υ, f (k + (i + 1))) -∗
                [∗list] j ↦ x;y ∈ σ :: σs.set i σ';τ :: τs.set i υ,
                  SatF (GF := GF) ((x, f (k + j)) : LCode PLoc BCK BC.Shape) (y, f (k + j))) := by
            iintro ⟨H0, Hback⟩ %σ' %υ H1
            iapply (BigSepL2.bigSepL2_cons (Φ := fun j x y =>
              SatF (GF := GF) ((x, f (k + j)) : LCode PLoc BCK BC.Shape) (y, f (k + j)))).2
            isplitl [H0]; iexact H0
            have hrest_eq' : ([∗list] j ↦ x;y ∈ σs.set i σ';τs.set i υ,
                SatF (GF := GF) ((x, f (k + (j + 1))) : LCode PLoc BCK BC.Shape) (y, f (k + (j + 1)))) =
              ([∗list] j ↦ x;y ∈ σs.set i σ';τs.set i υ,
                SatF (GF := GF) ((x, f (k + 1 + j)) : LCode PLoc BCK BC.Shape) (y, f (k + 1 + j))) := by
              congr 1; funext j x y; rw [hadd]
            rw [hrest_eq']
            ihave Hback := hence_elimT $$ Hback
            iapply Hback $$ %σ' %υ
            rw [hki]; iexact H1
          iapply (hence_of_stable (stable_sep satF_stable stable_hence) hstep)
          iframe
  intro σs τs i h1 h2
  simpa using go 0 σs τs i h1 h2

private theorem focus_tuple_stable [IslandsFin GF CI interpI] {g : Option ℚ}
    {τs : List (Share CAtom BCK BC.Shape)} {ℓ : PLoc} {i : Nat} (hi : i < τs.length) :
    RawI.ownO (GF := GF) g (.tuple τs) ℓ ⊢@{T}
      upd (interp := interpI) iprop(Timed.liftI (Mem.node ℓ τs.length) ∗
        RawI.ownI (GF := GF) τs[i] (Mem.field GF ℓ i) ∗
        Timed.hence iprop(∀ υ, Timed.liftI (Mem.node ℓ τs.length) -∗
          RawI.ownI (GF := GF) υ (Mem.field GF ℓ i) -∗
          RawI.ownO (GF := GF) g (.tuple (τs.set i υ)) ℓ)) := by
  iintro HO
  ihave HO := ownO_ownI (GF := GF) (g := g) (τ := .tuple τs) (ℓ := ℓ) $$ HO
  imod own_dnfP (GF := GF) (τ := .tuple τs) (ℓ := ℓ) $$ HO with ⟨%σ, %hp, HS, #HD, HR⟩
  by_cases hv : σ.Void
  · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR
  ihave #HW := dnfN_whnfN_np (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := σ) hp hv $$ HD
  ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ) (ℓ := ℓ) hp $$ [HS]
  · isplitl [HS]; iexact HS; isplitl []; iexact HD; iexact HW
  ihave %hd := deaths_dnf (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := σ) (Ds := Ds) $$ [HDs]
  · isplitl []; iexact HDs; iexact HD
  obtain ⟨d, hD, hn⟩ := hd
  ihave %hc := leF_tuple_whnf (GF := GF) (σ := r) (τs := τs) (ℓ := ℓ) $$ [Hle Hr]
  · isplitl [] <;> iassumption
  rcases hc with hv' | ⟨ρs, rfl⟩
  · exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode PLoc BCK BC.Shape)) hD hp hn hu hv') hv
  obtain ⟨σs, rfl⟩ := ResCore.ResLaws.tuple_dnf (R := ((Share.tuple ρs, ℓ) : LCode PLoc BCK BC.Shape)) hD hp hn hu rfl
  ihave %hl := leF_tuple_len (GF := GF) (σs := ρs) (τs := τs) (ℓ := ℓ) $$ Hle
  obtain ⟨_, e, hl', -⟩ := ResCore.ResLaws.inv_tuple hu
  simp only [Prod.mk.injEq, Share.tuple.injEq, and_true] at e
  subst e
  have hi' : i < σs.length := hl' ▸ hl ▸ hi
  rw [rawI_tuple, ← hl', hl]
  icases HR with ⟨Hn, HXs⟩
  have hst := rawsI_set_stable (GF := GF) (f := Mem.field GF ℓ) (k := 0) hi'
  simp only [Nat.zero_add] at hst
  icases hst $$ HXs with ⟨HY, HB⟩
  have := fun t c f => IslandsG.fin_persistent (interp := interpI) (GF := GF) (C := CI) t c f
  have : Persistent (evLog (GF := GF) (C := CI) Zs Ds : T) := by
    unfold evLog evFin; infer_instance
  have : Affine (evLog (GF := GF) (C := CI) Zs Ds : T) := by
    unfold evLog; infer_instance
  icases HE with #HE
  imodintro
  isplitl [Hn]; iexact Hn
  isplitl [HY]
  · unfold RawI.ownI
    iexists σs[i]
    isplitl []
    · iapply (satF_tuple_get (GF := GF) (σs := σs) (ρs := ρs) (τs := τs) (ℓ := ℓ) hi' hi hu)
      isplitl []; iexact HE; iexact Hle
    · iexact HY
  · have hstep : iprop(evLog (GF := GF) (C := CI) Zs Ds ∗
        leF (GF := GF) ((Share.tuple ρs, ℓ) : LCode PLoc BCK BC.Shape) (.tuple τs, ℓ) ∗
        Timed.hence iprop(∀ σ', rawI (GF := GF) σ' (Mem.field GF ℓ i) -∗
          rawsI (GF := GF) (σs.set i σ') (Mem.field GF ℓ) 0)) ⊢@{T}
        iprop(∀ υ, Timed.liftI (Mem.node ℓ τs.length) -∗
          RawI.ownI (GF := GF) υ (Mem.field GF ℓ i) -∗
          RawI.ownO (GF := GF) g (.tuple (τs.set i υ)) ℓ) := by
      iintro ⟨#HE, #Hle, HB⟩ %υ Hn HU
      ihave ⟨%σ', HF, HS⟩ := ownI_unfold (GF := GF) (τ := υ) (ℓ := Mem.field GF ℓ i) $$ HU
      iapply (ownO_cellS (GF := GF) (g := g) (σ := .tuple (σs.set i σ')) (τ := .tuple (τs.set i υ)) (ℓ := ℓ) (.tuple _))
      isplitl [HF]
      · iapply (satF_tuple_setU (GF := GF) (σs := σs) (ρs := ρs) (τs := τs) (ℓ := ℓ) (i := i) hu)
        isplitl []; iexact HE; isplitl []; iexact Hle; iexact HF
      iapply (rawI_tuple_intro (GF := GF) (σs := σs.set i σ') (ℓ := ℓ) ((List.length_set ..).trans (hl' ▸ hl)))
      isplitl [Hn]; iexact Hn
      ihave HB := hence_elimT $$ HB
      iapply HB $$ %σ' HS
    iapply (hence_of_stable (stable_sep evLog_stable (stable_sep leF_stable stable_hence)) hstep)
    isplitl []; iexact HE; isplitl []; iexact Hle; iexact HB

private theorem focus_con_stable [IslandsFin GF CI interpI] {g : Option ℚ} {b : BC.Shape} {n : Nat}
    {σs : List (Share CAtom BCK BC.Shape)} {ℓ : PLoc} {i : Nat} (hi : i < σs.length) :
    RawI.ownO (GF := GF) g (.con b n σs) ℓ ⊢@{T}
      upd (interp := interpI) iprop(Timed.liftI (Mem.cnode ℓ b n σs.length) ∗
        RawI.ownI (GF := GF) σs[i] (Mem.cfield GF ℓ n i) ∗
        Timed.hence iprop(∀ υ, Timed.liftI (Mem.cnode ℓ b n σs.length) -∗
          RawI.ownI (GF := GF) υ (Mem.cfield GF ℓ n i) -∗
          RawI.ownO (GF := GF) g (.con b n (σs.set i υ)) ℓ)) := by
  iintro HO
  ihave HO := ownO_ownI (GF := GF) (g := g) (τ := .con b n σs) (ℓ := ℓ) $$ HO
  imod (open_variant (GF := GF) (b := b) (alts := [(n, σs)]) (ℓ := ℓ)) $$ HO with ⟨%n', %τs', %hm, Hn, Hs⟩
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  unfold ownsI
  icases Hs with ⟨%ρs, Ht, HF⟩
  ihave ⟨%hl, Ht⟩ := bigSepL2_len $$ Ht
  have hi' : i < ρs.length := hl ▸ hi
  have hst := rawsI_set_stable (GF := GF) (f := Mem.cfield GF ℓ n') (k := 0) hi'
  simp only [Nat.zero_add] at hst
  icases hst $$ HF with ⟨HY, HB⟩
  icases (bigSepL2_satF_set_stable (GF := GF) (f := Mem.cfield GF ℓ n') hi' hi) $$ Ht with ⟨H1, HA⟩
  imodintro
  isplitl [Hn]; iexact Hn
  isplitl [H1 HY]
  · unfold RawI.ownI; iexists ρs[i]; iframe
  · have hstep : iprop(
        Timed.hence iprop(∀ σ' υ,
          SatF (GF := GF) ((σ', Mem.cfield GF ℓ n' i) : LCode PLoc BCK BC.Shape) (υ, Mem.cfield GF ℓ n' i) -∗
          [∗list] j ↦ σ;τ ∈ ρs.set i σ';τs'.set i υ,
            SatF (GF := GF) ((σ, Mem.cfield GF ℓ n' j) : LCode PLoc BCK BC.Shape) (τ, Mem.cfield GF ℓ n' j)) ∗
        Timed.hence iprop(∀ σ',
          rawI (GF := GF) σ' (Mem.cfield GF ℓ n' i) -∗
          rawsI (GF := GF) (ρs.set i σ') (Mem.cfield GF ℓ n') 0)) ⊢@{T}
        iprop(∀ υ, Timed.liftI (Mem.cnode ℓ b n' τs'.length) -∗
          RawI.ownI (GF := GF) υ (Mem.cfield GF ℓ n' i) -∗
          RawI.ownO (GF := GF) g (.con b n' (τs'.set i υ)) ℓ) := by
      iintro ⟨HA, HB⟩ %υ Hn HU
      iapply (con_ownO (GF := GF) (g := g) (b := b) (alts := [(n', τs'.set i υ)]) (n := n') (τs := τs'.set i υ)
        (ℓ := ℓ) (List.mem_singleton_self _))
      rw [List.length_set]
      isplitl [Hn]; iexact Hn
      icases (ownI_unfold (GF := GF) (τ := υ) (ℓ := Mem.cfield GF ℓ n' i)) $$ HU with ⟨%σ', HF', HS⟩
      unfold ownsI
      iexists ρs.set i σ'
      isplitl [HA HF']
      · ihave HA := hence_elimT $$ HA; iapply HA $$ %σ' %υ HF'
      · ihave HB := hence_elimT $$ HB; iapply HB $$ %σ' HS
    iapply (hence_of_stable (stable_sep stable_hence stable_hence) hstep)
    iframe

private theorem focus_box_open [IslandsFin GF CI interpI] {g : Option ℚ} {b : BC.Shape}
    {τ : Share CAtom BCK BC.Shape} {ℓ : PLoc} (hk : Leaf.isRef (K := BCK) b = false) :
    RawI.ownO (GF := GF) g (.ptr b τ) ℓ ⊢@{T}
      upd (interp := interpI) iprop(∃ ℓ' : PLoc,
        Timed.liftI (Mem.ptr ℓ b ℓ' τ.layout) ∗ boxTok (GF := GF) (Loc := PLoc) (K := BCK) b ℓ' ∗
        RawI.ownI (GF := GF) τ ℓ') := by
  iintro HO
  ihave HO := ownO_ownI (GF := GF) (g := g) (τ := .ptr b τ) (ℓ := ℓ) $$ HO
  imod own_dnfP (GF := GF) (τ := .ptr b τ) (ℓ := ℓ) $$ HO with ⟨%σ, %hp, HS, #HD, HR⟩
  by_cases hv : σ.Void
  · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR
  ihave #HW := dnfN_whnfN_np (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := σ) hp hv $$ HD
  ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ) (ℓ := ℓ) hp $$ [HS]
  · isplitl [HS]; iexact HS; isplitl []; iexact HD; iexact HW
  ihave %hd := deaths_dnf (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := σ) (Ds := Ds) $$ [HDs]
  · isplitl []; iexact HDs; iexact HD
  obtain ⟨d, hD, hn⟩ := hd
  ihave Hi := leF_ptr_whnf_box (GF := GF) (σ := r) (τ := τ) (b := b) (ℓ := ℓ) hk $$ []
  · isplitl [] <;> iassumption
  icases Hi with (HV | ⟨%σr, %e, Hf⟩)
  · iexfalso; icases HV with %hv'
    exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode PLoc BCK BC.Shape)) hD hp hn hu hv') hv
  subst e
  obtain ⟨X, rfl⟩ := ResCore.ResLaws.ptr_dnf (R := ((Share.ptr b σr, ℓ) : LCode PLoc BCK BC.Shape)) hD hp hn hu rfl
  obtain ⟨hlX, hX⟩ := ResCore.ResLaws.ptr_pointee hu
  rw [rawI_ptr]
  icases HR with ⟨%ℓ', Hp, Htk, HR⟩
  ihave #Hf' := Hf $$ %ℓ'
  ihave %hl := leF_layout (GF := GF) (r := (σr, ℓ')) (q := (τ, ℓ')) $$ Hf'
  simp only at hl
  rw [hlX, hl]
  imodintro
  iexists ℓ'
  isplitl [Hp]; iexact Hp
  isplitl [Htk]; iexact Htk
  rcases hX with rfl | ⟨y, X₀, ρ, rfl, rfl, hρ⟩
  · ihave _ := evLog_drop (GF := GF) (Zs := Zs) (Ds := Ds) $$ HE
    iapply (RawI.sub (GF := GF) (τ := σr)); isplitl []; iexact Hf'
    iapply (ownI_of_rawI (GF := GF) (σ := σr) (ℓ := ℓ')); iexact HR
  · ihave ⟨%hy, HR⟩ := (show rawI (GF := GF) (.pin y X₀) ℓ' ⊢@{T} iprop(⌜Mem.addr GF ℓ' = y⌝ ∧ rawI X₀ ℓ') by
        rw [rawI]) $$ HR
    unfold RawI.ownI
    iexists X₀
    isplitl [HE]
    · unfold SatF
      iexists ((ρ, ℓ') : LCode PLoc BCK BC.Shape), Zs, Ds
      isplit; ipureintro; exact hρ ℓ' hy
      isplitl [HE]; iexact HE
      iapply (leF_trans (GF := GF) (c' := ((Share.pin y ρ, ℓ') : LCode PLoc BCK BC.Shape))); isplitl []
      · iapply (leS_leF (GF := GF) (σ := ρ) (τ := .pin y ρ) (ℓ := ℓ'))
        iapply (leS_pin (GF := GF) (Loc := PLoc) (x := y) (σ := ρ)); iempintro
      · iexact Hf'
    · iexact HR

private theorem focus_mutBorrow_open [IslandsFin GF CI interpI] {g : Option ℚ} {b : BC.Shape}
    {C P : Share CAtom BCK BC.Shape} {a : CAtom} {L : Layout BC.Shape} {ℓ : PLoc}
    (href : Leaf.isRef (K := BCK) b = true) :
    Timed.alive a.atom ∗ RawI.ownO (GF := GF) g (.ptr b (.life (.edit C P) a (.none L))) ℓ ⊢@{T}
      upd (interp := interpI) iprop(∃ ℓ₁ : PLoc, Timed.liftI (Mem.ptr ℓ b ℓ₁ L) ∗
        RawI.ownI (GF := GF) (.life (.edit C P) a (.none L)) ℓ₁) := by
  iintro ⟨#Ha, HO⟩
  ihave HO := RawI.ownO_ownI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (g := g) (ℓ := ℓ) $$ HO
  imod own_dnfP (GF := GF) (τ := .ptr b (.life (.edit C P) a (.none L))) (ℓ := ℓ) $$ HO
    with ⟨%σ, %hp, Hs, #HD, HR⟩
  by_cases hv : σ.Void
  · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR
  have hu0 : σ.unpin = σ := ResCore.unpin_of_not_pin hp
  have hW : dnfN σ ⊢@{T} whnfN σ := by
    have := dnfN_whnfN_unpin (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := σ) (by rwa [hu0])
    rwa [hu0] at this
  ihave #HW := hW $$ HD
  ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ) (ℓ := ℓ) hp $$ [Hs]
  · isplitl [Hs]; iexact Hs; isplitl []; iexact HD; iexact HW
  ihave %hd := deaths_dnf (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := σ) (Ds := Ds) $$ [HDs]
  · isplitl []; iexact HDs; iexact HD
  obtain ⟨d, hD', hn'⟩ := hd
  ihave Hptr := leF_ptr_whnf (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := r)
    (τ := .life (.edit C P) a (.none L)) (b := b) (ℓ := ℓ) $$ [Hle Hr]
  · isplitl []
    · iapply (solidN_edit (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)); iexact Ha
    · isplitl [] <;> iassumption
  icases Hptr with (HV | ⟨%r', %e, Hle'⟩)
  · iexfalso; icases HV with %hv'
    exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode PLoc BCK BC.Shape)) hD' hp hn' hu hv') hv
  obtain ⟨X, rfl⟩ := ResCore.ResLaws.ptr_dnf (R := ((r, ℓ) : LCode PLoc BCK BC.Shape)) hD' hp hn' hu e
  subst e
  rw [rawI_ptr]
  icases HR with ⟨%ℓ₁, Hp, Htk, %⟨hXpin, _⟩, HR⟩
  ihave #Hle' := Hle' $$ %ℓ₁
  obtain ⟨X₀, rfl⟩ := pinOf_some hXpin
  rw [rawI]
  icases HR with ⟨%haddr, HR⟩
  have htk_emp : boxTok (GF := GF) (Loc := PLoc) (K := BCK) b ℓ₁ ⊢@{T} emp := by
    unfold boxTok; rw [ite_eq_left href]
  ihave _ := htk_emp $$ Htk
  obtain ⟨hlayX, hpt⟩ := ResCore.ResLaws.ptr_pointee hu
  ihave %hlayR := leF_layout (GF := GF) (r := (r', ℓ₁)) (q := (.life (.edit C P) a (.none L), ℓ₁)) $$ Hle'
  have hlayL : (Share.pin (Mem.addr GF ℓ₁) X₀).layout = L := by
    simpa [Share.layout] using hlayX.trans hlayR
  rw [hlayL]
  imodintro
  iexists ℓ₁
  isplitl [Hp]; iexact Hp
  rcases hpt with rfl | ⟨y, X₁, ρ₁, e1, e2, hpt⟩
  · ihave _ := evLog_drop (GF := GF) (Zs := Zs) (Ds := Ds) $$ HE
    unfold RawI.ownI; iexists X₀
    isplitl []
    · iapply (leF_satF (GF := GF) (c := (X₀, ℓ₁)) (p := (.life (.edit C P) a (.none L), ℓ₁)))
      iapply (leF_trans (GF := GF) (c := (X₀, ℓ₁)) (c' := (.pin (Mem.addr GF ℓ₁) X₀, ℓ₁)))
      isplitl []
      · iapply (leS_leF (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape))
        iapply (leS_pin (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)); iempintro
      · iexact Hle'
    · iexact HR
  · cases e1; subst e2
    unfold RawI.ownI; iexists X₀
    isplitl [HE]
    · unfold SatF; iexists (ρ₁, ℓ₁), Zs, Ds
      isplit; ipureintro; exact hpt ℓ₁ rfl
      isplitl [HE]; iexact HE
      iapply (leF_trans (GF := GF) (c := (ρ₁, ℓ₁)) (c' := (.pin (Mem.addr GF ℓ₁) ρ₁, ℓ₁)))
      isplitl []
      · iapply (leS_leF (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape))
        iapply (leS_pin (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)); iempintro
      · iexact Hle'
    · iexact HR

private theorem focus_edit_stable [IslandsFin GF CI interpI] {g : Option ℚ} {b : BC.Shape}
    {C P : Share CAtom BCK BC.Shape} {a : CAtom} {L : Layout BC.Shape} {ℓ : PLoc}
    (href : Leaf.isRef (K := BCK) b = true) :
    Timed.openable a.atom ∗ RawI.ownO (GF := GF) g (.ptr b (.life (.edit C P) a (.none L))) ℓ ⊢@{T}
      upd (interp := interpI) iprop(∃ (ℓ' : PLoc) (l : ℚ),
        Timed.liftI (Mem.ptr ℓ b ℓ' L) ∗ RawI.ownG (GF := GF) l C ℓ' ∗
        Timed.hence iprop(∀ C', Timed.liftI (Mem.ptr ℓ b ℓ' L) -∗
          RawI.ownG (GF := GF) l C' ℓ' -∗
          upd (interp := interpI) (RawI.ownO (GF := GF) g (.ptr b (.life (.edit C' P) a (.none L))) ℓ))) := by
  iintro ⟨#Ha, HO⟩
  ihave #Hal := (Timed.openable_alive (a := a.atom) : _ ⊢@{T} _) $$ Ha
  imod (focus_mutBorrow_open (GF := GF) (g := g) (b := b) (C := C) (P := P) (a := a) (L := L) (ℓ := ℓ) href)
    $$ [HO] with ⟨%ℓ', Hp, HE⟩
  · isplitl []; iexact Hal; iexact HO
  imod (edit_dnf_open (GF := GF) (C := C) (P := P) (a := a) (L := L) (ℓ := ℓ')) $$ [HE]
    with ⟨%C₁, %P₁, %a₁, %σ₁, %hl₁, #Ha₁, HC, #HFc, Hb, HR⟩
  · isplitl []; iexact Ha; iexact HE
  ihave #Hal₁ := (Timed.openable_alive (a := a₁.atom) : _ ⊢@{T} _) $$ Ha₁
  imod (rawI_shed (GF := GF) (a := a₁) (C := C₁) (P := P₁) (ℓ := ℓ') hl₁) $$ [HR] with HR
  · isplitl []; iexact Hal₁; isplitl []; iexact HFc; iexact HR
  imod (deref_raw (GF := GF) (a := a₁) (C := C₁) (P := P₁) (L := L) (ℓ := ℓ')) $$ [HR] with ⟨%l, HH, HO₁⟩
  · isplitl []; iexact Ha₁; iexact HR
  imodintro
  iexists ℓ', l
  isplitl [Hp]; iexact Hp
  isplitl [HC HO₁]
  · unfold RawI.ownG; iexists C₁; iframe
  · have hstep : iprop(HoleB (GF := GF) a₁ C₁ P₁ L ℓ' l ∗
        ∀ C'', leF (GF := GF) ((Share.life (.edit C'' P₁) a₁ (.none L), ℓ') : LCode PLoc BCK BC.Shape)
          (.life (.edit C'' P) a (.none L), ℓ')) ⊢@{T}
        iprop(∀ C', Timed.liftI (Mem.ptr ℓ b ℓ' L) -∗ RawI.ownG (GF := GF) l C' ℓ' -∗
          upd (interp := interpI) (RawI.ownO (GF := GF) g (.ptr b (.life (.edit C' P) a (.none L))) ℓ)) := by
      iintro ⟨HH, Hb⟩ %C' Hp HC'
      imod (rerefP (GF := GF) (C' := C') (a := a₁) (C := C₁) (P := P₁) (L := L) (ℓ := ℓ') (l := l)) $$ [HH HC'] with HK
      · iframe
      imodintro
      ihave HP' : RawI.ownP (GF := GF) true (.life (.edit C' P) a (.none L)) ℓ' $$ [Hb HK]
      · iapply (ownP_sub (GF := GF) (τ := .life (.edit C' P₁) a₁ (.none L)))
        isplitl [Hb]; iapply Hb; iexact HK
      ihave ⟨%σ'', %hr, HF, HS⟩ := ownP_unfold (GF := GF) (r := true) (τ := .life (.edit C' P) a (.none L)) (ℓ := ℓ') $$ HP'
      ihave ⟨%hl', HF⟩ := satF_layout (GF := GF) (σ := σ'') (τ := .life (.edit C' P) a (.none L)) (ℓ := ℓ') (ℓ' := ℓ') $$ HF
      iapply (ownO_cellS (GF := GF) (g := g) (σ := .ptr b (.pin (Mem.addr GF ℓ') σ''))
        (τ := .ptr b (.life (.edit C' P) a (.none L))) (ℓ := ℓ) (.ptr _ _))
      isplitl [HF]
      · iapply (satF_ptr (GF := GF) (b := b) (ℓ := ℓ) (ℓ' := ℓ') (σ := σ'')
          (υ := .life (.edit C' P) a (.none L)) (fun _ => .inl rfl))
        iexact HF
      iapply (rawI_ptr_pin (GF := GF) (σ := σ'') (ℓ := ℓ) (b := b) (ℓ' := ℓ')
        (by simpa [Share.layout] using hl') (by simpa [href] using hr))
      isplitl [Hp]; iexact Hp
      isplitl []
      · iapply (boxTok_ref (GF := GF) (b := b) (ℓ' := ℓ') href); iempintro
      · iexact HS
    iapply (hence_of_stable (stable_sep holeB_stable (stable_forall_t fun _ => leF_stable)) hstep)
    iframe

private theorem own_owner_open_stable [IslandsFin GF CI interpI] {g : Option ℚ}
    {C P U : Share CAtom BCK BC.Shape} {a b : CAtom} {ℓ : PLoc} :
    Timed.openable a.atom ∗ RawI.ownO (GF := GF) g (.life (.edit C P) a (.life .none b U)) ℓ ⊢@{T}
      upd (interp := interpI) iprop(∃ l : ℚ, RawI.ownG (GF := GF) l C ℓ ∗
        Timed.hence iprop(∀ C', Timed.openable a.atom -∗ RawI.ownG (GF := GF) l C' ℓ -∗
          upd (interp := interpI) (RawI.ownO (GF := GF) g (.life (.edit C' P) a (.life .none b U)) ℓ))) := by
  cases g with
  | none =>
    rw [ownO_none]
    iintro ⟨#Ha, HO⟩
    imod own_dnfW (GF := GF) (τ := .life (.edit C P) a (.life .none b U)) (ℓ := ℓ) $$ HO
      with ⟨%σ, %r, %Zs, %Ds, %⟨hp, hv, hu, d, hD, hn⟩, #HDs, HE, #Hle, #HW, HR⟩
    ihave Hi := leF_owner_whnf_open (GF := GF) (σ := r) (C := C) (P := P) (U := U) (a := a) (b := b) (ℓ := ℓ) $$ []
    · isplitl []; iexact Ha; isplitl [] <;> iassumption
    icases Hi with (HV | ⟨%C₁, %P₁, %a₁, %σ₁, %e, #Ha₁, #HC, #HT, HL⟩)
    · iexfalso; icases HV with %hv'
      exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode PLoc BCK BC.Shape)) hD hp hn hu hv') hv
    subst e
    ihave #Hal₁ := (Timed.openable_alive (a := a₁.atom) : _ ⊢@{T} _) $$ Ha₁
    ihave %ha₁ := alive_not_mem (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (a := a₁.atom) (Ds := Ds) $$ [Hal₁ HDs]
    · isplitl []; iexact Hal₁; iexact HDs
    obtain ⟨C₀, rfl, hC⟩ := ResCore.ResLaws.edit_dnf hD hp hn hu ha₁
    by_cases hnone : ∃ L, σ₁ = .none L
    · obtain ⟨L, rfl⟩ := hnone
      imod (deref_raw (GF := GF) (a := a₁) (C := C₀) (P := P₁) (L := L) (ℓ := ℓ)) $$ [HR] with ⟨%l, HH, HO₁⟩
      · isplitl []; iexact Ha₁; iexact HR
      imodintro
      iexists l
      isplitl [HO₁ HE]
      · unfold RawI.ownG; iexists C₀; isplitl [HE]
        · unfold SatF; iexists ((C₁, ℓ) : LCode PLoc BCK BC.Shape), Zs, Ds
          isplit; ipureintro; exact hC
          isplitl [HE]; iexact HE; iexact HC
        · iexact HO₁
      · have hstep : iprop(HoleB (GF := GF) a₁ C₀ P₁ L ℓ l ∗
            ∀ C'', leF (GF := GF) ((Share.life (.edit C'' P₁) a₁ (.none L), ℓ) : LCode PLoc BCK BC.Shape)
              (.life (.edit C'' P) a (.life .none b U), ℓ)) ⊢@{T}
            iprop(∀ C', Timed.openable a.atom -∗ RawI.ownG (GF := GF) l C' ℓ -∗
              upd (interp := interpI) (RawI.ownO (GF := GF) none (.life (.edit C' P) a (.life .none b U)) ℓ)) := by
          iintro ⟨HH, HL⟩ %C' - HC'
          ihave ⟨%σ₂, HS₂, HR₂⟩ := ownG_unfold (GF := GF) (τ := C') (ℓ := ℓ) (l := l) $$ HC'
          imod (reref_raw (GF := GF) (C' := σ₂) (a := a₁) (C := C₀) (P := P₁) (L := L) (ℓ := ℓ) (l := l)) $$ [HH HR₂] with HR'
          · iframe
          imodintro
          rw [ownO_none]
          unfold RawI.ownI
          iexists .life (.edit σ₂ P₁) a₁ (.none L)
          isplitl [HL HS₂]
          · iapply (satF_mono (GF := GF) (c := ((Share.life (.edit σ₂ P₁) a₁ (.none L), ℓ) : LCode PLoc BCK BC.Shape))
              (p := (.life (.edit C' P₁) a₁ (.none L), ℓ)))
            isplitl [HS₂]
            · iapply (satF_edit_content (GF := GF) (σ := σ₂) (C := C') (P := P₁) (a := a₁) (τ := .none L) (ℓ := ℓ)); iexact HS₂
            · iapply HL
          · iexact HR'
        iapply (hence_of_stable (stable_sep holeB_stable (stable_forall_t fun _ => leF_stable)) hstep)
        iframe
    · have hnn : ∀ L, σ₁ ≠ .none L := fun L e => hnone ⟨L, e⟩
      icases (show rawI (GF := GF) (.life (.edit C₀ P₁) a₁ σ₁) ℓ ⊢@{T}
          Timed.liftI (Mem.laid ℓ σ₁.layout) ∗ IslandsI.KeyO a₁ (C₀, ℓ) (P₁, ℓ) ∗
          ownerK (GF := GF) a₁.atom a₁ P₁ σ₁ ℓ by rw [rawI_owner hnn]) $$ HR with ⟨#HLd, HK, HCk⟩
      icases (show ownerK (GF := GF) a₁.atom a₁ P₁ σ₁ ℓ ⊢@{T}
          iprop((†a₁.atom ∗ rawI σ₁ ℓ) ∨ ∃ (t : SlotL) (U' : Share CAtom BCK BC.Shape) (lt ls : ℚ),
            ⌜σ₁ = .life .none t U' ∧ lt < ls⌝ ∧ (Timed.incl a₁.atom t.atom ∗ Timed.liftI (Mem.laid ℓ U'.layout) ∗
              IslandsI.Claim t (U', ℓ) ∗ Timed.liftI (IslandsTok.LvlR t lt (U', ℓ)) ∗
              Timed.liftI (IslandsTok.LvlR a₁ ls (P₁, ℓ)))) by unfold ownerK; exact .rfl) $$ HCk
        with (⟨#Hda₁, _HRs⟩ | ⟨%t, %U', %lt, %ls, %⟨rfl, hlt⟩, #Hab, #HLU, HCl, #Hlt, #Hls⟩)
      · ihave %hf := ((Timed.dead_alive (a := a₁.atom) : _ ⊢@{T} _).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ []
        · isplitl []; iexact Hda₁; iexact Hal₁
        exact hf.elim
      imod IslandsO.own_unmark (interp := interpI) (s := a₁) (c := (C₀, ℓ)) (p := (P₁, ℓ)) $$ [HK] with HK
      · isplitl []; iexact Hal₁; iexact HK
      imod (deref_rawS (GF := GF) (a := a₁) (C := C₀) (P := P₁) (L := (Share.life .none t U').layout) (ℓ := ℓ) (l := ls))
        $$ [HK] with ⟨HH, HO₁⟩
      · isplitl []; iexact Ha₁; iframe HLd HK Hls
      imodintro
      iexists ls
      isplitl [HO₁ HE]
      · unfold RawI.ownG; iexists C₀; isplitl [HE]
        · unfold SatF; iexists ((C₁, ℓ) : LCode PLoc BCK BC.Shape), Zs, Ds
          isplit; ipureintro; exact hC
          isplitl [HE]; iexact HE; iexact HC
        · iexact HO₁
      · iapply (hence_of_stable (stable_sep holeB_stable (stable_sep claim_stable
            (stable_sep stable_liftI (stable_sep stable_incl (stable_sep stable_liftI
              (stable_sep stable_liftI (stable_sep stable_liftI
                (stable_sep stable_fact (stable_forall_t fun _ => leF_stable))))))))) ?_)
        rotate_left 1
        · isplitl [HH]; iexact HH; isplitl [HCl]; iexact HCl
          isplitl []; iexact HLd; isplitl []; iexact Hab; isplitl []; iexact HLU
          isplitl []; iexact Hlt; isplitl []; iexact Hls; isplitl []; iexact HT; iexact HL
        · iintro ⟨HH, HCl, #HLd, #Hab, #HLU, #Hlt, #Hls, #HT, HL⟩ %C' #Ha' HC'
          ihave #HLc := HL $$ %C'
          ihave #Hal' := (Timed.openable_alive (a := a.atom) : _ ⊢@{T} _) $$ Ha'
          ihave #Hal₁' : Timed.alive a₁.atom $$ []
          · iapply ((sep_mono_right (fact_elim : _ ⊢@{T} _)).trans ?_)
            swap
            · isplitl []; iexact Hal'; iexact HT
            · unfold Timed.alive
              exact now_sep_now.trans (now_mono fun _ ⟨h1, h2⟩ hd => h1 (h2.1 hd))
          ihave #HW' := (whnfN_owner_of_alive_incl (GF := GF) (C := C') (P := P₁) (U := U') (a := a₁) (t := t)) $$ []
          · isplitl []; iexact Hal₁'; iexact Hab
          ihave Hrec := leF_owner_whnf_open (GF := GF) (σ := .life (.edit C' P₁) a₁ (.life .none t U'))
            (C := C') (P := P) (U := U) (a := a) (b := b) (ℓ := ℓ) $$ []
          · isplitl []; iexact Ha'; isplitl []; iexact HLc; iexact HW'
          icases Hrec with (HV | ⟨%_, %_, %a₂, %_, %e, #Ha₂, -, -, HLrec⟩)
          · iexfalso; icases HV with %hv'; simp [Share.Void] at hv'
          cases e
          ihave #_ := HLrec $$ %C'
          ihave ⟨%σ₂, HS₂, HR₂⟩ := ownG_unfold (GF := GF) (τ := C') (ℓ := ℓ) (l := ls) $$ HC'
          imod (reref_rawS (GF := GF) (C' := σ₂) (a := a₁) (C := C₀) (P := P₁)
            (L := (Share.life .none t U').layout) (ℓ := ℓ) (l := ls)) $$ [HH HR₂] with ⟨-, HK, -⟩
          · iframe
          imod IslandsOpenTriv.own_mark (interp := interpI) (s := a₁) (c := (σ₂, ℓ)) (p := (P₁, ℓ)) $$ [HK] with HK
          · isplitl []; iexact Ha₂; iexact HK
          imodintro
          rw [ownO_none]
          unfold RawI.ownI
          iexists .life (.edit σ₂ P₁) a₁ (.life .none t U')
          isplitl [HS₂]
          · iapply (satF_mono (GF := GF)
              (c := ((Share.life (.edit σ₂ P₁) a₁ (.life .none t U'), ℓ) : LCode PLoc BCK BC.Shape))
              (p := (.life (.edit C' P₁) a₁ (.life .none t U'), ℓ)))
            isplitl [HS₂]
            · iapply (satF_edit_content (GF := GF) (σ := σ₂) (C := C') (P := P₁) (a := a₁)
                (τ := .life .none t U') (ℓ := ℓ))
              iexact HS₂
            · iexact HLc
          · iapply (rawI_owner_intro (GF := GF) (C := σ₂) (P := P₁) (σ := .life .none t U') rfl hnn)
            isplitl []; iexact HLd
            isplitl [HK]; iexact HK
            unfold ownerK
            iright
            iexists t, U', lt, ls
            isplit; ipureintro; exact ⟨rfl, hlt⟩
            isplitl []; iexact Hab
            isplitl []; iexact HLU
            isplitl [HCl]; iexact HCl
            isplitl []; iexact Hlt; iexact Hls
  | some l₀ =>
    simp only [ownO_some]
    iintro ⟨#Ha, HO⟩
    icases (show RawI.ownG (GF := GF) l₀ (.life (.edit C P) a (.life .none b U)) ℓ ⊢@{T}
        ∃ σ, SatF (σ, ℓ) (.life (.edit C P) a (.life .none b U), ℓ) ∗
          (⌜celledL (σ, ℓ) ∧ (σ, ℓ).2 = ℓ⌝ ∧ SeatR l₀ σ ℓ) by
      unfold RawI.ownG GuardR GuardC; exact .rfl) $$ HO with ⟨%σ, Hs, %_, HS⟩
    imod own_dnfSW (GF := GF) (σ := σ) (τ := .life (.edit C P) a (.life .none b U)) (ℓ := ℓ) (l := l₀) $$ [Hs HS]
      with ⟨%σ₀, %r, %Zs, %Ds, %⟨hp, hv, hu, d, hD, hn⟩, #HDs, HE, #Hle, #HW, HS⟩
    · iframe
    ihave Hi := leF_owner_whnf_open (GF := GF) (σ := r) (C := C) (P := P) (U := U) (a := a) (b := b) (ℓ := ℓ) $$ []
    · isplitl []; iexact Ha; isplitl [] <;> iassumption
    icases Hi with (HV | ⟨%C₁, %P₁, %a₁, %σ₁, %e, #Ha₁, #HC, #HT, HL⟩)
    · iexfalso; icases HV with %hv'
      exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode PLoc BCK BC.Shape)) hD hp hn hu hv') hv
    subst e
    ihave #Hal₁ := (Timed.openable_alive (a := a₁.atom) : _ ⊢@{T} _) $$ Ha₁
    ihave %ha₁ := alive_not_mem (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (a := a₁.atom) (Ds := Ds) $$ [Hal₁ HDs]
    · isplitl []; iexact Hal₁; iexact HDs
    obtain ⟨C₀, rfl, hC⟩ := ResCore.ResLaws.edit_dnf hD hp hn hu ha₁
    by_cases hn' : ∃ L, σ₁ = .none L
    · obtain ⟨L, rfl⟩ := hn'
      ihave %f := ((seatR_keyOnly_false (GF := GF) (l := l₀) (C := C₀) (P := P₁) (a := a₁) (L := L) (ℓ := ℓ)).trans
        false_elim : _ ⊢@{T} ⌜False⌝) $$ HS
      exact f.elim
    have hnn : ∀ L, σ₁ ≠ .none L := fun L e => hn' ⟨L, e⟩
    ihave ⟨⟨#HLd, #HG, HK⟩, HS⟩ := seatR_owner_dec' (GF := GF) (l := l₀) (C := C₀) (P := P₁) (σ' := σ₁)
      (a := a₁) (ℓ := ℓ) hnn $$ HS
    ihave ⟨%U', %t, %lt, %ls, %⟨rfl, hlt, hl0⟩, HCl, #Hab, #HLU, #Hlt, #Hls⟩ := seatK_live (GF := GF) (l := l₀)
      (a := a₁.atom) (s := a₁) (P := P₁) (σ := σ₁) (ℓ := ℓ) $$ [HS]
    · isplitl []; iexact Hal₁; iexact HS
    imod IslandsO.own_unmark (interp := interpI) (s := a₁) (c := (C₀, ℓ)) (p := (P₁, ℓ)) $$ [HK] with HK
    · isplitl []; iexact Hal₁; iexact HK
    imod (deref_rawS (GF := GF) (a := a₁) (C := C₀) (P := P₁) (L := (Share.life .none t U').layout) (ℓ := ℓ) (l := ls))
      $$ [HK] with ⟨HH, HO₁⟩
    · isplitl []; iexact Ha₁; iframe HLd HK Hls
    imodintro
    iexists ls
    isplitl [HO₁ HE]
    · unfold RawI.ownG; iexists C₀; isplitl [HE]
      · unfold SatF; iexists ((C₁, ℓ) : LCode PLoc BCK BC.Shape), Zs, Ds
        isplit; ipureintro; exact hC
        isplitl [HE]; iexact HE; iexact HC
      · iexact HO₁
    · iapply (hence_of_stable (stable_sep holeB_stable (stable_sep claim_stable
          (stable_sep stable_liftI (stable_sep ownerGuard_stable (stable_sep stable_incl
            (stable_sep stable_liftI (stable_sep stable_liftI (stable_sep stable_liftI
              (stable_sep stable_fact (stable_forall_t fun _ => leF_stable)))))))))) ?_)
      rotate_left 1
      · isplitl [HH]; iexact HH; isplitl [HCl]; iexact HCl
        isplitl []; iexact HLd; isplitl []; iexact HG; isplitl []; iexact Hab
        isplitl []; iexact HLU; isplitl []; iexact Hlt; isplitl []; iexact Hls
        isplitl []; iexact HT; iexact HL
      · iintro ⟨HH, HCl, #HLd, #HG, #Hab, #HLU, #Hlt, #Hls, #HT, HL⟩ %C' #Ha' HC'
        ihave #HLc := HL $$ %C'
        ihave #Hal' := (Timed.openable_alive (a := a.atom) : _ ⊢@{T} _) $$ Ha'
        ihave #Hal₁' : Timed.alive a₁.atom $$ []
        · iapply ((sep_mono_right (fact_elim : _ ⊢@{T} _)).trans ?_)
          swap
          · isplitl []; iexact Hal'; iexact HT
          · unfold Timed.alive
            exact now_sep_now.trans (now_mono fun _ ⟨h1, h2⟩ hd => h1 (h2.1 hd))
        ihave #HW' := (whnfN_owner_of_alive_incl (GF := GF) (C := C') (P := P₁) (U := U') (a := a₁) (t := t)) $$ []
        · isplitl []; iexact Hal₁'; iexact Hab
        ihave Hrec := leF_owner_whnf_open (GF := GF) (σ := .life (.edit C' P₁) a₁ (.life .none t U'))
          (C := C') (P := P) (U := U) (a := a) (b := b) (ℓ := ℓ) $$ []
        · isplitl []; iexact Ha'; isplitl []; iexact HLc; iexact HW'
        icases Hrec with (HV | ⟨%_, %_, %a₂, %_, %e, #Ha₂, -, -, HLrec⟩)
        · iexfalso; icases HV with %hv'; simp [Share.Void] at hv'
        cases e
        ihave #_ := HLrec $$ %C'
        ihave ⟨%σ₂, HS₂, HR₂⟩ := ownG_unfold (GF := GF) (τ := C') (ℓ := ℓ) (l := ls) $$ HC'
        imod (reref_rawS (GF := GF) (C' := σ₂) (a := a₁) (C := C₀) (P := P₁)
          (L := (Share.life .none t U').layout) (ℓ := ℓ) (l := ls)) $$ [HH HR₂] with ⟨-, HK, -⟩
        · iframe
        imod IslandsOpenTriv.own_mark (interp := interpI) (s := a₁) (c := (σ₂, ℓ)) (p := (P₁, ℓ)) $$ [HK] with HK
        · isplitl []; iexact Ha₂; iexact HK
        imodintro
        ihave Hseat : SeatR (GF := GF) l₀ (.life (.edit σ₂ P₁) a₁ (.life .none t U')) ℓ $$ [HK HCl]
        · iapply (seatR_owner_mk (GF := GF) (l := l₀) (C := σ₂) (P := P₁) (σ' := .life .none t U')
            (a := a₁) (ℓ := ℓ) (fun _ e => by cases e))
          isplitr [HCl]
          · isplitl []; iexact HLd; isplitl []; iexact HG; iexact HK
          · iapply (seatK_mk_live (GF := GF) (l := l₀) (a := a₁.atom) (s := a₁) (t := t) (P := P₁) (U := U')
              (ℓ := ℓ) (lt := lt) (ls := ls) ⟨hlt, hl0⟩)
            iframe HCl; iframe Hab HLU Hlt Hls
        ihave ⟨%hcl, Hseat⟩ := rawI_seated_celled (GF := GF) (σ := .life (.edit σ₂ P₁) a₁ (.life .none t U'))
          (ℓ := ℓ) (l := l₀) (ℓ' := ℓ) $$ Hseat
        unfold RawI.ownG GuardR GuardC
        iexists .life (.edit σ₂ P₁) a₁ (.life .none t U')
        isplitl [HS₂]
        · iapply (satF_mono (GF := GF)
            (c := ((Share.life (.edit σ₂ P₁) a₁ (.life .none t U'), ℓ) : LCode PLoc BCK BC.Shape))
            (p := (.life (.edit C' P₁) a₁ (.life .none t U'), ℓ)))
          isplitl [HS₂]
          · iapply (satF_edit_content (GF := GF) (σ := σ₂) (C := C') (P := P₁) (a := a₁)
              (τ := .life .none t U') (ℓ := ℓ))
            iexact HS₂
          · iexact HLc
        · isplit; ipureintro; exact ⟨hcl, rfl⟩; iexact Hseat

/-- Focus on a mutable place inside `upd`, returning a `Stable` (`Timed.hence`) way back polymorphic
    in any lifetime context extension `Γ'` (`Γ.live ⊆ Γ'.live`) and naming `ρ` agreeing with `ι.lft`
    on `none` and on the lifetimes of `τ`. -/
theorem ty_focus_upd_k [IslandsFin GF CI interpI] {Γ : LftCtx} {τ τ' : Ty} {P : List Proj} {k : Capa} {Pi : PathElems}
    (hp : Ty.PlaceProj Γ τ P k τ' Pi) (hk : k = .mut) (hF : τ.Formed D) (hval : τ.ValidLifetimes Γ)
    {ι : Interp CAtom} {ℓ : PLoc} {g : Option ℚ} :
    Lives (GF := GF) (C := CI) ι Γ ∗ RawI.ownO g (shareIn ι τ) ℓ ⊢@{T}
      upd (interp := interpI) iprop(∃ (ℓ' : PLoc) (X : IProp GF) (g' : Option ℚ),
        ⌜X ⊢ crossed (GF := GF) ℓ P ℓ'⌝ ∧
        (Timed.liftI X ∗ RawI.ownO g' (shareIn ι τ') ℓ' ∗
        Timed.hence iprop(∀ (Γ' : LftCtx) (ρ : Option Lifetime → CAtom) (τn τo : Ty),
          ⌜Γ.live ⊆ Γ'.live ∧ ρ none = ι.lft none ∧ (∀ α ∈ τ.lifetimes, ρ (some α) = ι.lft (some α)) ∧
            Ty.Write τ Pi τn τo ∧ τn.shape = τ'.shape⌝ →
          Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ' -∗
          Timed.liftI X -∗ RawI.ownO g' (shareIn { ι with lft := ρ } τn) ℓ' -∗
            upd (interp := interpI) (RawI.ownO g (shareIn { ι with lft := ρ } τo) ℓ)))) := by
  induction hp using Ty.PlaceProj.rec generalizing ℓ g with
  | @base τ₀ _ _ _ hP hPi =>
    subst hP hPi hk
    iintro ⟨-, HO⟩
    imodintro
    iexists ℓ, emp, g
    isplit
    · ipureintro; rw [crossed_nil]; exact pure_intro rfl
    isplitl []
    · rw [liftI_emp]; iempintro
    isplitl [HO]; iexact HO
    have hst : (emp : T) ⊢@{T} iprop(∀ (Γ' : LftCtx) (ρ : Option Lifetime → CAtom) (τn τo : Ty),
        ⌜Γ.live ⊆ Γ'.live ∧ ρ none = ι.lft none ∧ (∀ α ∈ τ₀.lifetimes, ρ (some α) = ι.lft (some α)) ∧
          Ty.Write τ₀ [] τn τo ∧ τn.shape = τ₀.shape⌝ →
        Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ' -∗
        Timed.liftI emp -∗ RawI.ownO g (shareIn { ι with lft := ρ } τn) ℓ -∗
          upd (interp := interpI) (RawI.ownO g (shareIn { ι with lft := ρ } τo) ℓ)) := by
      iintro - %Γ' %ρ %τn %τo %⟨-, -, -, hw, -⟩ - - HN
      rw [ty_write_nil_inv hw]; imodintro; iexact HN
    iapply (hence_of_stable stable_emp hst)
    iempintro
  | @derefBox v₀ τ₀ τ_out ps P' ps' Pi' k_m hv hP hPi hp' ih =>
    subst hv hP hPi hk
    have hF₀ : τ₀.Formed D := by cases hF with | box h => exact h
    have hval₀ : τ₀.ValidLifetimes Γ := by simpa [Ty.ValidLifetimes, Ty.allLifetimes] using hval
    iintro ⟨#HG, HO⟩
    rw [show shareIn ι (.box τ₀) = .ptr (.box (ι.shapeOf τ₀)) (shareIn ι τ₀) by rw [shareIn_box]]
    imod (focus_box_open (GF := GF) (g := g) (b := .box (ι.shapeOf τ₀))
      (τ := shareIn ι τ₀) (ℓ := ℓ) rfl) $$ HO with ⟨%ℓ₁, Hp, Htk, HO₁⟩
    have htk : boxTok (GF := GF) (Loc := PLoc) (K := BCK) (.box (ι.shapeOf τ₀)) ℓ₁ ⊢@{T}
        Timed.liftI (Mem.boxTok (GF := GF) (.box (ι.shapeOf τ₀)) ℓ₁) := by
      unfold boxTok Mem.boxTok; rw [plMem_isBox]; simp [Leaf.isRef]
    ihave Htk := htk $$ Htk
    ihave HO₁ := (show RawI.ownI (GF := GF) (shareIn ι τ₀) ℓ₁ ⊢@{T} RawI.ownO none (shareIn ι τ₀) ℓ₁ by
      rw [ownO_none]) $$ HO₁
    imod ih rfl hF₀ hval₀ $$ [HO₁] with ⟨%ℓ', %X, %g', %hX, HX, HO', HK⟩
    · isplitl []; iexact HG; iexact HO₁
    imodintro
    iexists ℓ', iprop(Mem.ptr ℓ (.box (ι.shapeOf τ₀)) ℓ₁ (shareIn ι τ₀).layout ∗
      Mem.boxTok (.box (ι.shapeOf τ₀)) ℓ₁ ∗ X), g'
    isplit
    · ipureintro
      rw [crossed_deref]
      iintro ⟨Hp, Htk, HX⟩
      iexists _, ℓ₁, _
      iframe Hp Htk
      iapply hX; iexact HX
    isplitl [Hp Htk HX]
    · iapply liftI_sepI.2; isplitl [Hp]; iexact Hp
      iapply liftI_sepI.2; isplitl [Htk]; iexact Htk; iexact HX
    isplitl [HO']; iexact HO'
    have hstep : Timed.hence iprop(∀ (Γ' : LftCtx) (ρ : Option Lifetime → CAtom) (τn τo : Ty),
        ⌜Γ.live ⊆ Γ'.live ∧ ρ none = ι.lft none ∧ (∀ α ∈ τ₀.lifetimes, ρ (some α) = ι.lft (some α)) ∧
          Ty.Write τ₀ Pi' τn τo ∧ τn.shape = τ_out.shape⌝ →
        Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ' -∗
        Timed.liftI X -∗ RawI.ownO g' (shareIn { ι with lft := ρ } τn) ℓ' -∗
          upd (interp := interpI) (RawI.ownO none (shareIn { ι with lft := ρ } τo) ℓ₁)) ⊢@{T}
        iprop(∀ (Γ' : LftCtx) (ρ : Option Lifetime → CAtom) (τn τo : Ty),
          ⌜Γ.live ⊆ Γ'.live ∧ ρ none = ι.lft none ∧ (∀ α ∈ (Ty.box τ₀).lifetimes, ρ (some α) = ι.lft (some α)) ∧
            Ty.Write (.box τ₀) (.deref :: Pi') τn τo ∧ τn.shape = τ_out.shape⌝ →
          Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ' -∗
          Timed.liftI iprop(Mem.ptr ℓ (.box (ι.shapeOf τ₀)) ℓ₁ (shareIn ι τ₀).layout ∗
            Mem.boxTok (.box (ι.shapeOf τ₀)) ℓ₁ ∗ X) -∗
          RawI.ownO g' (shareIn { ι with lft := ρ } τn) ℓ' -∗
            upd (interp := interpI) (RawI.ownO g (shareIn { ι with lft := ρ } τo) ℓ)) := by
      iintro HK %Γ' %ρ %τn %τo %⟨hΓ', h0, hρ, hw, hsh⟩ #HG' HNX HN
      ihave ⟨Hp, Hrest⟩ := liftI_sepI.1 $$ HNX
      ihave ⟨Htk, HX⟩ := liftI_sepI.1 $$ Hrest
      obtain ⟨τ₁, rfl, hw'⟩ := ty_write_box_inv hw
      have hsh₁ : τ₁.shape = τ₀.shape := Inv.tyWrite_shape hw' hp'.toRead hsh
      ihave HK := hence_elimT $$ HK
      ihave HBo := HK $$ %Γ' %ρ %τn %τ₁
        %⟨hΓ', h0, fun α hα => hρ α (by simpa [Ty.lifetimes] using hα), hw', hsh⟩ HG' HX HN
      imod HBo
      imodintro
      rw [show shareIn { ι with lft := ρ } (.box τ₁) =
          .ptr (.box (ι.shapeOf τ₀)) (shareIn { ι with lft := ρ } τ₁) by
        rw [shareIn_box]; exact congrArg (Share.ptr · _) (congrArg Shape.box (shapeOf_eq (ι := ι) hsh₁))]
      ihave Htk := (show Timed.liftI (Mem.boxTok (GF := GF) (.box (ι.shapeOf τ₀)) ℓ₁) ⊢@{T}
          boxTok (GF := GF) (Loc := PLoc) (K := BCK) (.box (ι.shapeOf τ₀)) ℓ₁ by
        unfold boxTok Mem.boxTok; rw [plMem_isBox]; simp [Leaf.isRef]) $$ Htk
      ihave HBo := (show RawI.ownO none (shareIn { ι with lft := ρ } τ₁) ℓ₁ ⊢@{T}
          RawI.ownI (shareIn { ι with lft := ρ } τ₁) ℓ₁ by rw [ownO_none]) $$ HBo
      ihave ⟨%σ'', HF, HS⟩ := ownI_unfold (GF := GF) (τ := shareIn { ι with lft := ρ } τ₁) (ℓ := ℓ₁) $$ HBo
      ihave ⟨%hl', HF⟩ := satF_layout (GF := GF) (σ := σ'') (τ := shareIn { ι with lft := ρ } τ₁) (ℓ := ℓ₁) (ℓ' := ℓ₁) $$ HF
      iapply (ownO_cellS (GF := GF) (g := g) (σ := .ptr (.box (ι.shapeOf τ₀)) (.pin (Mem.addr GF ℓ₁) σ''))
        (τ := .ptr (.box (ι.shapeOf τ₀)) (shareIn { ι with lft := ρ } τ₁)) (ℓ := ℓ) (.ptr _ _))
      isplitl [HF]
      · iapply (satF_ptr (GF := GF) (b := .box (ι.shapeOf τ₀)) (ℓ := ℓ) (ℓ' := ℓ₁) (σ := σ'')
          (υ := shareIn { ι with lft := ρ } τ₁) (fun _ => .inl (over_shareIn { ι with lft := ρ } τ₁).pinOf))
        iexact HF
      have hlay_eq : σ''.layout = (shareIn ι τ₀).layout := by
        rw [hl', layout_shareIn, layout_shareIn]
        exact layoutOf_eq (ι := ι) hsh₁
      iapply (rawI_ptr_pin (GF := GF) (σ := σ'') (ℓ := ℓ) (b := .box (ι.shapeOf τ₀)) (ℓ' := ℓ₁)
        hlay_eq (fun h => by cases h))
      iframe Hp Htk HS
    iapply (hence_of_stable stable_hence hstep) $$ HK
  | @derefMutBorrow v₀ τ_out α τ_p τ_c ps P' ps' Pi' k_m hv hP hPi hp' _ ih =>
    subst hv hP hPi hk
    have hF₀ : τ_c.Formed D := by cases hF with | mutBorrow _ _ h => exact h
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    have hα : LftLive Γ α := by
      have := hval.1
      simpa [LftValid, LftLiveOpt, LftLive, LftVar.toFree?] using this
    have hval₀ : τ_c.ValidLifetimes Γ := hval.2.2
    have e : ∀ (ρ : Option Lifetime → CAtom) (τ₁ : Ty),
        shareIn { ι with lft := ρ } (.mutBorrow (some α) τ_p τ₁) =
        .ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ₁))
          (.life (.edit (shareIn { ι with lft := ρ } τ₁) (shareIn { ι with lft := ρ } τ_p))
            (ρ (some α)) (.none (ι.layoutOf τ₁))) := fun ρ τ₁ => by
      rw [shareIn_mutBorrow]; rfl
    iintro ⟨#HG, HO⟩
    ihave #Hα := (lives_openable (GF := GF) (ι := ι) hα) $$ HG
    rw [show shareIn ι (.mutBorrow (some α) τ_p τ_c) =
        .ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c))
          (.life (.edit (shareIn ι τ_c) (shareIn ι τ_p)) (ι.lft (some α)) (.none (ι.layoutOf τ_c))) by
      rw [shareIn_mutBorrow]; rfl]
    imod (focus_edit_stable (GF := GF) (g := g)
      (b := .mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c))
      (C := shareIn ι τ_c) (P := shareIn ι τ_p) (a := ι.lft (some α)) (L := ι.layoutOf τ_c) (ℓ := ℓ) rfl)
      $$ [HO] with ⟨%ℓ₁, %l, Hp, HO₁, HB⟩
    · isplitl []; iexact Hα; iexact HO
    ihave HO₁ := (show RawI.ownG (GF := GF) l (shareIn ι τ_c) ℓ₁ ⊢@{T} RawI.ownO (some l) (shareIn ι τ_c) ℓ₁ by
      rw [ownO_some]) $$ HO₁
    imod ih rfl hF₀ hval₀ $$ [HO₁] with ⟨%ℓ', %X, %g', %hX, HX, HO', HK⟩
    · isplitl []; iexact HG; iexact HO₁
    imodintro
    iexists ℓ', iprop(Mem.ptr ℓ (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) ℓ₁ (ι.layoutOf τ_c) ∗ X), g'
    isplit
    · ipureintro
      rw [crossed_deref]
      iintro ⟨Hp, HX⟩
      iexists _, ℓ₁, _
      iframe Hp
      isplitl []
      · iapply (Mem.boxTok_not (GF := GF) (Loc := PLoc) (ℓ' := ℓ₁)
          (b := .mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) rfl); iempintro
      · iapply hX; iexact HX
    isplitl [Hp HX]
    · iapply liftI_sepI.2; isplitl [Hp]; iexact Hp; iexact HX
    isplitl [HO']; iexact HO'
    have hstep : iprop(
        Timed.hence iprop(∀ C', Timed.liftI (Mem.ptr ℓ (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) ℓ₁ (ι.layoutOf τ_c)) -∗
          RawI.ownG (GF := GF) l C' ℓ₁ -∗
          upd (interp := interpI) (RawI.ownO (GF := GF) g
            (.ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c))
              (.life (.edit C' (shareIn ι τ_p)) (ι.lft (some α)) (.none (ι.layoutOf τ_c)))) ℓ)) ∗
        Timed.hence iprop(∀ (Γ' : LftCtx) (ρ : Option Lifetime → CAtom) (τn τo : Ty),
          ⌜Γ.live ⊆ Γ'.live ∧ ρ none = ι.lft none ∧ (∀ α ∈ τ_c.lifetimes, ρ (some α) = ι.lft (some α)) ∧
            Ty.Write τ_c Pi' τn τo ∧ τn.shape = τ_out.shape⌝ →
          Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ' -∗
          Timed.liftI X -∗ RawI.ownO g' (shareIn { ι with lft := ρ } τn) ℓ' -∗
            upd (interp := interpI) (RawI.ownO (some l) (shareIn { ι with lft := ρ } τo) ℓ₁))) ⊢@{T}
        iprop(∀ (Γ' : LftCtx) (ρ : Option Lifetime → CAtom) (τn τo : Ty),
          ⌜Γ.live ⊆ Γ'.live ∧ ρ none = ι.lft none ∧
            (∀ γ ∈ (Ty.mutBorrow (some α) τ_p τ_c).lifetimes, ρ (some γ) = ι.lft (some γ)) ∧
            Ty.Write (.mutBorrow (some α) τ_p τ_c) (.deref :: Pi') τn τo ∧ τn.shape = τ_out.shape⌝ →
          Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ' -∗
          Timed.liftI iprop(Mem.ptr ℓ (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) ℓ₁ (ι.layoutOf τ_c) ∗ X) -∗
          RawI.ownO g' (shareIn { ι with lft := ρ } τn) ℓ' -∗
            upd (interp := interpI) (RawI.ownO g (shareIn { ι with lft := ρ } τo) ℓ)) := by
      iintro ⟨HB, HK⟩ %Γ' %ρ %τn %τo %⟨hΓ', h0, hρ, hw, hsh⟩ #HG' HNX HN
      ihave ⟨Hp, HX⟩ := liftI_sepI.1 $$ HNX
      obtain ⟨τ₁, rfl, hw'⟩ := ty_write_mutBorrow_inv hw
      have hsh₁ : τ₁.shape = τ_c.shape := Inv.tyWrite_shape hw' hp'.toRead hsh
      have hρc : ∀ γ ∈ τ_c.lifetimes, ρ (some γ) = ι.lft (some γ) := fun γ hγ =>
        hρ γ (by simp [Ty.lifetimes, hγ])
      have hρp : shareIn { ι with lft := ρ } τ_p = shareIn ι τ_p :=
        shareIn_lft_congr_all h0 fun γ hγ => hρ γ (by simp [Ty.lifetimes, hγ])
      have hρα : ρ (some α) = ι.lft (some α) := hρ α (by simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?])
      ihave HK := hence_elimT $$ HK
      ihave HBo := HK $$ %Γ' %ρ %τn %τ₁ %⟨hΓ', h0, hρc, hw', hsh⟩ HG' HX HN
      imod HBo
      ihave HBo := (show RawI.ownO (some l) (shareIn { ι with lft := ρ } τ₁) ℓ₁ ⊢@{T}
        RawI.ownG l (shareIn { ι with lft := ρ } τ₁) ℓ₁ by rw [ownO_some]) $$ HBo
      rw [e ρ τ₁, shapeOf_eq (ι := ι) hsh₁, layoutOf_eq (ι := ι) hsh₁, hρp, hρα]
      ihave HB := hence_elimT $$ HB
      iapply HB $$ %(shareIn { ι with lft := ρ } τ₁) Hp HBo
    iapply (hence_of_stable (stable_sep stable_hence stable_hence) hstep)
    iframe
  | derefShrBorrow _ _ _ _ hk' => subst hk; simp at hk'
  | @enterMutLoan v₀ τ₀ τ_out α P' ps' Pi' k_m hv hPi hdd hp' ih =>
    subst hv hPi hk
    have hF₀ : τ₀.Formed D := by cases hF with | mutLoan _ h => exact h
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    have hval₀ : τ₀.ValidLifetimes Γ := hval.2
    iintro ⟨#HG, HO⟩
    ihave #Hd := (lives_dead (GF := GF) (ι := ι) hdd) $$ HG
    rw [show shareIn ι (.mutLoan (↑α) τ₀) = .life .none (ι.lft α) (shareIn ι τ₀) by
      rw [shareIn_mutLoan, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]]
    ihave HO₁ := (ownO_pull_loan (GF := GF) (Loc := PLoc) (g := g) (a := ι.lft α) (τ := shareIn ι τ₀) (ℓ := ℓ)) $$ [HO]
    · isplitl []; iexact Hd; iexact HO
    imod ih rfl hF₀ hval₀ $$ [HO₁] with ⟨%ℓ', %X, %g', %hX, HX, HO', HK⟩
    · isplitl []; iexact HG; iexact HO₁
    imodintro
    iexists ℓ', X, g'
    isplit; ipureintro; exact hX
    isplitl [HX]; iexact HX
    isplitl [HO']; iexact HO'
    have hstep : iprop(†(ι.lft α).atom ∗
        Timed.hence iprop(∀ (Γ' : LftCtx) (ρ : Option Lifetime → CAtom) (τn τo : Ty),
          ⌜Γ.live ⊆ Γ'.live ∧ ρ none = ι.lft none ∧ (∀ γ ∈ τ₀.lifetimes, ρ (some γ) = ι.lft (some γ)) ∧
            Ty.Write τ₀ Pi' τn τo ∧ τn.shape = τ_out.shape⌝ →
          Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ' -∗
          Timed.liftI X -∗ RawI.ownO g' (shareIn { ι with lft := ρ } τn) ℓ' -∗
            upd (interp := interpI) (RawI.ownO g (shareIn { ι with lft := ρ } τo) ℓ))) ⊢@{T}
        iprop(∀ (Γ' : LftCtx) (ρ : Option Lifetime → CAtom) (τn τo : Ty),
          ⌜Γ.live ⊆ Γ'.live ∧ ρ none = ι.lft none ∧
            (∀ γ ∈ (Ty.mutLoan (↑α) τ₀).lifetimes, ρ (some γ) = ι.lft (some γ)) ∧
            Ty.Write (.mutLoan (↑α) τ₀) (.loan :: Pi') τn τo ∧ τn.shape = τ_out.shape⌝ →
          Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ' -∗
          Timed.liftI X -∗ RawI.ownO g' (shareIn { ι with lft := ρ } τn) ℓ' -∗
            upd (interp := interpI) (RawI.ownO g (shareIn { ι with lft := ρ } τo) ℓ)) := by
      iintro ⟨#Hd, HK⟩ %Γ' %ρ %τn %τo %⟨hΓ', h0, hρ, hw, hsh⟩ #HG' HX HN
      obtain ⟨τ₁, rfl, hw'⟩ := ty_write_mutLoan_inv hw
      have hρ₀ : ∀ γ ∈ τ₀.lifetimes, ρ (some γ) = ι.lft (some γ) := fun γ hγ =>
        hρ γ (by simp [Ty.lifetimes, hγ])
      have hρα : ρ α = ι.lft α := by
        cases α with
        | none => exact h0
        | some a =>
          exact hρ a (by
            rw [Ty.lifetimes, Finset.mem_union]
            left
            simp [LftVar.freeLifetimes, LftVar.toFree?])
      ihave HK := hence_elimT $$ HK
      ihave HBo := HK $$ %Γ' %ρ %τn %τ₁ %⟨hΓ', h0, hρ₀, hw', hsh⟩ HG' HX HN
      imod HBo
      imodintro
      rw [show shareIn { ι with lft := ρ } (.mutLoan (↑α) τ₁) =
          .life .none (ι.lft α) (shareIn { ι with lft := ρ } τ₁) by
        rw [shareIn_mutLoan, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]; exact congrArg (Share.life .none · _) hρα]
      iapply (ownO_into_loan (GF := GF) (Loc := PLoc) (g := g) (a := ι.lft α)
        (τ := shareIn { ι with lft := ρ } τ₁) (ℓ := ℓ))
      isplitl []; iexact Hd; iexact HBo
    iapply (hence_of_stable (stable_sep stable_dead stable_hence) hstep)
    isplitl []; iexact Hd; iexact HK
  | enterShrLoan _ _ hk' => exact (hk' hk).elim
  | @enterResLoan v₀ τ_out τ_p τ_c τ_f α β P' ps' Pi' k_m hv hPi hα _ hp' ih =>
    subst hv hPi hk
    obtain ⟨hF₀, hshf⟩ : τ_c.Formed D ∧ τ_c.shape = τ_f.shape := by
      cases hF with | resLoan _ _ _ hc _ e => exact ⟨hc, e⟩
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    have hval₀ : τ_c.ValidLifetimes Γ := hval.2.2.1
    obtain ⟨a, rfl⟩ : ∃ a, α = some a := by
      cases α with
      | none => exact hα.elim
      | some a => exact ⟨a, rfl⟩
    have ha : LftLive Γ a := by simpa [LftLiveOpt, LftLive] using hα
    have e : ∀ (ρ : Option Lifetime → CAtom) (τ₁ : Ty), τ₁.shape = τ_f.shape →
        shareIn { ι with lft := ρ } (.resLoan (↑(some a)) τ_p τ₁ (↑β) τ_f) =
        .life (.edit (shareIn { ι with lft := ρ } τ₁) (shareIn { ι with lft := ρ } τ_p))
          (ρ (some a)) (.life .none (ρ β) (shareIn { ι with lft := ρ } τ_f)) := fun ρ τ₁ hs => by
      rw [shareIn_resLoan hs, LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt,
        LftVar.toFree?_ofOpt, LftVar.toFree?_ofOpt]
    iintro ⟨#HG, HO⟩
    ihave #Ha := (lives_openable (GF := GF) (ι := ι) ha) $$ HG
    rw [show shareIn ι (.resLoan (↑(some a)) τ_p τ_c (↑β) τ_f) =
        .life (.edit (shareIn ι τ_c) (shareIn ι τ_p)) (ι.lft (some a))
          (.life .none (ι.lft β) (shareIn ι τ_f)) from e ι.lft τ_c hshf]
    imod (own_owner_open_stable (GF := GF) (g := g) (C := shareIn ι τ_c) (P := shareIn ι τ_p)
      (a := ι.lft (some a)) (b := ι.lft β) (U := shareIn ι τ_f) (ℓ := ℓ)) $$ [HO]
      with ⟨%l, HO₁, HB⟩
    · isplitl []; iexact Ha; iexact HO
    ihave HO₁ := (show RawI.ownG (GF := GF) l (shareIn ι τ_c) ℓ ⊢@{T} RawI.ownO (some l) (shareIn ι τ_c) ℓ by
      rw [ownO_some]) $$ HO₁
    imod ih rfl hF₀ hval₀ $$ [HO₁] with ⟨%ℓ', %X, %g', %hX, HX, HO', HK⟩
    · isplitl []; iexact HG; iexact HO₁
    imodintro
    iexists ℓ', X, g'
    isplit; ipureintro; exact hX
    isplitl [HX]; iexact HX
    isplitl [HO']; iexact HO'
    have hstep : iprop(
        Timed.hence iprop(∀ C', Timed.openable (ι.lft (some a)).atom -∗ RawI.ownG (GF := GF) l C' ℓ -∗
          upd (interp := interpI) (RawI.ownO (GF := GF) g
            (.life (.edit C' (shareIn ι τ_p)) (ι.lft (some a)) (.life .none (ι.lft β) (shareIn ι τ_f))) ℓ)) ∗
        Timed.hence iprop(∀ (Γ' : LftCtx) (ρ : Option Lifetime → CAtom) (τn τo : Ty),
          ⌜Γ.live ⊆ Γ'.live ∧ ρ none = ι.lft none ∧ (∀ γ ∈ τ_c.lifetimes, ρ (some γ) = ι.lft (some γ)) ∧
            Ty.Write τ_c Pi' τn τo ∧ τn.shape = τ_out.shape⌝ →
          Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ' -∗
          Timed.liftI X -∗ RawI.ownO g' (shareIn { ι with lft := ρ } τn) ℓ' -∗
            upd (interp := interpI) (RawI.ownO (some l) (shareIn { ι with lft := ρ } τo) ℓ))) ⊢@{T}
        iprop(∀ (Γ' : LftCtx) (ρ : Option Lifetime → CAtom) (τn τo : Ty),
          ⌜Γ.live ⊆ Γ'.live ∧ ρ none = ι.lft none ∧
            (∀ γ ∈ (Ty.resLoan (↑(some a)) τ_p τ_c (↑β) τ_f).lifetimes, ρ (some γ) = ι.lft (some γ)) ∧
            Ty.Write (.resLoan (↑(some a)) τ_p τ_c (↑β) τ_f) (.loan :: Pi') τn τo ∧ τn.shape = τ_out.shape⌝ →
          Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ' -∗
          Timed.liftI X -∗ RawI.ownO g' (shareIn { ι with lft := ρ } τn) ℓ' -∗
            upd (interp := interpI) (RawI.ownO g (shareIn { ι with lft := ρ } τo) ℓ)) := by
      iintro ⟨HB, HK⟩ %Γ' %ρ %τn %τo %⟨hΓ', h0, hρ, hw, hsh⟩ #HG' HX HN
      obtain ⟨τ₁, rfl, hw'⟩ := ty_write_resLoan_inv hw
      have hsh₁ : τ₁.shape = τ_c.shape := Inv.tyWrite_shape hw' hp'.toRead hsh
      have hρc : ∀ γ ∈ τ_c.lifetimes, ρ (some γ) = ι.lft (some γ) := fun γ hγ =>
        hρ γ (by simp [Ty.lifetimes, hγ])
      have hρp : shareIn { ι with lft := ρ } τ_p = shareIn ι τ_p :=
        shareIn_lft_congr_all h0 fun γ hγ => hρ γ (by simp [Ty.lifetimes, hγ])
      have hρf : shareIn { ι with lft := ρ } τ_f = shareIn ι τ_f :=
        shareIn_lft_congr_all h0 fun γ hγ => hρ γ (by simp [Ty.lifetimes, hγ])
      have hρa : ρ (some a) = ι.lft (some a) :=
        hρ a (by
          simp only [Ty.lifetimes, Finset.mem_union]
          left; left; left; left
          simp [LftVar.freeLifetimes, LftVar.toFree?])
      have hρb : ρ β = ι.lft β := by
        cases β with
        | none => exact h0
        | some b =>
          exact hρ b (by
            simp only [Ty.lifetimes, Finset.mem_union]
            left; right
            simp [LftVar.freeLifetimes, LftVar.toFree?])
      ihave HK := hence_elimT $$ HK
      ihave HBo := HK $$ %Γ' %ρ %τn %τ₁ %⟨hΓ', h0, hρc, hw', hsh⟩ HG' HX HN
      imod HBo
      ihave HBo := (show RawI.ownO (some l) (shareIn { ι with lft := ρ } τ₁) ℓ ⊢@{T}
        RawI.ownG l (shareIn { ι with lft := ρ } τ₁) ℓ by rw [ownO_some]) $$ HBo
      have ha' : LftLive Γ' a := hΓ' ha
      ihave #Ha' : Timed.openable (ι.lft (some a)).atom $$ []
      · rw [← hρa]
        iapply (lives_openable (GF := GF) (ι := { ι with lft := ρ }) ha')
        iexact HG'
      rw [e ρ τ₁ (hsh₁.trans hshf), hρp, hρf, hρa, hρb]
      ihave HB := hence_elimT $$ HB
      iapply HB $$ %(shareIn { ι with lft := ρ } τ₁) Ha' HBo
    iapply (hence_of_stable (stable_sep stable_hence stable_hence) hstep)
    iframe
  | @fieldTuple v₀ τ_out τs i ps P' ps' Pi' k_m hv hP hPi hi hp' ih =>
    subst hv hP hPi hk
    have hF₀ : τs[i].Formed D := by cases hF with | tuple h => exact h _ (List.getElem_mem hi)
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    have hval₀ : τs[i].ValidLifetimes Γ := hval _ (List.getElem_mem hi)
    iintro ⟨#HG, HO⟩
    rw [shareIn_tuple]
    have hi' : i < (τs.map (shareIn ι)).length := by simpa using hi
    have hFoc := focus_tuple_stable (GF := GF) (g := g) (τs := τs.map (shareIn ι)) (ℓ := ℓ) hi'
    rw [List.length_map, List.getElem_map] at hFoc
    imod hFoc $$ HO with ⟨Hn, HO₁, HB⟩
    ihave HO₁ := (show RawI.ownI (GF := GF) (shareIn ι τs[i]) (Mem.field GF ℓ i) ⊢@{T}
      RawI.ownO none (shareIn ι τs[i]) (Mem.field GF ℓ i) by rw [ownO_none]) $$ HO₁
    imod ih rfl hF₀ hval₀ $$ [HO₁] with ⟨%ℓ', %X, %g', %hX, HX, HO', HK⟩
    · isplitl []; iexact HG; iexact HO₁
    imodintro
    iexists ℓ', iprop(Mem.node ℓ τs.length ∗ X), g'
    isplit
    · ipureintro
      rw [crossed_tuple]
      iintro ⟨Hn, HX⟩
      iexists τs.length
      isplitr [Hn HX]
      · ipureintro; exact hi
      isplitl [Hn]; iexact Hn
      iapply hX; iexact HX
    isplitl [Hn HX]
    · iapply liftI_sepI.2; isplitl [Hn]; iexact Hn; iexact HX
    isplitl [HO']; iexact HO'
    have hstep : iprop(
        Timed.hence iprop(∀ υ, Timed.liftI (Mem.node ℓ τs.length) -∗
          RawI.ownI (GF := GF) υ (Mem.field GF ℓ i) -∗
          RawI.ownO (GF := GF) g (.tuple ((τs.map (shareIn ι)).set i υ)) ℓ) ∗
        Timed.hence iprop(∀ (Γ' : LftCtx) (ρ : Option Lifetime → CAtom) (τn τo : Ty),
          ⌜Γ.live ⊆ Γ'.live ∧ ρ none = ι.lft none ∧ (∀ γ ∈ τs[i].lifetimes, ρ (some γ) = ι.lft (some γ)) ∧
            Ty.Write τs[i] Pi' τn τo ∧ τn.shape = τ_out.shape⌝ →
          Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ' -∗
          Timed.liftI X -∗ RawI.ownO g' (shareIn { ι with lft := ρ } τn) ℓ' -∗
            upd (interp := interpI) (RawI.ownO none (shareIn { ι with lft := ρ } τo) (Mem.field GF ℓ i)))) ⊢@{T}
        iprop(∀ (Γ' : LftCtx) (ρ : Option Lifetime → CAtom) (τn τo : Ty),
          ⌜Γ.live ⊆ Γ'.live ∧ ρ none = ι.lft none ∧
            (∀ γ ∈ (Ty.tuple τs).lifetimes, ρ (some γ) = ι.lft (some γ)) ∧
            Ty.Write (.tuple τs) (.field i :: Pi') τn τo ∧ τn.shape = τ_out.shape⌝ →
          Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ' -∗
          Timed.liftI iprop(Mem.node ℓ τs.length ∗ X) -∗ RawI.ownO g' (shareIn { ι with lft := ρ } τn) ℓ' -∗
            upd (interp := interpI) (RawI.ownO g (shareIn { ι with lft := ρ } τo) ℓ)) := by
      iintro ⟨HB, HK⟩ %Γ' %ρ %τn %τo %⟨hΓ', h0, hρ, hw, hsh⟩ #HG' HNX HN
      ihave ⟨Hn, HX⟩ := liftI_sepI.1 $$ HNX
      obtain ⟨τ₁, rfl, hw'⟩ := ty_write_tuple_inv hi hw
      have hρi : ∀ γ ∈ τs[i].lifetimes, ρ (some γ) = ι.lft (some γ) := fun γ hγ =>
        hρ γ (by simpa [Ty.lifetimes, Tys.lifetimes] using mem_lifetimes_of_mem_list (List.getElem_mem hi) hγ)
      ihave HK := hence_elimT $$ HK
      ihave HBo := HK $$ %Γ' %ρ %τn %τ₁ %⟨hΓ', h0, hρi, hw', hsh⟩ HG' HX HN
      imod HBo
      imodintro
      ihave HBo := (show RawI.ownO none (shareIn { ι with lft := ρ } τ₁) (Mem.field GF ℓ i) ⊢@{T}
        RawI.ownI (shareIn { ι with lft := ρ } τ₁) (Mem.field GF ℓ i) by rw [ownO_none]) $$ HBo
      have hmap : (τs.set i τ₁).map (shareIn { ι with lft := ρ }) =
          (τs.map (shareIn ι)).set i (shareIn { ι with lft := ρ } τ₁) := by
        refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
        simp only [List.getElem_map, List.getElem_set]
        split
        · rfl
        · exact shareIn_lft_congr_all h0 fun γ hγ =>
            hρ γ (by simpa [Ty.lifetimes, Tys.lifetimes] using mem_lifetimes_of_mem_list (List.getElem_mem (by simpa using h₁)) hγ)
      rw [shareIn_tuple, hmap]
      ihave HB := hence_elimT $$ HB
      iapply HB $$ %(shareIn { ι with lft := ρ } τ₁) Hn HBo
    iapply (hence_of_stable (stable_sep stable_hence stable_hence) hstep)
    iframe
  | @fieldCons v₀ τ_out T_name n τs υs f ps P' ps' Pi' k_m hv hP hPi hf hp' ih =>
    subst hv hP hPi hk
    have hF₀ : υs[f].Formed D := by cases hF with | cons _ h => exact h _ (List.getElem_mem hf)
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    have hval₀ : υs[f].ValidLifetimes Γ := hval _ (List.getElem_mem hf)
    iintro ⟨#HG, HO⟩
    rw [shareIn_cons]
    have hf' : f < (υs.map (shareIn ι)).length := by simpa using hf
    have hFoc := focus_con_stable (GF := GF) (g := g) (b := .adt T_name (τs.map ι.shapeOf)) (n := n)
      (σs := υs.map (shareIn ι)) (ℓ := ℓ) hf'
    rw [List.length_map, List.getElem_map] at hFoc
    imod hFoc $$ HO with ⟨Hn, HO₁, HB⟩
    ihave HO₁ := (show RawI.ownI (GF := GF) (shareIn ι υs[f]) (Mem.cfield GF ℓ n f) ⊢@{T}
      RawI.ownO none (shareIn ι υs[f]) (Mem.cfield GF ℓ n f) by rw [ownO_none]) $$ HO₁
    imod ih rfl hF₀ hval₀ $$ [HO₁] with ⟨%ℓ', %X, %g', %hX, HX, HO', HK⟩
    · isplitl []; iexact HG; iexact HO₁
    imodintro
    iexists ℓ', iprop(Mem.cnode ℓ (.adt T_name (τs.map ι.shapeOf)) n υs.length ∗ X), g'
    isplit
    · ipureintro
      rw [crossed]
      iintro ⟨Hn, HX⟩
      iexists _, υs.length
      isplitr [Hn HX]
      · ipureintro; exact hf
      isplitl [Hn]; iexact Hn
      iapply hX; iexact HX
    isplitl [Hn HX]
    · iapply liftI_sepI.2; isplitl [Hn]; iexact Hn; iexact HX
    isplitl [HO']; iexact HO'
    have hstep : iprop(
        Timed.hence iprop(∀ υ, Timed.liftI (Mem.cnode ℓ (.adt T_name (τs.map ι.shapeOf)) n υs.length) -∗
          RawI.ownI (GF := GF) υ (Mem.cfield GF ℓ n f) -∗
          RawI.ownO (GF := GF) g (.con (.adt T_name (τs.map ι.shapeOf)) n ((υs.map (shareIn ι)).set f υ)) ℓ) ∗
        Timed.hence iprop(∀ (Γ' : LftCtx) (ρ : Option Lifetime → CAtom) (τn τo : Ty),
          ⌜Γ.live ⊆ Γ'.live ∧ ρ none = ι.lft none ∧ (∀ γ ∈ υs[f].lifetimes, ρ (some γ) = ι.lft (some γ)) ∧
            Ty.Write υs[f] Pi' τn τo ∧ τn.shape = τ_out.shape⌝ →
          Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ' -∗
          Timed.liftI X -∗ RawI.ownO g' (shareIn { ι with lft := ρ } τn) ℓ' -∗
            upd (interp := interpI) (RawI.ownO none (shareIn { ι with lft := ρ } τo) (Mem.cfield GF ℓ n f)))) ⊢@{T}
        iprop(∀ (Γ' : LftCtx) (ρ : Option Lifetime → CAtom) (τn τo : Ty),
          ⌜Γ.live ⊆ Γ'.live ∧ ρ none = ι.lft none ∧
            (∀ γ ∈ (Ty.cons T_name n τs υs).lifetimes, ρ (some γ) = ι.lft (some γ)) ∧
            Ty.Write (.cons T_name n τs υs) (.field f :: Pi') τn τo ∧ τn.shape = τ_out.shape⌝ →
          Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ' -∗
          Timed.liftI iprop(Mem.cnode ℓ (.adt T_name (τs.map ι.shapeOf)) n υs.length ∗ X) -∗
          RawI.ownO g' (shareIn { ι with lft := ρ } τn) ℓ' -∗
            upd (interp := interpI) (RawI.ownO g (shareIn { ι with lft := ρ } τo) ℓ)) := by
      iintro ⟨HB, HK⟩ %Γ' %ρ %τn %τo %⟨hΓ', h0, hρ, hw, hsh⟩ #HG' HNX HN
      ihave ⟨Hn, HX⟩ := liftI_sepI.1 $$ HNX
      obtain ⟨υ₁, rfl, hw'⟩ := ty_write_cons_inv hf hw
      have hρf : ∀ γ ∈ υs[f].lifetimes, ρ (some γ) = ι.lft (some γ) := fun γ hγ =>
        hρ γ (by simpa [Ty.lifetimes, Tys.lifetimes] using mem_lifetimes_of_mem_list (List.getElem_mem hf) hγ)
      ihave HK := hence_elimT $$ HK
      ihave HBo := HK $$ %Γ' %ρ %τn %υ₁ %⟨hΓ', h0, hρf, hw', hsh⟩ HG' HX HN
      imod HBo
      imodintro
      ihave HBo := (show RawI.ownO none (shareIn { ι with lft := ρ } υ₁) (Mem.cfield GF ℓ n f) ⊢@{T}
        RawI.ownI (shareIn { ι with lft := ρ } υ₁) (Mem.cfield GF ℓ n f) by rw [ownO_none]) $$ HBo
      have hmap : (υs.set f υ₁).map (shareIn { ι with lft := ρ }) =
          (υs.map (shareIn ι)).set f (shareIn { ι with lft := ρ } υ₁) := by
        refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
        simp only [List.getElem_map, List.getElem_set]
        split
        · rfl
        · exact shareIn_lft_congr_all h0 fun γ hγ =>
            hρ γ (by simpa [Ty.lifetimes, Tys.lifetimes] using mem_lifetimes_of_mem_list (List.getElem_mem (by simpa using h₁)) hγ)
      rw [shareIn_cons, show τs.map ({ ι with lft := ρ } : Interp CAtom).shapeOf = τs.map ι.shapeOf from rfl, hmap]
      ihave HB := hence_elimT $$ HB
      iapply HB $$ %(shareIn { ι with lft := ρ } υ₁) Hn HBo
    iapply (hence_of_stable (stable_sep stable_hence stable_hence) hstep)
    iframe

theorem ty_focus_upd [IslandsFin GF CI interpI] {Γ : LftCtx} {τ τ' : Ty} {P : List Proj} {Pi : PathElems}
    (hp : Ty.PlaceProj Γ τ P .mut τ' Pi) (hF : τ.Formed D) (hval : τ.ValidLifetimes Γ)
    {ι : Interp CAtom} {ℓ : PLoc} {g : Option ℚ} :
    Lives (GF := GF) (C := CI) ι Γ ∗ RawI.ownO g (shareIn ι τ) ℓ ⊢@{T}
      upd (interp := interpI) iprop(∃ (ℓ' : PLoc) (X : IProp GF) (g' : Option ℚ),
        ⌜X ⊢ crossed (GF := GF) ℓ P ℓ'⌝ ∧
        (Timed.liftI X ∗ RawI.ownO g' (shareIn ι τ') ℓ' ∗
        Timed.hence iprop(∀ (Γ' : LftCtx) (ρ : Option Lifetime → CAtom) (τn τo : Ty),
          ⌜Γ.live ⊆ Γ'.live ∧ ρ none = ι.lft none ∧ (∀ α ∈ τ.lifetimes, ρ (some α) = ι.lft (some α)) ∧
            Ty.Write τ Pi τn τo ∧ τn.shape = τ'.shape⌝ →
          Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ' -∗
          Timed.liftI X -∗ RawI.ownO g' (shareIn { ι with lft := ρ } τn) ℓ' -∗
            upd (interp := interpI) (RawI.ownO g (shareIn { ι with lft := ρ } τo) ℓ)))) :=
  ty_focus_upd_k hp rfl hF hval

private theorem binding_of_pos' {Ω : Env} {x : String} {i : Nat} {τ : Ty} (hx : Ω.pos x = some i)
    (hl : Ω.lookup i = some τ) : Ω.bindings[i]? = some (x, τ) := by
  obtain ⟨hi, hn, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hx
  simp only [Env.lookup, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hl
  rw [List.getElem?_eq_getElem hi, Option.some.injEq]
  rcases h : Ω.bindings[i] with ⟨y, τ'⟩
  rw [h] at hn hl
  simp only [beq_iff_eq] at hn
  simp_all

private theorem envOwnI_split_idx : ∀ (l : List (String × Ty)) (i : Nat) (x : String) (τx : Ty),
    l[i]? = some (x, τx) →
    envOwnI GF D η ι ⟨l⟩ ⊢@{T}
      RawI.ownI (GF := GF) (shareIn ι τx) (η x) ∗
      Timed.hence iprop(∀ (ρ : Option Lifetime → CAtom) (y : String × Ty),
        ⌜ρ none = ι.lft none ∧ (∀ x' υ, (x', υ) ∈ l → ∀ α ∈ υ.lifetimes, ρ (some α) = ι.lft (some α))⌝ →
        RawI.ownI (GF := GF) (shareIn { ι with lft := ρ } y.2) (η y.1) -∗
          envOwnI GF D η { ι with lft := ρ } ⟨l.set i y⟩)
  | [], _, _, _, hb => by simp at hb
  | (x', τ') :: l', 0, x, τx, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    change iprop(RawI.ownI (GF := GF) (shareIn ι τ') (η x') ∗ envOwnI GF D η ι ⟨l'⟩) ⊢@{T} _
    refine sep_mono_right (hence_of_stable envOwnI_stable ?_)
    iintro Hrest %ρ %y %⟨h0, hρ⟩ Hy
    iapply (show iprop(RawI.ownI (shareIn { ι with lft := ρ } y.2) (η y.1) ∗
      envOwnI GF D η { ι with lft := ρ } ⟨l'⟩) ⊢@{T}
      envOwnI GF D η { ι with lft := ρ } ⟨((x', τ') :: l').set 0 y⟩ from .rfl)
    isplitl [Hy]; iexact Hy
    rw [envOwnI_congr (ι' := ι) fun p hp =>
      shareIn_lft_congr_all h0 fun α hα => hρ p.1 p.2 (List.mem_cons_of_mem _ hp) α hα]
    iexact Hrest
  | q :: l', i + 1, x, τx, hb => by
    simp only [List.getElem?_cons_succ] at hb
    change iprop(RawI.ownI (GF := GF) (shareIn ι q.2) (η q.1) ∗ envOwnI GF D η ι ⟨l'⟩) ⊢@{T} _
    iintro ⟨Hq, Hrest⟩
    icases (envOwnI_split_idx l' i x τx hb) $$ Hrest with ⟨Hx, Hback⟩
    isplitl [Hx]; iexact Hx
    have hstep : iprop(RawI.ownI (GF := GF) (shareIn ι q.2) (η q.1) ∗
        Timed.hence iprop(∀ (ρ : Option Lifetime → CAtom) (y : String × Ty),
          ⌜ρ none = ι.lft none ∧ (∀ x' υ, (x', υ) ∈ l' → ∀ α ∈ υ.lifetimes, ρ (some α) = ι.lft (some α))⌝ →
          RawI.ownI (GF := GF) (shareIn { ι with lft := ρ } y.2) (η y.1) -∗
            envOwnI GF D η { ι with lft := ρ } ⟨l'.set i y⟩)) ⊢@{T}
        iprop(∀ (ρ : Option Lifetime → CAtom) (y : String × Ty),
          ⌜ρ none = ι.lft none ∧ (∀ x' υ, (x', υ) ∈ q :: l' → ∀ α ∈ υ.lifetimes, ρ (some α) = ι.lft (some α))⌝ →
          RawI.ownI (GF := GF) (shareIn { ι with lft := ρ } y.2) (η y.1) -∗
            envOwnI GF D η { ι with lft := ρ } ⟨(q :: l').set (i + 1) y⟩) := by
      iintro ⟨Hq, Hback⟩ %ρ %y %⟨h0, hρ⟩ Hy
      iapply (show iprop(RawI.ownI (shareIn { ι with lft := ρ } q.2) (η q.1) ∗
        envOwnI GF D η { ι with lft := ρ } ⟨l'.set i y⟩) ⊢@{T}
        envOwnI GF D η { ι with lft := ρ } ⟨(q :: l').set (i + 1) y⟩ from .rfl)
      isplitl [Hq]
      · rw [shareIn_lft_congr_all h0 fun α hα => hρ q.1 q.2 List.mem_cons_self α hα]
        iexact Hq
      · ihave Hback := hence_elimT $$ Hback
        iapply Hback $$ %ρ %y %⟨h0, fun x' υ hm => hρ x' υ (List.mem_cons_of_mem _ hm)⟩ Hy
    iapply (hence_of_stable (stable_sep (ownI_stable _ _) stable_hence) hstep)
    iframe

/-- Focus on a mutable place in `Ω` inside `ClG`, returning a `Stable` (`Timed.hence`) way back
    polymorphic in any lifetime context extension `Γ'` (`Γ.live ⊆ Γ'.live`) and naming `ρ` agreeing
    with `ι.lft` on `none` and on all lifetimes of `Ω`. -/
theorem env_focus_share [IslandsFin GF CI interpI] {p : Place} {τ : Ty} {π : Path}
    (hp : Env.PlaceProj Γ Ω p .mut τ π) (hok : EnvOk D Γ Ω) :
    ClG (interpR := interpI) ι F Γ iprop(envOwnI GF D η ι Ω ∗ J) ⊢
      |==> ClG ι F Γ iprop((∃ (ℓ' : PLoc) (X : IProp GF) (g : Option ℚ),
        ⌜X ⊢ crossed (GF := GF) (η p.var) p.projs ℓ'⌝ ∧
        (Timed.liftI X ∗ RawI.ownO g (shareIn ι τ) ℓ' ∗
        Timed.hence iprop(∀ (Γ' : LftCtx) (ρ : Option Lifetime → CAtom) (τn : Ty) (Ω' : Env),
          ⌜Γ.live ⊆ Γ'.live ∧ ρ none = ι.lft none ∧
            (∀ x υ, (x, υ) ∈ Ω.bindings → ∀ α ∈ υ.lifetimes, ρ (some α) = ι.lft (some α)) ∧
            Env.Write Ω π τn Ω' ∧ τn.shape = τ.shape⌝ →
          Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ' -∗
          Timed.liftI X -∗ RawI.ownO g (shareIn { ι with lft := ρ } τn) ℓ' -∗
            upd (interp := interpI) (envOwnI GF D η { ι with lft := ρ } Ω')))) ∗ J) := by
  obtain ⟨e₁, e₂, hx, hl, htp⟩ := hp
  subst e₁ e₂
  rename_i x P i τx Pi
  have hb := binding_of_pos' hx hl
  have hmem : (x, τx) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hFx : τx.Formed D := hok.2 x τx hmem
  have hvx : τx.ValidLifetimes Γ := hok.1 x τx hmem
  obtain ⟨l⟩ := Ω
  refine (clG_lives (GF := GF)).trans ((clG_mono ?_).trans clG_run)
  iintro ⟨#HG, Henv, HJ⟩
  icases (envOwnI_split_idx l i x τx hb) $$ Henv with ⟨Hx, Hback⟩
  ihave Hx := (show RawI.ownI (GF := GF) (shareIn ι τx) (η x) ⊢@{T}
    RawI.ownO none (shareIn ι τx) (η x) by rw [ownO_none]) $$ Hx
  imod (ty_focus_upd htp hFx hvx (g := none)) $$ [Hx] with ⟨%ℓ', %X, %g', %hX, HX, HO', HK⟩
  · isplitl []; iexact HG; iexact Hx
  imodintro
  iframe HJ
  iexists ℓ', X, g'
  isplit; ipureintro; exact hX
  isplitl [HX]; iexact HX
  isplitl [HO']; iexact HO'
  have hstep : iprop(
      Timed.hence iprop(∀ (ρ : Option Lifetime → CAtom) (y : String × Ty),
        ⌜ρ none = ι.lft none ∧ (∀ x' υ, (x', υ) ∈ l → ∀ α ∈ υ.lifetimes, ρ (some α) = ι.lft (some α))⌝ →
        RawI.ownI (GF := GF) (shareIn { ι with lft := ρ } y.2) (η y.1) -∗
          envOwnI GF D η { ι with lft := ρ } ⟨l.set i y⟩) ∗
      Timed.hence iprop(∀ (Γ' : LftCtx) (ρ : Option Lifetime → CAtom) (τn τo : Ty),
        ⌜Γ.live ⊆ Γ'.live ∧ ρ none = ι.lft none ∧ (∀ α ∈ τx.lifetimes, ρ (some α) = ι.lft (some α)) ∧
          Ty.Write τx Pi τn τo ∧ τn.shape = τ.shape⌝ →
        Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ' -∗
        Timed.liftI X -∗ RawI.ownO g' (shareIn { ι with lft := ρ } τn) ℓ' -∗
          upd (interp := interpI) (RawI.ownO none (shareIn { ι with lft := ρ } τo) (η x)))) ⊢@{T}
      iprop(∀ (Γ' : LftCtx) (ρ : Option Lifetime → CAtom) (τn : Ty) (Ω' : Env),
        ⌜Γ.live ⊆ Γ'.live ∧ ρ none = ι.lft none ∧
          (∀ x' υ, (x', υ) ∈ (Env.mk l).bindings → ∀ α ∈ υ.lifetimes, ρ (some α) = ι.lft (some α)) ∧
          Env.Write ⟨l⟩ ⟨i, Pi⟩ τn Ω' ∧ τn.shape = τ.shape⌝ →
        Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ' -∗
        Timed.liftI X -∗ RawI.ownO g' (shareIn { ι with lft := ρ } τn) ℓ' -∗
          upd (interp := interpI) (envOwnI GF D η { ι with lft := ρ } Ω')) := by
    iintro ⟨Hback, HK⟩ %Γ' %ρ %τn %Ω' %⟨hΓ', h0, hρ, hw, hsh⟩ #HG' HX HN
    obtain ⟨e, eΩ, hl', hw'⟩ := hw
    rename_i i' Pi' τx' τo
    simp only [Path.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    subst eΩ
    rw [hl] at hl'
    cases hl'
    ihave HK := hence_elimT $$ HK
    ihave Hxo := HK $$ %Γ' %ρ %τn %τo %⟨hΓ', h0, hρ x τx hmem, hw', hsh⟩ HG' HX HN
    imod Hxo
    imodintro
    ihave Hxo := (show RawI.ownO none (shareIn { ι with lft := ρ } τo) (η x) ⊢@{T}
      RawI.ownI (shareIn { ι with lft := ρ } τo) (η x) by rw [ownO_none]) $$ Hxo
    have hu : (Env.update ⟨l⟩ i τo) = ⟨l.set i (x, τo)⟩ := by simp [Env.update, hb]
    rw [hu]
    ihave Hback := hence_elimT $$ Hback
    iapply Hback $$ %ρ %(x, τo) %⟨h0, hρ⟩ Hxo
  iapply (hence_of_stable (stable_sep stable_hence stable_hence) hstep)
  iframe

end FocusShare

/-! ## PR 2 Existential Reorganisations (`reorgI_unfold`, `reorgI_fold`, `reorgI_forgetMutBorrow`) -/

section Pr2Reorg

local notation "T" => tProp GF CI

theorem reorgI_unfold (hD : D.WellFormed) [IslandsFin GF CI interpI]
    {p : Place} {π : Path} {T_name : String} {αs : List (Option Lifetime)} {τs : List Ty}
    {T_d : TypeDecl} {γs : List Lifetime}
    (hp : Env.PlaceProj Γ Ω p .mut (.adt T_name (αs.map LftVar.ofOpt) τs) π)
    (hT : D.HasTypeDecl T_name T_d) (hlen1 : T_d.constructors.length = 1)
    (hfr : Fresh (T_d.ctorExists 0).length γs Γ.lifetimes)
    (hΓ : Γ' = Γ.extend γs [])
    (hw : Env.Write Ω π (.cons T_name 0 τs (T_d.fieldTypesExists 0 αs τs (γs.map some))) Ω') :
    SemReorgI GF D Δ Γ Ω Γ' Ω' := by
  subst hΓ
  refine ⟨Inv.write_shapes hp (by simp [Ty.shape]) hw, fun η _ ι F J _ hJ hok => ?_⟩
  have hwf_adt : (Ty.adt T_name (αs.map LftVar.ofOpt) τs).WellFormed D Δ := Inv.placeProj_wf hok.wf hp
  obtain ⟨hαs_len, hτs_len⟩ : αs.length = T_d.lifetimes.length ∧ τs.length = T_d.typeVars.length := by
    obtain ⟨⟨T_d', hT', hα, hτ⟩, -, -⟩ := Ty.WellFormed.adt_iff.mp hwf_adt
    obtain rfl := hT.unique hT'
    exact ⟨by simpa using hα.symm, hτ.symm⟩
  have hfr_not : ∀ γ ∈ γs, γ ∉ Γ.lifetimes := fun γ hγ hΓm =>
    Finset.notMem_empty γ (hfr.2.2 ▸ Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hΓm⟩)
  iintro HCl
  imod (env_focus_share hp hok.ok) $$ HCl with HCl
  have hnarrow : iprop((∃ (ℓ' : PLoc) (X : IProp GF) (g : Option ℚ),
      ⌜X ⊢ crossed (GF := GF) (η p.var) p.projs ℓ'⌝ ∧
      (Timed.liftI X ∗ RawI.ownO g (shareIn ι (.adt T_name (αs.map LftVar.ofOpt) τs)) ℓ' ∗
      Timed.hence iprop(∀ (Γ₁ : LftCtx) (ρ : Option Lifetime → CAtom) (τn : Ty) (Ω'' : Env),
        ⌜Γ.live ⊆ Γ₁.live ∧ ρ none = ι.lft none ∧
          (∀ x υ, (x, υ) ∈ Ω.bindings → ∀ α ∈ υ.lifetimes, ρ (some α) = ι.lft (some α)) ∧
          Env.Write Ω π τn Ω'' ∧ τn.shape = (Ty.adt T_name (αs.map LftVar.ofOpt) τs).shape⌝ →
        Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ₁ -∗
        Timed.liftI X -∗ RawI.ownO g (shareIn { ι with lft := ρ } τn) ℓ' -∗
          upd (interp := interpI) (envOwnI GF D η { ι with lft := ρ } Ω'')))) ∗ J) ⊢@{T}
      upd (interp := interpI) iprop(∃ (z : {ats : List CAtom // ats.length = (T_d.ctorExists 0).length} × PLoc × Option ℚ),
        (([∗list] a ∈ z.1.1, Timed.liftI (IslandsExTok.ExAtom a.atom)) ∗
          RawI.ownCell_at (GF := GF) (z.1.1.map (·.atom)).toFinset
            (.variant (.adt T_name (τs.map ι.shapeOf))
              [(0, (T_d.ctor 0).types.map
                (shareIn (declInterpExists ι T_d (T_d.ctor 0) αs τs
                  (fun i => z.1.1[i.1]'(z.1.2.symm ▸ i.2)))))]) z.2.1 ∗
          ((∃ (X : IProp GF),
            Timed.liftI X ∗
            Timed.hence iprop(∀ (Γ₁ : LftCtx) (ρ : Option Lifetime → CAtom) (τn : Ty) (Ω'' : Env),
              ⌜Γ.live ⊆ Γ₁.live ∧ ρ none = ι.lft none ∧
                (∀ x υ, (x, υ) ∈ Ω.bindings → ∀ α ∈ υ.lifetimes, ρ (some α) = ι.lft (some α)) ∧
                Env.Write Ω π τn Ω'' ∧ τn.shape = (Ty.adt T_name (αs.map LftVar.ofOpt) τs).shape⌝ →
              Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ₁ -∗
              Timed.liftI X -∗ RawI.ownO z.2.2 (shareIn { ι with lft := ρ } τn) z.2.1 -∗
                upd (interp := interpI) (envOwnI GF D η { ι with lft := ρ } Ω''))) ∗ J))) := by
    iintro ⟨⟨%ℓ', %X, %g, %_, HX, HO, HK⟩, HJ⟩
    imod (RawI.own_adt_narrowO_ex (GF := GF) (Loc := PLoc) (ι := ι) (ℓ := ℓ') (g := g)
      hD hT hτs_len) $$ HO with ⟨%n, %m, %ats, %⟨hn, hlen_ats⟩, Hn, Hcont⟩
    have hn0 : n = 0 := by omega
    subst hn0
    ihave ⟨Hats, HO'⟩ := Hcont $$ Hn %hlen_ats
    imodintro
    iexists (⟨ats, hlen_ats⟩, ℓ', g)
    isplitl [Hats]; iexact Hats
    isplitl [HO']; iexact HO'
    isplitr [HJ]
    · iexists X; iframe
    · iexact HJ
  ihave HCl := clG_mono hnarrow $$ HCl
  imod clG_run $$ HCl with HCl
  icases clG_exists clExists $$ HCl with ⟨%z, HCl⟩
  obtain ⟨⟨ats, hlen_ats⟩, ℓ', g⟩ := z
  have hlen_γ : γs.length = ats.length := hfr.1.trans hlen_ats.symm
  have hγnd : γs.Nodup := hfr.2.1
  have hγfr : ∀ γ ∈ γs, γ ∉ Γ.live := fun γ hγ hl => hfr_not γ hγ (Finset.mem_union_left _ hl)
  have hP_st : Stable iprop((∃ (X : IProp GF),
      Timed.liftI X ∗
      Timed.hence iprop(∀ (Γ₁ : LftCtx) (ρ : Option Lifetime → CAtom) (τn : Ty) (Ω'' : Env),
        ⌜Γ.live ⊆ Γ₁.live ∧ ρ none = ι.lft none ∧
          (∀ x υ, (x, υ) ∈ Ω.bindings → ∀ α ∈ υ.lifetimes, ρ (some α) = ι.lft (some α)) ∧
          Env.Write Ω π τn Ω'' ∧ τn.shape = (Ty.adt T_name (αs.map LftVar.ofOpt) τs).shape⌝ →
        Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ₁ -∗
        Timed.liftI X -∗ RawI.ownO g (shareIn { ι with lft := ρ } τn) ℓ' -∗
          upd (interp := interpI) (envOwnI GF D η { ι with lft := ρ } Ω''))) ∗ J) :=
    stable_sep (stable_exists fun _ => stable_sep stable_liftI stable_hence) hJ.1
  imod (clG_unfold_cell (g := g) hlen_γ hγnd hγfr hP_st) $$ HCl with ⟨%hk, HCl⟩
  set ρ := updateList ι.lft γs ats
  set ι' : Interp CAtom := { ι with lft := ρ }
  have hΓsub : Γ.live ⊆ (Γ.extend γs []).live := by
    intro α hα
    rw [(extend_nil_fields Γ γs).1]
    exact Finset.mem_union_left _ hα
  have hρ0 : ρ none = ι.lft none := updateList_none γs ats
  have hρΩ : ∀ x υ, (x, υ) ∈ Ω.bindings → ∀ α ∈ υ.lifetimes, ρ (some α) = ι.lft (some α) := by
    intro x υ hm α hα
    have hαΓ : α ∈ Γ.lifetimes := Finset.mem_union_left _ (Ty.lifetimes_of_validLifetimes (hok.1 x υ hm) α hα)
    exact updateList_of_not_mem fun hαγ => hfr_not α hαγ hαΓ
  have hγ_map : (γs.map some).map ι'.lft = ats := by
    refine List.ext_getElem (by simp [hlen_γ]) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, ι', ρ]
    exact updateList_getElem hlen_γ hγnd (by simpa using h₁)
  have hfields : (T_d.ctor 0).types.map
      (shareIn (declInterpExists ι T_d (T_d.ctor 0) αs τs (fun i => ats[i.1]'(hlen_ats.symm ▸ i.2)))) =
      (T_d.fieldTypesExists 0 αs τs (γs.map some)).map (shareIn ι') := by
    have hadt_eq : shareIn ι' (.adt T_name (αs.map LftVar.ofOpt) τs) =
        shareIn ι (.adt T_name (αs.map LftVar.ofOpt) τs) := by
      have hv_adt : (Ty.adt T_name (αs.map LftVar.ofOpt) τs).ValidLifetimes Γ := Inv.envAll_placeProj hok.1 hp
      exact shareIn_lft_congr_all hρ0 fun α hα =>
        updateList_of_not_mem fun hαγ => hfr_not α hαγ (Finset.mem_union_left _ (Ty.lifetimes_of_validLifetimes hv_adt α hα))
    rw [shareIn_adt', shareIn_adt'] at hadt_eq
    have hnom := Share.nom.inj hadt_eq
    obtain ⟨-, -, hcats, hctys⟩ := hnom
    have hats_eq : αs.map ι'.lft ++ ι'.argAtoms τs = αs.map ι.lft ++ ι.argAtoms τs := (List.cons.inj hcats).2
    simp only [TypeDecl.fieldTypesExists, List.map_map, Function.comp_def]
    refine List.map_congr_left fun υ hυ => ?_
    rw [← declFieldExists_interp hD hT hτs_len (fun i => ats[i.1]'(hlen_ats.symm ▸ i.2)) hυ]
    rw [← hρ0, ← hats_eq, ← hctys]
    exact (declFieldExists_interp (ι := ι') hD hT hτs_len (fun i => ats[i.1]'(hlen_ats.symm ▸ i.2)) hυ).trans
      (RawI.declInterpExists_eq_subst hD hT hτs_len hαs_len hlen_ats hγ_map hυ)
  ihave HCl := clG_lives $$ HCl
  have hclose : iprop(Lives (GF := GF) (C := CI) ι' (Γ.extend γs []) ∗
      RawI.ownO g (.variant (.adt T_name (τs.map ι.shapeOf))
        [(0, (T_d.ctor 0).types.map
          (shareIn (declInterpExists ι T_d (T_d.ctor 0) αs τs
            (fun i => ats[i.1]'(hlen_ats.symm ▸ i.2)))))]) ℓ' ∗
      (∃ (X : IProp GF),
        Timed.liftI X ∗
        Timed.hence iprop(∀ (Γ₁ : LftCtx) (ρ' : Option Lifetime → CAtom) (τn : Ty) (Ω'' : Env),
          ⌜Γ.live ⊆ Γ₁.live ∧ ρ' none = ι.lft none ∧
            (∀ x υ, (x, υ) ∈ Ω.bindings → ∀ α ∈ υ.lifetimes, ρ' (some α) = ι.lft (some α)) ∧
            Env.Write Ω π τn Ω'' ∧ τn.shape = (Ty.adt T_name (αs.map LftVar.ofOpt) τs).shape⌝ →
          Lives (GF := GF) (C := CI) { ι with lft := ρ' } Γ₁ -∗
          Timed.liftI X -∗ RawI.ownO g (shareIn { ι with lft := ρ' } τn) ℓ' -∗
            upd (interp := interpI) (envOwnI GF D η { ι with lft := ρ' } Ω''))) ∗ J) ⊢@{T}
      upd (interp := interpI) iprop(envOwnI GF D η ι' Ω' ∗ J) := by
    iintro ⟨#HL', HO', ⟨%X, HX, HK⟩, HJ⟩
    rw [hfields]
    have hcons : shareIn ι' (.cons T_name 0 τs (T_d.fieldTypesExists 0 αs τs (γs.map some))) =
        .variant (.adt T_name (τs.map ι.shapeOf))
          [(0, (T_d.fieldTypesExists 0 αs τs (γs.map some)).map (shareIn ι'))] := by
      rw [shareIn_cons]; rfl
    rw [← hcons]
    ihave HK := hence_elimT $$ HK
    ihave Henv := HK $$ %(Γ.extend γs []) %ρ %_ %Ω'
      %⟨hΓsub, hρ0, hρΩ, hw, by simp [Ty.shape]⟩ HL' HX HO'
    imod Henv
    imodintro
    iframe
  ihave HCl := clG_mono hclose $$ HCl
  imod clG_run $$ HCl with HCl
  iapply (reorg_done (X := envX η Ω' J) hk)
  iexact HCl

theorem fold_shape {Γ : LftCtx} {γs : List Lifetime} {τ τ' : Ty}
    (hf : Fold D Δ Γ γs τ τ') : τ'.shape = τ.shape := by
  cases hf with
  | cons hv0 hv1 _ _ _ hlenτ hcompat _ _ _ _ _ =>
    subst hv0 hv1
    simp only [Ty.shape, Shape.adt.injEq, true_and]
    refine List.ext_getElem (by simp [hlenτ]) fun j h₁ h₂ => ?_
    simp only [List.getElem_map]
    exact (hcompat j (by simpa using h₂)).toShape.symm

theorem fold_nil_subtype {Γ : LftCtx} {τ τ' : Ty}
    (hf : Fold D Δ Γ [] τ τ') (hwf : τ.WellFormed D Δ) :
    Subtype D Δ Γ ∅ τ τ' := by
  cases hf with
  | @cons T_name T_d n αs' τs τs' υs τf hv0 hv1 hT hn hαs' hlenτ hcompat hlenγ _ hτf hlenυ hsub_k =>
    subst hv0 hv1 hτf
    have hcons := Ty.WellFormed.cons_iff.mp hwf
    obtain ⟨T_d', hT', hlenτs, -⟩ := hcons.2.1
    obtain rfl := hT.unique hT'
    have hex0 : T_d.ctorExists n = [] := List.eq_nil_of_length_eq_zero hlenγ.symm
    have hft : T_d.fieldTypesExists n αs' τs' ([] : List (Option Lifetime)) =
        (T_d.ctor n).types.map (Ty.subst (T_d.substParams αs' τs')) := by
      rw [TypeDecl.fieldTypes_of_ctorExists_nil hex0]; rfl
    refine SubtypeM.consAdt rfl rfl hT hαs' hlenτ (hlenτ.symm.trans hlenτs.symm) hcompat hn hex0 rfl
      (by simpa [TypeDecl.length_fieldTypesExists, Constructor.types] using hlenυ) fun k hk => ?_
    have hk' := hsub_k k hk
    simp only [List.map_nil] at hk'
    simpa [hft, Constructor.types] using hk'

private theorem envOwnI_split_erase : ∀ (l : List (String × Ty)) (i : Nat) (x : String) (τx : Ty),
    l[i]? = some (x, τx) →
    (envOwnI GF D η ι ⟨l⟩ ⊢@{T} RawI.ownI (GF := GF) (shareIn ι τx) (η x) ∗
        envOwnI GF D η ι ⟨l.eraseIdx i⟩) ∧
      (∀ (ι' : Interp CAtom) (τx' : Ty),
        RawI.ownI (GF := GF) (shareIn ι' τx') (η x) ∗ envOwnI GF D η ι' ⟨l.eraseIdx i⟩ ⊢@{T}
          envOwnI GF D η ι' ⟨l.set i (x, τx')⟩)
  | [], _, _, _, hb => by simp at hb
  | (x', τ') :: l', 0, x, τx, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨.rfl, fun _ _ => .rfl⟩
  | q :: l', i + 1, x, τx, hb => by
    simp only [List.getElem?_cons_succ] at hb
    obtain ⟨h1, h2⟩ := envOwnI_split_erase l' i x τx hb
    refine ⟨?_, fun ι' τx' => ?_⟩
    · change iprop(RawI.ownI (GF := GF) (shareIn ι q.2) (η q.1) ∗ envOwnI GF D η ι ⟨l'⟩) ⊢@{T}
        iprop(RawI.ownI (GF := GF) (shareIn ι τx) (η x) ∗
          (RawI.ownI (GF := GF) (shareIn ι q.2) (η q.1) ∗ envOwnI GF D η ι ⟨l'.eraseIdx i⟩))
      iintro ⟨Hq, Hrest⟩
      icases h1 $$ Hrest with ⟨Hx, He⟩
      iframe
    · change iprop(RawI.ownI (GF := GF) (shareIn ι' τx') (η x) ∗
          (RawI.ownI (GF := GF) (shareIn ι' q.2) (η q.1) ∗ envOwnI GF D η ι' ⟨l'.eraseIdx i⟩)) ⊢@{T}
        iprop(RawI.ownI (GF := GF) (shareIn ι' q.2) (η q.1) ∗ envOwnI GF D η ι' ⟨l'.set i (x, τx')⟩)
      iintro ⟨Hx, Hq, He⟩
      isplitl [Hq]; iexact Hq
      iapply (h2 ι' τx')
      iframe

private theorem leS_tuple_of_sub {Γ : LftCtx} {ι : Interp CAtom} :
    ∀ (υs τf : List Ty) (hlen : υs.length = τf.length),
      (∀ k (hk : k < υs.length), Subtype D Δ Γ ∅ υs[k] (τf[k]'(hlen ▸ hk)) ∧ υs[k].WellFormed D Δ) →
      iprop(□ (∀ (x : Ty × Ty × PLoc), ⌜Subtype D Δ Γ ∅ x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ →
          leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2))) ⊢@{T}
        leS (GF := GF) (Loc := PLoc) (.tuple (υs.map (shareIn ι))) (.tuple (τf.map (shareIn ι)))
  | [], [], _, _ => Affine.affine.trans leS_tuple_nil
  | υ :: υs, τ :: τf, hlen, hsub => by
    simp only [List.map_cons]
    iintro #Hsub
    iapply (leS_tuple_cons (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape))
    isplitl []
    · ihave H0 := Hsub $$ %(υ, τ, (PLoc.ofTup default)) %(hsub 0 (Nat.zero_lt_succ _))
      iapply (leF_leS (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (ℓ := PLoc.ofTup default)); iexact H0
    · iapply (leS_tuple_of_sub υs τf (Nat.succ.inj hlen) fun k hk => hsub (k + 1) (Nat.succ_lt_succ hk))
      iexact Hsub

/-- Replace the sub-share at mutable path `Pi` inside `shareIn ι τ` with `σ_new`. -/
private def shareReplace (ι : Interp CAtom) :
    Ty → PathElems → Share CAtom BCK BC.Shape → Share CAtom BCK BC.Shape
  | _, [], σ_new => σ_new
  | .box τ, .deref :: Pi, σ_new =>
    .ptr (.box (ι.shapeOf τ)) (shareReplace ι τ Pi σ_new)
  | .mutBorrow α τ_p τ_c, .deref :: Pi, σ_new =>
    .ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c))
      (.life (.edit (shareReplace ι τ_c Pi σ_new) (shareIn ι τ_p)) (ι.lft (LftVar.toFree? α)) (.none (ι.layoutOf τ_c)))
  | .mutLoan α τ, .loan :: Pi, σ_new =>
    .life .none (ι.lft (LftVar.toFree? α)) (shareReplace ι τ Pi σ_new)
  | .resLoan α τ_p τ_c β τ_f, .loan :: Pi, σ_new =>
    .life (.edit (shareReplace ι τ_c Pi σ_new) (shareIn ι τ_p)) (ι.lft (LftVar.toFree? α))
      (.life .none (ι.lft (LftVar.toFree? β)) (shareIn ι τ_f))
  | .tuple τs, .field i :: Pi, σ_new =>
    .tuple ((τs.map (shareIn ι)).set i (shareReplace ι (τs.getD i (.tuple [])) Pi σ_new))
  | .cons T_name n τs υs, .field f :: Pi, σ_new =>
    .con (.adt T_name (τs.map ι.shapeOf)) n
      ((υs.map (shareIn ι)).set f (shareReplace ι (υs.getD f (.tuple [])) Pi σ_new))
  | τ, _, _ => shareIn ι τ

private theorem shareReplace_layout_pinOf {Γ : LftCtx} {ι : Interp CAtom} {τ τ_sub : Ty}
    {P : List Proj} {k : Capa} {Pi : PathElems} {σ_new : Share CAtom BCK BC.Shape}
    (hp : Ty.PlaceProj Γ τ P k τ_sub Pi) (hk : k = .mut) (hF : τ.Formed D)
    (hlay : σ_new.layout = ι.layoutOf τ_sub) (hpin : σ_new.pinOf = Option.none) :
    (shareReplace ι τ Pi σ_new).layout = ι.layoutOf τ ∧ (shareReplace ι τ Pi σ_new).pinOf = Option.none := by
  induction hp using Ty.PlaceProj.rec with
  | base _ hPi => subst hPi hk; exact ⟨hlay, hpin⟩
  | derefBox hv _ hPi _ ih =>
    subst hv hPi hk
    obtain ⟨hl, -⟩ := ih rfl (by cases hF with | box h => exact h) hlay
    refine ⟨?_, rfl⟩
    simp only [shareReplace, Share.layout, hl, ← layout_shareIn, shareIn_box]
  | derefMutBorrow hv _ hPi _ _ _ =>
    subst hv hPi hk
    refine ⟨?_, rfl⟩
    simp only [shareReplace, Share.layout, ← layout_shareIn, shareIn_mutBorrow]
  | derefShrBorrow _ _ _ _ hk' => subst hk; simp at hk'
  | enterMutLoan hv hPi _ _ ih =>
    subst hv hPi hk
    obtain ⟨hl, -⟩ := ih rfl (by cases hF with | mutLoan _ h => exact h) hlay
    refine ⟨?_, rfl⟩
    simp only [shareReplace, Share.layout, hl, ← layout_shareIn, shareIn_mutLoan]
  | enterShrLoan _ _ hk' => exact (hk' hk).elim
  | enterResLoan hv hPi _ _ _ _ =>
    subst hv hPi hk
    obtain ⟨_, hshf⟩ : _ ∧ _ := by cases hF with | resLoan _ _ _ hc _ e => exact ⟨hc, e⟩
    refine ⟨?_, rfl⟩
    simp only [shareReplace, Share.layout, ← layout_shareIn, shareIn_resLoan hshf]
  | @fieldTuple _ _ τs i _ _ _ _ _ hv _ hPi hi _ ih =>
    subst hv hPi hk
    obtain ⟨hl, -⟩ := ih rfl (by cases hF with | tuple h => exact h _ (List.getElem_mem hi)) hlay
    refine ⟨?_, rfl⟩
    rw [shareReplace, ← layout_shareIn, shareIn_tuple, Share.layout_tuple, Share.layout_tuple]
    congr 1
    refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_set]
    split
    · subst_vars; rw [List.getD_eq_getElem _ _ hi, hl, layout_shareIn]
    · rfl
  | fieldCons hv _ hPi _ _ _ =>
    subst hv hPi hk
    refine ⟨?_, rfl⟩
    simp only [shareReplace, Share.con, Share.layout, ← layout_shareIn, shareIn_cons]

private theorem ty_focus_shareReplace_k [IslandsFin GF CI interpI] {Γ : LftCtx} {τ τ_sub : Ty}
    {P : List Proj} {k : Capa} {Pi : PathElems} {ι : Interp CAtom} {σ_new : Share CAtom BCK BC.Shape}
    (hp : Ty.PlaceProj Γ τ P k τ_sub Pi) (hk : k = .mut) (hF : τ.Formed D) (hval : τ.ValidLifetimes Γ)
    (hlay : σ_new.layout = ι.layoutOf τ_sub) (hpin : σ_new.pinOf = Option.none)
    {ℓ : PLoc} {g : Option ℚ} :
    Lives (GF := GF) (C := CI) ι Γ ∗ RawI.ownO g (shareIn ι τ) ℓ ∗
      (∀ (ℓ' : PLoc) (g' : Option ℚ),
        RawI.ownO g' (shareIn ι τ_sub) ℓ' -∗ upd (interp := interpI) (RawI.ownO g' σ_new ℓ')) ⊢@{T}
      upd (interp := interpI) (RawI.ownO g (shareReplace ι τ Pi σ_new) ℓ) := by
  induction hp using Ty.PlaceProj.rec generalizing ℓ g with
  | base _ hPi =>
    subst hPi hk
    rw [shareReplace]
    iintro ⟨-, HO, Hstep⟩
    iapply Hstep $$ %ℓ %g HO
  | @derefBox v₀ τ₀ τ_out ps P' ps' Pi' k_m hv _ hPi hp' ih =>
    subst hv hPi hk
    have hF₀ : τ₀.Formed D := by cases hF with | box h => exact h
    have hval₀ : τ₀.ValidLifetimes Γ := by simpa [Ty.ValidLifetimes, Ty.allLifetimes] using hval
    obtain ⟨hl₀, hp₀⟩ := shareReplace_layout_pinOf hp' rfl hF₀ hlay hpin
    iintro ⟨#HG, HO, Hstep⟩
    rw [show shareIn ι (.box τ₀) = .ptr (.box (ι.shapeOf τ₀)) (shareIn ι τ₀) by rw [shareIn_box]]
    imod (focus_ptr_boxQ (GF := GF) (Loc := PLoc) (g := g) (b := .box (ι.shapeOf τ₀))
      (τ := shareIn ι τ₀) (ℓ := ℓ) (by rfl)) $$ HO with ⟨%ℓ₁, Hp, Htk, HO₁, HB⟩
    ihave HB := noBusyOnly_elim $$ HB
    ihave HO₁ := (show RawI.ownI (GF := GF) (shareIn ι τ₀) ℓ₁ ⊢@{T} RawI.ownO none (shareIn ι τ₀) ℓ₁ by
      rw [ownO_none]) $$ HO₁
    imod ih rfl hF₀ hval₀ hlay $$ [HO₁ Hstep] with HO₁'
    · isplitl []; iexact HG; isplitl [HO₁]; iexact HO₁; iexact Hstep
    imodintro
    ihave HO₁' := (show RawI.ownO none (shareReplace ι τ₀ Pi' σ_new) ℓ₁ ⊢@{T}
      RawI.ownI (shareReplace ι τ₀ Pi' σ_new) ℓ₁ by rw [ownO_none]) $$ HO₁'
    rw [shareReplace]
    iapply HB $$ %(shareReplace ι τ₀ Pi' σ_new) %⟨hp₀, hl₀.trans (layout_shareIn _ _).symm⟩ Hp Htk HO₁'
  | @derefMutBorrow v₀ τ_out α τ_p τ_c ps P' ps' Pi' k_m hv _ hPi hp' _ ih =>
    subst hv hPi hk
    have hF₀ : τ_c.Formed D := by cases hF with | mutBorrow _ _ h => exact h
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    have hα : LftLive Γ α := by
      have := hval.1; simpa [LftValid, LftLiveOpt, LftLive, LftVar.toFree?] using this
    iintro ⟨#HG, HO, Hstep⟩
    ihave #Hα := (lives_openable (GF := GF) (ι := ι) hα) $$ HG
    rw [show shareIn ι (.mutBorrow (some α) τ_p τ_c) =
        .ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c))
          (.life (.edit (shareIn ι τ_c) (shareIn ι τ_p)) (ι.lft (some α)) (.none (ι.layoutOf τ_c))) by
      rw [shareIn_mutBorrow]; rfl]
    imod (focus_edit_xQ (GF := GF) (Loc := PLoc) (g := g)
      (b := .mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c))
      (C := shareIn ι τ_c) (P := shareIn ι τ_p) (a := ι.lft (some α)) (L := ι.layoutOf τ_c) (ℓ := ℓ))
      $$ [HO] with ⟨%ℓ₁, %l, Hp, HO₁, HB⟩
    · isplitl []; iexact Hα; iexact HO
    ihave HB := holeQ_elim_any $$ HB
    ihave HO₁ := (show RawI.ownG (GF := GF) l (shareIn ι τ_c) ℓ₁ ⊢@{T} RawI.ownO (some l) (shareIn ι τ_c) ℓ₁ by
      rw [ownO_some]) $$ HO₁
    imod ih rfl hF₀ hval.2.2 hlay $$ [HO₁ Hstep] with HO₁'
    · isplitl []; iexact HG; isplitl [HO₁]; iexact HO₁; iexact Hstep
    ihave HO₁' := (show RawI.ownO (some l) (shareReplace ι τ_c Pi' σ_new) ℓ₁ ⊢@{T}
      RawI.ownG l (shareReplace ι τ_c Pi' σ_new) ℓ₁ by rw [ownO_some]) $$ HO₁'
    rw [shareReplace]
    simp only [LftVar.toFree?]
    iapply HB $$ %(shareReplace ι τ_c Pi' σ_new) Hp HO₁'
  | derefShrBorrow _ _ _ _ hk' => subst hk; simp at hk'
  | @enterMutLoan v₀ τ₀ τ_out α P' ps' Pi' k_m hv hPi hdd hp' ih =>
    subst hv hPi hk
    have hF₀ : τ₀.Formed D := by cases hF with | mutLoan _ h => exact h
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    iintro ⟨#HG, HO, Hstep⟩
    ihave #Hd := (lives_dead (GF := GF) (ι := ι) hdd) $$ HG
    rw [show shareIn ι (.mutLoan (↑α) τ₀) = .life .none (ι.lft α) (shareIn ι τ₀) by
      rw [shareIn_mutLoan, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]]
    ihave HO₁ := (ownO_pull_loan (GF := GF) (Loc := PLoc) (g := g) (a := ι.lft α) (τ := shareIn ι τ₀) (ℓ := ℓ)) $$ [HO]
    · isplitl []; iexact Hd; iexact HO
    imod ih rfl hF₀ hval.2 hlay $$ [HO₁ Hstep] with HO₁'
    · isplitl []; iexact HG; isplitl [HO₁]; iexact HO₁; iexact Hstep
    imodintro
    rw [shareReplace, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]
    iapply (ownO_into_loan (GF := GF) (Loc := PLoc) (g := g) (a := ι.lft α)
      (τ := shareReplace ι τ₀ Pi' σ_new) (ℓ := ℓ))
    isplitl []; iexact Hd; iexact HO₁'
  | enterShrLoan _ _ hk' => exact (hk' hk).elim
  | @enterResLoan v₀ τ_out τ_p τ_c τ_f α β P' ps' Pi' k_m hv hPi hα _ hp' ih =>
    subst hv hPi hk
    obtain ⟨hF₀, hshf⟩ : τ_c.Formed D ∧ τ_c.shape = τ_f.shape := by
      cases hF with | resLoan _ _ _ hc _ e => exact ⟨hc, e⟩
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    obtain ⟨a, rfl⟩ : ∃ a, α = some a := by
      cases α with | none => exact hα.elim | some a => exact ⟨a, rfl⟩
    have ha : LftLive Γ a := by simpa [LftLiveOpt, LftLive] using hα
    iintro ⟨#HG, HO, Hstep⟩
    ihave #Ha := (lives_openable (GF := GF) (ι := ι) ha) $$ HG
    rw [show shareIn ι (.resLoan (↑(some a)) τ_p τ_c (↑β) τ_f) =
        .life (.edit (shareIn ι τ_c) (shareIn ι τ_p)) (ι.lft (some a))
          (.life .none (ι.lft β) (shareIn ι τ_f)) by
      rw [shareIn_resLoan hshf, LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt,
        LftVar.toFree?_ofOpt, LftVar.toFree?_ofOpt]]
    imod (own_owner_openQ (GF := GF) (Loc := PLoc) (g := g) (C := shareIn ι τ_c) (P := shareIn ι τ_p)
      (a := ι.lft (some a)) (b := ι.lft β) (U := shareIn ι τ_f) (ℓ := ℓ)) $$ [HO]
      with ⟨%l, %_, HO₁, HB⟩
    · isplitl []; iexact Ha; iexact HO
    ihave HB := holeQ_elim_any $$ HB
    ihave HO₁ := (show RawI.ownG (GF := GF) l (shareIn ι τ_c) ℓ ⊢@{T} RawI.ownO (some l) (shareIn ι τ_c) ℓ by
      rw [ownO_some]) $$ HO₁
    imod ih rfl hF₀ hval.2.2.1 hlay $$ [HO₁ Hstep] with HO₁'
    · isplitl []; iexact HG; isplitl [HO₁]; iexact HO₁; iexact Hstep
    ihave HO₁' := (show RawI.ownO (some l) (shareReplace ι τ_c Pi' σ_new) ℓ ⊢@{T}
      RawI.ownG l (shareReplace ι τ_c Pi' σ_new) ℓ by rw [ownO_some]) $$ HO₁'
    rw [shareReplace, LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt,
      LftVar.toFree?_ofOpt, LftVar.toFree?_ofOpt]
    iapply HB $$ %(shareReplace ι τ_c Pi' σ_new) HO₁'
  | @fieldTuple v₀ τ_out τs i ps P' ps' Pi' k_m hv _ hPi hi hp' ih =>
    subst hv hPi hk
    have hF₀ : τs[i].Formed D := by cases hF with | tuple h => exact h _ (List.getElem_mem hi)
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    iintro ⟨#HG, HO, Hstep⟩
    rw [shareIn_tuple]
    have hi' : i < (τs.map (shareIn ι)).length := by simpa using hi
    have hFoc := focus_tuple_xQ (GF := GF) (Loc := PLoc) (g := g) (τs := τs.map (shareIn ι)) (ℓ := ℓ) hi'
    rw [List.length_map, List.getElem_map] at hFoc
    imod hFoc $$ HO with ⟨Hn, HO₁, HB⟩
    ihave HB := noBusyOnly_elim $$ HB
    ihave HO₁ := (show RawI.ownI (GF := GF) (shareIn ι τs[i]) (Mem.field GF ℓ i) ⊢@{T}
      RawI.ownO none (shareIn ι τs[i]) (Mem.field GF ℓ i) by rw [ownO_none]) $$ HO₁
    imod ih rfl hF₀ (hval _ (List.getElem_mem hi)) hlay $$ [HO₁ Hstep] with HO₁'
    · isplitl []; iexact HG; isplitl [HO₁]; iexact HO₁; iexact Hstep
    imodintro
    ihave HO₁' := (show RawI.ownO none (shareReplace ι τs[i] Pi' σ_new) (Mem.field GF ℓ i) ⊢@{T}
      RawI.ownI (shareReplace ι τs[i] Pi' σ_new) (Mem.field GF ℓ i) by rw [ownO_none]) $$ HO₁'
    rw [shareReplace, List.getD_eq_getElem _ _ hi]
    iapply HB $$ %(shareReplace ι τs[i] Pi' σ_new) Hn HO₁'
  | @fieldCons v₀ τ_out T_name n τs υs f ps P' ps' Pi' k_m hv _ hPi hf hp' ih =>
    subst hv hPi hk
    have hF₀ : υs[f].Formed D := by cases hF with | cons _ h => exact h _ (List.getElem_mem hf)
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    iintro ⟨#HG, HO, Hstep⟩
    rw [shareIn_cons]
    have hf' : f < (υs.map (shareIn ι)).length := by simpa using hf
    have hFoc := focus_con_xQ (GF := GF) (Loc := PLoc) (g := g) (b := .adt T_name (τs.map ι.shapeOf)) (n := n)
      (σs := υs.map (shareIn ι)) (ℓ := ℓ) hf'
    rw [List.length_map, List.getElem_map] at hFoc
    imod hFoc $$ HO with ⟨Hn, HO₁, HB⟩
    ihave HB := noBusyOnly_elim $$ HB
    ihave HO₁ := (show RawI.ownI (GF := GF) (shareIn ι υs[f]) (Mem.cfield GF ℓ n f) ⊢@{T}
      RawI.ownO none (shareIn ι υs[f]) (Mem.cfield GF ℓ n f) by rw [ownO_none]) $$ HO₁
    imod ih rfl hF₀ (hval _ (List.getElem_mem hf)) hlay $$ [HO₁ Hstep] with HO₁'
    · isplitl []; iexact HG; isplitl [HO₁]; iexact HO₁; iexact Hstep
    imodintro
    ihave HO₁' := (show RawI.ownO none (shareReplace ι υs[f] Pi' σ_new) (Mem.cfield GF ℓ n f) ⊢@{T}
      RawI.ownI (shareReplace ι υs[f] Pi' σ_new) (Mem.cfield GF ℓ n f) by rw [ownO_none]) $$ HO₁'
    rw [shareReplace, List.getD_eq_getElem _ _ hf]
    iapply HB $$ %(shareReplace ι υs[f] Pi' σ_new) Hn HO₁'

private theorem leS_shareReplace {Γ : LftCtx} {ι : Interp CAtom} {τ τ_sub τ' τo : Ty}
    {P : List Proj} {k : Capa} {Pi : PathElems} {σ_new : Share CAtom BCK BC.Shape}
    (hp : Ty.PlaceProj Γ τ P k τ_sub Pi) (hk : k = .mut) (hw : Ty.Write τ Pi τ' τo)
    (hF : τ.Formed D) (hsh : τ'.shape = τ_sub.shape) :
    leS (GF := GF) (Loc := PLoc) σ_new (shareIn ι τ') ⊢@{T}
      leS (GF := GF) (Loc := PLoc) (shareReplace ι τ Pi σ_new) (shareIn ι τo) := by
  induction hp using Ty.PlaceProj.rec generalizing τo with
  | base _ hPi => subst hPi hk; rw [ty_write_nil_inv hw, shareReplace]
  | @derefBox _ τ₀ _ _ _ _ Pi' _ hv _ hPi hp' ih =>
    subst hv hPi hk
    obtain ⟨τ₁, rfl, hw'⟩ := ty_write_box_inv hw
    have hsh₁ : τ₁.shape = τ₀.shape := Inv.tyWrite_shape hw' hp'.toRead hsh
    refine (ih rfl hw' (by cases hF with | box h => exact h) hsh).trans (fact_mono fun _ h => ?_)
    rw [shareReplace, shareIn_box, shapeOf_eq (ι := ι) hsh₁]
    exact leHf_ptr h (.inl (pinOf_shareIn ι τ₁))
  | @derefMutBorrow _ _ α τ_p τ_c _ _ _ Pi' _ hv _ hPi hp' _ ih =>
    subst hv hPi hk
    obtain ⟨τ₁, rfl, hw'⟩ := ty_write_mutBorrow_inv hw
    have hsh₁ : τ₁.shape = τ_c.shape := Inv.tyWrite_shape hw' hp'.toRead hsh
    refine (ih rfl hw' (by cases hF with | mutBorrow _ _ h => exact h) hsh).trans (fact_mono fun _ h => ?_)
    rw [shareReplace, shareIn_mutBorrow, shapeOf_eq (ι := ι) hsh₁, layoutOf_eq (ι := ι) hsh₁]
    exact leHf_ptr (leHf_edit_same h (leHf_refl _ _)) (.inl rfl)
  | derefShrBorrow _ _ _ _ hk' => subst hk; simp at hk'
  | @enterMutLoan _ τ₀ _ α _ _ Pi' _ hv hPi _ hp' ih =>
    subst hv hPi hk
    obtain ⟨τ₁, rfl, hw'⟩ := ty_write_mutLoan_inv hw
    refine (ih rfl hw' (by cases hF with | mutLoan _ h => exact h) hsh).trans (fact_mono fun _ h => ?_)
    rw [shareReplace, shareIn_mutLoan]
    exact leHf_loan_loan h fun _ _ hd => hd
  | enterShrLoan _ _ hk' => exact (hk' hk).elim
  | @enterResLoan _ _ τ_p τ_c τ_f α β _ _ Pi' _ hv hPi _ _ hp' ih =>
    subst hv hPi hk
    obtain ⟨hF₀, hshf⟩ : τ_c.Formed D ∧ τ_c.shape = τ_f.shape := by
      cases hF with | resLoan _ _ _ hc _ e => exact ⟨hc, e⟩
    obtain ⟨τ₁, rfl, hw'⟩ := ty_write_resLoan_inv hw
    have hsh₁ : τ₁.shape = τ_c.shape := Inv.tyWrite_shape hw' hp'.toRead hsh
    refine (ih rfl hw' hF₀ hsh).trans (fact_mono fun _ h => ?_)
    rw [shareReplace, shareIn_resLoan (hsh₁.trans hshf)]
    exact leHf_edit_loan h (leHf_refl _ _) (leHf_refl _ _) (fun _ _ hd => hd) (fun _ _ hd => hd)
  | @fieldTuple _ _ τs i _ _ _ Pi' _ hv _ hPi hi hp' ih =>
    subst hv hPi hk
    obtain ⟨τ₁, rfl, hw'⟩ := ty_write_tuple_inv hi hw
    refine (ih rfl hw' (by cases hF with | tuple h => exact h _ (List.getElem_mem hi)) hsh).trans (fact_mono fun w h => ?_)
    rw [shareReplace, shareIn_tuple, List.map_set, List.getD_eq_getElem _ _ hi]
    refine leHf_tuple (List.forall₂_iff_get.2 ⟨by simp, fun j h₁ h₂ => ?_⟩)
    simp only [List.get_eq_getElem, List.getElem_set]
    split
    · exact h
    · exact leHf_refl w _
  | @fieldCons _ _ T_name n τs υs f _ _ _ Pi' _ hv _ hPi hf hp' ih =>
    subst hv hPi hk
    obtain ⟨υ₁, rfl, hw'⟩ := ty_write_cons_inv hf hw
    refine (ih rfl hw' (by cases hF with | cons _ h => exact h _ (List.getElem_mem hf)) hsh).trans (fact_mono fun w h => ?_)
    rw [shareReplace, shareIn_cons, List.map_set, List.getD_eq_getElem _ _ hf]
    refine con_leHf_variant (List.mem_singleton_self _) (List.forall₂_iff_get.2 ⟨by simp, fun j h₁ h₂ => ?_⟩)
    simp only [List.get_eq_getElem, List.getElem_set]
    split
    · exact h
    · exact leHf_refl w _

private theorem settlesLiveH_shareReplace_allLive {W : Type} [Worlds W CAtom] [LeafLe W BCK]
    {Γ : LftCtx} {H : Finset Lifetime} {ι : Interp CAtom} {τ τ_sub τ_w τo : Ty}
    {P : List Proj} {k : Capa} {Pi : PathElems} {ats : List CAtom} {v : W}
    (hp : Ty.PlaceProj Γ τ P k τ_sub Pi) (hk : k = .mut) (hw : Ty.Write τ Pi τ_w τo)
    (hF : τ.Formed D) (hval : τo.ValidLifetimes (kill Γ H))
    (hlive : ∀ α ∈ (kill Γ H).live,
      ¬ (Share.life .none (ι.lft (some α)) (.empty (.tuple [])) : Share CAtom BCK BC.Shape).DroppableH v)
    (hset : (shareIn ι τ).SettlesLiveH v) :
    (shareReplace ι τ Pi (.ex ats (shareIn ι τ_sub))).SettlesLiveH v := by
  induction hp using Ty.PlaceProj.rec generalizing τo with
  | base _ hPi =>
    subst hPi hk
    rw [shareReplace]
    intro π dk C P' hm hal
    cases hm with
    | ex hm' => exact hset _ dk C P' hm' (PStep.exAlive_ex.mp hal).2
  | derefBox hv _ hPi _ ih =>
    subst hv hPi hk
    obtain ⟨τ₁, rfl, hw'⟩ := ty_write_box_inv hw
    rw [shareIn_box, Share.settlesLiveH_ptr] at hset
    rw [shareReplace, Share.settlesLiveH_ptr]
    exact ih rfl hw' (by cases hF with | box h => exact h)
      (by simpa [Ty.ValidLifetimes, Ty.allLifetimes] using hval) hset
  | @derefMutBorrow _ _ α τ_p τ_c _ _ _ Pi' _ hv _ hPi _ _ ih =>
    subst hv hPi hk
    obtain ⟨τ₁, rfl, hw'⟩ := ty_write_mutBorrow_inv hw
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    have hαlive : α ∈ (kill Γ H).live := by
      have := hval.1; simpa [LftValid, LftLiveOpt, LftLive, LftVar.toFree?] using this
    rw [shareIn_mutBorrow, Share.settlesLiveH_ptr, Share.settlesLiveH_life_edit] at hset
    rw [shareReplace, Share.settlesLiveH_ptr, Share.settlesLiveH_life_edit]
    refine ⟨ih rfl hw' (by cases hF with | mutBorrow _ _ h => exact h) hval.2.2 hset.1,
      fun hd => absurd ((loan_leHf_dead hd).2 (leHf_refl v _)) (hlive α hαlive),
      fun _ hn => by simp [Share.isNone] at hn, hset.2.2.2⟩
  | derefShrBorrow _ _ _ _ hk' => subst hk; simp at hk'
  | enterMutLoan hv hPi _ _ ih =>
    subst hv hPi hk
    obtain ⟨τ₁, rfl, hw'⟩ := ty_write_mutLoan_inv hw
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    rw [shareIn_mutLoan, Share.settlesLiveH_life_none] at hset
    rw [shareReplace, Share.settlesLiveH_life_none]
    exact ih rfl hw' (by cases hF with | mutLoan _ h => exact h) hval.2 hset
  | enterShrLoan _ _ hk' => exact (hk' hk).elim
  | @enterResLoan _ _ τ_p τ_c τ_f α β _ _ Pi' _ hv hPi hα _ _ ih =>
    subst hv hPi hk
    obtain ⟨hF₀, hshf⟩ : τ_c.Formed D ∧ τ_c.shape = τ_f.shape := by
      cases hF with | resLoan _ _ _ hc _ e => exact ⟨hc, e⟩
    obtain ⟨τ₁, rfl, hw'⟩ := ty_write_resLoan_inv hw
    obtain ⟨a, rfl⟩ : ∃ a, α = some a := by
      cases α with | none => exact hα.elim | some a => exact ⟨a, rfl⟩
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    have halive : a ∈ (kill Γ H).live := by
      have := hval.1; simpa [LftValid, LftLiveOpt, LftLive, LftVar.toFree?] using this
    rw [shareIn_resLoan hshf, Share.settlesLiveH_life_edit] at hset
    rw [shareReplace, Share.settlesLiveH_life_edit]
    refine ⟨ih rfl hw' hF₀ hval.2.2.1 hset.1,
      fun hd => absurd ((loan_leHf_dead (by simpa [LftVar.monadLift_eq_ofOpt, LftVar.toFree?] using hd)).2
        (leHf_refl v _)) (hlive a halive),
      fun hd _ => absurd ((loan_leHf_dead (by simpa [LftVar.monadLift_eq_ofOpt, LftVar.toFree?] using hd)).2
        (leHf_refl v _)) (hlive a halive),
      hset.2.2.2⟩
  | @fieldTuple _ _ τs i _ _ _ Pi' _ hv _ hPi hi _ ih =>
    subst hv hPi hk
    obtain ⟨τ₁, rfl, hw'⟩ := ty_write_tuple_inv hi hw
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    have hv1 : τ₁.ValidLifetimes (kill Γ H) := by
      have hm := List.getElem_mem (l := τs.set i τ₁) (n := i) (by simpa using hi)
      rw [List.getElem_set_self] at hm
      exact hval _ hm
    rw [shareIn_tuple, Share.settlesLiveH_tuple] at hset
    rw [shareReplace, Share.settlesLiveH_tuple, List.getD_eq_getElem _ _ hi]
    intro σ hσ
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hσ
    simp only [List.getElem_set]
    split
    · exact ih rfl hw' (by cases hF with | tuple h => exact h _ (List.getElem_mem hi)) hv1
        (hset _ (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩))
    · exact hset _ (List.getElem_mem (by simpa using hj))
  | @fieldCons _ _ T_name n τs υs f _ _ _ Pi' _ hv _ hPi hf _ ih =>
    subst hv hPi hk
    obtain ⟨υ₁, rfl, hw'⟩ := ty_write_cons_inv hf hw
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    have hv1 : υ₁.ValidLifetimes (kill Γ H) := by
      have hm := List.getElem_mem (l := υs.set f υ₁) (n := f) (by simpa using hf)
      rw [List.getElem_set_self] at hm
      exact hval _ hm
    rw [shareIn_cons, Share.settlesLiveH_variant] at hset
    rw [shareReplace, Share.con, Share.settlesLiveH_variant, List.getD_eq_getElem _ _ hf]
    intro a ha σ hσ
    rw [List.mem_singleton] at ha; subst ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hσ
    simp only [List.getElem_set]
    split
    · exact ih rfl hw' (by cases hF with | cons _ h => exact h _ (List.getElem_mem hf)) hv1
        (hset _ (List.mem_singleton_self _) _ (List.mem_map.mpr ⟨_, List.getElem_mem hf, rfl⟩))
    · exact hset _ (List.mem_singleton_self _) _ (List.getElem_mem (by simpa using hj))

private theorem settlesLiveH_shareReplace_someDead {W : Type} [Worlds W CAtom] [LeafLe W BCK]
    {Γ : LftCtx} {H : Finset Lifetime} {ι : Interp CAtom} {τ τ_sub τ_w τo : Ty}
    {P : List Proj} {k : Capa} {Pi : PathElems} {ats : List CAtom} {v : W}
    (hp : Ty.PlaceProj Γ τ P k τ_sub Pi) (hk : k = .mut) (hw : Ty.Write τ Pi τ_w τo)
    (hF : τ.Formed D) (hend : τ.Endable D Δ Γ) (hwf : τ.WellFormed D Δ)
    (hval : τo.ValidLifetimes (kill Γ H))
    (hlive : ∀ α ∈ (kill Γ H).live,
      ¬ (Share.life .none (ι.lft (some α)) (.empty (.tuple [])) : Share CAtom BCK BC.Shape).DroppableH v)
    (hdead_ex : ∃ a ∈ ats, (Share.life .none a (.empty (.tuple [])) : Share CAtom BCK BC.Shape).DroppableH v)
    (hsub_end : ∀ υ : Ty, υ.Endable D Δ Γ → υ.ValidLifetimes (kill Γ H) → υ.WellFormed D Δ →
      (shareIn ι υ).SettlesLiveH v) :
    (shareReplace ι τ Pi (.ex ats (shareIn ι τ_sub))).SettlesLiveH v := by
  induction hp using Ty.PlaceProj.rec generalizing τo with
  | base _ hPi =>
    subst hPi hk
    rw [shareReplace]
    intro π dk C P' hm hal
    cases hm with
    | ex hm' =>
      obtain ⟨a, ha, hdrop⟩ := hdead_ex
      have hda := hdrop.dead_of_loan
      have hall := (PStep.exAlive_ex.mp hal).1
      rw [List.all_eq_true] at hall
      have hna := hall a ha
      simp [hda] at hna
  | @derefBox _ τ₀ _ _ _ _ _ _ hv _ hPi _ ih =>
    subst hv hPi hk
    obtain ⟨τ₁, rfl, hw'⟩ := ty_write_box_inv hw
    have hend₀ : τ₀.Endable D Δ Γ := by
      cases hend with
      | box e h => cases e; exact h
      | _ => cases ‹_ = _›
    rw [shareReplace, Share.settlesLiveH_ptr]
    exact ih rfl hw' (by cases hF with | box h => exact h) hend₀
      (Ty.WellFormed.box_iff.mp hwf) (by simpa [Ty.ValidLifetimes, Ty.allLifetimes] using hval)
  | @derefMutBorrow _ _ α τ_p τ_c _ _ _ Pi' _ hv _ hPi _ _ ih =>
    subst hv hPi hk
    obtain ⟨τ₁, rfl, hw'⟩ := ty_write_mutBorrow_inv hw
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    have hαlive : α ∈ (kill Γ H).live := by
      have := hval.1; simpa [LftValid, LftLiveOpt, LftLive, LftVar.toFree?] using this
    have hend_c : τ_c.Endable D Δ Γ := by
      cases hend with
      | mutBorrow e _ hc => injection e with _ _ e3; subst e3; exact hc
      | _ => cases ‹_ = _›
    rw [shareReplace, Share.settlesLiveH_ptr, Share.settlesLiveH_life_edit]
    refine ⟨ih rfl hw' (by cases hF with | mutBorrow _ _ h => exact h) hend_c
        (Ty.WellFormed.mutBorrow_iff.mp hwf).2.2.1 hval.2.2,
      fun hd => absurd ((loan_leHf_dead hd).2 (leHf_refl v _)) (hlive α hαlive),
      fun _ hn => by simp [Share.isNone] at hn, by simp⟩
  | derefShrBorrow _ _ _ _ hk' => subst hk; simp at hk'
  | @enterMutLoan _ τ₀ _ _ _ _ _ _ hv hPi _ _ ih =>
    subst hv hPi hk
    obtain ⟨τ₁, rfl, hw'⟩ := ty_write_mutLoan_inv hw
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    have hend₀ : τ₀.Endable D Δ Γ := by
      cases hend with
      | mutLoan e h => injection e with _ e2; subst e2; exact h
      | _ => cases ‹_ = _›
    rw [shareReplace, Share.settlesLiveH_life_none]
    exact ih rfl hw' (by cases hF with | mutLoan _ h => exact h) hend₀
      (Ty.WellFormed.mutLoan_iff.mp hwf).1 hval.2
  | enterShrLoan _ _ hk' => exact (hk' hk).elim
  | @enterResLoan _ _ τ_p τ_c τ_f α β _ _ Pi' _ hv hPi hα _ _ ih =>
    subst hv hPi hk
    obtain ⟨hF₀, _⟩ : τ_c.Formed D ∧ τ_c.shape = τ_f.shape := by
      cases hF with | resLoan _ _ _ hc _ e => exact ⟨hc, e⟩
    obtain ⟨τ₁, rfl, hw'⟩ := ty_write_resLoan_inv hw
    obtain ⟨a, rfl⟩ : ∃ a, α = some a := by
      cases α with | none => exact hα.elim | some a => exact ⟨a, rfl⟩
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    have halive : a ∈ (kill Γ H).live := by
      have := hval.1; simpa [LftValid, LftLiveOpt, LftLive, LftVar.toFree?] using this
    obtain ⟨hend_c, hend_f⟩ : τ_c.Endable D Δ Γ ∧ τ_f.Endable D Δ Γ := by
      cases hend with
      | resLoan e hc hf _ => injection e with _ _ e3 _ e5; subst e3 e5; exact ⟨hc, hf⟩
      | _ => cases ‹_ = _›
    have hwf_r := Ty.WellFormed.resLoan_iff.mp hwf
    rw [shareReplace, Share.settlesLiveH_life_edit, Share.settlesLiveH_life_none]
    refine ⟨ih rfl hw' hF₀ hend_c hwf_r.2.2.2.1 hval.2.2.1,
      fun hd => absurd ((loan_leHf_dead (by simpa [LftVar.monadLift_eq_ofOpt, LftVar.toFree?] using hd)).2
        (leHf_refl v _)) (hlive a halive),
      fun hd _ => absurd ((loan_leHf_dead (by simpa [LftVar.monadLift_eq_ofOpt, LftVar.toFree?] using hd)).2
        (leHf_refl v _)) (hlive a halive),
      hsub_end τ_f hend_f hval.2.2.2.2 hwf_r.2.2.2.2.1⟩
  | @fieldTuple _ _ τs i _ _ _ Pi' _ hv _ hPi hi _ ih =>
    subst hv hPi hk
    obtain ⟨τ₁, rfl, hw'⟩ := ty_write_tuple_inv hi hw
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    have hv1 : τ₁.ValidLifetimes (kill Γ H) := by
      have hm := List.getElem_mem (l := τs.set i τ₁) (n := i) (by simpa using hi)
      rw [List.getElem_set_self] at hm
      exact hval _ hm
    have hend_t : ∀ υ ∈ τs, υ.Endable D Δ Γ := by
      cases hend with
      | tuple e h => cases e; exact List.forall_mem_iff_forall_getElem.mpr h
      | _ => cases ‹_ = _›
    have hwf_t := Ty.WellFormed.tuple_iff.mp hwf
    rw [shareReplace, Share.settlesLiveH_tuple, List.getD_eq_getElem _ _ hi]
    intro σ hσ
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hσ
    simp only [List.getElem_set]
    by_cases hji : i = j
    · subst hji; simp only [↓reduceIte]
      exact ih rfl hw' (by cases hF with | tuple h => exact h _ (List.getElem_mem hi))
        (hend_t _ (List.getElem_mem hi)) (hwf_t _ (List.getElem_mem hi)) hv1
    · simp only [hji, ↓reduceIte]
      have hj' : j < τs.length := by simpa using hj
      simp only [List.getElem_map]
      have hvj : τs[j].ValidLifetimes (kill Γ H) := by
        have hm := List.getElem_mem (l := τs.set i τ₁) (n := j) (by simpa using hj')
        rw [List.getElem_set_ne hji] at hm
        exact hval _ hm
      exact hsub_end τs[j] (hend_t _ (List.getElem_mem hj')) hvj (hwf_t _ (List.getElem_mem hj'))
  | @fieldCons _ _ T_name n τs υs f _ _ _ Pi' _ hv _ hPi hf _ ih =>
    subst hv hPi hk
    obtain ⟨υ₁, rfl, hw'⟩ := ty_write_cons_inv hf hw
    simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
    have hv1 : υ₁.ValidLifetimes (kill Γ H) := by
      have hm := List.getElem_mem (l := υs.set f υ₁) (n := f) (by simpa using hf)
      rw [List.getElem_set_self] at hm
      exact hval _ hm
    have hend_c : ∀ υ ∈ υs, υ.Endable D Δ Γ := by
      cases hend with
      | cons e h => cases e; exact List.forall_mem_iff_forall_getElem.mpr h
      | _ => cases ‹_ = _›
    have hwf_c := (Ty.WellFormed.cons_iff.mp hwf).2.2
    rw [shareReplace, Share.con, Share.settlesLiveH_variant, List.getD_eq_getElem _ _ hf]
    intro a ha σ hσ
    rw [List.mem_singleton] at ha; subst ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hσ
    simp only [List.getElem_set]
    by_cases hjf : f = j
    · subst hjf; simp only [↓reduceIte]
      exact ih rfl hw' (by cases hF with | cons _ h => exact h _ (List.getElem_mem hf))
        (hend_c _ (List.getElem_mem hf)) (hwf_c _ (List.getElem_mem hf)) hv1
    · simp only [hjf, ↓reduceIte]
      have hj' : j < υs.length := by simpa using hj
      simp only [List.getElem_map]
      have hvj : υs[j].ValidLifetimes (kill Γ H) := by
        have hm := List.getElem_mem (l := υs.set f υ₁) (n := j) (by simpa using hj')
        rw [List.getElem_set_ne hjf] at hm
        exact hval _ hm
      exact hsub_end υs[j] (hend_c _ (List.getElem_mem hj')) hvj (hwf_c _ (List.getElem_mem hj'))

private theorem envOwnI_hide_congr {H : Finset Lifetime} {l : List (String × Ty)}
    (hval : Env.ValidLifetimes (kill Γ H) ⟨l⟩) :
    envOwnI GF D η { ι with lft := hideNaming H ι.lft } ⟨l⟩ = envOwnI GF D η ι ⟨l⟩ :=
  envOwnI_congr fun p hp => shareIn_lft_congr_all (hideNaming_none (H := H) (ρ := ι.lft)) fun α hα => by
    have hlive : α ∈ (kill Γ H).live := Ty.lifetimes_of_validLifetimes (hval p.1 p.2 hp) α hα
    have hnot : α ∉ H := fun hαH => by
      simp only [kill, Finset.mem_filter] at hlive
      exact hlive.2 ⟨α, hαH, .reflOld rfl⟩
    exact hideNaming_of_not_mem hnot

theorem reorgI_fold [RdIEmpty GF CI] (hD : D.WellFormed) (ts : TypeSound D) [IslandsFin GF CI interpI]
    {p : Place} {π : Path} {τ τ' : Ty} {γs : List Lifetime}
    (hp : Env.PlaceProj Γ Ω p .mut τ π) (hf : Fold D Δ Γ γs τ τ')
    (hsub : γs.toFinset ⊆ Γ.live) (hfr : γs.toFinset ∩ Γ.frozen = ∅)
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ γs.toFinset ∧ c.longer ∉ γs.toFinset)
    (hend : γs ≠ [] → Env.Endable D Δ Γ Ω)
    (hw : Env.Write Ω π τ' Ω') (hΓ : Γ' = kill Γ γs.toFinset)
    (hval : Env.ValidLifetimes Γ' Ω') :
    SemReorgI GF D Δ Γ Ω Γ' Ω' := by
  subst hΓ
  have hsh : τ'.shape = τ.shape := fold_shape hf
  refine ⟨Inv.write_shapes hp hsh hw, fun η _ ι F J hA hJ hok => ?_⟩
  by_cases hγnil : γs = []
  · subst hγnil
    have hΓeq : kill Γ ([] : List Lifetime).toFinset = Γ := by
      cases Γ; simp [kill]
    rw [hΓeq]
    have hsub_ty : Subtype D Δ Γ ∅ τ τ' := fold_nil_subtype hf (Inv.placeProj_wf hok.wf hp)
    have hwf_τ : τ.WellFormed D Δ := Inv.placeProj_wf hok.wf hp
    iintro HCl
    ihave HCl := clG_subtype ts hA $$ HCl
    imod (env_focus_share (η := η) (J := iprop(□ (∀ (x : Ty × Ty × PLoc), ⌜Subtype D Δ Γ ∅ x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ →
      leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2)) ∗ J)) hp hok.ok) $$ [HCl] with HCl
    · iapply (clG_mono (by iintro ⟨#Hs, Henv, HJ⟩; isplitl [Henv]; iexact Henv; isplitl []; iexact Hs; iexact HJ)) $$ HCl
    ihave HCl := clG_lives $$ HCl
    have hstep : iprop(Lives (GF := GF) (C := CI) ι Γ ∗
        (∃ (ℓ' : PLoc) (X : IProp GF) (g : Option ℚ),
          ⌜X ⊢ crossed (GF := GF) (η p.var) p.projs ℓ'⌝ ∧
          (Timed.liftI X ∗ RawI.ownO g (shareIn ι τ) ℓ' ∗
          Timed.hence iprop(∀ (Γ₁ : LftCtx) (ρ : Option Lifetime → CAtom) (τn : Ty) (Ω'' : Env),
            ⌜Γ.live ⊆ Γ₁.live ∧ ρ none = ι.lft none ∧
              (∀ x υ, (x, υ) ∈ Ω.bindings → ∀ α ∈ υ.lifetimes, ρ (some α) = ι.lft (some α)) ∧
              Env.Write Ω π τn Ω'' ∧ τn.shape = τ.shape⌝ →
            Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ₁ -∗
            Timed.liftI X -∗ RawI.ownO g (shareIn { ι with lft := ρ } τn) ℓ' -∗
              upd (interp := interpI) (envOwnI GF D η { ι with lft := ρ } Ω'')))) ∗
        (□ (∀ (x : Ty × Ty × PLoc), ⌜Subtype D Δ Γ ∅ x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ →
          leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2)) ∗ J)) ⊢@{T}
        upd (interp := interpI) iprop(envOwnI GF D η ι Ω' ∗ J) := by
      iintro ⟨#HL, ⟨%ℓ', %X, %g, %_, HX, HO, HK⟩, #Hsub, HJ⟩
      ihave #Hle := Hsub $$ %(τ, τ', ℓ') %⟨hsub_ty, hwf_τ⟩
      ihave HO' := (ownO_sub (GF := GF) (Loc := PLoc) (g := g) (τ := shareIn ι τ) (τ' := shareIn ι τ') (ℓ := ℓ')) $$ [HO]
      · isplitl []; iexact Hle; iexact HO
      ihave HK := hence_elimT $$ HK
      ihave Henv := HK $$ %Γ %ι.lft %τ' %Ω'
        %⟨Finset.Subset.rfl, rfl, fun _ _ _ _ _ => rfl, hw, hsh⟩ HL HX HO'
      imod Henv
      imodintro
      iframe
    ihave HCl := clG_mono hstep $$ HCl
    imod clG_run $$ HCl with HCl
    iapply (reorg_done (X := envX η Ω' J) .refl)
    iexact HCl
  · cases hf with
    | @cons T_name T_d n αs' τs τs' υs τf hv0 hv1 hT hn hαs' hlenτ hcompat hlenγ hnd hτf hlenυ hsub_k =>
      subst hv0 hv1 hτf
      have hwf_cons : (Ty.cons T_name n τs υs).WellFormed D Δ := Inv.placeProj_wf hok.wf hp
      have hcons_wf := Ty.WellFormed.cons_iff.mp hwf_cons
      obtain ⟨T_d', hT', hlenτs, -⟩ := hcons_wf.2.1
      obtain rfl := hT.unique hT'
      have hlenτs' : τs'.length = T_d.typeVars.length := hlenτ.symm.trans hlenτs.symm
      have hpos : 0 < (T_d.ctorExists n).length := by
        rw [← hlenγ]; exact List.length_pos_iff.mpr hγnil
      have hshp_eq : τs.map ι.shapeOf = τs'.map ι.shapeOf := by
        refine List.ext_getElem (by simp [hlenτ]) fun j h₁ h₂ => ?_
        simp only [List.getElem_map]
        exact shapeOf_eq (ι := ι) (hcompat j (by simpa using h₁)).toShape
      obtain ⟨e₁, e₂, hx, hl, htp⟩ := hp
      subst e₁ e₂
      rename_i x P i τx Pi
      obtain ⟨eπ, eΩ', hl', hw'⟩ := hw
      simp only [Path.mk.injEq] at eπ
      obtain ⟨rfl, rfl⟩ := eπ
      rw [hl] at hl'; cases hl'
      rename_i τx'
      have hb := binding_of_pos' hx hl
      have hmem : (x, τx) ∈ Ω.bindings := List.mem_of_getElem? hb
      have hFx : τx.Formed D := hok.2.1 x τx hmem
      have hvx : τx.ValidLifetimes Γ := hok.1 x τx hmem
      have hend_Ω : Env.Endable D Δ Γ Ω := hend hγnil
      obtain ⟨l⟩ := Ω
      have hΩ'eq : Ω' = ⟨l.set i (x, τx')⟩ := by rw [eΩ']; simp [Env.update, hb]
      obtain ⟨hsplit, hrecomb⟩ := envOwnI_split_erase (GF := GF) (D := D) (η := η) (ι := ι) l i x τx hb
      have hval_set : Env.ValidLifetimes (kill Γ γs.toFinset) ⟨l.set i (x, τx')⟩ := hΩ'eq ▸ hval
      have hval_x : τx'.ValidLifetimes (kill Γ γs.toFinset) :=
        hval_set x τx' (by
          have hi : i < l.length := (List.getElem?_eq_some_iff.1 hb).1
          have hm := List.getElem_mem (l := l.set i (x, τx')) (n := i) (by simpa using hi)
          rwa [List.getElem_set_self] at hm)
      have hmem_er : ∀ {α : Type} {xs : List α} {k : Nat} {a b : α}, a ∈ xs.eraseIdx k → a ∈ xs.set k b := by
        intro α xs
        induction xs with
        | nil => intro k a b h; cases h
        | cons x xs ih =>
          intro k a b h
          cases k with
          | zero => exact List.mem_cons_of_mem b h
          | succ k =>
            rcases List.mem_cons.1 h with rfl | h'
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem x (ih h')
      have hval_er : Env.ValidLifetimes (kill Γ γs.toFinset) ⟨l.eraseIdx i⟩ :=
        fun y υ hy => hval_set y υ (hmem_er hy)
      have hmem_er_orig : ∀ {α : Type} {xs : List α} {k : Nat} {a : α}, a ∈ xs.eraseIdx k → a ∈ xs := by
        intro α xs
        induction xs with
        | nil => intro k a h; cases h
        | cons x xs ih =>
          intro k a h
          cases k with
          | zero => exact List.mem_cons_of_mem x h
          | succ k =>
            rcases List.mem_cons.1 h with rfl | h'
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem x (ih h')
      set σ_ex : Share CAtom BCK BC.Shape :=
        .ex (γs.map (ι.lft ∘ some)) (shareIn ι (.cons T_name n τs υs))
      set σ_mid : Share CAtom BCK BC.Shape := shareReplace ι τx Pi σ_ex
      have hσ_ex_lay : σ_ex.layout = ι.layoutOf (.cons T_name n τs υs) := by
        rw [← layout_shareIn]; rfl
      have hle_pack : iprop(□ (∀ (x : Ty × Ty × PLoc), ⌜Subtype D Δ Γ ∅ x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ →
          leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2))) ⊢@{T}
          leS (GF := GF) (Loc := PLoc) σ_mid (shareIn ι τx') := by
        refine Entails.trans ?_ (leS_shareReplace htp rfl hw' hFx hsh)
        iintro #Hsub
        ihave #Htup := leS_tuple_of_sub (GF := GF) (D := D) (Δ := Δ) (Γ := Γ) (ι := ι) υs
          (T_d.fieldTypesExists n αs' τs' (γs.map some)) hlenυ
          (fun k hk => ⟨hsub_k k hk, hcons_wf.2.2 _ (List.getElem_mem hk)⟩) $$ Hsub
        iapply (leS_trans (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)
          (τ := .ex (γs.map (ι.lft ∘ some))
            (shareIn ι (.cons T_name n τs' (T_d.fieldTypesExists n αs' τs' (γs.map some))))))
        isplitl []
        · dsimp only [σ_ex]
          rw [shareIn_cons, shareIn_cons, hshp_eq]
          iapply (leS_ex_con (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)); iexact Htup
        · have hmap_eq : (γs.map some).map ι.lft = γs.map (ι.lft ∘ some) := by simp [List.map_map]
          rw [← hmap_eq]
          iapply (leF_leS (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (ℓ := PLoc.ofTup default))
          iapply (RawI.leF_pack_ex_adt (GF := GF) (Loc := PLoc) (ι := ι) (ℓ := PLoc.ofTup default)
            hD hT hlenτs' hn hαs' (by simpa using hlenγ) hpos)
          iempintro
      have hpack : ([∗list] γ ∈ γs, Timed.liftI (IslandsExTok.ExAtom (ι.lft (some γ)).atom)) ∗
          iprop(Lives (GF := GF) (C := CI) ι Γ ∗
            leS (GF := GF) (Loc := PLoc) σ_mid (shareIn ι τx') ∗
            RawI.ownI (GF := GF) (shareIn ι τx) (η x)) ⊢@{T}
          upd (interp := interpI) iprop(leS (GF := GF) (Loc := PLoc) σ_mid (shareIn ι τx') ∗
            RawI.ownI (GF := GF) σ_mid (η x)) := by
        iintro ⟨Hγs, #HL, #Hle, Hx⟩
        ihave Hx := (show RawI.ownI (GF := GF) (shareIn ι τx) (η x) ⊢@{T}
          RawI.ownO none (shareIn ι τx) (η x) by rw [ownO_none]) $$ Hx
        have hEx_map : ∀ (lγ : List Lifetime),
            ([∗list] γ ∈ lγ, Timed.liftI (IslandsExTok.ExAtom (ι.lft (some γ)).atom)) ⊢@{T}
            ([∗list] a ∈ lγ.map (ι.lft ∘ some), Timed.liftI (IslandsExTok.ExAtom a.atom)) := by
          intro lγ
          induction lγ with
          | nil => exact .rfl
          | cons _ _ ih => exact sep_mono .rfl ih
        ihave Hats := (hEx_map γs) $$ Hγs
        have hsc : shareIn ι (.cons T_name n τs υs) =
            .variant (.adt T_name (τs.map ι.shapeOf)) [(n, υs.map (shareIn ι))] := shareIn_cons
        imod (ty_focus_shareReplace_k htp rfl hFx hvx hσ_ex_lay rfl (ℓ := η x) (g := none)) $$ [Hx Hats] with Hxo
        · isplitl []; iexact HL
          isplitl [Hx]; iexact Hx
          iintro %ℓ' %g' HO
          iapply (RawI.ownO_pack_ex (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (g := g')
            (ats := γs.map (ι.lft ∘ some)) (b := .adt T_name (τs.map ι.shapeOf)) (n := n)
            (τs_f := υs.map (shareIn ι)) (τ_target := σ_ex) (ℓ := ℓ'))
          isplitl []
          · rw [← hsc]; iapply (leF_refl (GF := GF) (C := CI)); iempintro
          · isplitl [Hats]; iexact Hats
            rw [← hsc]; iexact HO
        imodintro
        isplitl []; iexact Hle
        iapply (show RawI.ownO none σ_mid (η x) ⊢@{T} RawI.ownI σ_mid (η x) by rw [ownO_none])
        iexact Hxo
      let l_rest : List (Share CAtom BCK BC.Shape × PLoc) := (l.eraseIdx i).map fun p => (shareIn ι p.2, η p.1)
      have hrest_eq : envOwnI GF D η ι ⟨l.eraseIdx i⟩ ⊣⊢@{T}
          [∗list] q ∈ l_rest, RawI.ownI (GF := GF) q.1 q.2 :=
        bigSepL_map_eq (fun p : String × Ty => (shareIn ι p.2, η p.1))
          (fun q => RawI.ownI (GF := GF) q.1 q.2) (l.eraseIdx i)
      iintro HCl
      ihave HCl := clG_lives $$ HCl
      ihave HCl := clG_subtype ts hA $$ HCl
      have hpre_fold : ClG (interpR := interpI) ι F Γ iprop(
          □ (∀ (x : Ty × Ty × PLoc), ⌜Subtype D Δ Γ ∅ x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ →
            leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2)) ∗
          Lives (GF := GF) (C := CI) ι Γ ∗ envOwnI GF D η ι ⟨l⟩ ∗ J) ⊢
          ClG (interpR := interpI) ι F Γ iprop(
            (Lives (GF := GF) (C := CI) ι Γ ∗
              leS (GF := GF) (Loc := PLoc) σ_mid (shareIn ι τx') ∗
              RawI.ownI (GF := GF) (shareIn ι τx) (η x)) ∗
            ([∗list] q ∈ l_rest, RawI.ownI (GF := GF) q.1 q.2) ∗ J) :=
        clG_mono (by
          iintro ⟨#Hsub, #HL, Henv, HJ⟩
          icases hsplit $$ Henv with ⟨Hx, Hrest⟩
          ihave #Hle := hle_pack $$ Hsub
          isplitl [Hx]
          · isplitl []; iexact HL; isplitl []; iexact Hle; iexact Hx
          · isplitr [HJ]
            · iapply hrest_eq.1; iexact Hrest
            · iexact HJ)
      ihave HCl := hpre_fold $$ HCl
      have := IslandsG.fin_persistent (GF := GF) (C := CI) (interp := interpI)
      have hfold := clG_fold_gen (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (interpR := interpI)
        (ι := ι) (F := F) (Γ := Γ) (γs := γs)
        (P_before := iprop(Lives (GF := GF) (C := CI) ι Γ ∗
          leS (GF := GF) (Loc := PLoc) σ_mid (shareIn ι τx') ∗
          RawI.ownI (GF := GF) (shareIn ι τx) (η x)))
        (P_folded := iprop(leS (GF := GF) (Loc := PLoc) σ_mid (shareIn ι τx') ∗ RawI.ownI (GF := GF) σ_mid (η x)))
        (P_rest := [∗list] q ∈ l_rest, RawI.ownI (GF := GF) q.1 q.2)
        (J := J) hnd hsub hfr hnc hJ hpack (fun S => by
          let ι' : Interp CAtom := { ι with lft := hideNaming γs.toFinset ι.lft }
          have hnone_eq : ι.lft none = ι'.lft none := (hideNaming_none (H := γs.toFinset) (ρ := ι.lft)).symm
          have hA' : AgreeI D Δ ι' _ F := AgreeI.args_congr (ι₁ := ι) (ι₂ := ι') rfl hnone_eq hA
          iintro ⟨#HN, ⟨#Hle, Hmid⟩, Hrest⟩
          ihave #Hset1 := (now_monoT (μ := fun v => ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) → σ_mid.SettlesLiveH (killT K (id v)))
            fun v ⟨hProt, hLive, _, hFr, hMod, hDead⟩ K hK => by
              have hle_k := killT_infl K v
              have hFr' : FrameOf F.base F.level F.unprot (killT K v) :=
                ⟨fun x hx => ⟨fun hd => by
                  by_contra hxd0
                  have hxd := fun k => hxd0 ((hFr.1 x hx).1 k)
                  obtain ⟨c, hc | hc, hk⟩ := hd
                  · exact hxd (v.dead_down hk hc)
                  · rcases hK with rfl | ⟨a, haS, rfl⟩
                    · simp at hc
                    · have ec : c = a := by simpa using hc
                      exact hProt x hx a haS hxd (ec ▸ hk),
                  fun hd => hle_k.2 ((hFr.1 x hx).2 hd)⟩,
                 fun x y hx hy hxd hxy => hle_k.1 _ _ (hFr.2 x y hx hy hxd hxy)⟩
              have hMod' : FromBC.Models ι'.lft (kill Γ γs.toFinset) (killT K v) := hMod.future hle_k
              have hDead' : ∀ b, (Share.life .none (ι'.lft b) (.empty (.tuple [])) : Share CAtom BCK BC.Shape).DroppableH (killT K v) →
                  LftDead (kill Γ γs.toFinset) b := fun b hdrop => by
                by_contra hnd_b
                obtain ⟨γ, rfl, hγ⟩ := LftLiveOpt.iff_exists.mp (LftLiveOpt.of_not_dead hnd_b)
                have hγd := fun k => hnd_b ((hDead (some γ)).mp k)
                obtain ⟨c, hc | hc, hk⟩ := IslandsReal.dead_iff.1 hdrop.dead_of_loan
                · exact hγd (v.dead_down hk hc)
                · rcases hK with rfl | ⟨a, haS, rfl⟩
                  · simp at hc
                  · have ec : c = a := by simpa using hc
                    exact hLive γ hγ a haS (ec ▸ hk)
              have hsub_end : ∀ υ : Ty, υ.Endable D Δ Γ → υ.ValidLifetimes (kill Γ γs.toFinset) → υ.WellFormed D Δ →
                  (shareIn ι υ).SettlesLiveH (killT K v) := fun υ hEu hVu hWu => by
                have hpeq : shareIn ι υ = shareIn ι' υ :=
                  shareIn_lft_congr_all hnone_eq fun β hβ => by
                    have hβlive : β ∈ (kill Γ γs.toFinset).live := Ty.lifetimes_of_validLifetimes hVu β hβ
                    have hβnotH : β ∉ γs.toFinset := (Finset.mem_sdiff.mp (kill_isolated_live hnc ▸ hβlive)).2
                    exact (hideNaming_of_not_mem (H := γs.toFinset) (ρ := ι.lft) hβnotH).symm
                rw [hpeq]
                have hend' : υ.Endable D Δ (kill Γ γs.toFinset) :=
                  endable_kill_subset_of_valid Finset.Subset.rfl hEu hVu
                exact ts.endable hend' hWu ι' (killT K v) (hA'.forgetsHf hFr') (hA'.codes _)
                  (hA'.aliveHf hFr') hMod' fun b hd => hDead' b ((loan_leHf_dead hd).2 (leHf_refl (killT K v) _))
              have hlive_kill : ∀ α ∈ (kill Γ γs.toFinset).live,
                  ¬ (Share.life .none (ι.lft (some α)) (.empty (.tuple [])) : Share CAtom BCK BC.Shape).DroppableH (killT K v) := by
                intro α hα hdrop
                have hαnotH : α ∉ γs.toFinset := (Finset.mem_sdiff.mp (kill_isolated_live hnc ▸ hα)).2
                have hαeq : ι'.lft (some α) = ι.lft (some α) := hideNaming_of_not_mem hαnotH
                exact (hDead' (some α) (hαeq.symm ▸ hdrop)).not_live hα
              by_cases hall : ∀ γ ∈ γs,
                  ¬ (Share.life .none (ι.lft (some γ)) (.empty (.tuple [])) : Share CAtom BCK BC.Shape).DroppableH (killT K v)
              · have hdead_Γ := fun {b} (hb : LftDead Γ b) => by
                  have hnotH : ∀ γ, b = some γ → γ ∉ γs.toFinset := fun γ e hγ => by
                    subst e; exact hb.not_live (hsub hγ)
                  have heq : ι'.lft b = ι.lft b := by
                    cases b with
                    | none => exact hideNaming_none (H := γs.toFinset) (ρ := ι.lft)
                    | some γ => exact hideNaming_of_not_mem (hnotH γ rfl)
                  exact heq ▸ hMod'.2 (hb.killSet_mono γs.toFinset)
                have hMod_Γ : FromBC.Models ι.lft Γ (killT K v) := by
                  refine ⟨?_, fun hd => hdead_Γ hd⟩
                  intro α β hl u hvu hdβ
                  revert hdβ
                  induction hl using LftLe.rec with
                  | refl => exact id
                  | deadLe h => intro _; exact Worlds.dead_mono hvu (hdead_Γ h)
                  | trans _ _ ih1 ih2 => intro hd; exact ih1 (ih2 hd)
                  | @assum α' β' hcm =>
                    intro hdβ
                    by_cases e : α' = β'
                    · exact e ▸ hdβ
                    · obtain ⟨hαnotH, hβnotH⟩ := hnc ⟨α', β'⟩ hcm e
                      have hαeq : ι'.lft (some α') = ι.lft (some α') := hideNaming_of_not_mem hαnotH
                      have hβeq : ι'.lft (some β') = ι.lft (some β') := hideNaming_of_not_mem hβnotH
                      exact hαeq ▸ hMod'.le ((LftLe.assum hcm).killSet_mono γs.toFinset) u hvu (hβeq.symm ▸ hdβ)
                have hset_x : (shareIn ι τx).SettlesLiveH (killT K v) :=
                  ts.endable (hend_Ω x τx hmem) (hok.wf x τx hmem) ι (killT K v)
                    (hA.forgetsHf hFr') (hA.codes _) (hA.aliveHf hFr') hMod_Γ fun b hd => by
                      cases b with
                      | none => exact .emptyDead rfl
                      | some δ =>
                        by_cases hδH : δ ∈ γs.toFinset
                        · exact absurd ((loan_leHf_dead hd).2 (leHf_refl (killT K v) _))
                            (hall δ (List.mem_toFinset.mp hδH))
                        · have hδeq : ι'.lft (some δ) = ι.lft (some δ) := hideNaming_of_not_mem hδH
                          have hdk := hDead' (some δ) ((loan_leHf_dead (hδeq.symm ▸ hd)).2 (leHf_refl (killT K v) _))
                          by_contra hnd_δ
                          have hliveδ : δ ∈ Γ.live := LftLiveOpt.of_not_dead hnd_δ
                          have hlive_k : δ ∈ (kill Γ γs.toFinset).live :=
                            (kill_isolated_live hnc) ▸ Finset.mem_sdiff.mpr ⟨hliveδ, hδH⟩
                          exact hdk.not_live hlive_k
                exact settlesLiveH_shareReplace_allLive htp rfl hw' hFx hval_x hlive_kill hset_x
              · push Not at hall
                obtain ⟨γ₀, hγ₀, hdrop₀⟩ := hall
                exact settlesLiveH_shareReplace_someDead htp rfl hw' hFx
                  (hend_Ω x τx hmem) (hok.wf x τx hmem) hval_x hlive_kill
                  ⟨ι.lft (some γ₀), List.mem_map.mpr ⟨γ₀, hγ₀, rfl⟩, hdrop₀⟩
                  hsub_end) $$ HN
          ihave #Hset2 := (now_monoT (μ := fun v => ∀ q ∈ l_rest, ∀ K : Finset Atom, (K = ∅ ∨ ∃ a ∈ S, K = {a}) →
              q.1.SettlesLiveH (killT K (id v)))
            fun v ⟨hProt, hLive, _, hFr, hMod, hDead⟩ q hq K hK => by
              have hle_k := killT_infl K v
              have hFr' : FrameOf F.base F.level F.unprot (killT K v) :=
                ⟨fun x hx => ⟨fun hd => by
                  by_contra hxd0
                  have hxd := fun k => hxd0 ((hFr.1 x hx).1 k)
                  obtain ⟨c, hc | hc, hk⟩ := hd
                  · exact hxd (v.dead_down hk hc)
                  · rcases hK with rfl | ⟨a, haS, rfl⟩
                    · simp at hc
                    · have ec : c = a := by simpa using hc
                      exact hProt x hx a haS hxd (ec ▸ hk),
                  fun hd => hle_k.2 ((hFr.1 x hx).2 hd)⟩,
                 fun x y hx hy hxd hxy => hle_k.1 _ _ (hFr.2 x y hx hy hxd hxy)⟩
              have hMod' : FromBC.Models ι'.lft (kill Γ γs.toFinset) (killT K v) := hMod.future hle_k
              have hDead' : ∀ b, (Share.life .none (ι'.lft b) (.empty (.tuple [])) : Share CAtom BCK BC.Shape).DroppableH (killT K v) →
                  LftDead (kill Γ γs.toFinset) b := fun b hdrop => by
                by_contra hnd_b
                obtain ⟨γ, rfl, hγ⟩ := LftLiveOpt.iff_exists.mp (LftLiveOpt.of_not_dead hnd_b)
                have hγd := fun k => hnd_b ((hDead (some γ)).mp k)
                obtain ⟨c, hc | hc, hk⟩ := IslandsReal.dead_iff.1 hdrop.dead_of_loan
                · exact hγd (v.dead_down hk hc)
                · rcases hK with rfl | ⟨a, haS, rfl⟩
                  · simp at hc
                  · have ec : c = a := by simpa using hc
                    exact hLive γ hγ a haS (ec ▸ hk)
              obtain ⟨⟨y, υ⟩, hy, rfl⟩ := List.mem_map.mp hq
              have hpeq : shareIn ι υ = shareIn ι' υ :=
                shareIn_lft_congr_all hnone_eq fun β hβ => by
                  have hβlive : β ∈ (kill Γ γs.toFinset).live := Ty.lifetimes_of_validLifetimes (hval_er y υ hy) β hβ
                  have hβnotH : β ∉ γs.toFinset := (Finset.mem_sdiff.mp (kill_isolated_live hnc ▸ hβlive)).2
                  exact (hideNaming_of_not_mem (H := γs.toFinset) (ρ := ι.lft) hβnotH).symm
              rw [hpeq]
              have hend' : υ.Endable D Δ (kill Γ γs.toFinset) :=
                endable_kill_subset_of_valid Finset.Subset.rfl (hend_Ω y υ (hmem_er_orig hy)) (hval_er y υ hy)
              exact ts.endable hend' (hok.wf y υ (hmem_er_orig hy)) ι' (killT K v)
                (hA'.forgetsHf hFr') (hA'.codes _) (hA'.aliveHf hFr') hMod'
                fun b hd => hDead' b ((loan_leHf_dead hd).2 (leHf_refl (killT K v) _))) $$ HN
          ihave ⟨%Zs1, HZ1, HR1⟩ := (ownI_readyOrSealed_one (GF := GF) (Loc := PLoc) (Val := PL.Value)
            (step := id) (F_t := (·.setHid S)) (S := S) (fun _ => le_rfl) (fun _ => ⟨fun _ _ h => h, Set.Subset.rfl⟩)
            σ_mid (η x)) $$ [Hmid]
          · isplitl []; iexact Hset1; iexact Hmid
          ihave ⟨%Zs2, HZ2, HR2⟩ := (ownI_readyOrSealed_list (GF := GF) (Loc := PLoc) (Val := PL.Value)
            (step := id) (F_t := (·.setHid S)) (S := S) (fun _ => le_rfl) (fun _ => ⟨fun _ _ h => h, Set.Subset.rfl⟩)
            l_rest) $$ [Hrest]
          · isplitl []; iexact Hset2; iexact Hrest
          iexists Zs1 ++ Zs2
          isplitl [HZ1 HZ2]
          · iapply (evFin_app (GF := GF) (C := CI)); iframe HZ1 HZ2
          · ihave HR1' := (readyOrSealedAt_mono_Zs (C := CI) (Zs₁ := Zs1) (Zs₂ := Zs1 ++ Zs2)
              fun _ hz => List.mem_append_left _ hz) $$ HR1
            ihave HR2' := (readyOrSealedAt_mono_Zs (C := CI) (Zs₁ := Zs2) (Zs₂ := Zs1 ++ Zs2)
              fun _ hz => List.mem_append_right _ hz) $$ HR2
            ihave Hle_rs : IslandsI.readyOrSealed (Zs1 ++ Zs2) S
                (tick (·.setHid S) (leS (GF := GF) (Loc := PLoc) σ_mid (shareIn ι τx'))) $$ []
            · iapply ((stable_tick (t := (·.setHid S)) (fun _ => ⟨fun _ _ h => h, Set.Subset.rfl⟩) leS_stable).trans
                (only_zero_readyOrSealedAt only_affine))
              iexact Hle
            have hjoin1 : iprop(IslandsI.readyOrSealed (Zs1 ++ Zs2) S
                  (tick (·.setHid S) (leS (GF := GF) (Loc := PLoc) σ_mid (shareIn ι τx'))) ∗
                IslandsI.readyOrSealed (Zs1 ++ Zs2) S (tick (·.setHid S) (RawI.ownI (GF := GF) σ_mid (η x)))) ⊢@{T}
                IslandsI.readyOrSealed (Zs1 ++ Zs2) S
                  (tick (·.setHid S) iprop(leS (GF := GF) (Loc := PLoc) σ_mid (shareIn ι τx') ∗
                    RawI.ownI (GF := GF) σ_mid (η x))) :=
              IslandsI.readyOrSealedAt_sep.trans
                (fun v f => and_intro (and_elim_l.trans ((tick_sep (t := (·.setHid S))).2 v f)) and_elim_r)
            ihave Hmid_rs := hjoin1 $$ [Hle_rs HR1']; · iframe
            have hjoin2 : iprop(IslandsI.readyOrSealed (Zs1 ++ Zs2) S
                  (tick (·.setHid S) iprop(leS (GF := GF) (Loc := PLoc) σ_mid (shareIn ι τx') ∗
                    RawI.ownI (GF := GF) σ_mid (η x))) ∗
                IslandsI.readyOrSealed (Zs1 ++ Zs2) S
                  (tick (·.setHid S) ([∗list] q ∈ l_rest, RawI.ownI (GF := GF) q.1 q.2))) ⊢@{T}
                IslandsI.readyOrSealed (Zs1 ++ Zs2) S
                  (tick (·.setHid S) iprop((leS (GF := GF) (Loc := PLoc) σ_mid (shareIn ι τx') ∗
                    RawI.ownI (GF := GF) σ_mid (η x)) ∗
                    ([∗list] q ∈ l_rest, RawI.ownI (GF := GF) q.1 q.2))) :=
              IslandsI.readyOrSealedAt_sep.trans
                (fun v f => and_intro (and_elim_l.trans ((tick_sep (t := (·.setHid S))).2 v f)) and_elim_r)
            iapply hjoin2; iframe)
      imod hfold $$ HCl with ⟨%hk, HCl⟩
      iapply (reorg_done (X := envX η Ω' J) hk)
      simp only [envX]
      iapply (clG_mono (by
        iintro ⟨⟨#Hle, Hmid⟩, Hrest, HJ⟩
        isplitr [HJ]
        · rw [hΩ'eq]
          ihave Hx' : RawI.ownI (GF := GF) (shareIn ι τx') (η x) $$ [Hmid]
          · iapply (RawI.sub (GF := GF) (τ := σ_mid) (τ' := shareIn ι τx') (ℓ := η x))
            isplitl []
            · iapply (leS_leF (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (ℓ := η x)); iexact Hle
            · iexact Hmid
          ihave Hrest' := hrest_eq.2 $$ Hrest
          have hx_eq : shareIn { ι with lft := hideNaming γs.toFinset ι.lft } τx' = shareIn ι τx' :=
            shareIn_lft_congr_all (hideNaming_none (H := γs.toFinset) (ρ := ι.lft)) fun α hα => by
              have hlive : α ∈ (kill Γ γs.toFinset).live := Ty.lifetimes_of_validLifetimes hval_x α hα
              exact hideNaming_of_not_mem fun hαH => by
                simp only [kill, Finset.mem_filter] at hlive
                exact hlive.2 ⟨α, hαH, .reflOld rfl⟩
          rw [← hx_eq, ← envOwnI_hide_congr hval_er]
          iapply (hrecomb { ι with lft := hideNaming γs.toFinset ι.lft } τx')
          iframe
        · iexact HJ)) $$ HCl

/-! ### `Reorg.forgetMutBorrow` helpers and proof -/

private theorem subtype_of_noBorrowLoanPath {Γ : LftCtx} {τ τ' υ υ' : Ty} {Pi : PathElems}
    (hp : NoBorrowLoanPath τ Pi) (hr : Ty.Read τ Pi υ) (hw : Ty.Write τ Pi υ' τ')
    (hsub : Subtype D Δ Γ ∅ υ υ') : Subtype D Δ Γ ∅ τ τ' := by
  revert τ' υ υ' hr hw hsub
  induction hp with
  | empty e =>
    intro τ' υ υ' hr hw hsub
    subst e
    cases hr using Ty.Read.casesOn with
    | empty =>
      cases hw using Ty.Write.casesOn with
      | empty => exact hsub
      | _ => simp only [reduceCtorEq] at *
    | _ => simp only [reduceCtorEq] at *
  | box e₁ e₂ _ ih =>
    intro τ' υ υ' hr hw hsub
    subst e₁ e₂
    cases hr using Ty.Read.casesOn with
    | derefBox h1 h2 hr' =>
      cases h1; cases h2
      obtain ⟨τ₁, rfl, hw'⟩ := ty_write_box_inv hw
      exact .box rfl rfl (ih hr' hw' hsub)
    | _ => simp only [reduceCtorEq] at *
  | @fieldTuple _ _ _ i _ _ e₁ hget e₂ _ ih =>
    intro τ' υ υ' hr hw hsub
    subst e₁ e₂
    cases hr using Ty.Read.casesOn with
    | fieldTuple h1 h2 hi hr' =>
      cases h1; cases h2
      rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hget; subst hget
      obtain ⟨τ₁, rfl, hw'⟩ := ty_write_tuple_inv hi hw
      refine .tuple rfl rfl (by simp) fun j hj => ?_
      by_cases hji : j = i
      · subst hji; rw [List.getElem_set_self]; exact ih hr' hw' hsub
      · rw [List.getElem_set_ne (Ne.symm hji)]; exact .refl
    | _ => simp only [reduceCtorEq] at *
  | @fieldCons _ _ _ _ _ _ f _ _ e₁ hget e₂ _ ih =>
    intro τ' υ υ' hr hw hsub
    subst e₁ e₂
    cases hr using Ty.Read.casesOn with
    | fieldCons h1 h2 hf hr' =>
      cases h1; cases h2
      rw [List.getElem?_eq_getElem hf, Option.some.injEq] at hget; subst hget
      obtain ⟨υ₁, rfl, hw'⟩ := ty_write_cons_inv hf hw
      refine .cons rfl rfl rfl (fun _ _ => .reflOld rfl) (by simp) fun j hj => ?_
      by_cases hjf : j = f
      · subst hjf; rw [List.getElem_set_self]; exact ih hr' hw' hsub
      · rw [List.getElem_set_ne (Ne.symm hjf)]; exact .refl
    | _ => simp only [reduceCtorEq] at *

private theorem read_wf_of_noBorrowLoanPath {τ υ : Ty} {Pi : PathElems}
    (hp : NoBorrowLoanPath τ Pi) (hr : Ty.Read τ Pi υ) (hwf : τ.WellFormed D Δ) :
    υ.WellFormed D Δ := by
  revert υ hr hwf
  induction hp with
  | empty e =>
    intro υ hr hwf; subst e
    cases hr using Ty.Read.casesOn with
    | empty => exact hwf
    | _ => simp only [reduceCtorEq] at *
  | box e₁ e₂ _ ih =>
    intro υ hr hwf; subst e₁ e₂
    cases hr using Ty.Read.casesOn with
    | derefBox h1 h2 hr' => cases h1; cases h2; exact ih hr' (Ty.WellFormed.box_iff.mp hwf)
    | _ => simp only [reduceCtorEq] at *
  | @fieldTuple _ _ _ i _ _ e₁ hget e₂ _ ih =>
    intro υ hr hwf; subst e₁ e₂
    cases hr using Ty.Read.casesOn with
    | fieldTuple h1 h2 hi hr' =>
      cases h1; cases h2
      rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hget; subst hget
      exact ih hr' (Ty.WellFormed.tuple_iff.mp hwf _ (List.getElem_mem hi))
    | _ => simp only [reduceCtorEq] at *
  | @fieldCons _ _ _ _ _ _ f _ _ e₁ hget e₂ _ ih =>
    intro υ hr hwf; subst e₁ e₂
    cases hr using Ty.Read.casesOn with
    | fieldCons h1 h2 hf hr' =>
      cases h1; cases h2
      rw [List.getElem?_eq_getElem hf, Option.some.injEq] at hget; subst hget
      exact ih hr' ((Ty.WellFormed.cons_iff.mp hwf).2.2 _ (List.getElem_mem hf))
    | _ => simp only [reduceCtorEq] at *

private theorem fold_wf (hD : D.WellFormed) {Γ : LftCtx} {γs : List Lifetime} {τ τ' : Ty}
    (hf : Fold D Δ Γ γs τ τ') (hwf : τ.WellFormed D Δ) : τ'.WellFormed D Δ := by
  cases hf with
  | @cons T_name T_d n αs' τs τs' υs τf hv0 hv1 hT hn hαs' hlenτ hcompat _ _ hτf _ _ =>
    subst hv0 hv1 hτf
    obtain ⟨hwτs, ⟨T_d', hT', hτl, -⟩, -⟩ := Ty.WellFormed.cons_iff.mp hwf
    obtain rfl := hT.unique hT'
    refine Ty.WellFormed.adt_iff.mpr ⟨⟨T_d, hT, by simpa using hαs'.symm, hτl.trans hlenτ⟩, ?_, ?_⟩
    · intro τ' hτ'
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ'
      exact (hcompat j (hlenτ ▸ hj)).wf_fwd hD (hwτs _ (List.getElem_mem (hlenτ ▸ hj)))
    · intro α hα
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα
      cases a <;> simp [LftVar.ofOpt, LftVar.ClosedIn]

private theorem fold_compat (hD : D.WellFormed) {Γ : LftCtx} {γs : List Lifetime} {τ τ' : Ty}
    (hf : Fold D Δ Γ γs τ τ') (hwf : τ.WellFormed D Δ) : Compat D τ τ' := by
  cases hf with
  | @cons T_name T_d n αs' τs τs' υs τf hv0 hv1 hT hn hαs' hlenτ hcompat _ _ hτf hlenυ hsub_k =>
    subst hv0 hv1 hτf
    obtain ⟨hwτs, ⟨T_d', hT', hτl, -⟩, hwυs⟩ := Ty.WellFormed.cons_iff.mp hwf
    obtain rfl := hT.unique hT'
    have hτl' : T_d.typeVars.length = τs'.length := hτl.trans hlenτ
    have hargs' : ∀ τ ∈ τs', τ.WellFormed D Δ := by
      intro τ hτ
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
      exact (hcompat j (hlenτ ▸ hj)).wf_fwd hD (hwτs _ (List.getElem_mem (hlenτ ▸ hj)))
    have hlenF : υs.length = (T_d.ctor n).fields.length := by
      simpa [TypeDecl.length_fieldTypesExists, Constructor.types] using hlenυ
    refine .consAdt rfl rfl hT hαs' hlenτ hτl'.symm hcompat hn rfl hlenF fun k hk => ?_
    have hsc := (hsub_k k hk).wf_compat hD (hwυs _ (List.getElem_mem hk))
    simp only [TypeDecl.fieldTypesExists, Constructor.types, List.getElem_map] at hsc
    exact hsc.trans (Inv.field_substParamsExists_compat hD hT hτl' hargs' (hlenF ▸ hk))

/-- Purely borrow-free existential spine predicate (all constructors are `CellHead` and non-pin). -/
private inductive ExInSpine (P : CAtom → Prop) : Share CAtom BCK BC.Shape → Prop
  | here {xs : List CAtom} {b : BC.Shape} {n : Nat} {σs : List (Share CAtom BCK BC.Shape)} :
      (∃ x ∈ xs, P x) → ExInSpine P (.ex xs (.variant b [(n, σs)]))
  | ex {xs : List CAtom} {b : BC.Shape} {n : Nat} {σs : List (Share CAtom BCK BC.Shape)} :
      ExInSpine P (.variant b [(n, σs)]) → ExInSpine P (.ex xs (.variant b [(n, σs)]))
  | tuple {σs : List (Share CAtom BCK BC.Shape)} {σ : Share CAtom BCK BC.Shape} :
      σ ∈ σs → ExInSpine P σ → ExInSpine P (.tuple σs)
  | variant {b : BC.Shape} {n : Nat} {σs : List (Share CAtom BCK BC.Shape)} {σ : Share CAtom BCK BC.Shape} :
      σ ∈ σs → ExInSpine P σ → ExInSpine P (.variant b [(n, σs)])
  | ptr {b : BC.Shape} {x : Nat} {σ : Share CAtom BCK BC.Shape} :
      ExInSpine P σ → ExInSpine P (.ptr b (.pin x σ))

private theorem ExInSpine.toExInOwn {P : CAtom → Prop} {σ : Share CAtom BCK BC.Shape}
    (h : ExInSpine P σ) : RawI.ExInOwn P σ := by
  induction h with
  | here hx => exact .here hx
  | ex _ ih => exact .ex ih
  | tuple hm _ ih => exact .tuple hm ih
  | variant hm _ ih => exact .variant (List.mem_singleton_self _) hm ih
  | ptr _ ih => exact .ptr (.pin ih)

private theorem ExInSpine.cellHead {P : CAtom → Prop} {σ : Share CAtom BCK BC.Shape}
    (h : ExInSpine P σ) : RawI.CellHead σ := by
  induction h with
  | here _ => exact .ex (.variant _ _ _)
  | ex _ ih => exact .ex ih
  | tuple _ _ _ => exact .tuple _
  | variant _ _ _ => exact .variant _ _ _
  | ptr _ _ => exact .ptr _ _

private theorem whnfN_surface {σ : Share CAtom BCK BC.Shape} (h : ∀ d, σ.Whnf d) :
    (emp : T) ⊢@{T} whnfN (GF := GF) (Loc := PLoc) σ :=
  now_intro fun _ => h _

private theorem satF_exInSpine_tuple {σ : Share CAtom BCK BC.Shape} {υs : List (Share CAtom BCK BC.Shape)}
    {ℓ : PLoc} (hne : ∀ σs, σ ≠ .tuple σs) (hsp : ∃ Q, ExInSpine Q σ) :
    SatF (GF := GF) ((σ, ℓ) : LCode PLoc BCK BC.Shape) (.tuple υs, ℓ) ⊢@{T} False := by
  obtain ⟨Q, hQ⟩ := hsp
  cases hQ with
  | tuple _ _ => exact absurd rfl (hne _)
  | here _ | ex _ =>
    unfold SatF
    iintro ⟨%R, %Zs, %Ds, %hu, -, #Hle⟩
    obtain ⟨ρs, e, -, -⟩ := ResCore.ResLaws.inv_exCon hu
    cases e
    ihave %hc := leF_tuple_whnf (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)
      (σ := .ex _ (.variant _ [(_, ρs)])) (τs := υs) (ℓ := ℓ) $$ [Hle]
    · isplitl []; iexact Hle
      iapply (whnfN_surface fun _ => ⟨.inl (by simp [Share.Surface]), by simp [Share.OwnerGap]⟩); iempintro
    rcases hc with hv | ⟨_, e⟩
    · simp [Share.Void] at hv
    · cases e
  | variant _ _ =>
    unfold SatF
    iintro ⟨%R, %Zs, %Ds, %hu, -, #Hle⟩
    obtain ⟨ρs, e, -, -⟩ := ResCore.ResLaws.inv_con hu
    cases e
    ihave %hc := leF_tuple_whnf (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)
      (σ := .variant _ [(_, ρs)]) (τs := υs) (ℓ := ℓ) $$ [Hle]
    · isplitl []; iexact Hle
      iapply (whnfN_surface fun _ => ⟨.inl (by simp [Share.Surface]), by simp [Share.OwnerGap]⟩); iempintro
    rcases hc with hv | ⟨_, e⟩
    · simp [Share.Void] at hv
    · cases e
  | ptr _ =>
    unfold SatF
    iintro ⟨%R, %Zs, %Ds, %hu, -, #Hle⟩
    obtain ⟨r, rfl⟩ : ∃ r, R = (r, ℓ) := ⟨R.1, Prod.ext rfl hu.1⟩
    cases hu.2 with
    | keep =>
      ihave %hc := leF_tuple_whnf (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)
        (σ := .ptr _ _) (τs := υs) (ℓ := ℓ) $$ [Hle]
      · isplitl []; iexact Hle
        iapply (whnfN_surface fun _ => ⟨.inl (by simp [Share.Surface]), by simp [Share.OwnerGap]⟩); iempintro
      rcases hc with hv | ⟨_, e⟩
      · simp [Share.Void] at hv
      · cases e
    | ptr _ _ =>
      ihave %hc := leF_tuple_whnf (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)
        (σ := .ptr _ _) (τs := υs) (ℓ := ℓ) $$ [Hle]
      · isplitl []; iexact Hle
        iapply (whnfN_surface fun _ => ⟨.inl (by simp [Share.Surface]), by simp [Share.OwnerGap]⟩); iempintro
      rcases hc with hv | ⟨_, e⟩
      · simp [Share.Void] at hv
      · cases e

private theorem satF_exInSpine_variant {σ : Share CAtom BCK BC.Shape} {b : BC.Shape} {n : Nat}
    {υs : List (Share CAtom BCK BC.Shape)} {ℓ : PLoc}
    (hne : ∀ σs, σ ≠ .variant b [(n, σs)]) (hsp : ∃ Q, ExInSpine Q σ) :
    SatF (GF := GF) ((σ, ℓ) : LCode PLoc BCK BC.Shape) (.variant b [(n, υs)], ℓ) ⊢@{T} False := by
  obtain ⟨Q, hQ⟩ := hsp
  cases hQ with
  | @variant b' n' σs _ _ _ =>
    unfold SatF
    iintro ⟨%R, %Zs, %Ds, %hu, -, #Hle⟩
    obtain ⟨ρs, e, -, -⟩ := ResCore.ResLaws.inv_con hu
    cases e
    ihave %hc := leF_variant_whnf (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)
      (σ := .variant b' [(n', ρs)]) (b := b) (alts' := [(n, υs)]) (ℓ := ℓ) $$ [Hle]
    · isplitl []; iexact Hle
      iapply (whnfN_surface fun _ => ⟨.inl (by simp [Share.Surface]), by simp [Share.OwnerGap]⟩); iempintro
    rcases hc with hv | ⟨alts, e⟩
    · simp [Share.Void] at hv
    · cases e
      ihave ⟨%υs₀, %hm, -⟩ := leF_variant_alt (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)
        (b := b) (alts := [(n', ρs)]) (alts' := [(n, υs)]) (n := n') (σs := ρs) (ℓ := ℓ) (ℓ' := ℓ)
        List.mem_cons_self $$ Hle
      rw [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, _⟩ := hm
      exact absurd rfl (hne σs)
  | here _ | ex _ =>
    unfold SatF
    iintro ⟨%R, %Zs, %Ds, %hu, -, #Hle⟩
    obtain ⟨ρs, e, -, -⟩ := ResCore.ResLaws.inv_exCon hu
    cases e
    ihave %hc := leF_variant_whnf (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)
      (σ := .ex _ (.variant _ [(_, ρs)])) (b := b) (alts' := [(n, υs)]) (ℓ := ℓ) $$ [Hle]
    · isplitl []; iexact Hle
      iapply (whnfN_surface fun _ => ⟨.inl (by simp [Share.Surface]), by simp [Share.OwnerGap]⟩); iempintro
    rcases hc with hv | ⟨_, e⟩
    · simp [Share.Void] at hv
    · cases e
  | tuple _ _ =>
    unfold SatF
    iintro ⟨%R, %Zs, %Ds, %hu, -, #Hle⟩
    obtain ⟨ρs, e, -, -⟩ := ResCore.ResLaws.inv_tuple hu
    cases e
    ihave %hc := leF_variant_whnf (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)
      (σ := .tuple ρs) (b := b) (alts' := [(n, υs)]) (ℓ := ℓ) $$ [Hle]
    · isplitl []; iexact Hle
      iapply (whnfN_surface fun _ => ⟨.inl (by simp [Share.Surface]), by simp [Share.OwnerGap]⟩); iempintro
    rcases hc with hv | ⟨_, e⟩
    · simp [Share.Void] at hv
    · cases e
  | ptr _ =>
    unfold SatF
    iintro ⟨%R, %Zs, %Ds, %hu, -, #Hle⟩
    obtain ⟨r, rfl⟩ : ∃ r, R = (r, ℓ) := ⟨R.1, Prod.ext rfl hu.1⟩
    cases hu.2 with
    | keep =>
      ihave %hc := leF_variant_whnf (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)
        (σ := .ptr _ _) (b := b) (alts' := [(n, υs)]) (ℓ := ℓ) $$ [Hle]
      · isplitl []; iexact Hle
        iapply (whnfN_surface fun _ => ⟨.inl (by simp [Share.Surface]), by simp [Share.OwnerGap]⟩); iempintro
      rcases hc with hv | ⟨_, e⟩
      · simp [Share.Void] at hv
      · cases e
    | ptr _ _ =>
      ihave %hc := leF_variant_whnf (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)
        (σ := .ptr _ _) (b := b) (alts' := [(n, υs)]) (ℓ := ℓ) $$ [Hle]
      · isplitl []; iexact Hle
        iapply (whnfN_surface fun _ => ⟨.inl (by simp [Share.Surface]), by simp [Share.OwnerGap]⟩); iempintro
      rcases hc with hv | ⟨_, e⟩
      · simp [Share.Void] at hv
      · cases e

private theorem satF_exInSpine_ptr {σ τ₁ : Share CAtom BCK BC.Shape} {b : BC.Shape} {ℓ : PLoc}
    (hk : Leaf.isRef (K := BCK) b = false)
    (hne : ∀ x σ₀, σ ≠ .ptr b (.pin x σ₀)) (hsp : ∃ Q, ExInSpine Q σ) :
    SatF (GF := GF) ((σ, ℓ) : LCode PLoc BCK BC.Shape) (.ptr b τ₁, ℓ) ⊢@{T} False := by
  obtain ⟨Q, hQ⟩ := hsp
  cases hQ with
  | @ptr b' x σ₀ _ =>
    unfold SatF
    iintro ⟨%R, %Zs, %Ds, %hu, -, #Hle⟩
    obtain ⟨r, rfl⟩ : ∃ r, R = (r, ℓ) := ⟨R.1, Prod.ext rfl hu.1⟩
    cases hu.2 with
    | keep =>
      ihave Hptr := leF_ptr_whnf_box (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)
        (σ := .ptr b' (.pin x σ₀)) (τ := τ₁) (b := b) (ℓ := ℓ) hk $$ [Hle]
      · isplitl []; iexact Hle
        iapply (whnfN_surface fun _ => ⟨.inl (by simp [Share.Surface]), by simp [Share.OwnerGap]⟩); iempintro
      icases Hptr with (%hv | ⟨%_, %e, -⟩)
      · simp [Share.Void] at hv
      · cases e; exact absurd rfl (hne x σ₀)
    | ptr _ _ =>
      ihave Hptr := leF_ptr_whnf_box (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)
        (σ := .ptr b' (.pin x _)) (τ := τ₁) (b := b) (ℓ := ℓ) hk $$ [Hle]
      · isplitl []; iexact Hle
        iapply (whnfN_surface fun _ => ⟨.inl (by simp [Share.Surface]), by simp [Share.OwnerGap]⟩); iempintro
      icases Hptr with (%hv | ⟨%_, %e, -⟩)
      · simp [Share.Void] at hv
      · cases e; exact absurd rfl (hne x σ₀)
  | here _ | ex _ =>
    unfold SatF
    iintro ⟨%R, %Zs, %Ds, %hu, -, #Hle⟩
    obtain ⟨ρs, e, -, -⟩ := ResCore.ResLaws.inv_exCon hu
    cases e
    ihave Hptr := leF_ptr_whnf_box (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)
      (σ := .ex _ (.variant _ [(_, ρs)])) (τ := τ₁) (b := b) (ℓ := ℓ) hk $$ [Hle]
    · isplitl []; iexact Hle
      iapply (whnfN_surface fun _ => ⟨.inl (by simp [Share.Surface]), by simp [Share.OwnerGap]⟩); iempintro
    icases Hptr with (%hv | ⟨%_, %e, -⟩)
    · simp [Share.Void] at hv
    · cases e
  | tuple _ _ =>
    unfold SatF
    iintro ⟨%R, %Zs, %Ds, %hu, -, #Hle⟩
    obtain ⟨ρs, e, -, -⟩ := ResCore.ResLaws.inv_tuple hu
    cases e
    ihave Hptr := leF_ptr_whnf_box (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)
      (σ := .tuple ρs) (τ := τ₁) (b := b) (ℓ := ℓ) hk $$ [Hle]
    · isplitl []; iexact Hle
      iapply (whnfN_surface fun _ => ⟨.inl (by simp [Share.Surface]), by simp [Share.OwnerGap]⟩); iempintro
    icases Hptr with (%hv | ⟨%_, %e, -⟩)
    · simp [Share.Void] at hv
    · cases e
  | variant _ _ =>
    unfold SatF
    iintro ⟨%R, %Zs, %Ds, %hu, -, #Hle⟩
    obtain ⟨ρs, e, -, -⟩ := ResCore.ResLaws.inv_con hu
    cases e
    ihave Hptr := leF_ptr_whnf_box (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)
      (σ := .variant _ [(_, ρs)]) (τ := τ₁) (b := b) (ℓ := ℓ) hk $$ [Hle]
    · isplitl []; iexact Hle
      iapply (whnfN_surface fun _ => ⟨.inl (by simp [Share.Surface]), by simp [Share.OwnerGap]⟩); iempintro
    icases Hptr with (%hv | ⟨%_, %e, -⟩)
    · simp [Share.Void] at hv
    · cases e

/-- Pack `[∗list] a ∈ ats, liftI (ExAtom a.atom)` into `SatF (σ, ℓ) (τ, ℓ) ∗ rawI σ ℓ` along a
    borrow-free box-only `SharePath`, introducing `ExInSpine` for every `a ∈ ats` and preserving
    every pre-existing `ExInSpine` witness of `σ`. -/
private theorem packAtPath_spine [IslandsFin GF CI interpI]
    {p : SharePath} {ats : List CAtom} {b : BC.Shape} {n : Nat}
    {τs_f : List (Share CAtom BCK BC.Shape)} {τ τ' : Share CAtom BCK BC.Shape} {ℓ : PLoc}
    (hno : p.noEx = true) (hbox : RawI.BoxPath p τ)
    (h : Share.ReplaceAt (.variant b [(n, τs_f)]) (.ex ats (.variant b [(n, τs_f)])) p τ τ') :
    ∀ σ : Share CAtom BCK BC.Shape,
      ([∗list] a ∈ ats, Timed.liftI (IslandsExTok.ExAtom a.atom)) ∗
        SatF (GF := GF) ((σ, ℓ) : LCode PLoc BCK BC.Shape) (τ, ℓ) ∗ rawI (GF := GF) σ ℓ ⊢@{T}
      upd (interp := interpI) iprop(∃ C_packed,
        ⌜(∀ a ∈ ats, ExInSpine (fun s => s.atom = a.atom) C_packed) ∧
          (∀ Q, ExInSpine Q σ → ExInSpine Q C_packed)⌝ ∧
        (SatF (GF := GF) ((C_packed, ℓ) : LCode PLoc BCK BC.Shape) (τ', ℓ) ∗ rawI (GF := GF) C_packed ℓ)) := by
  induction h generalizing ℓ with
  | empty =>
    intro σ
    by_cases hm : ∃ σs, σ = .variant b [(n, σs)]
    · obtain ⟨σs, rfl⟩ := hm
      iintro ⟨Hx, #HS, HR⟩
      imod (RawI.rawI_packAtPath (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (p := .empty)
        (ats := ats) (b := b) (n := n) (σs := σs) (ℓ := ℓ) rfl .empty) $$ [Hx HR] with HR'
      · iframe
      imodintro
      iexists .ex ats (.variant b [(n, σs)])
      isplit
      · ipureintro; exact ⟨fun a ha => .here ⟨a, ha, rfl⟩, fun _ hq => .ex hq⟩
      isplitl []
      · iapply (satF_pack_ex (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)
          (ats := ats) (σs := σs) (τs := τs_f) (b := b) (n := n) (ℓ := ℓ))
        iexact HS
      · iexact HR'
    · have hne : ∀ σs, σ ≠ .variant b [(n, σs)] := fun σs e => hm ⟨σs, e⟩
      iintro ⟨Hx, #HS, HR⟩
      by_cases hsp : ∃ Q, ExInSpine Q σ
      · ihave %hf := ((satF_exInSpine_variant hne hsp).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ HS; exact hf.elim
      have hno_sp : ∀ Q, ¬ ExInSpine Q σ := fun Q hq => hsp ⟨Q, hq⟩
      ihave HO : RawI.ownI (GF := GF) (.variant b [(n, τs_f)]) ℓ $$ [HR]
      · unfold RawI.ownI; iexists σ; isplitl []; iexact HS; iexact HR
      imod own_dnfP (GF := GF) (τ := .variant b [(n, τs_f)]) (ℓ := ℓ) $$ HO with ⟨%σ₀, %hp₀, Hs₀, #HD₀, HR₀⟩
      by_cases hv : σ₀.Void
      · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR₀
      have hu0 : σ₀.unpin = σ₀ := ResCore.unpin_of_not_pin hp₀
      have hW : dnfN σ₀ ⊢@{T} whnfN σ₀ := by
        have := dnfN_whnfN_unpin (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := σ₀) (by rwa [hu0])
        rwa [hu0] at this
      ihave #HW := hW $$ HD₀
      ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ₀) (ℓ := ℓ) hp₀ $$ [Hs₀]
      · isplitl [Hs₀]; iexact Hs₀; isplitl []; iexact HD₀; iexact HW
      ihave %hd := deaths_dnf (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := σ₀) (Ds := Ds) $$ [HDs]
      · isplitl []; iexact HDs; iexact HD₀
      obtain ⟨d, hD', hn'⟩ := hd
      ihave %hc := leF_variant_whnf (GF := GF) (σ := r) (b := b) (alts' := [(n, τs_f)]) (ℓ := ℓ) $$ [Hle Hr]
      · isplitl [] <;> iassumption
      rcases hc with hv' | ⟨alts, e⟩
      · exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode PLoc BCK BC.Shape)) hD' hp₀ hn' hu hv') hv
      obtain ⟨alts', rfl⟩ := ResCore.ResLaws.variant_dnf (R := ((r, ℓ) : LCode PLoc BCK BC.Shape)) hD' hp₀ hn' hu e
      subst e
      rcases alts' with _ | ⟨⟨n', σs⟩, _ | ⟨_, _⟩⟩
      · iexfalso; rw [rawI, rawAltsI]; iexact HR₀
      · obtain ⟨ρs, e₁, -, -⟩ := ResCore.ResLaws.inv_con hu
        cases e₁
        ihave ⟨%υs, %hmem, -⟩ := leF_variant_alt (GF := GF) (b := b) (alts := [(n', ρs)]) (alts' := [(n, τs_f)])
          (n := n') (σs := ρs) (ℓ := ℓ) (ℓ' := ℓ) List.mem_cons_self $$ Hle
        rw [List.mem_singleton, Prod.mk.injEq] at hmem
        obtain ⟨rfl, eυ⟩ := hmem
        subst υs
        imod (RawI.rawI_packAtPath (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (p := .empty)
          (ats := ats) (b := b) (n := n') (σs := σs) (ℓ := ℓ) rfl .empty) $$ [Hx HR₀] with HR'
        · iframe
        imodintro
        iexists .ex ats (.variant b [(n', σs)])
        isplit
        · ipureintro; exact ⟨fun a ha => .here ⟨a, ha, rfl⟩, fun Q hq => (hno_sp Q hq).elim⟩
        isplitl [HE]
        · iapply (satF_pack_ex (GF := GF) (ats := ats) (σs := σs) (τs := τs_f) (b := b) (n := n') (ℓ := ℓ))
          unfold SatF
          iexists ((.variant b [(n', ρs)], ℓ) : LCode PLoc BCK BC.Shape), Zs, Ds
          isplit; ipureintro; exact hu
          isplitl [HE]; iexact HE; iexact Hle
        · iexact HR'
      · iexfalso; rw [rawI, rawAltsI]; iexact HR₀
  | @pin p' x σ₁ τ₁ _ ih =>
    intro σ
    have hno' : p'.noEx = true := by simpa [SharePath.noEx] using hno
    iintro ⟨Hx, #HS, HR⟩
    ihave #HS' : SatF (GF := GF) ((σ, ℓ) : LCode PLoc BCK BC.Shape) (σ₁, ℓ) $$ []
    · iapply (satF_mono (GF := GF) (c := (σ, ℓ)) (p := (.pin x σ₁, ℓ)) (q := (σ₁, ℓ)))
      isplitl []; iexact HS
      iapply (leF_pin_l (GF := GF) (x := x) (σ₁ := σ₁) (τ₁ := σ₁) (ℓ := ℓ))
      iapply (leF_refl (GF := GF) (c := (σ₁, ℓ))); iempintro
    imod ih hno' hbox σ $$ [Hx HR] with ⟨%C', %hEx, HS'', HR'⟩
    · isplitl [Hx]; iexact Hx; isplitl []; iexact HS'; iexact HR
    imodintro
    iexists C'
    isplit; ipureintro; exact hEx
    isplitl [HS'']
    · iapply (satF_mono (GF := GF) (c := (C', ℓ)) (p := (τ₁, ℓ)) (q := (.pin x τ₁, ℓ)))
      isplitl [HS'']; iexact HS''
      iapply (leS_leF (GF := GF) (σ := τ₁) (τ := .pin x τ₁) (ℓ := ℓ))
      iapply (leS_pin (GF := GF) (Loc := PLoc) (x := x) (σ := τ₁)); iempintro
    · iexact HR'
  | @ptr p' b' σ₁ τ₁ h' ih =>
    intro σ
    have hno' : p'.noEx = true := by simpa [SharePath.noEx] using hno
    obtain ⟨hk, hpin, hbox'⟩ := hbox
    have hpin' : τ₁.pinOf = Option.none := by
      cases p' with
      | empty => cases h'; rfl
      | _ => exact (h'.pinOf_eq (by simp)).symm.trans hpin
    have hstep_ptr : ∀ (x : Nat) (σ₀ : Share CAtom BCK BC.Shape),
        ([∗list] a ∈ ats, Timed.liftI (IslandsExTok.ExAtom a.atom)) ∗
          SatF (GF := GF) ((.ptr b' (.pin x σ₀), ℓ) : LCode PLoc BCK BC.Shape) (.ptr b' σ₁, ℓ) ∗
          rawI (GF := GF) (.ptr b' (.pin x σ₀)) ℓ ⊢@{T}
        upd (interp := interpI) iprop(∃ C_packed,
          ⌜(∀ a ∈ ats, ExInSpine (fun s => s.atom = a.atom) C_packed) ∧
            (∀ Q, ExInSpine Q (.ptr b' (.pin x σ₀)) → ExInSpine Q C_packed)⌝ ∧
          (SatF (GF := GF) ((C_packed, ℓ) : LCode PLoc BCK BC.Shape) (.ptr b' τ₁, ℓ) ∗
            rawI (GF := GF) C_packed ℓ)) := by
      intro x σ₀
      iintro ⟨Hx, #HS, HR⟩
      rw [rawI_ptr]
      icases HR with ⟨%ℓ', Hp, Htk, %⟨hXpin, _⟩, HR⟩
      rw [rawI]
      icases HR with ⟨%haddr, HR⟩
      have hS0 : SatF (GF := GF) ((.ptr b' (.pin x σ₀), ℓ) : LCode PLoc BCK BC.Shape) (.ptr b' σ₁, ℓ) ⊢@{T}
          ⌜(Share.pin x σ₀).layout = σ₁.layout⌝ ∧
            SatF (GF := GF) ((σ₀, ℓ') : LCode PLoc BCK BC.Shape) (σ₁, ℓ') := by
        iintro HSat
        ihave ⟨%r, %Zs, %Ds, %hu, #HE, #Hle⟩ := satF_openAt (GF := GF) (σ := .ptr b' (.pin x σ₀)) (ℓ := ℓ)
          (p := ((.ptr b' σ₁, ℓ) : LCode PLoc BCK BC.Shape)) $$ HSat
        obtain ⟨ρ₁, rfl, hpt⟩ := ResCore.ResF.inv_ptrAt haddr hu.2
        have hlayX : (Share.pin x σ₀).layout = (Share.pin x ρ₁).layout := (ResCore.ResLaws.ptr_pointee hu).1
        ihave Hptr := leF_ptr_whnf_box (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)
          (σ := .ptr b' (.pin x ρ₁)) (τ := σ₁) (b := b') (ℓ := ℓ) hk $$ [Hle]
        · isplitl []; iexact Hle
          iapply (whnfN_surface fun _ => ⟨.inl (by simp [Share.Surface]), by simp [Share.OwnerGap]⟩); iempintro
        icases Hptr with (HV | ⟨%r', %e, Hle'⟩)
        · iexfalso; icases HV with %hv; simp [Share.Void] at hv
        cases e
        ihave #Hle' := Hle' $$ %ℓ'
        ihave %hl := leF_layout (GF := GF) (r := (.pin x ρ₁, ℓ')) (q := (σ₁, ℓ')) $$ Hle'
        isplit
        · ipureintro; exact hlayX.trans hl
        unfold SatF
        iexists (ρ₁, ℓ'), Zs, Ds
        isplit; ipureintro; exact ⟨rfl, hpt⟩
        isplitl []; iexact HE
        iapply (leF_trans (GF := GF) (c := (ρ₁, ℓ')) (c' := (.pin x ρ₁, ℓ')) (c'' := (σ₁, ℓ')))
        isplitl []
        · iapply (leS_leF (GF := GF) (σ := ρ₁) (τ := .pin x ρ₁) (ℓ := ℓ'))
          iapply (leS_pin (GF := GF) (Loc := PLoc) (x := x) (σ := ρ₁)); iempintro
        · iexact Hle'
      ihave ⟨%hlayX, #HS₀⟩ := hS0 $$ HS
      imod ih hno' hbox' σ₀ $$ [Hx HR] with ⟨%C', %⟨hEx1, hEx2⟩, HS', HR'⟩
      · isplitl [Hx]; iexact Hx; isplitl []; iexact HS₀; iexact HR
      ihave ⟨%hlayC, HS'⟩ := satF_layout (GF := GF) (σ := C') (τ := τ₁) (ℓ := ℓ') (ℓ' := ℓ') $$ HS'
      have hlayEq : C'.layout = (Share.pin x σ₀).layout :=
        hlayC.trans ((h'.layout_eq rfl).symm.trans hlayX.symm)
      imodintro
      iexists .ptr b' (.pin (Mem.addr GF ℓ') C')
      isplit
      · ipureintro
        refine ⟨fun a ha => .ptr (hEx1 a ha), fun Q hq => ?_⟩
        cases hq with | ptr hq' => exact .ptr (hEx2 Q hq')
      isplitl [HS']
      · iapply (satF_ptr (GF := GF) (σ := C') (υ := τ₁) (b := b') (ℓ := ℓ) (ℓ' := ℓ') (fun _ => .inl hpin'))
        iexact HS'
      · iapply (rawI_ptr_pin (GF := GF) (σ := C') (b := b') (ℓ := ℓ) (ℓ' := ℓ') hlayEq
          (fun h => by rw [hk] at h; cases h))
        iframe Hp Htk HR'
    by_cases hm : ∃ x σ₀, σ = .ptr b' (.pin x σ₀)
    · obtain ⟨x, σ₀, rfl⟩ := hm; exact hstep_ptr x σ₀
    · have hne : ∀ x σ₀, σ ≠ .ptr b' (.pin x σ₀) := fun x σ₀ e => hm ⟨x, σ₀, e⟩
      iintro ⟨Hx, #HS, HR⟩
      by_cases hsp : ∃ Q, ExInSpine Q σ
      · ihave %hf := ((satF_exInSpine_ptr hk hne hsp).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ HS; exact hf.elim
      have hno_sp : ∀ Q, ¬ ExInSpine Q σ := fun Q hq => hsp ⟨Q, hq⟩
      ihave HO : RawI.ownI (GF := GF) (.ptr b' σ₁) ℓ $$ [HR]
      · unfold RawI.ownI; iexists σ; isplitl []; iexact HS; iexact HR
      imod own_dnfP (GF := GF) (τ := .ptr b' σ₁) (ℓ := ℓ) $$ HO with ⟨%σ₀, %hp₀, Hs₀, #HD₀, HR₀⟩
      by_cases hv : σ₀.Void
      · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR₀
      have hu0 : σ₀.unpin = σ₀ := ResCore.unpin_of_not_pin hp₀
      have hW : dnfN σ₀ ⊢@{T} whnfN σ₀ := by
        have := dnfN_whnfN_unpin (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := σ₀) (by rwa [hu0])
        rwa [hu0] at this
      ihave #HW := hW $$ HD₀
      ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ₀) (ℓ := ℓ) hp₀ $$ [Hs₀]
      · isplitl [Hs₀]; iexact Hs₀; isplitl []; iexact HD₀; iexact HW
      ihave %hd := deaths_dnf (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := σ₀) (Ds := Ds) $$ [HDs]
      · isplitl []; iexact HDs; iexact HD₀
      obtain ⟨d, hD', hn'⟩ := hd
      ihave Hptr := leF_ptr_whnf_box (GF := GF) (σ := r) (τ := σ₁) (b := b') (ℓ := ℓ) hk $$ [Hle Hr]
      · isplitl [] <;> iassumption
      icases Hptr with (HV | ⟨%r', %e, Hle_unused⟩)
      · iexfalso; icases HV with %hv'
        exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode PLoc BCK BC.Shape)) hD' hp₀ hn' hu hv') hv
      ihave #_ := Hle_unused $$ %ℓ
      obtain ⟨X, rfl⟩ := ResCore.ResLaws.ptr_dnf (R := ((r, ℓ) : LCode PLoc BCK BC.Shape)) hD' hp₀ hn' hu e
      subst e
      have hpinX : rawI (GF := GF) (.ptr b' X) ℓ ⊢@{T} ∃ x X₀, ⌜X = .pin x X₀⌝ ∧ rawI (GF := GF) (.ptr b' (.pin x X₀)) ℓ := by
        rw [rawI_ptr]
        iintro ⟨%ℓ', Hp, Htk, %⟨hXpin, hXref⟩, HR'⟩
        obtain ⟨X₀, rfl⟩ := pinOf_some hXpin
        iexists Mem.addr GF ℓ', X₀
        isplit; ipureintro; rfl
        rw [rawI_ptr]; iexists ℓ'; iframe Hp Htk; isplit; ipureintro; exact ⟨rfl, hXref⟩; iexact HR'
      icases hpinX $$ HR₀ with ⟨%x, %X₀, %eX, HR₀⟩
      subst eX
      ihave HS₀ : SatF (GF := GF) ((.ptr b' (.pin x X₀), ℓ) : LCode PLoc BCK BC.Shape) (.ptr b' σ₁, ℓ) $$ [HE]
      · unfold SatF; iexists ((.ptr b' r', ℓ) : LCode PLoc BCK BC.Shape), Zs, Ds
        isplit; ipureintro; exact hu
        isplitl [HE]; iexact HE; iexact Hle
      imod hstep_ptr x X₀ $$ [Hx HS₀ HR₀] with ⟨%C_packed, %⟨hEx1, _⟩, HS', HR'⟩
      · isplitl [Hx]; iexact Hx; isplitl [HS₀]; iexact HS₀; iexact HR₀
      imodintro
      iexists C_packed
      isplit; ipureintro; exact ⟨hEx1, fun Q hq => (hno_sp Q hq).elim⟩
      isplitl [HS']; iexact HS'; iexact HR'
  | @tup p' i υs υs' σ₁ τ₁ hlen hi hσ hτ hother _ ih =>
    intro σ
    have hno' : p'.noEx = true := by simpa [SharePath.noEx] using hno
    have eσ : υs[i] = σ₁ := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hσ)
    have eτ : υs' = υs.set i τ₁ := by
      refine List.ext_getElem (by simp [hlen]) fun j h₁ h₂ => ?_
      have hj : j < υs.length := by simpa using h₂
      by_cases hj' : j = i
      · subst hj'; rw [List.getElem_set_self]
        exact Option.some.inj ((List.getElem?_eq_getElem h₁).symm.trans hτ)
      · rw [List.getElem_set_ne (Ne.symm hj')]
        have he := hother j hj'
        rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem h₁] at he
        exact (Option.some.inj he).symm
    subst eτ
    have hbox' : RawI.BoxPath p' σ₁ := eσ ▸ hbox hi
    have hstep_tup : ∀ (σs : List (Share CAtom BCK BC.Shape)),
        ([∗list] a ∈ ats, Timed.liftI (IslandsExTok.ExAtom a.atom)) ∗
          SatF (GF := GF) ((.tuple σs, ℓ) : LCode PLoc BCK BC.Shape) (.tuple υs, ℓ) ∗
          rawI (GF := GF) (.tuple σs) ℓ ⊢@{T}
        upd (interp := interpI) iprop(∃ C_packed,
          ⌜(∀ a ∈ ats, ExInSpine (fun s => s.atom = a.atom) C_packed) ∧
            (∀ Q, ExInSpine Q (.tuple σs) → ExInSpine Q C_packed)⌝ ∧
          (SatF (GF := GF) ((C_packed, ℓ) : LCode PLoc BCK BC.Shape) (.tuple (υs.set i τ₁), ℓ) ∗
            rawI (GF := GF) C_packed ℓ)) := by
      intro σs
      iintro ⟨Hx, #HS, HR⟩
      ihave ⟨%R, %Zs, %Ds, %hu, #HE, #Hle⟩ := satF_openAt (GF := GF) (σ := .tuple σs) (ℓ := ℓ)
        (p := ((.tuple υs, ℓ) : LCode PLoc BCK BC.Shape)) $$ HS
      obtain ⟨ρs, e', hlenρ, -⟩ := ResCore.ResLaws.inv_tuple hu
      cases e'
      ihave %hlenυ := leF_tuple_len (GF := GF) (σs := ρs) (τs := υs) (ℓ := ℓ) $$ Hle
      have hiσ : i < σs.length := by omega
      rw [rawI_tuple]
      icases HR with ⟨Hn, HR⟩
      have hs := rawsI_set (GF := GF) (f := Mem.field GF ℓ) (k := 0) hiσ
      simp only [Nat.zero_add] at hs
      ihave ⟨H1, Hback⟩ := hs $$ HR
      ihave HS₁ : SatF (GF := GF) ((σs[i], Mem.field GF ℓ i) : LCode PLoc BCK BC.Shape)
          (σ₁, Mem.field GF ℓ i) $$ []
      · rw [← eσ]
        iapply (satF_tuple_get (GF := GF) (σs := σs) (ρs := ρs) (τs := υs) (ℓ := ℓ) hiσ hi hu)
        isplitl []; iexact HE; iexact Hle
      imod ih hno' hbox' σs[i] $$ [Hx HS₁ H1] with ⟨%C', %⟨hEx1, hEx2⟩, HS', HR'⟩
      · iframe
      imodintro
      iexists .tuple (σs.set i C')
      isplit
      · ipureintro
        have hi' : i < (σs.set i C').length := by simpa using hiσ
        have hmemC : C' ∈ σs.set i C' := by
          have hm := List.getElem_mem hi'; rwa [List.getElem_set_self hi'] at hm
        refine ⟨fun a ha => .tuple hmemC (hEx1 a ha), fun Q hq => ?_⟩
        cases hq with
        | tuple hmem hq' =>
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hmem
          by_cases hji : j = i
          · subst hji; exact .tuple hmemC (hEx2 Q hq')
          · have hmemj : σs[j] ∈ σs.set i C' := by
              have hm := List.getElem_mem (l := σs.set i C') (n := j) (by simpa using hj)
              rwa [List.getElem_set_ne (Ne.symm hji)] at hm
            exact .tuple hmemj hq'
      isplitl [HS']
      · iapply (satF_tuple_setU (GF := GF) (σs := σs) (ρs := ρs) (τs := υs) (σ' := C') (υ := τ₁) (ℓ := ℓ) (i := i) hu)
        isplitl []; iexact HE
        isplitl []; iexact Hle
        iexact HS'
      · rw [rawI_tuple, List.length_set]
        isplitl [Hn]; iexact Hn
        iapply Hback; iexact HR'
    by_cases hm : ∃ σs, σ = .tuple σs
    · obtain ⟨σs, rfl⟩ := hm; exact hstep_tup σs
    · have hne : ∀ σs, σ ≠ .tuple σs := fun σs e => hm ⟨σs, e⟩
      iintro ⟨Hx, #HS, HR⟩
      by_cases hsp : ∃ Q, ExInSpine Q σ
      · ihave %hf := ((satF_exInSpine_tuple hne hsp).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ HS; exact hf.elim
      have hno_sp : ∀ Q, ¬ ExInSpine Q σ := fun Q hq => hsp ⟨Q, hq⟩
      ihave HO : RawI.ownI (GF := GF) (.tuple υs) ℓ $$ [HR]
      · unfold RawI.ownI; iexists σ; isplitl []; iexact HS; iexact HR
      imod own_dnfP (GF := GF) (τ := .tuple υs) (ℓ := ℓ) $$ HO with ⟨%σ₀, %hp₀, Hs₀, #HD₀, HR₀⟩
      by_cases hv : σ₀.Void
      · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR₀
      have hu0 : σ₀.unpin = σ₀ := ResCore.unpin_of_not_pin hp₀
      have hW : dnfN σ₀ ⊢@{T} whnfN σ₀ := by
        have := dnfN_whnfN_unpin (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := σ₀) (by rwa [hu0])
        rwa [hu0] at this
      ihave #HW := hW $$ HD₀
      ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ₀) (ℓ := ℓ) hp₀ $$ [Hs₀]
      · isplitl [Hs₀]; iexact Hs₀; isplitl []; iexact HD₀; iexact HW
      ihave %hd := deaths_dnf (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := σ₀) (Ds := Ds) $$ [HDs]
      · isplitl []; iexact HDs; iexact HD₀
      obtain ⟨d, hD', hn'⟩ := hd
      ihave %hc := leF_tuple_whnf (GF := GF) (σ := r) (τs := υs) (ℓ := ℓ) $$ [Hle Hr]
      · isplitl [] <;> iassumption
      rcases hc with hv' | ⟨ρs, e⟩
      · exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode PLoc BCK BC.Shape)) hD' hp₀ hn' hu hv') hv
      obtain ⟨σs, rfl⟩ := ResCore.ResLaws.tuple_dnf (R := ((r, ℓ) : LCode PLoc BCK BC.Shape)) hD' hp₀ hn' hu e
      subst e
      ihave HS₀ : SatF (GF := GF) ((.tuple σs, ℓ) : LCode PLoc BCK BC.Shape) (.tuple υs, ℓ) $$ [HE]
      · unfold SatF; iexists ((.tuple ρs, ℓ) : LCode PLoc BCK BC.Shape), Zs, Ds
        isplit; ipureintro; exact hu
        isplitl [HE]; iexact HE; iexact Hle
      imod hstep_tup σs $$ [Hx HS₀ HR₀] with ⟨%C_packed, %⟨hEx1, _⟩, HS', HR'⟩
      · iframe
      imodintro
      iexists C_packed
      isplit; ipureintro; exact ⟨hEx1, fun Q hq => (hno_sp Q hq).elim⟩
      iframe
  | @con p' b' n' f υs υs' σ₁ τ₁ hlen hf hσ hτ hother _ ih =>
    intro σ
    have hno' : p'.noEx = true := by simpa [SharePath.noEx] using hno
    have eσ : υs[f] = σ₁ := Option.some.inj ((List.getElem?_eq_getElem hf).symm.trans hσ)
    have eτ : υs' = υs.set f τ₁ := by
      refine List.ext_getElem (by simp [hlen]) fun j h₁ h₂ => ?_
      have hj : j < υs.length := by simpa using h₂
      by_cases hj' : j = f
      · subst hj'; rw [List.getElem_set_self]
        exact Option.some.inj ((List.getElem?_eq_getElem h₁).symm.trans hτ)
      · rw [List.getElem_set_ne (Ne.symm hj')]
        have he := hother j hj'
        rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem h₁] at he
        exact (Option.some.inj he).symm
    subst eτ
    have hbox' : RawI.BoxPath p' σ₁ := eσ ▸ hbox hf
    have hstep_con : ∀ (σs : List (Share CAtom BCK BC.Shape)),
        ([∗list] a ∈ ats, Timed.liftI (IslandsExTok.ExAtom a.atom)) ∗
          SatF (GF := GF) ((.variant b' [(n', σs)], ℓ) : LCode PLoc BCK BC.Shape) (.variant b' [(n', υs)], ℓ) ∗
          rawI (GF := GF) (.variant b' [(n', σs)]) ℓ ⊢@{T}
        upd (interp := interpI) iprop(∃ C_packed,
          ⌜(∀ a ∈ ats, ExInSpine (fun s => s.atom = a.atom) C_packed) ∧
            (∀ Q, ExInSpine Q (.variant b' [(n', σs)]) → ExInSpine Q C_packed)⌝ ∧
          (SatF (GF := GF) ((C_packed, ℓ) : LCode PLoc BCK BC.Shape) (.variant b' [(n', υs.set f τ₁)], ℓ) ∗
            rawI (GF := GF) C_packed ℓ)) := by
      intro σs
      iintro ⟨Hx, #HS, HR⟩
      ihave ⟨%R, %Zs, %Ds, %hu, #HE, #Hle⟩ := satF_openAt (GF := GF) (σ := .variant b' [(n', σs)]) (ℓ := ℓ)
        (p := ((.variant b' [(n', υs)], ℓ) : LCode PLoc BCK BC.Shape)) $$ HS
      obtain ⟨ρs, e', hlenρ, hfs⟩ := ResCore.ResLaws.inv_con hu
      cases e'
      ihave ⟨%υs₀, %hmem, #Htup⟩ := leF_variant_alt (GF := GF) (b := b') (alts := [(n', ρs)]) (alts' := [(n', υs)])
        (n := n') (σs := ρs) (ℓ := ℓ) (ℓ' := ℓ) List.mem_cons_self $$ Hle
      rw [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨-, eυ⟩ := hmem
      subst υs₀
      ihave %hlenυ := leF_tuple_len (GF := GF) (σs := ρs) (τs := υs) (ℓ := ℓ) $$ Htup
      have hfσ : f < σs.length := by omega
      have hfρ : f < ρs.length := by omega
      rw [rawI, rawAltsI]
      icases HR with ⟨Hn, HR⟩
      have hs := rawsI_set (GF := GF) (f := Mem.cfield GF ℓ n') (k := 0) hfσ
      simp only [Nat.zero_add] at hs
      ihave ⟨H1, Hback⟩ := hs $$ HR
      ihave HS₁ : SatF (GF := GF) ((σs[f], Mem.cfield GF ℓ n' f) : LCode PLoc BCK BC.Shape)
          (σ₁, Mem.cfield GF ℓ n' f) $$ []
      · unfold SatF
        iexists (ρs[f]'hfρ, Mem.cfield GF ℓ n' f), Zs, Ds
        isplit; ipureintro; exact hfs f hfσ hfρ
        isplitl []; iexact HE
        rw [← eσ]
        iapply (RawI.leF_tuple_get (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σs := ρs) (τs := υs) (i := f) (ℓ := ℓ) (ℓ' := Mem.cfield GF ℓ n' f) hfρ hf)
        iexact Htup
      imod ih hno' hbox' σs[f] $$ [Hx HS₁ H1] with ⟨%C', %⟨hEx1, hEx2⟩, HS', HR'⟩
      · iframe
      ihave ⟨%R', %Zs', %Ds', %hu', HE', #HF'⟩ := satF_openAt (GF := GF) (σ := C') (ℓ := Mem.cfield GF ℓ n' f)
        (p := ((τ₁, Mem.cfield GF ℓ n' f) : LCode PLoc BCK BC.Shape)) $$ HS'
      imodintro
      iexists .variant b' [(n', σs.set f C')]
      isplit
      · ipureintro
        have hf' : f < (σs.set f C').length := by simpa using hfσ
        have hmemC : C' ∈ σs.set f C' := by
          have hm := List.getElem_mem hf'; rwa [List.getElem_set_self hf'] at hm
        refine ⟨fun a ha => .variant hmemC (hEx1 a ha), fun Q hq => ?_⟩
        cases hq with
        | variant hmem hq' =>
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hmem
          by_cases hjf : j = f
          · subst hjf; exact .variant hmemC (hEx2 Q hq')
          · have hmemj : σs[j] ∈ σs.set f C' := by
              have hm := List.getElem_mem (l := σs.set f C') (n := j) (by simpa using hj)
              rwa [List.getElem_set_ne (Ne.symm hjf)] at hm
            exact .variant hmemj hq'
      isplitl [HE']
      · unfold SatF
        iexists ((.variant b' [(n', ρs.set f R')], ℓ) : LCode PLoc BCK BC.Shape), Zs ++ Zs', Ds ++ Ds'
        isplit
        · ipureintro
          refine ResCore.ResLaws.con_con (by simpa using hlenρ) fun j h₁ h₂ => ?_
          by_cases ej : f = j
          · subst ej
            simpa using ResCore.ResLaws.mono finOf_right (fun _ ha => List.mem_append_right _ ha) hu'
          · simpa [List.getElem_set, ej] using ResCore.ResLaws.mono finOf_left (fun _ ha => List.mem_append_left _ ha)
              (hfs j (by simpa using h₁) (by simpa using h₂))
        isplitl [HE']
        · iapply (RawI.evLog_app (GF := GF) (Zs₁ := Zs) (Zs₂ := Zs') (Ds₁ := Ds) (Ds₂ := Ds'))
          isplitl []; iexact HE; iexact HE'
        · iapply (leF_con_variant (GF := GF) (b := b') (alts' := [(n', υs.set f τ₁)]) (n := n')
            (σs := ρs.set f R') (τs := υs.set f τ₁) (ℓ := ℓ) (ℓ' := ℓ) (List.mem_singleton_self _))
          iapply (leF_trans (GF := GF) (c' := ((.tuple (ρs.set f τ₁), ℓ) : LCode PLoc BCK BC.Shape)))
          isplitl []
          · iapply (leF_tuple_set (GF := GF) (σs := ρs) (i := f) (ℓ := ℓ) (ℓ' := Mem.cfield GF ℓ n' f)); iexact HF'
          · iapply (leF_tuple_set₂ (GF := GF) (σs := ρs) (τs := υs) (i := f) (ℓ := ℓ)); iexact Htup
      · rw [rawI, rawAltsI, List.length_set]
        isplitl [Hn]; iexact Hn
        iapply Hback; iexact HR'
    by_cases hm : ∃ σs, σ = .variant b' [(n', σs)]
    · obtain ⟨σs, rfl⟩ := hm; exact hstep_con σs
    · have hne : ∀ σs, σ ≠ .variant b' [(n', σs)] := fun σs e => hm ⟨σs, e⟩
      iintro ⟨Hx, #HS, HR⟩
      by_cases hsp : ∃ Q, ExInSpine Q σ
      · ihave %hf := ((satF_exInSpine_variant hne hsp).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ HS; exact hf.elim
      have hno_sp : ∀ Q, ¬ ExInSpine Q σ := fun Q hq => hsp ⟨Q, hq⟩
      ihave HO : RawI.ownI (GF := GF) (.variant b' [(n', υs)]) ℓ $$ [HR]
      · unfold RawI.ownI; iexists σ; isplitl []; iexact HS; iexact HR
      imod own_dnfP (GF := GF) (τ := .variant b' [(n', υs)]) (ℓ := ℓ) $$ HO with ⟨%σ₀, %hp₀, Hs₀, #HD₀, HR₀⟩
      by_cases hv : σ₀.Void
      · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR₀
      have hu0 : σ₀.unpin = σ₀ := ResCore.unpin_of_not_pin hp₀
      have hW : dnfN σ₀ ⊢@{T} whnfN σ₀ := by
        have := dnfN_whnfN_unpin (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := σ₀) (by rwa [hu0])
        rwa [hu0] at this
      ihave #HW := hW $$ HD₀
      ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ₀) (ℓ := ℓ) hp₀ $$ [Hs₀]
      · isplitl [Hs₀]; iexact Hs₀; isplitl []; iexact HD₀; iexact HW
      ihave %hd := deaths_dnf (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := σ₀) (Ds := Ds) $$ [HDs]
      · isplitl []; iexact HDs; iexact HD₀
      obtain ⟨d, hD', hn'⟩ := hd
      ihave %hc := leF_variant_whnf (GF := GF) (σ := r) (b := b') (alts' := [(n', υs)]) (ℓ := ℓ) $$ [Hle Hr]
      · isplitl [] <;> iassumption
      rcases hc with hv' | ⟨alts, e⟩
      · exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode PLoc BCK BC.Shape)) hD' hp₀ hn' hu hv') hv
      obtain ⟨alts', rfl⟩ := ResCore.ResLaws.variant_dnf (R := ((r, ℓ) : LCode PLoc BCK BC.Shape)) hD' hp₀ hn' hu e
      subst e
      rcases alts' with _ | ⟨⟨m', σs⟩, _ | ⟨_, _⟩⟩
      · iexfalso; rw [rawI, rawAltsI]; iexact HR₀
      · obtain ⟨ρs, e', -, -⟩ := ResCore.ResLaws.inv_con hu
        cases e'
        ihave ⟨%υs₀, %hmem, -⟩ := leF_variant_alt (GF := GF) (b := b') (alts := [(m', ρs)]) (alts' := [(n', υs)])
          (n := m') (σs := ρs) (ℓ := ℓ) (ℓ' := ℓ) List.mem_cons_self $$ Hle
        rw [List.mem_singleton, Prod.mk.injEq] at hmem
        obtain ⟨rfl, eυ⟩ := hmem
        subst υs₀
        ihave HS₀ : SatF (GF := GF) ((.variant b' [(m', σs)], ℓ) : LCode PLoc BCK BC.Shape)
            (.variant b' [(m', υs)], ℓ) $$ [HE]
        · unfold SatF; iexists ((.variant b' [(m', ρs)], ℓ) : LCode PLoc BCK BC.Shape), Zs, Ds
          isplit; ipureintro; exact hu
          isplitl [HE]; iexact HE; iexact Hle
        imod hstep_con σs $$ [Hx HS₀ HR₀] with ⟨%C_packed, %⟨hEx1, _⟩, HS', HR'⟩
        · iframe
        imodintro
        iexists C_packed
        isplit; ipureintro; exact ⟨hEx1, fun Q hq => (hno_sp Q hq).elim⟩
        iframe
      · iexfalso; rw [rawI, rawAltsI]; iexact HR₀
  | ex _ _ => simp [SharePath.noEx] at hno

/-- Relaxation between a sequentially-packed share `S_k` and `shareIn ι τs[k]` along borrow-free paths:
    inner folded ADTs appear in `S_k` as `.ex ats (.variant ...)` or `.variant ...` while the enclosing
    box/tuple/cons spine matches `shareIn ι τs[k]`. -/
private inductive ExRelax : Share CAtom BCK BC.Shape → Share CAtom BCK BC.Shape → Prop
  | refl (σ : Share CAtom BCK BC.Shape) : ExRelax σ σ
  | box {b : BC.Shape} {σ τ : Share CAtom BCK BC.Shape} :
      ExRelax σ τ → ExRelax (.ptr b σ) (.ptr b τ)
  | tuple {σs τs : List (Share CAtom BCK BC.Shape)} :
      List.Forall₂ ExRelax σs τs → ExRelax (.tuple σs) (.tuple τs)
  | variant {b : BC.Shape} {n : Nat} {σs τs : List (Share CAtom BCK BC.Shape)} :
      List.Forall₂ ExRelax σs τs → ExRelax (.variant b [(n, σs)]) (.variant b [(n, τs)])
  | pack {ats : List CAtom} {b T_b : BC.Shape} {n : Nat} {σs : List (Share CAtom BCK BC.Shape)}
      {kc : BCK} {as' : List CAtom} {ts : List (Share CAtom BCK BC.Shape)} :
      (Share.variant b [(n, σs)]).layout = (Share.nom T_b kc as' ts).layout →
      ExRelax (.ex ats (.variant b [(n, σs)])) (.nom T_b kc as' ts)
  | pack0 {b T_b : BC.Shape} {n : Nat} {σs : List (Share CAtom BCK BC.Shape)}
      {kc : BCK} {as' : List CAtom} {ts : List (Share CAtom BCK BC.Shape)} :
      (Share.variant b [(n, σs)]).layout = (Share.nom T_b kc as' ts).layout →
      ExRelax (.variant b [(n, σs)]) (.nom T_b kc as' ts)

private theorem ExRelax.pinOf_eq {σ τ : Share CAtom BCK BC.Shape} (h : ExRelax σ τ) :
    σ.pinOf = τ.pinOf := by
  cases h <;> rfl

mutual
private theorem ExRelax.layout_eq : ∀ {σ τ : Share CAtom BCK BC.Shape}, ExRelax σ τ → σ.layout = τ.layout
  | _, _, .refl _ => rfl
  | _, _, .box h => by simp [Share.layout, h.layout_eq]
  | _, _, .tuple hfa => by simp only [Share.layout_tuple, Layout.tuple.injEq]; exact exRelax_list_layout hfa
  | _, _, .variant _ => rfl
  | _, _, .pack hl => by simpa [Share.layout] using hl
  | _, _, .pack0 hl => hl
termination_by σ => 2 * σ.size
decreasing_by
  all_goals simp only [Share.size]; omega

private theorem exRelax_list_layout :
    ∀ {σs τs : List (Share CAtom BCK BC.Shape)}, List.Forall₂ ExRelax σs τs →
      σs.map Share.layout = τs.map Share.layout
  | [], [], .nil => rfl
  | σ :: _, _ :: _, .cons h hs => by simp [h.layout_eq, exRelax_list_layout hs]
termination_by σs => 2 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega
end

private theorem leHf_ex_con_poly {W : Type} [Worlds W CAtom] [LeafLe W BCK]
    {w : W} {ats : List CAtom} {b : BC.Shape} {n : Nat}
    {σs τs : List (Share CAtom BCK BC.Shape)}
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

/-- One step along a `NoBorrowLoanPath`: given `ExRelax S (shareIn ι τ)` and a `Fold` at `Pi`,
    produces the next packed share `S'` with `ExRelax S' (shareIn ι τ')`, `SettlesH` preservation,
    `LeHf` preservation (where `Fold` applies), and (when `γs ≠ []`) a `Share.ReplaceAt`
    witness with `p.noEx = true` and `BoxPath p S`. -/
private theorem exRelax_step {W : Type} [Worlds W CAtom] [LeafLe W BCK]
    {ι : Interp CAtom} {τ τ' υ υ' : Ty} {Pi : PathElems} {γs : List Lifetime}
    (hp : NoBorrowLoanPath τ Pi) (hr : Ty.Read τ Pi υ) (hw : Ty.Write τ Pi υ' τ')
    (hsh : υ'.shape = υ.shape)
    (hfold_form : ∃ (T_name : String) (n : Nat) (τs τs' υs : List Ty) (αs' : List (Option Lifetime)),
      υ = .cons T_name n τs υs ∧ υ' = .adt T_name (αs'.map LftVar.ofOpt) τs')
    {S : Share CAtom BCK BC.Shape} (hrel : ExRelax S (shareIn ι τ)) :
    ∃ (S' : Share CAtom BCK BC.Shape),
      ExRelax S' (shareIn ι τ') ∧
      (∀ v : W, S.SettlesH v → S'.SettlesH v) ∧
      (∀ v : W, (v ⊩ S ≤ₕ shareIn ι τ) →
        (if γs = [] then v ⊩ shareIn ι υ ≤ₕ shareIn ι υ'
         else v ⊩ .ex (γs.map (ι.lft ∘ some)) (shareIn ι υ) ≤ₕ shareIn ι υ') →
        v ⊩ S' ≤ₕ shareIn ι τ') ∧
      (γs = [] → S' = S) ∧
      (γs ≠ [] → ∃ p b m σs_sub, p.noEx = true ∧ RawI.BoxPath p S ∧
        Share.ReplaceAt (.variant b [(m, σs_sub)])
          (.ex (γs.map (ι.lft ∘ some)) (.variant b [(m, σs_sub)])) p S S') := by
  induction hp generalizing τ' υ υ' S with
  | empty e =>
    subst e
    cases hr using Ty.Read.casesOn with
    | empty =>
      cases hw using Ty.Write.casesOn with
      | empty =>
        obtain ⟨T_name, m, τs, τs', υs, αs', rfl, rfl⟩ := hfold_form
        rw [shareIn_cons] at hrel
        obtain ⟨σs_sub, rfl⟩ : ∃ σs_sub, S = .variant (.adt T_name (τs.map ι.shapeOf)) [(m, σs_sub)] := by
          cases hrel with
          | refl => exact ⟨_, rfl⟩
          | variant _ => exact ⟨_, rfl⟩
        have hlay_eq : (Share.variant (.adt T_name (τs.map ι.shapeOf)) [(m, σs_sub)]).layout =
            (shareIn ι (.adt T_name (αs'.map LftVar.ofOpt) τs')).layout := by
          rw [layout_shareIn]
          have : (Share.variant (.adt T_name (τs.map ι.shapeOf)) [(m, σs_sub)]).layout =
              (shareIn ι (.cons T_name m τs υs)).layout := by rw [shareIn_cons]; rfl
          rw [this, layout_shareIn]
          exact (layoutOf_eq (ι := ι) hsh).symm
        by_cases hγ : γs = []
        · refine ⟨.variant (.adt T_name (τs.map ι.shapeOf)) [(m, σs_sub)], ?_, fun _ h => h,
            fun v hle hfd => leHf_trans hle (by simpa [hγ] using hfd), fun _ => rfl, fun hne => (hne hγ).elim⟩
          rw [shareIn_adt'] at hlay_eq ⊢
          exact .pack0 hlay_eq
        · refine ⟨.ex (γs.map (ι.lft ∘ some)) (.variant (.adt T_name (τs.map ι.shapeOf)) [(m, σs_sub)]), ?_,
            fun v hs => Share.ReplaceAt.settlesH_pack Share.ReplaceAt.empty hs,
            fun v hle hfd => ?_, fun h0 => (hγ h0).elim,
            fun _ => ⟨.empty, .adt T_name (τs.map ι.shapeOf), m, σs_sub, rfl, trivial, .empty⟩⟩
          · rw [shareIn_adt'] at hlay_eq ⊢
            exact .pack hlay_eq
          · have hfd' : v ⊩ .ex (γs.map (ι.lft ∘ some)) (shareIn ι (.cons T_name m τs υs)) ≤ₕ
                shareIn ι (.adt T_name (αs'.map LftVar.ofOpt) τs') := by simpa [hγ] using hfd
            rw [shareIn_cons] at hle hfd'
            have hfa : List.Forall₂ (LeHf v) σs_sub (υs.map (shareIn ι)) := by
              have hm := ((leHf_iff.1 hle).1 v le_rfl).1
              simp only [Share.hd, Head.Match] at hm
              obtain ⟨-, hv⟩ := hm
              obtain ⟨a', ha', -, hfa⟩ := hv (m, σs_sub) (List.mem_singleton_self _)
              rw [List.mem_singleton] at ha'; subst ha'
              exact hfa
            rw [Share.con] at hfd'
            exact leHf_trans (leHf_ex_con_poly hfa) hfd'
      | _ => simp only [reduceCtorEq] at *
    | _ => simp only [reduceCtorEq] at *
  | @box _ τ₀ _ Pi' e₁ e₂ hp' ih =>
    subst e₁ e₂
    cases hr using Ty.Read.casesOn with
    | derefBox h1 h2 hr' =>
      cases h1; cases h2
      obtain ⟨τ₁, rfl, hw'⟩ := ty_write_box_inv hw
      have hsh₁ : τ₁.shape = τ₀.shape := Inv.tyWrite_shape hw' hr' hsh
      rw [shareIn_box] at hrel
      obtain ⟨S₀, rfl, hrel₀⟩ : ∃ S₀, S = .ptr (.box (ι.shapeOf τ₀)) S₀ ∧ ExRelax S₀ (shareIn ι τ₀) := by
        cases hrel with
        | refl => exact ⟨_, rfl, .refl _⟩
        | box h => exact ⟨_, rfl, h⟩
      obtain ⟨S₀', hrel₀', hset₀, hle₀, hnil₀, hne₀⟩ := ih hr' hw' hsh hfold_form hrel₀
      have hbx_eq : shareIn ι (.box τ₁) = .ptr (.box (ι.shapeOf τ₀)) (shareIn ι τ₁) := by
        rw [shareIn_box, shapeOf_eq (ι := ι) hsh₁]
      refine ⟨.ptr (.box (ι.shapeOf τ₀)) S₀', hbx_eq ▸ .box hrel₀',
        fun v hs => Share.settlesH_ptr.2 (hset₀ v (Share.settlesH_ptr.1 hs)),
        fun v hle hfd => ?_,
        fun h0 => by rw [hnil₀ h0],
        fun hne => ?_⟩
      · rw [shareIn_box] at hle
        rw [hbx_eq]
        have hm := ((leHf_iff.1 hle).1 v le_rfl).1
        simp only [Share.hd, Head.Match] at hm
        obtain ⟨-, -, hle_sub⟩ := hm
        have hle_sub' : v ⊩ S₀ ≤ₕ shareIn ι τ₀ := hle_sub.resolve_right (by simp [Leaf.isRef])
        exact leHf_ptr (hle₀ v hle_sub' hfd) (.inl (over_shareIn ι τ₁).pinOf)
      · obtain ⟨p', b', m', σs_sub, hno', hbox', hrep'⟩ := hne₀ hne
        have hpin0 : S₀.pinOf = Option.none := hrel₀.pinOf_eq.trans (over_shareIn ι τ₀).pinOf
        exact ⟨.ptr p', b', m', σs_sub, hno', ⟨rfl, hpin0, hbox'⟩, .ptr hrep'⟩
    | _ => simp only [reduceCtorEq] at *
  | @fieldTuple _ τ_i τs_t i _ Pi' e₁ hget e₂ hp' ih =>
    subst e₁ e₂
    cases hr using Ty.Read.casesOn with
    | fieldTuple h1 h2 hi hr' =>
      cases h1; cases h2
      rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hget; subst hget
      obtain ⟨τ₁, rfl, hw'⟩ := ty_write_tuple_inv hi hw
      rw [shareIn_tuple] at hrel
      obtain ⟨Ss, rfl, hfa⟩ : ∃ Ss, S = .tuple Ss ∧ List.Forall₂ ExRelax Ss (τs_t.map (shareIn ι)) := by
        cases hrel with
        | refl => exact ⟨_, rfl, List.forall₂_same.2 fun _ _ => .refl _⟩
        | tuple h => exact ⟨_, rfl, h⟩
      have hlenS : Ss.length = τs_t.length := by simpa using hfa.length_eq
      have hiS : i < Ss.length := hlenS.symm ▸ hi
      have hrel_i : ExRelax Ss[i] (shareIn ι τs_t[i]) := by
        have := (List.forall₂_iff_get.1 hfa).2 i hiS (by simpa using hi)
        simpa using this
      obtain ⟨S_i', hrel_i', hset_i, hle_i, hnil_i, hne_i⟩ := ih hr' hw' hsh hfold_form hrel_i
      have hmap_set : (τs_t.set i τ₁).map (shareIn ι) = (τs_t.map (shareIn ι)).set i (shareIn ι τ₁) := by
        rw [List.map_set]
      refine ⟨.tuple (Ss.set i S_i'), ?_, fun v hs => ?_, fun v hle hfd => ?_,
        fun h0 => by rw [hnil_i h0, List.set_getElem_self], fun hne => ?_⟩
      · rw [shareIn_tuple, hmap_set]
        refine .tuple (List.forall₂_iff_get.2 ⟨by simp [hlenS], fun j h₁ h₂ => ?_⟩)
        by_cases hji : j = i
        · subst hji; simpa [List.get_eq_getElem, List.getElem_set_self] using hrel_i'
        · simp only [List.get_eq_getElem, List.getElem_set_ne (Ne.symm hji)]
          exact (List.forall₂_iff_get.1 hfa).2 j (by simpa using h₁) (by simpa using h₂)
      · refine Share.settlesH_tuple.2 fun x hx => ?_
        rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact Share.settlesH_tuple.1 hs x hx
        · exact hset_i v (Share.settlesH_tuple.1 hs _ (List.getElem_mem hiS))
      · rw [shareIn_tuple] at hle
        rw [shareIn_tuple, hmap_set]
        have hfa_le := leHf_tuple_tuple hle
        refine leHf_tuple (List.forall₂_iff_get.2 ⟨by simp [hlenS], fun j h₁ h₂ => ?_⟩)
        by_cases hji : j = i
        · subst hji
          simp only [List.get_eq_getElem, List.getElem_set_self]
          have hle_ij := (List.forall₂_iff_get.1 hfa_le).2 j hiS (by simpa using hi)
          simp only [List.get_eq_getElem, List.getElem_map] at hle_ij
          exact hle_i v hle_ij hfd
        · simp only [List.get_eq_getElem, List.getElem_set_ne (Ne.symm hji)]
          exact (List.forall₂_iff_get.1 hfa_le).2 j (by simpa using h₁) (by simpa using h₂)
      · obtain ⟨p', b', m', σs_sub, hno', hbox', hrep'⟩ := hne_i hne
        refine ⟨.tup i p', b', m', σs_sub, hno', fun _ => hbox', .tup (by simp) hiS
          (List.getElem?_eq_getElem hiS) (by rw [List.getElem?_set_self hiS])
          (fun j hj => by rw [List.getElem?_set_ne (Ne.symm hj)]) hrep'⟩
    | _ => simp only [reduceCtorEq] at *
  | @fieldCons _ υ_f T_name m τs_c υs_c f _ Pi' e₁ hget e₂ hp' ih =>
    subst e₁ e₂
    cases hr using Ty.Read.casesOn with
    | fieldCons h1 h2 hf hr' =>
      cases h1; cases h2
      rw [List.getElem?_eq_getElem hf, Option.some.injEq] at hget; subst hget
      obtain ⟨υ₁, rfl, hw'⟩ := ty_write_cons_inv hf hw
      rw [shareIn_cons] at hrel
      obtain ⟨Ss, rfl, hfa⟩ : ∃ Ss, S = .variant (.adt T_name (τs_c.map ι.shapeOf)) [(m, Ss)] ∧
          List.Forall₂ ExRelax Ss (υs_c.map (shareIn ι)) := by
        cases hrel with
        | refl => exact ⟨_, rfl, List.forall₂_same.2 fun _ _ => .refl _⟩
        | variant h => exact ⟨_, rfl, h⟩
      have hlenS : Ss.length = υs_c.length := by simpa using hfa.length_eq
      have hfS : f < Ss.length := hlenS.symm ▸ hf
      have hrel_f : ExRelax Ss[f] (shareIn ι υs_c[f]) := by
        have := (List.forall₂_iff_get.1 hfa).2 f hfS (by simpa using hf)
        simpa using this
      obtain ⟨S_f', hrel_f', hset_f, hle_f, hnil_f, hne_f⟩ := ih hr' hw' hsh hfold_form hrel_f
      have hmap_set : (υs_c.set f υ₁).map (shareIn ι) = (υs_c.map (shareIn ι)).set f (shareIn ι υ₁) := by
        rw [List.map_set]
      refine ⟨.variant (.adt T_name (τs_c.map ι.shapeOf)) [(m, Ss.set f S_f')], ?_,
        fun v hs => ?_, fun v hle hfd => ?_,
        fun h0 => by rw [hnil_f h0, List.set_getElem_self], fun hne => ?_⟩
      · rw [shareIn_cons, hmap_set]
        refine .variant (List.forall₂_iff_get.2 ⟨by simp [hlenS], fun j h₁ h₂ => ?_⟩)
        by_cases hjf : j = f
        · subst hjf; simpa [List.get_eq_getElem, List.getElem_set_self] using hrel_f'
        · simp only [List.get_eq_getElem, List.getElem_set_ne (Ne.symm hjf)]
          exact (List.forall₂_iff_get.1 hfa).2 j (by simpa using h₁) (by simpa using h₂)
      · refine Share.settlesH_variant.2 fun a ha x hx => ?_
        rw [List.mem_singleton] at ha; subst ha
        rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact Share.settlesH_variant.1 hs _ (List.mem_singleton_self _) x hx
        · exact hset_f v (Share.settlesH_variant.1 hs _ (List.mem_singleton_self _) _ (List.getElem_mem hfS))
      · rw [shareIn_cons] at hle
        rw [shareIn_cons, hmap_set]
        have hfa_le : List.Forall₂ (LeHf v) Ss (υs_c.map (shareIn ι)) := by
          have hm := ((leHf_iff.1 hle).1 v le_rfl).1
          simp only [Share.hd, Head.Match] at hm
          obtain ⟨-, hv⟩ := hm
          obtain ⟨a', ha', -, hfa_l⟩ := hv (m, Ss) (List.mem_singleton_self _)
          rw [List.mem_singleton] at ha'; subst ha'
          exact hfa_l
        refine con_leHf_variant (List.mem_singleton_self _)
          (List.forall₂_iff_get.2 ⟨by simp [hlenS], fun j h₁ h₂ => ?_⟩)
        by_cases hjf : j = f
        · subst hjf
          simp only [List.get_eq_getElem, List.getElem_set_self]
          have hle_fj := (List.forall₂_iff_get.1 hfa_le).2 j hfS (by simpa using hf)
          simp only [List.get_eq_getElem, List.getElem_map] at hle_fj
          exact hle_f v hle_fj hfd
        · simp only [List.get_eq_getElem, List.getElem_set_ne (Ne.symm hjf)]
          exact (List.forall₂_iff_get.1 hfa_le).2 j (by simpa using h₁) (by simpa using h₂)
      · obtain ⟨p', b', m', σs_sub, hno', hbox', hrep'⟩ := hne_f hne
        refine ⟨.con f p', b', m', σs_sub, hno', fun _ => hbox', .con (by simp) hfS
          (List.getElem?_eq_getElem hfS) (by rw [List.getElem?_set_self hfS])
          (fun j hj => by rw [List.getElem?_set_ne (Ne.symm hj)]) hrep'⟩
    | _ => simp only [reduceCtorEq] at *

/-- Extract the monotone promise-order and loan-death-implication facts from `edit_dnf_open`'s `Hb` witness. -/
private theorem edit_hb_facts {P P₁ : Share CAtom BCK BC.Shape} {a a₁ : CAtom} {L : Layout BC.Shape} {ℓ₁ : PLoc} :
    Timed.alive a.atom ∗ Timed.alive a₁.atom ∗
      leF (.life (.edit (.empty L) P₁) a₁ (.none L), ℓ₁) (.life (.edit (.empty L) P) a (.none L), ℓ₁) ⊢@{T}
      leF (P, ℓ₁) (P₁, ℓ₁) ∗ leF (.life .none a (.empty L), ℓ₁) (.life .none a₁ (.empty L), ℓ₁) := by
  refine (sep_mono_right (sep_mono_right fact_elim)).trans ?_
  refine (sep_mono_right now_sep_now).trans (now_sep_now.trans (now_dup.trans (sep_mono ?_ ?_)))
  · refine (now_mono fun w ⟨ha, ha₁, hle⟩ => ?_).trans
      ((fact_of_stable fun _ _ hwv h => leHf_mono h hwv).trans (fact_mono fun _ h => ⟨rfl, h⟩))
    have hwh : (Share.life (.edit (.empty L) P₁) a₁ (.none L)).Whnf _ :=
      ⟨.inl (alive_iff.1 ha₁), fun hgap => by simp [Share.OwnerGap, Share.silent] at hgap⟩
    rcases whnf_leHf_edit hle.2 (alive_iff.1 ha) hwh with
      hv | ⟨_, _, _, _, e, _, _, _, hP, _, _⟩
    · simp [Share.Void] at hv
    · obtain ⟨e1, rfl, rfl⟩ := Share.life.inj e
      obtain ⟨rfl, rfl⟩ := Access.edit.inj e1
      exact hP
  · refine (now_mono fun w ⟨ha, ha₁, hle⟩ => ?_).trans
      ((fact_of_stable fun _ _ hwv h => leHf_mono h hwv).trans (fact_mono fun _ h => ⟨rfl, h⟩))
    have hwh : (Share.life (.edit (.empty L) P₁) a₁ (.none L)).Whnf _ :=
      ⟨.inl (alive_iff.1 ha₁), fun hgap => by simp [Share.OwnerGap, Share.silent] at hgap⟩
    rcases whnf_leHf_edit hle.2 (alive_iff.1 ha) hwh with
      hv | ⟨_, _, _, _, e, _, _, _, _, hda, _⟩
    · simp [Share.Void] at hv
    · obtain ⟨e1, rfl, rfl⟩ := Share.life.inj e
      obtain ⟨rfl, rfl⟩ := Access.edit.inj e1
      exact leHf_loan_loan (leHf_refl w (.empty L)) hda

private theorem now_to_facts {ν μ₁ μ₂ : _ → Prop}
    (h1 : ∀ u, ν u → ∀ v, u ≤ v → μ₁ v)
    (h2 : ∀ u, ν u → ∀ v, u ≤ v → μ₂ v) :
    Timed.now ν ⊢@{T} Timed.fact μ₁ ∗ Timed.fact μ₂ :=
  now_dup.trans (sep_mono
    ((now_mono h1).trans ((fact_of_stable fun _ _ hwv h v hv => h v (_root_.le_trans hwv hv)).trans
      (fact_mono fun _ h => h _ le_rfl)))
    ((now_mono h2).trans ((fact_of_stable fun _ _ hwv h v hv => h v (_root_.le_trans hwv hv)).trans
      (fact_mono fun _ h => h _ le_rfl))))

/-- Open a mutable-borrow pointer place directly to its pointer cell and live edit pointee,
    discarding the pointer frame (for `Reorg.forgetMutBorrow` when overwriting with `⊥`). -/
private theorem ownO_mutBorrow_discard [IslandsFin GF CI interpI] {g : Option ℚ}
    {b : BC.Shape} {C P : Share CAtom BCK BC.Shape} {a : CAtom} {L : Layout BC.Shape} {ℓ : PLoc}
    (href : Leaf.isRef (K := BCK) b = true) :
    Timed.alive a.atom ∗ RawI.ownO (GF := GF) g (.ptr b (.life (.edit C P) a (.none L))) ℓ ⊢@{T}
      upd (interp := interpI) iprop(∃ ℓ₁ : PLoc, Timed.liftI (Mem.ptr ℓ b ℓ₁ L) ∗
        RawI.ownI (GF := GF) (.life (.edit C P) a (.none L)) ℓ₁) := by
  iintro ⟨#Ha, HO⟩
  ihave HO := RawI.ownO_ownI (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (g := g) (ℓ := ℓ) $$ HO
  imod own_dnfP (GF := GF) (τ := .ptr b (.life (.edit C P) a (.none L))) (ℓ := ℓ) $$ HO
    with ⟨%σ, %hp, Hs, #HD, HR⟩
  by_cases hv : σ.Void
  · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR
  have hu0 : σ.unpin = σ := ResCore.unpin_of_not_pin hp
  have hW : dnfN σ ⊢@{T} whnfN σ := by
    have := dnfN_whnfN_unpin (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := σ) (by rwa [hu0])
    rwa [hu0] at this
  ihave #HW := hW $$ HD
  ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ) (ℓ := ℓ) hp $$ [Hs]
  · isplitl [Hs]; iexact Hs; isplitl []; iexact HD; iexact HW
  ihave %hd := deaths_dnf (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := σ) (Ds := Ds) $$ [HDs]
  · isplitl []; iexact HDs; iexact HD
  obtain ⟨d, hD', hn'⟩ := hd
  ihave Hptr := leF_ptr_whnf (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := r)
    (τ := .life (.edit C P) a (.none L)) (b := b) (ℓ := ℓ) $$ [Hle Hr]
  · isplitl []
    · iapply (solidN_edit (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)); iexact Ha
    · isplitl [] <;> iassumption
  icases Hptr with (HV | ⟨%r', %e, Hle'⟩)
  · iexfalso; icases HV with %hv'
    exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode PLoc BCK BC.Shape)) hD' hp hn' hu hv') hv
  obtain ⟨X, rfl⟩ := ResCore.ResLaws.ptr_dnf (R := ((r, ℓ) : LCode PLoc BCK BC.Shape)) hD' hp hn' hu e
  subst e
  rw [rawI_ptr]
  icases HR with ⟨%ℓ₁, Hp, Htk, %⟨hXpin, _⟩, HR⟩
  ihave #Hle' := Hle' $$ %ℓ₁
  obtain ⟨X₀, rfl⟩ := pinOf_some hXpin
  rw [rawI]
  icases HR with ⟨%haddr, HR⟩
  have htk_emp : boxTok (GF := GF) (Loc := PLoc) (K := BCK) b ℓ₁ ⊢@{T} emp := by
    unfold boxTok; rw [ite_eq_left href]
  ihave _ := htk_emp $$ Htk
  obtain ⟨hlayX, hpt⟩ := ResCore.ResLaws.ptr_pointee hu
  ihave %hlayR := leF_layout (GF := GF) (r := (r', ℓ₁)) (q := (.life (.edit C P) a (.none L), ℓ₁)) $$ Hle'
  have hlayL : (Share.pin (Mem.addr GF ℓ₁) X₀).layout = L := by
    simpa [Share.layout] using hlayX.trans hlayR
  rw [hlayL]
  imodintro
  iexists ℓ₁
  isplitl [Hp]; iexact Hp
  rcases hpt with rfl | ⟨y, X₁, ρ₁, e1, e2, hpt⟩
  · ihave _ := evLog_drop (GF := GF) (Zs := Zs) (Ds := Ds) $$ HE
    unfold RawI.ownI; iexists X₀
    isplitl []
    · iapply (leF_satF (GF := GF) (c := (X₀, ℓ₁)) (p := (.life (.edit C P) a (.none L), ℓ₁)))
      iapply (leF_trans (GF := GF) (c := (X₀, ℓ₁)) (c' := (.pin (Mem.addr GF ℓ₁) X₀, ℓ₁)))
      isplitl []
      · iapply (leS_leF (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape))
        iapply (leS_pin (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)); iempintro
      · iexact Hle'
    · iexact HR
  · cases e1; subst e2
    unfold RawI.ownI; iexists X₀
    isplitl [HE]
    · unfold SatF; iexists (ρ₁, ℓ₁), Zs, Ds
      isplit; ipureintro; exact hpt ℓ₁ rfl
      isplitl [HE]; iexact HE
      iapply (leF_trans (GF := GF) (c := (ρ₁, ℓ₁)) (c' := (.pin (Mem.addr GF ℓ₁) ρ₁, ℓ₁)))
      isplitl []
      · iapply (leS_leF (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape))
        iapply (leS_pin (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape)); iempintro
      · iexact Hle'
    · iexact HR

theorem reorgI_forgetMutBorrow (hD : D.WellFormed) (ts : TypeSound D) [IslandsFin GF CI interpI]
    {p : Place} {π : Path} {β : Lifetime} {τ_p τ_c : Ty} {n : Nat}
    {Pis : List PathElems} {γss : List (List Lifetime)} {τs υs υs' : List Ty} {H : Finset Lifetime}
    (hp : Env.PlaceProj Γ Ω p .mut (.mutBorrow (some β) τ_p τ_c) π)
    (hlenPi : Pis.length = γss.length) (hlenγ : γss.length = n)
    (hlenτ : τs.length = n + 1) (hlenυ : υs.length = n) (hlenυ' : υs'.length = n)
    (hτ0 : τs[0] = τ_c) (hH : H = γss.flatten.toFinset)
    (hsteps : ∀ k (hk : k < n),
      NoBorrowLoanPath τs[k] Pis[k] ∧
      Ty.Read τs[k] Pis[k] υs[k] ∧
      Fold D Δ (Γ.killOpt (some β)) γss[k] υs[k] υs'[k] ∧
      Ty.Write τs[k] Pis[k] υs'[k] τs[k + 1])
    (hnd : γss.flatten.Nodup) (hsub : H ⊆ Γ.live) (hfr : H ∩ Γ.frozen = ∅) (hβH : β ∉ H)
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H)
    (_hHdisj : H ∩ (τs[n].lifetimes ∪ τ_p.lifetimes) = ∅)
    (_hend : H ≠ ∅ → Env.Endable D Δ Γ Ω)
    (hsubn : Subtype D Δ (Γ.killOpt (some β)) ∅ τs[n] τ_p)
    (hfg : Forgettable D Δ (Γ.extendConstraints (H.image (fun γ => (⟨β, γ⟩ : LftConstraint)))) ∅ true τ_c)
    (hw : Env.Write Ω π (.bot (.mutBorrow (some β) τ_p τ_c)) Ω')
    (hΓ : Γ' = kill Γ H) (hval : Env.ValidLifetimes Γ' Ω') :
    SemReorgI GF D Δ Γ Ω Γ' Ω' := by
  subst hΓ
  refine ⟨Inv.write_shapes hp (by simp [Ty.shape]) hw, fun η _ ι F J hA hJ hok => ?_⟩
  have hwf_mb : (Ty.mutBorrow (some β) τ_p τ_c).WellFormed D Δ := Inv.placeProj_wf hok.wf hp
  have hwf_c : τ_c.WellFormed D Δ := (Ty.WellFormed.mutBorrow_iff.mp hwf_mb).2.2.1
  -- All intermediate `τs[k]`, `υs[k]`, `υs'[k]` are well-formed
  have hwf_chain : ∀ k (hk : k ≤ n), (τs[k]'(by omega)).WellFormed D Δ := by
    intro k
    induction k with
    | zero => intro _; exact hτ0.symm ▸ hwf_c
    | succ k ih =>
      intro hk
      have hkn : k < n := by omega
      obtain ⟨hnp, hre, hfd, hwr⟩ := hsteps k hkn
      have hwk : (τs[k]'(by omega)).WellFormed D Δ := ih (by omega)
      have hwu : (υs[k]'(by omega)).WellFormed D Δ := read_wf_of_noBorrowLoanPath hnp hre hwk
      exact (Inv.tyWrite_wf hD hwr hre hwk (fold_compat hD hfd hwu).symm).1
  by_cases hHemp : H = ∅
  · -- Case `H = ∅`: every `γss[k] = []`, so the `n` folds compose into `Forgettable.mutBorrow`
    have hΓeq : kill Γ H = Γ := by subst hHemp; cases Γ; simp [kill]
    rw [hΓeq]
    have hγnil : ∀ k (hk : k < n), γss[k]'(by omega) = [] := fun k hk => by
      by_contra hne
      obtain ⟨γ, hγ⟩ := List.exists_mem_of_ne_nil _ hne
      have hm : γ ∈ H := by
        rw [hH, List.mem_toFinset, List.mem_flatten]
        exact ⟨γss[k]'(by omega), List.getElem_mem (by omega), hγ⟩
      rw [hHemp] at hm; exact Finset.notMem_empty γ hm
    have hsub_chain : ∀ k (hk : k ≤ n), Subtype D Δ (Γ.killOpt (some β)) ∅ τ_c (τs[k]'(by omega)) := by
      intro k
      induction k with
      | zero => intro _; rw [hτ0]; exact .refl
      | succ k ih =>
        intro hk
        have hkn : k < n := by omega
        obtain ⟨hnp, hre, hfd, hwr⟩ := hsteps k hkn
        have hγ0 : γss[k]'(by omega) = [] := hγnil k hkn
        rw [hγ0] at hfd
        have hwu : (υs[k]'(by omega)).WellFormed D Δ :=
          read_wf_of_noBorrowLoanPath hnp hre (hwf_chain k (by omega))
        have hsub_step : Subtype D Δ (Γ.killOpt (some β)) ∅ (τs[k]'(by omega)) (τs[k + 1]'(by omega)) :=
          subtype_of_noBorrowLoanPath hnp hre hwr (fold_nil_subtype hfd hwu)
        exact .trans (ih (by omega)) hsub_step
    have hsub_cp : Subtype D Δ (Γ.killOpt (some β)) ∅ τ_c τ_p :=
      .trans (hsub_chain n le_rfl) hsubn
    have hfg_ext : Forgettable D Δ Γ ∅ true τ_c := by
      have heq : Γ.extendConstraints (H.image (fun γ => (⟨β, γ⟩ : LftConstraint))) = Γ := by
        rw [hHemp, Finset.image_empty]; cases Γ; simp [LftCtx.extendConstraints, LftCtx.extend, kill]
      rwa [heq] at hfg
    have hfg_mb : Forgettable D Δ Γ ∅ false (.mutBorrow (some β) τ_p τ_c) :=
      .mutBorrow rfl hsub_cp (by simpa [LftSet.filterLe] using hfg_ext)
    iintro HCl
    ihave HCl := clG_forget ts hA $$ HCl
    imod (env_focus_share (η := η) (J := iprop(□ (∀ (x : Ty × PLoc), ⌜Forgettable D Δ Γ ∅ false x.1 ∧ x.1.WellFormed D Δ⌝ →
      leF (shareIn ι x.1, x.2) (.empty (shareIn ι x.1).layout, x.2)) ∗ J)) hp hok.ok) $$ [HCl] with HCl
    · iapply (clG_mono (by iintro ⟨#Hf, Henv, HJ⟩; isplitl [Henv]; iexact Henv; isplitl []; iexact Hf; iexact HJ)) $$ HCl
    ihave HCl := clG_lives $$ HCl
    have hstep : iprop(Lives (GF := GF) (C := CI) ι Γ ∗
        (∃ (ℓ' : PLoc) (X : IProp GF) (g : Option ℚ),
          ⌜X ⊢ crossed (GF := GF) (η p.var) p.projs ℓ'⌝ ∧
          (Timed.liftI X ∗ RawI.ownO g (shareIn ι (.mutBorrow (some β) τ_p τ_c)) ℓ' ∗
          Timed.hence iprop(∀ (Γ₁ : LftCtx) (ρ : Option Lifetime → CAtom) (τn : Ty) (Ω'' : Env),
            ⌜Γ.live ⊆ Γ₁.live ∧ ρ none = ι.lft none ∧
              (∀ x υ, (x, υ) ∈ Ω.bindings → ∀ α ∈ υ.lifetimes, ρ (some α) = ι.lft (some α)) ∧
              Env.Write Ω π τn Ω'' ∧ τn.shape = (Ty.mutBorrow (some β) τ_p τ_c).shape⌝ →
            Lives (GF := GF) (C := CI) { ι with lft := ρ } Γ₁ -∗
            Timed.liftI X -∗ RawI.ownO g (shareIn { ι with lft := ρ } τn) ℓ' -∗
              upd (interp := interpI) (envOwnI GF D η { ι with lft := ρ } Ω'')))) ∗
        (□ (∀ (x : Ty × PLoc), ⌜Forgettable D Δ Γ ∅ false x.1 ∧ x.1.WellFormed D Δ⌝ →
          leF (shareIn ι x.1, x.2) (.empty (shareIn ι x.1).layout, x.2)) ∗ J)) ⊢@{T}
        upd (interp := interpI) iprop(envOwnI GF D η ι Ω' ∗ J) := by
      iintro ⟨#HL, ⟨%ℓ', %X, %g, %_, HX, HO, HK⟩, #Hfg, HJ⟩
      ihave #Hle := Hfg $$ %(.mutBorrow (some β) τ_p τ_c, ℓ') %⟨hfg_mb, hwf_mb⟩
      have hbot : shareIn ι (.bot (.mutBorrow (some β) τ_p τ_c)) =
          .empty (shareIn ι (.mutBorrow (some β) τ_p τ_c)).layout := by
        rw [shareIn_bot, layout_shareIn]
      ihave HO' := (ownO_sub (GF := GF) (Loc := PLoc) (g := g)
        (τ := shareIn ι (.mutBorrow (some β) τ_p τ_c))
        (τ' := shareIn ι (.bot (.mutBorrow (some β) τ_p τ_c))) (ℓ := ℓ')) $$ [HO]
      · isplitl []; rw [hbot]; iexact Hle; iexact HO
      ihave HK := hence_elimT $$ HK
      ihave Henv := HK $$ %Γ %ι.lft %(.bot (.mutBorrow (some β) τ_p τ_c)) %Ω'
        %⟨Finset.Subset.rfl, rfl, fun _ _ _ _ _ => rfl, hw, by simp [Ty.shape]⟩ HL HX HO'
      imod Henv
      imodintro
      iframe
    ihave HCl := clG_mono hstep $$ HCl
    imod clG_run $$ HCl with HCl
    iapply (reorg_done (X := envX η Ω' J) .refl)
    iexact HCl
  · -- Case `H ≠ ∅`: pack all `n` folds into `C_packed`, reborrow at `s_new` (`s_new.atom = β`),
    -- run `clG_forgetMutBorrow` to drop `s_new` and hide `H`, then drop the outer key `a₁` via `dropX`.
    have hβ_live : β ∈ Γ.live := by
      have hmb_val := Inv.envAll_placeProj hok.1 hp
      simp only [Ty.allLifetimes] at hmb_val
      have := hmb_val.1
      simpa [LftValid, LftLiveOpt, LftLive, LftVar.toFree?] using this
    set γs := γss.flatten with hγs_def
    have hγs_fin : γs.toFinset = H := hH.symm
    have hγs_ne : γs ≠ [] := fun h0 => hHemp (by rw [← hγs_fin, h0]; simp)
    -- Step A: build the sequential packed target `S_n` and `packAll` update for `k = 0..n`
    have hseq : ∀ k (hk : k ≤ n), ∃ (S_k : Share CAtom BCK BC.Shape),
        ExRelax S_k (shareIn ι (τs[k]'(by omega))) ∧
        (∀ v, (v = F.base → True) → (shareIn ι τ_c).SettlesH v → S_k.SettlesH v) ∧
        (∀ v, (v = F.base → True) → Sound.ForgetsHf Δ ι.args v → CodesOk ι v →
          FromBC.Models ι.lft (Γ.killOpt (some β)) v → v ⊩ S_k ≤ₕ shareIn ι (τs[k]'(by omega))) ∧
        (∀ (ℓ₁ : PLoc) (σ₀ : Share CAtom BCK BC.Shape),
          ([∗list] γ ∈ (γss.take k).flatten, Timed.liftI (IslandsExTok.ExAtom (ι.lft (some γ)).atom)) ∗
            SatF (GF := GF) ((σ₀, ℓ₁) : LCode PLoc BCK BC.Shape) (shareIn ι τ_c, ℓ₁) ∗
            rawI (GF := GF) σ₀ ℓ₁ ⊢@{T}
          upd (interp := interpI) iprop(∃ C_k,
            ⌜∀ γ ∈ (γss.take k).flatten, ExInSpine (fun s => s.atom = (ι.lft (some γ)).atom) C_k⌝ ∧
            (SatF (GF := GF) ((C_k, ℓ₁) : LCode PLoc BCK BC.Shape) (S_k, ℓ₁) ∗ rawI (GF := GF) C_k ℓ₁))) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨shareIn ι τ_c, hτ0 ▸ .refl _, fun _ _ h => h, fun v _ _ _ _ => hτ0 ▸ leHf_refl v _,
          fun ℓ₁ σ₀ => ?_⟩
        iintro ⟨-, #HS, HR⟩
        imodintro
        iexists σ₀
        isplit; ipureintro; intro γ hγ; simp at hγ
        isplitl []; iexact HS; iexact HR
      | succ k ih =>
        intro hk
        have hkn : k < n := by omega
        obtain ⟨S_k, hrel_k, hset_k, hle_k, hpack_k⟩ := ih (by omega)
        obtain ⟨hnp, hre, hfd, hwr⟩ := hsteps k hkn
        have hwk : (τs[k]'(by omega)).WellFormed D Δ := hwf_chain k (by omega)
        have hwu : (υs[k]'(by omega)).WellFormed D Δ := read_wf_of_noBorrowLoanPath hnp hre hwk
        have hwu' : (υs'[k]'(by omega)).WellFormed D Δ := fold_wf hD hfd hwu
        have hff : ∃ (T_name : String) (m : Nat) (τs_c τs'_c υs_c : List Ty) (αs'_c : List (Option Lifetime)),
            υs[k]'(by omega) = .cons T_name m τs_c υs_c ∧
            υs'[k]'(by omega) = .adt T_name (αs'_c.map LftVar.ofOpt) τs'_c := by
          cases hfd with
          | cons e0 e1 _ _ _ _ _ _ _ _ _ _ => exact ⟨_, _, _, _, _, _, e0, e1⟩
        obtain ⟨S_next, hrel_next, hset_next, hle_next, hnil_next, hne_next⟩ :=
          exRelax_step (W := (fun {α : Type} (_ : α) => α) F.base) (ι := ι) (γs := γss[k]'(by omega))
            hnp hre hwr (fold_shape hfd) hff hrel_k
        refine ⟨S_next, hrel_next, fun v _ hs => hset_next v (hset_k v (fun _ => trivial) hs),
          fun v _ hfg_v hco_v hmod_v =>
            hle_next v (hle_k v (fun _ => trivial) hfg_v hco_v hmod_v) (ts.fold hfd hwu hwu' ι v hfg_v hco_v hmod_v),
          fun ℓ₁ σ₀ => ?_⟩
        have htake_eq : (γss.take (k + 1)).flatten = (γss.take k).flatten ++ γss[k]'(by omega) := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
            List.flatten_append, List.flatten_singleton]
        rw [htake_eq]
        by_cases hγk : γss[k]'(by omega) = []
        · have hS_eq : S_next = S_k := hnil_next hγk
          rw [hS_eq, hγk, List.append_nil]
          exact hpack_k ℓ₁ σ₀
        · obtain ⟨pk, bk, mk, σs_sub, hno_k, hbox_k, hrep_k⟩ := hne_next hγk
          iintro ⟨Hγ_all, #HS₀, HR₀⟩
          icases (BigSepL.bigSepL_append (Φ := fun _ (γ : Lifetime) =>
            (Timed.liftI (IslandsExTok.ExAtom (ι.lft (some γ)).atom) : T))).1 $$ Hγ_all with ⟨Hγ_pre, Hγ_cur⟩
          imod hpack_k ℓ₁ σ₀ $$ [Hγ_pre HR₀] with ⟨%C_k, %hEx_pre, HS_k, HR_k⟩
          · isplitl [Hγ_pre]; iexact Hγ_pre; isplitl []; iexact HS₀; iexact HR₀
          have hEx_map : ∀ (lγ : List Lifetime),
              ([∗list] γ ∈ lγ, Timed.liftI (IslandsExTok.ExAtom (ι.lft (some γ)).atom)) ⊢@{T}
              ([∗list] a ∈ lγ.map (ι.lft ∘ some), Timed.liftI (IslandsExTok.ExAtom a.atom)) := by
            intro lγ
            induction lγ with
            | nil => exact .rfl
            | cons _ _ ih' => exact sep_mono .rfl ih'
          have hki : k < γss.length := by omega
          ihave Hats := (hEx_map γss[k]) $$ Hγ_cur
          imod (packAtPath_spine hno_k hbox_k hrep_k C_k) $$ [Hats HS_k HR_k] with ⟨%C_next, %⟨hEx_cur, hEx_mono⟩, HS_next, HR_next⟩
          · iframe
          imodintro
          iexists C_next
          isplit
          · ipureintro
            intro γ hγ
            rcases List.mem_append.1 hγ with h1 | h2
            · exact hEx_mono _ (hEx_pre γ h1)
            · exact hEx_cur (ι.lft (some γ)) (List.mem_map.2 ⟨γ, h2, rfl⟩)
          · iframe
    obtain ⟨S_n, hrel_n, hset_n, hle_n, hpack_n⟩ := hseq n le_rfl
    have htake_all : (γss.take n).flatten = γs := by
      rw [← hlenγ, List.take_length]
    rw [htake_all] at hpack_n
    -- Obtain `C_packed` + reborrow `s_new` + rebuild `envOwnI` inside `hpack` of `clG_forgetMutBorrow`
    obtain ⟨e₁, e₂, hx, hl, htp⟩ := hp
    subst e₁ e₂
    rename_i x P i τx Pi
    obtain ⟨eπ, eΩ', hl', hw'⟩ := hw
    simp only [Path.mk.injEq] at eπ
    obtain ⟨rfl, rfl⟩ := eπ
    rw [hl] at hl'; cases hl'
    rename_i τx'
    have hb := binding_of_pos' hx hl
    have hmem : (x, τx) ∈ Ω.bindings := List.mem_of_getElem? hb
    have hFx : τx.Formed D := hok.2.1 x τx hmem
    have hvx : τx.ValidLifetimes Γ := hok.1 x τx hmem
    obtain ⟨l⟩ := Ω
    have hΩ'eq : Ω' = ⟨l.set i (x, τx')⟩ := by rw [eΩ']; simp [Env.update, hb]
    have hC_ex_cell : ∀ C_packed,
        (∀ γ ∈ γs, ExInSpine (fun s => s.atom = (ι.lft (some γ)).atom) C_packed) →
        RawI.CellHead C_packed := fun C_packed h => by
      obtain ⟨γ₀, hγ₀⟩ := List.exists_mem_of_ne_nil _ hγs_ne
      exact (h γ₀ hγ₀).cellHead
    -- `P_mid` carries the outer edit key `a₁` (with `.life .none s_new S_n` stored inside),
    -- `SatF (C_packed, ℓ₁) (S_n, ℓ₁)`, the monotone `edit_hb_facts`, and `envOwnI ... Ω' ∗ J`.
    let P_mid : RawI.SlotL → LCode PLoc BCK BC.Shape → LCode PLoc BCK BC.Shape → T :=
      fun s_new C_c p_b => iprop(∃ (ℓ₁ : PLoc) (a₁ : CAtom) (P₁ : Share CAtom BCK BC.Shape),
        ⌜C_c.2 = ℓ₁ ∧ p_b = (S_n, ℓ₁) ∧ s_new.atom = (ι.lft (some β)).atom⌝ ∧
        (SatF (GF := GF) C_c (S_n, ℓ₁) ∗
          IslandsI.Key a₁ KMode.edit (.life .none s_new S_n, ℓ₁) (P₁, ℓ₁) ∗
          leF (shareIn ι τ_p, ℓ₁) (P₁, ℓ₁) ∗
          leF (.life .none (ι.lft (some β)) (.empty (ι.layoutOf τ_c)), ℓ₁)
            (.life .none a₁ (.empty (ι.layoutOf τ_c)), ℓ₁) ∗
          envOwnI GF D η ι Ω' ∗ J))
    let P_final : T := iprop((∃ (a₁ : CAtom) (ℓ₁ : PLoc) (s_new : RawI.SlotL) (P₁ : Share CAtom BCK BC.Shape),
        inertX (GF := GF) a₁ ((.life .none s_new S_n, ℓ₁) : LCode PLoc BCK BC.Shape) (P₁, ℓ₁) ∗
        IslandsI.Key a₁ KMode.edit (.life .none s_new S_n, ℓ₁) (P₁, ℓ₁)) ∗
      envOwnI GF D η ι Ω' ∗ J)
    have hmidS : ∀ s_new C_c p_b, Stable (P_mid s_new C_c p_b) := fun _ _ _ =>
      stable_exists fun _ => stable_exists fun _ => stable_exists fun _ =>
        stable_and stable_pure (stable_sep satF_stable (stable_sep stable_lift
          (stable_sep stable_fact (stable_sep stable_fact (stable_sep envOwnI_stable hJ.1)))))
    have hpack : ([∗list] γ ∈ γs, Timed.liftI (IslandsExTok.ExAtom (ι.lft (some γ)).atom)) ∗
        iprop(Lives (GF := GF) (C := CI) ι Γ ∗ envOwnI GF D η ι ⟨l⟩ ∗ J) ⊢@{T}
        upd (interp := interpI) iprop(∃ (s_new : RawI.SlotL) (C_c p_b : LCode PLoc BCK BC.Shape),
          ⌜s_new.atom = (ι.lft (some β)).atom ∧
            ∀ a ∈ γs.toFinset.image (fun γ => (ι.lft (some γ)).atom), RawI.ExInOwn (fun s => s.atom = a) C_c.1⌝ ∧
          (IslandsI.Key s_new KMode.edit C_c p_b ∗ P_mid s_new C_c p_b)) := by
      iintro ⟨Hγs, #HL, Henv, HJ⟩
      icases (envOwnI_split_idx l i x τx hb) $$ Henv with ⟨Hx, HenvBack⟩
      ihave Hx := (show RawI.ownI (GF := GF) (shareIn ι τx) (η x) ⊢@{T}
        RawI.ownO none (shareIn ι τx) (η x) by rw [ownO_none]) $$ Hx
      imod (ty_focus_upd htp hFx hvx (g := none)) $$ [Hx] with ⟨%ℓ', %X, %g', %_, HX, HO, HK⟩
      · isplitl []; iexact HL; iexact Hx
      ihave #Hβ := (lives_openable (GF := GF) (ι := ι) hβ_live) $$ HL
      ihave #Hβ_al := (Timed.openable_alive (a := (ι.lft (some β)).atom) : _ ⊢@{T} _) $$ Hβ
      have hmb_share : shareIn ι (.mutBorrow (some β) τ_p τ_c) =
          .ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c))
            (.life (.edit (shareIn ι τ_c) (shareIn ι τ_p)) (ι.lft (some β)) (.none (ι.layoutOf τ_c))) := by
        rw [shareIn_mutBorrow]; rfl
      rw [hmb_share]
      imod (ownO_mutBorrow_discard (GF := GF) (g := g')
        (b := .mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c))
        (C := shareIn ι τ_c) (P := shareIn ι τ_p) (a := ι.lft (some β)) (L := ι.layoutOf τ_c)
        (ℓ := ℓ') rfl) $$ [HO] with ⟨%ℓ₁, Hp, Hmb⟩
      · isplitl []; iexact Hβ_al; iexact HO
      -- Build `ownO g' (shareIn ι (.bot (.mutBorrow (some β) τ_p τ_c))) ℓ'` from `Hp`
      have hbot_eq : shareIn ι (.bot (.mutBorrow (some β) τ_p τ_c)) =
          .empty (.ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) (ι.layoutOf τ_c)) := by
        rw [shareIn_bot]
        simp only [Interp.layoutOf, Interp.shapeOf, Ty.shape, shapeSubst, Layout.ofShape]
      ihave HO_bot : RawI.ownO g' (shareIn ι (.bot (.mutBorrow (some β) τ_p τ_c))) ℓ' $$ [Hp]
      · rw [hbot_eq]
        iapply (ownO_cellS (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (g := g')
          (σ := .empty (.ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) (ι.layoutOf τ_c)))
          (τ := .empty (.ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) (ι.layoutOf τ_c))) (ℓ := ℓ') (.empty _))
        isplitl []
        · iapply (leF_satF (GF := GF) (C := CI)); iapply (leF_refl (GF := GF) (C := CI)); iempintro
        · rw [rawI]
          have hpc : Timed.liftI (Mem.ptr ℓ' (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) ℓ₁ (ι.layoutOf τ_c)) ⊢@{T}
              Timed.liftI (Mem.cell ℓ' (.ptr (.mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) (ι.layoutOf τ_c))) :=
            Timed.liftI_mono (Mem.ptr_cell (GF := GF) (Loc := PLoc) (ℓ := ℓ')
              (b := .mutBorrow (ι.shapeOf τ_p) (ι.shapeOf τ_c)) (ℓ' := ℓ₁) (L := ι.layoutOf τ_c))
          ihave Hp' := hpc $$ Hp
          iexact Hp'
      -- Restore `envOwnI GF D η ι Ω'` immediately!
      ihave HK := hence_elimT $$ HK
      ihave Hxo := HK $$ %Γ %ι.lft %(.bot (.mutBorrow (some β) τ_p τ_c)) %τx'
        %⟨Finset.Subset.rfl, rfl, fun _ _ => rfl, hw', by simp [Ty.shape]⟩ HL HX HO_bot
      imod Hxo
      ihave Hxo := (show RawI.ownO none (shareIn ι τx') (η x) ⊢@{T} RawI.ownI (shareIn ι τx') (η x) by
        rw [ownO_none]) $$ Hxo
      ihave Henv' : envOwnI GF D η ι Ω' $$ [HenvBack Hxo]
      · rw [hΩ'eq]
        ihave HenvBack := hence_elimT $$ HenvBack
        iapply HenvBack $$ %ι.lft %(x, τx') %⟨rfl, fun _ _ _ _ _ => rfl⟩ Hxo
      -- Open `Hmb : ownI (.life (.edit C P) β (.none L)) ℓ₁` via `edit_dnf_open` + `rawI_shed` + `deref_raw`
      imod (edit_dnf_open (GF := GF) (Loc := PLoc) (C := shareIn ι τ_c) (P := shareIn ι τ_p)
        (a := ι.lft (some β)) (L := ι.layoutOf τ_c) (ℓ := ℓ₁)) $$ [Hmb]
        with ⟨%C₁, %P₁, %a₁, %σ₁, %hl₁, #Ha₁, #HC₁, #HFc, Hb, HR₁⟩
      · isplitl []; iexact Hβ; iexact Hmb
      ihave #Ha₁_al := (Timed.openable_alive (a := a₁.atom) : _ ⊢@{T} _) $$ Ha₁
      icases Hb $$ %(.empty (ι.layoutOf τ_c)) with #Hb0
      ihave ⟨#HP_le, #Hll_le⟩ := (edit_hb_facts (GF := GF) (P := shareIn ι τ_p) (P₁ := P₁)
        (a := ι.lft (some β)) (a₁ := a₁) (L := ι.layoutOf τ_c) (ℓ₁ := ℓ₁)) $$ []
      · isplitl []; iexact Hβ_al; isplitl []; iexact Ha₁_al; iexact Hb0
      imod (rawI_shed (GF := GF) (a := a₁) (C := C₁) (P := P₁) (ℓ := ℓ₁) hl₁) $$ [HR₁] with HR₁
      · isplitl []; iexact Ha₁_al; isplitl []; iexact HFc; iexact HR₁
      imod (deref_raw (GF := GF) (a := a₁) (C := C₁) (P := P₁) (L := ι.layoutOf τ_c) (ℓ := ℓ₁)) $$ [HR₁]
        with ⟨%l_b, HH_b, HG_c⟩
      · isplitl []; iexact Ha₁; iexact HR₁
      ihave HR_c := (guardR_rawI (GF := GF) (l := l_b) (σ := C₁) (ℓ := ℓ₁)) $$ HG_c
      -- Sequentially pack all `n` folds into `C_packed`
      imod (hpack_n ℓ₁ C₁) $$ [Hγs HR_c] with ⟨%C_packed, %hEx_sp, #HS_pk, HR_pk⟩
      · isplitl [Hγs]; iexact Hγs; isplitl []; iexact HC₁; iexact HR_c
      -- Guard `C_packed` at `l_b + 1` via `guardR_cell` and lend it at `s_new` (`s_new.atom = β`) with promise `S_n`
      have hcell : RawI.CellHead C_packed := hC_ex_cell C_packed hEx_sp
      ihave HG_pk := (guardR_cell (GF := GF) (l := l_b + 1) (σ := C_packed) (ℓ := ℓ₁) hcell) $$ HR_pk
      imod (lend_rawAt (GF := GF) (a := (ι.lft (some β)).atom) (C := C_packed) (P := S_n) (ℓ := ℓ₁) (l := l_b + 1))
        $$ [HG_pk] with ⟨%s_new, %hs_new, HK_new, HCl_new, #Hlvl_new⟩
      · isplitl []; iexact Hβ; iexact HG_pk
      -- Put `Claim s_new (S_n, ℓ₁)` back into `HoleB a₁` via `reref_raw`, producing `Key a₁ .edit (.life .none s_new S_n, ℓ₁) (P₁, ℓ₁)`
      have hSn_lay : S_n.layout = ι.layoutOf τ_c := by
        have h1 := hrel_n.layout_eq
        rw [layout_shareIn] at h1
        have hsh_n : (τs[n]'(by omega)).shape = τ_c.shape := by
          have : ∀ k (hk : k ≤ n), (τs[k]'(by omega)).shape = τ_c.shape := by
            intro k; induction k with
            | zero => intro _; rw [hτ0]
            | succ k ih =>
              intro hk
              obtain ⟨_, hre, hfd, hwr⟩ := hsteps k (by omega)
              exact (Inv.tyWrite_shape hwr hre (fold_shape hfd)).trans (ih (by omega))
          exact this n le_rfl
        exact h1.trans (layoutOf_eq (ι := ι) hsh_n)
      have hHH_split : HoleB (GF := GF) a₁ C₁ P₁ (ι.layoutOf τ_c) ℓ₁ l_b ⊢@{T}
          Timed.liftI (Mem.laid ℓ₁ (ι.layoutOf τ_c)) ∗ HoleB (GF := GF) a₁ C₁ P₁ (ι.layoutOf τ_c) ℓ₁ l_b := by
        unfold HoleB
        iintro ⟨#HLd, HH, #Hl⟩
        isplitl []; iexact HLd
        isplitl []; iexact HLd
        isplitl [HH]; iexact HH; iexact Hl
      icases hHH_split $$ HH_b with ⟨#HLd, HH_b⟩
      ihave HG_loan : GuardR (GF := GF) l_b (.life .none s_new S_n) ℓ₁ $$ [HCl_new]
      · unfold GuardR GuardC
        isplit
        · ipureintro; exact ⟨⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩, rfl⟩
        iapply (seatR_loan_mk (GF := GF) (l := l_b) (l' := l_b + 1) (a := s_new) (P := S_n)
          (p' := (S_n, ℓ₁)) (ℓ := ℓ₁) (by linarith))
        isplitl []; rw [hSn_lay]; iexact HLd
        isplitl [HCl_new]; iexact HCl_new; iexact Hlvl_new
      imod (reref_raw (GF := GF) (a := a₁) (C := C₁) (P := P₁) (L := ι.layoutOf τ_c)
        (ℓ := ℓ₁) (l := l_b) (C' := .life .none s_new S_n)) $$ [HH_b HG_loan] with HR_a1
      · iframe
      rw [rawI_edit]
      icases HR_a1 with ⟨-, HK_a1⟩
      imodintro
      iexists s_new, (C_packed, ℓ₁), (S_n, ℓ₁)
      isplit
      · ipureintro
        refine ⟨hs_new, fun a ha => ?_⟩
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp ha
        exact (hEx_sp γ (List.mem_toFinset.mp hγ)).toExInOwn
      isplitl [HK_new]; iexact HK_new
      iexists ℓ₁, a₁, P₁
      isplit; ipureintro; exact ⟨rfl, rfl, hs_new⟩
      isplitl []; iexact HS_pk
      isplitl [HK_a1]; iexact HK_a1
      isplitl []; iexact HP_le
      isplitl []; iexact Hll_le
      isplitl [Henv']; iexact Henv'; iexact HJ
    -- Step B & C: execute `clG_forgetMutBorrow` and then drop `Key a₁` via `dropX`!
    iintro HCl
    ihave HCl := clG_lives $$ HCl
    have hfg_cl := clG_forgetMutBorrow (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (interpR := interpI)
      (ι := ι) (F := F) (Γ := Γ) (β := β) (γs := γs)
      (P_before := iprop(Lives (GF := GF) (C := CI) ι Γ ∗ envOwnI GF D η ι ⟨l⟩ ∗ J))
      (P_final := P_final) (P_mid := P_mid)
      hβ_live hnd (hγs_fin.symm ▸ hsub) (hγs_fin.symm ▸ hfr) (hγs_fin.symm ▸ hβH)
      (hγs_fin.symm ▸ hnc) hpack hmidS (fun s_new C_c p_b => by
        iintro ⟨#Hnow, %ℓ₁, %a₁, %P₁, %⟨hC2, hp_eq, hs_new⟩, #HS_pk, HK_a1, #HP_le, #Hll_le, Henv', HJ⟩
        subst hp_eq
        rcases C_c with ⟨C_sh, ℓ_c⟩
        simp only at hC2
        subst ℓ_c
        ihave ⟨%R, %Zs, %Ds, %hu, #HE, #Hle_R⟩ := satF_openAt (GF := GF) (σ := C_sh) (ℓ := ℓ₁)
          (p := ((S_n, ℓ₁) : LCode PLoc BCK BC.Shape)) $$ HS_pk
        ihave #HSn_fact : fundedF (GF := GF) ((S_n, ℓ₁) : LCode PLoc BCK BC.Shape) ∗
            Timed.fact (fun v => (Share.life .none (ι.lft (some β)) (.empty (ι.layoutOf τ_c)) :
              Share CAtom BCK BC.Shape).DroppableH v → v ⊩ S_n ≤ₕ shareIn ι τ_p) $$ []
        · unfold fundedF
          iapply (now_to_facts (GF := GF) ?h1 ?h2)
          rotate_left 2
          · iexact Hnow
          · intro u ⟨hMod_ext, _, hFr⟩ v hv
            have hfg_u : Sound.ForgetsHf Δ ι.args u := hA.forgetsHf hFr
            have hfunded : (shareIn ι τ_c).FundedH u :=
              ts.forgetIn (hγs_fin.symm ▸ hfg) hwf_c ι u hfg_u (hA.codes u) hMod_ext
            exact hset_n v (fun _ => trivial) (hfunded v hv)
          · intro u ⟨_, hKill, hFr⟩ v hv hdrop_β
            have hfg_u : Sound.ForgetsHf Δ ι.args u := hA.forgetsHf hFr
            have hfg_v : Sound.ForgetsHf Δ ι.args v :=
              ⟨fun a ha => leHf_mono (hfg_u.1 a ha) hv, hfg_u.2.1, hfg_u.2.2⟩
            have hdβ := hdrop_β.dead_of_loan
            have hMod_kill : FromBC.Models ι.lft (Γ.killOpt (some β)) v :=
              hKill v hv (IslandsReal.dead_iff.1 hdβ)
            exact leHf_trans (hle_n v (fun _ => trivial) hfg_v (hA.codes v) hMod_kill)
              (ts.subtype hsubn (hwf_chain n le_rfl) ι v hfg_v (hA.codes v) hMod_kill)
        icases HSn_fact with ⟨#HSn_fund, #HSn_le⟩
        isplitr [HK_a1 Henv' HJ]
        · have hin_s_x : evLog Zs Ds ∗ leF (R, ℓ₁) (S_n, ℓ₁) ∗
              fundedF (GF := GF) ((S_n, ℓ₁) : LCode PLoc BCK BC.Shape) ⊢@{T}
              inertX (GF := GF) s_new (C_sh, ℓ₁) (S_n, ℓ₁) :=
            exists3_intro' (R, ℓ₁) Zs Ds (and_intro (pure_intro hu)
              (sep_mono_right (hence_sep.trans (hence_mono (now_sep_now.trans (now_mono fun v ⟨hle, hSn⟩ =>
                ⟨settle_antitoneH hle.2 le_rfl hSn, fun _ => hle⟩))))))
          iapply hin_s_x
          isplitl []; iexact HE; isplitl []; iexact Hle_R; iexact HSn_fund
        · isplitr [Henv' HJ]
          · iexists a₁, ℓ₁, s_new, P₁
            isplitr [HK_a1]
            · iapply (inert_inertX (GF := GF) (s := a₁)
                (c := ((.life .none s_new S_n, ℓ₁) : LCode PLoc BCK BC.Shape)) (p := (P₁, ℓ₁)))
              have hin_a1 : fundedF (GF := GF) ((S_n, ℓ₁) : LCode PLoc BCK BC.Shape) ∗
                  Timed.fact (fun v => (Share.life .none (ι.lft (some β)) (.empty (ι.layoutOf τ_c)) :
                    Share CAtom BCK BC.Shape).DroppableH v → v ⊩ S_n ≤ₕ shareIn ι τ_p) ∗
                  leF (shareIn ι τ_p, ℓ₁) (P₁, ℓ₁) ∗
                  leF (.life .none (ι.lft (some β)) (.empty (ι.layoutOf τ_c)), ℓ₁)
                    (.life .none a₁ (.empty (ι.layoutOf τ_c)), ℓ₁) ⊢@{T}
                  inert (GF := GF) a₁ ((.life .none s_new S_n, ℓ₁) : LCode PLoc BCK BC.Shape) (P₁, ℓ₁) := by
                refine (sep_mono_right (sep_mono_right hence_sep)).trans ?_
                refine (sep_mono_right hence_sep).trans (hence_sep.trans (hence_mono ?_))
                refine (sep_mono_right (sep_mono_right now_sep_now)).trans ?_
                refine (sep_mono_right now_sep_now).trans (now_sep_now.trans (now_mono fun v ⟨hSn, hleSn, hP, hll⟩ => ?_))
                refine ⟨Share.settlesH_life.2 ⟨Access.settlesH_none.2 trivial, hSn⟩, fun hd1 => ⟨rfl, ?_⟩⟩
                have hd1' := IslandsReal.dead_iff.2 hd1
                have hdrop_β : (Share.life .none (ι.lft (some β)) (.empty (ι.layoutOf τ_c))).DroppableH v :=
                  (leHf_loan_dead hd1').1 hll.2
                have hdβ := hdrop_β.dead_of_loan
                have hds := IslandsReal.dead_iff.2 (hs_new.symm ▸ IslandsReal.dead_iff.1 hdβ)
                exact (loan_leHf_dead hds).2 (leHf_trans (hleSn hdrop_β) hP.2)
              iapply hin_a1
              isplitl []; iexact HSn_fund
              isplitl []; iexact HSn_le
              isplitl []; iexact HP_le; iexact Hll_le
            · iexact HK_a1
          · isplitl [Henv']; iexact Henv'; iexact HJ)
    imod hfg_cl $$ HCl with ⟨%hk, HCl⟩
    -- Drop `Key a₁` using `dropX` + `clG_run`
    have hdrop_a1 : P_final ⊢@{T} upd (interp := interpI) iprop(envOwnI GF D η ι Ω' ∗ J) := by
      iintro ⟨⟨%a₁, %ℓ₁, %s_new, %P₁, Hin, HK⟩, Henv', HJ⟩
      imod (dropX (GF := GF) (interp := interpI) (s := a₁)
        (c := ((.life .none s_new S_n, ℓ₁) : LCode PLoc BCK BC.Shape)) (p := (P₁, ℓ₁))) $$ [Hin HK] with -
      · iframe
      imodintro
      iframe
    ihave HCl := clG_mono hdrop_a1 $$ HCl
    imod clG_run $$ HCl with HCl
    rw [hγs_fin] at hk
    iapply (reorg_done (X := envX η Ω' J) hk)
    simp only [envX]
    have hΩ'_congr : envOwnI GF D η { ι with lft := hideNaming H ι.lft } Ω' = envOwnI GF D η ι Ω' := by
      obtain ⟨l'⟩ := Ω'
      exact envOwnI_hide_congr hval
    rw [hΩ'_congr, ← hγs_fin]
    iexact HCl

end Pr2Reorg

end BorrowCheck.BL.RulesI
