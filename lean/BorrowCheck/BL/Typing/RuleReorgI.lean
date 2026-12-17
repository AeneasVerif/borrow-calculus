module

public import BorrowCheck.BL.Typing.FieldsI
public import BorrowCheck.BL.Typing.Invariants
public import BorrowCheck.BL.Typing.InvFormed
public import BorrowCheck.BL.Sem.NoBusyLoc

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
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [LeafI GF BCK] [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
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
  imod (ihb.2 η σ ι₁ F J (hA.keeps hk₁) hJ ⟨Inv.reorg_valid a hok.1, Inv.reorg_formed hD a hok.2.1, Inv.reorg_wf hD a hok.2.2⟩) $$ H with ⟨%ι₂, %hk₂, H⟩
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

theorem reorgI_endLifetimes (ts : TypeSound D) {Α : Finset Lifetime} (hno : NoOutliveFrozen Γ Α)
    (hend : Env.Endable D Δ (kill Γ Α) Ω) (hel : Env.EndLifetimes D (kill Γ Α) Ω Ω') (e : Γ' = kill Γ Α) :
    SemReorgI GF D Δ Γ Ω Γ' Ω' := by
  subst e
  obtain ⟨l⟩ := Ω
  obtain ⟨l'⟩ := Ω'
  refine ⟨shapes_of_forall₂ (fun _ _ h => Ty.EndLifetimes.shape h) hel, fun η _ ι F J hA hJ hok => ?_⟩
  have h₁ := clG_endable (GF := GF) (PL := iprop(envOwnI GF D η ι ⟨l⟩ ∗ J)) ts hA hno
  have h₂ : iprop(□ (∀ (x : Ty × PLoc), ⌜Ty.Endable D Δ (kill Γ Α) x.1 ∧ x.1.WellFormed D Δ⌝ →
      settledAfter (ended ι Γ Α) (shareIn ι x.1, x.2)) ∗ envOwnI GF D η ι ⟨l⟩) ⊢
      ∃ Zs, evFin Zs ∗ readyX (ended ι Γ Α) Zs (tick (killT (ended ι Γ Α)) (envOwnI GF D η ι ⟨l⟩)) :=
    (envOwnI_readyX (Q := fun τ => Ty.Endable D Δ (kill Γ Α) τ ∧ τ.WellFormed D Δ) (fun τ ℓ h => (intuitionistically_elim.trans (forall_elim (τ, ℓ))).trans (pure_imp_elim h))
      fun p hp => ⟨hend p.1 p.2 hp, hok.wf p.1 p.2 hp⟩).trans
      (exists_mono fun _ => sep_mono_right (only_mono (stable_tick (killT_infl _) envOwnI_stable)))
  have h₃ := clG_endLft (GF := GF) (ι := ι) (F := F) (Γ := kill Γ Α)
    (PL := iprop(envOwnI GF D η ι ⟨l⟩ ∗ J)) ts hA
  have h₄ : iprop(□ (∀ (x : Ty × Ty × PLoc), ⌜Ty.EndLifetimes D (kill Γ Α) x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ →
      leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2)) ∗ envOwnI GF D η ι ⟨l⟩) ⊢ envOwnI GF D η ι ⟨l'⟩ :=
    envOwnI_rel (R := fun τ τ' => Ty.EndLifetimes D (kill Γ Α) τ τ' ∧ τ.WellFormed D Δ)
      (fun τ τ' ℓ h => (intuitionistically_elim.trans (forall_elim (τ, τ', ℓ))).trans (pure_imp_elim h))
      (forall₂_and_wf hel fun x τ h => hok.wf x τ h)
  exact h₁.trans <| (clG_mono ((sep_assoc.mpr.trans (sep_mono_left h₂)).trans sep_exists_right.1)).trans <|
    (clGo_mono sep_exists_left.1).trans <| (clGo_exists clExists).trans <| exists_elim fun Zs =>
    (clG_open.2.trans (clG_endJX hno hJ Zs)).trans <|
    (BIUpdate.mono (h₃.trans <| (clG_mono (sep_assoc.mpr.trans (sep_mono_left h₄))).trans
      (reorg_done (X := envX η ⟨l'⟩ J) .refl))).trans BIUpdate.trans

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
    (clG_collapseK hmap heq hfr hfix).trans ?_
  iintro ⟨%hk, H⟩
  iapply (reorg_done (X := envX η (Env.substLifetimes σ ⟨l⟩) J) hk)
  simp only [envX, Env.substLifetimes]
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

end BorrowCheck.BL.RulesI
