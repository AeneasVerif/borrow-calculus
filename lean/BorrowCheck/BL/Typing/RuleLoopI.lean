module

public import BorrowCheck.BL.Typing.RuleCtlI
public import BorrowCheck.BL.Typing.RuleReorgI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: `Eval-Loop` from the invariant on, by Löb induction on PL's `wp_loop`. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS wp wpB wp_loop loopPost wpB_wand bupd_wp wp_wand)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI] {hD : D.WellFormed}
  {Δ : TyVarCtx}

/-- `Eval-Loop` from the invariant `Γ_f, Ω_f` on: each `continue 0` re-enters the invariant by a
    reorganisation; the other outcomes leave the loop. -/
theorem loopI_sound {Γ_f : LftCtx} {Ω_f : Env} {b : Block} {Out Out' : Set Outcome}
    (hbody : SemBI GF D hD Δ Γ_f Ω_f b Out)
    (hout : ∀ r' Γ' Ω', Outcome.state r' Γ' Ω' ∈ Out →
      r' ≠ .unit ∧ (r' = .continue 0 → SemReorgI GF D Δ Γ' Ω' Γ_f Ω_f))
    (hOut' : Out' = {o' | ∃ o ∈ Out, o.lift = some o'}) (hv : EnvInv D Δ Γ_f Ω_f)
    (hwfo : ∀ r' Γ' Ω', Outcome.state r' Γ' Ω' ∈ Out → Env.WellFormed D Δ Ω') :
    SemSI GF D hD Δ Γ_f Ω_f (.loop b) Out' := by
  intro E σ ι F J hA hJ _
  simp only [Statement.subst]
  have hloop : ∀ ι' : Interp CAtom, F.Keeps ι ι' →
      iprop(▷ ContractsI GF D hD) ∗ (plFrame D σ E Ω_f ∗ ClG ι' F Γ_f iprop(envOwnI GF D (envLoc E) ι' Ω_f ∗ J)) ⊢
        wp D (.loop (Block.subst σ b)) (postI GF D σ E F ι J Out') := by
    intro ι' hk
    iintro ⟨#HC, H⟩
    iloeb as IH generalizing %ι' %hk H
    iapply wp_loop
    iintro !>
    ihave Hwp := (hbody E σ ι' F J (hA.keeps hk) hJ hv) $$ [H]
    · isplitr
      · iexact HC
      · iexact H
    iapply wpB_wand $$ Hwp
    iintro %r Hr
    icases (show postI GF D σ E F ι' J Out r ⊢ iprop(∃ (Γ' : LftCtx) (Ω' : Env) (ι'' : Interp CAtom),
        ⌜Outcome.state r Γ' Ω' ∈ Out ∧ F.Keeps ι' ι'' ∧ EnvOk D Γ' Ω'⌝ ∗ plFrame D σ E Ω' ∗
          ClG ι'' F Γ' iprop(envOwnI GF D (envLoc E) ι'' Ω' ∗ J)) from .rfl) $$ Hr
      with ⟨%Γ', %Ω', %ι'', %⟨hm, hk', hvo⟩, HF, HCl⟩
    by_cases hr : r = .continue 0
    · subst hr
      have hre := (hout _ _ _ hm).2 rfl
      simp only [loopPost, ↓reduceIte]
      iapply bupd_wp
      ihave HF := plFrame_reorgI hre $$ HF
      imod (hre.2 (envLoc E) σ ι'' F J ((hA.keeps hk).keeps hk') hJ (hvo.inv (hwfo _ _ _ hm))) $$ HCl with ⟨%ι₃, %hk₃, HCl⟩
      imodintro
      iapply IH $$ %ι₃ %(hk.trans (hk'.trans hk₃))
      iframe HCl
      iexact HF
    · simp only [loopPost, hr, ↓reduceIte]
      have hne := (hout _ _ _ hm).1
      obtain ⟨res', hl⟩ : ∃ res', PL.liftResult r = some res' := by
        cases r with
        | unit => exact absurd rfl hne
        | «return» => exact ⟨_, rfl⟩
        | «break» m => cases m <;> exact ⟨_, rfl⟩
        | «continue» m =>
          cases m with
          | zero => exact absurd rfl hr
          | succ m => exact ⟨_, rfl⟩
      have hm' : Outcome.state res' Γ' Ω' ∈ Out' := by
        rw [hOut']
        refine ⟨_, hm, ?_⟩
        cases r with
        | unit => cases hl
        | «return» => cases hl; rfl
        | «break» m => cases m <;> cases hl <;> rfl
        | «continue» m => cases m with
          | zero => exact absurd rfl hr
          | succ m => cases hl; rfl
      iexists res'
      isplitr
      · ipureintro; exact hl
      iapply (postI_intro hm' (hk.trans hk') hvo)
      iframe
  exact hloop ι .refl

/-- What `Eval-Loop` needs of the clock to enter its invariant: a context with more lifetimes and constraints,
    the environment kept (the missing L5 rule). -/
def EnterLe (GF : BundledGFunctors) [PLHeapGS GF] [WpGS GF] (D : DeclCtx) [AdtsDecls D] [PLDecls D]
    [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
    [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
    [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI] (Δ : TyVarCtx) : Prop :=
  ∀ {Γ₁ Γ₂ : LftCtx} {Ω₁ : Env}, Γ₁.Le Γ₂ → Env.ValidLifetimes Γ₂ Ω₁ →
    ∀ (η : String → PLoc) (σ : Subst) (ι : Interp CAtom) (F : Iface) (J : tProp GF CI),
      AgreeI D Δ ι σ F → Adm F J →
      ClG ι F Γ₁ iprop(envOwnI GF D η ι Ω₁ ∗ J) ⊢ |==> ∃ ι', ⌜F.Keeps ι ι'⌝ ∗ ClG ι' F Γ₂ iprop(envOwnI GF D η ι' Ω₁ ∗ J)

theorem reorgI_enter (ts : TypeSound D) (hLe : EnterLe GF D Δ) {Γ Γ_f : LftCtx} {Ω Ω_f : Env}
    (hle : Γ.Le Γ_f) (hsub : Env.Subtype D Δ Γ Ω Ω_f) (hv : Env.ValidLifetimes Γ_f Ω_f) :
    SemReorgI GF D Δ Γ Ω Γ_f Ω_f := by
  obtain ⟨l⟩ := Ω
  obtain ⟨l'⟩ := Ω_f
  refine ⟨shapes_of_forall₂ (fun _ _ h => h.toShape.symm) (subtype_forall₂ hsub), fun η σ ι F J hA hJ hok => ?_⟩
  exact (clG_subtype ts hA).trans <| (clG_mono (sep_assoc.mpr.trans (sep_mono_left
    (envOwnI_rel (R := fun τ τ' => Subtype D Δ Γ ∅ τ τ' ∧ τ.WellFormed D Δ)
      (fun τ τ' ℓ h => (intuitionistically_elim.trans (forall_elim (τ, τ', ℓ))).trans
      (pure_imp_elim h)) (forall₂_and_wf (subtype_forall₂ hsub) fun x τ h => hok.wf x τ h))))).trans (hLe hle hv η σ ι F J hA hJ)

/-- `Eval-Loop`, given the clock's rule for entering a larger context (`EnterLe`). -/
theorem stmtI_loop (ts : TypeSound D) (hLe : EnterLe GF D Δ) {Γ : LftCtx} {Ω : Env} {s : Statement}
    {Out' : Set Outcome} {b : Block} {Γ_f : LftCtx} {Ω_f : Env} {Out : Set Outcome}
    (he : s = .loop b) (hle : Γ.Le Γ_f) (hsub : Env.Subtype D Δ Γ Ω Ω_f) (hv : Env.ValidLifetimes Γ_f Ω_f)
    (_ : EvalBlock D Δ Γ_f Ω_f b Out)
    (hout : ∀ r' Γ' Ω', Outcome.state r' Γ' Ω' ∈ Out →
      r' ≠ .unit ∧ (r' = .continue 0 → Γ'.Le Γ_f ∧ Env.Subtype D Δ Γ' Ω' Ω_f))
    (hOut' : Out' = {o' | ∃ o ∈ Out, o.lift = some o'}) (hbody : SemBI GF D hD Δ Γ_f Ω_f b Out)
    (hwfo : ∀ r' Γ' Ω', Outcome.state r' Γ' Ω' ∈ Out → Env.WellFormed D Δ Ω') :
    SemSI GF D hD Δ Γ Ω s Out' := by
  subst he
  intro E σ ι F J hA hJ hok
  have hl := loopI_sound hbody (fun r' Γ' Ω' hm => ⟨(hout r' Γ' Ω' hm).1, fun hr =>
    let ⟨hle', hsub'⟩ := (hout r' Γ' Ω' hm).2 hr; reorgI_enter ts hLe hle' hsub' hv⟩) hOut'
    ⟨hv, hsub.formed hD hok.2.1, Inv.envSubtype_wf hD hsub hok.2.2⟩ hwfo
  have hent := reorgI_enter (GF := GF) (D := D) ts hLe hle hsub hv
  iintro ⟨#HC, HF, HCl⟩
  ihave HF := plFrame_reorgI hent $$ HF
  iapply bupd_wp
  imod (hent.2 (envLoc E) σ ι F J hA hJ hok) $$ HCl with ⟨%ι₁, %hk, HCl⟩
  imodintro
  ihave Hwp := (hl E σ ι₁ F J (hA.keeps hk) hJ ⟨hv, hsub.formed hD hok.2.1, Inv.envSubtype_wf hD hsub hok.2.2⟩) $$ [HF HCl]
  · isplitr
    · iexact HC
    · iframe
  iapply wp_wand $$ Hwp
  iintro %r Hr
  iapply (postI_keeps hk le_rfl r)
  iexact Hr

/-- The clock enters a larger context of the same live lifetimes by constrain ticks. -/
theorem enterLe : EnterLe GF D Δ := by
  intro Γ₁ Γ₂ Ω₁ hle _ η _ ι F J _ hJ
  obtain ⟨l⟩ := Ω₁
  exact (clG_enter hle (Timed.stable_sep envOwnI_stable hJ.1)).trans
    ((BIUpdate.mono (reorg_done (X := envX η ⟨l⟩ J) .refl)).trans BIUpdate.trans)

/-- `Eval-Loop`, as stated. -/
theorem stmtI_loop' (ts : TypeSound D) {Γ : LftCtx} {Ω : Env} {s : Statement}
    {Out' : Set Outcome} {b : Block} {Γ_f : LftCtx} {Ω_f : Env} {Out : Set Outcome}
    (he : s = .loop b) (hle : Γ.Le Γ_f) (hsub : Env.Subtype D Δ Γ Ω Ω_f) (hv : Env.ValidLifetimes Γ_f Ω_f)
    (hb : EvalBlock D Δ Γ_f Ω_f b Out)
    (hout : ∀ r' Γ' Ω', Outcome.state r' Γ' Ω' ∈ Out →
      r' ≠ .unit ∧ (r' = .continue 0 → Γ'.Le Γ_f ∧ Env.Subtype D Δ Γ' Ω' Ω_f))
    (hOut' : Out' = {o' | ∃ o ∈ Out, o.lift = some o'}) (hbody : SemBI GF D hD Δ Γ_f Ω_f b Out)
    (hwfo : ∀ r' Γ' Ω', Outcome.state r' Γ' Ω' ∈ Out → Env.WellFormed D Δ Ω') :
    SemSI GF D hD Δ Γ Ω s Out' :=
  stmtI_loop ts enterLe he hle hsub hv hb hout hOut' hbody hwfo

end BorrowCheck.BL.RulesI
