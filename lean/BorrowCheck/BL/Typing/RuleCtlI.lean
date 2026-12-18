module

public import BorrowCheck.BL.Typing.RuleReorgI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: the control statements and the two block rules on the new stack. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS wp wpB wp_nop wp_return wp_break wp_continue wp_abort wpB_nil
  wpB_cons wp_wand bupd_wpB)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI] {hD : D.WellFormed}
  {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env} {s : Statement} {b : Block} {Out : Set Outcome}

theorem plFrame_reorgI {E : PL.Env} (h : SemReorgI GF D Δ Γ Ω Γ' Ω') :
    plFrame (GF := GF) D σ E Ω ⊢ plFrame D σ E Ω' :=
  plFrame_mono h.1

/-- A statement that ends at once with the result `r`, in the state it started from. -/
theorem stmtI_now {r : Result} (hs : s.subst σ = s) (hw : ∀ Φ : Result → IProp GF, Φ r ⊢ wp D s Φ)
    {E : PL.Env} {ι : Interp CAtom} {F : Iface} {J : tProp GF CI} (hok : EnvOk D Γ Ω) :
    iprop(▷ ContractsI GF D hD) ∗ plFrame D σ E Ω ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω ∗ J) ⊢
      wp D (s.subst σ) (postI GF D σ E F ι J {.state r Γ Ω}) := by
  rw [hs]
  exact sep_elim_right.trans ((postI_intro rfl .refl hok).trans (hw _))

theorem stmtI_abort (h₁ : s = .abort) (h₂ : Out = ∅) : SemSI GF D hD Δ Γ Ω s Out := by
  subst h₁ h₂
  intro E σ ι F J _ _ _
  simp only [Statement.subst]
  iintro _
  iapply wp_abort

theorem stmtI_nop (h₁ : s = .nop) (h₂ : Out = {.state .unit Γ Ω}) : SemSI GF D hD Δ Γ Ω s Out := by
  subst h₁ h₂
  exact fun _ _ _ _ _ _ _ hok => stmtI_now rfl (fun _ => wp_nop) hok.ok

theorem stmtI_return (h₁ : s = .return) (h₂ : Out = {.state .«return» Γ Ω}) : SemSI GF D hD Δ Γ Ω s Out := by
  subst h₁ h₂
  exact fun _ _ _ _ _ _ _ hok => stmtI_now rfl (fun _ => wp_return) hok.ok

theorem stmtI_break {n : Nat} (h₁ : s = .break n) (h₂ : Out = {.state (.break n) Γ Ω}) :
    SemSI GF D hD Δ Γ Ω s Out := by
  subst h₁ h₂
  exact fun _ _ _ _ _ _ _ hok => stmtI_now rfl (fun _ => wp_break) hok.ok

theorem stmtI_continue {n : Nat} (h₁ : s = .continue n) (h₂ : Out = {.state (.continue n) Γ Ω}) :
    SemSI GF D hD Δ Γ Ω s Out := by
  subst h₁ h₂
  exact fun _ _ _ _ _ _ _ hok => stmtI_now rfl (fun _ => wp_continue) hok.ok

theorem blockI_empty (h₁ : b = []) (hr : Reorg D Δ Γ Ω Γ' Ω') (h₂ : Out = {.state .unit Γ' Ω'})
    (hR : SemReorgI GF D Δ Γ Ω Γ' Ω') : SemBI GF D hD Δ Γ Ω b Out := by
  subst h₁ h₂
  intro E σ ι F J hA hJ hok
  simp only [Block.subst]
  iintro ⟨-, HF, HC⟩
  iapply bupd_wpB
  imod (hR.2 (envLoc E) σ ι F J hA hJ hok) $$ HC with ⟨%ι', %hk, HC⟩
  imodintro
  iapply wpB_nil
  iapply (postI_intro (Set.mem_singleton _) hk ⟨Inv.reorg_valid hr hok.1, Inv.reorg_formed hD hr hok.2.2⟩)
  isplitl [HF]
  · iapply (plFrame_reorgI hR)
    iexact HF
  · iexact HC

theorem blockI_seq {Out' : Set Outcome} {b_tail : Block} {cont : (o : Outcome) → o ∈ Out → Set Outcome}
    (h₁ : b = s :: b_tail) (hr : Reorg D Δ Γ Ω Γ' Ω') (_ : EvalStmt D Δ Γ' Ω' s Out)
    (_ : ∀ o (ho : o ∈ Out), ∀ Γ_o Ω_o, o = .state .unit Γ_o Ω_o → EvalBlock D Δ Γ_o Ω_o b_tail (cont o ho))
    (hk : ∀ o (ho : o ∈ Out), (∀ Γ_o Ω_o, o ≠ .state .unit Γ_o Ω_o) → cont o ho = {o})
    (hO : Out' = ⋃ (o) (ho : o ∈ Out), cont o ho) (hR : SemReorgI GF D Δ Γ Ω Γ' Ω')
    (hS : SemSI GF D hD Δ Γ' Ω' s Out) (hinv : Inv.OutInv (fun _ Ω => Env.WellFormed D Δ Ω) Out)
    (ih : ∀ o (ho : o ∈ Out), ∀ Γ_o Ω_o, o = .state .unit Γ_o Ω_o → SemBI GF D hD Δ Γ_o Ω_o b_tail (cont o ho)) :
    SemBI GF D hD Δ Γ Ω b Out' := by
  subst h₁ hO
  intro E σ ι F J hA hJ hok
  simp only [Block.subst]
  iintro ⟨#HC, HF, HCl⟩
  ihave HF := plFrame_reorgI hR $$ HF
  iapply bupd_wpB
  imod (hR.2 (envLoc E) σ ι F J hA hJ hok) $$ HCl with ⟨%ι₁, %hk₁, HCl⟩
  imodintro
  iapply wpB_cons
  ihave Hwp := (hS E σ ι₁ F J (hA.keeps hk₁) hJ ⟨Inv.reorg_valid hr hok.1, Inv.reorg_formed hD hr hok.2.2, Inv.reorg_wf hD hr hok.2.2⟩) $$ [HF HCl]
  · isplitr
    · iexact HC
    · isplitl [HF]
      · iexact HF
      · iexact HCl
  iapply wp_wand $$ Hwp
  iintro %r Hr
  icases (show postI GF D σ E F ι₁ J Out r ⊢ iprop(∃ (Γ' : LftCtx) (Ω' : Env) (ι' : Interp CAtom),
      ⌜Outcome.state r Γ' Ω' ∈ Out ∧ F.Keeps ι₁ ι' ∧ EnvOk D Γ' Ω'⌝ ∗ plFrame D σ E Ω' ∗
        ClG ι' F Γ' iprop(envOwnI GF D (envLoc E) ι' Ω' ∗ J)) from .rfl) $$ Hr with ⟨%Γo, %Ωo, %ι₂, %⟨hm, hk₂, hvo⟩, HF, HCl⟩
  by_cases hru : r = .unit
  · subst hru
    simp only [↓reduceIte]
    iapply (wpB_monoI fun res => postI_keeps (hk₁.trans hk₂)
      (Set.subset_iUnion₂ (s := cont) _ hm) res)
    iapply (ih _ hm Γo Ωo rfl E σ ι₂ F J ((hA.keeps hk₁).keeps hk₂) hJ (hvo.inv (hinv _ _ _ hm)))
    isplitr
    · iexact HC
    · isplitl [HF]
      · iexact HF
      · iexact HCl
  · simp only [hru, ↓reduceIte]
    have hc : cont _ hm = {.state r Γo Ωo} := hk _ hm fun Γ' Ω' e => hru (by cases e; rfl)
    have hmem : Outcome.state r Γo Ωo ∈ ⋃ (o) (ho : o ∈ Out), cont o ho :=
      Set.mem_iUnion₂.mpr ⟨_, hm, by rw [hc]; rfl⟩
    iapply (postI_intro hmem (hk₁.trans hk₂) hvo)
    isplitl [HF]
    · iexact HF
    · iexact HCl

end BorrowCheck.BL.RulesI
