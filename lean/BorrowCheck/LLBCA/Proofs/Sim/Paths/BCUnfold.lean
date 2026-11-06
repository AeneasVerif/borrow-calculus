/-
  One-step unfoldings of the BC lifetime predicates.

  `BC.Value.AllValidLifetimes` and `BC.Value.AllLiveLifetimes` are inductive
  judgements whose lifetime metavariables are optional free lifetimes. The
  non-recursive `…Step` predicates below restate their inversion at a known head
  constructor by a plain `match` (a lifetime of the type must be free and valid,
  `BC.LftLiveOptV`): `hal.unfoldStep.1` and `.ofUnfoldStep ⟨…⟩` work at a known
  head.
-/
module

public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.Proofs.LftVar
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- One unfolding step of `BC.Value.AllValidLifetimes`. -/
def bcValidStep (Γ : LftCtx) : BC.Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => BC.Values.AllValidLifetimes Γ τs
  | .mutBorrow α τ_p τ_c =>
      BC.LftLiveOptV Γ α ∧
        BC.Value.AllValidLifetimes Γ τ_p ∧ BC.Value.AllValidLifetimes Γ τ_c
  | .shrBorrow α τ =>
      BC.LftLiveOptV Γ α ∧ BC.Value.AllValidLifetimes Γ τ
  | .mutLoan α τ =>
      BC.LftLiveOptV Γ α ∧ BC.Value.AllValidLifetimes Γ τ
  | .shrLoan α τ =>
      BC.LftLiveOptV Γ α ∧ BC.Value.AllValidLifetimes Γ τ
  | .resBorrow α τ_p β τ_f =>
      BC.LftLiveOptV Γ α ∧
      BC.LftLiveOptV Γ β ∧
        τ_p.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ
  | .resLoan α τ_p τ_c β τ_f =>
      BC.LftLiveOptV Γ α ∧
      BC.LftLiveOptV Γ β ∧
        τ_p.AllValidLifetimes Γ ∧ τ_c.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ
  | .box τ => BC.Value.AllValidLifetimes Γ τ
  | .adt _ αs τs =>
      (∀ α ∈ αs, BC.LftLiveOptV Γ α) ∧
        BC.Values.AllValidLifetimes Γ τs
  | .cons _ _ _ υs => BC.Values.AllValidLifetimes Γ υs
  | .bot _ => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.AllValidLifetimes Γ ∧ τ₁.AllValidLifetimes Γ
  | .fnPtr n C τs τ =>
      ∃ βs : List BC.Lifetime,
        BC.Fresh n βs (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).lifetimes) ∧
        BC.LftVarConstraint.AllValid (Γ.addLives βs)
          (BC.LftVarConstraint.openBody (βs.map some) C) ∧
        BC.Values.AllValidLifetimes (Γ.addLives βs) (τs.map (·.openBody (βs.map some))) ∧
        (τ.openBody (βs.map some)).AllValidLifetimes (Γ.addLives βs)

theorem bcValidStep_iff {Γ : LftCtx} {τ : BC.Value} :
    BC.Value.AllValidLifetimes Γ τ ↔ bcValidStep Γ τ := by
  constructor
  · intro h
    cases h with
    | lit heq => subst heq; trivial
    | var heq => subst heq; trivial
    | tuple heq h =>
      subst heq
      exact List.forall_mem_iff_forall_getElem.mpr h
    | mutBorrow heq hα hp hc =>
      subst heq
      exact ⟨⟨_, BC.LftVar.monadLift_eq_ofOpt _, hα⟩, hp, hc⟩
    | shrBorrow heq hα h =>
      subst heq
      exact ⟨⟨_, BC.LftVar.monadLift_eq_ofOpt _, hα⟩, h⟩
    | mutLoan heq hα h =>
      subst heq
      exact ⟨⟨_, BC.LftVar.monadLift_eq_ofOpt _, hα⟩, h⟩
    | shrLoan heq hα h =>
      subst heq
      exact ⟨⟨_, BC.LftVar.monadLift_eq_ofOpt _, hα⟩, h⟩
    | resBorrow heq hα hβ hp hf =>
      subst heq
      exact ⟨⟨_, BC.LftVar.monadLift_eq_ofOpt _, hα⟩,
        ⟨_, BC.LftVar.monadLift_eq_ofOpt _, hβ⟩, hp, hf⟩
    | resLoan heq hα hβ hp hc hf =>
      subst heq
      exact ⟨⟨_, BC.LftVar.monadLift_eq_ofOpt _, hα⟩,
        ⟨_, BC.LftVar.monadLift_eq_ofOpt _, hβ⟩, hp, hc, hf⟩
    | box heq h => subst heq; exact h
    | adt heq hαs hτs =>
      subst heq
      refine ⟨?_, List.forall_mem_iff_forall_getElem.mpr hτs⟩
      intro α hα
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact BC.LftLiveOptV_ofOpt.mpr (hαs i hi)
    | cons heq h =>
      subst heq
      exact List.forall_mem_iff_forall_getElem.mpr h
    | bot heq => subst heq; trivial
    | symbolic heq => subst heq; trivial
    | ifThenElse heq h₀ h₁ => subst heq; exact ⟨h₀, h₁⟩
    | fnPtr heq hfresh hC hτs hτ =>
      subst heq
      refine ⟨_, hfresh, hC, ?_, hτ⟩
      intro τ' hτ'
      obtain ⟨τ'', hτ'', rfl⟩ := List.mem_map.mp hτ'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ''
      exact hτs i hi
  · intro h
    cases τ with
    | lit τ_lit => exact .lit rfl
    | var a => exact .var rfl
    | tuple τs => exact .tuple rfl (List.forall_mem_iff_forall_getElem.mp h)
    | mutBorrow α τ_p τ_c =>
      obtain ⟨⟨a, rfl, hα⟩, hp, hc⟩ := h
      rw [← BC.LftVar.monadLift_eq_ofOpt]
      exact .mutBorrow rfl hα hp hc
    | shrBorrow α τ =>
      obtain ⟨⟨a, rfl, hα⟩, h⟩ := h
      rw [← BC.LftVar.monadLift_eq_ofOpt]
      exact .shrBorrow rfl hα h
    | mutLoan α τ =>
      obtain ⟨⟨a, rfl, hα⟩, h⟩ := h
      rw [← BC.LftVar.monadLift_eq_ofOpt]
      exact .mutLoan rfl hα h
    | shrLoan α τ =>
      obtain ⟨⟨a, rfl, hα⟩, h⟩ := h
      rw [← BC.LftVar.monadLift_eq_ofOpt]
      exact .shrLoan rfl hα h
    | resBorrow α τ_p β τ_f =>
      obtain ⟨⟨a, rfl, hα⟩, ⟨b, rfl, hβ⟩, hp, hf⟩ := h
      rw [← BC.LftVar.monadLift_eq_ofOpt, ← BC.LftVar.monadLift_eq_ofOpt]
      exact .resBorrow rfl hα hβ hp hf
    | resLoan α τ_p τ_c β τ_f =>
      obtain ⟨⟨a, rfl, hα⟩, ⟨b, rfl, hβ⟩, hp, hc, hf⟩ := h
      rw [← BC.LftVar.monadLift_eq_ofOpt, ← BC.LftVar.monadLift_eq_ofOpt]
      exact .resLoan rfl hα hβ hp hc hf
    | box τ => exact .box rfl h
    | adt T αs τs =>
      obtain ⟨hαs, hτs⟩ := h
      have hcl : ∀ α ∈ αs, ∃ a, α = BC.LftVar.ofOpt a := fun α hα =>
        let ⟨a, ha, _⟩ := hαs α hα
        ⟨a, ha⟩
      have hαs' : αs = (αs.map BC.LftVar.toFree?).map BC.LftVar.ofOpt := by
        rw [List.map_map]
        conv_lhs => rw [← List.map_id αs]
        apply List.map_congr_left
        intro α hα
        obtain ⟨a, rfl⟩ := hcl α hα
        simp
      rw [hαs']
      refine .adt rfl ?_ (List.forall_mem_iff_forall_getElem.mp hτs)
      intro i hi
      have hmem : αs[i]'(by simpa using hi) ∈ αs := List.getElem_mem _
      obtain ⟨a, ha, hlive⟩ := hαs _ hmem
      simp only [List.getElem_map, ha, BC.LftVar.toFree?_ofOpt]
      exact hlive
    | cons T m τs υs => exact .cons rfl (List.forall_mem_iff_forall_getElem.mp h)
    | bot τ => exact .bot rfl
    | symbolic s τ_lit => exact .symbolic rfl
    | ifThenElse s τ₀ τ₁ => exact .ifThenElse rfl h.1 h.2
    | fnPtr n C τs τ =>
      obtain ⟨βs, hfresh, hC, hτs, hτ⟩ := h
      exact .fnPtr rfl hfresh hC
        (fun i hi => hτs _ (List.mem_map_of_mem (List.getElem_mem hi))) hτ

theorem _root_.BorrowCheck.BC.Value.AllValidLifetimes.unfoldStep {Γ : LftCtx} {τ : BC.Value}
    (h : BC.Value.AllValidLifetimes Γ τ) : bcValidStep Γ τ :=
  bcValidStep_iff.mp h

theorem _root_.BorrowCheck.BC.Value.AllValidLifetimes.ofUnfoldStep {Γ : LftCtx} {τ : BC.Value}
    (h : bcValidStep Γ τ) : BC.Value.AllValidLifetimes Γ τ :=
  bcValidStep_iff.mpr h

/-- One unfolding step of `BC.Values.AllValidLifetimes`. -/
def bcValidsStep (Γ : LftCtx) : List BC.Value → Prop
  | [] => True
  | τ :: τs => BC.Value.AllValidLifetimes Γ τ ∧ BC.Values.AllValidLifetimes Γ τs

theorem bcValidsStep_iff {Γ : LftCtx} {τs : List BC.Value} :
    BC.Values.AllValidLifetimes Γ τs ↔ bcValidsStep Γ τs := by
  cases τs with
  | nil => simp [BC.Values.AllValidLifetimes, bcValidsStep]
  | cons τ τs => simp [BC.Values.AllValidLifetimes, bcValidsStep]

theorem _root_.BorrowCheck.BC.Values.AllValidLifetimes.unfoldStep {Γ : LftCtx}
    {τs : List BC.Value} (h : BC.Values.AllValidLifetimes Γ τs) : bcValidsStep Γ τs :=
  bcValidsStep_iff.mp h

theorem _root_.BorrowCheck.BC.Values.AllValidLifetimes.ofUnfoldStep {Γ : LftCtx}
    {τs : List BC.Value} (h : bcValidsStep Γ τs) : BC.Values.AllValidLifetimes Γ τs :=
  bcValidsStep_iff.mpr h

/-- One unfolding step of `BC.Value.AllLiveLifetimes`. -/
def bcLiveStep (Γ : LftCtx) : BC.Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => BC.Values.AllLiveLifetimes Γ τs
  | .mutBorrow α τ_p τ_c =>
      BC.LftLiveNonemptyV Γ α ∧ BC.Value.AllLiveLifetimes Γ τ_p ∧
        BC.Value.AllLiveLifetimes Γ τ_c
  | .shrBorrow α τ => BC.LftLiveNonemptyV Γ α ∧ BC.Value.AllLiveLifetimes Γ τ
  | .mutLoan α τ => BC.LftLiveNonemptyV Γ α ∧ BC.Value.AllLiveLifetimes Γ τ
  | .shrLoan α τ => BC.LftLiveNonemptyV Γ α ∧ BC.Value.AllLiveLifetimes Γ τ
  | .resBorrow α τ_p β τ_f =>
      BC.LftLiveNonemptyV Γ α ∧ BC.LftLiveNonemptyV Γ β ∧
        τ_p.AllLiveLifetimes Γ ∧ τ_f.AllLiveLifetimes Γ
  | .resLoan α τ_p τ_c β τ_f =>
      BC.LftLiveNonemptyV Γ α ∧ BC.LftLiveNonemptyV Γ β ∧
        τ_p.AllLiveLifetimes Γ ∧ τ_c.AllLiveLifetimes Γ ∧ τ_f.AllLiveLifetimes Γ
  | .box τ => BC.Value.AllLiveLifetimes Γ τ
  | .adt _ αs τs => (∀ α ∈ αs, BC.LftLiveNonemptyV Γ α) ∧ BC.Values.AllLiveLifetimes Γ τs
  | .cons _ _ _ υs => BC.Values.AllLiveLifetimes Γ υs
  | .bot _ => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.AllLiveLifetimes Γ ∧ τ₁.AllLiveLifetimes Γ
  | .fnPtr n C τs τ =>
      ∃ βs : List BC.Lifetime,
        BC.Fresh n βs (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).lifetimes) ∧
        BC.LftVarConstraint.AllLive (Γ.addLives βs)
          (BC.LftVarConstraint.openBody (βs.map some) C) ∧
        BC.Values.AllLiveLifetimes (Γ.addLives βs) (τs.map (·.openBody (βs.map some))) ∧
        (τ.openBody (βs.map some)).AllLiveLifetimes (Γ.addLives βs)

theorem bcLiveStep_iff {Γ : LftCtx} {τ : BC.Value} :
    BC.Value.AllLiveLifetimes Γ τ ↔ bcLiveStep Γ τ := by
  constructor
  · intro h
    cases h with
    | lit heq => subst heq; trivial
    | var heq => subst heq; trivial
    | tuple heq h =>
      subst heq
      exact List.forall_mem_iff_forall_getElem.mpr h
    | mutBorrow heq hα hp hc =>
      subst heq
      exact ⟨⟨_, BC.LftVar.monadLift_eq_ofOpt _, hα⟩, hp, hc⟩
    | shrBorrow heq hα h =>
      subst heq
      exact ⟨⟨_, BC.LftVar.monadLift_eq_ofOpt _, hα⟩, h⟩
    | mutLoan heq hα h =>
      subst heq
      exact ⟨⟨_, BC.LftVar.monadLift_eq_ofOpt _, hα⟩, h⟩
    | shrLoan heq hα h =>
      subst heq
      exact ⟨⟨_, BC.LftVar.monadLift_eq_ofOpt _, hα⟩, h⟩
    | resBorrow heq hα hβ hp hf =>
      subst heq
      exact ⟨⟨_, BC.LftVar.monadLift_eq_ofOpt _, hα⟩,
        ⟨_, BC.LftVar.monadLift_eq_ofOpt _, hβ⟩, hp, hf⟩
    | resLoan heq hα hβ hp hc hf =>
      subst heq
      exact ⟨⟨_, BC.LftVar.monadLift_eq_ofOpt _, hα⟩,
        ⟨_, BC.LftVar.monadLift_eq_ofOpt _, hβ⟩, hp, hc, hf⟩
    | box heq h => subst heq; exact h
    | adt heq hαs hτs =>
      subst heq
      refine ⟨?_, List.forall_mem_iff_forall_getElem.mpr hτs⟩
      intro α hα
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact BC.LftLiveNonemptyV_ofOpt.mpr (hαs i hi)
    | cons heq h =>
      subst heq
      exact List.forall_mem_iff_forall_getElem.mpr h
    | bot heq => subst heq; trivial
    | symbolic heq => subst heq; trivial
    | ifThenElse heq h₀ h₁ => subst heq; exact ⟨h₀, h₁⟩
    | fnPtr heq hfresh hC hτs hτ =>
      subst heq
      refine ⟨_, hfresh, hC, ?_, hτ⟩
      intro τ' hτ'
      obtain ⟨τ'', hτ'', rfl⟩ := List.mem_map.mp hτ'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ''
      exact hτs i hi
  · intro h
    cases τ with
    | lit τ_lit => exact .lit rfl
    | var a => exact .var rfl
    | tuple τs => exact .tuple rfl (List.forall_mem_iff_forall_getElem.mp h)
    | mutBorrow α τ_p τ_c =>
      obtain ⟨⟨a, rfl, hα⟩, hp, hc⟩ := h
      rw [← BC.LftVar.monadLift_eq_ofOpt]
      exact .mutBorrow rfl hα hp hc
    | shrBorrow α τ =>
      obtain ⟨⟨a, rfl, hα⟩, h⟩ := h
      rw [← BC.LftVar.monadLift_eq_ofOpt]
      exact .shrBorrow rfl hα h
    | mutLoan α τ =>
      obtain ⟨⟨a, rfl, hα⟩, h⟩ := h
      rw [← BC.LftVar.monadLift_eq_ofOpt]
      exact .mutLoan rfl hα h
    | shrLoan α τ =>
      obtain ⟨⟨a, rfl, hα⟩, h⟩ := h
      rw [← BC.LftVar.monadLift_eq_ofOpt]
      exact .shrLoan rfl hα h
    | resBorrow α τ_p β τ_f =>
      obtain ⟨⟨a, rfl, hα⟩, ⟨b, rfl, hβ⟩, hp, hf⟩ := h
      rw [← BC.LftVar.monadLift_eq_ofOpt, ← BC.LftVar.monadLift_eq_ofOpt]
      exact .resBorrow rfl hα hβ hp hf
    | resLoan α τ_p τ_c β τ_f =>
      obtain ⟨⟨a, rfl, hα⟩, ⟨b, rfl, hβ⟩, hp, hc, hf⟩ := h
      rw [← BC.LftVar.monadLift_eq_ofOpt, ← BC.LftVar.monadLift_eq_ofOpt]
      exact .resLoan rfl hα hβ hp hc hf
    | box τ => exact .box rfl h
    | adt T αs τs =>
      obtain ⟨hαs, hτs⟩ := h
      have hcl : ∀ α ∈ αs, ∃ a, α = BC.LftVar.ofOpt a := fun α hα =>
        let ⟨a, ha, _⟩ := hαs α hα
        ⟨a, ha⟩
      have hαs' : αs = (αs.map BC.LftVar.toFree?).map BC.LftVar.ofOpt := by
        rw [List.map_map]
        conv_lhs => rw [← List.map_id αs]
        apply List.map_congr_left
        intro α hα
        obtain ⟨a, rfl⟩ := hcl α hα
        simp
      rw [hαs']
      refine .adt rfl ?_ (List.forall_mem_iff_forall_getElem.mp hτs)
      intro i hi
      have hmem : αs[i]'(by simpa using hi) ∈ αs := List.getElem_mem _
      obtain ⟨a, ha, hlive⟩ := hαs _ hmem
      simp only [List.getElem_map, ha, BC.LftVar.toFree?_ofOpt]
      exact hlive
    | cons T m τs υs => exact .cons rfl (List.forall_mem_iff_forall_getElem.mp h)
    | bot τ => exact .bot rfl
    | symbolic s τ_lit => exact .symbolic rfl
    | ifThenElse s τ₀ τ₁ => exact .ifThenElse rfl h.1 h.2
    | fnPtr n C τs τ =>
      obtain ⟨βs, hfresh, hC, hτs, hτ⟩ := h
      exact .fnPtr rfl hfresh hC
        (fun i hi => hτs _ (List.mem_map_of_mem (List.getElem_mem hi))) hτ

theorem _root_.BorrowCheck.BC.Value.AllLiveLifetimes.unfoldStep {Γ : LftCtx} {τ : BC.Value}
    (h : BC.Value.AllLiveLifetimes Γ τ) : bcLiveStep Γ τ :=
  bcLiveStep_iff.mp h

theorem _root_.BorrowCheck.BC.Value.AllLiveLifetimes.ofUnfoldStep {Γ : LftCtx} {τ : BC.Value}
    (h : bcLiveStep Γ τ) : BC.Value.AllLiveLifetimes Γ τ :=
  bcLiveStep_iff.mpr h

end BorrowCheck.LLBCA

end
