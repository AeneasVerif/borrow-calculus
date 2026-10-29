module

public import BorrowCheck.BC.Proofs.ExtModeChange

@[expose] public section

/-!
# Lowering the mode of an extended step from a loan head

Lean-only: in `ext(Γ₀)`, an extended step in `shared-exists(ρ^?)` from a mutable loan
`mutl(β^?, X)` with `Γ₀ ⊢ ρ^? ≤ β^?`, or from a reserved borrow `&res(α^?, …)` with
`Γ₀ ⊢ ρ^? ≤ α^?`, is a step in `shared-exists(ρ'^?)` for every `Γ₀ ⊢ ρ'^? ≤ ρ^?`
(`ExtSubtype.lower_loanHead`).

The only rules reading the lifetime `ρ^?` of the mode beyond `strict(m)` and `is_shared(m)`
are the `-Exists` rules (`ρ^? ≤ ·` premises and the crossing modes) and the `-View` rules.
From such a head, the types reached through ExtSubtype-Trans chains keep a loan head
(`LowerLoanHead`), on which only the loan `-Exists` rules apply: their `ρ^? ≤ ·` premises
lower, and the crossing mode of Shared-ReservedLoan-Exists is at a dead lifetime, hence
equivalent at `ρ^?` and `ρ'^?`. When `ρ^?` is dead, so is `ρ'^?`, and the two modes are
equivalent (`ExtSubtype.sharedExists_equiv`).
-/

namespace BorrowCheck.BC

/-- Lean-only invariant: the head of a type reached in `shared-exists(ρ^?)` from a loan head
    whose lifetime is not dead. Proof-only. -/
private inductive LowerLoanHead (Γ : LftCtx) : Value → Prop where
  | mutLoan {v X : Value} {β : Option Lifetime} :
      v = .mutLoan β X → (LftDead Γ β → LowerLoanHead Γ X) → LowerLoanHead Γ v
  | resBorrow {v p f : Value} {α β : Option Lifetime} :
      v = .resBorrow α p β f → ¬ LftDead Γ α → LowerLoanHead Γ v
  | resLoan {v p c f : Value} {α β : Option Lifetime} :
      v = .resLoan α p c β f → LftDead Γ α → (LftDead Γ β → LowerLoanHead Γ f) →
        LowerLoanHead Γ v
  | shrLoan {v Y : Value} {α : Option Lifetime} :
      v = .shrLoan α Y → LowerLoanHead Γ Y → LowerLoanHead Γ v
  | bot {v τ : Value} : v = .bot τ → LowerLoanHead Γ v

/-- The head constructors allowed by `LowerLoanHead`. Proof-only. -/
private def Value.IsLowerHead : Value → Bool
  | .mutLoan .. => true
  | .resBorrow .. => true
  | .resLoan .. => true
  | .shrLoan .. => true
  | .bot _ => true
  | _ => false

namespace LowerLoanHead

variable {Γ : LftCtx}

private theorem shape {v : Value} (h : LowerLoanHead Γ v) : v.IsLowerHead = true := by
  cases h with
  | mutLoan he _ =>
    subst he
    rfl
  | resBorrow he _ =>
    subst he
    rfl
  | resLoan he _ _ =>
    subst he
    rfl
  | shrLoan he _ =>
    subst he
    rfl
  | bot he =>
    subst he
    rfl

private theorem mutLoan_inv {β : Option Lifetime} {X : Value}
    (h : LowerLoanHead Γ (.mutLoan β X)) : LftDead Γ β → LowerLoanHead Γ X := by
  cases h with
  | mutLoan he hX =>
    injection he with hβ hX'
    rw [LftVar.monadLift_inj] at hβ
    subst hβ hX'
    exact hX
  | resBorrow he _ => cases he
  | resLoan he _ _ => cases he
  | shrLoan he _ => cases he
  | bot he => cases he

private theorem resBorrow_inv {α β : Option Lifetime} {p f : Value}
    (h : LowerLoanHead Γ (.resBorrow α p β f)) : ¬ LftDead Γ α := by
  cases h with
  | resBorrow he hα =>
    injection he with hα' _ _ _
    rw [LftVar.monadLift_inj] at hα'
    subst hα'
    exact hα
  | mutLoan he _ => cases he
  | resLoan he _ _ => cases he
  | shrLoan he _ => cases he
  | bot he => cases he

private theorem resLoan_inv {α β : Option Lifetime} {p c f : Value}
    (h : LowerLoanHead Γ (.resLoan α p c β f)) :
    LftDead Γ α ∧ (LftDead Γ β → LowerLoanHead Γ f) := by
  cases h with
  | resLoan he hα hf =>
    injection he with hα' _ _ hβ' hf'
    rw [LftVar.monadLift_inj] at hα' hβ'
    subst hα' hβ' hf'
    exact ⟨hα, hf⟩
  | mutLoan he _ => cases he
  | resBorrow he _ => cases he
  | shrLoan he _ => cases he
  | bot he => cases he

private theorem shrLoan_inv {α : Option Lifetime} {Y : Value}
    (h : LowerLoanHead Γ (.shrLoan α Y)) : LowerLoanHead Γ Y := by
  cases h with
  | shrLoan he hY =>
    injection he with _ hY'
    subst hY'
    exact hY
  | mutLoan he _ => cases he
  | resBorrow he _ => cases he
  | resLoan he _ _ => cases he
  | bot he => cases he

end LowerLoanHead

/-- The modes in which `LowerLoanHead` is preserved: `shared-strict`, and `shared-exists(ρ^?)`
    with `ρ^?` not dead. Proof-only. -/
private def ShMode (Γ : LftCtx) (m : ExtSubtypeMode) : Prop :=
  m = .sharedStrict ∨ ∃ ρ, m = .sharedExists ρ ∧ ¬ LftDead Γ ρ

private theorem ShMode.strict {Γ Γ' : LftCtx} {m : ExtSubtypeMode} (h : ShMode Γ m) :
    ShMode Γ' m.strict := by
  rcases h with h | ⟨ρ, h, _⟩
  · subst h
    exact Or.inl rfl
  · subst h
    exact Or.inl rfl

private theorem ShMode.notDead {Γ : LftCtx} {ρ : Option Lifetime}
    (h : ShMode Γ (.sharedExists ρ)) : ¬ LftDead Γ ρ := by
  rcases h with h | ⟨ρ₀, h, hnd⟩
  · cases h
  · cases h
    exact hnd

/-- The lowered step: in `shared-exists(ρ^?)`, from a well-formed source in a plain context,
    the step holds in `shared-exists(ρ'^?)` for every `ρ'^? ≤ ρ^?`. Proof-only. -/
private def LowerOK (D : DeclCtx) (Δ : TyVarCtx) (Γ : ExtLftCtx) (Α : LftSet)
    (m : ExtSubtypeMode) (τ τ' : Value) : Prop :=
  ∀ ρ, m = .sharedExists ρ → Γ.Plain → τ.WellFormed D Δ → ∀ ρ', LftLe Γ.ctx ρ' ρ →
    ExtSubtype D Δ Γ Α (.sharedExists ρ') τ τ'

private theorem cross_of_le {Γ : LftCtx} {ρ α : Option Lifetime} (h : LftLe Γ ρ α) :
    ExtSubtypeMode.cross Γ (.sharedExists ρ) α = .sharedExists ρ := by
  simp only [ExtSubtypeMode.cross, if_pos h]

private theorem cross_dead {Γ : LftCtx} {ρ α : Option Lifetime} (hα : LftDead Γ α)
    (h : ¬ LftLe Γ ρ α) :
    ExtSubtypeMode.cross Γ (.sharedExists ρ) α = .sharedExists α := by
  simp only [ExtSubtypeMode.cross, if_neg h, if_pos (LftLe.deadLe hα)]

private theorem lowerHead_key {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (h : ExtSubtype D Δ Γ Α m τ τ') :
    LowerLoanHead Γ.ctx τ → ShMode Γ.ctx m →
      LowerLoanHead Γ.ctx τ' ∧ LowerOK D Δ Γ Α m τ τ' := by
  apply ExtSubtype.recSV
    (motive_1 := fun Γ Α m τ τ' _ => LowerLoanHead Γ.ctx τ → ShMode Γ.ctx m →
      LowerLoanHead Γ.ctx τ' ∧ LowerOK D Δ Γ Α m τ τ')
    (motive_2 := fun _ _ _ _ _ _ => True) (t := h)
  case literalValue | mutBorrow | shrBorrow | resBorrowRight | box | tuple | adt | cons
    | consAdt | adtStruct | symbolicElim | symbolicSubtype | ifThenElse | mutBorrowExists
    | sharedAdtStructView | sharedConsAdtView =>
    intros
    subst_vars
    exact absurd ‹LowerLoanHead _ _›.shape (by simp [Value.IsLowerHead])
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ hnf hL _
    subst he₀ he₁
    exact ⟨hL, fun _ _ _ _ _ _ => .refl rfl rfl hnf⟩
  case transRule =>
    intro _ _ _ _ _ _ h₀ _ ih₀ ih₁ hL hM
    obtain ⟨hL₁, hlow₀⟩ := ih₀ hL hM
    obtain ⟨hL₂, hlow₁⟩ := ih₁ hL₁ hM
    exact ⟨hL₂, fun ρ hm hP hw ρ' hρ' => .transRule (hlow₀ ρ hm hP.sealed hw ρ' hρ')
      (hlow₁ ρ hm hP.sealed (h₀.wf_fwd hD hw) ρ' hρ')⟩
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle hnf hp ih hL hM
    subst he₀ he₁
    refine ⟨.mutLoan rfl (fun hd => (ih (hL.mutLoan_inv (hd.leDead hle)) hM.strict).1), ?_⟩
    intro ρ hm _ _ ρ' _
    subst hm
    exact .mutLoan rfl rfl hle hnf hp
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle hge hnf hp hf _ _ hL _
    subst he₀ he₁
    refine ⟨.resBorrow rfl (fun hd => hL.resBorrow_inv (hd.leDead hle)), ?_⟩
    intro ρ hm _ _ ρ' _
    subst hm
    exact .resBorrow rfl rfl hle hge hnf hp hf
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ _ _ hdead _ hL _
    subst he₀
    exact absurd hdead hL.resBorrow_inv
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hge hle hnf hp hc hf _ _ ihf hL hM
    subst he₀ he₁
    obtain ⟨hdα, hfL⟩ := hL.resLoan_inv
    refine ⟨.resLoan rfl (hdα.leDead hge)
      (fun hd => (ihf (hfL (hd.leDead hle)) hM.strict).1), ?_⟩
    intro ρ hm _ _ ρ' _
    subst hm
    exact .resLoan rfl rfl hge hle hnf hp hc hf
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hdead hle hnf hcf hforget hf ihf hL hM
    subst he₀ he₁
    obtain ⟨_, hfL⟩ := hL.resLoan_inv
    refine ⟨.mutLoan rfl (fun hd => (ihf (hfL (hd.leDead hle)) hM.strict).1), ?_⟩
    intro ρ hm _ _ ρ' _
    subst hm
    exact .resLoanActivate rfl rfl (fun h => by cases h) hdead hle hnf hcf hforget hf
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hdead hnf hnfp hnfc hpc hcf hL _
    subst he₀ he₁
    refine ⟨.resLoan rfl hdead hL.mutLoan_inv, ?_⟩
    intro ρ hm _ _ ρ' _
    subst hm
    exact .resLoanDeadRight rfl rfl (fun h => by cases h) hdead hnf hnfp hnfc hpc hcf
  case shrLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle hnf _ ih hL hM
    subst he₀ he₁
    obtain ⟨hL', hlow⟩ := ih hL.shrLoan_inv hM
    exact ⟨.shrLoan rfl hL', fun ρ hm hP hw ρ' hρ' => .shrLoan rfl rfl hle hnf
      (hlow ρ hm (hP.restrict _) (Value.WellFormed.shrLoan_iff.mp hw).1 ρ' hρ')⟩
  case shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ hβ hle hnf _ ih hL hM
    subst he₀ he₁
    obtain ⟨hL', hlow⟩ := ih hL.shrLoan_inv hM
    exact ⟨hL', fun ρ hm hP hw ρ' hρ' => .shrLoanSubsumed rfl rfl (fun h => by cases h) hβ
      hle hnf (hlow ρ hm (hP.restrict _) (Value.WellFormed.shrLoan_iff.mp hw).1 ρ' hρ')⟩
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ hforget hc _ _ _
    subst he₁
    exact ⟨.bot rfl, fun _ _ _ _ _ _ => .bot he₀ rfl hforget hc (fun h => by cases h)⟩
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ hdead hp ih hL hM
    subst he₀ he₁
    refine ⟨(ih (hL.mutLoan_inv hdead) hM.strict).1, ?_⟩
    intro ρ hm _ _ ρ' _
    subst hm
    exact .mutLoanDeadLeft rfl rfl (fun h => by cases h) hdead hp
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ hdead _ ih hL hM
    subst he₀ he₁
    obtain ⟨hL', hlow⟩ := ih hL.shrLoan_inv hM
    exact ⟨hL', fun ρ hm hP hw ρ' hρ' => .shrLoanDeadLeft rfl rfl (fun h => by cases h) hdead
      (hlow ρ hm (hP.restrict _) (Value.WellFormed.shrLoan_iff.mp hw).1 ρ' hρ')⟩
  case mutLoanRight =>
    intro Γ _ _ _ _ α _ _ he₀ he₁ _ hnf hp hforget ih hL hM
    subst he₀ he₁
    refine ⟨.mutLoan rfl (fun hd => ?_), ?_⟩
    · have hk : (Γ.seal.kill α).ctx = Γ.ctx := LftCtx.kill_eq_of_dead hd
      rw [hk] at ih
      exact (ih hL hM.strict).1
    · intro ρ hm _ _ ρ' _
      subst hm
      exact .mutLoanRight rfl rfl (fun h => by cases h) hnf hp hforget
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf hp ih hL hM
    subst he₀ he₁
    refine ⟨.mutLoan rfl (fun _ => (ih hL hM.strict).1), ?_⟩
    intro ρ hm _ _ ρ' _
    subst hm
    exact .mutLoanSame rfl rfl hnf hp
  case shrLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf _ ih hL hM
    subst he₀ he₁
    obtain ⟨hL', hlow⟩ := ih hL hM
    exact ⟨.shrLoan rfl hL', fun ρ hm hP hw ρ' hρ' => .shrLoanRight rfl rfl hnf
      (hlow ρ hm (hP.restrict _) hw ρ' hρ')⟩
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hL _
    cases hL with
    | mutLoan he _ =>
      subst he
      simp [Value.replaceDead, Value.mapOptLifetimes] at hv₀
    | resBorrow he _ =>
      subst he
      simp [Value.replaceDead, Value.mapOptLifetimes] at hv₀
    | resLoan he _ _ =>
      subst he
      simp [Value.replaceDead, Value.mapOptLifetimes] at hv₀
    | shrLoan he _ =>
      subst he
      simp [Value.replaceDead, Value.mapOptLifetimes] at hv₀
    | bot he =>
      subst he
      simp [Value.replaceDead, Value.mapOptLifetimes] at hv₀
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hL hM
    subst he₀ he₁
    obtain ⟨hL', hlow⟩ := ih hL.shrLoan_inv hM
    exact ⟨hL', fun ρ hm hP hw ρ' hρ' => .sharedShrLoanLeft rfl rfl
      (ExtSubtypeMode.isShared_sharedExists ρ')
      (hlow ρ hm (hP.restrict _) (Value.WellFormed.shrLoan_iff.mp hw).1 ρ' hρ')⟩
  case sharedBot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ hc _ _
    subst he₁
    exact ⟨.bot rfl, fun _ _ _ _ ρ' _ =>
      .sharedBot he₀ rfl (ExtSubtypeMode.isShared_sharedExists ρ') hc⟩
  case sharedMutLoanRight =>
    intro Γ _ _ _ _ α _ _ he₀ he₁ hsh hnf hp ih hL _
    subst he₀ he₁
    refine ⟨.mutLoan rfl (fun hd => ?_), ?_⟩
    · have hk : (Γ.seal.kill α).ctx = Γ.ctx := LftCtx.kill_eq_of_dead hd
      rw [hk] at ih
      exact (ih hL (Or.inl rfl)).1
    · intro ρ _ _ _ ρ' _
      exact .sharedMutLoanRight rfl rfl (ExtSubtypeMode.isShared_sharedExists ρ') hnf hp
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hge hle hnf hp hc hf _ ihf hL _
    subst he₀ he₁
    obtain ⟨hdα, hfL⟩ := hL.resLoan_inv
    exact ⟨.resLoan rfl (hdα.leDead hge)
      (fun hd => (ihf (hfL (hd.leDead hle)) (Or.inl rfl)).1), fun _ _ _ _ ρ' _ =>
      .sharedResLoan rfl rfl (ExtSubtypeMode.isShared_sharedExists ρ') hge hle hnf hp hc hf⟩
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hdead hnf hpc hcf hL _
    subst he₀ he₁
    exact ⟨.mutLoan rfl hL.resLoan_inv.2, fun _ _ _ _ ρ' _ =>
      .sharedResLoanActivate rfl rfl (ExtSubtypeMode.isShared_sharedExists ρ') hdead hnf hpc
        hcf⟩
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle hnf hp _ _ hM
    subst he₀ he₁ hmρ
    have hnd := hM.notDead
    refine ⟨.mutLoan rfl (fun hd => absurd (hd.leDead hle) hnd), ?_⟩
    intro ρ₀ hm hP _ ρ' hρ'
    cases hm
    exact .sharedMutLoanExists rfl rfl rfl (.trans hρ' hle) ⟨hnf.1, hP.notForbidden _, hnf.2.2⟩
      hp
  case sharedResLoanExists =>
    intro Γ _ _ _ _ _ _ α' _ _ _ _ _ _ _ _ he₀ he₁ hmρ hge hle hnf hcp hc hf _ _ hL hM
    subst he₀ he₁ hmρ
    have hnd := hM.notDead
    have hdα' : LftDead Γ.ctx α' := hL.resLoan_inv.1.leDead hge
    refine ⟨.resLoan rfl hdα' (fun hd => absurd (hd.leDead hle) hnd), ?_⟩
    intro ρ₀ hm hP hw ρ' hρ'
    cases hm
    have hwc := (Value.WellFormed.resLoan_iff.mp hw).2.2.2.1
    refine .sharedResLoanExists rfl rfl rfl hge (.trans hρ' hle)
      ⟨hnf.1, hnf.2.1, hP.notForbidden _, hnf.2.2.2⟩ hcp ?_ hf
    rw [cross_dead hdα' (fun h => hnd (hdα'.leDead h))] at hc
    by_cases h : LftLe Γ.ctx ρ' α'
    · rw [cross_of_le h]
      exact hc.relax_mode hD hP
        (Or.inr (Or.inr ⟨_, _, rfl, rfl, ⟨.deadLe hdα', .deadLe (hdα'.leDead h)⟩⟩)) hwc
    · rw [cross_dead hdα' h]
      exact hc
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle hge hnf hcp hcf _ hM
    subst he₀ he₁ hmρ
    have hnd := hM.notDead
    refine ⟨.resBorrow rfl (fun hd => hnd (hd.leDead hle)), ?_⟩
    intro ρ₀ hm hP _ ρ' hρ'
    cases hm
    exact .sharedResBorrowExists rfl rfl rfl (.trans hρ' hle) hge
      ⟨hnf.1, hP.notForbidden _, hnf.2.2⟩ hcp hcf
  case covariant =>
    intros
    trivial
  case contravariant =>
    intros
    trivial
  case invariant =>
    intros
    trivial

/-- **Lowering the mode of an extended step from a loan head** (Lean-only): in `ext(Γ₀)`, a
    step in `shared-exists(ρ^?)` from a well-formed mutable loan `mutl(β^?, X)` with
    `Γ₀ ⊢ ρ^? ≤ β^?`, or reserved borrow `&res(α^?, τ_p, β^?, τ_f)` with `Γ₀ ⊢ ρ^? ≤ α^?`, is
    a step in `shared-exists(ρ'^?)` for `Γ₀ ⊢ ρ'^? ≤ ρ^?`. -/
theorem ExtSubtype.lower_loanHead {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ₀ : LftCtx} {ρ ρ' : Option Lifetime} {τ₀ τ : Value}
    (hτ₀ : (∃ (β : Option Lifetime) (X : Value), τ₀ = .mutLoan β X ∧
        (LftLe Γ₀ ρ β ∨ ¬ LftDead Γ₀ β)) ∨
      (∃ (α : Option Lifetime) (p : Value) (β : Option Lifetime) (f : Value),
        τ₀ = .resBorrow α p β f ∧ (LftLe Γ₀ ρ α ∨ ¬ LftDead Γ₀ α)))
    (hw : τ₀.WellFormed D Δ) (hle : LftLe Γ₀ ρ' ρ)
    (hs : ExtSubtype D Δ (.ext Γ₀) ∅ (.sharedExists ρ) τ₀ τ) :
    ExtSubtype D Δ (.ext Γ₀) ∅ (.sharedExists ρ') τ₀ τ := by
  by_cases hρ : LftDead Γ₀ ρ
  · exact ExtSubtype.sharedExists_equiv hD ⟨.deadLe hρ, .deadLe (hρ.leDead hle)⟩ hs hw
  · have hL : LowerLoanHead Γ₀ τ₀ := by
      rcases hτ₀ with ⟨β, X, rfl, hβ⟩ | ⟨α, p, β, f, rfl, hα⟩
      · refine .mutLoan rfl (fun hd => ?_)
        rcases hβ with hβ | hβ
        · exact absurd (hd.leDead hβ) hρ
        · exact absurd hd hβ
      · refine .resBorrow rfl (fun hd => ?_)
        rcases hα with hα | hα
        · exact hρ (hd.leDead hα)
        · exact hα hd
    exact (lowerHead_key hD hs hL (Or.inr ⟨ρ, rfl, hρ⟩)).2 ρ rfl ⟨rfl, rfl⟩ hw ρ' hle

end BorrowCheck.BC
