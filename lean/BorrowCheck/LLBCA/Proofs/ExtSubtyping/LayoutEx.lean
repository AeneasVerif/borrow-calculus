/-
  BorrowCheck.LLBCA.Proofs.ExtSubtyping.LayoutEx — existential layout absorption at the
  endpoints of extended subtyping (B1b).

  `Γ ⊢ τ ≤ τ₁` and `τ₁ ≈ τ₂` (`≈` is `Value.LayoutEquivalent`) give some `τ' ≈ τ` with
  `Γ ⊢ τ' ≤ τ₂`, and `τ' = τ` when `τ` avoids the forbidden lifetimes of `Γ`
  (`LLBCA.ExtSubtype.layoutEx`, first conjunct); symmetrically on the left (second conjunct).
  No `no_forbidden` hypothesis is needed on the endpoint that changes: the rules that copy
  a component of one endpoint into the other (ExtSubtype-ReservedBorrow-Activate, …) change
  the copy on both sides. The equality clause is what the rules that pin an endpoint need
  (the fields of ExtSubtype-Adt-Struct / -Cons-Adt are fixed by the declaration); there the
  pinned endpoint avoids the forbidden lifetimes of the child context.
  Extended forgettability is invariant under layout changes (`LLBCA.ExtForgettable.layoutEx`).
  Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.LayoutTransport

@[expose] public section

namespace BorrowCheck.BC

variable {μ : LLBCA.ExtMode}

/-- The lifetimes of a component are lifetimes of the whole. -/
local macro "nf_sub" : tactic =>
  `(tactic| (intro x hx; simp only [Value.lifetimes, Finset.mem_union, hx, true_or, or_true]))

/-- Inclusion of the lifetimes of two types built from the same components. -/
local macro "lft_sub" : tactic =>
  `(tactic| (intro x hx; simp only [Value.lifetimes, Finset.mem_union] at hx ⊢; tauto))

/-- A component of a closed well-formed type is closed and well formed. -/
local macro "wfc " h:term : tactic =>
  `(tactic| exact Value.WellFormedL.toV $h (by lcv_close))

/-- A list of witnesses, one per index. -/
theorem List.exists_of_forall_lt {α : Type} {n : Nat} {P : Nat → α → Prop}
    (h : ∀ i, i < n → ∃ x, P i x) :
    ∃ xs : List α, xs.length = n ∧ ∀ i (hi : i < xs.length), P i xs[i] := by
  choose f hf using h
  refine ⟨List.ofFn fun i : Fin n => f i i.2, by simp, fun i hi => ?_⟩
  simp only [List.getElem_ofFn]
  exact hf i _

/-- Layout absorption on the left of a sealed derivation, by ExtSubtype-Trans. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.transLayoutLeft
    {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ₁ τ₂ : Value}
    (h : LLBCA.ExtSubtype μ D Δ Γ.seal Α m τ₁ τ) (he : Value.LayoutEquivalent D τ₁ τ₂)
    (hnf : Γ.NoForbidden τ₁) (hw₁ : τ₁.WellFormedV D Δ) (hw₂ : τ₂.WellFormedV D Δ) :
    LLBCA.ExtSubtype μ D Δ Γ Α m τ₂ τ :=
  .transRule (he.toExtSeal hD m Δ Γ.seal Α rfl rfl hw₁.closed hw₂.closed hw₁.toL hw₂.toL
    hnf.seal).2 h

/-- Layout absorption on the left for the variance-indexed judgement in a sealed context. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtypeV.layoutLeft_sealed
    {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {m : SubtypeMode} {p : Variance} {τ τ₁ τ₂ : Value}
    (h : LLBCA.ExtSubtypeV μ D Δ Γ.seal m p τ₁ τ) (he : Value.LayoutEquivalent D τ₁ τ₂)
    (hnf : Γ.seal.NoForbidden τ₁) (hw₁ : τ₁.WellFormedV D Δ) (hw₂ : τ₂.WellFormedV D Δ) :
    LLBCA.ExtSubtypeV μ D Δ Γ.seal m p τ₂ τ := by
  cases h with
  | covariant hs => exact .covariant (hs.layoutLeft_sealed hD rfl rfl he hnf hw₁ hw₂)
  | contravariant hs => exact .contravariant (hs.layoutRight_sealed hD rfl rfl he hnf hw₁ hw₂)
  | invariant hs hs' =>
      exact .invariant (hs.layoutLeft_sealed hD rfl rfl he hnf hw₁ hw₂)
        (hs'.layoutRight_sealed hD rfl rfl he hnf hw₁ hw₂)

namespace Value.LayoutEquivalent

variable {D : DeclCtx}

theorem var_inv {a : String} {w : Value} (h : LayoutEquivalent D (.var a) w) :
    w = .var a := by
  cases h with
  | refl he => exact he.symm
  | tuple he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he | resBorrow he
  | resLoan he | box he | adt he | cons he | bot he | fnPtr he | ifThenElse he => cases he

theorem fnPtr_head {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ w : Value}
    (h : LayoutEquivalent D (.fnPtr n C τs τ) w) : ∃ τs' τ', w = .fnPtr n C τs' τ' := by
  cases h with
  | refl he => exact ⟨τs, τ, he.symm⟩
  | fnPtr he hw => cases he; exact ⟨_, _, hw⟩
  | tuple he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he | resBorrow he
  | resLoan he | box he | adt he | cons he | bot he | ifThenElse he => cases he

end Value.LayoutEquivalent

/-- The existential layout absorption property of an extended derivation `Γ ⊢ τ ≤ τ₁`:
    on the right (first conjunct) and on the left (second conjunct). Proof-only. -/
def ExtLayoutEx (μ : LLBCA.ExtMode) (D : DeclCtx) (Δ : TyVarCtx) (Γ : ExtLftCtx) (Α : LftSet)
    (m : SubtypeMode)
    (τ τ₁ : Value) : Prop :=
  (∀ ⦃τ₂ : Value⦄, Value.LayoutEquivalent D τ₁ τ₂ → Γ.Tidy → τ₁.WellFormedV D Δ →
      τ₂.WellFormedV D Δ →
      ∃ τ', Value.LayoutEquivalent D τ τ' ∧ (Γ.NoForbidden τ → τ' = τ) ∧
        LLBCA.ExtSubtype μ D Δ Γ Α m τ' τ₂) ∧
  (∀ ⦃τ₂ : Value⦄, Value.LayoutEquivalent D τ τ₂ → Γ.Tidy → τ.WellFormedV D Δ →
      τ₂.WellFormedV D Δ →
      ∃ τ', Value.LayoutEquivalent D τ₁ τ' ∧ (Γ.NoForbidden τ₁ → τ' = τ₁) ∧
        LLBCA.ExtSubtype μ D Δ Γ Α m τ₂ τ')

open ExtLftCtx in
theorem ExtLftCtx.forgetKill_forbidden_sub (Γ : ExtLftCtx) (β : Option Lifetime) :
    (⟨(Γ.kill β).ctx, (Γ.kill β).hide, ∅, Γ.consumed ∪ Γ.reveal⟩ : ExtLftCtx).forbidden ⊆
      Γ.forbidden := by
  intro x hx
  simp only [ExtLftCtx.forbidden, ExtLftCtx.exists, ExtLftCtx.kill, Finset.mem_union,
    Finset.mem_inter, Finset.notMem_empty, or_false] at hx ⊢
  tauto

/-- Choose a layout variant of every field, with the equality clause, from per-field
    witnesses. -/
theorem Values.exists_layout_fields {D : DeclCtx} {us : List Value} {Γs : List ExtLftCtx}
    {Q : Nat → Value → Prop} (hlenΓ : Γs.length = us.length)
    (h : ∀ i (hi : i < us.length), ∃ x, Value.LayoutEquivalent D us[i] x ∧
      ((Γs[i]'(hlenΓ ▸ hi)).NoForbidden us[i] → x = us[i]) ∧ Q i x) :
    ∃ xs : List Value, ∃ hx : xs.length = us.length,
      (∀ i (hi : i < us.length), Value.LayoutEquivalent D us[i] (xs[i]'(hx ▸ hi))) ∧
      ((∀ i (hi : i < us.length), (Γs[i]'(hlenΓ ▸ hi)).NoForbidden us[i]) → xs = us) ∧
      ∀ i (hi : i < xs.length), Q i xs[i] := by
  obtain ⟨xs, hx, hp⟩ := List.exists_of_forall_lt (n := us.length)
    (P := fun i x => ∀ hi : i < us.length, Value.LayoutEquivalent D us[i] x ∧
      ((Γs[i]'(hlenΓ ▸ hi)).NoForbidden us[i] → x = us[i]) ∧ Q i x)
    fun i hi => by
      obtain ⟨x, hx⟩ := h i hi
      exact ⟨x, fun _ => hx⟩
  refine ⟨xs, hx, fun i hi => (hp i (hx ▸ hi) hi).1, fun hnf => ?_,
    fun i hi => (hp i hi (hx ▸ hi)).2.2⟩
  exact List.ext_getElem hx fun i h₁ h₂ => (hp i h₁ h₂).2.1 (hnf i h₂)

open ExtLftCtx

mutual

/-- **Existential layout absorption** at both endpoints of an extended derivation
    (`ExtLayoutEx`). -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.layoutEx
    {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ₁ : Value}
    (h : LLBCA.ExtSubtype μ D Δ Γ Α m τ τ₁) : ExtLayoutEx μ D Δ Γ Α m τ τ₁ := by
  match h with
  | .refl h₀ h₁ hnfτ =>
      subst h₀ h₁
      exact ⟨fun τ₂ he _ hw₁ hw₂ => ⟨_, .refl rfl, fun _ => rfl,
          .transLayoutRight hD (.refl rfl rfl hnfτ.seal) he hnfτ hw₁ hw₂⟩,
        fun τ₂ he _ hw hw₂ => ⟨_, .refl rfl, fun _ => rfl,
          .transLayoutLeft hD (.refl rfl rfl hnfτ.seal) he hnfτ hw hw₂⟩⟩
  | .literalValue h₀ h₁ =>
      subst h₀ h₁
      refine ⟨fun τ₂ he _ _ _ => ?_, fun τ₂ he _ _ _ => ?_⟩
      · rw [he.lit_inv]
        exact ⟨_, .refl rfl, fun _ => rfl, .literalValue rfl rfl⟩
      · rw [he.lit_inv]
        exact ⟨_, .refl rfl, fun _ => rfl, .literalValue rfl rfl⟩
  | .transRule h₀ h₁ =>
      have ih₀ := h₀.layoutEx hD
      have ih₁ := h₁.layoutEx hD
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · obtain ⟨M', eM, -, hM'⟩ := ih₁.1 he ht.toSeal hw₁ hw₂
        obtain ⟨τ', e, c, h'⟩ := ih₀.1 eM ht.toSeal (h₁.wellFormedV_bwd hD hw₁)
          (hM'.wellFormedV_bwd hD hw₂)
        exact ⟨τ', e, fun hnf => c hnf.seal, .transRule h' hM'⟩
      · obtain ⟨M', eM, -, hM'⟩ := ih₀.2 he ht.toSeal hw hw₂
        obtain ⟨τ', e, c, h'⟩ := ih₁.2 eM ht.toSeal (h₀.wellFormedV_fwd hD hw)
          (hM'.wellFormedV_fwd hD hw₂)
        exact ⟨τ', e, fun hnf => c hnf.seal, .transRule hM' h'⟩
  | .mutBorrow h₀ h₁ hle hnfαβ hp hc =>
      have ihp := hp.layoutEx hD
      have ihc := hc.layoutEx hD
      subst h₀ h₁
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hc₁ := hw₁.closed
        have hc₂ := hw₂.closed
        obtain ⟨p₂, c₂, rfl, ep, ec⟩ := he.mutBorrow_inv
        have hl₁ := Value.WellFormedL.mutBorrow_iff.mp hw₁.toL
        have hl₂ := Value.WellFormedL.mutBorrow_iff.mp hw₂.toL
        obtain ⟨p', ep', cp, hp'⟩ := ihp.2 ep ht.toSeal (by wfc hl₁.2.1) (by wfc hl₂.2.1)
        obtain ⟨c', ec', cc, hc'⟩ := ihc.1 ec (ht.sealIfDead _ _ _)
          (by wfc hl₁.2.2) (by wfc hl₂.2.2)
        refine ⟨_, .mutBorrow rfl rfl ep' ec', fun hnf => ?_,
          .mutBorrow rfl rfl hle hnfαβ hp' hc'⟩
        rw [cp (hnf.mono (by nf_sub)).seal, cc ((hnf.mono (by nf_sub)).sealIfDead _ _ _)]
      · have hc₁ := hw.closed
        have hc₂ := hw₂.closed
        obtain ⟨p₂, c₂, rfl, ep, ec⟩ := he.mutBorrow_inv
        have hl₁ := Value.WellFormedL.mutBorrow_iff.mp hw.toL
        have hl₂ := Value.WellFormedL.mutBorrow_iff.mp hw₂.toL
        obtain ⟨p', ep', cp, hp'⟩ := ihp.1 ep ht.toSeal (by wfc hl₁.2.1) (by wfc hl₂.2.1)
        obtain ⟨c', ec', cc, hc'⟩ := ihc.2 ec (ht.sealIfDead _ _ _)
          (by wfc hl₁.2.2) (by wfc hl₂.2.2)
        refine ⟨_, .mutBorrow rfl rfl ep' ec', fun hnf => ?_,
          .mutBorrow rfl rfl hle hnfαβ hp' hc'⟩
        rw [cp (hnf.mono (by nf_sub)).seal, cc ((hnf.mono (by nf_sub)).sealIfDead _ _ _)]
  | .shrBorrow h₀ h₁ hle hnfαβ hs =>
      have ih := hs.layoutEx hD
      subst h₀ h₁
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hc₁ := hw₁.closed
        have hc₂ := hw₂.closed
        obtain ⟨a₂, rfl, ea⟩ := he.shrBorrow_inv
        obtain ⟨a', ea', ca, ha'⟩ := ih.1 ea ht.toSeal
          (by wfc Value.WellFormedL.shrBorrow_iff.mp hw₁.toL)
          (by wfc Value.WellFormedL.shrBorrow_iff.mp hw₂.toL)
        refine ⟨_, .shrBorrow rfl rfl ea', fun hnf => ?_, .shrBorrow rfl rfl hle hnfαβ ha'⟩
        rw [ca (hnf.mono (by nf_sub)).seal]
      · have hc₁ := hw.closed
        have hc₂ := hw₂.closed
        obtain ⟨a₂, rfl, ea⟩ := he.shrBorrow_inv
        obtain ⟨a', ea', ca, ha'⟩ := ih.2 ea ht.toSeal
          (by wfc Value.WellFormedL.shrBorrow_iff.mp hw.toL)
          (by wfc Value.WellFormedL.shrBorrow_iff.mp hw₂.toL)
        refine ⟨_, .shrBorrow rfl rfl ea', fun hnf => ?_, .shrBorrow rfl rfl hle hnfαβ ha'⟩
        rw [ca (hnf.mono (by nf_sub)).seal]
  | .mutLoan h₀ h₁ hle hnfαβ hs =>
      have ih := hs.layoutEx hD
      subst h₀ h₁
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hc₁ := hw₁.closed
        have hc₂ := hw₂.closed
        obtain ⟨a₂, rfl, ea⟩ := he.mutLoan_inv
        obtain ⟨a', ea', ca, ha'⟩ := ih.1 ea ht.toSeal
          (by wfc Value.WellFormedL.mutLoan_iff.mp hw₁.toL)
          (by wfc Value.WellFormedL.mutLoan_iff.mp hw₂.toL)
        refine ⟨_, .mutLoan rfl rfl ea', fun hnf => ?_, .mutLoan rfl rfl hle hnfαβ ha'⟩
        rw [ca (hnf.mono (by nf_sub)).seal]
      · have hc₁ := hw.closed
        have hc₂ := hw₂.closed
        obtain ⟨a₂, rfl, ea⟩ := he.mutLoan_inv
        obtain ⟨a', ea', ca, ha'⟩ := ih.2 ea ht.toSeal
          (by wfc Value.WellFormedL.mutLoan_iff.mp hw.toL)
          (by wfc Value.WellFormedL.mutLoan_iff.mp hw₂.toL)
        refine ⟨_, .mutLoan rfl rfl ea', fun hnf => ?_, .mutLoan rfl rfl hle hnfαβ ha'⟩
        rw [ca (hnf.mono (by nf_sub)).seal]
  | .resBorrow h₀ h₁ ha hb hnfαβ hp hf =>
      have ihp := hp.layoutEx hD
      have ihf := hf.layoutEx hD
      subst h₀ h₁
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hc₁ := hw₁.closed
        have hc₂ := hw₂.closed
        obtain ⟨p₂, f₂, rfl, ep, ef⟩ := he.resBorrow_inv
        have hl₁ := Value.WellFormedL.resBorrow_iff.mp hw₁.toL
        have hl₂ := Value.WellFormedL.resBorrow_iff.mp hw₂.toL
        obtain ⟨p', ep', cp, hp'⟩ := ihp.1 ep ht.toSeal (by wfc hl₁.2.1) (by wfc hl₂.2.1)
        obtain ⟨f', ef', cf, hf'⟩ := ihf.2 ef ht.toSeal (by wfc hl₁.2.2) (by wfc hl₂.2.2)
        refine ⟨_, .resBorrow rfl rfl ep' ef', fun hnf => ?_,
          .resBorrow rfl rfl ha hb hnfαβ hp' hf'⟩
        rw [cp (hnf.mono (by nf_sub)).seal, cf (hnf.mono (by nf_sub)).seal]
      · have hc₁ := hw.closed
        have hc₂ := hw₂.closed
        obtain ⟨p₂, f₂, rfl, ep, ef⟩ := he.resBorrow_inv
        have hl₁ := Value.WellFormedL.resBorrow_iff.mp hw.toL
        have hl₂ := Value.WellFormedL.resBorrow_iff.mp hw₂.toL
        obtain ⟨p', ep', cp, hp'⟩ := ihp.2 ep ht.toSeal (by wfc hl₁.2.1) (by wfc hl₂.2.1)
        obtain ⟨f', ef', cf, hf'⟩ := ihf.1 ef ht.toSeal (by wfc hl₁.2.2) (by wfc hl₂.2.2)
        refine ⟨_, .resBorrow rfl rfl ep' ef', fun hnf => ?_,
          .resBorrow rfl rfl ha hb hnfαβ hp' hf'⟩
        rw [cp (hnf.mono (by nf_sub)).seal, cf (hnf.mono (by nf_sub)).seal]
  | @LLBCA.ExtSubtype.resBorrowActivate _ _ _ _ _ _ _ _ α β τ_p τ_f h₀ h₁ hm hd hnfβ =>
      subst h₀ h₁
      have hβs := hnfβ.mono (seal_forbidden_sub Γ)
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · obtain ⟨f₂, p₂, rfl, ef, ep⟩ := he.mutBorrow_inv
        by_cases hnf : Γ.NoForbidden (.resBorrow α τ_p β τ_f)
        · exact ⟨_, .refl rfl, fun _ => rfl, .transLayoutRight hD
            (.resBorrowActivate rfl rfl hm hd hβs) he (hnf.mono (by lft_sub)) hw₁ hw₂⟩
        · exact ⟨_, .resBorrow rfl rfl ep ef, fun h => absurd h hnf,
            .resBorrowActivate rfl rfl hm hd hnfβ⟩
      · obtain ⟨p₂, f₂, rfl, ep, ef⟩ := he.resBorrow_inv
        have hs₂ : LLBCA.ExtSubtype μ D Δ Γ.seal Α m _ _ :=
          .resBorrowActivate (τ_p := p₂) (τ_f := f₂) rfl rfl hm hd hβs
        have e₂ : Value.LayoutEquivalent D (.mutBorrow β f₂ p₂) (.mutBorrow β τ_f τ_p) :=
          (Value.LayoutEquivalent.mutBorrow rfl rfl ef ep).symm
        by_cases hnf : Γ.NoForbidden (.mutBorrow β τ_f τ_p)
        · exact ⟨_, .refl rfl, fun _ => rfl, .transLayoutRight hD hs₂ e₂
            ((e₂.noForbidden_iff Γ).mpr hnf) (hs₂.wellFormedV_fwd hD hw₂)
            (LLBCA.ExtSubtype.wellFormedV_fwd hD (μ := μ) (Α := Α)
              (.resBorrowActivate rfl rfl hm hd hnfβ) hw)⟩
        · exact ⟨_, e₂.symm, fun h => absurd h hnf, .resBorrowActivate rfl rfl hm hd hnfβ⟩
  | @LLBCA.ExtSubtype.resBorrowRight _ _ _ _ _ _ _ _ α β τ_p τ_f h₀ h₁ hnfαβ =>
      subst h₀ h₁
      have hαβs : Γ.seal.NotForbidden _ ∧ Γ.seal.NotForbidden _ :=
        ⟨hnfαβ.1.mono (seal_forbidden_sub Γ), hnfαβ.2.mono (seal_forbidden_sub Γ)⟩
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · obtain ⟨p₂, f₂, rfl, ep, ef⟩ := he.resBorrow_inv
        have hs₂ : LLBCA.ExtSubtype μ D Δ Γ.seal Α m _ _ :=
          .resBorrowRight (α := α) (β := β) (τ_p := p₂) (τ_f := f₂) rfl rfl hαβs
        have e₂ : Value.LayoutEquivalent D (.mutBorrow β f₂ p₂) (.mutBorrow β τ_f τ_p) :=
          (Value.LayoutEquivalent.mutBorrow rfl rfl ef ep).symm
        by_cases hnf : Γ.NoForbidden (.mutBorrow β τ_f τ_p)
        · exact ⟨_, .refl rfl, fun _ => rfl, .transLayoutLeft hD hs₂ e₂
            ((e₂.noForbidden_iff Γ).mpr hnf) (hs₂.wellFormedV_bwd hD hw₂)
            (LLBCA.ExtSubtype.wellFormedV_bwd hD (μ := μ) (Α := Α) (m := m)
              (.resBorrowRight rfl rfl hnfαβ) hw₁)⟩
        · exact ⟨_, e₂.symm, fun h => absurd h hnf, .resBorrowRight rfl rfl hnfαβ⟩
      · obtain ⟨f₂, p₂, rfl, ef, ep⟩ := he.mutBorrow_inv
        by_cases hnf : Γ.NoForbidden (.resBorrow α τ_p β τ_f)
        · have hs₂ : LLBCA.ExtSubtype μ D Δ Γ.seal Α m _ _ :=
            .resBorrowRight (α := α) (β := β) (τ_p := τ_p) (τ_f := τ_f) rfl rfl hαβs
          exact ⟨_, .refl rfl, fun _ => rfl, .transLayoutLeft hD hs₂ he
            (hnf.mono (by lft_sub)) hw hw₂⟩
        · exact ⟨_, .resBorrow rfl rfl ep ef, fun h => absurd h hnf,
            .resBorrowRight rfl rfl hnfαβ⟩
  | .resLoan h₀ h₁ ha hb hnfαβ hp hc hf =>
      have ihp := hp.layoutEx hD
      have ihc := hc.layoutEx hD
      have ihf := hf.layoutEx hD
      subst h₀ h₁
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hc₁ := hw₁.closed
        have hc₂ := hw₂.closed
        obtain ⟨p₂, c₂, f₂, rfl, ep, ec, ef⟩ := he.resLoan_inv
        have hl₁ := Value.WellFormedL.resLoan_iff.mp hw₁.toL
        have hl₂ := Value.WellFormedL.resLoan_iff.mp hw₂.toL
        obtain ⟨p', ep', cp, hp'⟩ := ihp.2 ep ht.toSeal (by wfc hl₁.2.2.1) (by wfc hl₂.2.2.1)
        obtain ⟨c', ec', cc, hc'⟩ := ihc.1 ec (ht.sealIfDead _ _ _)
          (by wfc hl₁.2.2.2.1) (by wfc hl₂.2.2.2.1)
        obtain ⟨f', ef', cf, hf'⟩ := ihf.1 ef ht.toSeal (by wfc hl₁.2.2.2.2)
          (by wfc hl₂.2.2.2.2)
        refine ⟨_, .resLoan rfl rfl ep' ec' ef', fun hnf => ?_,
          .resLoan rfl rfl ha hb hnfαβ hp' hc' hf'⟩
        rw [cp (hnf.mono (by nf_sub)).seal, cc ((hnf.mono (by nf_sub)).sealIfDead _ _ _),
          cf (hnf.mono (by nf_sub)).seal]
      · have hc₁ := hw.closed
        have hc₂ := hw₂.closed
        obtain ⟨p₂, c₂, f₂, rfl, ep, ec, ef⟩ := he.resLoan_inv
        have hl₁ := Value.WellFormedL.resLoan_iff.mp hw.toL
        have hl₂ := Value.WellFormedL.resLoan_iff.mp hw₂.toL
        obtain ⟨p', ep', cp, hp'⟩ := ihp.1 ep ht.toSeal (by wfc hl₁.2.2.1) (by wfc hl₂.2.2.1)
        obtain ⟨c', ec', cc, hc'⟩ := ihc.2 ec (ht.sealIfDead _ _ _)
          (by wfc hl₁.2.2.2.1) (by wfc hl₂.2.2.2.1)
        obtain ⟨f', ef', cf, hf'⟩ := ihf.2 ef ht.toSeal (by wfc hl₁.2.2.2.2)
          (by wfc hl₂.2.2.2.2)
        refine ⟨_, .resLoan rfl rfl ep' ec' ef', fun hnf => ?_,
          .resLoan rfl rfl ha hb hnfαβ hp' hc' hf'⟩
        rw [cp (hnf.mono (by nf_sub)).seal, cc ((hnf.mono (by nf_sub)).sealIfDead _ _ _),
          cf (hnf.mono (by nf_sub)).seal]
  | @LLBCA.ExtSubtype.resLoanActivate _ _ _ _ _ _ _ _ α β β' τ_p τ_c τ_f τ'_f h₀ h₁ hm hd hle
      hnfβ hcf hfg hf =>
      have ihf := hf.layoutEx hD
      have ihg := hfg.layoutEx hD
      subst h₀ h₁
      have hrule : LLBCA.ExtSubtype μ D Δ Γ Α m (.resLoan α τ_p τ_c β τ_f) (.mutLoan β' τ'_f) :=
        .resLoanActivate rfl rfl hm hd hle hnfβ hcf hfg hf
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hw := hrule.wellFormedV_bwd hD hw₁
        have hc₀ := hw.closed
        have hc₁ := hw₁.closed
        have hc₂ := hw₂.closed
        obtain ⟨f₂, rfl, ef⟩ := he.mutLoan_inv
        have hl := Value.WellFormedL.resLoan_iff.mp hw.toL
        obtain ⟨f', ef', cf, hf'⟩ := ihf.1 ef ht.toSeal
          (by wfc Value.WellFormedL.mutLoan_iff.mp hw₁.toL)
          (by wfc Value.WellFormedL.mutLoan_iff.mp hw₂.toL)
        have hwf' := hf'.wellFormedV_bwd hD (by wfc Value.WellFormedL.mutLoan_iff.mp hw₂.toL)
        refine ⟨_, .resLoan rfl rfl (.refl rfl) (.refl rfl) ef', fun hnf => ?_,
          .resLoanActivate rfl rfl hm hd hle hnfβ (hcf.trans (ef'.compatV hD hl.2.2.2.2 hwf'))
            hfg hf'⟩
        rw [cf (hnf.mono (by nf_sub)).seal]
      · have hc₀ := hw.closed
        have hc₂ := hw₂.closed
        obtain ⟨p₂, c₂, f₂, rfl, ep, ec, ef⟩ := he.resLoan_inv
        have hl := Value.WellFormedL.resLoan_iff.mp hw.toL
        have hl₂ := Value.WellFormedL.resLoan_iff.mp hw₂.toL
        obtain ⟨f', ef', cf, hf'⟩ := ihf.2 ef ht.toSeal (by wfc hl.2.2.2.2) (by wfc hl₂.2.2.2.2)
        have hmb : (Value.mutBorrow α τ_p τ_c).WellFormedV D Δ := by
          wfc Value.WellFormedL.mutBorrow_iff.mpr ⟨hl.1, hl.2.2.1, hl.2.2.2.1⟩
        have hmb₂ : (Value.mutBorrow α p₂ c₂).WellFormedV D Δ := by
          wfc Value.WellFormedL.mutBorrow_iff.mpr ⟨hl₂.1, hl₂.2.2.1, hl₂.2.2.2.1⟩
        have hcf₂ : Compat D c₂ f₂ :=
          (ec.compatV hD hl.2.2.2.1 (by wfc hl₂.2.2.2.1)).symm.trans
            (hcf.trans (ef.compatV hD hl.2.2.2.2 (by wfc hl₂.2.2.2.2)))
        refine ⟨_, .mutLoan rfl rfl ef', fun hnf => ?_,
          .resLoanActivate rfl rfl hm hd hle hnfβ hcf₂
            (ihg (.mutBorrow rfl rfl ep ec) ht hmb hmb₂) hf'⟩
        rw [cf (hnf.mono (by nf_sub)).seal]
  | @LLBCA.ExtSubtype.resLoanDeadRight _ _ _ _ _ _ _ _ α β τ_p τ_c τ_f h₀ h₁ hm hd hnfβ hnp hnc hpc
      hcf =>
      subst h₀ h₁
      have hrule : LLBCA.ExtSubtype μ D Δ Γ Α m (.mutLoan β τ_f) (.resLoan α τ_p τ_c β τ_f) :=
        .resLoanDeadRight rfl rfl hm hd hnfβ hnp hnc hpc hcf
      have hβs := hnfβ.mono (seal_forbidden_sub Γ)
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hc₂ := hw₂.closed
        obtain ⟨p₂, c₂, f₂, rfl, ep, ec, ef⟩ := he.resLoan_inv
        have hl₂ := Value.WellFormedL.resLoan_iff.mp hw₂.toL
        have hnp₂ := (ep.noForbidden_iff Γ).mp hnp
        have hnc₂ := (ec.noForbidden_iff Γ).mp hnc
        have hcf₂ : Compat D c₂ f₂ := hl₂.1.symm.trans hl₂.2.1
        have e₂ : Value.LayoutEquivalent D (.mutLoan β f₂) (.mutLoan β τ_f) :=
          (Value.LayoutEquivalent.mutLoan rfl rfl ef).symm
        by_cases hnf : Γ.NoForbidden (.mutLoan β τ_f)
        · have hs₂ : LLBCA.ExtSubtype μ D Δ Γ.seal Α m (.mutLoan β f₂) (.resLoan α p₂ c₂ β f₂) :=
            .resLoanDeadRight rfl rfl hm hd hβs hnp₂.seal hnc₂.seal hl₂.1 hcf₂
          exact ⟨_, .refl rfl, fun _ => rfl, .transLayoutLeft hD hs₂ e₂
            ((e₂.noForbidden_iff Γ).mpr hnf) (hs₂.wellFormedV_bwd hD hw₂)
            (hrule.wellFormedV_bwd hD hw₁)⟩
        · exact ⟨_, e₂.symm, fun h => absurd h hnf,
            .resLoanDeadRight rfl rfl hm hd hnfβ hnp₂ hnc₂ hl₂.1 hcf₂⟩
      · have hc₀ := hw.closed
        have hc₂ := hw₂.closed
        obtain ⟨f₂, rfl, ef⟩ := he.mutLoan_inv
        by_cases hnf : Γ.NoForbidden (.resLoan α τ_p τ_c β τ_f)
        · have hs : LLBCA.ExtSubtype μ D Δ Γ.seal Α m (.mutLoan β τ_f) (.resLoan α τ_p τ_c β τ_f) :=
            .resLoanDeadRight rfl rfl hm hd hβs hnp.seal hnc.seal hpc hcf
          exact ⟨_, .refl rfl, fun _ => rfl, .transLayoutLeft hD hs he
            (hnf.mono (by lft_sub)) hw hw₂⟩
        · exact ⟨_, .resLoan rfl rfl (.refl rfl) (.refl rfl) ef, fun h => absurd h hnf,
            .resLoanDeadRight rfl rfl hm hd hnfβ hnp hnc hpc (hcf.trans (ef.compatV hD
              (Value.WellFormedL.mutLoan_iff.mp hw.toL)
              (by wfc Value.WellFormedL.mutLoan_iff.mp hw₂.toL)))⟩
  | .shrLoan h₀ h₁ hle hnfαβ hs =>
      have ih := hs.layoutEx hD
      subst h₀ h₁
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hc₁ := hw₁.closed
        have hc₂ := hw₂.closed
        obtain ⟨a₂, rfl, ea⟩ := he.shrLoan_inv
        obtain ⟨a', ea', ca, ha'⟩ := ih.1 ea ht.toSeal
          (by wfc Value.WellFormedL.shrLoan_iff.mp hw₁.toL)
          (by wfc Value.WellFormedL.shrLoan_iff.mp hw₂.toL)
        refine ⟨_, .shrLoan rfl rfl ea', fun hnf => ?_, .shrLoan rfl rfl hle hnfαβ ha'⟩
        rw [ca (hnf.mono (by nf_sub)).seal]
      · have hc₁ := hw.closed
        have hc₂ := hw₂.closed
        obtain ⟨a₂, rfl, ea⟩ := he.shrLoan_inv
        obtain ⟨a', ea', ca, ha'⟩ := ih.2 ea ht.toSeal
          (by wfc Value.WellFormedL.shrLoan_iff.mp hw.toL)
          (by wfc Value.WellFormedL.shrLoan_iff.mp hw₂.toL)
        refine ⟨_, .shrLoan rfl rfl ea', fun hnf => ?_, .shrLoan rfl rfl hle hnfαβ ha'⟩
        rw [ca (hnf.mono (by nf_sub)).seal]
  | .shrLoanSubsumed h₀ h₁ hm hβ hle hnfαβ hs =>
      have ih := hs.layoutEx hD
      subst h₀ h₁
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · obtain ⟨a', ea', ca, ha'⟩ := ih.1 he ht.toSeal hw₁ hw₂
        refine ⟨_, .shrLoan rfl rfl ea', fun hnf => ?_,
          .shrLoanSubsumed rfl rfl hm hβ hle hnfαβ ha'⟩
        rw [ca (hnf.mono (by nf_sub)).seal]
      · have hc₁ := hw.closed
        have hc₂ := hw₂.closed
        obtain ⟨a₂, rfl, ea⟩ := he.shrLoan_inv
        obtain ⟨τ', e, c, h'⟩ := ih.2 ea ht.toSeal
          (by wfc Value.WellFormedL.shrLoan_iff.mp hw.toL)
          (by wfc Value.WellFormedL.shrLoan_iff.mp hw₂.toL)
        exact ⟨τ', e, fun hnf => c hnf.seal, .shrLoanSubsumed rfl rfl hm hβ hle hnfαβ h'⟩
  | .box h₀ h₁ hs =>
      have ih := hs.layoutEx hD
      subst h₀ h₁
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hc₁ := hw₁.closed
        have hc₂ := hw₂.closed
        obtain ⟨a₂, rfl, ea⟩ := he.box_inv
        obtain ⟨a', ea', ca, ha'⟩ := ih.1 ea ht
          (by wfc Value.WellFormedL.box_iff.mp hw₁.toL)
          (by wfc Value.WellFormedL.box_iff.mp hw₂.toL)
        refine ⟨_, .box rfl rfl ea', fun hnf => ?_, .box rfl rfl ha'⟩
        rw [ca (hnf.mono (by nf_sub))]
      · have hc₁ := hw.closed
        have hc₂ := hw₂.closed
        obtain ⟨a₂, rfl, ea⟩ := he.box_inv
        obtain ⟨a', ea', ca, ha'⟩ := ih.2 ea ht
          (by wfc Value.WellFormedL.box_iff.mp hw.toL)
          (by wfc Value.WellFormedL.box_iff.mp hw₂.toL)
        refine ⟨_, .box rfl rfl ea', fun hnf => ?_, .box rfl rfl ha'⟩
        rw [ca (hnf.mono (by nf_sub))]
  | .bot h₀ h₁ hf hc hm =>
      have ihf := hf.layoutEx hD
      subst h₀ h₁
      refine ⟨fun τ₂ he _ _ _ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · obtain ⟨b₂, rfl, hcb⟩ := he.bot_inv
        exact ⟨_, .refl rfl, fun _ => rfl, .bot rfl rfl hf (hcb.symm.trans hc) hm⟩
      · refine ⟨_, .refl rfl, fun _ => rfl, .bot rfl rfl (ihf he ht hw hw₂)
          (hc.trans (he.compatV hD hw.toL hw₂)) fun hfn => ?_⟩
        obtain ⟨x, rfl⟩ := hm hfn
        obtain ⟨x', rfl, -⟩ := he.bot_inv
        exact ⟨x', rfl⟩
  | .mutLoanDeadLeft h₀ h₁ hm hd hs =>
      have ih := hs.layoutEx hD
      subst h₀ h₁
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · obtain ⟨a', ea', ca, ha'⟩ := ih.1 he ht hw₁ hw₂
        refine ⟨_, .mutLoan rfl rfl ea', fun hnf => ?_, .mutLoanDeadLeft rfl rfl hm hd ha'⟩
        rw [ca (hnf.mono (by nf_sub))]
      · have hc₁ := hw.closed
        have hc₂ := hw₂.closed
        obtain ⟨a₂, rfl, ea⟩ := he.mutLoan_inv
        obtain ⟨τ', e, c, h'⟩ := ih.2 ea ht
          (by wfc Value.WellFormedL.mutLoan_iff.mp hw.toL)
          (by wfc Value.WellFormedL.mutLoan_iff.mp hw₂.toL)
        exact ⟨τ', e, c, .mutLoanDeadLeft rfl rfl hm hd h'⟩
  | .shrLoanDeadLeft h₀ h₁ hm hd hs =>
      have ih := hs.layoutEx hD
      subst h₀ h₁
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · obtain ⟨a', ea', ca, ha'⟩ := ih.1 he ht.toSeal hw₁ hw₂
        refine ⟨_, .shrLoan rfl rfl ea', fun hnf => ?_, .shrLoanDeadLeft rfl rfl hm hd ha'⟩
        rw [ca (hnf.mono (by nf_sub)).seal]
      · have hc₁ := hw.closed
        have hc₂ := hw₂.closed
        obtain ⟨a₂, rfl, ea⟩ := he.shrLoan_inv
        obtain ⟨τ', e, c, h'⟩ := ih.2 ea ht.toSeal
          (by wfc Value.WellFormedL.shrLoan_iff.mp hw.toL)
          (by wfc Value.WellFormedL.shrLoan_iff.mp hw₂.toL)
        exact ⟨τ', e, fun hnf => c hnf.seal, .shrLoanDeadLeft rfl rfl hm hd h'⟩
  | .mutLoanRight h₀ h₁ hm hnfα hs hf =>
      have ih := hs.layoutEx hD
      have ihf := hf.layoutEx hD
      subst h₀ h₁
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hc₁ := hw₁.closed
        have hc₂ := hw₂.closed
        obtain ⟨a₂, rfl, ea⟩ := he.mutLoan_inv
        have hwa₁ : _ := Value.WellFormedL.toV (Value.WellFormedL.mutLoan_iff.mp hw₁.toL)
          (by lcv_close)
        have hwa₂ : _ := Value.WellFormedL.toV (Value.WellFormedL.mutLoan_iff.mp hw₂.toL)
          (by lcv_close)
        obtain ⟨σ', eσ, cσ, hs'⟩ := ih.1 ea (ht.toSeal.kill _) hwa₁ hwa₂
        exact ⟨σ', eσ, fun hnf => cσ (hnf.of_forbidden_sub (forbidden_sealKill Γ _)),
          .mutLoanRight rfl rfl hm hnfα hs' (ihf eσ ht (hs.wellFormedV_bwd hD hwa₁)
            (hs'.wellFormedV_bwd hD hwa₂))⟩
      · obtain ⟨a', ea', ca, hs'⟩ := ih.2 he (ht.toSeal.kill _) hw hw₂
        refine ⟨_, .mutLoan rfl rfl ea', fun hnf => ?_,
          .mutLoanRight rfl rfl hm hnfα hs' (ihf he ht hw hw₂)⟩
        rw [ca ((hnf.mono (by nf_sub)).of_forbidden_sub (forbidden_sealKill Γ _))]
  | .mutLoanSame h₀ h₁ hnfα hs =>
      have ih := hs.layoutEx hD
      subst h₀ h₁
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hc₁ := hw₁.closed
        have hc₂ := hw₂.closed
        obtain ⟨a₂, rfl, ea⟩ := he.mutLoan_inv
        obtain ⟨σ', eσ, cσ, hs'⟩ := ih.1 ea ht.toSeal
          (by wfc Value.WellFormedL.mutLoan_iff.mp hw₁.toL)
          (by wfc Value.WellFormedL.mutLoan_iff.mp hw₂.toL)
        exact ⟨σ', eσ, fun hnf => cσ hnf.seal, .mutLoanSame rfl rfl hnfα hs'⟩
      · obtain ⟨a', ea', ca, hs'⟩ := ih.2 he ht.toSeal hw hw₂
        refine ⟨_, .mutLoan rfl rfl ea', fun hnf => ?_, .mutLoanSame rfl rfl hnfα hs'⟩
        rw [ca (hnf.mono (by nf_sub)).seal]
  | .shrLoanRight h₀ h₁ hnfα hs =>
      have ih := hs.layoutEx hD
      subst h₀ h₁
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hc₁ := hw₁.closed
        have hc₂ := hw₂.closed
        obtain ⟨a₂, rfl, ea⟩ := he.shrLoan_inv
        obtain ⟨σ', eσ, cσ, hs'⟩ := ih.1 ea ht.toSeal
          (by wfc Value.WellFormedL.shrLoan_iff.mp hw₁.toL)
          (by wfc Value.WellFormedL.shrLoan_iff.mp hw₂.toL)
        exact ⟨σ', eσ, fun hnf => cσ hnf.seal, .shrLoanRight rfl rfl hnfα hs'⟩
      · obtain ⟨a', ea', ca, hs'⟩ := ih.2 he ht.toSeal hw hw₂
        refine ⟨_, .shrLoan rfl rfl ea', fun hnf => ?_, .shrLoanRight rfl rfl hnfα hs'⟩
        rw [ca (hnf.mono (by nf_sub)).seal]
  | .adt h₀ h₁ hd hlenα hlenτ hα hnfα hnfτ hτ =>
      subst h₀ h₁
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hc₁ := hw₁.closed
        have hc₂ := hw₂.closed
        obtain ⟨ws, rfl, hlenw, hr⟩ := he.adt_inv
        have hl₁ := (Value.WellFormedL.adt_iff.mp hw₁.toL).2
        have hl₂ := (Value.WellFormedL.adt_iff.mp hw₂.toL).2
        refine ⟨_, .refl rfl, fun _ => rfl, .adt rfl rfl hd hlenα (hlenτ.trans hlenw) hα hnfα
          (fun j hj => ⟨(hnfτ j hj).1,
            ((hr j (hlenτ ▸ hj)).noForbidden_iff Γ).mp (hnfτ j hj).2⟩) fun j hj => ?_⟩
        have hj' : j < _ := hlenτ ▸ hj
        exact (hτ j hj).layoutRight_sealed hD (hr j hj') (hnfτ j hj).2.seal
          ((hl₁ _ (List.getElem_mem hj')).toV (by lcv_close))
          ((hl₂ _ (List.getElem_mem (hlenw ▸ hj'))).toV (by lcv_close))
      · have hc₁ := hw.closed
        have hc₂ := hw₂.closed
        obtain ⟨ws, rfl, hlenw, hr⟩ := he.adt_inv
        have hl₁ := (Value.WellFormedL.adt_iff.mp hw.toL).2
        have hl₂ := (Value.WellFormedL.adt_iff.mp hw₂.toL).2
        refine ⟨_, .refl rfl, fun _ => rfl, .adt rfl rfl hd hlenα (hlenw ▸ hlenτ) hα hnfα
          (fun j hj => ⟨((hr j (hlenw ▸ hj)).noForbidden_iff Γ).mp (hnfτ j (hlenw ▸ hj)).1,
            (hnfτ j (hlenw ▸ hj)).2⟩) fun j hj => ?_⟩
        have hj' : j < _ := hlenw ▸ hj
        exact (hτ j hj').layoutLeft_sealed hD (hr j hj') (hnfτ j hj').1.seal
          ((hl₁ _ (List.getElem_mem hj')).toV (by lcv_close))
          ((hl₂ _ (List.getElem_mem hj)).toV (by lcv_close))
  | .fnPtr hnf₀ hnf₁ hγ hΓ' hr₀ hr₁ hlen hβs hC' hΓ'' hδ hΓ''' hιs hι hC hsat hargs hret =>
      have hrule := LLBCA.ExtSubtype.fnPtr (Α := Α) (m := m) hnf₀ hnf₁ hγ hΓ' hr₀ hr₁ hlen hβs hC'
        hΓ'' hδ hΓ''' hιs hι hC hsat hargs hret
      refine ⟨fun τ₂ he ht hw₁ hw₂ =>
        ⟨_, .refl rfl, fun _ => rfl, hrule.layoutRight hD he ht hnf₁ hw₁ hw₂⟩,
        fun τ₂ he ht hw hw₂ => ?_⟩
      subst hΓ'
      have hseal : LLBCA.ExtSubtype μ D Δ Γ.seal Α m _ _ :=
        .fnPtr (hnf₀.of_forbidden_sub (seal_forbidden_sub Γ))
          (hnf₁.of_forbidden_sub (seal_forbidden_sub Γ)) (by rwa [ht.seal_lifetimes])
          (by rw [seal_seal]) hr₀ hr₁ hlen hβs hC' hΓ'' hδ hΓ''' hιs hι hC hsat hargs hret
      exact ⟨_, .refl rfl, fun _ => rfl, .transLayoutLeft hD hseal he hnf₀ hw hw₂⟩
  | .symbolicElim h₀ h₁ hm =>
      subst h₀ h₁
      refine ⟨fun τ₂ he _ _ _ => ?_, fun τ₂ he _ _ _ => ?_⟩
      · rw [he.lit_inv]
        exact ⟨_, .refl rfl, fun _ => rfl, .symbolicElim rfl rfl hm⟩
      · rw [he.symbolic_inv]
        exact ⟨_, .refl rfl, fun _ => rfl, .symbolicElim rfl rfl hm⟩
  | .symbolicSubtype h₀ h₁ hm hs =>
      subst h₀ h₁
      refine ⟨fun τ₂ he _ _ _ => ?_, fun τ₂ he _ _ _ => ?_⟩
      · rw [he.symbolic_inv]
        exact ⟨_, .refl rfl, fun _ => rfl, .symbolicSubtype rfl rfl hm hs⟩
      · rw [he.symbolic_inv]
        exact ⟨_, .refl rfl, fun _ => rfl, .symbolicSubtype rfl rfl hm hs⟩
  | .ifThenElse h₀ h₁ hs₀ hs₁ =>
      have ih₀ := hs₀.layoutEx hD
      have ih₁ := hs₁.layoutEx hD
      subst h₀ h₁
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hc₁ := hw₁.closed
        have hc₂ := hw₂.closed
        obtain ⟨a₂, b₂, rfl, ea, eb⟩ := he.ifThenElse_inv
        have hl₁ := Value.WellFormedL.ifThenElse_iff.mp hw₁.toL
        have hl₂ := Value.WellFormedL.ifThenElse_iff.mp hw₂.toL
        obtain ⟨a', ea', ca, ha'⟩ := ih₀.1 ea ht (by wfc hl₁.2.1) (by wfc hl₂.2.1)
        obtain ⟨b', eb', cb, hb'⟩ := ih₁.1 eb ht (by wfc hl₁.2.2) (by wfc hl₂.2.2)
        refine ⟨_, .ifThenElse rfl rfl ea' eb', fun hnf => ?_, .ifThenElse rfl rfl ha' hb'⟩
        rw [ca (hnf.mono (by nf_sub)), cb (hnf.mono (by nf_sub))]
      · have hc₁ := hw.closed
        have hc₂ := hw₂.closed
        obtain ⟨a₂, b₂, rfl, ea, eb⟩ := he.ifThenElse_inv
        have hl₁ := Value.WellFormedL.ifThenElse_iff.mp hw.toL
        have hl₂ := Value.WellFormedL.ifThenElse_iff.mp hw₂.toL
        obtain ⟨a', ea', ca, ha'⟩ := ih₀.2 ea ht (by wfc hl₁.2.1) (by wfc hl₂.2.1)
        obtain ⟨b', eb', cb, hb'⟩ := ih₁.2 eb ht (by wfc hl₁.2.2) (by wfc hl₂.2.2)
        refine ⟨_, .ifThenElse rfl rfl ea' eb', fun hnf => ?_, .ifThenElse rfl rfl ha' hb'⟩
        rw [ca (hnf.mono (by nf_sub)), cb (hnf.mono (by nf_sub))]
  | .sharedShrLoanLeft hm h₀ h₁ hs =>
      have ih := hs.layoutEx hD
      subst h₀ h₁
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · obtain ⟨a', ea', ca, ha'⟩ := ih.1 he ht.toSeal hw₁ hw₂
        refine ⟨_, .shrLoan rfl rfl ea', fun hnf => ?_, .sharedShrLoanLeft hm rfl rfl ha'⟩
        rw [ca (hnf.mono (by nf_sub)).seal]
      · have hc₁ := hw.closed
        have hc₂ := hw₂.closed
        obtain ⟨a₂, rfl, ea⟩ := he.shrLoan_inv
        obtain ⟨τ', e, c, h'⟩ := ih.2 ea ht.toSeal
          (by wfc Value.WellFormedL.shrLoan_iff.mp hw.toL)
          (by wfc Value.WellFormedL.shrLoan_iff.mp hw₂.toL)
        exact ⟨τ', e, fun hnf => c hnf.seal, .sharedShrLoanLeft hm rfl rfl h'⟩
  | .sharedBot hm h₀ h₁ hc =>
      subst h₀ h₁
      refine ⟨fun τ₂ he _ _ _ => ?_, fun τ₂ he _ hw hw₂ => ?_⟩
      · obtain ⟨b₂, rfl, hcb⟩ := he.bot_inv
        exact ⟨_, .refl rfl, fun _ => rfl, .sharedBot hm rfl rfl (hc.trans hcb)⟩
      · exact ⟨_, .refl rfl, fun _ => rfl,
          .sharedBot hm rfl rfl ((he.compatV hD hw.toL hw₂).symm.trans hc)⟩
  | .sharedMutLoanRight hm h₀ h₁ hnfα hs =>
      have ih := hs.layoutEx hD
      subst h₀ h₁
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hc₁ := hw₁.closed
        have hc₂ := hw₂.closed
        obtain ⟨a₂, rfl, ea⟩ := he.mutLoan_inv
        obtain ⟨σ', eσ, cσ, hs'⟩ := ih.1 ea (ht.toSeal.kill _)
          (by wfc Value.WellFormedL.mutLoan_iff.mp hw₁.toL)
          (by wfc Value.WellFormedL.mutLoan_iff.mp hw₂.toL)
        exact ⟨σ', eσ, fun hnf => cσ (hnf.of_forbidden_sub (forbidden_sealKill Γ _)),
          .sharedMutLoanRight hm rfl rfl hnfα hs'⟩
      · obtain ⟨a', ea', ca, hs'⟩ := ih.2 he (ht.toSeal.kill _) hw hw₂
        refine ⟨_, .mutLoan rfl rfl ea', fun hnf => ?_,
          .sharedMutLoanRight hm rfl rfl hnfα hs'⟩
        rw [ca ((hnf.mono (by nf_sub)).of_forbidden_sub (forbidden_sealKill Γ _))]
  | .sharedResLoan hm h₀ h₁ ha hb hnfαβ hcp hc hf =>
      have ihc := hc.layoutEx hD
      have ihf := hf.layoutEx hD
      subst h₀ h₁
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hc₁ := hw₁.closed
        have hc₂ := hw₂.closed
        obtain ⟨p₂, c₂, f₂, rfl, ep, ec, ef⟩ := he.resLoan_inv
        have hl₁ := Value.WellFormedL.resLoan_iff.mp hw₁.toL
        have hl₂ := Value.WellFormedL.resLoan_iff.mp hw₂.toL
        obtain ⟨c', ec', cc, hc'⟩ := ihc.1 ec (ht.sealIfDead _ _ _)
          (by wfc hl₁.2.2.2.1) (by wfc hl₂.2.2.2.1)
        obtain ⟨f', ef', cf, hf'⟩ := ihf.1 ef ht.toSeal (by wfc hl₁.2.2.2.2)
          (by wfc hl₂.2.2.2.2)
        refine ⟨_, .resLoan rfl rfl (.refl rfl) ec' ef', fun hnf => ?_,
          .sharedResLoan hm rfl rfl ha hb hnfαβ
            (hcp.trans (ep.compatV hD hl₁.2.2.1 (by wfc hl₂.2.2.1))) hc' hf'⟩
        rw [cc ((hnf.mono (by nf_sub)).sealIfDead _ _ _), cf (hnf.mono (by nf_sub)).seal]
      · have hc₁ := hw.closed
        have hc₂ := hw₂.closed
        obtain ⟨p₂, c₂, f₂, rfl, ep, ec, ef⟩ := he.resLoan_inv
        have hl₁ := Value.WellFormedL.resLoan_iff.mp hw.toL
        have hl₂ := Value.WellFormedL.resLoan_iff.mp hw₂.toL
        obtain ⟨c', ec', cc, hc'⟩ := ihc.2 ec (ht.sealIfDead _ _ _)
          (by wfc hl₁.2.2.2.1) (by wfc hl₂.2.2.2.1)
        obtain ⟨f', ef', cf, hf'⟩ := ihf.2 ef ht.toSeal (by wfc hl₁.2.2.2.2)
          (by wfc hl₂.2.2.2.2)
        refine ⟨_, .resLoan rfl rfl (.refl rfl) ec' ef', fun hnf => ?_,
          .sharedResLoan hm rfl rfl ha hb hnfαβ
            ((ep.compatV hD hl₁.2.2.1 (by wfc hl₂.2.2.1)).symm.trans hcp) hc' hf'⟩
        rw [cc ((hnf.mono (by nf_sub)).sealIfDead _ _ _), cf (hnf.mono (by nf_sub)).seal]
  | @LLBCA.ExtSubtype.sharedResLoanActivate _ _ _ _ _ _ _ _ α β τ_p τ_c τ_f hm h₀ h₁ hd hnfβ hpc
      hcf =>
      subst h₀ h₁
      have hβs := hnfβ.mono (seal_forbidden_sub Γ)
      have hrule : LLBCA.ExtSubtype μ D Δ Γ Α m (.resLoan α τ_p τ_c β τ_f) (.mutLoan β τ_f) :=
        .sharedResLoanActivate hm rfl rfl hd hnfβ hpc hcf
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hc₁ := hw₁.closed
        have hc₂ := hw₂.closed
        obtain ⟨f₂, rfl, ef⟩ := he.mutLoan_inv
        by_cases hnf : Γ.NoForbidden (.resLoan α τ_p τ_c β τ_f)
        · exact ⟨_, .refl rfl, fun _ => rfl, .transLayoutRight hD
            (.sharedResLoanActivate hm rfl rfl hd hβs hpc hcf) he (hnf.mono (by lft_sub))
            hw₁ hw₂⟩
        · exact ⟨_, .resLoan rfl rfl (.refl rfl) (.refl rfl) ef, fun h => absurd h hnf,
            .sharedResLoanActivate hm rfl rfl hd hnfβ hpc (hcf.trans (ef.compatV hD
              (Value.WellFormedL.mutLoan_iff.mp hw₁.toL)
              (by wfc Value.WellFormedL.mutLoan_iff.mp hw₂.toL)))⟩
      · have hc₂ := hw₂.closed
        obtain ⟨p₂, c₂, f₂, rfl, ep, ec, ef⟩ := he.resLoan_inv
        have hl₂ := Value.WellFormedL.resLoan_iff.mp hw₂.toL
        have hcf₂ : Compat D c₂ f₂ := hl₂.1.symm.trans hl₂.2.1
        have e₂ : Value.LayoutEquivalent D (.mutLoan β f₂) (.mutLoan β τ_f) :=
          (Value.LayoutEquivalent.mutLoan rfl rfl ef).symm
        by_cases hnf : Γ.NoForbidden (.mutLoan β τ_f)
        · have hs₂ : LLBCA.ExtSubtype μ D Δ Γ.seal Α m (.resLoan α p₂ c₂ β f₂) (.mutLoan β f₂) :=
            .sharedResLoanActivate hm rfl rfl hd hβs hl₂.1 hcf₂
          exact ⟨_, .refl rfl, fun _ => rfl, .transLayoutRight hD hs₂ e₂
            ((e₂.noForbidden_iff Γ).mpr hnf) (hs₂.wellFormedV_fwd hD hw₂)
            (hrule.wellFormedV_fwd hD hw)⟩
        · exact ⟨_, e₂.symm, fun h => absurd h hnf,
            .sharedResLoanActivate hm rfl rfl hd hnfβ hl₂.1 hcf₂⟩
  | @LLBCA.ExtSubtype.tuple _ _ _ _ _ _ _ _ τs τs' Γs h₀ h₁ hlen hsplit hlenΓ hall =>
      have ih := fun i hi => (hall i hi).layoutEx hD
      subst h₀ h₁
      have hnfi : ∀ {us : List Value}, Γ.NoForbidden (.tuple us) → ∀ i (hi : i < us.length)
          (hiΓ : i < Γs.length), Γs[i].NoForbidden us[i] := fun hnf i hi hiΓ =>
        (hnf.mono fun x hx => by
            simp only [Value.lifetimes]
            exact Values.mem_foldl_lifetimes_iff.mpr
              (Or.inr ⟨_, List.getElem_mem hi, hx⟩)).of_forbidden_sub
          (Split.forbidden_sub hsplit i hiΓ)
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hc₁ := hw₁.closed
        have hc₂ := hw₂.closed
        obtain ⟨ws, rfl, hlenw, hr⟩ := he.tuple_inv
        have hl₁ := Value.WellFormedL.tuple_iff.mp hw₁.toL
        have hl₂ := Value.WellFormedL.tuple_iff.mp hw₂.toL
        obtain ⟨xs, hx, hex, hcl, hq⟩ := Values.exists_layout_fields (D := D)
          (Q := fun i x => ∀ (hiw : i < ws.length) (hiΓ : i < Γs.length),
            LLBCA.ExtSubtype μ D Δ Γs[i] Α m x ws[i]) hlenΓ fun i hi => by
          have hi' : i < τs'.length := hlen ▸ hi
          obtain ⟨x, e, c, hx⟩ := (ih i hi).1 (hr i hi') (ht.split_child hsplit i (by omega))
            ((hl₁ _ (List.getElem_mem hi')).toV (by lcv_close))
            ((hl₂ _ (List.getElem_mem (hlenw ▸ hi'))).toV (by lcv_close))
          exact ⟨x, e, c, fun _ _ => hx⟩
        refine ⟨.tuple xs, .tuple rfl rfl hx.symm hex, fun hnf => ?_,
          .tuple rfl rfl (hx.trans (hlen.trans hlenw)) hsplit (hlenΓ.trans hx.symm)
            fun i hi => hq i hi _ _⟩
        rw [hcl fun i hi => hnfi hnf i hi _]
      · have hc₁ := hw.closed
        have hc₂ := hw₂.closed
        obtain ⟨ws, rfl, hlenw, hr⟩ := he.tuple_inv
        have hl₁ := Value.WellFormedL.tuple_iff.mp hw.toL
        have hl₂ := Value.WellFormedL.tuple_iff.mp hw₂.toL
        obtain ⟨xs, hx, hex, hcl, hq⟩ := Values.exists_layout_fields (D := D) (us := τs')
          (Q := fun i x => ∀ (hiw : i < ws.length) (hiΓ : i < Γs.length),
            LLBCA.ExtSubtype μ D Δ Γs[i] Α m ws[i] x) (hlenΓ.trans hlen) fun i hi => by
          have hi' : i < τs.length := hlen ▸ hi
          obtain ⟨x, e, c, hx⟩ := (ih i hi').2 (hr i hi') (ht.split_child hsplit i (by omega))
            ((hl₁ _ (List.getElem_mem hi')).toV (by lcv_close))
            ((hl₂ _ (List.getElem_mem (hlenw ▸ hi'))).toV (by lcv_close))
          exact ⟨x, e, c, fun _ _ => hx⟩
        refine ⟨.tuple xs, .tuple rfl rfl hx.symm hex, fun hnf => ?_,
          .tuple rfl rfl (hlenw.symm.trans (hlen.trans hx.symm)) hsplit
            (hlenΓ.trans hlenw) fun i hi => hq i (by omega) _ _⟩
        rw [hcl fun i hi => hnfi hnf i hi _]
  | @LLBCA.ExtSubtype.cons _ _ _ _ _ _ _ _ T n τs τs' υs υs' Γs h₀ h₁ hlenτ hct hlenυ hsplit hlenΓ
      hall =>
      have ih := fun k hk => (hall k hk).layoutEx hD
      subst h₀ h₁
      have hnfi : ∀ {ts us : List Value}, Γ.NoForbidden (.cons T n ts us) →
          ∀ i (hi : i < us.length) (hiΓ : i < Γs.length), Γs[i].NoForbidden us[i] :=
        fun hnf i hi hiΓ =>
          (hnf.mono fun x hx => by
              simp only [Value.lifetimes]
              exact Values.mem_foldl_lifetimes_iff.mpr
                (Or.inr ⟨_, List.getElem_mem hi, hx⟩)).of_forbidden_sub
            (Split.forbidden_sub hsplit i hiΓ)
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hc₁ := hw₁.closed
        have hc₂ := hw₂.closed
        obtain ⟨us, ws, rfl, ⟨hlenu, hcu⟩, hlenw, hr⟩ := he.cons_inv
        have hl₁ := Value.WellFormedL.cons_iff.mp hw₁.toL
        have hl₂ := Value.WellFormedL.cons_iff.mp hw₂.toL
        obtain ⟨xs, hx, hex, hcl, hq⟩ := Values.exists_layout_fields (D := D)
          (Q := fun i x => ∀ (hiw : i < ws.length) (hiΓ : i < Γs.length),
            LLBCA.ExtSubtype μ D Δ Γs[i] Α m x ws[i]) hlenΓ fun i hi => by
          have hi' : i < υs'.length := hlenυ ▸ hi
          obtain ⟨x, e, c, hx⟩ := (ih i hi).1 (hr i hi') (ht.split_child hsplit i (by omega))
            ((hl₁.2.2 _ (List.getElem_mem hi')).toV (by lcv_close))
            ((hl₂.2.2 _ (List.getElem_mem (hlenw ▸ hi'))).toV (by lcv_close))
          exact ⟨x, e, c, fun _ _ => hx⟩
        refine ⟨.cons T n τs xs, .cons rfl rfl rfl (fun _ _ => .refl rfl) hx.symm hex,
          fun hnf => ?_, .cons rfl rfl (hlenτ.trans hlenu)
            (fun j hj => (hct j hj).trans (hcu j (hlenτ ▸ hj)))
            (hx.trans (hlenυ.trans hlenw)) hsplit (hlenΓ.trans hx.symm)
            fun i hi => hq i hi _ _⟩
        rw [hcl fun i hi => hnfi hnf i hi _]
      · have hc₁ := hw.closed
        have hc₂ := hw₂.closed
        obtain ⟨us, ws, rfl, ⟨hlenu, hcu⟩, hlenw, hr⟩ := he.cons_inv
        have hl₁ := Value.WellFormedL.cons_iff.mp hw.toL
        have hl₂ := Value.WellFormedL.cons_iff.mp hw₂.toL
        obtain ⟨xs, hx, hex, hcl, hq⟩ := Values.exists_layout_fields (D := D) (us := υs')
          (Q := fun i x => ∀ (hiw : i < ws.length) (hiΓ : i < Γs.length),
            LLBCA.ExtSubtype μ D Δ Γs[i] Α m ws[i] x) (hlenΓ.trans hlenυ) fun i hi => by
          have hi' : i < υs.length := hlenυ ▸ hi
          obtain ⟨x, e, c, hx⟩ := (ih i hi').2 (hr i hi') (ht.split_child hsplit i (by omega))
            ((hl₁.2.2 _ (List.getElem_mem hi')).toV (by lcv_close))
            ((hl₂.2.2 _ (List.getElem_mem (hlenw ▸ hi'))).toV (by lcv_close))
          exact ⟨x, e, c, fun _ _ => hx⟩
        refine ⟨.cons T n τs' xs, .cons rfl rfl rfl (fun _ _ => .refl rfl) hx.symm hex,
          fun hnf => ?_, .cons rfl rfl (hlenu.symm.trans hlenτ)
            (fun j hj => (hcu j (hlenu ▸ hj)).symm.trans (hct j (hlenu ▸ hj)))
            (hlenw.symm.trans (hlenυ.trans hx.symm)) hsplit (hlenΓ.trans hlenw)
            fun i hi => hq i (by omega) _ _⟩
        rw [hcl fun i hi => hnfi hnf i hi _]
  | @LLBCA.ExtSubtype.consAdt _ _ _ _ _ _ _ _ T T_d n αs' τs τs' υs τf γs Γs h₀ h₁ hd hlenα hlenτ
      hct hn hγlen hγ hnd hnα hnτ hτf hlenυ hsplit hlenΓ hall =>
      have ih := fun k hk hk' => (hall k hk hk').layoutEx hD
      subst h₀ h₁ hτf
      have hsub : ∀ k (hk : k < Γs.length), Γs[k].forbidden ⊆ Γ.forbidden := fun k hk x hx => by
        have hx' := Split.forbidden_sub hsplit k hk hx
        simp only [ExtLftCtx.forbidden, ExtLftCtx.exists, ExtLftCtx.withHide,
          Finset.mem_union, Finset.mem_sdiff] at hx' ⊢
        tauto
      have hts : ∀ {Γ' : ExtLftCtx}, Γ'.Tidy → Γ' = Γ → (Γ.withHide (Γ.hide \ γs.toFinset)).Tidy :=
        fun ht' he' => by subst he'; exact ht'.withHide Finset.sdiff_subset
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hc₁ := hw₁.closed
        have hc₂ := hw₂.closed
        obtain ⟨ws, rfl, hlenw, hr⟩ := he.adt_inv
        have hl₁ := (Value.WellFormedL.adt_iff.mp hw₁.toL).2
        have hl₂ := (Value.WellFormedL.adt_iff.mp hw₂.toL).2
        obtain ⟨xs, hx, hex, hcl, hq⟩ := Values.exists_layout_fields (D := D) (us := υs)
          (Q := fun k x => ∀ (hk' : k < (T_d.fieldTypes n αs' ws (γs.map some)).length)
            (hkΓ : k < Γs.length),
            LLBCA.ExtSubtype μ D Δ Γs[k] Α m x (T_d.fieldTypes n αs' ws (γs.map some))[k]) hlenΓ
          fun k hk => by
            have hkf : k < (T_d.fieldTypes n αs' τs' (γs.map some)).length := by
              simp only [TypeDecl.fieldTypes, List.length_map, Constructor.length_types]
              omega
            obtain ⟨ek, wk₁, wk₂⟩ := TypeDecl.fieldTypes_layout_ext hD hd hw₁ hw₂ hlenw hr k hkf
            obtain ⟨x, e, c, hx⟩ := (ih k hk hkf).1 ek ((hts ht rfl).split_child hsplit k
              (by omega)) wk₁ wk₂
            exact ⟨x, e, c, fun _ _ => hx⟩
        refine ⟨.cons T n τs xs, .cons rfl rfl rfl (fun _ _ => .refl rfl) hx.symm hex,
          fun hnf => ?_, .consAdt rfl rfl hd hlenα (hlenτ.trans hlenw)
            (fun j hj => (hct j hj).trans ((hr j (hlenτ ▸ hj)).compatV hD
              (hl₁ _ (List.getElem_mem _)) ((hl₂ _ (List.getElem_mem _)).toV (by lcv_close))))
            hn hγlen hγ hnd hnα
            (fun j hj => ((hr j (hlenw ▸ hj)).noForbidden_iff Γ).mp (hnτ j (hlenw ▸ hj)))
            rfl (hx.trans hlenυ) hsplit (hlenΓ.trans hx.symm) fun k hk hk' => hq k hk hk' _⟩
        rw [hcl fun k hk => (hnf.mono fun x hx => by
            simp only [Value.lifetimes]
            exact Values.mem_foldl_lifetimes_iff.mpr
              (Or.inr ⟨_, List.getElem_mem hk, hx⟩)).of_forbidden_sub (hsub k _)]
      · have hc₁ := hw.closed
        have hc₂ := hw₂.closed
        obtain ⟨us, ws, rfl, ⟨hlenu, hcu⟩, hlenw, hr⟩ := he.cons_inv
        have hl₁ := Value.WellFormedL.cons_iff.mp hw.toL
        have hl₂ := Value.WellFormedL.cons_iff.mp hw₂.toL
        have hwτ := LLBCA.ExtSubtype.wellFormedV_fwd hD (Α := Α) (m := m) (.consAdt rfl rfl hd hlenα
          hlenτ hct hn hγlen hγ hnd hnα hnτ rfl hlenυ hsplit hlenΓ hall) hw
        have hτc : ∀ τ ∈ τs', τ.Closed := Values.LC_iff.mp (by lcv_close)
        refine ⟨_, .refl rfl, fun _ => rfl, .consAdt rfl rfl hd hlenα (hlenu.symm.trans hlenτ)
          (fun j hj => (hcu j (hlenu ▸ hj)).symm.trans (hct j (hlenu ▸ hj))) hn hγlen hγ hnd
          hnα hnτ rfl (hlenw ▸ hlenυ) hsplit (hlenΓ.trans hlenw) fun k hk hk' => ?_⟩
        have hk₀ : k < υs.length := hlenw ▸ hk
        have hkf : k < (T_d.fieldTypes n αs' τs' (γs.map some)).length := hk'
        obtain ⟨x, -, c, hx⟩ := (ih k hk₀ hkf).2 (hr k hk₀)
          ((hts ht rfl).split_child hsplit k (by omega))
          ((hl₁.2.2 _ (List.getElem_mem hk₀)).toV (by lcv_close))
          ((hl₂.2.2 _ (List.getElem_mem hk)).toV (by lcv_close))
        rwa [c (TypeDecl.fieldTypes_noForbidden_hide hD hd ht hγ hsplit k (by omega) hτc
          (fun i hi => hnα i hi) (fun j hj => hnτ j hj) (List.getElem_mem hkf))] at hx
  | @LLBCA.ExtSubtype.adtStruct _ _ _ _ _ _ _ _ T T_d αs τs τs' υs τf γs Γs h₀ h₁ hd hlenα hn1
      hlenτ hct hγlen hγ hnd hnα hnτ hτf hlenυ hsplit hlenΓ hall =>
      have ih := fun k hk hk' => (hall k hk hk').layoutEx hD
      subst h₀ h₁ hτf
      have hsub : ∀ k (hk : k < Γs.length), Γs[k].forbidden ⊆ Γ.forbidden := fun k hk x hx => by
        have hx' := Split.forbidden_sub hsplit k hk hx
        simp only [ExtLftCtx.forbidden, ExtLftCtx.exists, ExtLftCtx.withReveal,
          Finset.mem_union, Finset.mem_sdiff] at hx' ⊢
        tauto
      have hts : ∀ {Γ' : ExtLftCtx}, Γ'.Tidy → Γ' = Γ →
          (Γ.withReveal (Γ.reveal \ γs.toFinset)).Tidy :=
        fun ht' he' => by subst he'; exact ht'.withReveal Finset.sdiff_subset
      have hkf : ∀ k, k < υs.length → ∀ ws' : List Value,
          k < (T_d.fieldTypes 0 αs ws' (γs.map some)).length := by
        intro k hk ws'
        simp only [TypeDecl.fieldTypes, List.length_map, Constructor.length_types]
        omega
      refine ⟨fun τ₂ he ht hw₁ hw₂ => ?_, fun τ₂ he ht hw hw₂ => ?_⟩
      · have hc₁ := hw₁.closed
        have hc₂ := hw₂.closed
        obtain ⟨us, ws, rfl, ⟨hlenu, hcu⟩, hlenw, hr⟩ := he.cons_inv
        have hl₁ := Value.WellFormedL.cons_iff.mp hw₁.toL
        have hl₂ := Value.WellFormedL.cons_iff.mp hw₂.toL
        have hw := LLBCA.ExtSubtype.wellFormedV_bwd hD (Α := Α) (m := m) (.adtStruct rfl rfl hd
            hlenα
          hn1 hlenτ hct hγlen hγ hnd hnα hnτ rfl hlenυ hsplit hlenΓ hall) hw₁
        have hc₀ := hw.closed
        have hτc : ∀ τ ∈ τs, τ.Closed := Values.LC_iff.mp (by lcv_close)
        refine ⟨_, .refl rfl, fun _ => rfl, .adtStruct rfl rfl hd hlenα hn1 (hlenτ.trans hlenu)
          (fun j hj => (hct j hj).trans (hcu j (hlenτ ▸ hj))) hγlen hγ hnd hnα hnτ rfl
          (hlenw ▸ hlenυ) hsplit (hlenΓ.trans hlenw) fun k hk hk' => ?_⟩
        have hk₀ : k < υs.length := hlenw ▸ hk
        obtain ⟨x, -, c, hx⟩ := (ih k hk₀ hk').1 (hr k hk₀)
          ((hts ht rfl).split_child hsplit k (by omega))
          ((hl₁.2.2 _ (List.getElem_mem hk₀)).toV (by lcv_close))
          ((hl₂.2.2 _ (List.getElem_mem hk)).toV (by lcv_close))
        rwa [c (TypeDecl.fieldTypes_noForbidden_reveal hD hd ht hγ hsplit k (by omega) hτc
          (fun i hi => hnα i hi) (fun j hj => hnτ j hj) (List.getElem_mem hk'))] at hx
      · have hc₁ := hw.closed
        have hc₂ := hw₂.closed
        obtain ⟨ws, rfl, hlenw, hr⟩ := he.adt_inv
        have hl₁ := (Value.WellFormedL.adt_iff.mp hw.toL).2
        have hl₂ := (Value.WellFormedL.adt_iff.mp hw₂.toL).2
        obtain ⟨xs, hx, hex, hcl, hq⟩ := Values.exists_layout_fields (D := D) (us := υs)
          (Q := fun k x => ∀ (hk' : k < (T_d.fieldTypes 0 αs ws (γs.map some)).length)
            (hkΓ : k < Γs.length),
            LLBCA.ExtSubtype μ D Δ Γs[k] Α m (T_d.fieldTypes 0 αs ws (γs.map some))[k] x) hlenΓ
          fun k hk => by
            obtain ⟨ek, wk₁, wk₂⟩ := TypeDecl.fieldTypes_layout_ext hD hd hw hw₂ hlenw hr k
              (hkf k hk τs)
            obtain ⟨x, e, c, hx⟩ := (ih k hk (hkf k hk τs)).2 ek
              ((hts ht rfl).split_child hsplit k (by omega)) wk₁ wk₂
            exact ⟨x, e, c, fun _ _ => hx⟩
        refine ⟨.cons T 0 τs' xs, .cons rfl rfl rfl (fun _ _ => .refl rfl) hx.symm hex,
          fun hnf => ?_, .adtStruct rfl rfl hd hlenα hn1 (hlenw.symm.trans hlenτ)
            (fun j hj => ((hr j (hlenw ▸ hj)).compatV hD (hl₁ _ (List.getElem_mem _))
              ((hl₂ _ (List.getElem_mem _)).toV (by lcv_close))).symm.trans
              (hct j (hlenw ▸ hj)))
            hγlen hγ hnd hnα
            (fun j hj => ((hr j (hlenw ▸ hj)).noForbidden_iff Γ).mp (hnτ j (hlenw ▸ hj)))
            rfl (hx.trans hlenυ) hsplit (hlenΓ.trans hx.symm) fun k hk hk' => hq k hk hk' _⟩
        rw [hcl fun k hk => (hnf.mono fun x hx => by
            simp only [Value.lifetimes]
            exact Values.mem_foldl_lifetimes_iff.mpr
              (Or.inr ⟨_, List.getElem_mem hk, hx⟩)).of_forbidden_sub (hsub k _)]

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.layoutEx
    {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (h : LLBCA.ExtForgettable μ D Δ Γ α Α inside τ) :
    ∀ ⦃τ₂ : Value⦄, Value.LayoutEquivalent D τ τ₂ → Γ.Tidy → τ.WellFormedV D Δ →
      τ₂.WellFormedV D Δ → LLBCA.ExtForgettable μ D Δ Γ α Α inside τ₂ := by
  match h with
  | .subtype hs h₁ h₂ =>
      have ih₁ := h₁.layoutEx hD
      have ih₂ := h₂.layoutEx hD
      intro τ₂ he ht hw hw₂
      obtain ⟨τ'', e, -, h''⟩ := ih₁.2 he (ht.split_child hs 0 (by simp)) hw hw₂
      exact .subtype hs h'' (ih₂ e (ht.split_child hs 1 (by simp)) (h₁.wellFormedV_fwd hD hw)
        (h''.wellFormedV_fwd hD hw₂))
  | .var h₀ hv =>
      intro τ₂ he _ _ _
      subst h₀
      rw [he.var_inv]
      exact .var rfl hv
  | .box h₀ hf =>
      have ih := hf.layoutEx hD
      intro τ₂ he ht hw hw₂
      subst h₀
      have hc₁ := hw.closed
      have hc₂ := hw₂.closed
      obtain ⟨a₂, rfl, ea⟩ := he.box_inv
      exact .box rfl (ih ea ht (by wfc Value.WellFormedL.box_iff.mp hw.toL)
        (by wfc Value.WellFormedL.box_iff.mp hw₂.toL))
  | .lit h₀ =>
      intro τ₂ he _ _ _
      subst h₀
      rw [he.lit_inv]
      exact .lit rfl
  | .shrBorrow h₀ hnf =>
      intro τ₂ he _ _ _
      subst h₀
      obtain ⟨a₂, rfl, -⟩ := he.shrBorrow_inv
      exact .shrBorrow rfl ((he.noForbidden_iff Γ).mp hnf)
  | .bot h₀ =>
      intro τ₂ he _ _ _
      subst h₀
      obtain ⟨b₂, rfl, -⟩ := he.bot_inv
      exact .bot rfl
  | .fnPtr h₀ hnf =>
      intro τ₂ he _ _ _
      subst h₀
      obtain ⟨τs', τ', rfl⟩ := he.fnPtr_head
      exact .fnPtr rfl ((he.noForbidden_iff Γ).mp hnf)
  | @LLBCA.ExtForgettable.tuple _ _ _ _ _ _ _ _ τs Γs h₀ hs hlenΓ hall =>
      have ih := fun i hi => (hall i hi).layoutEx hD
      intro τ₂ he ht hw hw₂
      subst h₀
      have hc₁ := hw.closed
      have hc₂ := hw₂.closed
      obtain ⟨ws, rfl, hlenw, hr⟩ := he.tuple_inv
      have hl₁ := Value.WellFormedL.tuple_iff.mp hw.toL
      have hl₂ := Value.WellFormedL.tuple_iff.mp hw₂.toL
      refine .tuple rfl hs (hlenΓ.trans hlenw) fun i hi => ?_
      have hi' : i < τs.length := hlenw ▸ hi
      exact ih i hi' (hr i hi') (ht.split_child hs i (by omega))
        ((hl₁ _ (List.getElem_mem hi')).toV (by lcv_close))
        ((hl₂ _ (List.getElem_mem hi)).toV (by lcv_close))
  | .mutLoan h₀ hnfβ hf hcond =>
      have ih := hf.layoutEx hD
      intro τ₂ he ht hw hw₂
      subst h₀
      have hc₁ := hw.closed
      have hc₂ := hw₂.closed
      obtain ⟨a₂, rfl, ea⟩ := he.mutLoan_inv
      exact .mutLoan rfl hnfβ (ih ea ht.toSeal (by wfc Value.WellFormedL.mutLoan_iff.mp hw.toL)
        (by wfc Value.WellFormedL.mutLoan_iff.mp hw₂.toL)) hcond
  | .shrLoan h₀ hnfβ hf hcond =>
      have ih := hf.layoutEx hD
      intro τ₂ he ht hw hw₂
      subst h₀
      have hc₁ := hw.closed
      have hc₂ := hw₂.closed
      obtain ⟨a₂, rfl, ea⟩ := he.shrLoan_inv
      exact .shrLoan rfl hnfβ (ih ea ht.toSeal (by wfc Value.WellFormedL.shrLoan_iff.mp hw.toL)
        (by wfc Value.WellFormedL.shrLoan_iff.mp hw₂.toL)) hcond
  | @LLBCA.ExtForgettable.mutBorrow _ _ _ _ _ _ _ _ β τ_p τ_c h₀ hnfβ hnfp hks hf =>
      have ihk := hks.layoutEx hD
      have ihf := hf.layoutEx hD
      intro τ₂ he ht hw hw₂
      subst h₀
      have hc₁ := hw.closed
      have hc₂ := hw₂.closed
      obtain ⟨p₂, c₂, rfl, ep, ec⟩ := he.mutBorrow_inv
      have hl₁ := Value.WellFormedL.mutBorrow_iff.mp hw.toL
      have hl₂ := Value.WellFormedL.mutBorrow_iff.mp hw₂.toL
      have htK := ht.forgetKill β
      have hnfK := hnfp.of_forbidden_sub (forgetKill_forbidden_sub Γ β)
      obtain ⟨p', -, cp, hk'⟩ := ihk.2 ec (htK.sealIfDead μ β β) (by wfc hl₁.2.2)
        (by wfc hl₂.2.2)
      rw [cp (hnfK.sealIfDead μ β β)] at hk'
      exact .mutBorrow rfl hnfβ ((ep.noForbidden_iff Γ).mp hnfp)
        (hk'.layoutRight hD ep (htK.sealIfDead μ β β) (hnfK.sealIfDead μ β β)
          (by wfc hl₁.2.1) (by wfc hl₂.2.1))
        (ihf ec (ht.sealIfDead μ β β) (by wfc hl₁.2.2) (by wfc hl₂.2.2))
  | .resBorrow h₀ hf =>
      have ih := hf.layoutEx hD
      intro τ₂ he ht hw hw₂
      subst h₀
      have hc₁ := hw.closed
      have hc₂ := hw₂.closed
      obtain ⟨p₂, f₂, rfl, ep, ef⟩ := he.resBorrow_inv
      have hl₁ := Value.WellFormedL.resBorrow_iff.mp hw.toL
      have hl₂ := Value.WellFormedL.resBorrow_iff.mp hw₂.toL
      exact .resBorrow rfl (ih (.mutBorrow rfl rfl ef ep) ht
        (by wfc Value.WellFormedL.mutBorrow_iff.mpr ⟨hl₁.1.symm, hl₁.2.2, hl₁.2.1⟩)
        (by wfc Value.WellFormedL.mutBorrow_iff.mpr ⟨hl₂.1.symm, hl₂.2.2, hl₂.2.1⟩))
  | .resLoan h₀ hmb hml =>
      have ihb := hmb.layoutEx hD
      have ihl := hml.layoutEx hD
      intro τ₂ he ht hw hw₂
      subst h₀
      have hc₁ := hw.closed
      have hc₂ := hw₂.closed
      obtain ⟨p₂, c₂, f₂, rfl, ep, ec, ef⟩ := he.resLoan_inv
      have hl₁ := Value.WellFormedL.resLoan_iff.mp hw.toL
      have hl₂ := Value.WellFormedL.resLoan_iff.mp hw₂.toL
      exact .resLoan rfl (ihb (.mutBorrow rfl rfl ep ec) ht
          (by wfc Value.WellFormedL.mutBorrow_iff.mpr ⟨hl₁.1, hl₁.2.2.1, hl₁.2.2.2.1⟩)
          (by wfc Value.WellFormedL.mutBorrow_iff.mpr ⟨hl₂.1, hl₂.2.2.1, hl₂.2.2.2.1⟩))
        (ihl (.mutLoan rfl rfl ef) ht
          (by wfc Value.WellFormedL.mutLoan_iff.mpr hl₁.2.2.2.2)
          (by wfc Value.WellFormedL.mutLoan_iff.mpr hl₂.2.2.2.2))
  | .adt h₀ hd hlenα hlenτ hnfα hnfτ hadt hforg =>
      have ih := fun j hj hfj => (hforg j hj hfj).layoutEx hD
      intro τ₂ he ht hw hw₂
      subst h₀
      have hc₁ := hw.closed
      have hc₂ := hw₂.closed
      obtain ⟨ws, rfl, hlenw, hr⟩ := he.adt_inv
      have hl₁ := (Value.WellFormedL.adt_iff.mp hw.toL).2
      have hl₂ := (Value.WellFormedL.adt_iff.mp hw₂.toL).2
      refine .adt rfl hd hlenα (hlenτ.trans hlenw) hnfα
        (fun j hj => ((hr j (hlenw ▸ hj)).noForbidden_iff Γ).mp (hnfτ j (hlenw ▸ hj))) hadt
        fun j hj hfj => ?_
      have hj' : j < _ := hlenw ▸ hj
      exact ih j hj' hfj (hr j hj') ht.toSeal ((hl₁ _ (List.getElem_mem hj')).toV (by lcv_close))
        ((hl₂ _ (List.getElem_mem hj)).toV (by lcv_close))
  | .cons h₀ hd hlenτ hn hlenυ hs hlenΓ hall =>
      have ih := fun k hk => (hall k hk).layoutEx hD
      intro τ₂ he ht hw hw₂
      subst h₀
      have hc₁ := hw.closed
      have hc₂ := hw₂.closed
      obtain ⟨us, ws, rfl, ⟨hlenu, -⟩, hlenw, hr⟩ := he.cons_inv
      have hl₁ := Value.WellFormedL.cons_iff.mp hw.toL
      have hl₂ := Value.WellFormedL.cons_iff.mp hw₂.toL
      refine .cons rfl hd (hlenτ.trans hlenu) hn (hlenw ▸ hlenυ) hs (hlenΓ.trans hlenw)
        fun k hk => ?_
      have hk' : k < _ := hlenw ▸ hk
      exact ih k hk' (hr k hk') (ht.split_child hs k (by omega))
        ((hl₁.2.2 _ (List.getElem_mem hk')).toV (by lcv_close))
        ((hl₂.2.2 _ (List.getElem_mem hk)).toV (by lcv_close))
  | .consExists h₀ hd hlenτ hn hlenυ hγlen hγ hnd hΓ' hs hlenΓ hall =>
      have ih := fun k hk => (hall k hk).layoutEx hD
      intro τ₂ he ht hw hw₂
      subst h₀ hΓ'
      have hc₁ := hw.closed
      have hc₂ := hw₂.closed
      obtain ⟨us, ws, rfl, ⟨hlenu, -⟩, hlenw, hr⟩ := he.cons_inv
      have hl₁ := Value.WellFormedL.cons_iff.mp hw.toL
      have hl₂ := Value.WellFormedL.cons_iff.mp hw₂.toL
      refine .consExists rfl hd (hlenτ.trans hlenu) hn (hlenw ▸ hlenυ) hγlen hγ hnd rfl hs
        (hlenΓ.trans hlenw) fun k hk => ?_
      have hk' : k < _ := hlenw ▸ hk
      exact ih k hk' (hr k hk')
        (((ht.withHide Finset.sdiff_subset).extendC _).split_child hs k (by omega))
        ((hl₁.2.2 _ (List.getElem_mem hk')).toV (by lcv_close))
        ((hl₂.2.2 _ (List.getElem_mem hk)).toV (by lcv_close))
  | @LLBCA.ExtForgettable.struct _ _ _ _ _ _ _ _ _ T_d αs' τs _ _ h₀ hd hlenα hlenτ hn1 hex hnfα
      hnfτ hτf hs hlenΓ hall =>
      have ih := fun k hk hk' => (hall k hk hk').layoutEx hD
      intro τ₂ he ht hw hw₂
      subst h₀ hτf
      have hc₁ := hw.closed
      have hc₂ := hw₂.closed
      obtain ⟨ws, rfl, hlenw, hr⟩ := he.adt_inv
      refine .struct rfl hd hlenα (hlenτ.trans hlenw) hn1 hex hnfα
        (fun j hj => ((hr j (hlenw ▸ hj)).noForbidden_iff Γ).mp (hnfτ j (hlenw ▸ hj))) rfl hs
        hlenΓ fun k hk hk' => ?_
      have hkf : k < (T_d.fieldTypes 0 αs' τs []).length := by
        simp only [TypeDecl.fieldTypes, List.length_map] at hk' ⊢
        exact hk'
      obtain ⟨ek, wk₁, wk₂⟩ := TypeDecl.fieldTypes_layout_ext hD hd hw hw₂ hlenw hr k hkf
      exact ih k hk hkf ek (ht.split_child hs k hk) wk₁ wk₂
  | .symbolic h₀ =>
      intro τ₂ he _ _ _
      subst h₀
      rw [he.symbolic_inv]
      exact .symbolic rfl
  | .ifThenElse h₀ h₁ h₂ =>
      have ih₁ := h₁.layoutEx hD
      have ih₂ := h₂.layoutEx hD
      intro τ₂ he ht hw hw₂
      subst h₀
      have hc₁ := hw.closed
      have hc₂ := hw₂.closed
      obtain ⟨a₂, b₂, rfl, ea, eb⟩ := he.ifThenElse_inv
      have hl₁ := Value.WellFormedL.ifThenElse_iff.mp hw.toL
      have hl₂ := Value.WellFormedL.ifThenElse_iff.mp hw₂.toL
      exact .ifThenElse rfl (ih₁ ea ht (by wfc hl₁.2.1) (by wfc hl₂.2.1))
        (ih₂ eb ht (by wfc hl₁.2.2) (by wfc hl₂.2.2))

end

/-- **Layout absorption on the left of extended environment subtyping**: the bindings of a
    layout-equivalent source environment are related to layout variants of the target. -/
theorem ExtEnvSubtype.layoutLeft {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    ∀ {Γ : ExtLftCtx} {as bs cs : List (String × Value)}, Γ.Tidy →
      List.Forall₂ (fun p q => p.1 = q.1 ∧ Value.LayoutEquivalent D p.2 q.2) as bs →
      ExtEnvSubtype D Δ Γ ⟨bs⟩ ⟨cs⟩ → (∀ p ∈ as, p.2.WellFormedV D Δ) →
      (∀ p ∈ bs, p.2.WellFormedV D Δ) →
      ∃ ds, ExtEnvSubtype D Δ Γ ⟨as⟩ ⟨ds⟩ ∧
        List.Forall₂ (fun p q => p.1 = q.1 ∧ Value.LayoutEquivalent D p.2 q.2) ds cs
  | _, _, [], cs, _, hr, hs, _, _ => by
      cases hr
      cases cs with
      | nil => exact ⟨[], by unfold ExtEnvSubtype; trivial, .nil⟩
      | cons c cs => unfold ExtEnvSubtype at hs; exact hs.elim
  | Γ, as, (x, τ) :: bs, cs, ht, hr, hs, hwa, hw => by
      obtain ⟨⟨y, σ⟩, as', ⟨hxy, he⟩, hr', rfl⟩ : ∃ a as', (a.1 = x ∧
          Value.LayoutEquivalent D a.2 τ) ∧ List.Forall₂ _ as' bs ∧ as = a :: as' := by
        cases hr with
        | cons h t => exact ⟨_, _, h, t, rfl⟩
      cases cs with
      | nil => unfold ExtEnvSubtype at hs; exact hs.elim
      | cons c cs =>
          obtain ⟨z, τ'⟩ := c
          unfold ExtEnvSubtype at hs
          obtain ⟨hxz, Γ₁, Γ₂, hsp, hsub, hrest⟩ := hs
          obtain ⟨τ'', e, -, hsub'⟩ := (hsub.toStrict.layoutEx hD).2 he.symm
            (ht.split_child hsp 0 (by simp)) (hw _ List.mem_cons_self)
            (hwa _ List.mem_cons_self)
          obtain ⟨ds, hds, hr''⟩ := ExtEnvSubtype.layoutLeft hD (ht.split_child hsp 1 (by simp))
            hr' hrest (fun p hp => hwa p (List.mem_cons_of_mem _ hp))
            (fun p hp => hw p (List.mem_cons_of_mem _ hp))
          refine ⟨(y, τ'') :: ds, ?_, .cons ⟨hxy.trans hxz, e.symm⟩ hr''⟩
          unfold ExtEnvSubtype
          exact ⟨rfl, Γ₁, Γ₂, hsp, hsub'.toBC, hds⟩

end BorrowCheck.BC

end
