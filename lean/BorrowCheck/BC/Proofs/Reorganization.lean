import BorrowCheck.BC.Reorganization
import BorrowCheck.BC.Proofs.Subtyping

namespace BorrowCheck.BC

/-! ### Blocker: composing ADT rules with the lifetime-ending judgements

Several proofs below leave `sorry`s on their ADT alternatives, for the two
reasons recorded in the header of `BC/Proofs/Subtyping.lean`:

* `Subtype-Cons-Adt` and `SharedSubtype-Cons-Adt` compare the field values
  against the *instantiated declared* field types
  `subst({T_d.lifetimes[i] ↦ α'?_i, T_d.typeVars[j] ↦ τ'_j}, T_d.C_n.fields)`,
  which come from `𝒟` and are unrelated to the size of either compared value;
* transporting those premises along `End-Adt`/`StrongEnd-Adt` (which rewrite the
  lifetime arguments through `endLftArgs`) requires the soundness of the declared
  variances (`WfVariance`, doc/BC/13-adt.typ), which these statements do not
  assume.

`Value.EndLifetimes.refl_of_noLifetime` is blocked for a third, independent
reason, documented at its `sorry`. -/

theorem Value.EndLifetimes.refl_of_noLifetime
    {Alpha : Finset Lifetime} :
    ∀ {τ : Value}, τ.noLifetimeFor Alpha →
      τ.EndLifetimes Alpha τ := by
  intro τ hnone
  induction τ using Value.induct with
  | lit l => exact .lit rfl rfl
  | var name => exact .var rfl rfl
  | tuple τs ihs =>
      simp only [Value.noLifetimeFor] at hnone
      exact .tuple rfl rfl rfl (fun i hi =>
        ihs τs[i] (List.getElem_mem hi)
          (hnone τs[i] (List.getElem_mem hi)))
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.noLifetimeFor] at hnone
      exact .mutBorrowLive rfl rfl hnone.1
        (ihp hnone.2.1) (ihc hnone.2.2)
  | shrBorrow α τ ih =>
      simp only [Value.noLifetimeFor] at hnone
      exact .shrBorrowLive rfl rfl hnone.1 (ih hnone.2)
  | mutLoan α τ ih =>
      simp only [Value.noLifetimeFor] at hnone
      exact .mutLoanLive rfl rfl hnone.1 (ih hnone.2)
  | shrLoan α τ ih =>
      simp only [Value.noLifetimeFor] at hnone
      exact .shrLoanLive rfl rfl hnone.1 (ih hnone.2)
  | box τ ih =>
      exact .box rfl rfl
        (ih (by simpa only [Value.noLifetimeFor] using hnone))
  | adt T αs τs ihs =>
      simp only [Value.noLifetimeFor] at hnone
      refine .adt rfl ?_ rfl (fun j hj =>
        ihs τs[j] (List.getElem_mem hj) (hnone.2 τs[j] (List.getElem_mem hj)))
      rw [endLftArgs_eq_self hnone.1]
  | cons T n αs τs υs ihτ ihυ =>
      simp only [Value.noLifetimeFor] at hnone
      refine .cons rfl ?_ rfl
        (fun j hj => ihτ τs[j] (List.getElem_mem hj)
          (hnone.2.1 τs[j] (List.getElem_mem hj)))
        rfl
        (fun k hk => ihυ υs[k] (List.getElem_mem hk)
          (hnone.2.2 υs[k] (List.getElem_mem hk)))
      rw [endLftArgs_eq_self hnone.1]
  | bot τ => exact .bot rfl rfl

theorem Value.EndLifetimes.noLifetimeFor_right
    {Alpha : Finset Lifetime} :
    ∀ {τ τ' : Value}, τ.EndLifetimes Alpha τ' →
      τ'.noLifetimeFor Alpha := by
  intro τ τ' hend
  induction hend with
  | lit hτ hτ' =>
      subst_vars
      simp only [Value.noLifetimeFor]
  | var hτ hτ' =>
      subst_vars
      simp only [Value.noLifetimeFor]
  | tuple hτ hτ' hlen hends ih =>
      subst_vars
      simp only [Value.noLifetimeFor]
      intro out hmem
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
      subst heq
      exact ih i (by grind)
  | mutBorrowDead hτ hτ' hmem hp hc ihp ihc =>
      subst_vars
      simp only [Value.noLifetimeFor]
      exact ⟨by simp [LftMem], ihp, ihc⟩
  | mutBorrowLive hτ hτ' hnot hp hc ihp ihc =>
      subst_vars
      simp only [Value.noLifetimeFor]
      exact ⟨hnot, ihp, ihc⟩
  | shrBorrowDead hτ hτ' hmem hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor]
      exact ⟨by simp [LftMem], ih⟩
  | shrBorrowLive hτ hτ' hnot hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor]
      exact ⟨hnot, ih⟩
  | mutLoanDead hτ hτ' hmem hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor]
      exact ⟨by simp [LftMem], ih⟩
  | mutLoanLive hτ hτ' hnot hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor]
      exact ⟨hnot, ih⟩
  | shrLoanDead hτ hτ' hmem hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor]
      exact ⟨by simp [LftMem], ih⟩
  | shrLoanLive hτ hτ' hnot hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor]
      exact ⟨hnot, ih⟩
  | box hτ hτ' hinner ih =>
      subst_vars
      simpa only [Value.noLifetimeFor] using ih
  | adt hτ hτ' hlen hends ih =>
      subst_vars
      simp only [Value.noLifetimeFor]
      refine ⟨endLftArgs_notMem, fun out hmem => ?_⟩
      obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
      subst heq
      exact ih j (by grind)
  | cons hτ hτ' hlenτ hendsτ hlenυ hendsυ ihτ ihυ =>
      subst_vars
      simp only [Value.noLifetimeFor]
      refine ⟨endLftArgs_notMem, fun out hmem => ?_, fun out hmem => ?_⟩
      · obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
        subst heq
        exact ihτ j (by grind)
      · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
        subst heq
        exact ihυ k (by grind)
  | bot hτ hτ' =>
      subst_vars
      simp only [Value.noLifetimeFor]

def endLifetime (Alpha : Finset Lifetime) (α : Option Lifetime) :
    Option Lifetime :=
  if LftMem α Alpha then none else α

theorem LftLe.endLifetimes {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {α β : Option Lifetime} (h : LftLe Γ α β) :
    LftLe (Γ.killSet Alpha)
      (endLifetime Alpha α) (endLifetime Alpha β) := by
  cases α with
  | none =>
      exact LftLe.deadLe LftDead.empty
  | some α =>
      cases β with
      | none =>
          by_cases hα : α ∈ Alpha
          · simpa [endLifetime, LftMem, hα] using
              (LftLe.refl rfl :
                LftLe (Γ.killSet Alpha) none none)
          · simpa [endLifetime, LftMem, hα] using
              (Ctx.Le.killSet_self Γ Alpha).lftLe h
      | some β =>
          by_cases hα : α ∈ Alpha
          · by_cases hβ : β ∈ Alpha
            · simpa [endLifetime, LftMem, hα, hβ] using
                (LftLe.refl rfl :
                  LftLe (Γ.killSet Alpha) none none)
            · simpa [endLifetime, LftMem, hα, hβ] using
                (LftLe.deadLe LftDead.empty :
                  LftLe (Γ.killSet Alpha) none (some β))
          · by_cases hβ : β ∈ Alpha
            · have hdead : LftDead Γ (some α) :=
                (hgroup.2.2 β hβ α h).resolve_right hα
              simpa [endLifetime, LftMem, hα, hβ] using
                (LftLe.deadLe
                  ((Ctx.Le.killSet_self Γ Alpha).lftDead hdead) :
                  LftLe (Γ.killSet Alpha) (some α) none)
            · simpa [endLifetime, LftMem, hα, hβ] using
                (Ctx.Le.killSet_self Γ Alpha).lftLe h

theorem LftDead.endLifetimes {Γ : LftCtx}
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    (h : LftDead Γ α) :
    LftDead (Γ.killSet Alpha) (endLifetime Alpha α) := by
  cases α with
  | none => exact LftDead.empty
  | some α =>
      by_cases hα : α ∈ Alpha
      · simpa [endLifetime, LftMem, hα] using
          (LftDead.empty : LftDead (Γ.killSet Alpha) none)
      · simpa [endLifetime, LftMem, hα] using
          (Ctx.Le.killSet_self Γ Alpha).lftDead h

structure EndCtx (Γ Γ' : LftCtx) (Alpha : Finset Lifetime) : Prop where
  lftLe : ∀ {α β}, LftLe Γ α β →
    LftLe Γ' (endLifetime Alpha α) (endLifetime Alpha β)
  lftDead : ∀ {α}, LftDead Γ α →
    LftDead Γ' (endLifetime Alpha α)
theorem EndCtx.of_group {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha) :
    EndCtx Γ (Γ.killSet Alpha) Alpha :=
  ⟨LftLe.endLifetimes hgroup, LftDead.endLifetimes⟩

private def ActiveLft (Γ : LftCtx) : Option Lifetime → Prop
  | none => False
  | some α => LftLive Γ α

private theorem LftCtx.WellFormed.active_of_lftLe
    {Γ : LftCtx} (hwf : Γ.WellFormed) :
    (∀ {α β}, LftLe Γ α β → ActiveLft Γ α → ActiveLft Γ β) ∧
    (∀ {α}, LftDead Γ α → ¬ ActiveLft Γ α) := by
  constructor
  · intro α β h
    exact LftLe.rec
      (motive_1 := fun α β _ => ActiveLft Γ α → ActiveLft Γ β)
      (motive_2 := fun α _ => ¬ ActiveLft Γ α)
      (fun heq hactive => by simpa [heq] using hactive)
      (fun hc _ => (hwf _ hc).2)
      (fun _ _ ih₀ ih₁ hactive => ih₁ (ih₀ hactive))
      (fun _ ihdead hactive => False.elim (ihdead hactive))
      (fun hnotLive hlive => hnotLive hlive)
      (by simp [ActiveLft])
      (fun _ _ ihdead ihle hactive => ihdead (ihle hactive))
      h
  · intro α h
    exact LftDead.rec
      (motive_1 := fun α β _ => ActiveLft Γ α → ActiveLft Γ β)
      (motive_2 := fun α _ => ¬ ActiveLft Γ α)
      (fun heq hactive => by simpa [heq] using hactive)
      (fun hc _ => (hwf _ hc).2)
      (fun _ _ ih₀ ih₁ hactive => ih₁ (ih₀ hactive))
      (fun _ ihdead hactive => False.elim (ihdead hactive))
      (fun hnotLive hlive => hnotLive hlive)
      (by simp [ActiveLft])
      (fun _ _ ihdead ihle hactive => ihdead (ihle hactive))
      h

theorem LftCtx.WellFormed.not_lftDead_of_live
    {Γ : LftCtx} (hwf : Γ.WellFormed) {α : Lifetime}
    (hlive : LftLive Γ α) :
    ¬ LftDead Γ (some α) := by
  intro hdead
  exact hwf.active_of_lftLe.2 hdead
    (by simpa [ActiveLft] using hlive)

theorem EndCtx.of_group_endLifetimes
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hwf : Γ.WellFormed)
    (hgroup : IsEndableLftGroup Γ Alpha) :
    EndCtx (Γ.killSet Alpha) (Γ.endLifetimes Alpha) Alpha := by
  let Γ' := Γ.endLifetimes Alpha
  have hmapLe : ∀ {α β}, LftLe (Γ.killSet Alpha) α β →
      LftLe Γ' (endLifetime Alpha α) (endLifetime Alpha β) := by
    intro α β h
    exact LftLe.rec
      (motive_1 := fun α β _ =>
        LftLe Γ' (endLifetime Alpha α) (endLifetime Alpha β))
      (motive_2 := fun α _ =>
        LftDead Γ' (endLifetime Alpha α))
      (fun heq => LftLe.refl (congrArg (endLifetime Alpha) heq))
      (fun {α β} hc => by
        have hcΓ : (⟨α, β⟩ : LftConstraint) ∈ Γ.constraints := by
          simpa [LftCtx.killSet] using hc
        by_cases hα : α ∈ Alpha
        · simp only [endLifetime, LftMem, hα, ↓reduceIte]
          exact LftLe.deadLe LftDead.empty
        · by_cases hβ : β ∈ Alpha
          · have hdeadOrMem :=
              hgroup.2.2 β hβ α (LftLe.assum hcΓ)
            have hdead : LftDead Γ (some α) :=
              hdeadOrMem.resolve_right hα
            exact False.elim
              (hwf.not_lftDead_of_live (hwf ⟨α, β⟩ hcΓ).1 hdead)
          · simp only [endLifetime, LftMem, hα, hβ, ↓reduceIte]
            apply LftLe.assum
            simp only [Γ', LftCtx.endLifetimes, Set.mem_sdiff,
              LftConstraint.mentions]
            exact ⟨hcΓ, by simp [hα, hβ]⟩)
      (fun _ _ ih₀ ih₁ => LftLe.trans ih₀ ih₁)
      (fun _ ihdead => LftLe.deadLe ihdead)
      (fun {α} hnotLive => by
        by_cases hα : α ∈ Alpha
        · simpa [endLifetime, LftMem, hα] using
            (LftDead.empty : LftDead Γ' none)
        · simp only [endLifetime, LftMem, hα, ↓reduceIte]
          apply LftDead.mem
          intro hlive
          exact hnotLive hlive)
      LftDead.empty
      (fun _ _ ihdead ihle => LftDead.leDead ihdead ihle)
      h
  have hmapDead : ∀ {α}, LftDead (Γ.killSet Alpha) α →
      LftDead Γ' (endLifetime Alpha α) := by
    intro α h
    exact LftDead.rec
      (motive_1 := fun α β _ =>
        LftLe Γ' (endLifetime Alpha α) (endLifetime Alpha β))
      (motive_2 := fun α _ =>
        LftDead Γ' (endLifetime Alpha α))
      (fun heq => LftLe.refl (congrArg (endLifetime Alpha) heq))
      (fun {α β} hc => by
        have hcΓ : (⟨α, β⟩ : LftConstraint) ∈ Γ.constraints := by
          simpa [LftCtx.killSet] using hc
        by_cases hα : α ∈ Alpha
        · simp only [endLifetime, LftMem, hα, ↓reduceIte]
          exact LftLe.deadLe LftDead.empty
        · by_cases hβ : β ∈ Alpha
          · have hdeadOrMem :=
              hgroup.2.2 β hβ α (LftLe.assum hcΓ)
            have hdead : LftDead Γ (some α) :=
              hdeadOrMem.resolve_right hα
            exact False.elim
              (hwf.not_lftDead_of_live (hwf ⟨α, β⟩ hcΓ).1 hdead)
          · simp only [endLifetime, LftMem, hα, hβ, ↓reduceIte]
            apply LftLe.assum
            simp only [Γ', LftCtx.endLifetimes, Set.mem_sdiff,
              LftConstraint.mentions]
            exact ⟨hcΓ, by simp [hα, hβ]⟩)
      (fun _ _ ih₀ ih₁ => LftLe.trans ih₀ ih₁)
      (fun _ ihdead => LftLe.deadLe ihdead)
      (fun {α} hnotLive => by
        by_cases hα : α ∈ Alpha
        · simpa [endLifetime, LftMem, hα] using
            (LftDead.empty : LftDead Γ' none)
        · simp only [endLifetime, LftMem, hα, ↓reduceIte]
          apply LftDead.mem
          intro hlive
          exact hnotLive hlive)
      LftDead.empty
      (fun _ _ ihdead ihle => LftDead.leDead ihdead ihle)
      h
  exact ⟨hmapLe, hmapDead⟩
theorem EndCtx.lftComp {Γ Γ' : LftCtx} {Alpha : Finset Lifetime}
    (hctx : EndCtx Γ Γ' Alpha) {p : Variance} {α β : Option Lifetime}
    (h : LftComp Γ p α β) :
    LftComp Γ' p (endLifetime Alpha α) (endLifetime Alpha β) := by
  cases p with
  | covariant => exact hctx.lftLe h
  | contravariant => exact hctx.lftLe h
  | invariant => exact ⟨hctx.lftLe h.1, hctx.lftLe h.2⟩

/-- `endLftArgs` is the pointwise `endLifetime`. -/
theorem endLftArgs_eq_map {Alpha : Finset Lifetime}
    {αs : List (Option Lifetime)} :
    endLftArgs Alpha αs = αs.map (endLifetime Alpha) := rfl

theorem EndCtx.kill {Γ Γ' : LftCtx} {Alpha : Finset Lifetime}
    (hctx : EndCtx Γ Γ' Alpha) (γ : Option Lifetime) :
    EndCtx (Γ.kill γ) (Γ'.kill (endLifetime Alpha γ)) Alpha := by
  have hmem : ∀ {x : Lifetime},
      ¬ LftLive (Γ.kill γ) x →
      LftDead (Γ'.kill (endLifetime Alpha γ))
        (endLifetime Alpha (some x)) := by
    intro x hx
    cases γ with
    | none =>
        exact (hctx.lftDead (LftDead.mem hx)).kill_mono _
    | some γ =>
        by_cases heq : x = γ
        · subst x
          by_cases hγ : γ ∈ Alpha
          · simpa [endLifetime, LftMem, hγ] using
              (LftDead.empty :
                LftDead (Γ'.kill (endLifetime Alpha (some γ))) none)
          · simp only [endLifetime, LftMem, hγ, ↓reduceIte]
            exact LftDead.mem (by
              intro hlive
              exact hlive.2 rfl)
        · have hxΓ : ¬ LftLive Γ x :=
            fun hlive => hx ⟨hlive, heq⟩
          exact (hctx.lftDead (LftDead.mem hxΓ)).kill_mono _
  constructor
  · intro α β h
    exact LftLe.rec
      (motive_1 := fun α β _ =>
        LftLe (Γ'.kill (endLifetime Alpha γ))
          (endLifetime Alpha α) (endLifetime Alpha β))
      (motive_2 := fun α _ =>
        LftDead (Γ'.kill (endLifetime Alpha γ))
          (endLifetime Alpha α))
      (fun heq => LftLe.refl (congrArg (endLifetime Alpha) heq))
      (fun hc =>
        (hctx.lftLe (LftLe.assum (by
          simpa only [LftCtx.kill_constraints] using hc))).kill_mono _)
      (fun _ _ ih₀ ih₁ => LftLe.trans ih₀ ih₁)
      (fun _ ih => LftLe.deadLe ih)
      (fun hx => hmem hx)
      LftDead.empty
      (fun _ _ ihdead ihle => LftDead.leDead ihdead ihle)
      h
  · intro α h
    exact LftDead.rec
      (motive_1 := fun α β _ =>
        LftLe (Γ'.kill (endLifetime Alpha γ))
          (endLifetime Alpha α) (endLifetime Alpha β))
      (motive_2 := fun α _ =>
        LftDead (Γ'.kill (endLifetime Alpha γ))
          (endLifetime Alpha α))
      (fun heq => LftLe.refl (congrArg (endLifetime Alpha) heq))
      (fun hc =>
        (hctx.lftLe (LftLe.assum (by
          simpa only [LftCtx.kill_constraints] using hc))).kill_mono _)
      (fun _ _ ih₀ ih₁ => LftLe.trans ih₀ ih₁)
      (fun _ ih => LftLe.deadLe ih)
      (fun hx => hmem hx)
      LftDead.empty
      (fun _ _ ihdead ihle => LftDead.leDead ihdead ihle)
      h
theorem Value.EndLifetimes.shape {Alpha : Finset Lifetime}
    {τ τ' : Value} (h : τ.EndLifetimes Alpha τ') :
    τ'.shape = τ.shape := by
  induction h with
  | lit hτ hτ' =>
      subst_vars
      rfl
  | var hτ hτ' =>
      subst_vars
      rfl
  | tuple hτ hτ' hlen hends ih =>
      subst_vars
      simp only [Value.shape, Shape.tuple.injEq]
      apply List.ext_getElem
      · simpa using hlen.symm
      · intro i hi hi'
        simpa only [List.getElem_map] using
          ih i (by simpa using hi')
  | mutBorrowDead hτ hτ' _ _ _ ihp ihc
  | mutBorrowLive hτ hτ' _ _ _ ihp ihc =>
      subst_vars
      simp only [Value.shape, ihp, ihc]
  | shrBorrowDead hτ hτ' _ _ ih
  | shrBorrowLive hτ hτ' _ _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | mutLoanDead hτ hτ' _ _ ih =>
      subst_vars
      simpa only [Value.shape] using ih
  | mutLoanLive hτ hτ' _ _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | shrLoanDead hτ hτ' _ _ ih =>
      subst_vars
      simpa only [Value.shape] using ih
  | shrLoanLive hτ hτ' _ _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | adt hτ hτ' hlen hends ih =>
      subst_vars
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlen.symm
      · intro j hj hj'
        simpa only [List.getElem_map] using ih j (by simpa using hj')
  | cons hτ hτ' hlenτ hendsτ _ _ ihτ _ =>
      subst_vars
      -- `Value.shape` sends a constructor application to the shape of its ADT
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ.symm
      · intro j hj hj'
        simpa only [List.getElem_map] using ihτ j (by simpa using hj')
  | box hτ hτ' _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | bot hτ hτ' =>
      subst_vars
      rfl

mutual
private def Value.ended (Alpha : Finset Lifetime) : Value → Value
  | .lit l => .lit l
  | .var name => .var name
  | .tuple τs => .tuple (Values.ended Alpha τs)
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (if LftMem α Alpha then none else α)
        (τ_p.ended Alpha) (τ_c.ended Alpha)
  | .shrBorrow α τ =>
      .shrBorrow (if LftMem α Alpha then none else α) (τ.ended Alpha)
  | .mutLoan α τ =>
      .mutLoan (if LftMem α Alpha then none else α) (τ.ended Alpha)
  | .shrLoan α τ =>
      .shrLoan (if LftMem α Alpha then none else α) (τ.ended Alpha)
  | .box τ => .box (τ.ended Alpha)
  | .adt T αs τs => .adt T (endLftArgs Alpha αs) (Values.ended Alpha τs)
  | .cons T n αs τs υs =>
      .cons T n (endLftArgs Alpha αs) (Values.ended Alpha τs) (Values.ended Alpha υs)
  | .bot τ => .bot τ

private def Values.ended (Alpha : Finset Lifetime) : List Value → List Value
  | [] => []
  | τ :: τs => τ.ended Alpha :: Values.ended Alpha τs
end

@[simp] private theorem Values.ended_length
    (Alpha : Finset Lifetime) (τs : List Value) :
    (Values.ended Alpha τs).length = τs.length := by
  induction τs with
  | nil => rfl
  | cons τ τs ih => simp [Values.ended, ih]

@[simp] private theorem Values.ended_get
    (Alpha : Finset Lifetime) (τs : List Value)
    (i : Nat) (hi : i < τs.length) :
    (Values.ended Alpha τs)[i]? = some ((τs[i]).ended Alpha) := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp only [Values.ended, List.getElem?_cons_succ]
          exact ih i (by simpa using hi)

private theorem Value.EndLifetimes.eq_ended
    {Alpha : Finset Lifetime} {τ τ' : Value}
    (h : τ.EndLifetimes Alpha τ') :
    τ' = τ.ended Alpha := by
  induction h with
  | lit hτ hτ' =>
      subst_vars
      rfl
  | var hτ hτ' =>
      subst_vars
      rfl
  | tuple hτ hτ' hlen hends ih =>
      subst_vars
      rename_i τs τs'
      apply congrArg Value.tuple
      apply List.ext_getElem
      · simpa using hlen.symm
      · intro i hi hi'
        obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp
          (Values.ended_get Alpha τs i (by grind))
        exact (ih i (by grind)).trans hget.symm
  | mutBorrowDead hτ hτ' hmem _ _ ihp ihc =>
      simp [hτ, hτ', Value.ended, hmem, ihp, ihc]
  | mutBorrowLive hτ hτ' hnot _ _ ihp ihc =>
      simp [hτ, hτ', Value.ended, hnot, ihp, ihc]
  | shrBorrowDead hτ hτ' hmem _ ih =>
      simp [hτ, hτ', Value.ended, hmem, ih]
  | shrBorrowLive hτ hτ' hnot _ ih =>
      simp [hτ, hτ', Value.ended, hnot, ih]
  | mutLoanDead hτ hτ' hmem _ ih =>
      simp [hτ, hτ', Value.ended, hmem, ih]
  | mutLoanLive hτ hτ' hnot _ ih =>
      simp [hτ, hτ', Value.ended, hnot, ih]
  | shrLoanDead hτ hτ' hmem _ ih =>
      simp [hτ, hτ', Value.ended, hmem, ih]
  | shrLoanLive hτ hτ' hnot _ ih =>
      simp [hτ, hτ', Value.ended, hnot, ih]
  | box hτ hτ' _ ih =>
      simp [hτ, hτ', Value.ended, ih]
  | adt hτ hτ' hlen hends ih =>
      subst_vars
      rename_i τs τs'
      simp only [Value.ended, Value.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlen.symm
      · intro j hj hj'
        obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp
          (Values.ended_get Alpha τs j (by grind))
        exact (ih j (by grind)).trans hget.symm
  | cons hτ hτ' hlenτ hendsτ hlenυ hendsυ ihτ ihυ =>
      subst_vars
      rename_i τs τs' υs υs'
      simp only [Value.ended, Value.cons.injEq, true_and]
      refine ⟨?_, ?_⟩
      · apply List.ext_getElem
        · simpa using hlenτ.symm
        · intro j hj hj'
          obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp
            (Values.ended_get Alpha τs j (by grind))
          exact (ihτ j (by grind)).trans hget.symm
      · apply List.ext_getElem
        · simpa using hlenυ.symm
        · intro k hk hk'
          obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp
            (Values.ended_get Alpha υs k (by grind))
          exact (ihυ k (by grind)).trans hget.symm
  | bot hτ hτ' =>
      subst_vars
      rfl

theorem Value.EndLifetimes.unique {Alpha : Finset Lifetime}
    {τ τ₀ τ₁ : Value}
    (h₀ : τ.EndLifetimes Alpha τ₀)
    (h₁ : τ.EndLifetimes Alpha τ₁) :
    τ₀ = τ₁ :=
  h₀.eq_ended.trans h₁.eq_ended.symm

theorem Value.EndLifetimes.mutBorrow_inv {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ_p τ_c out : Value}
    (h : (Value.mutBorrow α τ_p τ_c).EndLifetimes Alpha out) :
    ∃ τ'_p τ'_c,
      out = .mutBorrow (endLifetime Alpha α) τ'_p τ'_c ∧
      τ_p.EndLifetimes Alpha τ'_p ∧
      τ_c.EndLifetimes Alpha τ'_c := by
  cases h with
  | mutBorrowDead hτ hτ' hmem hp hc =>
      injection hτ
      subst_vars
      exact ⟨_, _, by simp [endLifetime, hmem], hp, hc⟩
  | mutBorrowLive hτ hτ' hnot hp hc =>
      injection hτ
      subst_vars
      exact ⟨_, _, by simp [endLifetime, hnot], hp, hc⟩
  | _ => simp_all

theorem Value.EndLifetimes.shrBorrow_inv {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ out : Value}
    (h : (Value.shrBorrow α τ).EndLifetimes Alpha out) :
    ∃ τ', out = .shrBorrow (endLifetime Alpha α) τ' ∧
      τ.EndLifetimes Alpha τ' := by
  cases h with
  | shrBorrowDead hsource hout hmem hinner =>
      injection hsource
      subst_vars
      exact ⟨_, by simp [endLifetime, hmem], hinner⟩
  | shrBorrowLive hsource hout hnot hinner =>
      injection hsource
      subst_vars
      exact ⟨_, by simp [endLifetime, hnot], hinner⟩
  | _ => simp_all

theorem Value.EndLifetimes.mutLoan_inv {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ out : Value}
    (h : (Value.mutLoan α τ).EndLifetimes Alpha out) :
    ∃ τ', out = .mutLoan (endLifetime Alpha α) τ' ∧
      τ.EndLifetimes Alpha τ' := by
  cases h with
  | mutLoanDead hsource hout hmem hinner =>
      injection hsource
      subst_vars
      exact ⟨_, by simp [endLifetime, hmem], hinner⟩
  | mutLoanLive hsource hout hnot hinner =>
      injection hsource
      subst_vars
      exact ⟨_, by simp [endLifetime, hnot], hinner⟩
  | _ => simp_all

theorem Value.EndLifetimes.shrLoan_inv {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ out : Value}
    (h : (Value.shrLoan α τ).EndLifetimes Alpha out) :
    ∃ τ', out = .shrLoan (endLifetime Alpha α) τ' ∧
      τ.EndLifetimes Alpha τ' := by
  cases h with
  | shrLoanDead hsource hout hmem hinner =>
      injection hsource
      subst_vars
      exact ⟨_, by simp [endLifetime, hmem], hinner⟩
  | shrLoanLive hsource hout hnot hinner =>
      injection hsource
      subst_vars
      exact ⟨_, by simp [endLifetime, hnot], hinner⟩
  | _ => simp_all

theorem Value.EndLifetimes.adt_inv {Alpha : Finset Lifetime}
    {T : String} {αs : List (Option Lifetime)} {τs : List Value} {out : Value}
    (h : (Value.adt T αs τs).EndLifetimes Alpha out) :
    ∃ τe, out = .adt T (endLftArgs Alpha αs) τe ∧
      ∃ _hlen : τs.length = τe.length,
        ∀ j (hj : j < τs.length),
          τs[j].EndLifetimes Alpha (τe[j]'(by omega)) := by
  cases h with
  | adt hsource hout hlen hargs =>
      injection hsource with hT hα hτ
      subst_vars
      exact ⟨_, rfl, hlen, hargs⟩
  | _ => simp_all

theorem Value.EndLifetimes.cons_inv {Alpha : Finset Lifetime}
    {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {τs υs : List Value} {out : Value}
    (h : (Value.cons T n αs τs υs).EndLifetimes Alpha out) :
    ∃ τe υe, out = .cons T n (endLftArgs Alpha αs) τe υe ∧
      ∃ _hlenτ : τs.length = τe.length,
      ∃ _hlenυ : υs.length = υe.length,
        (∀ j (hj : j < τs.length),
          τs[j].EndLifetimes Alpha (τe[j]'(by omega))) ∧
        ∀ k (hk : k < υs.length),
          υs[k].EndLifetimes Alpha (υe[k]'(by omega)) := by
  cases h with
  | cons hsource hout hlenτ hargs hlenυ hfields =>
      injection hsource with hT hn hα hτ hυ
      subst_vars
      exact ⟨_, _, rfl, hlenτ, hlenυ, hargs, hfields⟩
  | _ => simp_all

theorem Compat.endLifetimes {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Compat D τ₀ τ₁)
    (h₀ : τ₀.EndLifetimes Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes Alpha τ'₁) :
    Compat D τ'₀ τ'₁ :=
  Compat.ofShape (h₀.shape.trans (h.toShape.trans h₁.shape.symm))

private theorem tupleComponents_size_lt {as bs : List Value}
    {n i : Nat}
    (hsize : sizeOf (Value.tuple as) + sizeOf (Value.tuple bs) < n + 1)
    (hia : i < as.length) (hib : i < bs.length) :
    sizeOf as[i] + sizeOf bs[i] < n := by
  have ha := Value.getElem_size_lt as i hia
  have hb := Value.getElem_size_lt bs i hib
  omega

private theorem tupleComponent_size_lt {as : List Value}
    {n i : Nat}
    (hsize : sizeOf (Value.tuple as) < n + 1)
    (hi : i < as.length) :
    sizeOf as[i] < n := by
  have ha := Value.getElem_size_lt as i hi
  omega

theorem SharedSubtype.endLifetimes {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Alpha : Finset Lifetime} (hctx : EndCtx Γ Γ' Alpha)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (h₀ : τ₀.EndLifetimes Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes Alpha τ'₁) :
    SharedSubtype D Δ Γ' τ'₀ τ'₁ := by
  induction h using SharedSubtype.rec
    (motive_2 := fun Γ p τ τ' _ =>
      ∀ {Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Alpha →
        τ.EndLifetimes Alpha σ₀ → τ'.EndLifetimes Alpha σ₁ →
        SharedSubtypeV D Δ Γ' p σ₀ σ₁)
    generalizing Γ' τ'₀ τ'₁ with
  | refl heq =>
      subst heq
      exact .refl (h₀.unique h₁)
  | mutBorrow he₀ he₁ hle hc hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₀) h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .mutBorrow rfl rfl (hctx.lftLe hle)
        (hc.endLifetimes ha_p hb_p) (ih hctx ha_c hb_c)
  | shrBorrow he₀ he₁ hle hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle) (ih hctx ha hb)
  | mutLoan he₀ he₁ hle hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle) (ih hctx ha hb)
  | shrLoan he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrLoan rfl rfl (ih hctx ha hb)
  | box he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      cases h₀ with
      | box hsource hout₀ ha =>
        injection hsource
        subst_vars
        cases h₁ with
        | box hsource hout₁ hb =>
          injection hsource
          subst_vars
          exact .box rfl rfl (ih hctx ha hb)
        | _ => simp_all
      | _ => simp_all
  | tuple he₀ he₁ hlen hsubs ih =>
      rename_i τs τs'
      subst he₀
      subst he₁
      cases h₀ with
      | tuple hsource hout₀ hlenA ha =>
        injection hsource
        subst_vars
        cases h₁ with
        | tuple hsource hout₁ hlenB hb =>
          injection hsource
          subst_vars
          exact .tuple rfl rfl
            (hlenA.symm.trans (hlen.trans hlenB))
            (fun i hi =>
              ih i (by grind) hctx
                (ha i (by grind))
                (hb i (by grind)))
        | _ => simp_all
      | _ => simp_all
  | bot he₀ he₁ hc =>
      subst he₀
      subst he₁
      cases h₁ with
      | bot hsource hout =>
        injection hsource
        subst_vars
        exact .bot rfl rfl
          (Compat.ofShape (h₀.shape.trans hc.toShape))
      | _ => simp_all
  | mutBorrowDeadRight he₁ hdead hc =>
      subst he₁
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .mutBorrowDeadRight rfl
        (hctx.lftDead hdead)
        (hc.endLifetimes h₀ (hout₁ ▸ h₁))
  | shrBorrowDeadRight he₁ hdead hc =>
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .shrBorrowDeadRight rfl
        (hctx.lftDead hdead)
        (hc.endLifetimes h₀ (hout₁ ▸ h₁))
  | mutLoanDeadLeft he₀ he₁ hdead hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      exact .mutLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih hctx ha h₁)
  | shrLoanLeft he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      apply SharedSubtype.shrLoanLeft
      · rfl
      · rfl
      · exact ih hctx ha h₁
  | mutLoanRight he₀ he₁ hinner ih =>
      rename_i v₀ v₁ α τ τ'
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      apply SharedSubtype.mutLoanRight
      · rfl
      · rfl
      · by_cases hm : LftMem α Alpha
        · have hkill := hctx.kill α
          simp [endLifetime, hm] at hkill
          simpa [endLifetime, hm] using ih hkill h₀ hb
        · have hkill := hctx.kill α
          simp [endLifetime, hm] at hkill
          simpa [endLifetime, hm] using ih hkill h₀ hb
  | shrLoanRight he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .shrLoanRight rfl rfl (ih hctx h₀ hb)
  | adt he₀ he₁ hlookup hlenα hlfts hlenτ hargs ih =>
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₀) h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      refine .adt rfl rfl hlookup (by simpa [endLftArgs] using hlenα)
        (fun i hi => ?_) (by omega) (fun j hj => ?_)
      · have hlft := hlfts i (by simpa [endLftArgs] using hi)
        simpa only [endLftArgs_eq_map, List.getElem_map] using
          hctx.lftComp hlft
      · exact ih j (by omega) hctx (hend₀ j (by omega)) (hend₁ j (by omega))
  | cons he₀ he₁ hadt hlenυ hfields ihadt ihυ =>
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₀) h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      refine .cons rfl rfl ?_ (by omega) (fun k hk => ?_)
      · exact ihadt hctx (.adt rfl rfl hlenτ₀ hendτ₀)
          (.adt rfl rfl hlenτ₁ hendτ₁)
      · exact ihυ k (by omega) hctx (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  | consAdt
  | adtStruct =>
      -- BLOCKER: these two rules compare the field values against the
      -- *instantiated declared* field types `T_d.fieldTypes n ᾱ'? τ̄'`, which
      -- `End-Adt`/`End-Cons` rewrite through `endLftArgs` on the arguments
      -- only.  Relating `fieldTypes n (endLftArgs ᾱ'?) τ̄_e` to
      -- `endLifetimes (fieldTypes n ᾱ'? τ̄')` is exactly the soundness of the
      -- declared variances (`WfVariance`, `doc/BC/13-adt.typ`), which this
      -- statement does not assume, plus the declared arity of `ᾱ'?` (see the
      -- note in `BC.SharedSubtype.substLifetimes`,
      -- `LLBCA/Proofs/Sim/Reorg/Substitution.lean`).
      sorry
  | covariant _ ih =>
      rename_i hctx' hs₀ hs₁
      exact .covariant (ih hctx' hs₀ hs₁)
  | contravariant _ ih =>
      rename_i hctx' hs₀ hs₁
      exact .contravariant (ih hctx' hs₁ hs₀)
  | invariant _ _ ih ih' =>
      rename_i hctx' hs₀ hs₁
      exact .invariant (ih hctx' hs₀ hs₁) (ih' hctx' hs₁ hs₀)
private theorem endSubtypeForget {D : DeclCtx} {Δ : TyVarCtx} : ∀ n,
    (∀ {Γ Γ' : LftCtx} {Alpha : Finset Lifetime}
      {τ₀ τ₁ τ'₀ τ'₁ : Value},
      EndCtx Γ Γ' Alpha →
      Subtype D Δ Γ τ₀ τ₁ →
      τ₀.EndLifetimes Alpha τ'₀ →
      τ₁.EndLifetimes Alpha τ'₁ →
      sizeOf τ₀ + sizeOf τ₁ < n →
      Subtype D Δ Γ' τ'₀ τ'₁) ∧
    (∀ {Γ Γ' : LftCtx} {Alpha : Finset Lifetime}
      {inside : Bool} {τ τ' : Value},
      EndCtx Γ Γ' Alpha →
      Forgettable D Δ Γ inside τ →
      τ.EndLifetimes Alpha τ' →
      sizeOf τ < n →
      Forgettable D Δ Γ' inside τ') := by
  intro n
  induction n with
  | zero =>
      exact ⟨fun _ _ _ _ hsize => by omega,
        fun _ _ _ hsize => by omega⟩
  | succ n ih =>
      constructor
      · intro Γ Γ' Alpha τ₀ τ₁ τ'₀ τ'₁ hctx hsub h₀ h₁ hsize
        cases hsub with
        | refl heq =>
            subst heq
            exact .refl (h₀.unique h₁)
        | mutBorrow he₀ he₁ hle hp hc =>
            subst he₀
            subst he₁
            obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
              Value.EndLifetimes.mutBorrow_inv (out := τ'₀) h₀
            obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
              Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
            rw [hout₀, hout₁]
            exact .mutBorrow rfl rfl (hctx.lftLe hle)
              (ih.1 hctx hp hb_p ha_p (by simp_all; omega))
              (ih.1 hctx hc ha_c hb_c (by simp_all; omega))
        | shrBorrow he₀ he₁ hle hshared =>
            subst he₀
            subst he₁
            obtain ⟨a, hout₀, ha⟩ :=
              Value.EndLifetimes.shrBorrow_inv (out := τ'₀) h₀
            obtain ⟨b, hout₁, hb⟩ :=
              Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
            rw [hout₀, hout₁]
            exact .shrBorrow rfl rfl (hctx.lftLe hle)
              (hshared.endLifetimes hctx ha hb)
        | mutLoan he₀ he₁ hle hinner =>
            subst he₀
            subst he₁
            obtain ⟨a, hout₀, ha⟩ :=
              Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
            obtain ⟨b, hout₁, hb⟩ :=
              Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
            rw [hout₀, hout₁]
            exact .mutLoan rfl rfl (hctx.lftLe hle)
              (ih.1 hctx hinner ha hb (by simp_all; omega))
        | shrLoan he₀ he₁ hle hinner =>
            subst he₀
            subst he₁
            obtain ⟨a, hout₀, ha⟩ :=
              Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
            obtain ⟨b, hout₁, hb⟩ :=
              Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
            rw [hout₀, hout₁]
            exact .shrLoan rfl rfl (hctx.lftLe hle)
              (ih.1 hctx hinner ha hb (by simp_all; omega))
        | box he₀ he₁ hinner =>
            subst he₀
            subst he₁
            cases h₀ with
            | box hsource hout ha =>
              injection hsource
              subst_vars
              cases h₁ with
              | box hsource hout hb =>
                injection hsource
                subst_vars
                exact .box rfl rfl
                  (ih.1 hctx hinner ha hb (by simp_all; omega))
              | _ => simp_all
            | _ => simp_all
        | tuple he₀ he₁ hhead htail =>
            rename_i τs τs'
            subst he₀
            subst he₁
            cases h₀ with
            | tuple hsource hout hlenA ha =>
              injection hsource
              subst_vars
              cases h₁ with
              | tuple hsource hout hlenB hb =>
                injection hsource
                subst_vars
                exact .tuple rfl rfl
                  (hlenA.symm.trans (hhead.trans hlenB))
                  (fun i hi => by
                    have hsub := htail i (by omega)
                    have hendedLeft := ha i (by omega)
                    have hendedRight := hb i (by omega)
                    exact ih.1 hctx hsub hendedLeft hendedRight
                      (tupleComponents_size_lt hsize
                        (by omega) (by omega)))
              | _ => simp_all
            | _ => simp_all
        | bot he₀ he₁ hforget hc =>
            subst he₀
            subst he₁
            cases h₁ with
            | bot hsource hout =>
              injection hsource
              subst_vars
              exact .bot rfl rfl
                (ih.2 hctx hforget h₀ (by simp_all; omega))
                (Compat.ofShape (hc.toShape.trans h₀.shape.symm))
            | _ => simp_all
        | mutBorrowDeadRight he₁ hdead hforget hpc hc =>
            subst he₁
            obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
              Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
            rw [hout₁]
            exact .mutBorrowDeadRight rfl
              (hctx.lftDead hdead)
              (ih.2 hctx hforget h₀ (by simp_all; omega))
              (hpc.endLifetimes hb_p hb_c)
              (hc.endLifetimes h₀ (hout₁ ▸ h₁))
        | shrBorrowDeadRight he₁ hdead hforget hc =>
            subst he₁
            obtain ⟨b, hout₁, hb⟩ :=
              Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
            rw [hout₁]
            exact .shrBorrowDeadRight rfl
              (hctx.lftDead hdead)
              (ih.2 hctx hforget h₀ (by simp_all; omega))
              (hc.endLifetimes h₀ (hout₁ ▸ h₁))
        | mutLoanDeadLeft he₀ he₁ hdead hinner =>
            subst he₀
            subst he₁
            obtain ⟨a, hout₀, ha⟩ :=
              Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
            rw [hout₀]
            exact .mutLoanDeadLeft rfl rfl
              (hctx.lftDead hdead)
              (ih.1 hctx hinner ha h₁ (by simp_all; omega))
        | shrLoanDeadLeft he₀ he₁ hdead hinner =>
            subst he₀
            subst he₁
            obtain ⟨a, hout₀, ha⟩ :=
              Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
            rw [hout₀]
            exact .shrLoanDeadLeft rfl rfl
              (hctx.lftDead hdead)
              (ih.1 hctx hinner ha h₁ (by simp_all; omega))
        | mutLoanRight he₀ he₁ hinner hforget =>
            subst he₀
            subst he₁
            obtain ⟨b, hout₁, hb⟩ :=
              Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
            rw [hout₁]
            apply Subtype.mutLoanRight
            · rfl
            · rfl
            · exact ih.1 (hctx.kill _) hinner h₀ hb
                (by simp_all; omega)
            · exact ih.2 hctx hforget h₀ (by simp_all; omega)
        | mutLoanSame he₀ he₁ hinner =>
            subst he₀
            subst he₁
            obtain ⟨b, hout₁, hb⟩ :=
              Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
            rw [hout₁]
            exact .mutLoanSame rfl rfl
              (ih.1 hctx hinner h₀ hb (by simp_all; omega))
        | shrLoanRight he₀ he₁ hinner =>
            subst he₀
            subst he₁
            obtain ⟨b, hout₁, hb⟩ :=
              Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
            rw [hout₁]
            apply Subtype.shrLoanRight
            · rfl
            · rfl
            · exact ih.1 hctx hinner h₀ hb (by simp_all; omega)
        | adt he₀ he₁ hlookup hlenα hlfts hlenτ hargs =>
            subst he₀
            subst he₁
            obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
              Value.EndLifetimes.adt_inv (out := τ'₀) h₀
            obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
              Value.EndLifetimes.adt_inv (out := τ'₁) h₁
            subst hout₀
            subst hout₁
            rename_i T T_d αs αs' τs τs'
            refine .adt rfl rfl hlookup (by simpa [endLftArgs] using hlenα)
              (fun i hi => ?_) (by omega) (fun j hj => ?_)
            · have hlft := hlfts i (by simpa [endLftArgs] using hi)
              simpa only [endLftArgs_eq_map, List.getElem_map] using
                hctx.lftComp hlft
            · have hj₀ : j < τs.length := by omega
              have hsizej : sizeOf τs[j] + sizeOf τs'[j] < n := by
                have hleft := Values.getElem_sizeOf_lt τs j hj₀
                have hright := Values.getElem_sizeOf_lt τs' j (by omega)
                simp only [Value.adt.sizeOf_spec] at hsize
                omega
              have harg := hargs j hj₀
              generalize T_d.tyVarVariance j = p at harg ⊢
              cases harg with
              | covariant harg =>
                  exact .covariant (ih.1 hctx harg (hend₀ j hj₀)
                    (hend₁ j (by omega)) hsizej)
              | contravariant harg =>
                  exact .contravariant (ih.1 hctx harg
                    (hend₁ j (by omega)) (hend₀ j hj₀) (by omega))
              | invariant harg harg' =>
                  exact .invariant
                    (ih.1 hctx harg (hend₀ j hj₀) (hend₁ j (by omega)) hsizej)
                    (ih.1 hctx harg' (hend₁ j (by omega)) (hend₀ j hj₀)
                      (by omega))
        | cons he₀ he₁ hadt hlenυ hfields =>
            subst he₀
            subst he₁
            obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
              Value.EndLifetimes.cons_inv (out := τ'₀) h₀
            obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
              Value.EndLifetimes.cons_inv (out := τ'₁) h₁
            subst hout₀
            subst hout₁
            rename_i T nc αs αs' τs τs' υs υs'
            refine .cons rfl rfl ?_ (by omega) (fun k hk => ?_)
            · refine ih.1 hctx hadt (.adt rfl rfl hlenτ₀ hendτ₀)
                (.adt rfl rfl hlenτ₁ hendτ₁) ?_
              have hposυ : 0 < sizeOf υs := by
                cases υs with
                | nil => simp
                | cons a l => simp; omega
              have hposυ' : 0 < sizeOf υs' := by
                cases υs' with
                | nil => simp
                | cons a l => simp; omega
              simp only [Value.cons.sizeOf_spec, Value.adt.sizeOf_spec]
                at hsize ⊢
              omega
            · have hk₀ : k < υs.length := by omega
              refine ih.1 hctx (hfields k hk₀) (hendυ₀ k hk₀)
                (hendυ₁ k (by omega)) ?_
              have hleft := Values.getElem_sizeOf_lt υs k hk₀
              have hright := Values.getElem_sizeOf_lt υs' k (by omega)
              simp only [Value.cons.sizeOf_spec] at hsize
              omega
        | consAdt
        | adtStruct =>
            -- BLOCKER: these two rules compare the field values against the
            -- *instantiated declared* field types
            -- `T_d.fieldTypes n ᾱ'? τ̄'`, which `End-Adt`/`End-Cons` rewrite
            -- through `endLftArgs` on the arguments only.  Relating
            -- `fieldTypes n (endLftArgs ᾱ'?) τ̄_e` to
            -- `endLifetimes (fieldTypes n ᾱ'? τ̄')` is exactly the soundness of
            -- the declared variances (`WfVariance`, `doc/BC/13-adt.typ`), which
            -- this statement does not assume, plus the declared arity of `ᾱ'?`
            -- (see the note in `BC.SharedSubtype.substLifetimes`,
            -- `LLBCA/Proofs/Sim/Reorg/Substitution.lean`).
            sorry
      · intro Γ Γ' Alpha inside τ τ' hctx hforget hend hsize
        cases hforget with
        | box hv hinner =>
            subst hv
            cases hend with
            | box hsource hout hended =>
              injection hsource
              subst_vars
              exact .box rfl
                (ih.2 hctx hinner hended (by simp_all; omega))
            | var hsource _ => cases hsource
            | _ => simp_all
        | tuple hv hsubs =>
            rename_i τs
            subst hv
            cases hend with
            | tuple hsource hout hlen houts =>
              injection hsource
              subst_vars
              exact .tuple rfl (fun i hi => by
                have hforget := hsubs i (by omega)
                have hended := houts i (by omega)
                exact ih.2 hctx hforget hended
                  (tupleComponent_size_lt hsize (by omega)))
            | lit hsource _ => cases hsource
            | var hsource _ => cases hsource
            | mutBorrowDead hsource _ _ _ _ => cases hsource
            | mutBorrowLive hsource _ _ _ _ => cases hsource
            | shrBorrowDead hsource _ _ _ => cases hsource
            | shrBorrowLive hsource _ _ _ => cases hsource
            | mutLoanDead hsource _ _ _ => cases hsource
            | mutLoanLive hsource _ _ _ => cases hsource
            | shrLoanDead hsource _ _ _ => cases hsource
            | shrLoanLive hsource _ _ _ => cases hsource
            | box hsource _ _ => cases hsource
            | bot hsource _ => cases hsource
            | adt hsource _ _ _ => cases hsource
            | cons hsource _ _ _ _ _ => cases hsource
        | lit hv =>
            subst hv
            cases hend with
            | lit hsource hout =>
              injection hsource
              subst_vars
              exact .lit rfl
            | var hsource _ => cases hsource
            | tuple hsource _ _ _ => cases hsource
            | mutBorrowDead hsource _ _ _ _ => cases hsource
            | mutBorrowLive hsource _ _ _ _ => cases hsource
            | shrBorrowDead hsource _ _ _ => cases hsource
            | shrBorrowLive hsource _ _ _ => cases hsource
            | mutLoanDead hsource _ _ _ => cases hsource
            | mutLoanLive hsource _ _ _ => cases hsource
            | shrLoanDead hsource _ _ _ => cases hsource
            | shrLoanLive hsource _ _ _ => cases hsource
            | box hsource _ _ => cases hsource
            | bot hsource _ => cases hsource
            | adt hsource _ _ _ => cases hsource
            | cons hsource _ _ _ _ _ => cases hsource
        | var hv hconstraint hmono =>
            subst hv
            cases hend with
            | var hsource hout =>
              injection hsource
              subst_vars
              exact .var rfl hconstraint hmono
            | lit hsource _ => cases hsource
            | tuple hsource _ _ _ => cases hsource
            | mutBorrowDead hsource _ _ _ _ => cases hsource
            | mutBorrowLive hsource _ _ _ _ => cases hsource
            | shrBorrowDead hsource _ _ _ => cases hsource
            | shrBorrowLive hsource _ _ _ => cases hsource
            | mutLoanDead hsource _ _ _ => cases hsource
            | mutLoanLive hsource _ _ _ => cases hsource
            | shrLoanDead hsource _ _ _ => cases hsource
            | shrLoanLive hsource _ _ _ => cases hsource
            | box hsource _ _ => cases hsource
            | bot hsource _ => cases hsource
            | adt hsource _ _ _ => cases hsource
            | cons hsource _ _ _ _ _ => cases hsource
        | mutBorrow hv hsub hcurrent =>
            subst hv
            obtain ⟨out_p, out_c, hout, hp, hc⟩ :=
              Value.EndLifetimes.mutBorrow_inv (out := τ') hend
            rw [hout]
            exact .mutBorrow rfl
              (ih.1 (hctx.kill _) hsub hc hp (by
                simp only [Value.mutBorrow.sizeOf_spec] at hsize
                omega))
              (ih.2 hctx hcurrent hc (by
                simp only [Value.mutBorrow.sizeOf_spec] at hsize
                omega))
        | mutBorrowEndable hv hsub =>
            subst hv
            obtain ⟨out_p, out_c, hout, hp, hc⟩ :=
              Value.EndLifetimes.mutBorrow_inv (out := τ') hend
            rw [hout]
            exact .mutBorrowEndable rfl
              (ih.1 hctx hsub hc hp (by
                simp only [Value.mutBorrow.sizeOf_spec] at hsize
                omega))
        | shrBorrow hv =>
            subst hv
            obtain ⟨out, hout, hinner⟩ :=
              Value.EndLifetimes.shrBorrow_inv (out := τ') hend
            rw [hout]
            exact .shrBorrow rfl
        | mutLoan hv hinner hallow =>
            subst hv
            obtain ⟨out, hout, houtInner⟩ :=
              Value.EndLifetimes.mutLoan_inv (out := τ') hend
            rw [hout]
            exact .mutLoan rfl
              (ih.2 hctx hinner houtInner (by
                simp only [Value.mutLoan.sizeOf_spec] at hsize
                omega))
              (hallow.imp_right hctx.lftDead)
        | shrLoan hv hinner hallow =>
            subst hv
            obtain ⟨out, hout, houtInner⟩ :=
              Value.EndLifetimes.shrLoan_inv (out := τ') hend
            rw [hout]
            exact .shrLoan rfl
              (ih.2 hctx hinner houtInner (by
                simp only [Value.shrLoan.sizeOf_spec] at hsize
                omega))
              (hallow.imp_right hctx.lftDead)
        | bot hv =>
            subst hv
            cases hend with
            | bot hsource hout =>
              injection hsource
              subst_vars
              exact .bot rfl
            | lit hsource _ => cases hsource
            | var hsource _ => cases hsource
            | tuple hsource _ _ _ => cases hsource
            | mutBorrowDead hsource _ _ _ _ => cases hsource
            | mutBorrowLive hsource _ _ _ _ => cases hsource
            | shrBorrowDead hsource _ _ _ => cases hsource
            | shrBorrowLive hsource _ _ _ => cases hsource
            | mutLoanDead hsource _ _ _ => cases hsource
            | mutLoanLive hsource _ _ _ => cases hsource
            | shrLoanDead hsource _ _ _ => cases hsource
            | shrLoanLive hsource _ _ _ => cases hsource
            | box hsource _ _ => cases hsource
            | adt hsource _ _ _ => cases hsource
            | cons hsource _ _ _ _ _ => cases hsource
        | adt hv hlookup hforget hCinside hvars =>
            rename_i T T_d C αs τs
            subst hv
            obtain ⟨τe, hout, hlen, hends⟩ :=
              Value.EndLifetimes.adt_inv (out := τ') hend
            subst hout
            refine .adt rfl hlookup hforget hCinside (fun j hj i_j hC => ?_)
            have hj₀ : j < τs.length := by omega
            refine ih.2 hctx (hvars j hj₀ i_j hC) (hends j hj₀) ?_
            have hleft := Values.getElem_sizeOf_lt τs j hj₀
            simp only [Value.adt.sizeOf_spec] at hsize
            omega
        | cons hv hlookup hforget hfields =>
            rename_i T nc T_d C αs τs υs
            subst hv
            obtain ⟨τe, υe, hout, hlenτ, hlenυ, hendτ, hendυ⟩ :=
              Value.EndLifetimes.cons_inv (out := τ') hend
            subst hout
            refine .cons rfl hlookup hforget (fun k hk => ?_)
            have hk₀ : k < υs.length := by omega
            refine ih.2 hctx (hfields k hk₀) (hendυ k hk₀) ?_
            have hleft := Values.getElem_sizeOf_lt υs k hk₀
            simp only [Value.cons.sizeOf_spec] at hsize
            omega
theorem Subtype.endLifetimesCtx {D : DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Alpha : Finset Lifetime}
    (hctx : EndCtx Γ Γ' Alpha)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ τ₀ τ₁)
    (h₀ : τ₀.EndLifetimes Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes Alpha τ'₁) :
    Subtype D Δ Γ' τ'₀ τ'₁ :=
  (endSubtypeForget (sizeOf τ₀ + sizeOf τ₁ + 1)).1
    hctx h h₀ h₁ (by omega)
theorem Forgettable.endLifetimesCtx {D : DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Alpha : Finset Lifetime}
    (hctx : EndCtx Γ Γ' Alpha)
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ inside τ)
    (hend : τ.EndLifetimes Alpha τ') :
    Forgettable D Δ Γ' inside τ' :=
  (endSubtypeForget (sizeOf τ + 1)).2
    hctx h hend (by omega)
theorem Subtype.endLifetimes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ τ₀ τ₁)
    (h₀ : τ₀.EndLifetimes Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes Alpha τ'₁) :
    Subtype D Δ (Γ.killSet Alpha) τ'₀ τ'₁ :=
  h.endLifetimesCtx (EndCtx.of_group hgroup) h₀ h₁

theorem SharedSubtype.endLifetimes_killSet {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (h₀ : τ₀.EndLifetimes Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes Alpha τ'₁) :
    SharedSubtype D Δ (Γ.killSet Alpha) τ'₀ τ'₁ :=
  h.endLifetimes (EndCtx.of_group hgroup) h₀ h₁

theorem Forgettable.endLifetimes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ inside τ)
    (hend : τ.EndLifetimes Alpha τ') :
    Forgettable D Δ (Γ.killSet Alpha) inside τ' :=
  h.endLifetimesCtx (EndCtx.of_group hgroup) hend

theorem Forgettable.endLifetimes_top {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {τ τ' : Value} (h : Forgettable D Δ Γ false τ)
    (hend : τ.EndLifetimes Alpha τ') :
    Forgettable D Δ (Γ.killSet Alpha) false τ' :=
  h.endLifetimes hgroup hend

private inductive EndingPolarity where
  | positive
  | negative

private def EndingPolarity.flip : EndingPolarity → EndingPolarity
  | .positive => .negative
  | .negative => .positive

private def EndingPolarity.toBool : EndingPolarity → Bool
  | .positive => true
  | .negative => false

private def EndingSubtype (D : DeclCtx) (Δ : TyVarCtx) (polarity : EndingPolarity)
    (Γ : LftCtx) (regular strong : Value) : Prop :=
  match polarity with
  | .positive => Subtype D Δ Γ regular strong
  | .negative => Subtype D Δ Γ strong regular

private def EndingSharedSubtype (D : DeclCtx) (Δ : TyVarCtx) (polarity : EndingPolarity)
    (Γ : LftCtx) (regular strong : Value) : Prop :=
  match polarity with
  | .positive => SharedSubtype D Δ Γ regular strong
  | .negative => SharedSubtype D Δ Γ strong regular

theorem Value.StrongEndLifetimes.shape
    {Alpha : Finset Lifetime} {τ τ' : Value}
    (h : τ.StrongEndLifetimes D Alpha τ') :
    τ'.shape = τ.shape := by
  induction h with
  | lit hτ hτ' =>
      subst_vars
      rfl
  | var hτ hτ' =>
      subst_vars
      rfl
  | tuple hτ hτ' hlen _ ih =>
      subst_vars
      simp only [Value.shape, Shape.tuple.injEq]
      apply List.ext_getElem
      · simpa using hlen.symm
      · intro i hi hi'
        simpa only [List.getElem_map] using
          ih i (by simpa using hi')
  | box hτ hτ' _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | mutBorrowDead hτ hτ' _ hcompat =>
      subst_vars
      simpa only [Value.shape] using hcompat.toShape
  | mutBorrowLive hτ hτ' _ _ _ _ ihp ihc =>
      subst_vars
      simp only [Value.shape, ihp, ihc]
  | shrBorrowDead hτ hτ' _ hcompat =>
      subst_vars
      simpa only [Value.shape] using hcompat.toShape
  | shrBorrowLive hτ hτ' _ _ _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | mutLoanDead hτ hτ' _ _ ih =>
      subst_vars
      simpa only [Value.shape] using ih
  | mutLoanLive hτ hτ' _ _ _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | shrLoanDead hτ hτ' _ _ ih =>
      subst_vars
      simpa only [Value.shape] using ih
  | shrLoanLive hτ hτ' _ _ _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | bot hτ hτ' =>
      subst_vars
      rfl
  | adt hτ hτ' hlen hends ih =>
      subst_vars
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlen.symm
      · intro j hj hj'
        simpa only [List.getElem_map] using ih j (by simpa using hj')
  | cons hτ hτ' hlenτ hendsτ _ _ ihτ _ =>
      subst_vars
      -- `Value.shape` sends a constructor application to the shape of its ADT
      simp only [Value.shape, Shape.adt.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlenτ.symm
      · intro j hj hj'
        simpa only [List.getElem_map] using ihτ j (by simpa using hj')
private theorem LftCtx.kill_killSet_eq
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime}
    (h : α = none ∨ LftMem α Alpha) :
    (Γ.kill α).killSet Alpha = Γ.killSet Alpha := by
  rcases h with rfl | h
  · rfl
  · cases α with
    | none =>
        simp [LftMem] at h
    | some β =>
        simp only [LftMem] at h
        cases Γ with
        | mk live frozen constraints =>
            simp only [LftCtx.kill, LftCtx.killSet]
            have hβ : β ∈ (Alpha : Set Lifetime) := h
            congr 1
            · ext x
              simp only [Set.mem_sdiff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨⟨hx, hne⟩, hnot⟩
                exact ⟨hx, hnot⟩
              · rintro ⟨hx, hnot⟩
                exact ⟨⟨hx, fun heq => hnot (heq ▸ hβ)⟩, hnot⟩
            · ext x
              simp only [Set.mem_sdiff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨⟨hx, hne⟩, hnot⟩
                exact ⟨hx, hnot⟩
              · rintro ⟨hx, hnot⟩
                exact ⟨⟨hx, fun heq => hnot (heq ▸ hβ)⟩, hnot⟩

private theorem Value.endLifetimes_strongEnd_shared {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ τ_e τ_s : Value}
    (hend : τ.EndLifetimes Alpha τ_e)
    (hstrong : τ.StrongEndLifetimes D Alpha τ_s)
    (polarity : EndingPolarity)
    (hvalueWf : τ.WellFormed D) :
    EndingSharedSubtype D Δ polarity (Γ.endLifetimes Alpha) τ_e τ_s := by
  induction hstrong generalizing τ_e polarity with
  | lit hτ hτs =>
      subst hτ
      subst hτs
      cases hend with
      | lit hsource hout =>
        injection hsource
        subst_vars
        cases polarity
        · exact SharedSubtype.refl rfl
        · exact SharedSubtype.refl rfl
      | _ => simp_all
  | var hτ hτs =>
      subst hτ
      subst hτs
      cases hend with
      | var hsource hout =>
        injection hsource
        subst_vars
        cases polarity
        · exact SharedSubtype.refl rfl
        · exact SharedSubtype.refl rfl
      | _ => simp_all
  | tuple hτ hτs hlenStrong hstrongs ih =>
      rename_i τs ss
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
      cases hend with
      | tuple hsource hout hlenEnd hends =>
        injection hsource
        subst_vars
        cases polarity
        · exact .tuple rfl rfl
            (hlenEnd.symm.trans hlenStrong)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .positive
                (hvalueWf _ (List.getElem_mem (by grind))))
        · exact .tuple rfl rfl
            (hlenStrong.symm.trans hlenEnd)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .negative
                (hvalueWf _ (List.getElem_mem (by grind))))
      | _ => simp_all
  | box hτ hτs hstrong ih =>
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
      cases hend with
      | box hsource hout hended =>
        injection hsource
        subst_vars
        cases polarity
        · exact .box rfl rfl (ih hended .positive hvalueWf)
        · exact .box rfl rfl (ih hended .negative hvalueWf)
      | _ => simp_all
  | mutBorrowDead hτ hτs hdead hcompat =>
      rename_i τ_p τ_c τ_b α
      subst hτ
      subst hτs
      obtain ⟨τ_ep, τ_ec, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      have hend' :
          Value.EndLifetimes Alpha (.mutBorrow α τ_p τ_c)
            (.mutBorrow none τ_ep τ_ec) := by
        simpa [hout, hα] using hend
      rw [hα]
      have hcompat' :
          Compat D τ_b (Value.mutBorrow none τ_ep τ_ec) := by
        exact Compat.ofShape
          (hcompat.toShape.trans hend'.shape.symm)
      cases polarity
      · exact .bot rfl rfl hcompat'.symm
      · exact .mutBorrowDeadRight rfl LftDead.empty
          (Compat.bot rfl hcompat')
  | mutBorrowLive hτ hτs hnone hmem hstrongp hstrongc ihp ihc =>
      rename_i τ_p τ_c τ'_p τ'_c α
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
      obtain ⟨τ_ep, τ_ec, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      have hpcompat : Compat D τ_ep τ'_p :=
        Compat.ofShape (hp.shape.trans hstrongp.shape.symm)
      cases polarity
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          hpcompat (ihc hc .positive hvalueWf.2.2)
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          hpcompat.symm (ihc hc .negative hvalueWf.2.2)
  | shrBorrowDead hτ hτs hdead hcompat =>
      rename_i τ τ_b α
      subst hτ
      subst hτs
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      have hend' :
          Value.EndLifetimes Alpha (.shrBorrow α τ)
            (.shrBorrow none τ_ei) := by
        simpa [hout, hα] using hend
      rw [hα]
      have hcompat' : Compat D τ_b (Value.shrBorrow none τ_ei) :=
        Compat.ofShape
          (hcompat.toShape.trans hend'.shape.symm)
      cases polarity
      · exact .bot rfl rfl hcompat'.symm
      · exact .shrBorrowDeadRight rfl LftDead.empty
          (Compat.bot rfl hcompat')
  | shrBorrowLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (ih hi .positive hvalueWf)
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (ih hi .negative hvalueWf)
  | mutLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .mutLoanDeadLeft rfl rfl LftDead.empty
          (ih hi .positive hvalueWf)
      · exact .mutLoanRight rfl rfl
          (by simpa [EndingSharedSubtype, LftCtx.kill] using
            ih hi .negative hvalueWf)
  | mutLoanLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .positive hvalueWf)
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .negative hvalueWf)
  | shrLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrLoanLeft rfl rfl (ih hi .positive hvalueWf)
      · exact .shrLoanRight rfl rfl (ih hi .negative hvalueWf)
  | shrLoanLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrLoan rfl rfl (ih hi .positive hvalueWf)
      · exact .shrLoan rfl rfl (ih hi .negative hvalueWf)
  | bot hτ hτs =>
      subst hτ
      subst hτs
      cases hend with
      | bot hsource hout =>
        injection hsource
        subst_vars
        cases polarity
        · exact SharedSubtype.refl rfl
        · exact SharedSubtype.refl rfl
      | _ => simp_all
  | adt hτ hτs hlenStrong hstrongs ih =>
      rename_i T αs τs ss
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
      obtain ⟨⟨T_d, hlookup, hlenαd, hlenτd⟩, hargsWf⟩ := hvalueWf
      obtain ⟨τe, hout, hlenEnd, hends⟩ :=
        Value.EndLifetimes.adt_inv (out := τ_e) hend
      subst hout
      -- both sides carry the same (ended) lifetime arguments, so every
      -- `LftComp` premise holds by reflexivity
      have hlft : ∀ (p : Variance) (i : Nat) (hi : i < (endLftArgs Alpha αs).length),
          LftComp (Γ.endLifetimes Alpha) p
            (endLftArgs Alpha αs)[i] (endLftArgs Alpha αs)[i] := by
        intro p i hi
        cases p with
        | covariant => exact LftLe.refl rfl
        | contravariant => exact LftLe.refl rfl
        | invariant => exact ⟨LftLe.refl rfl, LftLe.refl rfl⟩
      have hargWf : ∀ j (hj : j < τs.length), τs[j].WellFormed D :=
        fun j hj => hargsWf _ (List.getElem_mem hj)
      cases polarity
      · refine .adt rfl rfl hlookup (by omega) (fun i hi => hlft _ i hi)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        generalize T_d.tyVarVariance j = p
        cases p with
        | covariant =>
            exact .covariant (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀))
        | contravariant =>
            exact .contravariant
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀))
        | invariant =>
            exact .invariant (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀))
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀))
      · refine .adt rfl rfl hlookup (by omega) (fun i hi => hlft _ i hi)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        generalize T_d.tyVarVariance j = p
        cases p with
        | covariant =>
            exact .covariant (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀))
        | contravariant =>
            exact .contravariant
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀))
        | invariant =>
            exact .invariant (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀))
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀))
  | cons hτ hτs hlenτStrong hstrongτ hlenυStrong hstrongυ ihτ ihυ =>
      rename_i T n αs τs ss υs υss
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
      obtain ⟨⟨T_d, hlookup, hlenαd, hlenτd⟩, hargsWf, hfieldsWf⟩ := hvalueWf
      obtain ⟨τe, υe, hout, hlenτEnd, hlenυEnd, hendsτ, hendsυ⟩ :=
        Value.EndLifetimes.cons_inv (out := τ_e) hend
      subst hout
      -- as in `(Shared)Subtype-Cons`, the arguments are handled by the ADT
      -- premise; we build it here from the per-argument hypotheses
      have hlft : ∀ (p : Variance) (i : Nat)
          (hi : i < (endLftArgs Alpha αs).length),
          LftComp (Γ.endLifetimes Alpha) p
            (endLftArgs Alpha αs)[i] (endLftArgs Alpha αs)[i] := by
        intro p i hi
        cases p with
        | covariant => exact LftLe.refl rfl
        | contravariant => exact LftLe.refl rfl
        | invariant => exact ⟨LftLe.refl rfl, LftLe.refl rfl⟩
      have hargWf : ∀ j (hj : j < τs.length), τs[j].WellFormed D :=
        fun j hj => hargsWf _ (List.getElem_mem hj)
      cases polarity
      · refine .cons rfl rfl ?_ (by omega) (fun k hk =>
          ihυ k (by omega) (hendsυ k (by omega)) .positive
            (hfieldsWf _ (List.getElem_mem (by omega))))
        refine .adt rfl rfl hlookup (by omega) (fun i hi => hlft _ i hi)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        generalize T_d.tyVarVariance j = p
        cases p with
        | covariant =>
            exact .covariant (ihτ j hj₀ (hendsτ j hj₀) .positive (hargWf j hj₀))
        | contravariant =>
            exact .contravariant
              (ihτ j hj₀ (hendsτ j hj₀) .negative (hargWf j hj₀))
        | invariant =>
            exact .invariant (ihτ j hj₀ (hendsτ j hj₀) .positive (hargWf j hj₀))
              (ihτ j hj₀ (hendsτ j hj₀) .negative (hargWf j hj₀))
      · refine .cons rfl rfl ?_ (by omega) (fun k hk =>
          ihυ k (by omega) (hendsυ k (by omega)) .negative
            (hfieldsWf _ (List.getElem_mem (by omega))))
        refine .adt rfl rfl hlookup (by omega) (fun i hi => hlft _ i hi)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        generalize T_d.tyVarVariance j = p
        cases p with
        | covariant =>
            exact .covariant (ihτ j hj₀ (hendsτ j hj₀) .negative (hargWf j hj₀))
        | contravariant =>
            exact .contravariant
              (ihτ j hj₀ (hendsτ j hj₀) .positive (hargWf j hj₀))
        | invariant =>
            exact .invariant (ihτ j hj₀ (hendsτ j hj₀) .negative (hargWf j hj₀))
              (ihτ j hj₀ (hendsτ j hj₀) .positive (hargWf j hj₀))
private theorem Value.endLifetimes_strongEnd {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hwf : Γ.WellFormed)
    (hgroup : IsEndableLftGroup Γ Alpha)
    {τ τ_e τ_s : Value}
    (hend : τ.EndLifetimes Alpha τ_e)
    (hstrong : τ.StrongEndLifetimes D Alpha τ_s)
    (polarity : EndingPolarity)
    (hvalueWf : τ.WellFormed D)
    (hendable : τ.StrongEndable D Δ Γ Alpha polarity.toBool) :
    EndingSubtype D Δ polarity (Γ.endLifetimes Alpha) τ_e τ_s := by
  induction hstrong generalizing τ_e polarity with
  | lit hτ hτs =>
      subst hτ
      subst hτs
      cases hend with
      | lit hsource hout =>
        injection hsource
        subst_vars
        cases polarity
        · exact Subtype.refl rfl
        · exact Subtype.refl rfl
      | _ => simp_all
  | var hτ hτs =>
      subst hτ
      subst hτs
      cases hend with
      | var hsource hout =>
        injection hsource
        subst_vars
        cases polarity
        · exact Subtype.refl rfl
        · exact Subtype.refl rfl
      | _ => simp_all
  | tuple hτ hτs hlenStrong hstrongs ih =>
      rename_i τs ss
      subst hτ
      subst hτs
      simp only [Value.WellFormed, Value.StrongEndable] at hvalueWf hendable
      cases hend with
      | tuple hsource hout hlenEnd hends =>
        injection hsource
        subst_vars
        cases polarity
        · exact .tuple rfl rfl
            (hlenEnd.symm.trans hlenStrong)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .positive
                (Values.WellFormed.get hvalueWf _ (by omega))
                (hendable _ (List.getElem_mem (by omega))))
        · exact .tuple rfl rfl
            (hlenStrong.symm.trans hlenEnd)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .negative
                (Values.WellFormed.get hvalueWf _ (by omega))
                (hendable _ (List.getElem_mem (by omega))))
      | _ => simp_all
  | box hτ hτs hstrong ih =>
      subst hτ
      subst hτs
      simp only [Value.WellFormed, Value.StrongEndable] at hvalueWf hendable
      cases hend with
      | box hsource hout hended =>
        injection hsource
        subst_vars
        cases polarity
        · exact .box rfl rfl
            (ih hended .positive hvalueWf hendable)
        · exact .box rfl rfl
            (ih hended .negative hvalueWf hendable)
      | _ => simp_all
  | mutBorrowDead hτ hτs hdead hcompat =>
      rename_i τ_p τ_c τ_b α
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
      obtain ⟨τ_ep, τ_ec, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      have hend' :
          Value.EndLifetimes Alpha (.mutBorrow α τ_p τ_c)
            (.mutBorrow none τ_ep τ_ec) := by
        simpa [hout, hα] using hend
      rw [hα]
      have hcompat' :
          Compat D τ_b (Value.mutBorrow none τ_ep τ_ec) :=
        Compat.ofShape
          (hcompat.toShape.trans hend'.shape.symm)
      cases polarity
      · have hsub := hendable
        simp only [EndingPolarity.toBool, Value.StrongEndable,
          hdead, ↓reduceIte] at hsub
        have hsubKilled :
            Subtype D Δ (Γ.killSet Alpha) τ_c τ_p := by
          have hsub' := hsub.killSet_mono Alpha
          rw [LftCtx.kill_killSet_eq hdead] at hsub'
          exact hsub'
        have hsubEnded :
            Subtype D Δ (Γ.endLifetimes Alpha) τ_ec τ_ep :=
          hsubKilled.endLifetimesCtx
            (EndCtx.of_group_endLifetimes hwf hgroup) hc hp
        have hforget' :
            Forgettable D Δ (Γ.endLifetimes Alpha) false
              (.mutBorrow none τ_ep τ_ec) :=
          .mutBorrowEndable rfl hsubEnded
        apply Subtype.bot rfl rfl
        · exact hforget'
        · exact hcompat'
      · have hpc : Compat D τ_ep τ_ec :=
          hvalueWf.1.endLifetimes hp hc
        exact .mutBorrowDeadRight rfl LftDead.empty
          (.bot rfl) hpc (Compat.bot rfl hcompat')
  | mutBorrowLive hτ hτs hnone hmem hstrongp hstrongc ihp ihc =>
      rename_i τ_p τ_c τ'_p τ'_c α
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
      have hnotPending :
          ¬ (α = none ∨ LftMem α Alpha) :=
        fun h => h.elim hnone hmem
      simp only [Value.StrongEndable, hnotPending, ↓reduceIte,
        EndingPolarity.toBool] at hendable
      obtain ⟨τ_ep, τ_ec, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          (ihp hp .negative hvalueWf.2.1 hendable.1)
          (ihc hc .positive hvalueWf.2.2 hendable.2)
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          (ihp hp .positive hvalueWf.2.1 hendable.1)
          (ihc hc .negative hvalueWf.2.2 hendable.2)
  | shrBorrowDead hτ hτs hdead hcompat =>
      rename_i τ τ_b α
      subst hτ
      subst hτs
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      have hend' :
          Value.EndLifetimes Alpha (.shrBorrow α τ)
            (.shrBorrow none τ_ei) := by
        simpa [hout, hα] using hend
      rw [hα]
      have hcompat' : Compat D τ_b (Value.shrBorrow none τ_ei) :=
        Compat.ofShape
          (hcompat.toShape.trans hend'.shape.symm)
      cases polarity
      · exact .bot rfl rfl (.shrBorrow rfl) hcompat'
      · exact .shrBorrowDeadRight rfl LftDead.empty
          (.bot rfl) (Compat.bot rfl hcompat')
  | shrBorrowLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (Value.endLifetimes_strongEnd_shared hi hstrong .positive hvalueWf)
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (Value.endLifetimes_strongEnd_shared hi hstrong .negative hvalueWf)
  | mutLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .mutLoanDeadLeft rfl rfl LftDead.empty
          (ih hi .positive hvalueWf hendable)
      · exact .mutLoanSame rfl rfl
          (ih hi .negative hvalueWf hendable)
  | mutLoanLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .positive hvalueWf hendable)
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .negative hvalueWf hendable)
  | shrLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrLoanDeadLeft rfl rfl LftDead.empty
          (ih hi .positive hvalueWf hendable)
      · exact .shrLoanRight rfl rfl
          (ih hi .negative hvalueWf hendable)
  | shrLoanLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrLoan rfl rfl (LftLe.refl rfl)
          (ih hi .positive hvalueWf hendable)
      · exact .shrLoan rfl rfl (LftLe.refl rfl)
          (ih hi .negative hvalueWf hendable)
  | bot hτ hτs =>
      subst hτ
      subst hτs
      cases hend with
      | bot hsource hout =>
        injection hsource
        subst_vars
        cases polarity
        · exact Subtype.refl rfl
        · exact Subtype.refl rfl
      | _ => simp_all
  | adt hτ hτs hlenStrong hstrongs ih =>
      rename_i T αs τs ss
      subst hτ
      subst hτs
      simp only [Value.WellFormed, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨⟨T_d, hlookup, hlenαd, hlenτd⟩, hargsWf⟩ := hvalueWf
      obtain ⟨_, T_d', hlookup', hpol⟩ := hendable
      cases Option.some.inj (hlookup'.symm.trans hlookup)
      obtain ⟨τe, hout, hlenEnd, hends⟩ :=
        Value.EndLifetimes.adt_inv (out := τ_e) hend
      subst hout
      -- both sides carry the same (ended) lifetime arguments
      have hlft : ∀ (p : Variance) (i : Nat)
          (hi : i < (endLftArgs Alpha αs).length),
          LftComp (Γ.endLifetimes Alpha) p
            (endLftArgs Alpha αs)[i] (endLftArgs Alpha αs)[i] := by
        intro p i hi
        cases p with
        | covariant => exact LftLe.refl rfl
        | contravariant => exact LftLe.refl rfl
        | invariant => exact ⟨LftLe.refl rfl, LftLe.refl rfl⟩
      have hargWf : ∀ j (hj : j < τs.length), τs[j].WellFormed D :=
        fun j hj => hargsWf _ (List.getElem_mem hj)
      cases polarity
      · refine .adt rfl rfl hlookup (by omega) (fun i hi => hlft _ i hi)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        have hp := hpol j hj₀
        generalize hv : T_d.tyVarVariance j = p at hp ⊢
        cases p with
        | covariant =>
            exact .covariant (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
              (hp true (by simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | contravariant =>
            exact .contravariant
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hp false (by
                  simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | invariant =>
            exact .invariant
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hp true (by simp [Variance.PolarityOk])))
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hp false (by simp [Variance.PolarityOk])))
      · refine .adt rfl rfl hlookup (by omega) (fun i hi => hlft _ i hi)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        have hp := hpol j hj₀
        generalize hv : T_d.tyVarVariance j = p at hp ⊢
        cases p with
        | covariant =>
            exact .covariant (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
              (hp false (by simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | contravariant =>
            exact .contravariant
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hp true (by
                  simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | invariant =>
            exact .invariant
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hp false (by simp [Variance.PolarityOk])))
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hp true (by simp [Variance.PolarityOk])))
  | cons hτ hτs hlenτStrong hstrongτ hlenυStrong hstrongυ ihτ ihυ =>
      rename_i T n αs τs ss υs υss
      subst hτ
      subst hτs
      simp only [Value.WellFormed, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨⟨T_d, hlookup, hlenαd, hlenτd⟩, hargsWf, hfieldsWf⟩ := hvalueWf
      obtain ⟨hadtEndable, hfieldsEndable⟩ := hendable
      obtain ⟨_, T_d', hlookup', hpol⟩ := hadtEndable
      cases Option.some.inj (hlookup'.symm.trans hlookup)
      obtain ⟨τe, υe, hout, hlenτEnd, hlenυEnd, hendsτ, hendsυ⟩ :=
        Value.EndLifetimes.cons_inv (out := τ_e) hend
      subst hout
      -- as in `Subtype-Cons`, the arguments are handled by the ADT premise
      have hlft : ∀ (p : Variance) (i : Nat)
          (hi : i < (endLftArgs Alpha αs).length),
          LftComp (Γ.endLifetimes Alpha) p
            (endLftArgs Alpha αs)[i] (endLftArgs Alpha αs)[i] := by
        intro p i hi
        cases p with
        | covariant => exact LftLe.refl rfl
        | contravariant => exact LftLe.refl rfl
        | invariant => exact ⟨LftLe.refl rfl, LftLe.refl rfl⟩
      have hargWf : ∀ j (hj : j < τs.length), τs[j].WellFormed D :=
        fun j hj => hargsWf _ (List.getElem_mem hj)
      cases polarity
      · refine .cons rfl rfl ?_ (by omega) (fun k hk =>
          ihυ k (by omega) (hendsυ k (by omega)) .positive
            (hfieldsWf _ (List.getElem_mem (by omega)))
            (hfieldsEndable _ (List.getElem_mem (by omega))))
        refine .adt rfl rfl hlookup (by omega) (fun i hi => hlft _ i hi)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        have hp := hpol j hj₀
        generalize hv : T_d.tyVarVariance j = p at hp ⊢
        cases p with
        | covariant =>
            exact .covariant (ihτ j hj₀ (hendsτ j hj₀) .positive (hargWf j hj₀)
              (hp true (by simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | contravariant =>
            exact .contravariant
              (ihτ j hj₀ (hendsτ j hj₀) .negative (hargWf j hj₀)
                (hp false (by
                  simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | invariant =>
            exact .invariant
              (ihτ j hj₀ (hendsτ j hj₀) .positive (hargWf j hj₀)
                (hp true (by simp [Variance.PolarityOk])))
              (ihτ j hj₀ (hendsτ j hj₀) .negative (hargWf j hj₀)
                (hp false (by simp [Variance.PolarityOk])))
      · refine .cons rfl rfl ?_ (by omega) (fun k hk =>
          ihυ k (by omega) (hendsυ k (by omega)) .negative
            (hfieldsWf _ (List.getElem_mem (by omega)))
            (hfieldsEndable _ (List.getElem_mem (by omega))))
        refine .adt rfl rfl hlookup (by omega) (fun i hi => hlft _ i hi)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        have hp := hpol j hj₀
        generalize hv : T_d.tyVarVariance j = p at hp ⊢
        cases p with
        | covariant =>
            exact .covariant (ihτ j hj₀ (hendsτ j hj₀) .negative (hargWf j hj₀)
              (hp false (by simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | contravariant =>
            exact .contravariant
              (ihτ j hj₀ (hendsτ j hj₀) .positive (hargWf j hj₀)
                (hp true (by
                  simp [Variance.PolarityOk, EndingPolarity.toBool])))
        | invariant =>
            exact .invariant
              (ihτ j hj₀ (hendsτ j hj₀) .negative (hargWf j hj₀)
                (hp false (by simp [Variance.PolarityOk])))
              (ihτ j hj₀ (hendsτ j hj₀) .positive (hargWf j hj₀)
                (hp true (by simp [Variance.PolarityOk])))
theorem Env.regularEndingBelowStrongEnding {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' Ω'' : Env}
    (hwf : Γ.WellFormed)
    (hgroup : IsEndableLftGroup Γ Alpha)
    (hΩwf : Ω.WellFormed D)
    (hendable : Ω.StrongEndable D Δ Γ Alpha)
    (hend : Ω.EndLifetimes Alpha Ω')
    (hstrong : Ω.StrongEndLifetimes D Alpha Ω'') :
    EnvSubtype D Δ (Γ.endLifetimes Alpha) Ω' Ω'' := by
  rcases Ω with ⟨bindings⟩
  rcases Ω' with ⟨bindings'⟩
  rcases Ω'' with ⟨bindings''⟩
  change List.Forall₂
    (fun p p' => p.1 = p'.1 ∧
      Value.EndLifetimes Alpha p.2 p'.2)
    bindings bindings' at hend
  change List.Forall₂
    (fun p p' => p.1 = p'.1 ∧
      Value.StrongEndLifetimes D Alpha p.2 p'.2)
    bindings bindings'' at hstrong
  change bindings.Forall
    (fun p => p.2.StrongEndable D Δ Γ Alpha true) at hendable
  change bindings.Forall
    (fun p => p.2.WellFormed D) at hΩwf
  change List.Forall₂
    (fun p p' => p.1 = p'.1 ∧
      Subtype D Δ (Γ.endLifetimes Alpha) p.2 p'.2)
    bindings' bindings''
  induction hend generalizing bindings'' with
  | nil =>
      cases hstrong
      exact .nil
  | cons hhead htail ih =>
      cases hstrong with
      | cons hstrongHead hstrongTail =>
          simp only [List.forall_cons] at hΩwf hendable
          exact .cons
            ⟨hhead.1.symm.trans hstrongHead.1,
              Value.endLifetimes_strongEnd hwf hgroup
                hhead.2 hstrongHead.2 .positive
                hΩwf.1 hendable.1⟩
            (ih _ hstrongTail hendable.2 hΩwf.2)

namespace Reorg

theorem refl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} : Reorg D Δ Γ Ω Γ Ω :=
  Relation.ReflTransGen.refl

theorem trans {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ₁ Γ' : LftCtx} {Ω Ω₁ Ω' : Env}
    (h₀ : Reorg D Δ Γ Ω Γ₁ Ω₁) (h₁ : Reorg D Δ Γ₁ Ω₁ Γ' Ω') :
    Reorg D Δ Γ Ω Γ' Ω' :=
  Relation.ReflTransGen.trans h₀ h₁

theorem single {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : DirectReorg D Δ Γ Ω Γ' Ω') : Reorg D Δ Γ Ω Γ' Ω' :=
  Relation.ReflTransGen.single h

end Reorg

end BorrowCheck.BC
