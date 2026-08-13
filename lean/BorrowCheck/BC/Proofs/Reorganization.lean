import BorrowCheck.BC.Reorganization
import BorrowCheck.BC.Proofs.Subtyping
import BorrowCheck.BC.Proofs.SubstDecl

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
      τ.EndLifetimes D Alpha τ := by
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
  | bot τ => exact .bot rfl rfl Compat.refl

theorem Value.EndLifetimes.noLifetimeFor_right
    {Alpha : Finset Lifetime} :
    ∀ {τ τ' : Value}, τ.EndLifetimes D Alpha τ' →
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
    {τ τ' : Value} (h : τ.EndLifetimes D Alpha τ') :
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
  | bot hτ hτ' hc =>
      subst_vars
      simpa only [Value.shape] using hc.toShape.symm

/-- **Ending is deterministic up to compatibility.**

    `End-Bottom` may replace a bottom's annotation by any compatible type, so
    two endings of the same type need not be syntactically equal; but ending
    preserves the memory layout (`Value.EndLifetimes.shape`), so they are always
    compatible. -/
theorem Value.EndLifetimes.mutBorrow_inv {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ_p τ_c out : Value}
    (h : (Value.mutBorrow α τ_p τ_c).EndLifetimes D Alpha out) :
    ∃ τ'_p τ'_c,
      out = .mutBorrow (endLifetime Alpha α) τ'_p τ'_c ∧
      τ_p.EndLifetimes D Alpha τ'_p ∧
      τ_c.EndLifetimes D Alpha τ'_c := by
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

theorem Value.EndLifetimes.lit_inv {Alpha : Finset Lifetime}
    {l : Literal.Ty} {out : Value}
    (h : (Value.lit l).EndLifetimes D Alpha out) :
    out = .lit l := by
  cases h with
  | lit hsource hout =>
      injection hsource
      subst_vars
      rfl
  | _ => simp_all

theorem Value.EndLifetimes.var_inv {Alpha : Finset Lifetime}
    {name : String} {out : Value}
    (h : (Value.var name).EndLifetimes D Alpha out) :
    out = .var name := by
  cases h with
  | var hsource hout =>
      injection hsource
      subst_vars
      rfl
  | _ => simp_all

theorem Value.EndLifetimes.tuple_inv {Alpha : Finset Lifetime}
    {τs : List Value} {out : Value}
    (h : (Value.tuple τs).EndLifetimes D Alpha out) :
    ∃ τe, out = .tuple τe ∧
      ∃ _hlen : τs.length = τe.length,
        ∀ i (hi : i < τs.length),
          τs[i].EndLifetimes D Alpha (τe[i]'(by omega)) := by
  cases h with
  | tuple hsource hout hlen hcomponents =>
      injection hsource with hτ
      subst_vars
      exact ⟨_, rfl, hlen, hcomponents⟩
  | _ => simp_all

theorem Value.EndLifetimes.box_inv {Alpha : Finset Lifetime}
    {τ out : Value}
    (h : (Value.box τ).EndLifetimes D Alpha out) :
    ∃ τ', out = .box τ' ∧ τ.EndLifetimes D Alpha τ' := by
  cases h with
  | box hsource hout hinner =>
      injection hsource with hτ
      subst_vars
      exact ⟨_, rfl, hinner⟩
  | _ => simp_all

theorem Value.EndLifetimes.bot_inv {Alpha : Finset Lifetime}
    {τ out : Value}
    (h : (Value.bot τ).EndLifetimes D Alpha out) :
    ∃ τ', out = .bot τ' ∧ Compat D τ τ' := by
  cases h with
  | bot hsource hout hcompat =>
      injection hsource with hτ
      subst_vars
      exact ⟨_, rfl, hcompat⟩
  | _ => simp_all

theorem Value.EndLifetimes.shrBorrow_inv {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ out : Value}
    (h : (Value.shrBorrow α τ).EndLifetimes D Alpha out) :
    ∃ τ', out = .shrBorrow (endLifetime Alpha α) τ' ∧
      τ.EndLifetimes D Alpha τ' := by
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
    (h : (Value.mutLoan α τ).EndLifetimes D Alpha out) :
    ∃ τ', out = .mutLoan (endLifetime Alpha α) τ' ∧
      τ.EndLifetimes D Alpha τ' := by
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
    (h : (Value.shrLoan α τ).EndLifetimes D Alpha out) :
    ∃ τ', out = .shrLoan (endLifetime Alpha α) τ' ∧
      τ.EndLifetimes D Alpha τ' := by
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
    (h : (Value.adt T αs τs).EndLifetimes D Alpha out) :
    ∃ τe, out = .adt T (endLftArgs Alpha αs) τe ∧
      ∃ _hlen : τs.length = τe.length,
        ∀ j (hj : j < τs.length),
          τs[j].EndLifetimes D Alpha (τe[j]'(by omega)) := by
  cases h with
  | adt hsource hout hlen hargs =>
      injection hsource with hT hα hτ
      subst_vars
      exact ⟨_, rfl, hlen, hargs⟩
  | _ => simp_all

theorem Value.EndLifetimes.cons_inv {Alpha : Finset Lifetime}
    {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {τs υs : List Value} {out : Value}
    (h : (Value.cons T n αs τs υs).EndLifetimes D Alpha out) :
    ∃ τe υe, out = .cons T n (endLftArgs Alpha αs) τe υe ∧
      ∃ _hlenτ : τs.length = τe.length,
      ∃ _hlenυ : υs.length = υe.length,
        (∀ j (hj : j < τs.length),
          τs[j].EndLifetimes D Alpha (τe[j]'(by omega))) ∧
        ∀ k (hk : k < υs.length),
          υs[k].EndLifetimes D Alpha (υe[k]'(by omega)) := by
  cases h with
  | cons hsource hout hlenτ hargs hlenυ hfields =>
      injection hsource with hT hn hα hτ hυ
      subst_vars
      exact ⟨_, _, rfl, hlenτ, hlenυ, hargs, hfields⟩
  | _ => simp_all

theorem Compat.endLifetimes {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Compat D τ₀ τ₁)
    (h₀ : τ₀.EndLifetimes D Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes D Alpha τ'₁) :
    Compat D τ'₀ τ'₁ :=
  Compat.ofShape (h₀.shape.trans (h.toShape.trans h₁.shape.symm))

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
