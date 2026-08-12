import BorrowCheck.BC.Reorganization
import BorrowCheck.BC.Proofs.Subtyping

namespace BorrowCheck.BC

private theorem Values.WellFormed.get {D : DeclCtx} {τs : List Value}
    (h : Values.WellFormed D τs) (i : Nat) (hi : i < τs.length) :
    τs[i].WellFormed D :=
  h τs[i] (List.getElem_mem hi)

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
      -- BLOCKER (documented, with counterexample): by design `no_lifetime_for`
      -- ignores the lifetime *parameters* of an ADT (doc/BC/12-reorganization.typ:
      -- they designate no loan or borrow, so reorganization cannot eliminate
      -- them; `EndValue-Adt` does). `End-Adt` however always replaces them by
      -- `endLftArgs`, so reflexivity fails: for `Alpha = {α}` the value
      -- `T⟨α⟩` satisfies `no_lifetime_for(A, T⟨α⟩)` but
      -- `End(A, T⟨α⟩, T⟨α⟩)` would need `endLftArgs A [α] = [α]`, whereas
      -- `endLftArgs A [α] = [∅]`.
      sorry
  | cons T n αs τs υs ihτ ihυ =>
      -- Same blocker as the `adt` case above.
      sorry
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
      intro out hmem
      obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
      subst heq
      exact ih j (by grind)
  | cons hτ hτ' hlenτ hendsτ hlenυ hendsυ ihτ ihυ =>
      subst_vars
      simp only [Value.noLifetimeFor]
      refine ⟨fun out hmem => ?_, fun out hmem => ?_⟩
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
  | cons hτ hτ' hlenτ hendsτ hlenυ hendsυ ihτ ihυ =>
      subst_vars
      simp only [Value.shape, Shape.cons.injEq, true_and]
      refine ⟨?_, ?_⟩
      · apply List.ext_getElem
        · simpa using hlenτ.symm
        · intro j hj hj'
          simpa only [List.getElem_map] using ihτ j (by simpa using hj')
      · apply List.ext_getElem
        · simpa using hlenυ.symm
        · intro k hk hk'
          simpa only [List.getElem_map] using ihυ k (by simpa using hk')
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
    (motive_2 := fun _ _ _ _ _ => True) generalizing Γ' τ'₀ τ'₁ with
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
  | adt => sorry
  | cons => sorry
  | consAdt => sorry
  | adtStruct => sorry
  | covariant => trivial
  | contravariant => trivial
  | invariant => trivial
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
        | adt => sorry
        | cons => sorry
        | consAdt => sorry
        | adtStruct => sorry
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
        | adt => sorry
        | cons => sorry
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
  | cons hτ hτ' hlenτ hendsτ hlenυ hendsυ ihτ ihυ =>
      subst_vars
      simp only [Value.shape, Shape.cons.injEq, true_and]
      refine ⟨?_, ?_⟩
      · apply List.ext_getElem
        · simpa using hlenτ.symm
        · intro j hj hj'
          simpa only [List.getElem_map] using ihτ j (by simpa using hj')
      · apply List.ext_getElem
        · simpa using hlenυ.symm
        · intro k hk hk'
          simpa only [List.getElem_map] using ihυ k (by simpa using hk')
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
    (polarity : EndingPolarity) :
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
      cases hend with
      | tuple hsource hout hlenEnd hends =>
        injection hsource
        subst_vars
        cases polarity
        · exact .tuple rfl rfl
            (hlenEnd.symm.trans hlenStrong)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .positive)
        · exact .tuple rfl rfl
            (hlenStrong.symm.trans hlenEnd)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .negative)
      | _ => simp_all
  | box hτ hτs hstrong ih =>
      subst hτ
      subst hτs
      cases hend with
      | box hsource hout hended =>
        injection hsource
        subst_vars
        cases polarity
        · exact .box rfl rfl (ih hended .positive)
        · exact .box rfl rfl (ih hended .negative)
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
          hpcompat (ihc hc .positive)
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          hpcompat.symm (ihc hc .negative)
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
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (ih hi .positive)
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (ih hi .negative)
  | mutLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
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
          (ih hi .positive)
      · exact .mutLoanRight rfl rfl
          (by simpa [EndingSharedSubtype, LftCtx.kill] using
            ih hi .negative)
  | mutLoanLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .positive)
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .negative)
  | shrLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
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
      · exact .shrLoanLeft rfl rfl (ih hi .positive)
      · exact .shrLoanRight rfl rfl (ih hi .negative)
  | shrLoanLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrLoan rfl rfl (ih hi .positive)
      · exact .shrLoan rfl rfl (ih hi .negative)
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
  | adt => sorry
  | cons => sorry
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
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (Value.endLifetimes_strongEnd_shared hi hstrong .positive)
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (Value.endLifetimes_strongEnd_shared hi hstrong .negative)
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
  | adt => sorry
  | cons => sorry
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
