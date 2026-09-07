module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.BC

/-! ### Ending the lifetime arguments of an ADT -/

/-- After `endLftArgs`, no lifetime argument belongs to `Alpha` any more. -/
private theorem endLftArgs_notMem {Alpha : Finset Lifetime}
    {αs : List (Option Lifetime)} :
    ∀ α ∈ endLftArgs Alpha αs, ¬ LftMem α Alpha := by
  intro α hα
  simp only [endLftArgs, List.mem_map] at hα
  obtain ⟨β, _, hβ⟩ := hα
  by_cases hmem : LftMem β Alpha
  · rw [if_pos hmem] at hβ
    subst hβ
    simp [LftMem]
  · rw [if_neg hmem] at hβ
    subst hβ
    exact hmem

/-- `End-Adt` and `End-Cons` leave the lifetime arguments alone exactly when none of
    them belongs to `Alpha`, which is what `no_lifetime_for` records. -/
theorem endLftArgs_eq_self {Alpha : Finset Lifetime}
    {αs : List (Option Lifetime)} (h : ∀ α ∈ αs, ¬ LftMem α Alpha) :
    endLftArgs Alpha αs = αs := by
  induction αs with
  | nil => rfl
  | cons α αs ih =>
      simp only [endLftArgs, List.map_cons, List.cons.injEq]
      refine ⟨if_neg (h α (by simp)), ?_⟩
      exact ih (fun β hβ => h β (by simp [hβ]))

/-! ### Endability of lists of type arguments -/

theorem Values.EndableAll.of_mem {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {τs : List Value}
    (h : ∀ τ ∈ τs, τ.Endable D Δ Γ Alpha) :
    Values.EndableAll D Δ Γ Alpha τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (by simp), ih (fun σ hσ => h σ (by simp [hσ]))⟩

private theorem Values.EndableAll.mem {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {τs : List Value}
    (h : Values.EndableAll D Δ Γ Alpha τs) :
    ∀ τ ∈ τs, τ.Endable D Δ Γ Alpha := by
  induction τs with
  | nil => intro τ hτ; simp at hτ
  | cons σ τs ih =>
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact h.1
      · exact ih h.2 τ hmem

theorem Values.EndableAll.get {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {τs : List Value}
    (h : Values.EndableAll D Δ Γ Alpha τs)
    (i : Nat) (hi : i < τs.length) :
    τs[i].Endable D Δ Γ Alpha :=
  h.mem _ (List.getElem_mem hi)

theorem Values.EndableSel.of_mem {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {τs : List Value} {bs : List Bool}
    (h : ∀ τ ∈ τs, τ.Endable D Δ Γ Alpha) :
    Values.EndableSel D Δ Γ Alpha τs bs := by
  induction τs generalizing bs with
  | nil => trivial
  | cons τ τs ih =>
      cases bs with
      | nil => trivial
      | cons b bs =>
          exact ⟨fun _ => h τ (by simp), ih (fun σ hσ => h σ (by simp [hσ]))⟩

/-- The selected entries of an `EndableSel` list, by index. -/
theorem Values.EndableSel.get {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {τs : List Value} {bs : List Bool}
    (h : Values.EndableSel D Δ Γ Alpha τs bs)
    (i : Nat) (hi : i < τs.length) (hb : bs[i]? = some true) :
    τs[i].Endable D Δ Γ Alpha := by
  induction τs generalizing bs i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases bs with
      | nil => simp at hb
      | cons b bs =>
          cases i with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
              exact h.1 hb
          | succ i =>
              simp only [List.getElem?_cons_succ] at hb
              exact ih h.2 i (by simpa using hi) hb

/-! ### Composing ADT rules with the lifetime-ending judgements

The delicate point for the results below is that `Subtype-Cons-Adt` and
`SharedSubtype-Cons-Adt` compare the field values against the *instantiated
declared* field types
`subst({T_d.lifetimes[i] ↦ α'?_i, T_d.typeVars[j] ↦ τ'_j}, T_d.C_n.fields)`,
which come from `𝒟` and are unrelated to the size of either compared value, and
that transporting those premises along `End-Adt`/`StrongEnd-Adt` (which rewrite
the lifetime arguments through `endLftArgs`) needs the soundness of the declared
variances (`WfVariance`, doc/BC/14-adt.typ). See the header of
`BC/Proofs/Subtyping.lean`.

`Value.EndLifetimes.refl_of_noLifetime` avoids both: `noLifetimeFor` lists an
ADT's lifetime arguments, so on a value it holds of, `endLftArgs` is the
identity (`endLftArgs_eq_self`) and no variance reasoning is needed. -/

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
  | bot τ => exact .bot rfl rfl (Compat.refl rfl)

private theorem Value.EndLifetimes.noLifetimeFor_right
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

private theorem LftLe.endLifetimes {Γ : LftCtx} {Alpha : Finset Lifetime}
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

private theorem LftDead.endLifetimes {Γ : LftCtx}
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

private theorem LftCtx.WellFormed.not_lftDead_of_live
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
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.lit_inv {Alpha : Finset Lifetime}
    {l : Literal.Ty} {out : Value}
    (h : (Value.lit l).EndLifetimes D Alpha out) :
    out = .lit l := by
  cases h with
  | lit hsource hout =>
      injection hsource
      subst_vars
      rfl
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.var_inv {Alpha : Finset Lifetime}
    {name : String} {out : Value}
    (h : (Value.var name).EndLifetimes D Alpha out) :
    out = .var name := by
  cases h with
  | var hsource hout =>
      injection hsource
      subst_vars
      rfl
  | _ => simp only [reduceCtorEq] at *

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
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.box_inv {Alpha : Finset Lifetime}
    {τ out : Value}
    (h : (Value.box τ).EndLifetimes D Alpha out) :
    ∃ τ', out = .box τ' ∧ τ.EndLifetimes D Alpha τ' := by
  cases h with
  | box hsource hout hinner =>
      injection hsource with hτ
      subst_vars
      exact ⟨_, rfl, hinner⟩
  | _ => simp only [reduceCtorEq] at *

theorem Value.EndLifetimes.bot_inv {Alpha : Finset Lifetime}
    {τ out : Value}
    (h : (Value.bot τ).EndLifetimes D Alpha out) :
    ∃ τ', out = .bot τ' ∧ Compat D τ τ' := by
  cases h with
  | bot hsource hout hcompat =>
      injection hsource with hτ
      subst_vars
      exact ⟨_, rfl, hcompat⟩
  | _ => simp only [reduceCtorEq] at *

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
  | _ => simp only [reduceCtorEq] at *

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
  | _ => simp only [reduceCtorEq] at *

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
  | _ => simp only [reduceCtorEq] at *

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
  | _ => simp only [reduceCtorEq] at *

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
  | _ => simp only [reduceCtorEq] at *

/-- The `End-Adt` step of `Value.EndLifetimes.wellFormed_compat`, factored out so
    that `End-Cons` can reuse it on its header without a non-structural
    recursive call. -/
private theorem adtEnd_wellFormed_iff {D : DeclCtx} {Δ : TyVarCtx}
    {Alpha : Finset Lifetime} {T : String} {αs : List (Option Lifetime)}
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (ih : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ ↔ τs'[j].WellFormed D Δ) :
    (Value.adt T αs τs).WellFormed D Δ ↔
      (Value.adt T (endLftArgs Alpha αs) τs').WellFormed D Δ := by
  simp only [Value.WellFormed.adt_iff, endLftArgs, List.length_map]
  constructor
  · rintro ⟨⟨T_d, hd, hlenα, hlenτ⟩, hwf⟩
    refine ⟨⟨T_d, hd, by simpa using hlenα, by omega⟩, fun w hw' => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
    exact (ih j (by omega)).mp (hwf τs[j] (List.getElem_mem (by omega)))
  · rintro ⟨⟨T_d, hd, hlenα, hlenτ⟩, hwf⟩
    refine ⟨⟨T_d, hd, by simpa using hlenα, by omega⟩, fun w hw' => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
    exact (ih j hj).mpr (hwf τs'[j] (List.getElem_mem (by omega)))

/-- **Lifetime ending preserves well-formedness, and relates the two sides by
compatibility.**

`End-Bottom` may replace a bottom's annotation by any compatible type, and
`End-Cons` keeps the constructor index while ending the type arguments, so the
constructor's field compatibility has to be re-established at the ended
arguments — which needs `TypeDecl.fieldTypes_compat`, hence the declaration
context. Preservation and compatibility are proved by a single induction
because `End-Cons`'s field compatibility needs the compatibility of the fields
at a strict sub-derivation. -/
theorem Value.EndLifetimes.wellFormed_compat (hD : D.WellFormed) {Δ : TyVarCtx}
    {Alpha : Finset Lifetime} {τ τ' : Value} (h : τ.EndLifetimes D Alpha τ') :
    (τ.WellFormed D Δ ↔ τ'.WellFormed D Δ) ∧
      (τ.WellFormed D Δ → Compat D τ τ') := by
  induction h with
  | lit he he' => subst he; subst he'; exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  | var he he' => subst he; subst he'; exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  | @tuple _ _ τs τs' he he' hlen _ ih =>
      subst he; subst he'
      refine ⟨?_, fun hw => .tuple rfl rfl hlen (fun i hi =>
        (ih i hi).2 (Value.WellFormed.tuple_iff.mp hw τs[i] (List.getElem_mem hi)))⟩
      simp only [Value.WellFormed.tuple_iff]
      constructor
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).1.mp (hw τs[i] (List.getElem_mem (by omega)))
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).1.mpr (hw τs'[i] (List.getElem_mem (by omega)))
  | @adt _ _ T αs τs τs' he he' hlen _ ih =>
      subst he; subst he'
      exact ⟨adtEnd_wellFormed_iff hlen (fun j hj => (ih j hj).1),
        fun hw => .adt rfl rfl (by simp [endLftArgs]) hlen (fun j hj =>
          (ih j hj).2 ((Value.WellFormed.adt_iff.mp hw).2 τs[j]
            (List.getElem_mem hj)))⟩
  | @cons _ _ T n αs τs τs' υs υs' he he' hlenτ hτ hlenυ _ ihτ ihυ =>
      subst he; subst he'
      have hadtIff : (Value.adt T αs τs).WellFormed D Δ ↔
          (Value.adt T (endLftArgs Alpha αs) τs').WellFormed D Δ :=
        adtEnd_wellFormed_iff hlenτ (fun j hj => (ihτ j hj).1)
      have hshape : τs.map Value.shape = τs'.map Value.shape := by
        refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
        simp only [List.getElem_map]
        exact ((hτ j (by simpa using hj)).shape).symm
      have fwd : (Value.cons T n αs τs υs).WellFormed D Δ →
          (Value.cons T n (endLftArgs Alpha αs) τs' υs').WellFormed D Δ := by
        intro hw
        obtain ⟨hadt, ⟨T_d, hd, hn, hlf, hfields⟩, hυ⟩ :=
          Value.WellFormed.cons_iff.mp hw
        have hadt' := hadtIff.mp hadt
        have hc1 := TypeDecl.fieldTypes_compat hD (n := n) hd hadt hadt' hshape
        rw [Value.WellFormed.cons_iff]
        refine ⟨hadt', ⟨T_d, hd, hn, by
          simp only [TypeDecl.fieldTypes, List.length_map] at hlf ⊢
          omega
          , fun k hk hk' => ?_⟩, fun w hw' => ?_⟩
        · exact (hc1 k (by omega) hk).symm.trans
            ((hfields k (by omega) (by omega)).trans
              ((ihυ k (by omega)).2 (hυ υs[k] (List.getElem_mem (by omega)))))
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihυ k (by omega)).1.mp (hυ υs[k] (List.getElem_mem (by omega)))
      have bwd : (Value.cons T n (endLftArgs Alpha αs) τs' υs').WellFormed D Δ →
          (Value.cons T n αs τs υs).WellFormed D Δ := by
        intro hw
        obtain ⟨hadt', ⟨T_d, hd, hn, hlf, hfields⟩, hυ⟩ :=
          Value.WellFormed.cons_iff.mp hw
        have hadt := hadtIff.mpr hadt'
        have hc1 := TypeDecl.fieldTypes_compat hD (n := n) hd hadt hadt' hshape
        rw [Value.WellFormed.cons_iff]
        refine ⟨hadt, ⟨T_d, hd, hn, by
          simp only [TypeDecl.fieldTypes, List.length_map] at hlf ⊢
          omega
          , fun k hk hk' => ?_⟩, fun w hw' => ?_⟩
        · have hwk : υs[k].WellFormed D Δ :=
            (ihυ k (by omega)).1.mpr (hυ υs'[k] (List.getElem_mem (by omega)))
          exact (hc1 k hk (by omega)).trans
            ((hfields k (by omega) (by omega)).trans
              ((ihυ k (by omega)).2 hwk).symm)
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihυ k hk).1.mpr (hυ υs'[k] (List.getElem_mem (by omega)))
      refine ⟨⟨fwd, bwd⟩, fun hw => ?_⟩
      obtain ⟨hadt, ⟨T_d, hd, hn, hlf, hfields⟩, hυ⟩ :=
        Value.WellFormed.cons_iff.mp hw
      obtain ⟨hadt', ⟨T_d', hd', hn', hlf', hfields'⟩, hυ'⟩ :=
        Value.WellFormed.cons_iff.mp (fwd hw)
      have heq := hd.unique hd'
      subst T_d'
      have hc1 := TypeDecl.fieldTypes_compat hD (n := n) hd hadt hadt' hshape
      refine Compat.trans (Compat.consAdt
        (τf := T_d.fieldTypes n (endLftArgs Alpha αs) τs')
        rfl rfl hd (Compat.adt rfl rfl (by simp [endLftArgs]) hlenτ (fun j hj =>
          (ihτ j hj).2 ((Value.WellFormed.adt_iff.mp hadt).2 τs[j]
            (List.getElem_mem hj)))) hn rfl (by omega)
        (fun k hk => ?_))
        (Compat.symm (Compat.consAdt
          (τf := T_d.fieldTypes n (endLftArgs Alpha αs) τs')
          rfl rfl hd (.refl rfl) hn rfl (by omega) (fun k hk => ?_)))
      · exact ((hfields k (by omega) (by omega)).symm).trans (hc1 k (by omega) (by omega))
      · exact (hfields' k (by omega) (by omega)).symm
  | mutBorrowDead he he' _ _ _ ihp ihc | mutBorrowLive he he' _ _ _ ihp ihc =>
      subst he; subst he'
      refine ⟨?_, fun hw => ?_⟩
      · simp only [Value.WellFormed.mutBorrow_iff]
        constructor
        · exact fun hw => ⟨(ihp.2 hw.2.1).symm.trans (hw.1.trans (ihc.2 hw.2.2)),
            ihp.1.mp hw.2.1, ihc.1.mp hw.2.2⟩
        · exact fun hw => ⟨(ihp.2 (ihp.1.mpr hw.2.1)).trans
            (hw.1.trans (ihc.2 (ihc.1.mpr hw.2.2)).symm),
            ihp.1.mpr hw.2.1, ihc.1.mpr hw.2.2⟩
      · rw [Value.WellFormed.mutBorrow_iff] at hw
        exact .mutBorrow rfl rfl (ihp.2 hw.2.1) (ihc.2 hw.2.2)
  | shrBorrowDead he he' _ _ ih | shrBorrowLive he he' _ _ ih =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormed.shrBorrow_iff] using ih.1,
        fun hw => .shrBorrow rfl rfl (ih.2 (Value.WellFormed.shrBorrow_iff.mp hw))⟩
  | mutLoanDead he he' _ _ ih | mutLoanLive he he' _ _ ih =>
      subst he; subst he'
      refine ⟨by simpa only [Value.WellFormed.mutLoan_iff] using ih.1, fun hw => ?_⟩
      exact .mutLoan rfl ((ih.2 (Value.WellFormed.mutLoan_iff.mp hw)).trans
        (Compat.mutLoan rfl (.refl rfl)).symm)
  | shrLoanDead he he' _ _ ih | shrLoanLive he he' _ _ ih =>
      subst he; subst he'
      refine ⟨by simpa only [Value.WellFormed.shrLoan_iff] using ih.1, fun hw => ?_⟩
      exact .shrLoan rfl ((ih.2 (Value.WellFormed.shrLoan_iff.mp hw)).trans
        (Compat.shrLoan rfl (.refl rfl)).symm)
  | box he he' _ ih =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormed.box_iff] using ih.1,
        fun hw => .box rfl rfl (ih.2 (Value.WellFormed.box_iff.mp hw))⟩
  | bot he he' hc =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormed.bot_iff] using Compat.wellFormed_iff hD hc,
        fun _ => (Compat.bot rfl (Compat.symm (Compat.bot rfl hc))).symm⟩

/-- Well-formedness is preserved by lifetime ending. -/
theorem Value.EndLifetimes.wellFormed_iff (hD : D.WellFormed) {Δ : TyVarCtx}
    {Alpha : Finset Lifetime} {τ τ' : Value} (h : τ.EndLifetimes D Alpha τ') :
    τ.WellFormed D Δ ↔ τ'.WellFormed D Δ :=
  (h.wellFormed_compat hD).1

/-- **Strong lifetime ending preserves well-formedness, and relates the two
sides by compatibility.**  Same shape as `Value.EndLifetimes.wellFormed_compat`;
the dead-borrow rules replace the borrow by a bottom whose annotation the rule
already requires to be compatible with it. -/
theorem Value.StrongEndLifetimes.wellFormed_compat (hD : D.WellFormed)
    {Δ : TyVarCtx} {Alpha : Finset Lifetime} {τ τ' : Value}
    (h : τ.StrongEndLifetimes D Alpha τ') :
    (τ.WellFormed D Δ ↔ τ'.WellFormed D Δ) ∧
      (τ.WellFormed D Δ → Compat D τ τ') := by
  induction h with
  | lit he he' => subst he; subst he'; exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  | var he he' => subst he; subst he'; exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  | @tuple _ _ τs τs' he he' hlen _ ih =>
      subst he; subst he'
      refine ⟨?_, fun hw => .tuple rfl rfl hlen (fun i hi =>
        (ih i hi).2 (Value.WellFormed.tuple_iff.mp hw τs[i] (List.getElem_mem hi)))⟩
      simp only [Value.WellFormed.tuple_iff]
      constructor
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).1.mp (hw τs[i] (List.getElem_mem (by omega)))
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).1.mpr (hw τs'[i] (List.getElem_mem (by omega)))
  | box he he' _ ih =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormed.box_iff] using ih.1,
        fun hw => .box rfl rfl (ih.2 (Value.WellFormed.box_iff.mp hw))⟩
  | @adt _ _ T αs τs τs' he he' hlen _ ih =>
      subst he; subst he'
      exact ⟨adtEnd_wellFormed_iff hlen (fun j hj => (ih j hj).1),
        fun hw => .adt rfl rfl (by simp [endLftArgs]) hlen (fun j hj =>
          (ih j hj).2 ((Value.WellFormed.adt_iff.mp hw).2 τs[j]
            (List.getElem_mem hj)))⟩
  | @cons _ _ T n αs τs τs' υs υs' he he' hlenτ hτ hlenυ _ ihτ ihυ =>
      subst he; subst he'
      have hadtIff : (Value.adt T αs τs).WellFormed D Δ ↔
          (Value.adt T (endLftArgs Alpha αs) τs').WellFormed D Δ :=
        adtEnd_wellFormed_iff hlenτ (fun j hj => (ihτ j hj).1)
      have hshape : (Value.adt T αs τs).WellFormed D Δ →
          τs.map Value.shape = τs'.map Value.shape := fun hadt =>
        List.ext_getElem (by simpa using hlenτ) fun j hj _ => by
          simp only [List.getElem_map]
          exact ((ihτ j (by simpa using hj)).2
            ((Value.WellFormed.adt_iff.mp hadt).2 _
              (List.getElem_mem (by simpa using hj)))).toShape
      have fwd : (Value.cons T n αs τs υs).WellFormed D Δ →
          (Value.cons T n (endLftArgs Alpha αs) τs' υs').WellFormed D Δ := by
        intro hw
        obtain ⟨hadt, ⟨T_d, hd, hn, hlf, hfields⟩, hυ⟩ :=
          Value.WellFormed.cons_iff.mp hw
        have hadt' := hadtIff.mp hadt
        have hc1 := TypeDecl.fieldTypes_compat hD (n := n) hd hadt hadt' (hshape hadt)
        rw [Value.WellFormed.cons_iff]
        refine ⟨hadt', ⟨T_d, hd, hn, by
          simp only [TypeDecl.fieldTypes, List.length_map] at hlf ⊢
          omega
          , fun k hk hk' => ?_⟩, fun w hw' => ?_⟩
        · exact (hc1 k (by omega) hk).symm.trans
            ((hfields k (by omega) (by omega)).trans
              ((ihυ k (by omega)).2 (hυ υs[k] (List.getElem_mem (by omega)))))
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihυ k (by omega)).1.mp (hυ υs[k] (List.getElem_mem (by omega)))
      have bwd : (Value.cons T n (endLftArgs Alpha αs) τs' υs').WellFormed D Δ →
          (Value.cons T n αs τs υs).WellFormed D Δ := by
        intro hw
        obtain ⟨hadt', ⟨T_d, hd, hn, hlf, hfields⟩, hυ⟩ :=
          Value.WellFormed.cons_iff.mp hw
        have hadt := hadtIff.mpr hadt'
        have hc1 := TypeDecl.fieldTypes_compat hD (n := n) hd hadt hadt' (hshape hadt)
        rw [Value.WellFormed.cons_iff]
        refine ⟨hadt, ⟨T_d, hd, hn, by
          simp only [TypeDecl.fieldTypes, List.length_map] at hlf ⊢
          omega
          , fun k hk hk' => ?_⟩, fun w hw' => ?_⟩
        · have hwk : υs[k].WellFormed D Δ :=
            (ihυ k (by omega)).1.mpr (hυ υs'[k] (List.getElem_mem (by omega)))
          exact (hc1 k hk (by omega)).trans
            ((hfields k (by omega) (by omega)).trans
              ((ihυ k (by omega)).2 hwk).symm)
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (ihυ k hk).1.mpr (hυ υs'[k] (List.getElem_mem (by omega)))
      refine ⟨⟨fwd, bwd⟩, fun hw => ?_⟩
      obtain ⟨hadt, ⟨T_d, hd, hn, hlf, hfields⟩, hυ⟩ :=
        Value.WellFormed.cons_iff.mp hw
      obtain ⟨hadt', ⟨T_d', hd', hn', hlf', hfields'⟩, hυ'⟩ :=
        Value.WellFormed.cons_iff.mp (fwd hw)
      have heq := hd.unique hd'
      subst T_d'
      have hc1 := TypeDecl.fieldTypes_compat hD (n := n) hd hadt hadt' (hshape hadt)
      refine Compat.trans (Compat.consAdt
        (τf := T_d.fieldTypes n (endLftArgs Alpha αs) τs')
        rfl rfl hd (Compat.adt rfl rfl (by simp [endLftArgs]) hlenτ (fun j hj =>
          (ihτ j hj).2 ((Value.WellFormed.adt_iff.mp hadt).2 τs[j]
            (List.getElem_mem hj)))) hn rfl (by omega) (fun k hk => ?_))
        (Compat.symm (Compat.consAdt
          (τf := T_d.fieldTypes n (endLftArgs Alpha αs) τs')
          rfl rfl hd (.refl rfl) hn rfl (by omega) (fun k hk => ?_)))
      · exact ((hfields k (by omega) (by omega)).symm).trans (hc1 k (by omega) (by omega))
      · exact (hfields' k (by omega) (by omega)).symm
  | mutBorrowDead he he' _ hc =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormed.bot_iff]
          using (Compat.wellFormed_iff hD hc).symm,
        fun _ => (Compat.bot rfl hc).symm⟩
  | shrBorrowDead he he' _ hc =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormed.bot_iff]
          using (Compat.wellFormed_iff hD hc).symm,
        fun _ => (Compat.bot rfl hc).symm⟩
  | mutBorrowLive he he' _ _ _ _ ihp ihc =>
      subst he; subst he'
      refine ⟨?_, fun hw => ?_⟩
      · simp only [Value.WellFormed.mutBorrow_iff]
        constructor
        · exact fun hw => ⟨(ihp.2 hw.2.1).symm.trans (hw.1.trans (ihc.2 hw.2.2)),
            ihp.1.mp hw.2.1, ihc.1.mp hw.2.2⟩
        · exact fun hw => ⟨(ihp.2 (ihp.1.mpr hw.2.1)).trans
            (hw.1.trans (ihc.2 (ihc.1.mpr hw.2.2)).symm),
            ihp.1.mpr hw.2.1, ihc.1.mpr hw.2.2⟩
      · rw [Value.WellFormed.mutBorrow_iff] at hw
        exact .mutBorrow rfl rfl (ihp.2 hw.2.1) (ihc.2 hw.2.2)
  | shrBorrowLive he he' _ _ _ ih =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormed.shrBorrow_iff] using ih.1,
        fun hw => .shrBorrow rfl rfl (ih.2 (Value.WellFormed.shrBorrow_iff.mp hw))⟩
  | mutLoanDead he he' _ _ ih =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormed.mutLoan_iff] using ih.1,
        fun hw => .mutLoan rfl (ih.2 (Value.WellFormed.mutLoan_iff.mp hw))⟩
  | shrLoanDead he he' _ _ ih =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormed.shrLoan_iff] using ih.1,
        fun hw => .shrLoan rfl (ih.2 (Value.WellFormed.shrLoan_iff.mp hw))⟩
  | mutLoanLive he he' _ _ _ ih =>
      subst he; subst he'
      refine ⟨by simpa only [Value.WellFormed.mutLoan_iff] using ih.1, fun hw => ?_⟩
      exact .mutLoan rfl ((ih.2 (Value.WellFormed.mutLoan_iff.mp hw)).trans
        (Compat.mutLoan rfl (.refl rfl)).symm)
  | shrLoanLive he he' _ _ _ ih =>
      subst he; subst he'
      refine ⟨by simpa only [Value.WellFormed.shrLoan_iff] using ih.1, fun hw => ?_⟩
      exact .shrLoan rfl ((ih.2 (Value.WellFormed.shrLoan_iff.mp hw)).trans
        (Compat.shrLoan rfl (.refl rfl)).symm)
  | bot he he' hc =>
      subst he; subst he'
      exact ⟨by simpa only [Value.WellFormed.bot_iff] using Compat.wellFormed_iff hD hc,
        fun _ => (Compat.bot rfl (Compat.symm (Compat.bot rfl hc))).symm⟩

/-- Well-formedness is preserved by strong lifetime ending. -/
private theorem Value.StrongEndLifetimes.wellFormed_iff (hD : D.WellFormed) {Δ : TyVarCtx}
    {Alpha : Finset Lifetime} {τ τ' : Value} (h : τ.StrongEndLifetimes D Alpha τ') :
    τ.WellFormed D Δ ↔ τ'.WellFormed D Δ :=
  (h.wellFormed_compat hD).1

theorem Compat.endLifetimes (hD : D.WellFormed) {Δ : TyVarCtx}
    {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Compat D τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes D Alpha τ'₁) :
    Compat D τ'₀ τ'₁ :=
  Compat.trans ((h₀.wellFormed_compat hD (Δ := Δ)).2 hw).symm
    (h.trans ((h₁.wellFormed_compat hD (Δ := Δ)).2 ((Compat.wellFormed_iff hD h).mp hw)))

namespace Reorg

private theorem refl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} : Reorg D Δ Γ Ω Γ Ω :=
  Relation.ReflTransGen.refl

private theorem trans {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ₁ Γ' : LftCtx} {Ω Ω₁ Ω' : Env}
    (h₀ : Reorg D Δ Γ Ω Γ₁ Ω₁) (h₁ : Reorg D Δ Γ₁ Ω₁ Γ' Ω') :
    Reorg D Δ Γ Ω Γ' Ω' :=
  Relation.ReflTransGen.trans h₀ h₁

private theorem single {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : DirectReorg D Δ Γ Ω Γ' Ω') : Reorg D Δ Γ Ω Γ' Ω' :=
  Relation.ReflTransGen.single h

end Reorg

end BorrowCheck.BC

end
