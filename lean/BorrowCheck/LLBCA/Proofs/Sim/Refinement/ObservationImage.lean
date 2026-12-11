module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.RuntimePreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.AccessPullback
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.BC

/-- Heads whose constructor information is observable by immutable access (including sets of
    variants, observed through their actual constructor). -/
def Ty.ObservationHead : Ty → Prop
  | .box _ | .tuple _ | .adt _ _ _ | .cons _ _ _ _ | .variants _ _ _
  | .mutBorrow (some _) _ _ | .shrBorrow (some _) _ => True
  | _ => False

/-- A valid lifetime of a type that is present is not dead. -/
theorem LftValidV.not_dead_toFree {Γ : LftCtx} {α : Option LftVar}
    (h : LftValidV Γ α) (hne : LftVar.toFree? α ≠ none) : ¬ LftDead Γ (LftVar.toFree? α) := by
  match α, h, hne with
  | none, _, hne => exact (hne rfl).elim
  | some (.bound _), _, hne => exact (hne rfl).elim
  | some (.free _), h, _ => exact fun hd => hd.not_live (LftValidV_free.mp h)

/-- The head lifetime of a closed type is not bound. -/
theorem LftVar.toFree?_ne_none_of_closed {β : LftVar} (h : LftVar.ClosedIn [] (some β)) :
    LftVar.toFree? (some β) ≠ none := by
  match β, h with
  | .free _, _ => exact Option.some_ne_none _
  | .bound ⟨_, _⟩, h =>
      obtain ⟨hd, _⟩ := h
      exact absurd hd (Nat.not_lt_zero _)

theorem SharedSubtype.observed_head
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Ty}
    (ho : target.ObservationHead)
    (hl : target.ValidLifetimes Γ) (hlc : target.Closed)
    (h : SharedSubtype D Δ Γ source target) :
    LLBCA.sharedAdtHead Γ source = true ∨
      ∃ kind α vs, accessFields kind Γ source = some (α, vs) := by
  classical
  let observed (v : Ty) : Prop :=
    LLBCA.sharedAdtHead Γ v = true ∨
      ∃ kind α vs, accessFields kind Γ v = some (α, vs)
  have ht : observed target := by
    cases target with
    | adt T αs τs | cons T n τs fields | variants T τs V => exact Or.inl rfl
    | box τ => exact Or.inr ⟨0, none, [τ], by simp only [accessFields, ↓reduceIte]⟩
    | tuple τs => exact Or.inr ⟨1, none, τs, by simp only [accessFields, ↓reduceIte]⟩
    | mutBorrow α p τ =>
        cases α with
        | none => cases ho
        | some α =>
            have hd : ¬ LftDead Γ (LftVar.toFree? (some α)) :=
              LftValidV.not_dead_toFree hl.unfoldStep.1 (LftVar.toFree?_ne_none_of_closed hlc.1)
            exact Or.inr ⟨2, LftVar.toFree? (some α), [τ],
              by simp only [accessFields, ↓reduceIte, if_neg hd]⟩
    | shrBorrow α τ =>
        cases α with
        | none => cases ho
        | some α =>
            have hd : ¬ LftDead Γ (LftVar.toFree? (some α)) :=
              LftValidV.not_dead_toFree hl.unfoldStep.1 (LftVar.toFree?_ne_none_of_closed hlc.1)
            exact Or.inr ⟨3, LftVar.toFree? (some α), [τ],
              by simp only [accessFields, ↓reduceIte, if_neg hd]⟩
    | lit | var | mutLoan | shrLoan | bot | resLoan | resBorrow | symbolic | ifThenElse | fnPtr => cases ho
  rcases ht with ht | ⟨kind, β, bs, ht⟩
  · exact Or.inl (LLBCA.sharedAdtHead_back h ht)
  · obtain ⟨α, as, ha, _, _⟩ := h.preserves_accessFields kind β bs ht
    exact Or.inr ⟨kind, α, as, ha⟩

/-- An actual image below a live observable head cannot be a dead borrow or
    bottom. A mutable loan can occur only with a dead lifetime. -/
theorem SharedSubtype.observation_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Ty}
    (ho : target.ObservationHead)
    (hl : target.ValidLifetimes Γ) (hlc : target.Closed)
    (h : SharedSubtype D Δ Γ source target) :
    match source with
    | .mutLoan α _ => LftDead Γ (LftVar.toFree? α)
    | .mutBorrow α _ _ | .shrBorrow α _ => ¬ LftDead Γ (LftVar.toFree? α)
    | .bot _ => False
    | _ => True := by
  classical
  have hv := h.observed_head ho hl hlc
  cases source with
  | mutLoan α σ =>
      by_contra hn
      rcases hv with hv | ⟨kind, β, bs, hv⟩
      · simp only [LLBCA.sharedAdtHead, decide_eq_false hn, Bool.false_and,
          Bool.false_eq_true] at hv
      · simp only [accessFields, if_neg hn, reduceCtorEq] at hv
  | mutBorrow α p τ =>
      intro hd
      rcases hv with hv | ⟨kind, β, bs, hv⟩
      · cases hv
      · simp only [accessFields, if_pos hd, ite_self, reduceCtorEq] at hv
  | shrBorrow α τ =>
      intro hd
      rcases hv with hv | ⟨kind, β, bs, hv⟩
      · cases hv
      · simp only [accessFields, if_pos hd, ite_self, reduceCtorEq] at hv
  | bot τ =>
      rcases hv with hv | ⟨kind, β, bs, hv⟩
      · cases hv
      · cases hv
  | lit | var | box | tuple | adt | variants | cons | shrLoan | resLoan | resBorrow | symbolic
      | ifThenElse | fnPtr => trivial

open Classical in
/-- The promise slot of a live mutable-borrow view (possibly seen through
    ended loans), with reserved borrows viewed as their activation. -/
noncomputable def promiseField (Γ : LftCtx) : Ty → Option Ty
  | .mutBorrow α p _ => if LftDead Γ (LftVar.toFree? α) then none else some p
  | .resBorrow _ _ β f => if LftDead Γ (LftVar.toFree? β) then none else some f
  | .mutLoan α v => if LftDead Γ (LftVar.toFree? α) then promiseField Γ v else none
  | .shrLoan _ v => promiseField Γ v
  | .resLoan _ _ _ β f => if LftDead Γ (LftVar.toFree? β) then promiseField Γ f else none
  | _ => none

/-- Promise slots are related contravariantly along shared subtyping. -/
abbrev PromiseFieldBelow (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (xs ys : Option Ty) : Prop :=
  ∀ q, ys = some q → ∃ p, xs = some p ∧ SharedSubtype D Δ Γ q p

private theorem promiseFieldBelow_none {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {xs ys : Option Ty} (he : ys = none) : PromiseFieldBelow D Δ Γ xs ys := by
  intro q hq
  rw [he] at hq
  cases hq

private theorem promiseFieldBelow_refl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (xs : Option Ty) : PromiseFieldBelow D Δ Γ xs xs := by
  intro q hq
  exact ⟨q, hq, .refl⟩

theorem SharedSubtype.preserves_promiseField
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v w : Ty}
    (h : SharedSubtype D Δ Γ v w) :
    PromiseFieldBelow D Δ Γ (promiseField Γ v) (promiseField Γ w) := by
  classical
  apply SharedSubtype.recShared (t := h)
    (motive_1 := fun Γ _ v w _ => PromiseFieldBelow D Δ Γ (promiseField Γ v) (promiseField Γ w))
    (motive_2 := fun _ _ _ _ _ => True)
  case fnPtr =>
      intro Γ Γ_fb Γ' Γ''' _ v₀ v₁ γ δ n n' C C' τs τs' τ τ' βs ιs hγ hΓ_fb hv hw
      subst hΓ_fb
      unfold BC.Ty.replaceDead at hv hw
      intros
      obtain ⟨_, _, _, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes hw
      exact promiseFieldBelow_none (by simp only [promiseField])
  case literalValue =>
      intro Γ _ v₀ v₁ lit hv hw
      exact promiseFieldBelow_none (by simp [hw, Literal.Val.toType, promiseField])
  case symbolicElim =>
      intro Γ _ v₀ v₁ s τ_lit hv hw
      exact promiseFieldBelow_none (by simp only [hw, promiseField])
  case symbolicSubtype =>
      intro Γ _ v₀ v₁ s τ_lit τ'_lit hv hw hs ih
      exact promiseFieldBelow_none (by simp only [hw, promiseField])
  case ifThenElse =>
      intro Γ _ v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s hv hw h₀ h₁ ih₀ ih₁
      exact promiseFieldBelow_none (by simp only [hw, promiseField])
  case sharedResLoan =>
      intro Γ _ v w α α' β β' p p' c c' f f' hv hw ha hb hp hc hf ihc ihf
      subst hv; subst hw
      by_cases hd : LftDead Γ β'
      · have hd₀ := LftDead.leDead hd hb
        simpa only [promiseField, LftVar.toFree?_monadLift, if_pos hd, if_pos hd₀] using ihf
      · exact promiseFieldBelow_none (by simp only [promiseField, LftVar.toFree?_monadLift, if_neg hd])
  case resBorrow =>
      intro Γ _ v w α α' β β' p p' f f' hv hw ha hb hp hf ih ihf
      subst hv; subst hw
      by_cases hd : LftDead Γ β'
      · exact promiseFieldBelow_none (by simp only [promiseField, LftVar.toFree?_monadLift, if_pos hd])
      · have hd₀ : ¬ LftDead Γ β := fun h => hd (LftDead.leDead h hb)
        intro q hq
        simp only [promiseField, LftVar.toFree?_monadLift, if_neg hd, Option.some.injEq] at hq
        subst hq
        exact ⟨f, by simp only [promiseField, LftVar.toFree?_monadLift, if_neg hd₀], hf⟩
  case sharedResLoanActivate | resLoanDeadRight | resBorrowActivate | resBorrowRight | resLoanActivate =>
      intros
      subst_vars
      exact promiseFieldBelow_refl _
  case refl =>
      intro Γ _ v w he
      subst he
      exact promiseFieldBelow_refl _
  case transRule =>
      intro Γ _ v u w h₀ h₁ ih₀ ih₁ r hr
      obtain ⟨q, hq, hrq⟩ := ih₁ r hr
      obtain ⟨p, hp, hqp⟩ := ih₀ q hq
      exact ⟨p, hp, SubtypeM.trans hrq hqp⟩
  case mutBorrow =>
      intro Γ _ v w α β p p' a b he₀ he₁ hl hp hs ihp ih
      subst he₀; subst he₁
      by_cases hd : LftDead Γ β
      · exact promiseFieldBelow_none (by simp only [promiseField, LftVar.toFree?_monadLift, if_pos hd])
      · have hdα : ¬ LftDead Γ α := fun h => hd (LftDead.leDead h hl)
        intro q hq
        simp only [promiseField, LftVar.toFree?_monadLift, if_neg hd, Option.some.injEq] at hq
        subst hq
        exact ⟨p, by simp only [promiseField, LftVar.toFree?_monadLift, if_neg hdα], hp⟩
  case shrBorrow =>
      intro Γ _ v w α β a b he₀ he₁ hl hs ih
      exact promiseFieldBelow_none (by simp only [he₁, promiseField])
  case mutLoan =>
      intro Γ _ v w α β a b he₀ he₁ hl hs ih
      subst he₀; subst he₁
      by_cases hd : LftDead Γ β
      · have hdα := LftDead.leDead hd hl
        simpa only [promiseField, LftVar.toFree?_monadLift, if_pos hd, if_pos hdα] using ih
      · exact promiseFieldBelow_none (by simp only [promiseField, LftVar.toFree?_monadLift, if_neg hd])
  case shrLoan =>
      intro Γ _ v w α β a b he₀ he₁ _ hs ih
      simpa only [he₀, he₁, promiseField] using ih
  case box =>
      intro Γ _ v w a b he₀ he₁ hs ih
      exact promiseFieldBelow_none (by simp only [he₁, promiseField])
  case tuple =>
      intro Γ _ v w as bs he₀ he₁ hn hs ih
      exact promiseFieldBelow_none (by simp only [he₁, promiseField])
  case sharedBot =>
      intro Γ _ v w a b he₀ he₁ _
      exact promiseFieldBelow_none (by simp only [he₁, promiseField])
  case mutLoanDeadLeft =>
      intro Γ _ v w α a b he₀ he₁ hd hs ih
      simpa only [he₀, he₁, promiseField, LftVar.toFree?_monadLift, if_pos hd] using ih
  case sharedShrLoanLeft =>
      intro Γ _ v w α a b he₀ he₁ hs ih
      simpa only [he₀, he₁, promiseField] using ih
  case sharedMutLoanRight =>
      intro Γ _ v w α a b he₀ he₁ hs ih
      subst he₀; subst he₁
      by_cases hd : LftDead Γ α
      · simpa only [promiseField, LftVar.toFree?_monadLift, if_pos hd, LftCtx.kill_eq_of_dead hd] using ih
      · exact promiseFieldBelow_none (by simp only [promiseField, LftVar.toFree?_monadLift, if_neg hd])
  case shrLoanRight =>
      intro Γ _ v w α a b he₀ he₁ hs ih
      simpa only [he₀, he₁, promiseField] using ih
  case adt =>
      intro Γ _ v w U Ud as bs ts us he₀ he₁ hd hnα hl hnτ ht _
      exact promiseFieldBelow_none (by simp only [he₁, promiseField])
  case cons =>
      intro Γ _ v w U n ts us as bs he₀ he₁ hnτ ht hn hs ih
      exact promiseFieldBelow_none (by simp only [he₁, promiseField])
  case consAdt =>
      intro Γ _ v w U Ud n bs ts us as fs he₀ he₁ hd hnα hnτ ht hn hex hf hlen hs ih _
      exact promiseFieldBelow_none (by simp only [he₁, promiseField])
  case adtStruct =>
      intro Γ _ v w U Ud as ts us bs fs he₀ he₁ hd hnα hone hex hnτ ht hf hlen hs ih _
      exact promiseFieldBelow_none (by simp only [he₁, promiseField])
  case variants =>
      intro Γ _ v w T td ts ts' V V' σ hv hw hd hlenτ hlt hc hlen hlen' hpres hlens hs hσ hnl
        hcm ih
      exact promiseFieldBelow_none (by simp only [hw, promiseField])
  case consVariants =>
      intro Γ _ v w T td k ts υs V hv hw hd hlen hlk hnone
      exact promiseFieldBelow_none (by simp only [hw, promiseField])
  case variantsCons =>
      intro Γ _ v w T td k ts ts' υs υs' V hv hw hd hlen hlenτ hc hlk hnone hlenυ hs ih
      exact promiseFieldBelow_none (by simp only [hw, promiseField])
  case variantsAdt =>
      intro Γ _ v w T td αs' ts ts' V σ hv hw hd hla hlenτ hlt hc hlen hexv hσ hlens hs ih
      exact promiseFieldBelow_none (by simp only [hw, promiseField])
  case mutBorrowDeadRight =>
      intro Γ _ v₀ v₁ α τ_0 τ_p τ_c _ hw hd _ _ _
      subst hw
      exact promiseFieldBelow_none
        (by simp only [promiseField, LftVar.toFree?_monadLift, if_pos hd])
  case sharedMutBorrowDeadRight =>
      intro Γ _ v₀ v₁ α τ_0 τ_p τ_c _ hw hd _
      subst hw
      exact promiseFieldBelow_none
        (by simp only [promiseField, LftVar.toFree?_monadLift, if_pos hd])
  case shrBorrowDeadRight =>
      intro Γ _ v₀ v₁ α τ_0 τ _ hw _ _ _
      exact promiseFieldBelow_none (by simp only [hw, promiseField])
  case sharedShrBorrowDeadRight =>
      intro Γ _ v₀ v₁ α τ_0 τ _ hw _ _
      exact promiseFieldBelow_none (by simp only [hw, promiseField])
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case shrLoanSubsumed =>
      intro Γ _ v w α _ a b he₀ he₁ hs _ _ ih
      simpa only [he₀, he₁, promiseField] using ih
  case shrLoanDeadLeft =>
      intro Γ _ v w α a b he₀ he₁ _ hs ih
      simpa only [he₀, he₁, promiseField] using ih
  case mutLoanRight =>
      intro Γ _ v w α a b he₀ he₁ hs ih
      subst he₀; subst he₁
      by_cases hd : LftDead Γ α
      · simpa only [promiseField, LftVar.toFree?_monadLift, if_pos hd, LftCtx.kill_eq_of_dead hd] using ih
      · exact promiseFieldBelow_none (by simp only [promiseField, LftVar.toFree?_monadLift, if_neg hd])
  case mutLoanRightForget =>
      intro Γ _ v w α a b he₀ he₁ hs _ ih
      subst he₀; subst he₁
      by_cases hd : LftDead Γ α
      · simpa only [promiseField, LftVar.toFree?_monadLift, if_pos hd, LftCtx.kill_eq_of_dead hd] using ih
      · exact promiseFieldBelow_none (by simp only [promiseField, LftVar.toFree?_monadLift, if_neg hd])
  case bot =>
      intro Γ _ v w a b he₀ he₁ _ _
      exact promiseFieldBelow_none (by simp only [he₁, promiseField])
  case resLoan =>
      intro Γ _ v w α α' β β' p p' c c' f f' hv hw ha hb hp hc hf ihc _ ihf
      subst hv; subst hw
      by_cases hd : LftDead Γ β'
      · have hd₀ := LftDead.leDead hd hb
        simpa only [promiseField, LftVar.toFree?_monadLift, if_pos hd, if_pos hd₀] using ihf
      · exact promiseFieldBelow_none (by simp only [promiseField, LftVar.toFree?_monadLift, if_neg hd])
/-- Shared subtyping between live mutable borrows is contravariant in the
    promise. -/
theorem SharedSubtype.mutBorrow_promise
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α : Option LftVar} {β : LftVar}
    {p q σ τ : Ty} (hβ : ¬ LftDead Γ (LftVar.toFree? (some β)))
    (h : SharedSubtype D Δ Γ (.mutBorrow α p σ) (.mutBorrow (some β) q τ)) :
    SharedSubtype D Δ Γ q p := by
  classical
  obtain ⟨p', hp', hqp⟩ := h.preserves_promiseField q
    (by simp only [promiseField, if_neg hβ])
  by_cases hα : LftDead Γ (LftVar.toFree? α)
  · simp only [promiseField, if_pos hα, reduceCtorEq] at hp'
  · simp only [promiseField, if_neg hα, Option.some.injEq] at hp'
    subst hp'
    exact hqp

/-- Recover structural image components at matching heads. Live target
    lifetimes exclude the dead-right rules for nonempty borrow views. -/
theorem SharedSubtype.structural_componentsRec
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Ty}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ) (hcl : source.Closed)
    (hl : target.ValidLifetimes Γ)
    (h : SharedSubtype D Δ Γ source target) :
    match source, target with
    | .box σ, .box τ => SharedSubtype D Δ Γ σ τ
    | .mutBorrow α p σ, .mutBorrow (some β) q τ =>
        LftGe Γ (LftVar.toFree? α) (LftVar.toFree? (some β)) ∧ Compat D p q ∧
          SharedSubtype D Δ Γ σ τ
    | .shrBorrow α σ, .shrBorrow (some β) τ =>
        LftGe Γ (LftVar.toFree? α) (LftVar.toFree? (some β)) ∧ SharedSubtype D Δ Γ σ τ
    | .tuple vs, .tuple ws =>
        ∃ hlen : vs.length = ws.length,
          ∀ i (hi : i < vs.length), SharedSubtype D Δ Γ vs[i] ws[i]
    | .cons T n τs vs, .cons U m σs ws =>
        U = T ∧ m = n ∧
          ∃ hlenτ : τs.length = σs.length,
          (∀ j (hj : j < τs.length), Compat D τs[j] σs[j]) ∧
          ∃ hlen : vs.length = ws.length,
            ∀ i (hi : i < vs.length), SharedSubtype D Δ Γ vs[i] ws[i]
    | _, _ => True := by
  classical
  split
  case h_1 σ τ hw hcl hl h =>
      obtain ⟨α, as, ha, _, hs⟩ := h.preserves_accessFields 0 none [τ] rfl
      simp only [accessFields, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      exact hs.get (i := 0) (by simp) (by simp)
  case h_2 α p σ β q τ hw hcl hl h =>
      have hlc := (h.closed_iff hD).mp hcl
      have hdβ : ¬ LftDead Γ (LftVar.toFree? (some β)) :=
        LftValidV.not_dead_toFree hl.unfoldStep.1 (LftVar.toFree?_ne_none_of_closed hlc.1)
      have hdα := h.observation_source (by trivial) hl hlc
      obtain ⟨γ, as, ha, hge, hs⟩ := h.preserves_accessFields 2 (LftVar.toFree? (some β)) [τ]
        (by simp only [accessFields, ↓reduceIte, if_neg hdβ])
      simp only [accessFields, ↓reduceIte, if_neg hdα, Option.some.injEq,
        Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      have hw' := (h.wellFormedL_iff hD).mp hw.toL
      have hqp := h.mutBorrow_promise hdβ
      exact ⟨hge, (hqp.toCompatRec hD (Ty.WellFormedL.mutBorrow_iff.mp hw').2.1).symm,
        hs.get (i := 0) (by simp) (by simp)⟩
  case h_3 α σ β τ hw hcl hl h =>
      have hlc := (h.closed_iff hD).mp hcl
      have hdβ : ¬ LftDead Γ (LftVar.toFree? (some β)) :=
        LftValidV.not_dead_toFree hl.unfoldStep.1 (LftVar.toFree?_ne_none_of_closed hlc.1)
      have hdα := h.observation_source (by trivial) hl hlc
      obtain ⟨γ, as, ha, hge, hs⟩ := h.preserves_accessFields 3 (LftVar.toFree? (some β)) [τ]
        (by simp only [accessFields, ↓reduceIte, if_neg hdβ])
      simp only [accessFields, ↓reduceIte, if_neg hdα, Option.some.injEq,
        Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      exact ⟨hge, hs.get (i := 0) (by simp) (by simp)⟩
  case h_4 vs ws hw hcl hl h =>
      obtain ⟨α, as, ha, _, hs⟩ := h.preserves_accessFields 1 none ws rfl
      simp only [accessFields, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      exact ⟨hs.length_eq, fun i hi => hs.get hi (by simpa only [hs.length_eq] using hi)⟩
  case h_5 T n τs vs U m σs ws hw hcl hl h =>
      obtain ⟨hT, hn, hargs, hfields⟩ := h.cons_components hD hw
      exact ⟨hT.symm, hn.symm, hargs.length_eq,
        fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj),
        hfields.length_eq,
        fun i hi => hfields.get hi (by simpa only [hfields.length_eq] using hi)⟩
  case h_6 => trivial

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

private theorem obs_dead {Γ : BC.LftCtx} {α : Option BC.LftVar} {a : Option Lifetime}
    (he : BC.LftVar.toFree? α = a) (h : BC.LftDead Γ (BC.LftVar.toFree? α)) : BC.LftDead Γ a :=
  he ▸ h

/-- Opaque ended values and live ordinary loans cannot have an image below
    a live observable head, even if they admit other shared observations. -/
theorem Value.no_opaque_observation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v : Value} {τ : BC.Ty}
    (hw : v.WellFormed D Δ Γ Α allow) (hv : v.AllValidLifetimes Γ)
    (ho : τ.ObservationHead) (hl : τ.ValidLifetimes Γ) (hlc : τ.Closed)
    (hs : BC.SharedSubtype D Δ.toBC Γ v.toBC τ) :
    match v with
    | .mutLoan .. | .virtualMutLoan .. | .cyclicMutBorrow .. | .pinnedMutBorrow ..
      | .deadMutBorrow .. | .deadShrBorrow .. | .bot ..
      | .resLoan .. | .resBorrow .. | .cyclicResLoan .. => False
    | _ => True := by
  cases v with
  | ifThenElse => trivial
  | activatedResLoan | activatedResBorrow | cyclicResBorrow => trivial
  | resLoan res ℓ a₀ α p current vis b₀ β f ts =>
      cases res with
      | false =>
          cases vis with
          | false => exact ((hw.2.2.2.2.2.2.2.2.1 rfl).leDead hw.2.1).not_live hv.2.2.1
          | true =>
              simp only [Value.toBC] at hs
              exact ((obs_dead (by simp) (hs.observation_source ho hl hlc)).leDead hw.2.1).not_live hv.2.2.1
      | true =>
          simp only [Value.toBC] at hs
          have hh := hs.observed_head ho hl hlc
          have hd : ¬ BC.LftDead Γ β := fun hd => (hd.leDead hw.2.1).not_live hv.2.2.1
          rcases hh with hh | ⟨kind, a, values, hh⟩
          · simp only [sharedAdtHead, BC.LftVar.toFree?_monadLift, decide_eq_false hd,
              Bool.false_and, Bool.false_eq_true] at hh
          · simp only [BC.accessFields, BC.LftVar.toFree?_monadLift, if_neg hd, reduceCtorEq] at hh
  | resBorrow res_b ℓ a₀ α p ts b₀ β f =>
      cases res_b with
      | false => exact (hw.2.2.2.1 rfl).not_live hv.2.1
      | true =>
          simp only [Value.toBC] at hs
          have hh := SharedReservedRoot.resBorrow
            (current := BC.Ty.tuple []) (fun hd => hd.not_live hv.2.1) hs
          cases τ with
          | mutBorrow α p c | shrBorrow α c =>
              cases α with
              | none => cases ho
              | some a =>
                  exact BC.LftValidV.not_dead_toFree hl.unfoldStep.1
                    (BC.LftVar.toFree?_ne_none_of_closed hlc.1) hh
          | box | tuple | adt | variants | cons => exact hh
          | lit | var | mutLoan | shrLoan | bot | resLoan | resBorrow | symbolic | ifThenElse | fnPtr => cases ho
  | cyclicResLoan vis ℓ Α_c b₀ β f ts current =>
      cases vis with
      | false => exact (hw.2.1 rfl).not_live hv.2.1
      | true =>
          simp only [Value.toBC] at hs
          exact (obs_dead rfl (hs.observation_source ho hl hlc)).not_live hv.2.1
  | lit l | var x c | tuple cs | box c | mutBorrow ℓ α₀ α p c
  | shrBorrow ℓ α₀ τ₀ α τ | cyclicMutLoan vis ℓ Α_c α τ_f τs
  | fakeMutLoan α c | shrLoan vis ℓ α c | adt T n cons αs τs cs | fnPtr | variants => trivial
  | mutLoan vis ℓ α₀ α τ_f τs =>
      cases vis with
      | false => exact (hw.2.1 rfl).not_live hv.2.1
      | true =>
          simp only [Value.toBC] at hs
          exact (obs_dead rfl (hs.observation_source ho hl hlc)).not_live hv.2.1
  | virtualMutLoan α₀ α c τ_f τs =>
      simp only [Value.toBC] at hs
      exact (obs_dead rfl (hs.observation_source ho hl hlc)).not_live hv.2.1
  | cyclicMutBorrow ℓ Α_c α τ_p_0 p τ_c_0 c inner =>
      simp only [Value.toBC] at hs
      exact (hs.observation_source ho hl hlc) (by simpa using hw.2.1)
  | deadMutBorrow α τ_p_0 p τ_c_0 c inner =>
      simp only [Value.toBC] at hs
      have hd : BC.LftDead Γ α := by
        cases inner with
        | none => exact hw.2.1
        | some _ => exact hw.2.1
      exact (hs.observation_source ho hl hlc) (by simpa using hd)
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 p c inner =>
      simp only [Value.toBC] at hs
      exact (hs.observation_source ho hl hlc) (by simpa using hw.2.2.2.2.2.2)
  | deadShrBorrow α τ₀ τ inner =>
      simp only [Value.toBC] at hs
      have hd : BC.LftDead Γ α := by
        cases inner with
        | none => exact hw.1
        | some _ => exact hw.1
      exact (hs.observation_source ho hl hlc) (by simpa using hd)
  | bot inner τ =>
      simp only [Value.toBC] at hs
      exact hs.observation_source ho hl hlc

/-- Under an OLD observable image bound, only shared loans and dead fake
    mutable loans are physical transparent cases. Their snapshot parents can
    be rebuilt from any reflected child observation. -/
theorem Value.preparationChild_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {v child : Value} {e : PathElem} {τ : BC.Ty}
    (hw : v.WellFormed D Δ Γ Α allow) (hv : v.AllValidLifetimes Γ)
    (ho : τ.ObservationHead) (hl : τ.ValidLifetimes Γ) (hlc : τ.Closed)
    (hr : v.preparationChild = some (e, child))
    (hs : BC.SharedSubtype D Δ.toBC Γ v.toBC τ) :
    BC.SharedSubtype D Δ.toBC Γ child.toBC τ ∧
      (∀ η, BC.SharedSubtype D Δ.toBC Γ
          (child.cyclicSnapshot bases true (Value.alphaAt bases.ctx Α v [e])).toBC η →
        BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true Α).toBC η) := by
  unfold Value.preparationChild at hr
  split at hr
  case h_1 =>
      cases hr
      rename_i vis ℓ α
      have hcw := hw.2
      cases vis with
      | false =>
          refine ⟨?_, ?_⟩
          · simpa only [Value.toBC] using hs
          · intro η hη
            simpa only [Value.cyclicSnapshot, Value.toBC, Value.alphaAt] using hη
      | true =>
          have hi : BC.SharedSubtype D Δ.toBC Γ child.toBC (.shrLoan α child.toBC) :=
            .shrLoanRightOld rfl rfl (.refl)
          have hc := BC.SubtypeM.trans hi
            (by simpa only [Value.toBC] using hs)
          refine ⟨hc, ?_⟩
          intro η hη
          simp only [Value.alphaAt, ↓reduceIte] at hη
          simp only [Value.cyclicSnapshot, Value.toBC, ↓reduceIte]
          exact .sharedShrLoanLeftOld rfl rfl rfl hη
  case h_2 =>
      cases hr
      simp only [Value.toBC] at hs
      have hd := obs_dead (BC.LftVar.toFree?_monadLift _) (hs.observation_source ho hl hlc)
      have hc := BC.SubtypeM.trans (.sharedMutLoanRightOld rfl rfl rfl (.refl)) hs
      refine ⟨hc, ?_⟩
      intro η hη
      simp only [Value.cyclicSnapshot, Value.toBC]
      exact .mutLoanDeadLeftOld rfl rfl (by decide) hd hη
  case h_3 =>
      cases hr
      simp only [Value.toBC] at hs
      have hd := obs_dead rfl (hs.observation_source ho hl hlc)
      exact (hd.not_live hv.2.1).elim
  case h_4 =>
      cases hr
      simp only [Value.toBC] at hs
      exact ((hs.observation_source ho hl hlc) (by simpa using hw.2.1)).elim
  case h_5 =>
      cases hr
      simp only [Value.toBC] at hs
      exact ((hs.observation_source ho hl hlc) (by simpa using hw.1)).elim
  case h_6 =>
      cases hr
      simp only [Value.toBC] at hs
      exact (hs.observation_source ho hl hlc).elim
  case h_7 => cases hr

end BorrowCheck.LLBCA

end
