/- Completeness of LLBCα value retargeting through exact materialization,
   mode-correct cleanup, and independently proved physical linkage transport. -/
module

public import BorrowCheck.BC.Proofs.Variance
public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.LLBCA.Proofs.Retarget
public import BorrowCheck.LLBCA.Proofs.Sim.Core.TypeInversion
public import BorrowCheck.LLBCA.Proofs.Typing.WellFormedSubtype
public import BorrowCheck.LLBCA.Proofs.Typing.TransportLiveSubtypeBackward
public import BorrowCheck.LLBCA.Proofs.Typing.Strictify
public import BorrowCheck.LLBCA.Proofs.Typing.LinkedSubtype
public import BorrowCheck.LLBCA.Proofs.Typing.ResKept

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Retargeting preserves the original WF mode and ordinary/shared borrow
    linkage. Exact materialization uses source and target validity in the same
    checking context; it does not depend on generic ending transport. -/
theorem BC.Subtype.retargetValue {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {τ τ' : BC.Ty}
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') :
    ∀ {Ω : Env} {Λ : Finset LoanId} {v : Value},
      (v.toBC = τ) →
      Value.AllValidLifetimes Γ v →
      Value.WellFormed D Δ Γ Α v allowDead →
      v.MutBorrowLinked D Δ Γ Ω →
      v.SharedBorrowLinked D Δ Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Ty.ValidLifetimes Γ τ' →
      D.WellFormed → v.HiddenLive Γ → v.AnchorsDead Γ →
      Value.Retargets D Δ Γ Α Ω Λ v τ' allowDead := by
  intro Ω Λ v hto hal hwt hmutb hshared hvalid hal' hD hHL hAD
  have hseq : subtypeSequence D Δ Γ Α τ [τ'] := ⟨hsub, trivial⟩
  have htargets : ∀ σ ∈ [τ'], BC.Ty.ValidLifetimes Γ σ := by
    intro σ hσ
    simp only [List.mem_singleton] at hσ
    exact hσ ▸ hal'
  obtain ⟨w, hsteps, he, hw, hl, hcount⟩ :=
    transportLiveSubtypeSequenceBackward hD (Finset.Subset.refl Λ) hvalid hwt hto hal htargets hseq
      hHL hAD
  obtain ⟨u, hsu, heu, -, htail⟩ := hsteps
  change u = w at htail
  subst u
  cases allowDead with
  | true =>
      obtain ⟨hmb, hsb⟩ := hsu.linked hmutb hshared
      exact ⟨w, hsu, heu, hl, hw, hw.mutLoanLinked, hmb, hsb⟩
  | false =>
      have hislands := hsu.strictIslands hwt.strictIslands
      obtain ⟨hstrict, hcleanup⟩ := w.strictify hD hw hl hislands
      have hcombined : Subtype D Δ Γ Α Λ v w.strictView :=
        .transRule hsu (hcleanup (Λ ∪ v.loanSet))
      obtain ⟨hmb, hsb⟩ := hcombined.linked hmutb hshared
      exact ⟨w.strictView, hcombined, w.strictView_toBC.trans heu, Value.strictView_allLive hl,
        hstrict, hstrict.mutLoanLinked, hmb, hsb⟩

private theorem strictView_list_eq_map (vs : List Value) :
    Values.strictView vs = vs.map Value.strictView := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Values.strictView, List.map_cons, ih]

/-- Helper lifting `strictView_viewKept_strong` across a matching single-child edge. -/
private theorem strictView_vk_lift {v c : Value} {E : PathElem} {R : PathElems}
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (hc : v.childAt E = some c) (hc' : v.strictView.childAt E = some c.strictView)
    (hhid : ∀ b, InvisibleBorrowsAt.FoldedHiding v b →
      InvisibleBorrowsAt.FoldedHiding v.strictView b)
    (hfb : v.IsForgetBlocker → v.strictView.IsForgetBlocker)
    (hrf : (∃ r, v.resLoanFlag = some (r, false)) → ∃ r, v.strictView.resLoanFlag = some (r, false))
    (hopen : ∀ P, v.InOpenBC a (E :: P) → (c.InOpenBC a P → c.strictView.InOpenBC a R) →
      v.strictView.InOpenBC a (E :: R))
    (ih : ∃ P w, Read c P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ w.toBC = w'.toBC ∧
      (∀ b, c.InsideFoldedHidingAlong P b → c.strictView.InsideFoldedHidingAlong R b) ∧
      (c.ForgetBlockedAlong P → c.strictView.ForgetBlockedAlong R) ∧
      (c.ResFalseAlong P → c.strictView.ResFalseAlong R) ∧
      (c.InOpenBC a P → c.strictView.InOpenBC a R)) :
    ∃ P w, Read v P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ w.toBC = w'.toBC ∧
      (∀ b, v.InsideFoldedHidingAlong P b → v.strictView.InsideFoldedHidingAlong (E :: R) b) ∧
      (v.ForgetBlockedAlong P → v.strictView.ForgetBlockedAlong (E :: R)) ∧
      (v.ResFalseAlong P → v.strictView.ResFalseAlong (E :: R)) ∧
      (v.InOpenBC a P → v.strictView.InOpenBC a (E :: R)) := by
  obtain ⟨P, w, hrP, hwP, hH, hF, hR, hO⟩ := ih
  refine ⟨E :: P, w, Read.cons_iff.mpr ⟨c, hc, hrP⟩, hwP, fun b hb => ?_, fun h => ?_,
    fun h => ?_, fun h => hopen P h hO⟩
  · rcases (InvisibleBorrowsAt.hiding_cons hc).mp hb with hb | hb
    · exact (InvisibleBorrowsAt.hiding_cons hc').mpr (.inl (hhid b hb))
    · exact (InvisibleBorrowsAt.hiding_cons hc').mpr (.inr (hH b hb))
  · rcases (MbOrigin.fb_cons hc).mp h with h | h
    · exact (MbOrigin.fb_cons hc').mpr (.inl (hfb h))
    · exact (MbOrigin.fb_cons hc').mpr (.inr (hF h))
  · rcases (Value.resFalseAlong_cons hc).mp h with h | h
    · exact (Value.resFalseAlong_cons hc').mpr (.inl (hrf h))
    · exact (Value.resFalseAlong_cons hc').mpr (.inr (hR h))

/-- `Value.strictView` only drops hidden empty shared loans, so every mutable borrow of `v.strictView`
    is kept from `v` with preserved hiding ancestors, blockers, unreserved loans, and `InOpenBC`. -/
theorem Value.strictView_viewKept_strong : ∀ (v : Value) (P' : PathElems) (ℓ : LoanId)
    (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
    Read v.strictView P' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') →
    ∃ P w, Read v P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ w.toBC = w'.toBC ∧
      (∀ b, v.InsideFoldedHidingAlong P b → v.strictView.InsideFoldedHidingAlong P' b) ∧
      (v.ForgetBlockedAlong P → v.strictView.ForgetBlockedAlong P') ∧
      (v.ResFalseAlong P → v.strictView.ResFalseAlong P') ∧
      (v.InOpenBC a P → v.strictView.InOpenBC a P')
  | v, P', ℓ, α₀, a, τ_p_0, τ_p, w', hr => by
      cases v with
      | lit | var | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
      | shrBorrow | resBorrow | cyclicResLoan | cyclicResBorrow | fnPtr =>
          simp only [Value.strictView] at hr ⊢
          exact ⟨P', w', hr, rfl, fun _ h => h, id, id, id⟩
      | box c =>
          cases P' with
          | nil => cases Read.det hr (.base rfl rfl)
          | cons e R =>
              obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
              cases e with
              | deref =>
                  simp only [Value.strictView, Value.childAt, Option.some.injEq] at hd
                  subst hd
                  exact strictView_vk_lift (v := .box c) (E := .deref) rfl rfl
                    (fun _ h => by simp [InvisibleBorrowsAt.FoldedHiding] at h) id id
                    (fun _ h hO => hO h)
                    (Value.strictView_viewKept_strong c R ℓ α₀ a τ_p_0 τ_p w' hr')
              | _ => simp [Value.strictView, Value.childAt] at hd
      | mutBorrow ℓ₁ α₁ β₁ p₁ q₁ c =>
          cases P' with
          | nil =>
              have hdet := Read.det hr (.base rfl rfl)
              simp only [Value.strictView, Value.mutBorrow.injEq] at hdet
              obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hdet
              exact ⟨[], c, .base rfl rfl, (Value.strictView_toBC c).symm,
                fun _ h => by simp [Value.InsideFoldedHidingAlong] at h,
                (fun h => by
                  obtain ⟨Q, e, R, _, hP, -⟩ := h
                  cases Q with | nil => cases hP | cons _ _ => cases hP),
                (fun h => by
                  obtain ⟨Q, e, R, _, _, hP, -⟩ := h
                  cases Q with | nil => cases hP | cons _ _ => cases hP),
                fun _ => trivial⟩
          | cons e R =>
              obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
              cases e with
              | deref =>
                  simp only [Value.strictView, Value.childAt, Option.some.injEq] at hd
                  subst hd
                  exact strictView_vk_lift (v := .mutBorrow ℓ₁ α₁ β₁ p₁ q₁ c) (E := .deref)
                    rfl rfl (fun _ h => by simp [InvisibleBorrowsAt.FoldedHiding] at h) id id
                    (fun _ h hO => hO h)
                    (Value.strictView_viewKept_strong c R ℓ α₀ a τ_p_0 τ_p w' hr')
              | _ => simp [Value.strictView, Value.childAt] at hd
      | virtualMutLoan α₁ β₁ c f₁ ts₁ =>
          cases P' with
          | nil => cases Read.det hr (.base rfl rfl)
          | cons e R =>
              obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
              cases e with
              | loan =>
                  simp only [Value.strictView, Value.childAt, Option.some.injEq] at hd
                  subst hd
                  exact strictView_vk_lift (v := .virtualMutLoan α₁ β₁ c f₁ ts₁) (E := .loan)
                    rfl rfl (fun _ h => by simp [InvisibleBorrowsAt.FoldedHiding] at h) id id
                    (fun _ h _ => by simp [Value.InOpenBC] at h)
                    (Value.strictView_viewKept_strong c R ℓ α₀ a τ_p_0 τ_p w' hr')
              | _ => simp [Value.strictView, Value.childAt] at hd
      | fakeMutLoan β₁ c =>
          cases P' with
          | nil => cases Read.det hr (.base rfl rfl)
          | cons e R =>
              obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
              cases e with
              | loan =>
                  simp only [Value.strictView, Value.childAt, Option.some.injEq] at hd
                  subst hd
                  exact strictView_vk_lift (v := .fakeMutLoan β₁ c) (E := .loan)
                    rfl rfl (fun _ h => by simp [InvisibleBorrowsAt.FoldedHiding] at h) id id
                    (fun _ h hO => hO h)
                    (Value.strictView_viewKept_strong c R ℓ α₀ a τ_p_0 τ_p w' hr')
              | _ => simp [Value.strictView, Value.childAt] at hd
      | shrLoan vis ℓ₁ β₁ c =>
          cases vis with
          | false =>
              cases β₁ with
              | none =>
                  simp only [Value.strictView] at hr ⊢
                  obtain ⟨P, w, hrP, hwP, hH, hF, hR, hO⟩ :=
                    Value.strictView_viewKept_strong c P' ℓ α₀ a τ_p_0 τ_p w' hr
                  refine ⟨.loan :: P, w, Read.cons_iff.mpr ⟨c, rfl, hrP⟩, hwP, fun b hb => ?_,
                    fun h => ?_, fun h => ?_, fun h => hO h⟩
                  · rcases (InvisibleBorrowsAt.hiding_cons (v := .shrLoan false ℓ₁ none c) rfl).mp hb with
                      hb | hb
                    · simp [InvisibleBorrowsAt.FoldedHiding] at hb
                    · exact hH b hb
                  · rcases (MbOrigin.fb_cons (v := .shrLoan false ℓ₁ none c) rfl).mp h with h | h
                    · cases h
                    · exact hF h
                  · rcases (Value.resFalseAlong_cons (v := .shrLoan false ℓ₁ none c) rfl).mp h with
                      ⟨_, hf⟩ | h
                    · simp [Value.resLoanFlag] at hf
                    · exact hR h
              | some b₁ =>
                  cases P' with
                  | nil => cases Read.det hr (.base rfl rfl)
                  | cons e R =>
                      obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
                      cases e with
                      | loan =>
                          simp only [Value.strictView, Value.childAt, Option.some.injEq] at hd
                          subst hd
                          exact strictView_vk_lift (v := .shrLoan false ℓ₁ (some b₁) c) (E := .loan)
                            rfl rfl (fun _ h => by simp [InvisibleBorrowsAt.FoldedHiding] at h) id id
                            (fun _ h hO => hO h)
                            (Value.strictView_viewKept_strong c R ℓ α₀ a τ_p_0 τ_p w' hr')
                      | _ => simp [Value.strictView, Value.childAt] at hd
          | true =>
              cases P' with
              | nil => cases Read.det hr (.base rfl rfl)
              | cons e R =>
                  obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
                  cases e with
                  | loan =>
                      simp only [Value.strictView, Value.childAt, Option.some.injEq] at hd
                      subst hd
                      exact strictView_vk_lift (v := .shrLoan true ℓ₁ β₁ c) (E := .loan)
                        rfl rfl (fun _ h => by simp [InvisibleBorrowsAt.FoldedHiding] at h) id id
                        (fun _ h hO => hO h)
                        (Value.strictView_viewKept_strong c R ℓ α₀ a τ_p_0 τ_p w' hr')
                  | _ => simp [Value.strictView, Value.childAt] at hd
      | resLoan res ℓ₁ α₁ β₁ p₁ c vis β₂ γ₁ f₁ ts₁ =>
          cases P' with
          | nil => cases Read.det hr (.base rfl rfl)
          | cons e R =>
              obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
              cases e with
              | loan =>
                  simp only [Value.strictView, Value.childAt, Option.some.injEq] at hd
                  subst hd
                  exact strictView_vk_lift (v := .resLoan res ℓ₁ α₁ β₁ p₁ c vis β₂ γ₁ f₁ ts₁)
                    (E := .loan) rfl rfl (fun _ h => by simp [InvisibleBorrowsAt.FoldedHiding] at h)
                    id id (fun _ h hO => by
                      cases res with
                      | true => exact hO h
                      | false => simp [Value.InOpenBC] at h)
                    (Value.strictView_viewKept_strong c R ℓ α₀ a τ_p_0 τ_p w' hr')
              | _ => simp [Value.strictView, Value.childAt] at hd
      | activatedResLoan α₁ p₁ c₁ β₁ f₁ c =>
          cases P' with
          | nil => cases Read.det hr (.base rfl rfl)
          | cons e R =>
              obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
              cases e with
              | loan =>
                  simp only [Value.strictView, Value.childAt, Option.some.injEq] at hd
                  subst hd
                  exact strictView_vk_lift (v := .activatedResLoan α₁ p₁ c₁ β₁ f₁ c)
                    (E := .loan) rfl rfl (fun _ h => by simp [InvisibleBorrowsAt.FoldedHiding] at h)
                    id id (fun _ h hO => by
                      simp only [Value.strictView, Value.InOpenBC] at h ⊢
                      exact ⟨by simpa only [Value.toBC] using h.1, hO h.2⟩)
                    (Value.strictView_viewKept_strong c R ℓ α₀ a τ_p_0 τ_p w' hr')
              | _ => simp [Value.strictView, Value.childAt] at hd
      | activatedResBorrow α₁ p₁ β₁ f₁ c =>
          cases P' with
          | nil => cases Read.det hr (.base rfl rfl)
          | cons e R =>
              obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
              cases e with
              | loan =>
                  simp only [Value.strictView, Value.childAt, Option.some.injEq] at hd
                  subst hd
                  exact strictView_vk_lift (v := .activatedResBorrow α₁ p₁ β₁ f₁ c)
                    (E := .loan) rfl rfl (fun _ h => by simp [InvisibleBorrowsAt.FoldedHiding] at h)
                    id id (fun _ h hO => by
                      simp only [Value.strictView, Value.InOpenBC] at h ⊢
                      exact ⟨by simpa only [Value.toBC] using h.1, hO h.2⟩)
                    (Value.strictView_viewKept_strong c R ℓ α₀ a τ_p_0 τ_p w' hr')
              | _ => simp [Value.strictView, Value.childAt] at hd
      | ifThenElse s₁ b₁ c τ₁ τ₂ =>
          cases P' with
          | nil => cases Read.det hr (.base rfl rfl)
          | cons e R =>
              obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
              cases e with
              | ifThenElse =>
                  simp only [Value.strictView, Value.childAt, Option.some.injEq] at hd
                  subst hd
                  exact strictView_vk_lift (v := .ifThenElse s₁ b₁ c τ₁ τ₂)
                    (E := .ifThenElse) rfl rfl
                    (fun _ h => by simp [InvisibleBorrowsAt.FoldedHiding] at h) id id
                    (fun _ h hO => hO h)
                    (Value.strictView_viewKept_strong c R ℓ α₀ a τ_p_0 τ_p w' hr')
              | _ => simp [Value.strictView, Value.childAt] at hd
      | bot ov τ =>
          cases ov with
          | none =>
              simp only [Value.strictView] at hr ⊢
              exact ⟨P', w', hr, rfl, fun _ h => h, id, id, id⟩
          | some c =>
              cases P' with
              | nil => cases Read.det hr (.base rfl rfl)
              | cons e R =>
                  obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
                  cases e with
                  | bot =>
                      simp only [Value.strictView, Value.childAt, Option.some.injEq] at hd
                      subst hd
                      exact strictView_vk_lift (v := .bot (some c) τ) (E := .bot) rfl rfl
                        (fun _ h => by simp [InvisibleBorrowsAt.FoldedHiding] at h) id id
                        (fun _ h _ => by simp [Value.InOpenBC] at h)
                        (Value.strictView_viewKept_strong c R ℓ α₀ a τ_p_0 τ_p w' hr')
                  | _ => simp [Value.strictView, Value.childAt] at hd
      | deadMutBorrow α₁ p₀ p₁ c₀ c₁ ov =>
          cases ov with
          | none =>
              simp only [Value.strictView] at hr ⊢
              exact ⟨P', w', hr, rfl, fun _ h => h, id, id, id⟩
          | some c =>
              cases P' with
              | nil => cases Read.det hr (.base rfl rfl)
              | cons e R =>
                  obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
                  cases e with
                  | bot =>
                      simp only [Value.strictView, Value.childAt, Option.some.injEq] at hd
                      subst hd
                      exact strictView_vk_lift (v := .deadMutBorrow α₁ p₀ p₁ c₀ c₁ (some c))
                        (E := .bot) rfl rfl
                        (fun _ h => by simp [InvisibleBorrowsAt.FoldedHiding] at h) id id
                        (fun _ h _ => by simp [Value.InOpenBC] at h)
                        (Value.strictView_viewKept_strong c R ℓ α₀ a τ_p_0 τ_p w' hr')
                  | _ => simp [Value.strictView, Value.childAt] at hd
      | deadShrBorrow α₁ τ₀ τ₁ ov =>
          cases ov with
          | none =>
              simp only [Value.strictView] at hr ⊢
              exact ⟨P', w', hr, rfl, fun _ h => h, id, id, id⟩
          | some c =>
              cases P' with
              | nil => cases Read.det hr (.base rfl rfl)
              | cons e R =>
                  obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
                  cases e with
                  | bot =>
                      simp only [Value.strictView, Value.childAt, Option.some.injEq] at hd
                      subst hd
                      exact strictView_vk_lift (v := .deadShrBorrow α₁ τ₀ τ₁ (some c))
                        (E := .bot) rfl rfl
                        (fun _ h => by simp [InvisibleBorrowsAt.FoldedHiding] at h) id id
                        (fun _ h _ => by simp [Value.InOpenBC] at h)
                        (Value.strictView_viewKept_strong c R ℓ α₀ a τ_p_0 τ_p w' hr')
                  | _ => simp [Value.strictView, Value.childAt] at hd
      | tuple vs =>
          cases P' with
          | nil => cases Read.det hr (.base rfl rfl)
          | cons e R =>
              obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
              cases e with
              | field k =>
                  simp only [Value.strictView, Value.childAt, strictView_list_eq_map,
                    List.getElem?_map] at hd
                  cases hget : vs[k]? with
                  | none => simp [hget] at hd
                  | some c =>
                      rw [hget] at hd
                      simp only [Option.map_some, Option.some.injEq] at hd
                      subst hd
                      have _ : sizeOf c < sizeOf (Value.tuple vs) := by
                        have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hget)
                        simp only [Value.tuple.sizeOf_spec]; omega
                      exact strictView_vk_lift (v := .tuple vs) (E := .field k) hget
                        (by simp only [Value.strictView, Value.childAt, strictView_list_eq_map,
                              List.getElem?_map, hget, Option.map_some])
                        (fun _ h => by simp [InvisibleBorrowsAt.FoldedHiding] at h) id id
                        (fun P h hO => by
                          simp only [Value.strictView, Value.InOpenBC, strictView_list_eq_map,
                            List.getElem?_map, hget, Option.map_some] at h ⊢
                          exact hO h)
                        (Value.strictView_viewKept_strong c R ℓ α₀ a τ_p_0 τ_p w' hr')
              | _ => simp [Value.strictView, Value.childAt] at hd
      | adt T n cons hdr τs vs ηs ζ φ =>
          cases P' with
          | nil => cases Read.det hr (.base rfl rfl)
          | cons e R =>
              obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
              cases e with
              | field k =>
                  simp only [Value.strictView, Value.childAt, strictView_list_eq_map,
                    List.getElem?_map] at hd
                  cases hget : vs[k]? with
                  | none => simp [hget] at hd
                  | some c =>
                      rw [hget] at hd
                      simp only [Option.map_some, Option.some.injEq] at hd
                      subst hd
                      have _ : sizeOf c < sizeOf (Value.adt T n cons hdr τs vs ηs ζ φ) := by
                        have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hget)
                        simp only [Value.adt.sizeOf_spec]; omega
                      exact strictView_vk_lift (v := .adt T n cons hdr τs vs ηs ζ φ) (E := .field k)
                        hget
                        (by simp only [Value.strictView, Value.childAt, strictView_list_eq_map,
                              List.getElem?_map, hget, Option.map_some])
                        (fun _ h => by
                          obtain ⟨_, _, _, _, _, _, _, _, he, hm⟩ := h
                          cases he
                          exact ⟨_, _, _, _, _, _, _, _, rfl, hm⟩)
                        id id
                        (fun P h hO => by
                          cases cons with
                          | true =>
                              simp only [Value.strictView, Value.InOpenBC, strictView_list_eq_map,
                                List.getElem?_map, hget, Option.map_some] at h ⊢
                              exact hO h
                          | false =>
                              cases ηs with
                              | cons => simp [Value.InOpenBC] at h
                              | nil =>
                                  cases ζ with
                                  | some => simp [Value.InOpenBC] at h
                                  | none =>
                                      simp only [Value.strictView, Value.InOpenBC,
                                        strictView_list_eq_map, List.getElem?_map, hget,
                                        Option.map_some] at h ⊢
                                      refine ⟨?_, hO h.2⟩
                                      have hto := Value.strictView_toBC (.adt T n false hdr τs vs [] none φ)
                                      simp only [Value.strictView, strictView_list_eq_map] at hto
                                      rw [hto]
                                      exact h.1)
                        (Value.strictView_viewKept_strong c R ℓ α₀ a τ_p_0 τ_p w' hr')
              | _ => simp [Value.strictView, Value.childAt] at hd
      | variants T n τs vs V =>
          cases P' with
          | nil => cases Read.det hr (.base rfl rfl)
          | cons e R =>
              obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
              cases e with
              | field k =>
                  simp only [Value.strictView, Value.childAt, strictView_list_eq_map,
                    List.getElem?_map] at hd
                  cases hget : vs[k]? with
                  | none => simp [hget] at hd
                  | some c =>
                      rw [hget] at hd
                      simp only [Option.map_some, Option.some.injEq] at hd
                      subst hd
                      have _ : sizeOf c < sizeOf (Value.variants T n τs vs V) := by
                        have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hget)
                        simp only [Value.variants.sizeOf_spec]; omega
                      exact strictView_vk_lift (v := .variants T n τs vs V) (E := .field k)
                        hget
                        (by simp only [Value.strictView, Value.childAt, strictView_list_eq_map,
                              List.getElem?_map, hget, Option.map_some])
                        (fun _ h => by simp [InvisibleBorrowsAt.FoldedHiding] at h) id id
                        (fun P h hO => by
                          simp only [Value.strictView, Value.InOpenBC] at h ⊢
                          split at h
                          next hlt =>
                              rw [if_pos hlt]
                              simp only [strictView_list_eq_map, List.getElem?_map, hget,
                                Option.map_some] at h ⊢
                              exact hO h
                          next => exact h.elim)
                        (Value.strictView_viewKept_strong c R ℓ α₀ a τ_p_0 τ_p w' hr')
              | _ => simp [Value.strictView, Value.childAt] at hd
termination_by v => sizeOf v

theorem Value.viewKept_strictView (Γ : BC.LftCtx) (v : Value) : v.ViewKept Γ v.strictView :=
  fun _ P' ℓ α₀ a τ_p_0 τ_p w' hr => by
    obtain ⟨P, w, hrP, hwP, hH, hF, hR, hO⟩ := Value.strictView_viewKept_strong v P' ℓ α₀ a τ_p_0 τ_p w' hr
    exact .inl ⟨P, w, hrP, hwP, hH, hF, hR, fun h => .inr (.inr (hO h))⟩

/-- `BC.Subtype.retargetValueResFfk` additionally preserving `Value.ViewKept`. -/
theorem BC.Subtype.retargetValueResFfkVk {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {τ τ' : BC.Ty}
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') :
    ∀ {Ω : Env} {Λ : Finset LoanId} {v : Value},
      (v.toBC = τ) →
      Value.AllValidLifetimes Γ v →
      Value.WellFormed D Δ Γ Α v allowDead →
      v.MutBorrowLinked D Δ Γ Ω →
      v.SharedBorrowLinked D Δ Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Ty.ValidLifetimes Γ τ' →
      D.WellFormed → v.HiddenLive Γ → v.AnchorsDead Γ →
      ∃ target : Value,
        Subtype D Δ Γ Α Λ v target ∧
        target.toBC = τ' ∧
        Value.AllValidLifetimes Γ target ∧
        Value.WellFormed D Δ Γ Α target allowDead ∧
        target.MutLoanLinked D Δ Γ ∧
        target.MutBorrowLinked D Δ Γ Ω ∧
        target.SharedBorrowLinked D Δ Γ Ω ∧
        v.ResKept target ∧ v.ACKept target ∧ v.FoldFieldsKept target ∧ v.ViewKept Γ target := by
  intro Ω Λ v hto hal hwt hmutb hshared hvalid hal' hD hHL hAD
  have hseq : subtypeSequence D Δ Γ Α τ [τ'] := ⟨hsub, trivial⟩
  have htargets : ∀ σ ∈ [τ'], BC.Ty.ValidLifetimes Γ σ := by
    intro σ hσ
    simp only [List.mem_singleton] at hσ
    exact hσ ▸ hal'
  obtain ⟨w, hsteps, he, hw, hl, hcount, hres, hac, hff, hvk⟩ :=
    transportLiveSubtypeSequenceBackwardResVk hD (Finset.Subset.refl Λ) hvalid hwt hto hal
      htargets hseq hHL hAD
  obtain ⟨u, hsu, heu, -, htail⟩ := hsteps
  change u = w at htail
  subst u
  cases allowDead with
  | true =>
      obtain ⟨hmb, hsb⟩ := hsu.linked hmutb hshared
      exact ⟨w, hsu, heu, hl, hw, hw.mutLoanLinked, hmb, hsb, hres, hac, hff.toFoldFieldsKept, hvk⟩
  | false =>
      have hislands := hsu.strictIslands hwt.strictIslands
      obtain ⟨hstrict, hcleanup⟩ := w.strictify hD hw hl hislands
      have hcombined : Subtype D Δ Γ Α Λ v w.strictView :=
        .transRule hsu (hcleanup (Λ ∪ v.loanSet))
      obtain ⟨hmb, hsb⟩ := hcombined.linked hmutb hshared
      exact ⟨w.strictView, hcombined, w.strictView_toBC.trans heu, Value.strictView_allLive hl,
        hstrict, hstrict.mutLoanLinked, hmb, hsb, hres.trans w.resKept_strictView,
        hac.trans w.acKept_strictView, hff.strictView,
        hvk.trans (fun hvl => (hsu.pinOriginW (fun _ => False) hvl).1) (w.viewKept_strictView Γ)⟩

/-- `BC.Subtype.retargetValue`, with the unreserved reserved loans of the source kept in the
    target (`Value.ResKept`): the transport never reserves again an unreserved loan, and the
    strict view keeps them; with the contained fold anchors kept (`Value.ACKept`); and with the
    fields of the folded values hiding a lifetime kept, up to their strict view
    (`Value.FoldFieldsKept`, `reports/bc3-hcs-design-v17.md` R19.1). -/
theorem BC.Subtype.retargetValueResFfk {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {τ τ' : BC.Ty}
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') :
    ∀ {Ω : Env} {Λ : Finset LoanId} {v : Value},
      (v.toBC = τ) →
      Value.AllValidLifetimes Γ v →
      Value.WellFormed D Δ Γ Α v allowDead →
      v.MutBorrowLinked D Δ Γ Ω →
      v.SharedBorrowLinked D Δ Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Ty.ValidLifetimes Γ τ' →
      D.WellFormed → v.HiddenLive Γ → v.AnchorsDead Γ →
      ∃ target : Value,
        Subtype D Δ Γ Α Λ v target ∧
        target.toBC = τ' ∧
        Value.AllValidLifetimes Γ target ∧
        Value.WellFormed D Δ Γ Α target allowDead ∧
        target.MutLoanLinked D Δ Γ ∧
        target.MutBorrowLinked D Δ Γ Ω ∧
        target.SharedBorrowLinked D Δ Γ Ω ∧
        v.ResKept target ∧ v.ACKept target ∧ v.FoldFieldsKept target := by
  intro Ω Λ v hto hal hwt hmutb hshared hvalid hal' hD hHL hAD
  have hseq : subtypeSequence D Δ Γ Α τ [τ'] := ⟨hsub, trivial⟩
  have htargets : ∀ σ ∈ [τ'], BC.Ty.ValidLifetimes Γ σ := by
    intro σ hσ
    simp only [List.mem_singleton] at hσ
    exact hσ ▸ hal'
  obtain ⟨w, hsteps, he, hw, hl, hcount, hres, hac, hff⟩ :=
    transportLiveSubtypeSequenceBackwardRes hD (Finset.Subset.refl Λ) hvalid hwt hto hal
      htargets hseq hHL hAD
  obtain ⟨u, hsu, heu, -, htail⟩ := hsteps
  change u = w at htail
  subst u
  cases allowDead with
  | true =>
      obtain ⟨hmb, hsb⟩ := hsu.linked hmutb hshared
      exact ⟨w, hsu, heu, hl, hw, hw.mutLoanLinked, hmb, hsb, hres, hac, hff.toFoldFieldsKept⟩
  | false =>
      have hislands := hsu.strictIslands hwt.strictIslands
      obtain ⟨hstrict, hcleanup⟩ := w.strictify hD hw hl hislands
      have hcombined : Subtype D Δ Γ Α Λ v w.strictView :=
        .transRule hsu (hcleanup (Λ ∪ v.loanSet))
      obtain ⟨hmb, hsb⟩ := hcombined.linked hmutb hshared
      exact ⟨w.strictView, hcombined, w.strictView_toBC.trans heu, Value.strictView_allLive hl,
        hstrict, hstrict.mutLoanLinked, hmb, hsb, hres.trans w.resKept_strictView,
        hac.trans w.acKept_strictView, hff.strictView⟩

/-- `BC.Subtype.retargetValueResFfk` without the fold fields. -/
theorem BC.Subtype.retargetValueResAnchors {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {τ τ' : BC.Ty}
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') :
    ∀ {Ω : Env} {Λ : Finset LoanId} {v : Value},
      (v.toBC = τ) →
      Value.AllValidLifetimes Γ v →
      Value.WellFormed D Δ Γ Α v allowDead →
      v.MutBorrowLinked D Δ Γ Ω →
      v.SharedBorrowLinked D Δ Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Ty.ValidLifetimes Γ τ' →
      D.WellFormed → v.HiddenLive Γ → v.AnchorsDead Γ →
      ∃ target : Value,
        Subtype D Δ Γ Α Λ v target ∧
        target.toBC = τ' ∧
        Value.AllValidLifetimes Γ target ∧
        Value.WellFormed D Δ Γ Α target allowDead ∧
        target.MutLoanLinked D Δ Γ ∧
        target.MutBorrowLinked D Δ Γ Ω ∧
        target.SharedBorrowLinked D Δ Γ Ω ∧
        v.ResKept target ∧ v.ACKept target := by
  intro Ω Λ v hto hal hwt hmutb hshared hvalid hal' hD hHL hAD
  obtain ⟨target, hs, ht, hl, hw, hml, hmb, hsb, hres, hac, -⟩ :=
    BC.Subtype.retargetValueResFfk hsub hto hal hwt hmutb hshared hvalid hal' hD hHL hAD
  exact ⟨target, hs, ht, hl, hw, hml, hmb, hsb, hres, hac⟩

end BorrowCheck.LLBCA

end
