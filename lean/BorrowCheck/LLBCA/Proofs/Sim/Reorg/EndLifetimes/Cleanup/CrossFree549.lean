module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.Top1544

/-!
# CROSS-FREE-1: the crossings above the first absorber of a fold field's own typing (round m549B)

`reports/bc3-wB-m549.md`; R2 of `reports/bc3-wI-m545.md`. The loan-aware descent of a fold field's own
trans-free typing along the trigger's path (`BC.SubtypeTF.coreDesc_m509B`) records the congruent descent
down to its first stop as a certificate (`BC.CDC_m521B`). Here:

* `BC.CDC_m521B.rebuild_m549B`: a certificate REBUILDS — a new node typed at the certificate's end
  re-types the whole source (each certificate step records the premises of its rule);
* `BC.CDC_m521B.crossMB_m549B`: at every mutable borrow `&a mut (τ_p | σ_Z)` crossed by the
  certificate's path, the certificate passes by target peels and the congruence
  Subtype-MutableBorrow against `&β mut (τ'_p | τ_c)` (`a ≥ β`, `τ'_p ≤ τ_p` at `∅`), with a
  sub-certificate from `σ_Z` to `τ_c` at the filtered index; the peeled target is a transparent image
  of the field type (`BC.Ty.GPath_m256A`) and, along the way, a good index stays good and the target
  `HUC` (as `BC.CDC_m521B.good_m544`).

Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The certificate rebuilds -/

/-- **A congruent descent certificate rebuilds** (round m549B): replacing the certificate's node `N`
    by any `w` typed against the end target `t` at the end index `Α'` re-types the whole source
    against `τ` at `Α` — every step of `BC.CDC_m521B` records the premises of its rule (siblings,
    promises, compatibilities, the peeled target layers). -/
theorem BC.CDC_m521B.rebuild_m549B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α Α' : BC.LftSet}
    {σ τ N t : BC.Ty} {P : BC.PathElems} (h : BC.CDC_m521B D Δ Γ Α σ τ P N t Α') :
    ∀ {w σ' : BC.Ty}, BC.Ty.LoanReplaceFP σ P N w σ' → BC.SubtypeTF D Δ Γ Α' w t →
      BC.SubtypeTF D Δ Γ Α σ' τ := by
  induction h with
  | nil =>
      intro w σ' hrep hw
      cases hrep
      exact hw
  | mlr _ ih =>
      intro w σ' hrep hw
      exact .mutLoanRight rfl rfl (ih hrep hw)
  | slr _ ih =>
      intro w σ' hrep hw
      exact .shrLoanRight rfl rfl (ih hrep hw)
  | resLoanR hd hc₁ hc₂ hw₁ hw₂ _ ih =>
      intro w σ' hrep hw
      exact .resLoanRight rfl hd hc₁ hc₂ (ih hrep hw) hw₁ hw₂
  | resBorrowR _ hwf ih =>
      intro w σ' hrep hw
      exact .resBorrowRight rfl (ih hrep hw) hwf
  | box _ ih =>
      intro w σ' hrep hw
      cases hrep with
      | box hr => exact .box rfl rfl (ih hr hw)
  | mutBorrow hge hp hwp _ ih =>
      intro w σ' hrep hw
      cases hrep with
      | mutBorrow hr => exact .mutBorrow rfl rfl hge hp (ih hr hw) hwp
  | @tuple Α Α' σs τs i σ τ N t P hσ hτ hlen hall _ ih =>
      intro w σ' hrep hw
      cases hrep with
      | @tuple _ _ σ₀ σ₀' _ _ _ hσ₀ hr =>
          rw [hσ] at hσ₀
          cases hσ₀
          have hi : i < σs.length := (List.getElem?_eq_some_iff.mp hσ).1
          refine .tuple rfl rfl (by simp [hlen]) fun j hj => ?_
          have hj' : j < σs.length := by simpa using hj
          by_cases hji : i = j
          · subst hji
            have hτi : τs[i]'(hlen ▸ hi) = τ := (List.getElem?_eq_some_iff.mp hτ).2
            simp only [List.getElem_set_self, hτi]
            exact ih hr hw
          · simp only [List.getElem_set_ne hji]
            exact hall j hj'
  | @cons Α Α' T n τs τs' υs υs' k σ τ N t P hσ hτ hlenτ hcomp hlen hall hwf _ ih =>
      intro w σ' hrep hw
      cases hrep with
      | @cons _ _ _ _ _ σ₀ σ₀' _ _ _ hσ₀ hr =>
          rw [hσ] at hσ₀
          cases hσ₀
          have hi : k < υs.length := (List.getElem?_eq_some_iff.mp hσ).1
          refine .cons rfl rfl hlenτ hcomp (by simp [hlen]) (fun j hj => ?_) hwf
          have hj' : j < υs.length := by simpa using hj
          by_cases hji : k = j
          · subst hji
            have hτi : υs'[k]'(hlen ▸ hi) = τ := (List.getElem?_eq_some_iff.mp hτ).2
            simp only [List.getElem_set_self, hτi]
            exact ih hr hw
          · simp only [List.getElem_set_ne hji]
            exact hall j hj'
  | @consVariants Α Α' T n τs τs' υs υs' V' k σ τ N t P hwv hlenτ hcomp hlk hlen hall hσ hτ _ ih =>
      intro w σ' hrep hw
      cases hrep with
      | @cons _ _ _ _ _ σ₀ σ₀' _ _ _ hσ₀ hr =>
          rw [hσ] at hσ₀
          cases hσ₀
          have hi : k < υs.length := (List.getElem?_eq_some_iff.mp hσ).1
          have hlen' : (υs.set k σ₀').length = υs'.length := by simp [hlen]
          have hf : ∀ j (hj : j < (υs.set k σ₀').length),
              BC.SubtypeTF D Δ Γ Α (υs.set k σ₀')[j] (υs'[j]'(hlen' ▸ hj)) := by
            intro j hj
            have hj' : j < υs.length := by simpa using hj
            by_cases hji : k = j
            · subst hji
              have hτi : υs'[k]'(hlen ▸ hi) = τ := (List.getElem?_eq_some_iff.mp hτ).2
              simp only [List.getElem_set_self, hτi]
              exact ih hr hw
            · simp only [List.getElem_set_ne hji]
              exact hall j hj'
          exact .consVariants rfl rfl
            (BC.Subtype.cons_variants_of_shape_m638B hwv hlenτ hcomp hlk hlen'
              fun j hj _ => (hf j hj).toSubtype)
            hlk hlen' hf
  | @consAdt Α Α' T T_d n αs' τs τs' υs τf k σ τ N t P hl hT hαl hlenτ hcomp hwfτ hn hex hf
      hlenυ hall hσ hτ _ ih =>
      intro w σ' hrep hw
      cases hrep with
      | @cons _ _ _ _ _ σ₀ σ₀' _ _ _ hσ₀ hr =>
          rw [hσ] at hσ₀
          cases hσ₀
          have hi : k < υs.length := (List.getElem?_eq_some_iff.mp hσ).1
          refine .consAdt hl rfl rfl hT hαl hlenτ hcomp hwfτ hn hex hf (by simp [hlenυ])
            fun j hj => ?_
          have hj' : j < υs.length := by simpa using hj
          by_cases hji : k = j
          · subst hji
            have hτi : τf[k]'(hlenυ ▸ hi) = τ := (List.getElem?_eq_some_iff.mp hτ).2
            simp only [List.getElem_set_self, hτi]
            exact ih hr hw
          · simp only [List.getElem_set_ne hji]
            exact hall j hj'
  | variants _ _ hl hk _ hreb _ ih =>
      intro w σ' hrep hw
      cases hrep with
      | variants hl₀ hk₀ hr =>
          rw [hl] at hl₀
          cases hl₀
          rw [hk] at hk₀
          cases hk₀
          exact hreb _ (ih hr hw)
  | ite0 h₁ _ ih =>
      intro w σ' hrep hw
      cases hrep with
      | ite0 hr => exact .ifThenElse rfl rfl (ih hr hw) h₁
  | ite1 h₀ _ ih =>
      intro w σ' hrep hw
      cases hrep with
      | ite1 hr => exact .ifThenElse rfl rfl h₀ (ih hr hw)
  | mutLoan hle _ ih =>
      intro w σ' hrep hw
      cases hrep with
      | mutLoan hr => exact .mutLoan rfl rfl hle (ih hr hw)
  | shrLoan hle _ ih =>
      intro w σ' hrep hw
      cases hrep with
      | shrLoan hr => exact .shrLoan rfl rfl hle (ih hr hw)
  | subsumed hβ hle _ ih =>
      intro w σ' hrep hw
      cases hrep with
      | shrLoan hr => exact .shrLoanSubsumed rfl rfl hβ hle (ih hr hw)
  | mutDeadLeft hd _ ih =>
      intro w σ' hrep hw
      cases hrep with
      | mutLoan hr => exact .mutLoanDeadLeft rfl rfl hd (ih hr hw)
  | shrDeadLeft hd _ ih =>
      intro w σ' hrep hw
      cases hrep with
      | shrLoan hr => exact .shrLoanDeadLeft rfl rfl hd (ih hr hw)

/-! ### The certificate at a crossed mutable borrow -/

/-- **At a mutable borrow crossed by its path, a certificate passes by target peels and the
    congruence** (round m549B): the source's node `&a mut (τ_p | σ_Z)` at `P₁` (the path continuing
    through its current) meets, after the target's loan layers are peeled (a `BC.Ty.GPath_m256A`
    image of the target), `&β mut (τ'_p | τ_c)` with `a ≥ β` and `τ'_p ≤ τ_p` at `∅`; below it the
    certificate continues from `σ_Z` to `τ_c` at the filtered index. A good index stays good and the
    target `HUC` down to the crossing (`BC.CDC_m521B.good_m544`'s steps). -/
theorem BC.CDC_m521B.crossMB_m549B {Δ : BC.TyVarCtx} {ok : Option Lifetime → Prop}
    {Γ₀ : BC.LftCtx} {Ω : Env} (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ₀.live)
    (hup : Env.UpWf Γ₀ Ω) {α₀ : Lifetime} {Γ : BC.LftCtx}
    (hΓ : Γ = Env.hctx Γ₀ Ω) {Α Α' : BC.LftSet} {σ τ N t : BC.Ty} {P : BC.PathElems}
    (h : BC.CDC_m521B D Δ Γ Α σ τ P N t Α') :
    ∀ {P₁ P₂ : BC.PathElems} {a : Option Lifetime} {τ_p σZ : BC.Ty},
      P = P₁ ++ .deref :: P₂ → BC.Ty.LoanAtFP σ P₁ (.mutBorrow (a : Option BC.LftVar) τ_p σZ) →
      ∃ (ΑZ : BC.LftSet) (β : Option Lifetime) (τ'_p τc : BC.Ty) (PG : BC.PathElems),
        BC.Ty.GPath_m256A D ok τ PG (.mutBorrow (β : Option BC.LftVar) τ'_p τc) ∧
        (BC.Ty.HUC_m544 Γ Ω α₀ τ → BC.LftSet.Good_m536C Γ Ω α₀ Α →
          BC.LftSet.Good_m536C Γ Ω α₀ ΑZ ∧
            BC.Ty.HUC_m544 Γ Ω α₀ (.mutBorrow (β : Option BC.LftVar) τ'_p τc)) ∧
        BC.LftGe Γ a β ∧ BC.SubtypeTF D Δ Γ ∅ τ'_p τ_p ∧
        BC.CDC_m521B D Δ Γ (BC.LftSet.filterLe Γ a ΑZ) σZ τc P₂ N t Α' := by
  induction h with
  | nil =>
      intro P₁ P₂ a τ_p σZ hP _
      exact absurd hP.symm (by simp)
  | mlr _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      obtain ⟨ΑZ, β, τ'_p, τc, PG, hg, hgd, hge, hp, hc⟩ := ih hP hL
      refine ⟨ΑZ, β, τ'_p, τc, PG, .mutLoan hg, fun hu hgo => hgd (hu.sub fun x hx => ?_) hgo,
        hge, hp, hc⟩
      simp only [BC.Ty.lifetimes]
      exact Finset.mem_union_right _ hx
  | slr _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      obtain ⟨ΑZ, β, τ'_p, τc, PG, hg, hgd, hge, hp, hc⟩ := ih hP hL
      refine ⟨ΑZ, β, τ'_p, τc, PG, .shrLoan hg, fun hu hgo => hgd (hu.sub fun x hx => ?_)
        (hgo.insert_m544 fun x hx => hu x ?_), hge, hp, hc⟩
      · simp only [BC.Ty.lifetimes]
        exact Finset.mem_union_right _ hx
      · simp only [BC.Ty.lifetimes]
        exact Finset.mem_union_left _ (BC.LftVar.mem_freeLifetimes_coe_m544 hx)
  | resLoanR _ _ _ _ _ _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      obtain ⟨ΑZ, β, τ'_p, τc, PG, hg, hgd, hge, hp, hc⟩ := ih hP hL
      refine ⟨ΑZ, β, τ'_p, τc, PG, .resLoan hg, fun hu hgo => hgd (hu.sub fun x hx => ?_) hgo,
        hge, hp, hc⟩
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      tauto
  | resBorrowR _ _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      obtain ⟨ΑZ, β, τ'_p, τc, PG, hg, hgd, hge, hp, hc⟩ := ih hP hL
      refine ⟨ΑZ, β, τ'_p, τc, PG, .resBorrow hg, fun hu hgo => hgd (hu.sub fun x hx => ?_) hgo,
        hge, hp, hc⟩
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      tauto
  | box _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      cases P₁ with
      | nil => cases hL
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hL with
          | box hL =>
              obtain ⟨ΑZ, β, τ'_p, τc, PG, hg, hgd, hge, hp, hc⟩ := ih hP hL
              exact ⟨ΑZ, β, τ'_p, τc, _, .box hg,
                fun hu hgo => hgd (hu.sub fun x hx => by simpa only [BC.Ty.lifetimes] using hx) hgo,
                hge, hp, hc⟩
  | @mutBorrow Α Α' σ τ N t P α β τ_p τ'_p hge hp hwp hc ih =>
      intro P₁ P₂ a τ_p₁ σZ hP hL
      cases P₁ with
      | nil =>
          simp only [List.nil_append, List.cons.injEq, true_and] at hP
          subst hP
          have h₀ := hL.nil_inv
          simp only [BC.Ty.mutBorrow.injEq, BC.LftVar.monadLift_inj] at h₀
          obtain ⟨rfl, rfl, rfl⟩ := h₀
          exact ⟨Α, β, τ'_p, τ, [], .nil, fun hu hgo => ⟨hgo, hu⟩, hge, hp, hc⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hL with
          | mutBorrow hL =>
              obtain ⟨ΑZ, β', τ''_p, τc, PG, hg, hgd, hge', hp', hc'⟩ := ih hP hL
              refine ⟨ΑZ, β', τ''_p, τc, _, .mutBorrow hg, fun hu hgo => hgd (hu.sub fun x hx => ?_)
                (by subst hΓ; exact BC.LftSet.filterLe_good_m536C hnl hup _ hgo), hge', hp', hc'⟩
              simp only [BC.Ty.lifetimes, Finset.mem_union]
              exact .inr hx
  | tuple hσ hτ _ _ _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      cases P₁ with
      | nil => cases hL
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hL with
          | tuple hσ' hL =>
              rw [hσ] at hσ'
              cases hσ'
              obtain ⟨ΑZ, β, τ'_p, τc, PG, hg, hgd, hge, hp, hc⟩ := ih hP hL
              refine ⟨ΑZ, β, τ'_p, τc, _, .tuple hτ hg, fun hu hgo => hgd (hu.sub fun x hx => ?_) hgo,
                hge, hp, hc⟩
              simp only [BC.Ty.lifetimes]
              exact mem_foldl_union_lifetimes.mpr (.inr ⟨_, List.mem_of_getElem? hτ, hx⟩)
  | cons hσ hτ _ _ _ _ _ _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      cases P₁ with
      | nil => cases hL
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hL with
          | cons hσ' hL =>
              rw [hσ] at hσ'
              cases hσ'
              obtain ⟨ΑZ, β, τ'_p, τc, PG, hg, hgd, hge, hp, hc⟩ := ih hP hL
              refine ⟨ΑZ, β, τ'_p, τc, _, .cons hτ hg, fun hu hgo => hgd (hu.sub fun x hx => ?_) hgo,
                hge, hp, hc⟩
              simp only [BC.Ty.lifetimes]
              exact mem_foldl_union_lifetimes.mpr (.inr ⟨_, List.mem_of_getElem? hτ, hx⟩)
  | consVariants _ _ _ hlk _ _ hσ hτ _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      cases P₁ with
      | nil => cases hL
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hL with
          | cons hσ' hL =>
              rw [hσ] at hσ'
              cases hσ'
              obtain ⟨ΑZ, β, τ'_p, τc, PG, hg, hgd, hge, hp, hc⟩ := ih hP hL
              refine ⟨ΑZ, β, τ'_p, τc, _, .variants hlk hτ hg,
                fun hu hgo => hgd (hu.sub fun x hx => ?_) hgo, hge, hp, hc⟩
              exact BC.Ty.mem_lifetimes_variants.mpr
                ⟨_, BC.Variants.lookup_mem hlk, _, List.mem_of_getElem? hτ, hx⟩
  | consAdt _ hT _ _ _ _ _ hex hf _ _ hσ hτ _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      cases P₁ with
      | nil => cases hL
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hL with
          | cons hσ' hL =>
              rw [hσ] at hσ'
              cases hσ'
              obtain ⟨ΑZ, β, τ'_p, τc, PG, hg, hgd, hge, hp, hc⟩ := ih hP hL
              have hτ' := hτ
              rw [← hf, ← BC.TypeDecl.fieldTypes_of_ctorExists_nil hex _ _ []] at hτ'
              refine ⟨ΑZ, β, τ'_p, τc, _, .adt (γs := []) hT (by rw [hex]; rfl) (by simp) hτ' hg,
                fun hu hgo => hgd (hu.sub fun x hx => ?_) hgo, hge, hp, hc⟩
              rcases ABS.mem_fieldTypes_lifetimes hτ' hx with h | h
              · exact h
              · simp at h
  | @variants _ _ _ _ _ _ _ _ _ τ _ _ _ _ _ _ hl hk hst _ _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      cases P₁ with
      | nil => cases hL
      | cons e P₁ =>
          cases P₁ with
          | nil => cases hL
          | cons e' P₁ =>
              simp only [List.cons_append, List.cons.injEq] at hP
              obtain ⟨rfl, rfl, hP⟩ := hP
              cases hL with
              | variants hl' hk' hL =>
                  rw [hl] at hl'
                  cases hl'
                  rw [hk] at hk'
                  cases hk'
                  obtain ⟨ΑZ, β, τ'_p, τc, PG, hg, hgd, hge, hp, hc⟩ := ih hP hL
                  have hgu : ∃ PG', BC.Ty.GPath_m256A D ok τ PG'
                      (.mutBorrow (β : Option BC.LftVar) τ'_p τc) := by
                    rcases hst with ⟨τs', V', υs', rfl, hl₁, hk₁⟩ | ⟨T_d, αs', τs', rfl, hT, hex, hF⟩ |
                      ⟨τs', υs', rfl, hk₁⟩
                    · exact ⟨_, .variants hl₁ hk₁ hg⟩
                    · rw [← BC.TypeDecl.fieldTypes_of_ctorExists_nil hex _ _ []] at hF
                      exact ⟨_, .adt (γs := []) hT (by rw [hex]; rfl) (by simp) hF hg⟩
                    · exact ⟨_, .cons hk₁ hg⟩
                  obtain ⟨PG', hg'⟩ := hgu
                  exact ⟨ΑZ, β, τ'_p, τc, PG', hg',
                    fun hu hgo => hgd (hu.sub fun x hx => hst.lifetimes_subset hx) hgo, hge, hp, hc⟩
  | ite0 _ _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      cases P₁ with
      | nil => cases hL
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hL with
          | ite0 hL =>
              obtain ⟨ΑZ, β, τ'_p, τc, PG, hg, hgd, hge, hp, hc⟩ := ih hP hL
              refine ⟨ΑZ, β, τ'_p, τc, PG, .ite0 hg, fun hu hgo => hgd (hu.sub fun x hx => ?_) hgo,
                hge, hp, hc⟩
              simp only [BC.Ty.lifetimes, Finset.mem_union]
              exact .inl hx
  | ite1 _ _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      cases P₁ with
      | nil => cases hL
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hL with
          | ite1 hL =>
              obtain ⟨ΑZ, β, τ'_p, τc, PG, hg, hgd, hge, hp, hc⟩ := ih hP hL
              refine ⟨ΑZ, β, τ'_p, τc, PG, .ite1 hg, fun hu hgo => hgd (hu.sub fun x hx => ?_) hgo,
                hge, hp, hc⟩
              simp only [BC.Ty.lifetimes, Finset.mem_union]
              exact .inr hx
  | mutLoan _ _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      cases P₁ with
      | nil => cases hL
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hL with
          | mutLoan hL =>
              obtain ⟨ΑZ, β, τ'_p, τc, PG, hg, hgd, hge, hp, hc⟩ := ih hP hL
              refine ⟨ΑZ, β, τ'_p, τc, PG, .mutLoan hg, fun hu hgo => hgd (hu.sub fun x hx => ?_)
                hgo, hge, hp, hc⟩
              simp only [BC.Ty.lifetimes]
              exact Finset.mem_union_right _ hx
  | shrLoan _ _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      cases P₁ with
      | nil => cases hL
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hL with
          | shrLoan hL =>
              obtain ⟨ΑZ, β, τ'_p, τc, PG, hg, hgd, hge, hp, hc⟩ := ih hP hL
              refine ⟨ΑZ, β, τ'_p, τc, PG, .shrLoan hg, fun hu hgo => hgd (hu.sub fun x hx => ?_)
                (hgo.insert_m544 fun x hx => hu x ?_), hge, hp, hc⟩
              · simp only [BC.Ty.lifetimes]
                exact Finset.mem_union_right _ hx
              · simp only [BC.Ty.lifetimes]
                exact Finset.mem_union_left _ (BC.LftVar.mem_freeLifetimes_coe_m544 hx)
  | subsumed _ _ _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      cases P₁ with
      | nil => cases hL
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hL with
          | shrLoan hL => exact ih hP hL
  | mutDeadLeft _ _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      cases P₁ with
      | nil => cases hL
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hL with
          | mutLoan hL => exact ih hP hL
  | shrDeadLeft _ _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      cases P₁ with
      | nil => cases hL
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hL with
          | shrLoan hL => exact ih hP hL

/-! ### A split of the value path of a path through loans -/

private theorem Value.SLPathFP.splitV_nil_m549B {c : Value} {R₂ : PathElems} {R' : BC.PathElems}
    (h : c.SLPathFP R₂ R') :
    ∃ R₁' R₂', R' = R₁' ++ R₂' ∧ c.SLPathFP [] R₁' ∧ ∀ N, Read c [] N → N.SLPathFP R₂ R₂' :=
  ⟨[], R', rfl, .nil, fun N hN => by
    cases Read.det hN (.base rfl rfl)
    exact h⟩

/-- **A split of the VALUE path of a path through loans is a split of its BC image** (round m549B: a local copy of `Value.SLPathFP.splitV_m457I`, whose file imports
    the walk kit; the converse
    direction of `Value.SLPathFP.split_fwv`). -/
theorem Value.SLPathFP.splitV_m549B {c : Value} {R : PathElems} {R' : BC.PathElems}
    (h : c.SLPathFP R R') : ∀ {R₁ R₂ : PathElems}, R = R₁ ++ R₂ →
      ∃ R₁' R₂', R' = R₁' ++ R₂' ∧ c.SLPathFP R₁ R₁' ∧ ∀ N, Read c R₁ N → N.SLPathFP R₂ R₂' := by
  induction h with
  | nil =>
      intro R₁ R₂ hR
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hR.symm
      exact Value.SLPathFP.splitV_nil_m549B .nil
  | @box v P P' h' ih =>
      intro R₁ R₂ hR
      rcases R₁ with _ | ⟨x, R₁⟩
      · rw [List.nil_append] at hR
        subst hR
        exact Value.SLPathFP.splitV_nil_m549B (.box h')
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨R₁', R₂', rfl, hs, hrest⟩ := ih hR
      refine ⟨.deref :: R₁', R₂', rfl, .box hs, fun N hN => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hN
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest N hcr
  | @mutBorrow ℓ α₀ α τ_p_0 τ_p v P P' h' ih =>
      intro R₁ R₂ hR
      rcases R₁ with _ | ⟨x, R₁⟩
      · rw [List.nil_append] at hR
        subst hR
        exact Value.SLPathFP.splitV_nil_m549B (.mutBorrow h')
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨R₁', R₂', rfl, hs, hrest⟩ := ih hR
      refine ⟨.deref :: R₁', R₂', rfl, .mutBorrow hs, fun N hN => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hN
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest N hcr
  | @tuple vs i v P P' hget h' ih =>
      intro R₁ R₂ hR
      rcases R₁ with _ | ⟨x, R₁⟩
      · rw [List.nil_append] at hR
        subst hR
        exact Value.SLPathFP.splitV_nil_m549B (.tuple hget h')
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨R₁', R₂', rfl, hs, hrest⟩ := ih hR
      refine ⟨.field i :: R₁', R₂', rfl, .tuple hget hs, fun N hN => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hN
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact hrest N hcr
  | @adt T n hdr τs vs ηs ζ φ i v P P' hget h' ih =>
      intro R₁ R₂ hR
      rcases R₁ with _ | ⟨x, R₁⟩
      · rw [List.nil_append] at hR
        subst hR
        exact Value.SLPathFP.splitV_nil_m549B (.adt hget h')
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨R₁', R₂', rfl, hs, hrest⟩ := ih hR
      refine ⟨.field i :: R₁', R₂', rfl, .adt hget hs, fun N hN => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hN
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact hrest N hcr
  | @fakeMutLoan α v P P' h' ih =>
      intro R₁ R₂ hR
      rcases R₁ with _ | ⟨x, R₁⟩
      · rw [List.nil_append] at hR
        subst hR
        exact Value.SLPathFP.splitV_nil_m549B (.fakeMutLoan h')
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨R₁', R₂', rfl, hs, hrest⟩ := ih hR
      refine ⟨.loan :: R₁', R₂', rfl, .fakeMutLoan hs, fun N hN => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hN
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest N hcr
  | @shrLoanVis ℓ α v P P' h' ih =>
      intro R₁ R₂ hR
      rcases R₁ with _ | ⟨x, R₁⟩
      · rw [List.nil_append] at hR
        subst hR
        exact Value.SLPathFP.splitV_nil_m549B (.shrLoanVis h')
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨R₁', R₂', rfl, hs, hrest⟩ := ih hR
      refine ⟨.loan :: R₁', R₂', rfl, .shrLoanVis hs, fun N hN => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hN
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest N hcr
  | @shrLoanHid ℓ α v P P' h' ih =>
      intro R₁ R₂ hR
      rcases R₁ with _ | ⟨x, R₁⟩
      · rw [List.nil_append] at hR
        subst hR
        exact Value.SLPathFP.splitV_nil_m549B (.shrLoanHid h')
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨R₁', R₂', rfl, hs, hrest⟩ := ih hR
      refine ⟨R₁', R₂', rfl, .shrLoanHid hs, fun N hN => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hN
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest N hcr
  | @iteT sy v τ_i_0 τ P P' h' ih =>
      intro R₁ R₂ hR
      rcases R₁ with _ | ⟨x, R₁⟩
      · rw [List.nil_append] at hR
        subst hR
        exact Value.SLPathFP.splitV_nil_m549B (.iteT h')
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨R₁', R₂', rfl, hs, hrest⟩ := ih hR
      refine ⟨.field 0 :: R₁', R₂', rfl, .iteT hs, fun N hN => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hN
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest N hcr
  | @iteF sy v τ_i_0 τ P P' h' ih =>
      intro R₁ R₂ hR
      rcases R₁ with _ | ⟨x, R₁⟩
      · rw [List.nil_append] at hR
        subst hR
        exact Value.SLPathFP.splitV_nil_m549B (.iteF h')
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨R₁', R₂', rfl, hs, hrest⟩ := ih hR
      refine ⟨.field 1 :: R₁', R₂', rfl, .iteF hs, fun N hN => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hN
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hrest N hcr
  | @variants T n τs vs V i v P P' hnV hget h' ih =>
      intro R₁ R₂ hR
      rcases R₁ with _ | ⟨x, R₁⟩
      · rw [List.nil_append] at hR
        subst hR
        exact Value.SLPathFP.splitV_nil_m549B (.variants hnV hget h')
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, hR⟩ := hR
      obtain ⟨R₁', R₂', rfl, hs, hrest⟩ := ih hR
      refine ⟨.field n :: .field i :: R₁', R₂', rfl, .variants hnV hget hs, fun N hN => ?_⟩
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hN
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact hrest N hcr

/-! ### CROSS-FREE-1: a crossing above the first absorber keeps its content typed -/

/-- **CROSS-FREE-1 at one crossing** (round m549B): a fold field `v` typed against a dead-good `F`
    with the certificate `hcdc` down to its node `N` at `R₁` (a path through loans), `N` replaced by
    any `N'` typed against the certificate's end: at a mutable borrow `Y = MB(ℓ, α₀, a, τ_p_0, τ_p, w)`
    crossed strictly above `N` (`R₁ = P₁ ++ deref :: S`) whose view is dead, or whose initial lifetime
    is hidden and unprotected with the field's index good and `F` `HUC` for it, the new content `w'`
    passes `τ_p` at `∅`. The certificate passes `Y` by the congruence (`BC.CDC_m521B.crossMB_m549B`)
    against `&β mut (τ'_p | τ_c)`; it rebuilds `w' ≤ τ_c` (`BC.CDC_m521B.rebuild_m549B`) at the
    filtered index, which is `∅` (dead view, or SHIELD); `β` dead (a live `β ≤ a ≤ α₀` is hidden and
    unshielded, `BC.LftLe.live_unshielded_m544`, but `F`'s hidden lifetimes are shielded) gives
    `τ_c ≤ τ'_p` (DEAD-GOOD along the certificate's image), and `τ'_p ≤ τ_p`. -/
theorem Env.crossAbove_m549B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω) {v : Value} {Α : BC.LftSet} {F : BC.Ty}
    (hgF : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) F)
    {R₁ : PathElems} {R₁' : BC.PathElems} (hs₁ : v.SLPathFP R₁ R₁') {N : Value}
    (hrN : Read v R₁ N) {t : BC.Ty} {Α' : BC.LftSet}
    (hcdc : BC.CDC_m521B D Δ.toBC (Env.hctx Γ Ω) Α v.toBC F R₁' N.toBC t Α')
    {N' v' : Value} (hN' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N'.toBC t)
    (hwN : Write v R₁ N' v') {P₁ S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {a : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w w' : Value} (hR : R₁ = P₁ ++ .deref :: S)
    (hr : Read v P₁ (.mutBorrow ℓ α₀ a τ_p_0 τ_p w))
    (hr' : Read v' P₁ (.mutBorrow ℓ α₀ a τ_p_0 τ_p w'))
    (hsel : BC.LftDead (Env.hctx Γ Ω) a ∨
      (α₀ ∈ Ω.hidden ∧ α₀ ∉ Env.prot Γ Ω ∧ BC.LftLe (Env.hctx Γ Ω) a (some α₀) ∧
        BC.LftSet.Good_m536C (Env.hctx Γ Ω) Ω α₀ Α ∧ BC.Ty.HUC_m544 (Env.hctx Γ Ω) Ω α₀ F)) :
    HasType D Δ (Env.hctx Γ Ω) ∅ w' τ_p := by
  set Γh := Env.hctx Γ Ω
  obtain ⟨A, B, hR', hsA, hrest⟩ := hs₁.splitV_m549B hR
  have hZs := hrest _ hr
  cases hZs with
  | @mutBorrow _ _ _ _ _ _ _ B' hwS =>
      have hLA := hsA.read_toBC hr
      simp only [Value.toBC] at hLA
      obtain ⟨ΑZ, β, τ'_p, τc, PG, hg, hgd, hge, hp, hc⟩ :=
        BC.CDC_m521B.crossMB_m549B (ok := fun g => ¬ BC.LftDead Γh g) hhw.not_live hup rfl hcdc
          hR' hLA
      /- the new content of `Y` is its old one with `N` replaced by `N'` -/
      rw [hR] at hwN hrN
      obtain ⟨Z₀, Z₀', hrZ, hwZ, hwv⟩ := Write.split hwN
      cases Read.det hrZ hr
      cases Read.det (Write.readback hwv) hr'
      obtain ⟨Z₁, hrZ₁, hrNZ⟩ := Read.split hrN
      cases Read.det hrZ₁ hr
      have hrep := (Value.SLPathFP.mutBorrow (ℓ := ℓ) (α₀ := α₀) (α := a) (τ_p_0 := τ_p_0)
        (τ_p := τ_p) hwS).write_toBC hrNZ hwZ
      simp only [Value.toBC] at hrep
      cases hrep with
      | mutBorrow hrep' =>
          have hw'c := BC.CDC_m521B.rebuild_m549B hc hrep' hN'
          have hgt := hgF.along hg
          by_cases hd : BC.LftDead Γh β
          · have hCP : BC.Subtype D Δ.toBC Γh ∅ τc τ'_p := hgt.apply (P := []) (b := β)
              (by rw [← BC.LftVar.monadLift_eq_ofOpt]; exact .nil) hd
            have hflt : BC.LftSet.filterLe Γh a ΑZ = ∅ := by
              rcases hsel with hda | ⟨hαh, hαp, hle, hgo, hhuc⟩
              · exact BC.LftSet.filterLe_dead_m540 hda ΑZ
              · exact BC.LftSet.filterLe_shield_m536C hhw.not_live hhw.2.1 hup hαh hαp hle
                  (hgd hhuc hgo).1
            rw [hflt] at hw'c
            exact BC.Subtype.trans (BC.Subtype.trans hw'c.toSubtype hCP) hp.toSubtype
          · exfalso
            rcases hsel with hda | ⟨hαh, hαp, hle, hgo, hhuc⟩
            · exact hd (BC.LftLe.dead_of_le_dead_m540 hge hda)
            · obtain ⟨-, hut⟩ := hgd hhuc hgo
              exact BC.LftLe.live_unshielded_m544 hhw.not_live hhw.2.1 hαh hαp (.trans hge hle) hd
                fun y hy hh => (hut y (by
                  simp only [BC.Ty.lifetimes]
                  exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (BC.LftVar.mem_freeLifetimes_coe_m544 hy)))).1 hh

end BorrowCheck.LLBCA

end
