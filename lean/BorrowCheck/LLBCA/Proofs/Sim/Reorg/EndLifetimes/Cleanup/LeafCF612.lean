module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.CrossFree549
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.LowGood559
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.GVisDG491
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HeaderForms
public import BorrowCheck.LLBCA.Proofs.ReadWriteSelf
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapViaMB362

/-!
# CROSS-FREE on the realization's own typing (round m612A)

`reports/bc3-wA-m612.md`; LS-COMP / LS-5 / LS-U of `reports/bc3-wI-m535.md` for row
`Env.ProgressOpen.leafSharedCur_m135D`.

A walk leaf realized at a site in the field `k` of a fold `K` rewrites the field `vs[k]` into `f'`; the
crossing fact owed at a selected mutable borrow `Y` crossed above the site concerns `Y`'s new content
`w'`. If the new field's typing against `K`'s field type `F` passes `Y` by a congruent descent
certificate (`BC.CDC_m521B`, through structural heads and shared / fake loans) down to `Y`'s content,
CROSS-FREE-1 (`Env.crossAbove_m549B`, its node `N = N' = w'`) types `w'` at `Y`'s promise at `∅`:
`F` is dead-good (G_vis at the fold), and the content's filtered index is empty (a dead view, or the
walk gate's FKS arm with the index good and `F` `HUC` for `Y`'s initial lifetime). No leaf typing and
no index of the old field is read.

* `Value.crossAtCDC_m612A`: the crossing fact at one crossing passed by a certificate;
* `Env.LSCrossRes_m612A`: what is left at a crossing (no such certificate, or a live view with the index
  not good / `F` not `HUC`);
* `Env.lsCross_m612A`: the dichotomy at a crossing of a fold field on a binding's folded spine.

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **CROSS-FREE at a crossing passed by the certificate** (round m612A): in a value `f` whose typing
    against a dead-good `F` (at the index `Α`) passes the mutable borrow `Y = MB(ℓ, α₀, a, τ_p_0, τ_p, w)`
    read at `P₁` by a congruent descent certificate down to `Y`'s content (`hcdc`, the content typed
    against the certificate's end, `hw`), the content passes its promise at `∅` — `Y`'s view dead, or
    its initial lifetime hidden unprotected with the index good and `F` `HUC` for it. `Env.crossAbove_m549B`
    with the node `w` rewritten by itself. -/
theorem Value.crossAtCDC_m612A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) {f : Value} {Α : BC.LftSet} {F : BC.Ty}
    (hgF : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) F)
    {P₁ : PathElems} {R' : BC.PathElems} (hs : f.SLPathFP (P₁ ++ [.deref]) R')
    {ℓ : LoanId} {α₀ : Lifetime} {a : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read f P₁ (.mutBorrow ℓ α₀ a τ_p_0 τ_p w)) {t : BC.Ty} {Α' : BC.LftSet}
    (hcdc : BC.CDC_m521B D Δ.toBC (Env.hctx Γ Ω) Α f.toBC F R' w.toBC t Α')
    (hw : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w.toBC t)
    (hsel : BC.LftDead (Env.hctx Γ Ω) a ∨
      (α₀ ∈ Ω.hidden ∧ α₀ ∉ Env.prot Γ Ω ∧ BC.LftLe (Env.hctx Γ Ω) a (some α₀) ∧
        BC.LftSet.Good_m536C Ω α₀ Α ∧ BC.Ty.HUC_m544 Ω α₀ F)) :
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p := by
  have hrw : Read f (P₁ ++ [.deref]) w :=
    hr.append (Read.cons_iff.mpr ⟨w, by simp [Value.childAt], .base rfl rfl⟩)
  exact Env.crossAbove_m549B hhw hgF hs hrw hcdc hw hrw.write_self rfl hr hr hsel

/-- **At a mutable borrow crossed by its path, a certificate passes by target peels and the congruence;
    the index stays good under SLHUC** (round m612A; `BC.CDC_m521B.crossMB_m549B` with its index clause
    stated with `BC.Ty.SLHUC_m559B` instead of `BC.Ty.HUC_m544`, as `BC.CDC_m521B.goodS_m559B`: only a
    target shared loan's region is inserted, a transparent layer of the target). -/
theorem BC.CDC_m521B.crossMBS_m612A {Δ : BC.TyVarCtx} {ok : Option Lifetime → Prop}
    {Γ₀ : BC.LftCtx} {Ω : Env} (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ₀.live)
    (hhw : Ω.hidden.toFinset ∩ Γ₀.lifetimes = ∅) {α₀ : Lifetime} {Γ : BC.LftCtx}
    (hΓ : Γ = Env.hctx Γ₀ Ω) {Α Α' : BC.LftSet} {σ τ N t : BC.Ty} {P : BC.PathElems}
    (h : BC.CDC_m521B D Δ Γ Α σ τ P N t Α') :
    ∀ {P₁ P₂ : BC.PathElems} {a : Option Lifetime} {τ_p σZ : BC.Ty},
      P = P₁ ++ .deref :: P₂ → BC.Ty.LoanAtFP σ P₁ (.mutBorrow (a : Option BC.LftVar) τ_p σZ) →
      ∃ (ΑZ : BC.LftSet) (β : Option Lifetime) (τ'_p τc : BC.Ty) (PG : BC.PathElems),
        BC.Ty.GPath_m256A D ok τ PG (.mutBorrow (β : Option BC.LftVar) τ'_p τc) ∧
        (BC.Ty.SLHUC_m559B D ok Ω α₀ τ → BC.LftSet.Good_m536C Ω α₀ Α →
          BC.LftSet.Good_m536C Ω α₀ ΑZ) ∧
        BC.LftGe Γ a β ∧ BC.SubtypeTF D Δ Γ ∅ τ'_p τ_p ∧
        BC.CDC_m521B D Δ Γ (BC.LftSet.filterLe Γ a ΑZ) σZ τc P₂ N t Α' := by
  induction h with
  | nil =>
      intro P₁ P₂ a τ_p σZ hP _
      exact absurd hP.symm (by simp)
  | mlr _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      obtain ⟨ΑZ, β, τ'_p, τc, PG, hg, hgd, hge, hp, hc⟩ := ih hP hL
      exact ⟨ΑZ, β, τ'_p, τc, PG, .mutLoan hg, fun hs hgo => hgd (hs.along (.mutLoan .nil)) hgo,
        hge, hp, hc⟩
  | slr _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      obtain ⟨ΑZ, β, τ'_p, τc, PG, hg, hgd, hge, hp, hc⟩ := ih hP hL
      exact ⟨ΑZ, β, τ'_p, τc, PG, .shrLoan hg, fun hs hgo => hgd (hs.along (.shrLoan .nil))
        (hgo.insert_m544 fun x hx hh => hs.head_m559B x hx hh), hge, hp, hc⟩
  | resLoanR _ _ _ _ _ _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      obtain ⟨ΑZ, β, τ'_p, τc, PG, hg, hgd, hge, hp, hc⟩ := ih hP hL
      exact ⟨ΑZ, β, τ'_p, τc, PG, .resLoan hg, fun hs hgo => hgd (hs.along (.resLoan .nil)) hgo,
        hge, hp, hc⟩
  | resBorrowR _ _ ih =>
      intro P₁ P₂ a τ_p σZ hP hL
      obtain ⟨ΑZ, β, τ'_p, τc, PG, hg, hgd, hge, hp, hc⟩ := ih hP hL
      exact ⟨ΑZ, β, τ'_p, τc, PG, .resBorrow hg, fun hs hgo => hgd (hs.along (.resBorrow .nil)) hgo,
        hge, hp, hc⟩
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
              exact ⟨ΑZ, β, τ'_p, τc, _, .box hg, fun hs hgo => hgd (hs.along (.box .nil)) hgo,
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
          exact ⟨Α, β, τ'_p, τ, [], .nil, fun _ hgo => hgo, hge, hp, hc⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hL with
          | mutBorrow hL =>
              obtain ⟨ΑZ, β', τ''_p, τc, PG, hg, hgd, hge', hp', hc'⟩ := ih hP hL
              exact ⟨ΑZ, β', τ''_p, τc, _, .mutBorrow hg, fun hs hgo => hgd (hs.along (.mutBorrow .nil))
                (by subst hΓ; exact BC.LftSet.filterLe_good_m536C hnl hhw _ hgo), hge', hp', hc'⟩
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
              exact ⟨ΑZ, β, τ'_p, τc, _, .tuple hτ hg,
                fun hs hgo => hgd (hs.along (.tuple hτ .nil)) hgo, hge, hp, hc⟩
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
              exact ⟨ΑZ, β, τ'_p, τc, _, .cons hτ hg,
                fun hs hgo => hgd (hs.along (.cons hτ .nil)) hgo, hge, hp, hc⟩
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
              exact ⟨ΑZ, β, τ'_p, τc, _, .variants hlk hτ hg,
                fun hs hgo => hgd (hs.along (.variants hlk hτ .nil)) hgo, hge, hp, hc⟩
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
              exact ⟨ΑZ, β, τ'_p, τc, _, .adt (γs := []) hT (by rw [hex]; rfl) (by simp) hτ' hg,
                fun hs hgo => hgd (hs.along (.adt (γs := []) hT (by rw [hex]; rfl) (by simp) hτ' .nil))
                  hgo, hge, hp, hc⟩
  | variants _ _ hl hk hst _ _ ih =>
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
                  rcases hst with ⟨τs', V', υs', rfl, hl₁, hk₁⟩ | ⟨T_d, αs', τs', rfl, hT, hex, hF⟩ |
                    ⟨τs', υs', rfl, hk₁⟩
                  · exact ⟨ΑZ, β, τ'_p, τc, _, .variants hl₁ hk₁ hg,
                      fun hs hgo => hgd (hs.along (.variants hl₁ hk₁ .nil)) hgo, hge, hp, hc⟩
                  · rw [← BC.TypeDecl.fieldTypes_of_ctorExists_nil hex _ _ []] at hF
                    exact ⟨ΑZ, β, τ'_p, τc, _, .adt (γs := []) hT (by rw [hex]; rfl) (by simp) hF hg,
                      fun hs hgo => hgd (hs.along (.adt (γs := []) hT (by rw [hex]; rfl) (by simp) hF
                        .nil)) hgo, hge, hp, hc⟩
                  · exact ⟨ΑZ, β, τ'_p, τc, _, .cons hk₁ hg,
                      fun hs hgo => hgd (hs.along (.cons hk₁ .nil)) hgo, hge, hp, hc⟩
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
              exact ⟨ΑZ, β, τ'_p, τc, PG, .ite0 hg, fun hs hgo => hgd (hs.along (.ite0 .nil)) hgo,
                hge, hp, hc⟩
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
              exact ⟨ΑZ, β, τ'_p, τc, PG, .ite1 hg, fun hs hgo => hgd (hs.along (.ite1 .nil)) hgo,
                hge, hp, hc⟩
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
              exact ⟨ΑZ, β, τ'_p, τc, PG, .mutLoan hg, fun hs hgo => hgd (hs.along (.mutLoan .nil)) hgo,
                hge, hp, hc⟩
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
              exact ⟨ΑZ, β, τ'_p, τc, PG, .shrLoan hg, fun hs hgo => hgd (hs.along (.shrLoan .nil))
                (hgo.insert_m544 fun x hx hh => hs.head_m559B x hx hh), hge, hp, hc⟩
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

/-- **CROSS-FREE at a crossing passed by the certificate, LOW-GOOD form** (round m612A): as
    `Value.crossAtCDC_m612A`, at a crossing with a hidden unprotected initial lifetime `α₀` and any view
    below it, with `F` low-good for `α₀` (`BC.Ty.LowGood_m559B`, the transparent paths' existentials live and
    shielded) in place of DEAD-GOOD and `HUC`, and the index good under SLHUC (`BC.CDC_m521B.crossMBS_m612A`):
    the certificate's node `&β mut (τ'_p | τc)` at the crossing has `β ≤ view ≤ α₀`, hence `τc ≤ τ'_p`. -/
theorem Value.crossAtCDCL_m612A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) {f : Value} {Α : BC.LftSet} {F : BC.Ty} {α₀ : Lifetime}
    (hαh : α₀ ∈ Ω.hidden) (hαp : α₀ ∉ Env.prot Γ Ω)
    (hLG : BC.Ty.LowGood_m559B D Δ.toBC (Env.hctx Γ Ω) (BC.OkS_m559B (Env.hctx Γ Ω) Ω α₀) α₀ F)
    (hSL : BC.Ty.SLHUC_m559B D (BC.OkS_m559B (Env.hctx Γ Ω) Ω α₀) Ω α₀ F)
    (hgo : BC.LftSet.Good_m536C Ω α₀ Α)
    {P₁ : PathElems} {R' : BC.PathElems} (hs : f.SLPathFP (P₁ ++ [.deref]) R')
    {ℓ : LoanId} {a : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read f P₁ (.mutBorrow ℓ α₀ a τ_p_0 τ_p w)) (hle : BC.LftLe (Env.hctx Γ Ω) a (some α₀))
    {t : BC.Ty} {Α' : BC.LftSet}
    (hcdc : BC.CDC_m521B D Δ.toBC (Env.hctx Γ Ω) Α f.toBC F R' w.toBC t Α')
    (hw : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w.toBC t) :
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p := by
  set Γh := Env.hctx Γ Ω
  obtain ⟨A, B, hR', hsA, hrest⟩ := hs.splitV_m549B (R₁ := P₁) (R₂ := [.deref]) rfl
  have hZs := hrest _ hr
  cases hZs with
  | @mutBorrow _ _ _ _ _ _ _ B' hwS =>
      have hB' : B' = [] := by
        cases hwS
        rfl
      subst hB'
      have hLA := hsA.read_toBC hr
      simp only [Value.toBC] at hLA
      obtain ⟨ΑZ, β, τ'_p, τc, PG, hg, hgd, hge, hp, hc⟩ :=
        BC.CDC_m521B.crossMBS_m612A (ok := BC.OkS_m559B Γh Ω α₀) (α₀ := α₀) hhw.not_live hhw.2.1 rfl
          hcdc hR' hLA
      have hw'c := BC.CDC_m521B.rebuild_m549B hc .nil hw
      have hflt : BC.LftSet.filterLe Γh a ΑZ = ∅ :=
        BC.LftSet.filterLe_shield_m536C hhw.not_live hhw.2.1 hαh hαp hle (hgd hSL hgo)
      rw [hflt] at hw'c
      have hCP : BC.Subtype D Δ.toBC Γh ∅ τc τ'_p :=
        hLG PG β τ'_p τc (by rw [← BC.LftVar.monadLift_eq_ofOpt]; exact hg) (.trans hge hle)
      exact BC.Subtype.trans (BC.Subtype.trans hw'c.toSubtype hCP) hp.toSubtype

/-- **Below a `⊥` judgement, a mutable borrow reached through loans is forgettable** (round m612A; the proof of
    `BC.Ty.LoanAtFP.botForg_m581B` with a mutable-borrow node): a trans-free `σ ≤ ⊥ A` is Subtype-Bot at `σ` (the
    node is forgettable, `BC.Ty.LoanAtFP.forgettable_m362B`) or a loan's left rule peeling the head loan. -/
theorem BC.Ty.LoanAtFP.botForgMB_m612A {Δ : TyVarCtx} (hD : D.WellFormed) {β : Option BC.LftVar}
    {p c : BC.Ty} : ∀ {σ : BC.Ty} {P : BC.PathElems} {m : BC.Ty}, BC.Ty.LoanAtFP σ P m →
      m = .mutBorrow β p c →
      σ.WellFormed D Δ.toBC → ∀ {Γ : BC.LftCtx} {Α : BC.LftSet} {A : BC.Ty},
      BC.SubtypeTF D Δ.toBC Γ Α σ (.bot A) →
      ∃ (Α'' : BC.LftSet) (ins : Bool), BC.Forgettable D Δ.toBC Γ Α'' ins (.mutBorrow β p c) := by
  intro σ P m h
  induction h with
  | nil =>
      intro hm hw Γ Α A hsub
      subst hm
      cases hsub with
      | bot h0 _ hfg _ _ =>
          subst h0
          exact ⟨_, _, hfg⟩
      | _ => simp only [reduceCtorEq] at *
  | box h' _ =>
      intro hm hw Γ Α A hsub
      subst hm
      cases hsub with
      | bot h0 _ hfg _ _ =>
          subst h0
          exact BC.Ty.LoanAtFP.forgettable_m362B hD (.box h') hw hfg
      | _ => simp only [reduceCtorEq] at *
  | tuple hg h' _ =>
      intro hm hw Γ Α A hsub
      subst hm
      cases hsub with
      | bot h0 _ hfg _ _ =>
          subst h0
          exact BC.Ty.LoanAtFP.forgettable_m362B hD (.tuple hg h') hw hfg
      | _ => simp only [reduceCtorEq] at *
  | cons hg h' _ =>
      intro hm hw Γ Α A hsub
      subst hm
      cases hsub with
      | bot h0 _ hfg _ _ =>
          subst h0
          exact BC.Ty.LoanAtFP.forgettable_m362B hD (.cons hg h') hw hfg
      | _ => simp only [reduceCtorEq] at *
  | mutBorrow h' _ =>
      intro hm hw Γ Α A hsub
      subst hm
      cases hsub with
      | bot h0 _ hfg _ _ =>
          subst h0
          exact BC.Ty.LoanAtFP.forgettable_m362B hD (.mutBorrow h') hw hfg
      | _ => simp only [reduceCtorEq] at *
  | mutLoan h' ih =>
      intro hm hw Γ Α A hsub
      subst hm
      have hwτ := (BC.Ty.WellFormed.mutLoan_iff.mp hw).1
      cases hsub with
      | bot h0 _ hfg _ _ =>
          subst h0
          exact BC.Ty.LoanAtFP.forgettable_m362B hD (.mutLoan h') hw hfg
      | mutLoanDeadLeft h0 h1 _ hτ =>
          simp only [BC.Ty.mutLoan.injEq] at h0
          obtain ⟨-, rfl⟩ := h0
          subst h1
          exact ih rfl hwτ hτ
      | _ => simp only [reduceCtorEq] at *
  | shrLoan h' ih =>
      intro hm hw Γ Α A hsub
      subst hm
      have hwτ := (BC.Ty.WellFormed.shrLoan_iff.mp hw).1
      cases hsub with
      | bot h0 _ hfg _ _ =>
          subst h0
          exact BC.Ty.LoanAtFP.forgettable_m362B hD (.shrLoan h') hw hfg
      | shrLoanSubsumed h0 h1 _ _ hτ =>
          simp only [BC.Ty.shrLoan.injEq] at h0
          obtain ⟨-, rfl⟩ := h0
          subst h1
          exact ih rfl hwτ hτ
      | shrLoanDeadLeft h0 h1 _ hτ =>
          simp only [BC.Ty.shrLoan.injEq] at h0
          obtain ⟨-, rfl⟩ := h0
          subst h1
          exact ih rfl hwτ hτ
      | _ => simp only [reduceCtorEq] at *
  | ite0 h' _ =>
      intro hm hw Γ Α A hsub
      subst hm
      cases hsub with
      | bot h0 _ hfg _ _ =>
          subst h0
          exact BC.Ty.LoanAtFP.forgettable_m362B hD (.ite0 h') hw hfg
      | _ => simp only [reduceCtorEq] at *
  | ite1 h' _ =>
      intro hm hw Γ Α A hsub
      subst hm
      cases hsub with
      | bot h0 _ hfg _ _ =>
          subst h0
          exact BC.Ty.LoanAtFP.forgettable_m362B hD (.ite1 h') hw hfg
      | _ => simp only [reduceCtorEq] at *
  | variants hl hg h' _ =>
      intro hm hw Γ Α A hsub
      subst hm
      cases hsub with
      | bot h0 _ hfg _ _ =>
          subst h0
          exact BC.Ty.LoanAtFP.forgettable_m362B hD (.variants hl hg h') hw hfg
      | _ => simp only [reduceCtorEq] at *

/-- **A dead-viewed crossing passed by no certificate is forgotten** (round m612A; VIS-DEAD on the new field's own
    typing): in a value `f` typed trans-free against `F`, at a mutable borrow `Y` with a DEAD view read at `P₁`
    along a path through structural heads and shared / fake loans, if no congruent descent certificate reaches
    `Y`'s content with the content typed against its end, the loan-aware descent (`BC.SubtypeTF.coreDesc_m509B`)
    stops at a judged node at or above `Y` — Subtype-Bot, Subtype-MutableLoan-RightForget or a Dead-Right rule,
    each with the judged node forgettable —, forgettability descends to `Y` (`BC.Ty.LoanAtFP.forgettable_m362B`,
    `BC.Ty.LoanAtFP.botForgMB_m612A`), and Forgettable-MutableBorrow types `Y`'s content at its promise in the
    context with `Y`'s view killed, which is the context itself. -/
theorem Value.crossDeadForg_m612A {Δ : TyVarCtx} {Γh : BC.LftCtx} (hD : D.WellFormed) {f : Value}
    {Α : BC.LftSet} {F : BC.Ty} (hsub : BC.SubtypeTF D Δ.toBC Γh Α f.toBC F)
    (hwf : f.toBC.WellFormed D Δ.toBC)
    {P₁ : PathElems} {R' : BC.PathElems} (hs : f.SLPathFP (P₁ ++ [.deref]) R')
    {ℓ : LoanId} {α₀ : Lifetime} {a : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read f P₁ (.mutBorrow ℓ α₀ a τ_p_0 τ_p w)) (hdead : BC.LftDead Γh a)
    (hnc : ¬ ∃ (t : BC.Ty) (Α' : BC.LftSet), BC.CDC_m521B D Δ.toBC Γh Α f.toBC F R' w.toBC t Α' ∧
      BC.SubtypeTF D Δ.toBC Γh Α' w.toBC t) :
    HasType D Δ Γh ∅ w τ_p := by
  have hrw : Read f (P₁ ++ [.deref]) w :=
    hr.append (Read.cons_iff.mpr ⟨w, by simp [Value.childAt], .base rfl rfl⟩)
  have hL := hs.read_toBC hrw
  obtain ⟨A, B, hR', hsA, hrest⟩ := hs.splitV_m549B (R₁ := P₁) (R₂ := [.deref]) rfl
  have hZs := hrest _ hr
  cases hZs with
  | @mutBorrow _ _ _ _ _ _ _ B' hwS =>
      have hB' : B' = [] := by
        cases hwS
        rfl
      subst hB'
      have hLY := hsA.read_toBC hr
      simp only [Value.toBC] at hLY
      rcases BC.SubtypeTF.coreDesc_m509B hD (f.toBC.size + 1) (F.size + 1) (Nat.lt_succ_self _)
          (Nat.lt_succ_self _) hL hwf hsub with
        ⟨t, Α', -, hu, -, -, -, hcdc, -⟩ |
        ⟨P₁s, P₂s, u₁, t, Α'', -, hPs, hP₂s, hlt, hj, -, -, -, -, -, -⟩
      · exact absurd ⟨t, Α', hcdc, hu⟩ hnc
      · /- the judged node lies at or above `Y`'s node -/
        obtain ⟨S, rfl⟩ : ∃ S, A = P₁s ++ S := by
          rw [hR'] at hPs
          rcases List.append_eq_append_iff.mp hPs with ⟨c', hc₁, hc₂⟩ | ⟨c', hc₁, -⟩
          · cases c' with
            | nil => exact ⟨[], by simpa using hc₁.symm⟩
            | cons e c'' =>
                simp only [List.cons_append, List.cons.injEq] at hc₂
                obtain ⟨-, hc₂⟩ := hc₂
                exact absurd (List.append_eq_nil_iff.mp hc₂.symm).2 hP₂s
          · exact ⟨c', hc₁⟩
        have hyS := BC.Ty.LoanAtFP.split_m509B hlt hLY
        have hu₁w : u₁.WellFormed D Δ.toBC := BC.Ty.LoanAtFP.wellFormed hlt hwf
        have hYw := BC.Ty.LoanAtFP.wellFormed hLY hwf
        have hfY : ∃ (Α₂ : BC.LftSet) (ins : Bool),
            BC.Forgettable D Δ.toBC Γh Α₂ ins (.mutBorrow a τ_p w.toBC) := by
          rcases hj with ⟨A₀, rfl, hb⟩ | ⟨ρ, τ', rfl, -, -, hfg⟩ | ⟨-, hfg, -⟩
          · exact BC.Ty.LoanAtFP.botForgMB_m612A hD hyS rfl hu₁w hb
          · exact BC.Ty.LoanAtFP.forgettable_m362B hD hyS hu₁w hfg
          · exact BC.Ty.LoanAtFP.forgettable_m362B hD hyS hu₁w hfg
        obtain ⟨Α₂, ins, hfg⟩ := hfY
        have hsubY := (BC.Forgettable.mutBorrow_inv hD hYw hfg).1
        rw [BC.LftCtx.kill_eq_of_dead hdead] at hsubY
        exact hsubY

/-- Proof-only (round m612A): **the residue of CROSS-FREE at a crossing of the new field** `f'` (field type
    `F`, typed at the fold's index `Α`), at the mutable borrow read at `P₁` (initial lifetime `α₀`, view
    `α`, new content `w'`):
    * (CF-P) the path to the borrow's content is not one through structural heads, shared and fake loans
      (`Value.SLPathFP`: a reserved loan on the path), or
    * the view is LIVE and
      - (CF-A) no congruent descent certificate of `f'`'s typing against `F` passes the borrow down to its
        content with the content typed against its end (an absorbing judgement at or above the borrow), or
      - (CF-L) the index is not good for `α₀`, or `F` is not SLHUC or not low-good for it
        (`BC.Ty.SLHUC_m559B`, `BC.Ty.LowGood_m559B`; implied by `HUC` and DEAD-GOOD).
    (At a dead view both a certificate and an absorber give the crossing fact: `Value.crossAtCDC_m612A`,
    `Value.crossDeadForg_m612A`.) -/
def Env.LSCrossRes_m612A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Ω : Env) (Α : BC.LftSet)
    (F : BC.Ty) (f' : Value) (P₁ : PathElems) (α₀ : Lifetime) (α : Option Lifetime) (w' : Value) :
    Prop :=
  (¬ ∃ R' : BC.PathElems, f'.SLPathFP (P₁ ++ [.deref]) R') ∨
  (¬ BC.LftDead Γh α ∧
    ((¬ ∃ (R' : BC.PathElems) (t : BC.Ty) (Α' : BC.LftSet), f'.SLPathFP (P₁ ++ [.deref]) R' ∧
        BC.CDC_m521B D Δ.toBC Γh Α f'.toBC F R' w'.toBC t Α' ∧
        BC.SubtypeTF D Δ.toBC Γh Α' w'.toBC t) ∨
      ¬ (BC.LftSet.Good_m536C Ω α₀ Α ∧
        BC.Ty.SLHUC_m559B D (BC.OkS_m559B Γh Ω α₀) Ω α₀ F ∧
        BC.Ty.LowGood_m559B D Δ.toBC Γh (BC.OkS_m559B Γh Ω α₀) α₀ F)))

/-- **The crossing fact at a crossing of a rewritten fold field, or the CROSS-FREE residue** (round m612A):
    at a fold `K` (field `k`) on a binding's folded spine with G_vis at its position, the new field `f'` typed
    against `K`'s field type (`hsubF`, at the fold's index), a mutable borrow read at `P₁` of the old field
    `vs[k]` (content `w`) and of `f'` (content `w'`), whose initial lifetime is hidden and unprotected or whose
    view is `none`: the new content keeps every typing of the old one at the promise (`Value.CrossTransfer`, from
    the new content passing the promise at `∅`: `Value.crossAtCDC_m612A` / `Value.crossDeadForg_m612A` at a dead
    view, `Value.crossAtCDCL_m612A` at a live one), or the crossing is in `Env.LSCrossRes_m612A` for every
    declaration. -/
theorem Env.lsCross_m612A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwfL : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} (hb : Ω.bindings[i]? = some (.named x, root)) {Q : PathElems} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hgv : Env.TrigGVis_m471B D Δ (Env.hctx Γ Ω) root Q) {f' : Value}
    (hwff : f'.toBC.WellFormed D Δ.toBC)
    (hsubF : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    {P₁ : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w w' : Value} (hr : Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hr' : Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (hsel : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨ α = none) :
    Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τ_p ∨
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          Env.LSCrossRes_m612A D Δ (Env.hctx Γ Ω) Ω (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k] f' P₁ α₀ α w' := by
  classical
  by_cases hall : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        Env.LSCrossRes_m612A D Δ (Env.hctx Γ Ω) Ω (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] f' P₁ α₀ α w'
  · exact .inr hall
  left
  push Not at hall
  obtain ⟨T_d, hTd, hk', hnres⟩ := hall
  have hpath : ∃ R' : BC.PathElems, f'.SLPathFP (P₁ ++ [.deref]) R' := by
    by_contra h
    exact hnres (.inl h)
  have hlive : ¬ BC.LftDead (Env.hctx Γ Ω) α →
      (∃ (R' : BC.PathElems) (t : BC.Ty) (Α' : BC.LftSet), f'.SLPathFP (P₁ ++ [.deref]) R' ∧
        BC.CDC_m521B D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] R' w'.toBC t Α' ∧
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w'.toBC t) ∧
      (BC.LftSet.Good_m536C Ω α₀ (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
        BC.Ty.SLHUC_m559B D (BC.OkS_m559B (Env.hctx Γ Ω) Ω α₀) Ω α₀
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Ty.LowGood_m559B D Δ.toBC (Env.hctx Γ Ω) (BC.OkS_m559B (Env.hctx Γ Ω) Ω α₀) α₀
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) := fun hd =>
    ⟨by
      by_contra h
      exact hnres (.inr ⟨hd, .inl h⟩),
     by
      by_contra h
      exact hnres (.inr ⟨hd, .inr h⟩)⟩
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
  have hgF : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω)
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] :=
    Value.foldFieldDeadGoodG_m491A hD hQ hrK (hwfL.bindingsWf _ hmem) (hhw.2.2.2 _ _ hmem)
      (Env.hiddenLive_of_lookup_hctx hl _) hgv hTd (List.getElem?_eq_getElem hk')
  /- the view is below the initial lifetime (the old borrow, same header) -/
  have hEY : EnvRead Ω ⟨i, Q ++ .field k :: P₁⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    .base hl (hrK.append (Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hk], hr⟩))
  have hle : BC.LftLe (Env.hctx Γ Ω) α (some α₀) := hwfL.toWellFormed.view_le_init hEY
  have hty : HasType D Δ (Env.hctx Γ Ω) ∅ w' τ_p := by
    by_cases hd : BC.LftDead (Env.hctx Γ Ω) α
    · obtain ⟨R', hs⟩ := hpath
      by_cases hcert : ∃ (t : BC.Ty) (Α' : BC.LftSet),
          BC.CDC_m521B D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k] R' w'.toBC t Α' ∧
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w'.toBC t
      · obtain ⟨t, Α', hcdc, hw⟩ := hcert
        exact Value.crossAtCDC_m612A hhw hgF hs hr' hcdc hw (.inl hd)
      · exact Value.crossDeadForg_m612A hD (hsubF T_d hTd hk') hwff hs hr' hd hcert
    · obtain ⟨⟨R', t, Α', hs, hcdc, hw⟩, hgo, hSL, hLG⟩ := hlive hd
      rcases hsel with hα | rfl
      · obtain ⟨hαh, hαp⟩ := Finset.mem_sdiff.mp hα
        exact Value.crossAtCDCL_m612A hhw (List.mem_toFinset.mp hαh) hαp hLG hSL hgo hs hr' hle hcdc hw
      · exact absurd (.emptyDead rfl) hd
  exact fun G hG _ => BC.Subtype.mono hG hty

end BorrowCheck.LLBCA

end
