module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbXF431

/-!
# The ARB lockstep's index retargets to the LLBCα index, up to shared-loan regions (round m501B, AC-5)

`reports/bc3-wB-m501.md` (proof agent m501B), item (1) of the round: the AC-5 class of the row
`Env.ProgressOpen.arbCurStep_m323I` (`Env.ArbRLStuck_m458B`'s RightForget-head clause, narrowed by
m497B to "a lockstep index member live in `kill α_t` and below no member of the reservation's LLBCα
index there").

The extended lockstep `Value.LockX_m431B` of an activated reserved borrow's stored typing `τr`
tracks the BC rule's index. It differs from the LLBCα index `Value.alphaAt` only where
* a mutable borrow / reserved loan is crossed: the lockstep filters by the VIEW `α`, `alphaAt` by the
  initial lifetime `α₀ ≥ α` (well-formedness) — the retarget is kept
  (`Value.LockRet_m501B.filter`);
* a visible shared loan is crossed by the Subtype-SharedLoan congruence: the lockstep inserts the
  TARGET region `β`, `alphaAt` the source region `α ≤ β`;
* a target shared-loan layer is peeled (`BC.Ty.PeelR_m431B.shrLoan`): the lockstep inserts its
  region, `alphaAt` nothing;
* a source-side visible shared loan is dropped (`Value.JointR_m434B.shrSrc`): `alphaAt` inserts its
  region, the lockstep nothing (harmless).
So every member of the lockstep's index is dead, below a member of the LLBCα index, or below the
region of a shared-loan TYPE node on a transparent path of the stored typing
(`Value.LockX_m431B.ret_m501B`). The transfer to `kill α_t` is `BC.LftLe.kill_mono` /
`BC.LftDead.kill_mono`. Proof-only; no rule, invariant or simulation definition changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m501B): **the lockstep index `Α` retargets to `Ιa` up to shared-loan regions of
    `τr`**: every member is dead, below a member of `Ιa`, or below the region of a shared-loan type
    node on a transparent path (`BC.Ty.GPath_m256A`) of `τr`. -/
def Value.LockRet_m501B (D : BC.DeclCtx) (Γ : BC.LftCtx) (τr : BC.Ty) (Α Ιa : BC.LftSet) :
    Prop :=
  ∀ b ∈ Α, BC.LftDead Γ b ∨ (∃ γ ∈ Ιa, BC.LftLe Γ b γ) ∨
    ∃ (P' : BC.PathElems) (ρ : Option Lifetime) (τ' : BC.Ty),
      BC.Ty.GPath_m256A D (fun _ => True) τr P' (.shrLoan ρ τ') ∧ BC.LftLe Γ b ρ

/-- Proof-only (round m501B): **a node's view is below its initial lifetime** (mutable borrows and
    reserved loans with a current; value well-formedness). -/
def Value.ViewsLe_m501B (Γ : BC.LftCtx) (y : Value) : Prop :=
  (∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    y = .mutBorrow ℓ α₀ α τ_p_0 τ_p w → BC.LftLe Γ α (some α₀)) ∧
  (∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool)
      (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty),
    y = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs → BC.LftLe Γ α (some α₀))

/-- Every node read in a well-formed value has its view below its initial lifetime. -/
theorem Value.WellFormed.viewsLe_m501B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {ad : Bool} {c : Value} (hD : D.WellFormed) (hwf : c.WellFormed D Δ Γ Α ad) :
    ∀ X y, Read c X y → Value.ViewsLe_m501B Γ y := by
  intro X y hr
  have hy := hwf.read_at hr hD
  refine ⟨fun ℓ α₀ α τ_p_0 τ_p w he => ?_, fun ℓ α₀ α τ_p v_c vis β₀ β τ_f τs he => ?_⟩
  · subst he
    exact hy.1
  · subst he
    exact hy.1

namespace Value.LockRet_m501B

variable {Γ : BC.LftCtx} {τr : BC.Ty}

theorem refl {Ι : BC.LftSet} : Value.LockRet_m501B D Γ τr Ι Ι :=
  fun b hb => .inr (.inl ⟨b, hb, BC.LftLe.refl⟩)

theorem mono {Α Ιa Ιb : BC.LftSet} (h : Value.LockRet_m501B D Γ τr Α Ιa) (hs : Ιa ⊆ Ιb) :
    Value.LockRet_m501B D Γ τr Α Ιb := by
  intro b hb
  rcases h b hb with hd | ⟨γ, hγ, hle⟩ | hsl
  · exact .inl hd
  · exact .inr (.inl ⟨γ, hs hγ, hle⟩)
  · exact .inr (.inr hsl)

/-- A mutable borrow / reserved loan: the lockstep filters by the view, `alphaAt` by the initial
    lifetime above it. -/
theorem filter {Α Ιa : BC.LftSet} (h : Value.LockRet_m501B D Γ τr Α Ιa) {α : Option Lifetime}
    {α₀ : Lifetime} (hα : BC.LftLe Γ α (some α₀)) :
    Value.LockRet_m501B D Γ τr (BC.LftSet.filterLe Γ α Α) (BC.LftSet.filterLe Γ (some α₀) Ιa) := by
  intro b hb
  obtain ⟨hl, hle, x, hx, hbx⟩ := BC.LftSet.mem_filterLe.mp hb
  rcases h x hx with hd | ⟨γ, hγ, hxγ⟩ | ⟨P', ρ, τ', hp, hxρ⟩
  · exact (((hl.of_le hbx).not_dead hd)).elim
  · exact .inr (.inl ⟨b, BC.LftSet.mem_filterLe.mpr ⟨hl, .trans hle hα, γ, hγ, .trans hbx hxγ⟩,
      BC.LftLe.refl⟩)
  · exact .inr (.inr ⟨P', ρ, τ', hp, .trans hbx hxρ⟩)

/-- A shared-loan type node on a transparent path of `τr` may insert its region. -/
theorem insert_shr {Α Ιa : BC.LftSet} (h : Value.LockRet_m501B D Γ τr Α Ιa) {P₀ : BC.PathElems}
    {β : Option Lifetime} {τ : BC.Ty}
    (hp : BC.Ty.GPath_m256A D (fun _ => True) τr P₀ (.shrLoan β τ)) :
    Value.LockRet_m501B D Γ τr (insert β Α) Ιa := by
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact .inr (.inr ⟨P₀, b, τ, hp, BC.LftLe.refl⟩)
  · exact h b hb

end Value.LockRet_m501B

/-- **One lockstep segment keeps `Value.LockRet_m501B`** against the LLBCα index (round m501B). -/
theorem Value.DrCongrL_m301B.ret_m501B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ι Α' : BC.LftSet}
    {v : Value} {τ u : BC.Ty} {P : PathElems} (h : Value.DrCongrL_m301B D Δ Γ Ι v τ P Α' u) :
    ∀ {τr : BC.Ty} {P₀ : BC.PathElems} {Ιa : BC.LftSet},
      BC.Ty.GPath_m256A D (fun _ => True) τr P₀ τ → Value.LockRet_m501B D Γ τr Ι Ιa →
      (∀ X y, Read v X y → Value.ViewsLe_m501B Γ y) →
      Value.LockRet_m501B D Γ τr Α' (Value.alphaAt Γ Ιa v P) := by
  induction h with
  | nil =>
      intro τr P₀ Ιa _ hR _
      simpa only [Value.alphaAt] using hR
  | box _ ih =>
      intro τr P₀ Ιa hp hR hv
      simp only [Value.alphaAt]
      exact ih (hp.append (.box .nil)) hR fun X y hr => hv (.deref :: X) y
        (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | mutBorrow _ _ _ _ ih =>
      intro τr P₀ Ιa hp hR hv
      have hα := (hv [] _ (.base rfl rfl)).1 _ _ _ _ _ _ rfl
      simp only [Value.alphaAt]
      exact ih (hp.append (.mutBorrow .nil)) (hR.filter hα) fun X y hr => hv (.deref :: X) y
        (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | @tuple _ _ _ _ i _ _ _ _ hvi hτi _ _ _ ih =>
      intro τr P₀ Ιa hp hR hv
      simp only [Value.alphaAt, hvi]
      exact ih (hp.append (.tuple hτi .nil)) hR fun X y hr => hv (.field i :: X) y
        (Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hvi], hr⟩)
  | @cons _ _ _ _ _ _ _ _ _ _ _ _ i _ _ _ _ hvi hυi _ _ _ _ _ _ ih =>
      intro τr P₀ Ιa hp hR hv
      simp only [Value.alphaAt, hvi]
      exact ih (hp.append (.cons hυi .nil)) hR fun X y hr => hv (.field i :: X) y
        (Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hvi], hr⟩)
  | fakeMutLoan _ _ ih =>
      intro τr P₀ Ιa hp hR hv
      simp only [Value.alphaAt]
      exact ih (hp.append (.mutLoan .nil)) hR fun X y hr => hv (.loan :: X) y
        (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | shrLoanHidden _ ih =>
      intro τr P₀ Ιa hp hR hv
      simp only [Value.alphaAt, Bool.false_eq_true, if_false]
      exact ih hp hR fun X y hr => hv (.loan :: X) y (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | shrLoanVis _ _ ih =>
      intro τr P₀ Ιa hp hR hv
      simp only [Value.alphaAt, if_true]
      exact ih (hp.append (.shrLoan .nil)) ((hR.insert_shr hp).mono (Finset.subset_insert _ _))
        fun X y hr => hv (.loan :: X) y (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | fmlDead _ _ ih =>
      intro τr P₀ Ιa hp hR hv
      simp only [Value.alphaAt]
      exact ih hp hR fun X y hr => hv (.loan :: X) y (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | resLoan _ _ _ _ _ _ ih =>
      intro τr P₀ Ιa hp hR hv
      have hα := (hv [] _ (.base rfl rfl)).2 _ _ _ _ _ _ _ _ _ _ rfl
      simp only [Value.alphaAt]
      exact ih (hp.append (.resLoanCur .nil)) (hR.filter hα) fun X y hr => hv (.loan :: X) y
        (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | iteThen _ _ ih =>
      intro τr P₀ Ιa hp hR hv
      simp only [Value.alphaAt]
      exact ih (hp.append (.ite0 .nil)) hR fun X y hr => hv (.ifThenElse :: X) y
        (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | iteElse _ _ ih =>
      intro τr P₀ Ιa hp hR hv
      simp only [Value.alphaAt]
      exact ih (hp.append (.ite1 .nil)) hR fun X y hr => hv (.ifThenElse :: X) y
        (Read.cons_iff.mpr ⟨_, rfl, hr⟩)

/-- **A loan-Right peel keeps `Value.LockRet_m501B`** (a shared-loan layer inserts its region, a
    shared-loan type node on the transparent path). -/
theorem BC.Ty.PeelR_m431B.ret_m501B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α Α' : BC.LftSet}
    {u u' : BC.Ty} (h : BC.Ty.PeelR_m431B D Δ Γ Α u Α' u') :
    ∀ {τr : BC.Ty} {P₀ : BC.PathElems} {Ιa : BC.LftSet},
      BC.Ty.GPath_m256A D (fun _ => True) τr P₀ u → Value.LockRet_m501B D Γ τr Α Ιa →
      Value.LockRet_m501B D Γ τr Α' Ιa ∧ ∃ P', BC.Ty.GPath_m256A D (fun _ => True) τr P' u' := by
  induction h with
  | nil => exact fun hp hR => ⟨hR, _, hp⟩
  | mutLoan _ ih => exact fun hp hR => ih (hp.append (.mutLoan .nil)) hR
  | shrLoan _ ih => exact fun hp hR => ih (hp.append (.shrLoan .nil)) (hR.insert_shr hp)
  | resLoan _ _ _ _ _ _ ih => exact fun hp hR => ih (hp.append (.resLoan .nil)) hR
  | resBorrow _ _ ih => exact fun hp hR => ih (hp.append (.resBorrow .nil)) hR

/-- **The extended lockstep keeps `Value.LockRet_m501B`** (round m501B): from the stored typing `τ`
    of an activated reserved borrow at the start index `Ι` (retargeting to `Ιa`), the index the
    lockstep reaches at `P` retargets to the LLBCα index `Value.alphaAt Ιa v P`, up to the regions of
    shared-loan type nodes on transparent paths of `τr`. -/
theorem Value.LockX_m431B.ret_m501B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ι Α' : BC.LftSet}
    {v : Value} {τ u : BC.Ty} {P : PathElems} (h : Value.LockX_m431B D Δ Γ Ι v τ P Α' u) :
    ∀ {τr : BC.Ty} {P₀ : BC.PathElems} {Ιa : BC.LftSet},
      BC.Ty.GPath_m256A D (fun _ => True) τr P₀ τ → Value.LockRet_m501B D Γ τr Ι Ιa →
      (∀ X y, Read v X y → Value.ViewsLe_m501B Γ y) →
      Value.LockRet_m501B D Γ τr Α' (Value.alphaAt Γ Ιa v P) := by
  induction h with
  | seg hc => exact fun hp hR hv => hc.ret_m501B hp hR hv
  | peel hc hr hpe _ ih =>
      intro τr P₀ Ιa hp hR hv
      have h1 := hc.ret_m501B hp hR hv
      obtain ⟨P₁', hg1⟩ := hc.gpath_m431B (ok := fun _ => True)
      obtain ⟨h2, P₂', hg2⟩ := hpe.ret_m501B (hp.append hg1) h1
      rw [Value.alphaAt_append hr]
      exact ih hg2 h2 fun X z hz => hv _ z (hr.append hz)
  | @joint Α Α₁ Α' v y y₀ τ u₁ u₂ u P₁ P₂ e hc hr hch hj _ ih =>
      intro τr P₀ Ιa hp hR hv
      have h1 := hc.ret_m501B hp hR hv
      obtain ⟨P₁', hg1⟩ := hc.gpath_m431B (ok := fun _ => True)
      obtain ⟨Pj, hgj⟩ := hj.gpath (ok := fun _ => True)
      have hr1 : Read y [e] y₀ := Read.cons_iff.mpr ⟨y₀, hch, .base rfl rfl⟩
      have hsub : ∀ X : BC.LftSet, X ⊆ Value.alphaAt Γ X y [e] := by
        intro X
        cases hj with
        | shrSrc _ =>
            simp only [Value.alphaAt, if_true]
            exact Finset.subset_insert _ _
        | consAdt _ _ _ _ _ _ _ _ _ _ _ =>
            simp only [Value.childAt] at hch
            simp only [Value.alphaAt, hch]
            exact Finset.Subset.refl _
        | fmlDead _ =>
            simp only [Value.alphaAt]
            exact Finset.Subset.refl _
        | shrHid =>
            simp only [Value.alphaAt, Bool.false_eq_true, if_false]
            exact Finset.Subset.refl _
      rw [Value.alphaAt_append hr, show e :: P₂ = [e] ++ P₂ from rfl, Value.alphaAt_append hr1]
      exact ih ((hp.append hg1).append hgj) (h1.mono (hsub _)) fun X z hz =>
        hv (P₁ ++ e :: X) z (hr.append (Read.cons_iff.mpr ⟨_, hch, hz⟩))

end BorrowCheck.LLBCA

end
