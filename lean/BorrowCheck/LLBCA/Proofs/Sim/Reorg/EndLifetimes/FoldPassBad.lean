module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.LoanSpineNorm
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass

/-!
# The lifetimes bad for a NORM, at its producers (R27.13 §1.3; R0 item 2)

`Value.LoanSpineCrossFact.of_normSafe` needs the crossed promises and the spine's visible
shared-loan regions to name no lifetime **bad for this NORM** (`BC.NormBad Θ₀ a`: above a live
lifetime below the view `a`). This file characterizes those lifetimes at the producers and gives
the snapshot discharge of R18.2 (`killStep_loan_snapshot_le` route):

* **fold-pass NORM** (`fold_pass_norm`, context `hideBase Γ γs`): every bad lifetime is in
  `γs ∪ hidden` (`Env.foldPass_normBad`); a lifetime below one outside `γs ∪ hidden` (a frozen,
  caller-era snapshot region), or below `∅`, is not bad (`Env.foldPass_not_normBad_of_le`);
* **live pass / ActNorm** (hidden unprotected view): a lifetime below a non-hidden one, or below
  `∅`, is not bad (`Env.not_normBad_of_le_visible`).

`Env.NormStepAtDepthF.crossTracked_normSafe` is the plug-in form with the narrow premise (no
bad lifetime; no hidden-freedom), and `Env.NormStepAtDepthF.crossTracked_foldPass` the fold-pass
instance with snapshot bounds (`Env.SnapBelow`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- `t` reaches `i` through the loan wrappers of the target-side rules: mutable, shared and
    reserved loans (a reserved loan read as its future `mutLoan β τ_f`) and reserved borrows (read
    as `&β mut (τ_f | τ_p)`). -/
inductive Ty.LoanWrap : Ty → Ty → Prop
  | self {t : Ty} : Ty.LoanWrap t t
  | mutLoan {α : Option LftVar} {t i : Ty} : Ty.LoanWrap t i →
      Ty.LoanWrap (.mutLoan α t) i
  | shrLoan {α : Option LftVar} {t i : Ty} : Ty.LoanWrap t i →
      Ty.LoanWrap (.shrLoan α t) i
  | resLoan {α β : Option LftVar} {τ_p τ_c τ_f i : Ty} :
      Ty.LoanWrap (.mutLoan β τ_f) i → Ty.LoanWrap (.resLoan α τ_p τ_c β τ_f) i
  | resBorrow {α β : Option LftVar} {τ_p τ_f i : Ty} :
      Ty.LoanWrap (.mutBorrow β τ_f τ_p) i → Ty.LoanWrap (.resBorrow α τ_p β τ_f) i

/-- **`killStep_loan_snapshot_le`** (R18.2): a trans-free derivation from a mutable loan
    `mutLoan β τ_f` (the BC view of a loan whose latest type is `τ_f`) to `t` reads, through the
    loan wrappers of `t`, an image `i` (in a context `Γ'` that kills more, below `Θ₀`) that is a
    mutable loan whose content is above the latest (`τ_f ≤ τ'`), or `τ_f ≤ i` with `β` dead
    (Subtype-MutableLoan-Dead-Left), or a `⊥` (the separate `⊥`-above case). -/
theorem SubtypeTF.loan_snapshot {D : DeclCtx} {Δ : TyVarCtx} {Θ₀ : LftCtx} {β : Option Lifetime}
    {τ_f : Ty} (hD : D.WellFormed) (hwfτ : τ_f.WellFormed D Δ) : ∀ (m : Nat) (Γ : LftCtx) (Α : LftSet) (t : Ty), sizeOf t < m →
      CtxBelow Θ₀ Γ → SubtypeTF D Δ Γ Α (.mutLoan β τ_f) t →
      ∃ (Γ' : LftCtx) (Α' : LftSet) (i : Ty), CtxBelow Θ₀ Γ' ∧ Ty.LoanWrap t i ∧
        ((∃ (β' : Option Lifetime) (τ' : Ty), i = .mutLoan β' τ' ∧
            SubtypeTF D Δ Γ' Α' τ_f τ') ∨
          (LftDead Γ' β ∧ SubtypeTF D Δ Γ' Α' τ_f i) ∨ ∃ τ_b, i = .bot τ_b) := by
  have hcl : LftVar.ClosedIn [] (β : Option LftVar) := by
    rcases β with _ | g
    · simp [LftVar.ClosedIn]
    · simp [LftVar.ClosedIn]
  intro m
  induction m with
  | zero => intro _ _ _ hlt; omega
  | succ m ih =>
    intro Γ Α t hlt hΓ h
    cases h with
    | refl he =>
        subst he
        exact ⟨Γ, Α, _, hΓ, .self, .inl ⟨β, τ_f, rfl, .refl rfl⟩⟩
    | mutLoan h0 h1 hle hsub =>
        simp only [Ty.mutLoan.injEq] at h0
        obtain ⟨e0, rfl⟩ := h0
        subst h1
        exact ⟨Γ, Α, _, hΓ, .self, .inl ⟨_, _, rfl, hsub⟩⟩
    | mutLoanDeadLeft h0 h1 hd hsub =>
        simp only [Ty.mutLoan.injEq] at h0
        obtain ⟨e0, rfl⟩ := h0
        have e0' := congrArg LftVar.toFree? e0
        simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
        subst e0' h1
        exact ⟨Γ, Α, _, hΓ, .self, .inr (.inl ⟨hd, hsub⟩)⟩
    | mutLoanRightForget h0 h1 hsub hf =>
        subst h1
        obtain ⟨Γ', Α', i, hΓ', hw, hi⟩ := ih _ Α _
          (by simp only [Ty.mutLoan.sizeOf_spec] at hlt; omega) (hΓ.kill _) (h0 ▸ hsub)
        exact ⟨Γ', Α', i, hΓ', .mutLoan hw, hi⟩
    | mutLoanRight h0 h1 hsub =>
        subst h1
        obtain ⟨Γ', Α', i, hΓ', hw, hi⟩ := ih _ Α _
          (by simp only [Ty.mutLoan.sizeOf_spec] at hlt; omega) hΓ (h0 ▸ hsub)
        exact ⟨Γ', Α', i, hΓ', .mutLoan hw, hi⟩
    | shrLoanRight h0 h1 hsub =>
        subst h1
        obtain ⟨Γ', Α', i, hΓ', hw, hi⟩ := ih _ _ _
          (by simp only [Ty.shrLoan.sizeOf_spec] at hlt; omega) hΓ (h0 ▸ hsub)
        exact ⟨Γ', Α', i, hΓ', .shrLoan hw, hi⟩
    | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
        rename_i α' _ _ _ _
        subst h1
        obtain ⟨Γ', Α', i, hΓ', hw, hi⟩ := ih _ Α _
          (by
            simp only [Ty.resLoan.sizeOf_spec, Ty.mutLoan.sizeOf_spec] at hlt ⊢
            have := sizeOf_optLftVar_pos (α' : Option LftVar)
            omega) hΓ hsub
        exact ⟨Γ', Α', i, hΓ', .resLoan hw, hi⟩
    | resBorrowRight h1 hsub hw₁ =>
        rename_i α' _ _ _
        subst h1
        obtain ⟨Γ', Α', i, hΓ', hw, hi⟩ := ih _ Α _
          (by
            simp only [Ty.resBorrow.sizeOf_spec, Ty.mutBorrow.sizeOf_spec] at hlt ⊢
            have := sizeOf_optLftVar_pos (α' : Option LftVar)
            omega) hΓ hsub
        exact ⟨Γ', Α', i, hΓ', .resBorrow hw, hi⟩
    | bot h0 h1 hf hc hw =>
        subst h1
        exact ⟨Γ, Α, _, hΓ, .self, .inr (.inr ⟨_, rfl⟩)⟩
    | mutBorrowDeadRight h1 hd hf hpc hc =>
        have hh := hf.forgetHead hD (Ty.WellFormed.mutLoan_iff.mpr ⟨hwfτ, hcl⟩)
        simp only [ForgetHead, LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hh
        exact ⟨Γ, Α, _, hΓ, .self, .inr (.inl ⟨hh.1,
          .mutBorrowDeadRight h1 hd hh.2.1 hpc (Compat.mutLoan_left hc)⟩)⟩
    | shrBorrowDeadRight h1 hd hf hc =>
        have hh := hf.forgetHead hD (Ty.WellFormed.mutLoan_iff.mpr ⟨hwfτ, hcl⟩)
        simp only [ForgetHead, LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hh
        exact ⟨Γ, Α, _, hΓ, .self, .inr (.inl ⟨hh.1,
          .shrBorrowDeadRight h1 hd hh.2.1 (Compat.mutLoan_left hc)⟩)⟩
    | _ => simp only [reduceCtorEq] at *

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- `x` has an upper bound in `Θ` that is `∅` or a lifetime outside `Sh` (a snapshot region). -/
def Env.SnapBelow (Θ : LftCtx) (Sh : Lifetime → Prop) (x : Lifetime) : Prop :=
  ∃ y : Option Lifetime, BC.LftLe Θ (some x) y ∧ ∀ y', y = some y' → ¬ Sh y'

section FoldPass

variable {Γ : LftCtx} {γs : List Lifetime} {Ω : Env}

/-- The lifetimes hidden after the fold: `γs ∪ hidden`. -/
def Env.FoldHidden (γs : List Lifetime) (Ω : Env) (x : Lifetime) : Prop :=
  x ∈ γs ∨ x ∈ Ω.hidden

/-- The lifetimes hidden after the fold or above an upward constraint (or outgoing constraint from
    `γs`) in `hideBase Γ γs`. -/
def Env.FoldHiddenUp (Γ : LftCtx) (γs : List Lifetime) (Ω : Env) (x : Lifetime) : Prop :=
  x ∈ γs ∨ x ∈ Ω.hidden ∨
    ∃ c ∈ Ω.upConstraints ∪ HideCtx.upOut Γ γs, BC.LftLe (hideBase Γ γs) (some c.longer) (some x)

/-- The fold pass's base context names no hidden lifetime. -/
theorem Env.hideBase_notHidden (hhw : Env.HiddenWf (hideBase Γ γs) Ω) :
    ∀ ζ ∈ (hideBase Γ γs).lifetimes, ζ ∉ Ω.hidden := fun ζ hζ hh => by
  have h' : ζ ∈ Ω.hidden.toFinset ∩ (hideBase Γ γs).lifetimes :=
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, hζ⟩
  rw [hhw.2.1] at h'
  simp at h'

/-- **`γs ∪ hidden` (plus upward-constraint upper bounds) is closed upwards in `(hideBase Γ γs)^Ω`**:
    the constraints of the base name neither a member of `γs` (unconstrained, `HideCtx`) nor a
    hidden lifetime (`hidden_wf`); anchor pairs end hidden; upward constraints land above
    `c.longer`; members are live. -/
theorem Env.foldHidden_up (hh : HideCtx Γ γs) (hhw : Env.HiddenWf (hideBase Γ γs) Ω)
    (hup : Env.UpWf (hideBase Γ γs) Ω)
    {x : Lifetime} (hx : Env.FoldHiddenUp Γ γs Ω x) {z : Option Lifetime}
    (hle : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some x) z) :
    ∃ y, z = some y ∧ Env.FoldHiddenUp Γ γs Ω y := by
  have hnh := Env.hideBase_notHidden hhw
  have key : ∀ {a b : Option Lifetime}, BC.LftLe (Env.hctx (hideBase Γ γs) Ω) a b →
      ∀ ζ, a = some ζ → Env.FoldHiddenUp Γ γs Ω ζ →
        ∃ η, b = some η ∧ Env.FoldHiddenUp Γ γs Ω η := by
    intro a b h
    induction h with
    | refl he =>
        intro ζ hζ hζh
        exact ⟨ζ, he ▸ hζ, hζh⟩
    | @assum c₁ c₂ hc =>
        intro ζ hζ hζh
        cases hζ
        rcases Finset.mem_union.mp hc with hc | hc
        · rcases Finset.mem_union.mp hc with hc | hc
          · rcases hζh with hγ | hhid | ⟨c₀, hc₀, hle₀⟩
            · obtain ⟨hcΓ, hlg⟩ := hh.mem_base_constraints.mp hc
              have hne : c₂ ≠ c₁ := fun he => hlg (he ▸ hγ)
              exact ⟨c₂, rfl, .inr (.inr ⟨⟨c₁, c₂⟩,
                Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcΓ, List.mem_toFinset.mpr hγ, hne⟩),
                .reflOld rfl⟩)⟩
            · exact absurd hhid (hnh _ (Finset.mem_union_left _ ((hideBase Γ γs).liveValid _ hc).1))
            · exact ⟨c₂, rfl, .inr (.inr ⟨c₀, hc₀, hle₀.trans (.assum hc)⟩)⟩
          · simp only [Env.hctxAnchors, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hc
            obtain ⟨⟨p, hp, hpe⟩, -⟩ := hc
            have hanc : (c₁, c₂) ∈ Ω.anchors := by
              have := (List.mem_filter.mp hp).1
              cases hpe
              exact this
            exact ⟨c₂, rfl, .inr (.inl (Env.mem_hidden_of_mem_anchors hanc))⟩
        · exact ⟨c₂, rfl, .inr (.inr ⟨⟨c₁, c₂⟩,
            Finset.mem_union_left _ (Env.mem_hctxUp.mp hc).1, .reflOld rfl⟩)⟩
    | trans _ _ ih₁ ih₂ =>
        intro ζ hζ hζh
        obtain ⟨η, hη, hηh⟩ := ih₁ ζ hζ hζh
        exact ih₂ η hη hηh
    | deadLe hd =>
        intro ζ hζ hζh
        subst hζ
        cases hd with
        | emptyDead hα_eq => cases hα_eq
        | dead hα_eq hn =>
            cases hα_eq
            exfalso
            apply hn
            rcases hζh with hγ | hhid | ⟨c₀, hc₀, hle₀⟩
            · exact (Env.hctx_live_mem_iff _ Ω ζ).mpr
                (.inl (hh.base_live.mpr (hh.live (List.mem_toFinset.mpr hγ))))
            · exact (Env.hctx_live_mem_iff _ Ω ζ).mpr (.inr hhid)
            · refine (Env.hctx_live_mem_iff _ Ω ζ).mpr (.inl ?_)
              by_contra hn'
              have hd₀ := (BC.LftDead.dead rfl hn').leDead hle₀
              cases hd₀ with
              | emptyDead he => cases he
              | dead he hnc =>
                  cases he
                  rcases Finset.mem_union.mp hc₀ with hc₀ | hc₀
                  · exact hnc (hup.1 c₀ hc₀).2
                  · exact hnc (hh.base_live.mpr (Γ.liveValid c₀ (Finset.mem_filter.mp hc₀).1).2)
  exact key hle x rfl hx

/-- **The lower bounds of a member of `γs ∪ hidden`** in `(hideBase Γ γs)^Ω`: dead, or the
    member is protected after the hiding (`Env.ProtAfterHide`), or a member of `γs ∪ hidden`
    joined by anchor steps. -/
theorem Env.foldPass_liveLe_cases (hh : HideCtx Γ γs) (hhw : Env.HiddenWf (hideBase Γ γs) Ω)
    (hup : Env.UpWf (hideBase Γ γs) Ω) (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    {η : Lifetime} (hη : Env.FoldHidden γs Ω η) {a : Option Lifetime}
    (hle : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) a (some η)) :
    BC.LftDead (Env.hctx (hideBase Γ γs) Ω) a ∨ Ω.ProtAfterHide Γ γs η ∨
      ∃ ζ, a = some ζ ∧ Env.FoldHidden γs Ω ζ := by
  have hnh := Env.hideBase_notHidden hhw
  let St : Lifetime → Lifetime → Prop :=
    fun ζ η => (ζ, η) ∈ Ω.anchors ∧ (η ∈ Ω.hidden ∨ η ∈ γs)
  let P : Option Lifetime → Prop := fun a =>
    BC.LftDead (Env.hctx (hideBase Γ γs) Ω) a ∨ Ω.ProtAfterHide Γ γs η ∨
      ∃ ζ, a = some ζ ∧ Env.FoldHidden γs Ω ζ ∧ Relation.ReflTransGen St ζ η
  have key : ∀ {a b : Option Lifetime}, BC.LftLe (Env.hctx (hideBase Γ γs) Ω) a b → P b →
      P a := by
    intro a b h
    induction h with
    | refl he => exact fun hb => he ▸ hb
    | @assum c₁ c₂ hc =>
        intro hb
        rcases hb with hd | hp | ⟨ζ, hζ, hζh, hr⟩
        · exact .inl (hd.leDead (.assum hc))
        · exact .inr (.inl hp)
        · cases hζ
          rcases Finset.mem_union.mp hc with hc | hc
          · rcases Finset.mem_union.mp hc with hc | hc
            · exfalso
              rcases hζh with hγ | hhid
              · exact (hh.mem_base_constraints.mp hc).2 hγ
              · exact hnh _ (Finset.mem_union_left _ ((hideBase Γ γs).liveValid _ hc).2) hhid
            · simp only [Env.hctxAnchors, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hc
              obtain ⟨⟨p, hp, hpe⟩, hs⟩ := hc
              have hanc : (c₁, c₂) ∈ Ω.anchors := by
                have := (List.mem_filter.mp hp).1
                cases hpe
                exact this
              have hst : St c₁ c₂ := ⟨hanc, .inl (Env.mem_hidden_of_mem_anchors hanc)⟩
              rcases hs with hs | hs
              · by_cases hγ : c₁ ∈ γs
                · exact .inr (.inr ⟨c₁, rfl, .inl hγ, .head hst hr⟩)
                · exact .inr (.inl ⟨c₁, hh.mem_kill_live.mpr ⟨hh.base_live.mp hs, hγ⟩,
                    Relation.TransGen.head' hst hr⟩)
              · exact .inr (.inr ⟨c₁, rfl, .inr hs, .head hst hr⟩)
          · exfalso
            have hc_up := (Env.mem_hctxUp.mp hc).1
            rcases hζh with hγ | hhid
            · exact hγ_up ⟨c₁, c₂⟩ hc_up hγ
            · exact hnh _ (Finset.mem_union_left _ (hup.1 ⟨c₁, c₂⟩ hc_up).2) hhid
    | trans _ _ ih₁ ih₂ => exact fun hb => ih₁ (ih₂ hb)
    | deadLe hd => exact fun _ => .inl hd
  rcases key hle (.inr (.inr ⟨η, rfl, hη, .refl⟩)) with hd | hp | ⟨ζ, hζ, hζh, -⟩
  · exact .inl hd
  · exact .inr (.inl hp)
  · exact .inr (.inr ⟨ζ, hζ, hζh⟩)

/-- **The lifetimes bad for a fold-pass NORM are hidden after the fold (or above an upward
    constraint)** (R27.13 §1.3): for the pass's borrow `MB(α₀, some a)` (`a ≤ α₀`,
    `α₀ ∈ γs ∪ hidden`, not protected after the hiding), a live lifetime below `a` is in
    `γs ∪ hidden`, and everything above it is in `Env.FoldHiddenUp`. -/
theorem Env.foldPass_normBad (hh : HideCtx Γ γs) (hhw : Env.HiddenWf (hideBase Γ γs) Ω)
    (hup : Env.UpWf (hideBase Γ γs) Ω) (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    {α₀ a : Lifetime} (hα₀ : Env.FoldHidden γs Ω α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀)) {μ : Option Lifetime}
    (hbad : BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a μ) :
    ∃ y, μ = some y ∧ Env.FoldHiddenUp Γ γs Ω y := by
  obtain ⟨γ, hγ, hγa, hγμ⟩ := hbad
  rcases Env.foldPass_liveLe_cases hh hhw hup hγ_up hα₀ (hγa.trans haα) with hd | hp | ⟨ζ, hζ, hζh⟩
  · cases hd with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq hn => cases hα_eq; exact absurd hγ hn
  · exact absurd hp hnp
  · cases hζ
    have hγu : Env.FoldHiddenUp Γ γs Ω γ := by
      rcases hζh with h | h
      · exact .inl h
      · exact .inr (.inl h)
    exact Env.foldHidden_up hh hhw hup hγu hγμ

/-- **The snapshot discharge at the fold pass** (R18.2, `killStep_loan_snapshot_le` route): a
    lifetime below `∅` or below a lifetime outside `FoldHiddenUp` (a frozen, caller-era snapshot
    region) is not bad for the pass's NORM. -/
theorem Env.foldPass_not_normBad_of_le (hh : HideCtx Γ γs)
    (hhw : Env.HiddenWf (hideBase Γ γs) Ω) (hup : Env.UpWf (hideBase Γ γs) Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs) {α₀ a : Lifetime}
    (hα₀ : Env.FoldHidden γs Ω α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀)) {x : Lifetime}
    (hx : Env.SnapBelow (Env.hctx (hideBase Γ γs) Ω) (Env.FoldHiddenUp Γ γs Ω) x) :
    ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some x) := by
  intro hbad
  obtain ⟨y, hxy, hy⟩ := hx
  obtain ⟨x', hx', hx'h⟩ := Env.foldPass_normBad hh hhw hup hγ_up hα₀ hnp haα hbad
  cases hx'
  obtain ⟨y', rfl, hy'h⟩ := Env.foldHidden_up hh hhw hup hx'h hxy
  exact hy y' rfl hy'h

end FoldPass

/-- **The snapshot discharge at a hidden unprotected view** (live pass, ActNorm; R18.2): a
    lifetime below `∅` or below a non-hidden lifetime is not bad (`Env.normBad_hidden`,
    `Env.hidden_le_hidden`). -/
theorem Env.not_normBad_of_le_visible {Γ : LftCtx} {Ω : Env} {a : Lifetime}
    (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω) (ha : a ∈ Ω.hidden) (hap : a ∉ Env.prot Γ Ω)
    {x : Lifetime}
    (hx : Env.SnapBelow (Env.hctx Γ Ω)
      (fun y => y ∈ Ω.hidden ∨ ∃ c ∈ Ω.upConstraints, BC.LftLe Γ (some c.longer) (some y)) x) :
    ¬ BC.NormBad (Env.hctx Γ Ω) a (some x) := by
  intro hbad
  obtain ⟨y, hxy, hy⟩ := hx
  obtain ⟨γ, hγ, hγa, hγx⟩ := hbad
  rcases Env.liveLe_hidden_cases hhw ha hγa with hd | hp | ⟨ζ, hζ, hζh, -⟩
  · cases hd with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq hn => cases hα_eq; exact absurd hγ hn
  · exact absurd hp hap
  · cases hζ
    obtain ⟨y', rfl, hy'h⟩ := Env.hidden_le_hidden hhw hup hζh (hγx.trans hxy)
    exact hy y' rfl hy'h

/-- `Value.NormSpineOK` is monotone in its node conditions. -/
theorem Value.NormSpineOK.mono {S S' : BC.Ty → Prop} {R R' : Option Lifetime → Prop}
    {source : Value} {P : PathElems} (h : source.NormSpineOK S R P) (hS : ∀ τ, S τ → S' τ)
    (hR : ∀ β, R β → R' β) : source.NormSpineOK S' R' P := by
  intro P₁ P₂ x hP hne hrx
  have hx := h P₁ P₂ x hP hne hrx
  unfold Value.NormNodeOK at hx ⊢
  split
  · rename_i τ_p _
    exact hS _ hx
  · exact hR _ hx
  · exact hx
  · trivial

/-- **The NORM-at-depth crossing, narrow premise** (R27.13 §1.3): as
    `Env.NormStepAtDepthF.crossTracked`, with the premise that the spine's crossed promises and
    visible shared-loan regions name **no lifetime bad for this NORM** (`BC.NormBad` in `Γ^Ω`)
    instead of no hidden lifetime, for any view `a`. -/
theorem Env.NormStepAtDepthF.crossTracked_normSafe {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.NormStepAtDepthF D Δ Γ i Ω Ω') :
    ∃ (f f' : Value) (P : PathElems) (act : Bool) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Env.FieldSpineAt Ω Ω' i f f' ∧
      f.LoanSpineAlong act P ∧ Read f P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      Write f P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) f' ∧
      ∀ (a : Lifetime), α = some a → D.WellFormed →
        f.NormSpineOK (BC.NormTgtOK (Env.hctx Γ Ω) a)
          (fun β => ¬ BC.NormBad (Env.hctx Γ Ω) a β) P →
        (∀ P₁ ℓ' α₀' α' τ0' τ' w', Read f P₁ (.mutBorrow ℓ' α₀' α' τ0' τ' w') →
          w'.toBC.WellFormed D Δ.toBC) →
        HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p → τ_p.WellFormed D Δ.toBC →
        ∀ (Sel : PathElems → Lifetime → Option Lifetime → Prop)
          (Θs : Lifetime → Option Lifetime → LftCtx → Prop),
          (∀ α₀' α' Θ, Θs α₀' α' Θ → BC.CtxBelow (Env.hctx Γ Ω) Θ) →
          f.LoanSpineCrossTracked D Δ Sel Θs P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
    f', act, hget, -, hrK, hwK, -, hP, -, hrc, hwP, -, -, -, hΩ⟩ := h
  refine ⟨vs[k], f', P, act, ℓ, α₀, α, τ_p_0, τ_p, w,
    ⟨x, root, out, Q, T, n, _, τs, vs, ηs, ζ, φ, k, hk, hget, hrK, rfl, hwK, hΩ⟩, hP, hrc, hwP,
    fun a ha hD hok hwf hfull hτp Sel Θs hΘs => ?_⟩
  subst ha
  intro P₁ P₂ ℓ' α₀' α' τ0' τ' w' hPe hr₁ _ Θ hΘ
  subst hPe
  have hnode : (Value.mutBorrow ℓ' α₀' α' τ0' τ' w').NormNodeOK
      (BC.NormTgtOK (Env.hctx Γ Ω) a) (fun β => ¬ BC.NormBad (Env.hctx Γ Ω) a β) :=
    hok P₁ (.deref :: P₂) _ rfl (by simp) hr₁
  simp only [Value.NormNodeOK] at hnode
  have hrw : Read vs[k] (P₁ ++ [.deref]) w' :=
    hr₁.append (Read.cons_iff.mpr ⟨w', rfl, .base rfl rfl⟩)
  have hP' : vs[k].LoanSpineAlong act ((P₁ ++ [.deref]) ++ P₂) := by simpa using hP
  have hok' : vs[k].NormSpineOK (BC.NormTgtOK (Env.hctx Γ Ω) a)
      (fun β => ¬ BC.NormBad (Env.hctx Γ Ω) a β) ((P₁ ++ [.deref]) ++ P₂) := by simpa using hok
  have hr' : Read vs[k] ((P₁ ++ [.deref]) ++ P₂) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    simpa using hrc
  obtain ⟨y, hy, hyr⟩ := Read.split hr'
  cases Read.det hy hrw
  exact Value.LoanSpineCrossFact.of_normSafe hD (hΘs _ _ _ hΘ) (hwf P₁ _ _ _ _ _ _ hr₁)
    (Value.LoanSpineAlong.read_suffix _ hP' hrw) (hok'.of_read hrw) hyr hfull hτp hnode

/-- **The fold-pass NORM crossing with snapshot bounds** (R27.13 §1.3, R0 item 2; for
    `Env.FoldPassCrossOn.norm`): at the pass's NORM of `MB(α₀, some a)` (`a ≤ α₀`,
    `α₀ ∈ γs ∪ hidden`, not protected after the hiding), every crossing is harmless in each clause
    context below `Γ^Ω` when every lifetime of the spine's crossed promises and visible
    shared-loan regions has a snapshot bound outside `γs ∪ hidden` (`Env.SnapBelow`: `∅`, or a
    frozen caller-era region), and `M` has its full form. -/
theorem Env.NormStepAtDepthF.crossTracked_foldPass {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {γs : List Lifetime} (hh : HideCtx Γ γs) {i : Nat} {Ω Ω' : Env}
    (h : Env.NormStepAtDepthF D Δ (hideBase Γ γs) i Ω Ω') :
    ∃ (f f' : Value) (P : PathElems) (act : Bool) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Env.FieldSpineAt Ω Ω' i f f' ∧
      f.LoanSpineAlong act P ∧ Read f P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      Write f P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) f' ∧
      ∀ (a : Lifetime), α = some a → D.WellFormed → Env.HiddenWf (hideBase Γ γs) Ω →
        Env.UpWf (hideBase Γ γs) Ω → (∀ c ∈ Ω.upConstraints, c.longer ∉ γs) →
        Env.FoldHidden γs Ω α₀ → ¬ Ω.ProtAfterHide Γ γs α₀ →
        BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) →
        f.NormSpineOK
          (fun τ' => ∀ x ∈ τ'.lifetimes,
            Env.SnapBelow (Env.hctx (hideBase Γ γs) Ω) (Env.FoldHiddenUp Γ γs Ω) x)
          (fun β => ∀ x, β = some x →
            Env.SnapBelow (Env.hctx (hideBase Γ γs) Ω) (Env.FoldHiddenUp Γ γs Ω) x) P →
        (∀ P₁ ℓ' α₀' α' τ0' τ' w', Read f P₁ (.mutBorrow ℓ' α₀' α' τ0' τ' w') →
          w'.toBC.WellFormed D Δ.toBC) →
        HasType D Δ (Env.hctx (hideBase Γ γs) Ω) ∅ w τ_p → τ_p.WellFormed D Δ.toBC →
        ∀ (Sel : PathElems → Lifetime → Option Lifetime → Prop)
          (Θs : Lifetime → Option Lifetime → LftCtx → Prop),
          (∀ α₀' α' Θ, Θs α₀' α' Θ → BC.CtxBelow (Env.hctx (hideBase Γ γs) Ω) Θ) →
          f.LoanSpineCrossTracked D Δ Sel Θs P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
  obtain ⟨f, f', P, act, ℓ, α₀, α, τ_p_0, τ_p, w, hloc, hP, hrc, hwP, hX⟩ :=
    h.crossTracked_normSafe
  refine ⟨f, f', P, act, ℓ, α₀, α, τ_p_0, τ_p, w, hloc, hP, hrc, hwP,
    fun a ha hD hhw hup hγ_up hα₀ hnp haα hok => hX a ha hD (hok.mono ?_ ?_)⟩
  · intro τ' hτ' x hx
    exact Env.foldPass_not_normBad_of_le hh hhw hup hγ_up hα₀ hnp haα (hτ' x hx)
  · intro β hβ hbad
    cases β with
    | none => exact BC.NormBad.not_none hbad
    | some x => exact Env.foldPass_not_normBad_of_le hh hhw hup hγ_up hα₀ hnp haα (hβ x rfl) hbad

end BorrowCheck.LLBCA

end
