module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContextRestoration
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.KillFormsWrite

/-!
# The kill-step kit at the call return (round m226B, R1 of `reports/bc3-wC-m209.md`)

Port of investigator m209C's kernel-checked scratch (`Tests/M209CT4RestoreKSScratch.lean` of tree
`w4`, `reports/bc3-wC-m209.md` cp. 4), additive, names unchanged:
1. the split of the kill-step kit at the caller's context `Γ'` into the callee's kit at `Γ` and
   exactly two new-subject classes (`Env.simKitKS_restore_split_m209C`): class (a)
   `Env.RestoreClassA_m209C` (a KS-a subject of `Γ'` whose initial lifetime is frozen-reached in
   `Γ`) and class (b) `Env.RestoreClassB_m209C` (a KS-b subject of `Γ'` whose view is frozen in
   `Γ`);
2. the two carried predicates that serve them, with their entries from the caller's `sim_inv` and
   their returns: `Env.OuterKillFormsF_m209C` (class (a), the live twin of `Env.OuterFormsF`) and
   `Env.CallerKillStepsVHid_m209C` (class (b), the hidden slice of `Call.Env.CallerKillStepsV`);
   their carry formats `Env.OuterKillFormsCarry_m209C`, `Env.KillStepsCarryVHid_m209C`, and the
   carry of class (b) across a one-write step from the EXISTING clause below the write
   (`Env.KillStepsCarryVHid_m209C.one_write`, `Call.Env.KillCarryBelowV` unchanged);
3. `Env.SimInvariant.restoreKS_m209C`: the kill-step kit at the caller's context from the
   callee's `sim_inv` and the two carried facts, with no row.

Not yet wired (round m226B): `Call.simInvariant_restore_held` still reads the kit from row
`Env.SimKitOpen.bridge` (through `Env.SimInvariant.Base.toSimBO_m98I`'s default `hks`), because the
two carries are not produced along the callee's run (no field of `Call.Env.KillCarry` carries
them; their per-step proofs are round R2 of `reports/bc3-wC-m209.md`). -/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### 1. The split -/

/-- Class (a): the KS-a subjects of the caller's context `Γ'` whose initial lifetime is
    frozen-reached in the callee's context `Γ`. -/
def Env.RestoreClassA_m209C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γ' : LftCtx) (E : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead E π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    ¬ E.InsideFoldedHidingChain π_b α₀ → E.OutsideCurFrame π_b → ¬ E.VisiblePath π_b →
    α₀ ∈ E.hidden.toFinset → α₀ ∈ Env.prot Γ' E → α₀ ∉ Γ'.frozen ∪ Env.frz Γ' E →
    α₀ ∈ Env.frz Γ E →
    HasType D Δ ((Env.hctx Γ' E).killOpt (some α₀)) ∅ w τ_p

/-- Class (b): the KS-b subjects of `Γ'` whose view is frozen in the callee's context `Γ`. -/
def Env.RestoreClassB_m209C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γ' : LftCtx) (E : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead E π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ E.VisiblePath π_b →
    E.OutsideCurFrame π_b → α₀ ∈ E.hidden.toFinset → α₀ ∈ Env.prot (Γ'.kill {a}) E →
    a ∉ E.hidden.toFinset → a ∉ Γ'.frozen → a ∈ Γ.frozen →
    HasType D Δ ((Env.hctx Γ' E).killOpt (some a)) ∅ w τ_p

/-- The live lifetimes of a killed context only shrink along a context order whose target has no
    more live lifetimes. -/
theorem BC.LftCtx.kill_live_subset_m209C {Γ Γ' : LftCtx} (hΓ : BC.Ctx.Le Γ Γ')
    (hlive' : ∀ x ∈ Γ'.live, x ∈ Γ.live) (A : Finset Lifetime) :
    (Γ'.kill A).live ⊆ (Γ.kill A).live := by
  intro x hx
  simp only [BC.LftCtx.kill, Finset.mem_filter] at hx ⊢
  refine ⟨hlive' x hx.1, fun ⟨α, hα, hle⟩ => hx.2 ⟨α, hα, hΓ.lftLe hle⟩⟩

/-- **The split at the return** (the case analysis `Call.simInvariant_restore_held` would do
    inline): the two kill-step conjuncts at the caller's context from the callee's and the two
    new-subject classes. No row. -/
theorem Env.simKitKS_restore_split_m209C {Γ Γ' : LftCtx} {E : Env}
    (hΓ : BC.Ctx.Le Γ Γ') (hlive' : ∀ x ∈ Γ'.live, x ∈ Γ.live) (hlive : Γ.live ⊆ Γ'.live)
    (hle : BC.Ctx.Le (Env.hctx Γ E) (Env.hctx Γ' E))
    (hnl : ∀ x ∈ E.hidden, x ∉ Γ.live)
    (hA₀ : Env.OuterProtKillForms D Δ Γ E) (hB₀ : Env.FksViewKillProt D Δ Γ E)
    (hA : Env.RestoreClassA_m209C D Δ Γ Γ' E) (hB : Env.RestoreClassB_m209C D Δ Γ Γ' E) :
    Env.OuterProtKillForms D Δ Γ' E ∧ Env.FksViewKillProt D Δ Γ' E := by
  have hP : Env.prot Γ' E = Env.prot Γ E :=
    Env.prot_congr (Finset.Subset.antisymm (fun x hx => hlive' x hx) hlive) rfl rfl
  refine ⟨?_, ?_⟩
  · intro π ℓ α₀ a τ0 τp w hr hifhc hout hnv hh hp hnf
    by_cases hz : α₀ ∈ Env.frz Γ E
    · exact hA π ℓ α₀ a τ0 τp w hr hifhc hout hnv hh hp hnf hz
    · refine HasType.mono (hle.kill _) (hA₀ π ℓ α₀ a τ0 τp w hr hifhc hout hnv hh (hP ▸ hp) ?_)
      intro hm
      rcases Finset.mem_union.mp hm with hfr | hfz
      · exact hnl α₀ (List.mem_toFinset.mp hh) (Γ.frozenLive hfr)
      · exact hz hfz
  · intro π ℓ α₀ a τ0 τp w hr hnv hout hh hp hah haf
    by_cases hz : a ∈ Γ.frozen
    · exact hB π ℓ α₀ a τ0 τp w hr hnv hout hh hp hah haf hz
    · exact HasType.mono (hle.kill _) (hB₀ π ℓ α₀ a τ0 τp w hr hnv hout hh
        (Env.reach_mono (BC.LftCtx.kill_live_subset_m209C hΓ hlive' {a}) hp) hah hz)

/-! ### 2. The carried predicates -/

/-- **The live twin of `Env.OuterFormsF`** (class (a)): the kill-step at the initial lifetime of
    the live mutable borrows of depth `≥ k`, at a path BC does not see, off the folds hiding their
    chain, whose initial lifetime is hidden and reached from the tracked set `T` (the lifetimes
    the callee froze), typed in `K`, with the escape relative to `F` (the caller's frozen set). -/
def Env.OuterKillFormsF_m209C (D : BC.DeclCtx) (Δ : TyVarCtx) (K : LftCtx)
    (T F : Finset Lifetime) (k : Nat) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    k ≤ Ω.frameDepth π_b.pos →
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    ¬ Ω.InsideFoldedHidingChain π_b α₀ → α₀ ∈ Ω.hidden → α₀ ∈ Ω.reach T →
    HasType D Δ (K.killOpt (some α₀)) ∅ w τ_p ∨ α₀ ∈ F ∪ Ω.reach F

/-- **Entry** (the caller's own state at the call, any `T`): from the first conjunct of
    `frozen_kill_steps` (hidden unprotected) and `outer_prot_kill_forms` (hidden protected). -/
theorem Env.SimInvariant.outerKillFormsF_m209C {Γ : LftCtx} {held : List Value} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ held Ω) (T : Finset Lifetime) :
    Env.OuterKillFormsF_m209C D Δ (Env.hctx Γ (Env.consAnonList held Ω)) T Γ.frozen 1
      (Env.consAnonList held Ω) := by
  intro π ℓ α₀ a τ0 τp w hd hr hnv hifhc hh _
  have hout := Env.outsideCurFrame_of_depth hd
  by_cases hz : α₀ ∈ Γ.frozen ∪ Env.frz Γ (Env.consAnonList held Ω)
  · exact .inr hz
  by_cases hp : α₀ ∈ Env.prot Γ (Env.consAnonList held Ω)
  · exact .inl (h.outerProtKillForms π ℓ α₀ a τ0 τp w hr hifhc hout hnv
      (List.mem_toFinset.mpr hh) hp hz)
  · exact .inl ((h.frozenKillSteps.1 π ℓ α₀ (some a) τ0 τp w ⟨hr, hnv,
      .inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hh, hp⟩), hifhc⟩).2 (by simp))

/-- **Return, class (a)**: the carried live twin at the caller's context, depth 1, with the
    callee's frozen set as tracked set, is class (a). -/
theorem Env.OuterKillFormsF_m209C.classA {Γ Γ' : LftCtx} {E : Env}
    (h : Env.OuterKillFormsF_m209C D Δ (Env.hctx Γ' E) Γ.frozen Γ'.frozen 1 E) :
    Env.RestoreClassA_m209C D Δ Γ Γ' E := by
  intro π ℓ α₀ a τ0 τp w hr hifhc hout hnv hh _ hnf hz
  exact (h π ℓ α₀ a τ0 τp w (Env.depth_of_outsideCurFrame hr hout) hr hnv hifhc
    (List.mem_toFinset.mp hh) hz).resolve_right hnf

/-- **The hidden slice of the outer-view kill-steps** (class (b)) at ONE view `a` and one set `S`
    of protecting lifetimes: the kill-step at the view of the live borrows outside the current
    frame, at a path BC does not see, with a hidden initial lifetime reached from `S`. -/
def Env.CallerKillStepsVHid_m209C (D : BC.DeclCtx) (Δ : TyVarCtx) (S : Finset Lifetime)
    (a : Lifetime) (Ξ : LftCtx) (Ω : Env) : Prop :=
  Call.Env.CallerKillStepsV D Δ
    (fun α₀ a' => a' = a ∧ a ∉ Ω.hidden.toFinset ∧ α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∈ Ω.reach S) Ξ Ω

/-- **Entry**: P2-K of the caller's state at a view the caller does not freeze, at the set of the
    lifetimes that stay live when the view is killed. -/
theorem Env.FksViewKillProt.callerKillStepsVHid_m209C {Γ : LftCtx} {E : Env}
    (h : Env.FksViewKillProt D Δ Γ E) {a : Lifetime} (ha : a ∉ Γ.frozen) :
    Env.CallerKillStepsVHid_m209C D Δ (Γ.kill {a}).live a (Env.hctx Γ E) E := by
  rintro π ℓ α₀ a' τ0 τp w hr hnv hout ⟨rfl, hah, hh, hp⟩
  exact h π ℓ α₀ a' τ0 τp w hr hnv hout hh hp hah ha

/-- **Return, class (b)**. -/
theorem Env.restoreClassB_of_hid_m209C {Γ Γ' : LftCtx} {E : Env}
    (h : ∀ a, a ∈ Γ.frozen → a ∉ Γ'.frozen →
      Env.CallerKillStepsVHid_m209C D Δ (Γ'.kill {a}).live a (Env.hctx Γ' E) E) :
    Env.RestoreClassB_m209C D Δ Γ Γ' E := by
  intro π ℓ α₀ a τ0 τp w hr hnv hout hh hp hah haf hz
  exact h a hz haf π ℓ α₀ a τ0 τp w hr hnv hout ⟨rfl, hah, hh, hp⟩

/-- The carry of class (a) across a callee step, in the format of `Call.Env.OuterFormsCarry`
    (every depth `k + 1`, tracked `T ⊆ L k`, escape `F ⊆ L k`, the step's own context, thawed). -/
def Env.OuterKillFormsCarry_m209C (D : BC.DeclCtx) (Δ : TyVarCtx) (L : Nat → Finset Lifetime)
    (Ξ : LftCtx) (Ω : Env) (Ξ' : LftCtx) (Ω' : Env) : Prop :=
  ∀ (k : Nat) (T F : Finset Lifetime), T ⊆ L k → F ⊆ L k →
    Env.OuterKillFormsF_m209C D Δ (Env.hctx Ξ.thaw Ω) T F (k + 1) Ω →
    Env.OuterKillFormsF_m209C D Δ (Env.hctx Ξ'.thaw Ω') T F (k + 1) Ω'

/-- The carry of class (b), in the format of `Call.Env.KillStepsCarryV` (every depth `k`, a
    tracked view outside the caller frozen set `Φ k`, protecting lifetimes among the tracked). -/
def Env.KillStepsCarryVHid_m209C (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Ξ : LftCtx) (Ω : Env) (Ξ' : LftCtx) (Ω' : Env) : Prop :=
  ∀ (k : Nat) (S : Finset Lifetime) (a : Lifetime), S ⊆ L k → a ∈ L k → a ∉ Φ k →
    Env.CallerKillStepsVHid_m209C D Δ S a (Env.hctx Ξ.thaw Ω) (Env.outFrames^[k] Ω) →
    Env.CallerKillStepsVHid_m209C D Δ S a (Env.hctx Ξ'.thaw Ω') (Env.outFrames^[k] Ω')

/-- The steps that touch no caller frame and add no hidden lifetime reached from a tracked set
    (the analogue of `Call.Env.OuterFormsCarry.refl` / `.trans`; the structural transfer
    `of_iterate` is the same proof as for the dead twin). -/
theorem Env.OuterKillFormsCarry_m209C.refl {L : Nat → Finset Lifetime} (Ξ : LftCtx) (Ω : Env) :
    Env.OuterKillFormsCarry_m209C D Δ L Ξ Ω Ξ Ω := fun _ _ _ _ _ h => h

theorem Env.OuterKillFormsCarry_m209C.trans {L : Nat → Finset Lifetime} {Ξ Ξ₁ Ξ₂ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} (h₁ : Env.OuterKillFormsCarry_m209C D Δ L Ξ Ω Ξ₁ Ω₁)
    (h₂ : Env.OuterKillFormsCarry_m209C D Δ L Ξ₁ Ω₁ Ξ₂ Ω₂) :
    Env.OuterKillFormsCarry_m209C D Δ L Ξ Ω Ξ₂ Ω₂ :=
  fun k T F hT hF h => h₂ k T F hT hF (h₁ k T F hT hF h)

/-! ### 3. `restoreKS` -/

/-- **`restoreKS`**: the kill-step kit at the caller's context after the return, from the
    callee's final `sim_inv` and the two carried facts read at the return. No row. -/
theorem Env.SimInvariant.restoreKS_m209C {Γ Γ' : LftCtx} {held : List Value} {Ω : Env}
    (hΓ : BC.Ctx.Le Γ Γ') (hlive' : ∀ x ∈ Γ'.live, x ∈ Γ.live) (hlive : Γ.live ⊆ Γ'.live)
    (h : Env.SimInvariant D Δ Γ held Ω)
    (hka : Env.OuterKillFormsF_m209C D Δ (Env.hctx Γ' (Env.consAnonList held Ω)) Γ.frozen
      Γ'.frozen 1 (Env.consAnonList held Ω))
    (hkb : ∀ a, a ∈ Γ.frozen → a ∉ Γ'.frozen →
      Env.CallerKillStepsVHid_m209C D Δ (Γ'.kill {a}).live a
        (Env.hctx Γ' (Env.consAnonList held Ω)) (Env.consAnonList held Ω)) :
    Env.SimKitKS D Δ Γ' held Ω := by
  have hle := Env.hctx_le_mono (Ω := Env.consAnonList held Ω) hΓ h.hiddenWf.not_live
    fun x hx hl => h.hiddenWf.not_live x hx (hlive' x hl)
  obtain ⟨h1, h2⟩ := Env.simKitKS_restore_split_m209C hΓ hlive' hlive hle
    (fun x hx => h.hiddenWf.not_live x hx) h.outerProtKillForms h.fksViewKillProt hka.classA
    (Env.restoreClassB_of_hid_m209C hkb)
  exact ⟨h1, h2⟩

/-- **Class (b) across one lowering write** (every End rule of the `one_write` shape): the existing
    generic lemma `Call.Env.CallerKillStepsV.iterate_write` is parametric in the tracked pairs, and
    the producers' clause below the write, `Call.Env.KillCarryBelowV`, is already stated for EVERY
    initial lifetime (hidden ones included) at a view outside the caller frozen set. So the hidden
    slice rides the existing producers unchanged, given that the write keeps the hidden lifetimes
    and the reach sets of the frames below. -/
theorem Env.KillStepsCarryVHid_m209C.one_write {L Φ : Nat → Finset Lifetime} {Ξ : LftCtx}
    {Ω Ω' : Env} {π : Path} {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new.toBC old.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω') (hin : Call.Env.KillCarryBelowV D Δ Φ Ξ Ω Ω' π)
    (hhid : ∀ k x, x ∈ (Env.outFrames^[k] Ω').hidden ↔ x ∈ (Env.outFrames^[k] Ω).hidden)
    (hreach : ∀ k S, (Env.outFrames^[k] Ω').reach S = (Env.outFrames^[k] Ω).reach S) :
    Env.KillStepsCarryVHid_m209C D Δ L Φ Ξ Ω Ξ Ω' := by
  intro k S a _ _ hΦ hk
  unfold Env.CallerKillStepsVHid_m209C at hk ⊢
  have h₁ := Call.Env.CallerKillStepsV.iterate_write k hr hw
    (fun Α => (hsub Α).mono (Call.Env.hctx_thaw_le_run Ξ Ω))
    (fun π' hp hq _ => (hin k π' hp hq).mono
      (fun α₀ a' (h : a' = a ∧ a ∉ (Env.outFrames^[k] Ω).hidden.toFinset ∧
        α₀ ∈ (Env.outFrames^[k] Ω).hidden.toFinset ∧ α₀ ∈ (Env.outFrames^[k] Ω).reach S) =>
        .inr (h.1 ▸ hΦ)) (BC.Ctx.Le.refl _))
    (hk.mono (fun _ _ => id) (Call.Env.hctx_thaw_le_run Ξ Ω))
  refine h₁.mono (fun α₀ a' h => ⟨h.1, fun hm => h.2.1 ?_, ?_, ?_⟩)
    (Call.Env.hctx_run_le_thaw hK)
  · rw [List.mem_toFinset] at hm ⊢
    exact (hhid k a).mpr hm
  · have := h.2.2.1
    rw [List.mem_toFinset] at this ⊢
    exact (hhid k α₀).mp this
  · rw [← hreach k S]
    exact h.2.2.2

end BorrowCheck.LLBCA

end
