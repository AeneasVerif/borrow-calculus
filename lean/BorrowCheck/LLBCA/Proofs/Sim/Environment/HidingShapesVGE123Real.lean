module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGE123

@[expose] public section

/-! # VGE: realization (round m123D)

Proof-only (`reports/bc3-wD-m123.md`). **Every BC shared-loan erasure of the view of a well-formed
value is realized by a VGE**, up to BC subtyping at `∅`: if `x` is a `BC.SnapErasure` of `v.toBC`
at an index `F` retargeting to the value's index `W`, there is `v'` with `Γ, W ⊢ v ⇝ v'` (VGE)
and `v'.toBC ≤ x` at `∅` (`Value.vgeReal_m123D`).

The view of the result is not the erasure itself: at an in-place unfold, BC's erasure gives the
erased DECLARED field types, while the unfolded value carries the field VALUES, whose views are
below the field types (guided erasure again, at the value's index, recursively). Everywhere else
the result's view is exactly the erasure, except at a dropped shared loan of a dead lifetime,
which VGE keeps visible (BC Subtype-SharedLoan-Dead-Left removes it from the view at `∅`).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ## Stored sequences -/

theorem subtypeSequence_append_m123D {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : BC.LftSet}
    {τ' : BC.Ty} : ∀ {τ₀ : BC.Ty} {τs : List BC.Ty}, subtypeSequence D Δ Γ S τ₀ τs →
      BC.Subtype D Δ.toBC Γ S (latestFuture τ₀ τs) τ' →
      subtypeSequence D Δ Γ S τ₀ (τs ++ [τ'])
  | _, [], _, h => ⟨h, trivial⟩
  | _, _ :: _, hs, h => ⟨hs.1, subtypeSequence_append_m123D hs.2 h⟩

/-- **The stored-sequence extension**: an erasure of the latest view at an index retargeting to
    the sequence's index extends the sequence. -/
theorem storedExt_m123D (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx} {S F : BC.LftSet}
    {τ₀ τ' : BC.Ty} {τs : List BC.Ty} (hseq : subtypeSequence D Δ Γ S τ₀ τs)
    (hw : (latestFuture τ₀ τs).WellFormed D Δ.toBC)
    (hE : BC.SnapErasure D Γ F (latestFuture τ₀ τs) τ') (hre : BC.AlphaRetarget Γ F S) :
    StoredErase_m123D D Γ τ₀ τs (τs ++ [τ']) ∧ subtypeSequence D Δ Γ S τ₀ (τs ++ [τ']) ∧
      latestFuture τ₀ (τs ++ [τ']) = τ' :=
  ⟨.inr ⟨τ', F, rfl, hE⟩,
    subtypeSequence_append_m123D hseq ((hE.sound hD hw).retarget_alpha hre),
    latestFuture_append_m123D τ₀ τ' τs⟩

/-! ## Index facts -/

theorem AlphaRetarget.filterLe_same_m123D {Γ : BC.LftCtx} {F W : BC.LftSet}
    (μ : Option Lifetime) (h : BC.AlphaRetarget Γ F W) :
    BC.AlphaRetarget Γ (BC.LftSet.filterLe Γ μ F) (BC.LftSet.filterLe Γ μ W) :=
  BC.LftSet.filterLe_retarget h

theorem AlphaRetarget.insert_right_m123D {Γ : BC.LftCtx} {F W : BC.LftSet}
    (δ : Option Lifetime) (h : BC.AlphaRetarget Γ F W) : BC.AlphaRetarget Γ F (insert δ W) :=
  fun β hβ => (h β hβ).imp_right fun ⟨γ, hγ, hle⟩ => ⟨γ, Finset.mem_insert_of_mem hγ, hle⟩

theorem exists_values_m123D {n : Nat} {P : Nat → Value → Prop}
    (h : ∀ i, i < n → ∃ y, P i y) :
    ∃ ys : List Value, ∃ hlen : ys.length = n, ∀ i (hi : i < n), P i (ys[i]'(hlen ▸ hi)) := by
  classical
  refine ⟨List.ofFn fun i : Fin n => Classical.choose (h i.1 i.2), by simp, fun i hi => ?_⟩
  simp only [List.getElem_ofFn]
  exact Classical.choose_spec (h i hi)

theorem map_ofOpt_bind_m123D : ∀ (l : List (Option Lifetime)),
    List.map BC.LftVar.ofOpt l = (do let a ← l; pure (BC.LftVar.ofOpt a))
  | [] => rfl
  | a :: l => by
      rw [List.map_cons, map_ofOpt_bind_m123D l]
      simp [BC.LftVar.ofOpt]

/-! ## The realization predicate -/

/-- Proof-only (round m123D): **`v` realizes every erasure of its view**: for every index `W`
    at which `v` is well formed, every index `F` retargeting to `W` and every BC erasure `x` of
    `v.toBC` at `F`, a VGE of `v` at `W` has a view below `x` at `∅`. -/
def Value.VGEReal_m123D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (v : Value) : Prop :=
  ∀ (W F : BC.LftSet) (x : BC.Ty), v.WellFormed D Δ Γ W → v.HiddenLive Γ →
    BC.AlphaRetarget Γ F W → BC.SnapErasure D Γ F v.toBC x →
    ∃ v', Value.VGE_m123D D Δ Γ W v v' ∧ BC.Subtype D Δ.toBC Γ ∅ v'.toBC x

namespace Value.VGEReal_m123D

variable {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-- A value whose view admits only the trivial erasure. -/
theorem of_rigid {v : Value} (h : ∀ F x, BC.SnapErasure D Γ F v.toBC x → x = v.toBC) :
    Value.VGEReal_m123D D Δ Γ v := by
  intro W F x _ _ _ hE
  rw [h F x hE]
  exact ⟨v, .refl, .refl⟩

theorem lit {q : Option (SymbolicId × Bool)} {l : Literal} :
    Value.VGEReal_m123D D Δ Γ (.lit q l) := by
  refine of_rigid fun F x hE => ?_
  match q with
  | none =>
      simp only [Value.toBC] at hE ⊢
      exact BC.SnapErasure.inv_lit hE
  | some (s, false) =>
      simp only [Value.toBC] at hE ⊢
      exact BC.SnapErasure.inv_lit hE
  | some (s, true) =>
      simp only [Value.toBC] at hE ⊢
      exact BC.SnapErasure.inv_symbolic hE

theorem var {a : String} {w : Value} : Value.VGEReal_m123D D Δ Γ (.var a w) :=
  of_rigid fun F x hE => by
    simp only [Value.toBC] at hE ⊢
    cases hE with
    | refl => rfl

theorem shrBorrow {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty} :
    Value.VGEReal_m123D D Δ Γ (.shrBorrow ℓ α₀ τ₀ α τ) :=
  of_rigid fun F x hE => by
    simp only [Value.toBC] at hE ⊢
    exact BC.SnapErasure.inv_shrBorrow hE

theorem deadShrBorrow {α : Option Lifetime} {τ₀ τ : BC.Ty} {v? : Option Value} :
    Value.VGEReal_m123D D Δ Γ (.deadShrBorrow α τ₀ τ v?) :=
  of_rigid fun F x hE => by
    simp only [Value.toBC] at hE ⊢
    exact BC.SnapErasure.inv_shrBorrow hE

theorem bot {v? : Option Value} {τ : BC.Ty} : Value.VGEReal_m123D D Δ Γ (.bot v? τ) :=
  of_rigid fun F x hE => by
    simp only [Value.toBC] at hE ⊢
    exact BC.SnapErasure.inv_bot hE

theorem fnPtr {f : String} {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty} :
    Value.VGEReal_m123D D Δ Γ (.fnPtr f τs τ_fn τ_fn_0) := by
  intro W F x hwf _ _ hE
  simp only [Value.WellFormed] at hwf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, n', C', τs', τ', rfl⟩ := hwf
  simp only [Value.toBC] at hE
  rw [BC.SnapErasure.inv_fnPtr hE]
  exact ⟨_, .refl, by simp only [Value.toBC]; exact .refl⟩

/-! ### Stored views only -/

theorem mutLoan (hD : D.WellFormed) {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} : Value.VGEReal_m123D D Δ Γ (.mutLoan vis ℓ α₀ α τ_f τs) := by
  intro W F x hwf _ hre hE
  have hw := (hwf.weak hD).toBCWF
  simp only [Value.WellFormed] at hwf
  obtain ⟨-, hvis, hseq, -, -⟩ := hwf
  cases vis with
  | true =>
      simp only [Value.toBC] at hE hw
      obtain ⟨τ', rfl, hE'⟩ := BC.SnapErasure.inv_mutLoan (α := some α) hE
      obtain ⟨hse, hseq', hlast⟩ :=
        storedExt_m123D hD hseq (BC.Ty.WellFormed.mutLoan_iff.mp hw).1 hE' hre
      exact ⟨_, .mutLoan hse hseq' hvis, by simp only [Value.toBC, hlast]; exact .refl⟩
  | false =>
      simp only [Value.toBC] at hE hw
      obtain ⟨hse, hseq', hlast⟩ := storedExt_m123D hD hseq hw hE hre
      exact ⟨_, .mutLoan hse hseq' hvis, by simp only [Value.toBC, hlast]; exact .refl⟩

theorem cyclicMutLoan (hD : D.WellFormed) {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} :
    Value.VGEReal_m123D D Δ Γ (.cyclicMutLoan vis ℓ Α_c α τ_f τs) := by
  intro W F x hwf _ hre hE
  have hw := (hwf.weak hD).toBCWF
  simp only [Value.WellFormed] at hwf
  obtain ⟨hvis, -, hseq, -, -⟩ := hwf
  cases vis with
  | true =>
      simp only [Value.toBC] at hE hw
      obtain ⟨τ', rfl, hE'⟩ := BC.SnapErasure.inv_mutLoan hE
      obtain ⟨hse, hseq', hlast⟩ :=
        storedExt_m123D hD hseq (BC.Ty.WellFormed.mutLoan_iff.mp hw).1 hE' hre
      exact ⟨_, .cyclicMutLoan hse hseq' hvis, by simp only [Value.toBC, hlast]; exact .refl⟩
  | false =>
      simp only [Value.toBC] at hE hw
      obtain ⟨hse, hseq', hlast⟩ := storedExt_m123D hD hseq hw hE hre
      exact ⟨_, .cyclicMutLoan hse hseq' hvis, by simp only [Value.toBC, hlast]; exact .refl⟩

theorem cyclicResLoan (hD : D.WellFormed) {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {w : Value} :
    Value.VGEReal_m123D D Δ Γ (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w) := by
  intro W F x hwf _ hre hE
  have hw := (hwf.weak hD).toBCWF
  simp only [Value.WellFormed] at hwf
  obtain ⟨-, hvis, hseq, -⟩ := hwf
  cases vis with
  | true =>
      simp only [Value.toBC] at hE hw
      obtain ⟨τ', rfl, hE'⟩ := BC.SnapErasure.inv_mutLoan (α := some β) hE
      obtain ⟨hse, hseq', hlast⟩ :=
        storedExt_m123D hD hseq (BC.Ty.WellFormed.mutLoan_iff.mp hw).1 hE' hre
      exact ⟨_, .cyclicResLoan hse hseq' hvis, by simp only [Value.toBC, hlast]; exact .refl⟩
  | false =>
      simp only [Value.toBC] at hE hw
      obtain ⟨hse, hseq', hlast⟩ := storedExt_m123D hD hseq hw hE hre
      exact ⟨_, .cyclicResLoan hse hseq' hvis, by simp only [Value.toBC, hlast]; exact .refl⟩

theorem virtualMutLoan (hD : D.WellFormed) {α₀ α : Lifetime} {w : Value} {τ_f : BC.Ty}
    {τs : List BC.Ty} : Value.VGEReal_m123D D Δ Γ (.virtualMutLoan α₀ α w τ_f τs) := by
  intro W F x hwf _ hre hE
  have hw := (hwf.weak hD).toBCWF
  simp only [Value.WellFormed] at hwf
  obtain ⟨-, -, hty, hseq, hfg, -, -⟩ := hwf
  simp only [Value.toBC] at hE hw
  obtain ⟨τ', rfl, hE'⟩ := BC.SnapErasure.inv_mutLoan (α := some α) hE
  obtain ⟨hse, hseq', hlast⟩ :=
    storedExt_m123D hD hseq (BC.Ty.WellFormed.mutLoan_iff.mp hw).1 hE' hre
  exact ⟨_, .virtualMutLoan hse hseq' hty (hfg.mono_alpha (Finset.empty_subset W)),
    by simp only [Value.toBC, hlast]; exact .refl⟩

/-- The filter of an index below a dead lifetime is empty (round m531A: a copy of
    `filterLe_eq_empty_of_dead_m78A`, which lies above this file in the import order since round
    m531A re-rooted the VGE files below the walk). -/
theorem filterLe_eq_empty_of_dead_m531A {α : Option Lifetime} {Α : BC.LftSet}
    (hd : BC.LftDead Γ α) : BC.LftSet.filterLe Γ α Α = ∅ := by
  cases α with
  | none => rfl
  | some a =>
      rw [Finset.eq_empty_iff_forall_notMem]
      intro γ hγ
      have hdγ : BC.LftDead Γ γ := hd.leDead (BC.LftSet.le_of_mem_filterLe hγ)
      simp only [BC.LftSet.filterLe, Finset.mem_image, Finset.mem_filter] at hγ
      obtain ⟨g, ⟨hg, -⟩, rfl⟩ := hγ
      cases hdγ with
      | dead he hl =>
          cases he
          exact hl hg
      | emptyDead he => cases he

/-- An erasure below a dead lifetime is at `∅`. -/
theorem dead_sound (hD : D.WellFormed) {F : BC.LftSet} {α : Option Lifetime} {c c' : BC.Ty}
    (hd : BC.LftDead Γ α) (hE : BC.SnapErasure D Γ (BC.LftSet.filterLe Γ α F) c c')
    (hw : c.WellFormed D Δ.toBC) : BC.Subtype D Δ.toBC Γ ∅ c c' := by
  rw [filterLe_eq_empty_of_dead_m531A hd] at hE
  exact hE.sound hD hw

theorem deadMutBorrow (hD : D.WellFormed) {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    {v? : Option Value} :
    Value.VGEReal_m123D D Δ Γ (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?) := by
  intro W F x hwf _ _ hE
  have hw := (hwf.weak hD).toBCWF
  have hd : BC.LftDead Γ α := by
    cases v? with
    | none =>
        simp only [Value.WellFormed] at hwf
        exact hwf.2.1
    | some w =>
        simp only [Value.WellFormed] at hwf
        exact hwf.2.1
  simp only [Value.toBC] at hE hw
  obtain ⟨c', rfl, hE'⟩ := BC.SnapErasure.inv_mutBorrow hE
  exact ⟨_, .deadMutBorrow ⟨_, hE'⟩
      (dead_sound hD hd hE' (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1),
    by simp only [Value.toBC]; exact .refl⟩

theorem cyclicMutBorrow (hD : D.WellFormed) {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {w : Value} :
    Value.VGEReal_m123D D Δ Γ (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c w) := by
  intro W F x hwf _ _ hE
  have hw := (hwf.weak hD).toBCWF
  simp only [Value.WellFormed] at hwf
  obtain ⟨-, hd, -⟩ := hwf
  simp only [Value.toBC] at hE hw
  obtain ⟨c', rfl, hE'⟩ := BC.SnapErasure.inv_mutBorrow hE
  exact ⟨_, .cyclicMutBorrow ⟨_, hE'⟩
      (dead_sound hD hd hE' (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1),
    by simp only [Value.toBC]; exact .refl⟩

theorem pinnedMutBorrow (hD : D.WellFormed) {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {w : Value} :
    Value.VGEReal_m123D D Δ Γ (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c w) := by
  intro W F x hwf _ _ hE
  have hw := (hwf.weak hD).toBCWF
  simp only [Value.WellFormed] at hwf
  obtain ⟨-, -, -, -, -, -, hd⟩ := hwf
  simp only [Value.toBC] at hE hw
  obtain ⟨c', rfl, hE'⟩ := BC.SnapErasure.inv_mutBorrow hE
  exact ⟨_, .pinnedMutBorrow ⟨_, hE'⟩
      (dead_sound hD hd hE' (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1),
    by simp only [Value.toBC]; exact .refl⟩

theorem resBorrow (hD : D.WellFormed) {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Ty} {τs : List BC.Ty} :
    Value.VGEReal_m123D D Δ Γ (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) := by
  intro W F x hwf _ hre hE
  have hw := (hwf.weak hD).toBCWF
  simp only [Value.WellFormed] at hwf
  obtain ⟨-, hββ₀, -, hres, hseq, -⟩ := hwf
  have hre' := BC.AlphaRetarget.filterLe_m117C hre hββ₀
  cases res with
  | true =>
      simp only [Value.toBC] at hE hw
      obtain ⟨p', rfl, hE'⟩ := BC.SnapErasure.inv_resBorrow (α := some α) hE
      obtain ⟨hse, hseq', hlast⟩ :=
        storedExt_m123D hD hseq (BC.Ty.WellFormed.resBorrow_iff.mp hw).2.1 hE' hre'
      exact ⟨_, .resBorrow hse hseq' hres, by simp only [Value.toBC, hlast]; exact .refl⟩
  | false =>
      simp only [Value.toBC] at hE hw
      obtain ⟨c', rfl, hE'⟩ := BC.SnapErasure.inv_mutBorrow hE
      obtain ⟨hse, hseq', hlast⟩ :=
        storedExt_m123D hD hseq (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 hE' hre'
      exact ⟨_, .resBorrow hse hseq' hres, by simp only [Value.toBC, hlast]; exact .refl⟩

theorem cyclicResBorrow (hD : D.WellFormed) {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Ty} {τs : List BC.Ty} :
    Value.VGEReal_m123D D Δ Γ (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) := by
  intro W F x hwf _ hre hE
  have hw := (hwf.weak hD).toBCWF
  simp only [Value.WellFormed] at hwf
  obtain ⟨hββ₀, -, -, -, hseq, -⟩ := hwf
  simp only [Value.toBC] at hE hw
  obtain ⟨c', rfl, hE'⟩ := BC.SnapErasure.inv_mutBorrow hE
  obtain ⟨hse, hseq', hlast⟩ := storedExt_m123D hD hseq
    (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 hE' (BC.AlphaRetarget.filterLe_m117C hre hββ₀)
  exact ⟨_, .cyclicResBorrow hse hseq', by simp only [Value.toBC, hlast]; exact .refl⟩

theorem activatedResBorrow (hD : D.WellFormed) {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
    {w : Value} : Value.VGEReal_m123D D Δ Γ (.activatedResBorrow α τ_p β τ_f w) := by
  intro W F x hwf _ hre hE
  have hw := (hwf.weak hD).toBCWF
  simp only [Value.WellFormed] at hwf
  obtain ⟨-, -, hty⟩ := hwf
  simp only [Value.toBC] at hE hw
  obtain ⟨p', rfl, hE'⟩ := BC.SnapErasure.inv_resBorrow hE
  have hwp := (BC.Ty.WellFormed.resBorrow_iff.mp hw).2.1
  have hpW : BC.Subtype D Δ.toBC Γ (BC.LftSet.filterLe Γ β W) τ_p p' :=
    (hE'.sound hD hwp).retarget_alpha (AlphaRetarget.filterLe_same_m123D β hre)
  exact ⟨_, .activatedResBorrow ⟨_, hE'⟩ ((hE.sound hD hw).retarget_alpha hre)
      (.trans hty (.mutBorrow rfl rfl .refl .refl hpW)),
    by simp only [Value.toBC]; exact .refl⟩

theorem activatedResLoan (hD : D.WellFormed) {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty}
    {w : Value} : Value.VGEReal_m123D D Δ Γ (.activatedResLoan α τ_p τ_c β τ_f w) := by
  intro W F x hwf _ hre hE
  have hw := (hwf.weak hD).toBCWF
  simp only [Value.WellFormed] at hwf
  obtain ⟨hd, -, -, hty⟩ := hwf
  simp only [Value.toBC] at hE hw
  obtain ⟨c', f', rfl, hc, hf⟩ := BC.SnapErasure.inv_resLoan hE
  obtain ⟨-, -, -, -, hwf', -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hw
  have hfW : BC.Subtype D Δ.toBC Γ W τ_f f' := (hf.sound hD hwf').retarget_alpha hre
  exact ⟨_, .activatedResLoan ⟨_, hc⟩ ⟨_, hf⟩ ((hE.sound hD hw).retarget_alpha hre) hd
      (.trans hty (.mutLoan rfl rfl .refl hfW)),
    by simp only [Value.toBC]; exact .refl⟩

/-! ### One child -/

theorem _root_.BorrowCheck.LLBCA.Value.HiddenLive.sub_m123D {v w : Value}
    (h : v.HiddenLive Γ) (hsub : ∀ η, η ∈ w.hidden → η ∈ v.hidden) : w.HiddenLive Γ :=
  fun η hη => h η (hsub η hη)

theorem mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (ih : Value.VGEReal_m123D D Δ Γ w) :
    Value.VGEReal_m123D D Δ Γ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  intro W F x hwf hHL hre hE
  simp only [Value.WellFormed] at hwf
  obtain ⟨hαα₀, -, -, hwfw, -⟩ := hwf
  simp only [Value.toBC] at hE
  obtain ⟨c', rfl, hE'⟩ := BC.SnapErasure.inv_mutBorrow hE
  obtain ⟨w', hv, hle⟩ := ih _ _ c' hwfw
    (hHL.sub_m123D fun η hη => by simp only [Value.hidden]; exact hη)
    (BC.AlphaRetarget.filterLe_m117C hre hαα₀) hE'
  exact ⟨_, .mutBorrow hv, by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl .refl .refl (by simpa using hle)⟩

theorem fakeMutLoan {α : Option Lifetime} {w : Value} (ih : Value.VGEReal_m123D D Δ Γ w) :
    Value.VGEReal_m123D D Δ Γ (.fakeMutLoan α w) := by
  intro W F x hwf hHL hre hE
  simp only [Value.WellFormed] at hwf
  simp only [Value.toBC] at hE
  obtain ⟨τ', rfl, hE'⟩ := BC.SnapErasure.inv_mutLoan hE
  obtain ⟨w', hv, hle⟩ := ih _ _ τ' hwf
    (hHL.sub_m123D fun η hη => by simp only [Value.hidden]; exact hη) hre hE'
  exact ⟨_, .fakeMutLoan hv, by
    simp only [Value.toBC]
    exact .mutLoan rfl rfl .refl hle⟩

theorem box {w : Value} (ih : Value.VGEReal_m123D D Δ Γ w) :
    Value.VGEReal_m123D D Δ Γ (.box w) := by
  intro W F x hwf hHL hre hE
  simp only [Value.WellFormed] at hwf
  simp only [Value.toBC] at hE
  obtain ⟨τ', rfl, hE'⟩ := BC.SnapErasure.inv_box hE
  obtain ⟨w', hv, hle⟩ := ih _ _ τ' hwf
    (hHL.sub_m123D fun η hη => by simp only [Value.hidden]; exact hη) hre hE'
  exact ⟨_, .box hv, by
    simp only [Value.toBC]
    exact .box rfl rfl hle⟩

/-- **The shared loan: kept, or hidden when its lifetime is subsumed (live) at the index**; a
    dropped loan of a dead lifetime is kept visible (BC drops it at `∅` by
    Subtype-SharedLoan-Dead-Left). -/
theorem shrLoan {vis : Bool} {ℓ : LoanId} {δ : Option Lifetime} {w : Value}
    (ih : Value.VGEReal_m123D D Δ Γ w) : Value.VGEReal_m123D D Δ Γ (.shrLoan vis ℓ δ w) := by
  intro W F x hwf hHL hre hE
  have hHLw : w.HiddenLive Γ := hHL.sub_m123D fun η hη => by simp only [Value.hidden]; exact hη
  simp only [Value.WellFormed] at hwf
  obtain ⟨hvis, hwfw⟩ := hwf
  cases vis with
  | true =>
      simp only [↓reduceIte] at hwfw
      simp only [Value.toBC] at hE
      have hcong : ∀ {w' : Value}, Value.VGE_m123D D Δ Γ (insert δ W) w w' →
          Value.VGE_m123D D Δ Γ W (.shrLoan true ℓ δ w) (.shrLoan true ℓ δ w') :=
        fun hv => .shrLoan (fun h => by cases h) (by simpa using hv)
      rcases BC.SnapErasure.inv_shrLoan hE with ⟨τ', rfl, hE'⟩ | ⟨hsub, hE'⟩
      · obtain ⟨w', hv, hle⟩ := ih _ _ τ' hwfw hHLw
          (AlphaRetarget.insert_right_m123D δ hre) hE'
        exact ⟨_, hcong hv, by
          simp only [Value.toBC]
          exact .shrLoan rfl rfl .refl (hle.mono_alpha (Finset.empty_subset _))⟩
      · by_cases hd : BC.LftDead Γ δ
        · obtain ⟨w', hv, hle⟩ := ih _ _ x hwfw hHLw
            (AlphaRetarget.insert_right_m123D δ hre) hE'
          exact ⟨_, hcong hv, by
            simp only [Value.toBC]
            exact .shrLoanDeadLeft rfl (by decide) hd hle⟩
        · obtain ⟨γ, hγ, hδγ⟩ := hsub
          have hγd : ¬ BC.LftDead Γ γ := fun h => hd (h.leDead hδγ)
          obtain ⟨γ', hγ', hγγ'⟩ := (hre γ hγ).resolve_left hγd
          have hδγ' : BC.LftLe Γ δ γ' := .trans hδγ hγγ'
          have hγ'd : ¬ BC.LftDead Γ γ' := fun h => hd (h.leDead hδγ')
          have hwfW : w.WellFormed D Δ Γ W :=
            hwfw.retarget (fun β hβ => by
              rcases Finset.mem_insert.mp hβ with rfl | hβ
              · exact .inr ⟨γ', hγ', hδγ'⟩
              · exact .inr ⟨β, hβ, .refl⟩) hHLw
          obtain ⟨w', hv, hle⟩ := ih _ _ x hwfW hHLw hre hE'
          exact ⟨_, .hide ⟨γ', hγ', hδγ', hγ'd⟩ hv, by simpa [Value.toBC] using hle⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hwfw
      simp only [Value.toBC] at hE
      obtain ⟨w', hv, hle⟩ := ih _ _ x hwfw hHLw hre hE
      have hvis' : false = false → BC.LftDead Γ δ ∨ ∃ γ ∈ W, BC.LftLe Γ δ γ := fun _ => by
        rcases hvis rfl with ⟨h, -⟩ | ⟨γ, hγ, hle', -⟩
        · cases h
        · exact .inr ⟨γ, hγ, hle'⟩
      exact ⟨_, .shrLoan hvis' (by simpa using hv), by simpa [Value.toBC] using hle⟩

theorem resLoan (hD : D.WellFormed) {res : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {w : Value} {vis : Bool} {τs : List BC.Ty}
    (ih : Value.VGEReal_m123D D Δ Γ w) :
    Value.VGEReal_m123D D Δ Γ (.resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs) := by
  intro W F x hwf hHL hre hE
  have hw := (hwf.weak hD).toBCWF
  simp only [Value.WellFormed] at hwf
  obtain ⟨hαα₀, -, -, hwfw, -, -, hseq, hres, hvis, -⟩ := hwf
  cases res with
  | true =>
      simp only [Value.toBC] at hE hw
      obtain ⟨c', f', rfl, hc, hf⟩ := BC.SnapErasure.inv_resLoan hE
      obtain ⟨-, -, -, -, hwf', -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hw
      obtain ⟨hse, hseq', hlast⟩ := storedExt_m123D hD hseq hwf' hf hre
      obtain ⟨w', hv, hle⟩ := ih _ _ c' hwfw
        (hHL.sub_m123D fun η hη => by simp only [Value.hidden]; exact hη)
        (BC.AlphaRetarget.filterLe_m117C hre hαα₀) hc
      exact ⟨_, .resLoan hv hse hseq' (fun h => by cases h) (fun h => by cases h)
          (fun h => by cases h) hvis, by
        simp only [Value.toBC, hlast]
        exact .resLoan rfl rfl .refl .refl .refl (by simpa using hle) .refl⟩
  | false =>
      obtain ⟨hd, hty, hfg⟩ := hres rfl
      cases vis with
      | true =>
          simp only [Value.toBC] at hE hw
          obtain ⟨τ', rfl, hE'⟩ := BC.SnapErasure.inv_mutLoan hE
          obtain ⟨hse, hseq', hlast⟩ :=
            storedExt_m123D hD hseq (BC.Ty.WellFormed.mutLoan_iff.mp hw).1 hE' hre
          exact ⟨_, .resLoan .refl hse hseq' (fun _ => hd) (fun _ => hfg) (fun _ => hty) hvis,
            by simp only [Value.toBC, hlast]; exact .refl⟩
      | false =>
          simp only [Value.toBC] at hE hw
          obtain ⟨hse, hseq', hlast⟩ := storedExt_m123D hD hseq hw hE hre
          exact ⟨_, .resLoan .refl hse hseq' (fun _ => hd) (fun _ => hfg) (fun _ => hty) hvis,
            by simp only [Value.toBC, hlast]; exact .refl⟩

theorem ifThenElse (hD : D.WellFormed) {s : SymbolicId} {b : Bool} {w : Value}
    {τ_i_0 τ : BC.Ty} (ih : Value.VGEReal_m123D D Δ Γ w) :
    Value.VGEReal_m123D D Δ Γ (.ifThenElse s b w τ_i_0 τ) := by
  intro W F x hwf hHL hre hE
  simp only [Value.WellFormed] at hwf
  obtain ⟨hwfw, hwτ, -⟩ := hwf
  have hHLw : w.HiddenLive Γ := hHL.sub_m123D fun η hη => by simp only [Value.hidden]; exact hη
  cases b with
  | true =>
      simp only [Value.toBC, ↓reduceIte] at hE
      obtain ⟨c', τ', rfl, hc, hτ⟩ := BC.SnapErasure.inv_ifThenElse hE
      obtain ⟨w', hv, hle⟩ := ih _ _ c' hwfw hHLw hre hc
      exact ⟨_, .ifThenElse hv ⟨_, hτ⟩ ((hτ.sound hD hwτ).retarget_alpha hre), by
        simp only [Value.toBC, ↓reduceIte]
        exact .ifThenElse rfl rfl hle .refl⟩
  | false =>
      simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte] at hE
      obtain ⟨τ', c', rfl, hτ, hc⟩ := BC.SnapErasure.inv_ifThenElse hE
      obtain ⟨w', hv, hle⟩ := ih _ _ c' hwfw hHLw hre hc
      exact ⟨_, .ifThenElse hv ⟨_, hτ⟩ ((hτ.sound hD hwτ).retarget_alpha hre), by
        simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
        exact .ifThenElse rfl rfl .refl hle⟩

/-! ### Lists of children -/

/-- The fields / components realized one by one. -/
theorem fields {vs : List Value} {W : BC.LftSet} (ys₀ : List BC.Ty)
    (hlen : vs.length = ys₀.length)
    (hreal : ∀ i (hi : i < vs.length), ∃ w', Value.VGE_m123D D Δ Γ W vs[i] w' ∧
      BC.Subtype D Δ.toBC Γ ∅ w'.toBC ys₀[i]) :
    ∃ (vs' : List Value) (hlen' : vs.length = vs'.length),
      (∀ i (hi : i < vs.length), Value.VGE_m123D D Δ Γ W vs[i] vs'[i]) ∧
      ∃ hlen'' : (vs'.map Value.toBC).length = ys₀.length,
        ∀ k (hk : k < (vs'.map Value.toBC).length),
          BC.Subtype D Δ.toBC Γ ∅ (vs'.map Value.toBC)[k] ys₀[k] := by
  obtain ⟨vs', hl, hP⟩ := exists_values_m123D (n := vs.length)
    (P := fun i y => ∀ (hi : i < vs.length) (hi' : i < ys₀.length),
      Value.VGE_m123D D Δ Γ W vs[i] y ∧ BC.Subtype D Δ.toBC Γ ∅ y.toBC ys₀[i])
    fun i hi => by
      obtain ⟨w', hv, hle⟩ := hreal i hi
      exact ⟨w', fun _ _ => ⟨hv, hle⟩⟩
  refine ⟨vs', hl.symm, fun i hi => (hP i hi hi (by omega)).1, by simp [hl, hlen],
    fun k hk => ?_⟩
  simp only [List.length_map] at hk
  simp only [List.getElem_map]
  exact (hP k (by omega) (by omega) (by omega)).2

theorem tuple {vs : List Value} (ih : ∀ i (hi : i < vs.length), Value.VGEReal_m123D D Δ Γ vs[i]) :
    Value.VGEReal_m123D D Δ Γ (.tuple vs) := by
  intro W F x hwf hHL hre hE
  simp only [Value.WellFormed] at hwf
  simp only [Value.toBC] at hE
  obtain ⟨xs', rfl, hlen, hpt⟩ := BC.SnapErasure.inv_tuple hE
  simp only [List.length_map] at hlen
  obtain ⟨vs', hl', hv, hl'', hle⟩ := fields xs' hlen fun i hi => by
    have hEi := hpt i (by simp; omega)
    simp only [List.getElem_map] at hEi
    exact ih i hi W F _ (hwf.get i hi)
      (hHL.sub_m123D fun η hη => by
        simp only [Value.hidden]
        exact Values.hidden_mem_m123D hi hη) hre hEi
  exact ⟨_, .tuple hl' hv, by
    simp only [Value.toBC]
    exact .tuple rfl rfl hl'' hle⟩

/-- **The ADT**: a constructor value is realized field by field; a folded structure whose erasure
    unfolds it is unfolded IN PLACE, each field realizing (guided erasure at the value's index)
    the erased declared field type. -/
theorem adt (hD : D.WellFormed) {T : String} {n : Nat} {cons : Bool} {αs? : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (ih : ∀ i (hi : i < vs.length), Value.VGEReal_m123D D Δ Γ vs[i]) :
    Value.VGEReal_m123D D Δ Γ (.adt T n cons αs? τs vs ηs ζ φ) := by
  intro W F x hwf hHL hre hE
  have hw := (hwf.weak hD).toBCWF
  have hHLi : ∀ i (hi : i < vs.length), vs[i].HiddenLive Γ := fun i hi =>
    hHL.sub_m123D fun η hη => by
      simp only [Value.hidden, List.mem_append]
      exact .inr (Values.hidden_mem_m123D hi hη)
  cases cons with
  | true =>
      simp only [Value.WellFormed] at hwf
      obtain ⟨T_d, -, hiff, -, -, -, hct, -, -, -, -, hvs, -⟩ := hwf
      obtain ⟨rfl, rfl, rfl⟩ := hct trivial
      obtain rfl : αs? = none := hiff.mp trivial
      simp only [Value.toBC] at hE
      obtain ⟨υs', rfl, hlen, hpt⟩ := BC.SnapErasure.inv_cons hE
      simp only [List.length_map] at hlen
      obtain ⟨vs', hl', hv, hl'', hle⟩ := fields υs' hlen fun i hi => by
        have hEi := hpt i (by simp; omega)
        simp only [List.getElem_map] at hEi
        exact ih i hi W F _ (hvs.get i hi) (hHLi i hi) hre hEi
      exact ⟨_, .cons hl' hv, by
        simp only [Value.toBC]
        exact .cons rfl rfl rfl (fun _ _ => BC.Compat.reflOld rfl) hl'' hle⟩
  | false =>
      cases αs? with
      | none =>
          simp only [Value.WellFormed] at hwf
          obtain ⟨T_d, -, hiff, -⟩ := hwf
          cases hiff.mpr trivial
      | some h =>
          obtain ⟨αs, θ₀⟩ := h
          have hco : BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs =
              (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC := by
            simp only [Value.toBC]
            congr 1
            exact map_ofOpt_bind_m123D αs
          rw [← hco] at hE hw
          rcases BC.SnapErasure.inv_adt (αs := αs) hE with rfl | hun
          · exact ⟨_, .refl, by rw [← hco]; exact .refl⟩
          obtain ⟨T_d', υs, hT', hone, hex, -, rfl, hlenυ, hpt⟩ := hun
          simp only [Value.WellFormed] at hwf
          obtain ⟨T_d, hT, -, -, -, hn, -, hcf, hl, -, hfty, hvs, -⟩ := hwf
          have hTT := hT.unique hT'
          subst hTT
          obtain rfl : n = 0 := by omega
          obtain ⟨hηl, -, hζη⟩ := hcf trivial
          rw [hex] at hηl
          obtain rfl : ηs = [] := List.eq_nil_of_length_eq_zero hηl
          obtain rfl : ζ = none := by
            by_contra hζ
            exact hζη hζ rfl
          simp only [Option.map_some, Option.getD_some, List.map_nil, Bool.false_eq_true,
            ↓reduceIte] at hl hfty
          have hrep := BC.TypeDecl.fieldTypesExists_replicate_none T_d 0 αs τs 0
          simp only [List.replicate_zero] at hrep
          rw [hrep] at hl
          simp only [hrep] at hfty
          have hfw := BC.TypeDecl.fieldTypes_wellFormed (n := 0) hD hT hw
          obtain ⟨vs', hl', hv, hl'', hle⟩ := fields (vs := vs) υs (by omega) fun k hk => by
            have hfk : BC.Subtype D Δ.toBC Γ W vs[k].toBC υs[k] :=
              .trans (hfty trivial k hk (by omega))
                (((hpt k (by omega)).sound hD (hfw k (by omega))).retarget_alpha hre)
            obtain ⟨e, he, hle⟩ := hfk.guidedErasure_self hD
              (((hvs.get k hk).weak hD).toBCWF)
            obtain ⟨w', hv, hle'⟩ := ih k hk W W e (hvs.get k hk) (hHLi k hk)
              BC.AlphaRetarget.same he
            exact ⟨w', hv, .trans hle' hle⟩
          have hcons : BC.Subtype D Δ.toBC Γ ∅ (Value.adt T 0 true none τs vs' [] none false).toBC
              (.cons T 0 τs υs) := by
            simp only [Value.toBC]
            exact .cons rfl rfl rfl (fun _ _ => BC.Compat.reflOld rfl) hl'' hle
          /- round m126D: the unfolded view is below the folded one at `∅` (the erasure of the
             folded view is below it at every index, `BC.SnapErasure.le`) -/
          have hdown : BC.Subtype D Δ.toBC Γ ∅ (Value.adt T 0 true none τs vs' [] none false).toBC
              (Value.adt T 0 false (some (αs, θ₀)) τs vs [] none φ).toBC := by
            rw [← hco]
            exact .trans hcons (hE.le hD hw Γ ∅)
          exact ⟨_, .unfold hl' ⟨T_d, hT, hex⟩ hv hdown, hcons⟩

/-- **The set of variants** (round m637A): the fields of the actual constructor are realized one
    by one (as a constructor value's); the other variants are moved to their erasure (BC's
    `Subtype-Variants` at the index, the erasure being sound and retargeting), so the realized view
    differs from the erasure only at the actual constructor. -/
theorem variants (hD : D.WellFormed) {T : String} {n : Nat} {τs : List BC.Ty}
    {vs : List Value} {V : List (Option (List BC.Ty))}
    (ih : ∀ i (hi : i < vs.length), Value.VGEReal_m123D D Δ Γ vs[i]) :
    Value.VGEReal_m123D D Δ Γ (.variants T n τs vs V) := by
  intro W F x hwf hHL hre hE
  have hw := (hwf.weak hD).toBCWF
  have hHLi : ∀ i (hi : i < vs.length), vs[i].HiddenLive Γ := fun i hi =>
    hHL.sub_m123D fun η hη => by
      simp only [Value.hidden]
      exact Values.hidden_mem_m123D hi hη
  simp only [Value.WellFormed] at hwf
  obtain ⟨hnone, ⟨T_d, hd, hn, -, -⟩, hvs⟩ := hwf
  simp only [Value.toBC] at hE hw
  obtain ⟨-, ⟨T_d', hd', hτ, hctors, -, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hw.toL
  obtain rfl := hd.unique hd'
  rw [List.length_set] at hctors
  have hnV : n < V.length := by omega
  obtain ⟨V₂, rfl, hlenV₂, hnone₂, hlens₂, hpt₂⟩ := BC.SnapErasure.inv_variants hE
  rw [List.length_set] at hlenV₂
  have hnV₂ : n < V₂.length := by omega
  have hself : BC.Variants.lookup (V.set n (some (vs.map Value.toBC))) n =
      some (vs.map Value.toBC) := BC.Variants.lookup_set_self hnV
  have hne : ∀ m μs, BC.Variants.lookup V m = some μs → m ≠ n := fun m μs h hm => by
    subst hm
    rw [hnone] at h
    cases h
  obtain ⟨υs', hυs'⟩ : ∃ υs', BC.Variants.lookup V₂ n = some υs' := by
    cases h : BC.Variants.lookup V₂ n with
    | none =>
        have h' := (hnone₂ n).mpr h
        rw [hself] at h'
        cases h'
    | some υs' => exact ⟨υs', rfl⟩
  have hlenυ : vs.length = υs'.length := by
    simpa using hlens₂ n _ _ hself hυs'
  /- the fields of the actual constructor, realized one by one -/
  obtain ⟨vs', hl', hv, hl'', hle⟩ := fields υs' hlenυ fun i hi => by
    have hEi := hpt₂ n _ _ hself hυs' i (by rw [List.length_map]; exact hi) (by omega)
    simp only [List.getElem_map] at hEi
    exact ih i hi W F _ (hvs.get i hi) (hHLi i hi) hre hEi
  /- the other variants, moved to the erasure (the actual constructor taken out) -/
  have hErase : BC.SnapErasure D Γ F (.variants T τs V) (.variants T τs (V₂.set n none)) := by
    refine .variants (by rw [List.length_set]; exact hlenV₂) (fun m => ?_)
      (fun m μs μs' h h' => ?_) (fun m μs μs' h h' => ?_)
    · by_cases hm : m = n
      · subst hm
        rw [BC.Variants.lookup_set_self hnV₂]
        exact ⟨fun _ => rfl, fun _ => hnone⟩
      · have := hnone₂ m
        rw [BC.Variants.lookup_set_ne hm] at this ⊢
        exact this
    · have hm := hne m μs h
      rw [BC.Variants.lookup_set_ne hm] at h'
      exact hlens₂ m μs μs' (by rw [BC.Variants.lookup_set_ne hm]; exact h) h'
    · have hm := hne m μs h
      rw [BC.Variants.lookup_set_ne hm] at h'
      exact hpt₂ m μs μs' (by rw [BC.Variants.lookup_set_ne hm]; exact h) h'
  have hptW : ∀ m μs μs', BC.Variants.lookup V m = some μs →
      BC.Variants.lookup (V₂.set n none) m = some μs' →
      ∀ l (hl : l < μs.length) (hl' : l < μs'.length),
        BC.Subtype D Δ.toBC Γ W μs[l] μs'[l] := by
    intro m μs μs' h h' l hl hl'
    have hm := hne m μs h
    rw [BC.Variants.lookup_set_ne hm] at h'
    have hmV : BC.Variants.lookup (V.set n (some (vs.map Value.toBC))) m = some μs := by
      rw [BC.Variants.lookup_set_ne hm]
      exact h
    exact ((hpt₂ m μs μs' hmV h' l hl hl').sound hD
      (hw.variants_inv.2 m μs hmV l hl)).retarget_alpha hre
  /- the realized view is below the erasure at `∅`: only the actual constructor differs -/
  have hnn : ∀ m μs', BC.Variants.lookup (V₂.set n (some (vs'.map Value.toBC))) m = none →
      BC.Variants.lookup V₂ m = some μs' → False := by
    intro m μs' h h'
    by_cases hm : m = n
    · subst hm
      rw [BC.Variants.lookup_set_self hnV₂] at h
      cases h
    · rw [BC.Variants.lookup_set_ne hm, h'] at h
      cases h
  refine ⟨.variants T n τs vs' (V₂.set n none),
    .variants hl' hv ⟨F, hErase⟩ hptW ⟨hnone, T_d, hd, hτ.symm, hctors.symm⟩, ?_⟩
  simp only [Value.toBC, List.set_set]
  refine .variants rfl rfl hd rfl hτ.symm (fun _ _ => BC.Compat.reflOld rfl)
    (by rw [List.length_set]) (by omega) (fun m hm => ?_) (fun m μs μs' h => ?_)
    (fun m μs μs' h => ?_) rfl (fun m μs' h => (hnn m μs' h.1 h.2).elim)
    (fun m μs' h => (hnn m μs' h.1 h.2).elim)
  · by_cases hmn : m = n
    · subst hmn
      rw [hυs']
      exact Option.some_ne_none _
    · rw [BC.Variants.lookup_set_ne hmn] at hm
      exact hm
  · obtain ⟨h₁, h₂⟩ := h
    by_cases hmn : m = n
    · subst hmn
      rw [BC.Variants.lookup_set_self hnV₂] at h₁
      rw [hυs'] at h₂
      obtain rfl := Option.some.inj h₁
      obtain rfl := Option.some.inj h₂
      exact hl''
    · rw [BC.Variants.lookup_set_ne hmn, h₂] at h₁
      obtain rfl := Option.some.inj h₁
      rfl
  · obtain ⟨h₁, h₂⟩ := h
    intro k hk hk'
    by_cases hmn : m = n
    · subst hmn
      rw [BC.Variants.lookup_set_self hnV₂] at h₁
      rw [hυs'] at h₂
      obtain rfl := Option.some.inj h₁
      obtain rfl := Option.some.inj h₂
      exact hle k hk
    · rw [BC.Variants.lookup_set_ne hmn, h₂] at h₁
      obtain rfl := Option.some.inj h₁
      exact .refl

/-! ## Totality -/

theorem of_fuel (hD : D.WellFormed) :
    ∀ (n : Nat) (v : Value), sizeOf v < n → Value.VGEReal_m123D D Δ Γ v
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, v, h => by
      cases v with
      | lit q l => exact lit
      | var a w => exact var
      | tuple vs =>
          refine tuple fun i hi => of_fuel hD n _ ?_
          have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          simp only [Value.tuple.sizeOf_spec] at h
          omega
      | mutLoan vis ℓ α₀ α τ_f τs => exact mutLoan hD
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          refine mutBorrow (of_fuel hD n w ?_)
          simp only [Value.mutBorrow.sizeOf_spec] at h
          omega
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v? => exact deadMutBorrow hD
      | cyclicMutLoan vis ℓ Α_c α τ_f τs => exact cyclicMutLoan hD
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c w => exact cyclicMutBorrow hD
      | pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c w => exact pinnedMutBorrow hD
      | virtualMutLoan α₀ α w τ_f τs => exact virtualMutLoan hD
      | fakeMutLoan α w =>
          refine fakeMutLoan (of_fuel hD n w ?_)
          simp only [Value.fakeMutLoan.sizeOf_spec] at h
          omega
      | shrLoan vis ℓ δ w =>
          refine shrLoan (of_fuel hD n w ?_)
          simp only [Value.shrLoan.sizeOf_spec] at h
          omega
      | shrBorrow ℓ α₀ τ₀ α τ => exact shrBorrow
      | deadShrBorrow α τ₀ τ v? => exact deadShrBorrow
      | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f => exact resBorrow hD
      | activatedResBorrow α τ_p β τ_f w => exact activatedResBorrow hD
      | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs => exact cyclicResBorrow hD
      | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
          refine resLoan hD (of_fuel hD n w ?_)
          simp only [Value.resLoan.sizeOf_spec] at h
          omega
      | activatedResLoan α τ_p τ_c β τ_f w => exact activatedResLoan hD
      | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w => exact cyclicResLoan hD
      | box w =>
          refine box (of_fuel hD n w ?_)
          simp only [Value.box.sizeOf_spec] at h
          omega
      | adt T k cons αs? τs vs ηs ζ φ =>
          refine adt hD fun i hi => of_fuel hD n _ ?_
          have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          simp only [Value.adt.sizeOf_spec] at h
          omega
      | variants T k τs vs V =>
          refine variants hD fun i hi => of_fuel hD n _ ?_
          have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          simp only [Value.variants.sizeOf_spec] at h
          omega
      | bot v? τ => exact bot
      | fnPtr f τs τ_fn τ_fn_0 => exact fnPtr
      | ifThenElse s b w τ_i_0 τ =>
          refine ifThenElse hD (of_fuel hD n w ?_)
          simp only [Value.ifThenElse.sizeOf_spec] at h
          omega

end Value.VGEReal_m123D

/-- **VGE realizes every guided erasure** (round m123D, proved): for a well-formed value `v` at
    the index `W` (hidden lifetimes live) and a BC erasure `x` of its view at an index `F`
    retargeting to `W`, there is a VGE `Γ, W ⊢ v ⇝ v'` whose view is below `x` at `∅`. -/
theorem Value.vgeReal_m123D (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx} (v : Value) :
    Value.VGEReal_m123D D Δ Γ v :=
  Value.VGEReal_m123D.of_fuel hD (sizeOf v + 1) v (Nat.lt_succ_self _)

/-- **The guided form** (round m123D, proved): a well-formed value whose view is below `t` at its
    own index has a VGE whose view is below `t` at `∅` (guided erasure of the view, then
    `Value.vgeReal_m123D`). -/
theorem Value.vgeGuided_m123D (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {W : BC.LftSet} {v : Value} {t : BC.Ty} (hwf : v.WellFormed D Δ Γ W)
    (hHL : v.HiddenLive Γ) (hsub : BC.Subtype D Δ.toBC Γ W v.toBC t) :
    ∃ v', Value.VGE_m123D D Δ Γ W v v' ∧ BC.Subtype D Δ.toBC Γ ∅ v'.toBC t := by
  obtain ⟨e, hE, hle⟩ := hsub.guidedErasure_self hD ((hwf.weak hD).toBCWF)
  obtain ⟨v', hv, hle'⟩ := Value.vgeReal_m123D hD v W W e hwf hHL BC.AlphaRetarget.same hE
  exact ⟨v', hv, .trans hle' hle⟩

end BorrowCheck.LLBCA

end
