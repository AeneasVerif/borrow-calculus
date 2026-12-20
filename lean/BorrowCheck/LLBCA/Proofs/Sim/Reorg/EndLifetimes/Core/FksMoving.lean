module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksLower
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViews

/-!
# O1 across the moving constructors of `ReorgEnd` (round 32)

`reports/bc3-inv-walk2.md` §4.2: the outer-view kill-steps `Env.OuterViewKillStepsAt` across the
ten moving constructors of `DirectReorgEnd` (the content of `hmove`). Each twin follows the
MutableBorrow-Kill pattern (`Env.OuterViewKillStepsAt.mutBorrowKill`): every write lowers the BC
view at its path (K2/K3, `Env.OuterViewKillStepsAt.write_giveBack`), so the subjects above and
beside it keep their forms; the subjects of the written value (the landed borrows K4, and the
borrows moved below a cyclic or activated node, K4e) are the premise `hland`, vacuous when the
written value holds no mutable borrow. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Ξ : BC.LftCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
  {H : Lifetime → Prop}

/-- Proof-only: **the subjects of a written value have their outer-view kill-steps** (the premise
    `hin` of `Env.OuterViewKillStepsAt.write_giveBack`, for the write of `nv` at `π` from `Ω` to
    `Ω'`). -/
def Env.LandedForms (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Ξ : BC.LftCtx) (X : List Lifetime)
    (Ω Ω' : Env) (π : Path) (nv : Value) : Prop :=
  ∀ (S : PathElems) ℓ α₀ a τ_p_0 τ_p w, Read nv S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    ¬ Ω'.VisiblePath (π ++ S) → Ω.OutsideCurFrame π → α₀ ∉ X → a ∉ X →
    (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) → HasType D Δ (Ξ.killOpt (some a)) ∅ w τ_p

/-- Proof-only: `v` holds no mutable borrow with a view. -/
def Value.NoViewMB (v : Value) : Prop :=
  ∀ (S : PathElems) ℓ α₀ a τ_p_0 τ_p w, ¬ Read v S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)

theorem Value.NoViewMB.landedForms {X : List Lifetime} {π : Path} {nv : Value}
    (h : nv.NoViewMB) : Env.LandedForms D Δ Γ Ξ X Ω Ω' π nv :=
  fun S ℓ α₀ a τ_p_0 τ_p w hr => absurd hr (h S ℓ α₀ a τ_p_0 τ_p w)

theorem Value.NoViewMB.mutLoan {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} : (Value.mutLoan vis ℓ α₀ α τ_f τs).NoViewMB := by
  intro S ℓ' β₀ a σ_0 σ w hr
  cases S with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e S =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

theorem Value.NoViewMB.deadMutBorrow {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} :
    (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none).NoViewMB := by
  intro S ℓ' β₀ a σ_0 σ w hr
  cases S with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e S =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

theorem Value.NoViewMB.fakeMutLoan {γ : Option Lifetime} {c : Value} (h : c.NoViewMB) :
    (Value.fakeMutLoan γ c).NoViewMB := by
  intro S ℓ' β₀ a σ_0 σ w hr
  cases S with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e S =>
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          exact h S ℓ' β₀ a σ_0 σ w hdr
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

theorem Value.NoViewMB.activatedResLoan {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty}
    {c : Value} (h : c.NoViewMB) : (Value.activatedResLoan α τ_p τ_c β τ_f c).NoViewMB := by
  intro S ℓ' β₀ a σ_0 σ w hr
  cases S with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e S =>
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          exact h S ℓ' β₀ a σ_0 σ w hdr
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

/-- A dead borrow's write from a mutable borrow at a dead view lowers its BC view. -/
private theorem Env.OuterViewKillStepsAt.toDead_moving {X : List Lifetime} {π : Path}
    (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω) (hvw : Env.VariantsWf D Δ Ω) {old : Value}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω')
    (hold : old.toBC = .mutBorrow β τ_p τ_c) (hd : BC.LftDead Ξ β) :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' :=
  hO.write_giveBack hr hw
    (fun _ => by
      simp only [Value.toBC, hold]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)) hvw
    Value.NoViewMB.deadMutBorrow.landedForms

/-- The give-back leaf: `FML(α', v_f)` (or the bare `v_f` at a hidden loan) below a loan whose BC
    view is `mut_loan(α, latest)` (or `latest`), `α'` the same or `∅`. -/
private theorem giveBack_le_moving {vis : Bool} {α' : Option Lifetime} {α : Lifetime}
    {v_f : Value} {τ_f : BC.Ty} {τs : List BC.Ty} {old : Value}
    (hto : v_f.toBC = latestFuture τ_f τs)
    (hold : old.toBC = if vis then .mutLoan (some α) (latestFuture τ_f τs) else latestFuture τ_f τs)
    (hα' : α' = some α ∨ α' = none) (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC Ξ Α (if vis then .fakeMutLoan α' v_f else v_f).toBC old.toBC := by
  cases vis with
  | true =>
      simp only [if_true, Value.toBC, hto, hold]
      rcases hα' with rfl | rfl
      · exact .reflOld rfl
      · exact .mutLoan (α := none) (β := some α) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
  | false =>
      simp only [Bool.false_eq_true, if_false, hto, hold]
      exact .reflOld rfl

private theorem mutLoan_toBC_moving {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} :
    (Value.mutLoan vis ℓ α₀ α τ_f τs).toBC =
      if vis then .mutLoan (some α) (latestFuture τ_f τs) else latestFuture τ_f τs := by
  cases vis with
  | true => simp [Value.toBC]
  | false => simp [Value.toBC]

private theorem cyclicResLoan_toBC_moving {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v : Value} :
    (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v).toBC =
      if vis then .mutLoan (some β) (latestFuture τ_f τs) else latestFuture τ_f τs := by
  cases vis with
  | true => simp [Value.toBC]
  | false => simp [Value.toBC]

/-- **O1 across VirtualMutableLoan** (the given-back content written as `FML(α', v_f)`). -/
theorem Env.OuterViewKillStepsAt.virtualMutLoan {X : List Lifetime}
    (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω) (hvw : Env.VariantsWf D Δ Ω) {π_l : Path}
    {α₀ α : Lifetime} {α' : Option Lifetime} {v v_f : Value} {τ_f : BC.Ty} {τs : List BC.Ty}
    {Α_l : BC.LftSet} {Λ : Finset LoanId}
    (hr : EnvRead Ω π_l (.virtualMutLoan α₀ α v τ_f τs))
    (hα' : (BC.LftLive Ξ α ∧ α' = some α) ∨ (BC.LftDead Ξ (some α) ∧ α' = none))
    (hseq : subtypedValSequence D Δ Ξ Α_l Λ v (τ_f :: τs) v_f)
    (hw : EnvWrite Ω π_l (.fakeMutLoan α' v_f) Ω')
    (hland : Env.LandedForms D Δ Γ Ξ X Ω Ω' π_l (.fakeMutLoan α' v_f)) :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  have h := giveBack_le_moving (D := D) (Δ := Δ) (Ξ := Ξ) (vis := true) (α' := α') (α := α)
    (old := .virtualMutLoan α₀ α v τ_f τs) (subtypedValSequence.toBC_latest hseq)
    (by simp [Value.toBC]) (hα'.imp (fun h => h.2) (fun h => h.2))
  exact hO.write_giveBack hr hw (fun Α => by simpa only [if_true] using h Α) hvw hland

/-- **O1 across PinnedMutableBorrow-Kill** (`mutBorrowKill` on a pinned borrow: its stored view
    `τ_c` kept by the dead borrow). -/
theorem Env.OuterViewKillStepsAt.pinnedMutBorrowKill {X : List Lifetime}
    (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω) (hwf : Env.WellFormed D Δ Ξ Ω true)
    (hΞ : Env.hctx Ξ Ω = Ξ) {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {β α'_l : Option Lifetime} {τ_p_0 τ_p τ_c τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_f : Value} {Ω₁ : Env} {Α_l : BC.LftSet} {Λ : Finset LoanId}
    (hrb : EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c))
    (hrl : EnvRead Ω π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs)) (hdisj : Path.Disjoint π_b π_l)
    (hα' : (BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none))
    (hw₁ : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) τ_c none) Ω₁)
    (hseq : subtypedValSequence D Δ Ξ Α_l Λ v_c (τ_f :: τs) v_f)
    (hw₂ : EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) Ω')
    (hland : Env.LandedForms D Δ Γ Ξ X Ω₁ Ω' π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f)) :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hrb
  have hO₁ := hO.toDead_moving hwf.variantsWf hrb hw₁ (by simp only [Value.toBC])
    hv.2.2.2.2.2.2
  have hrl₁ := (hw₁.read_disjoint hdisj).mpr hrl
  exact hO₁.write_giveBack hrl₁ hw₂
    (giveBack_le_moving (subtypedValSequence.toBC_latest hseq)
      mutLoan_toBC_moving (hα'.imp (fun h => h.2) (fun h => h.2)))
    (hw₁.variantsWf hwf.variantsWf (.of_leaf (fun _ _ _ _ _ => nofun)
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) hland

/-- **O1 across CyclicMutableBorrow** (`mutBorrowKill` on a broken cyclic pair; the cyclic loan's
    BC view is a mutable loan type at its current lifetime, given back unchanged). -/
theorem Env.OuterViewKillStepsAt.cyclicMutBorrow {X : List Lifetime}
    (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω) (hwf : Env.WellFormed D Δ Ξ Ω true)
    (hΞ : Env.hctx Ξ Ω = Ξ) {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α_l β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_f : Value} {Ω₁ : Env} {Α_l : BC.LftSet} {Λ : Finset LoanId}
    (hrb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hrl : EnvRead Ω π_l (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs)) (hdisj : Path.Disjoint π_b π_l)
    (hw₁ : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hseq : subtypedValSequence D Δ Ξ Α_l Λ v_c (τ_f :: τs) v_f)
    (hw₂ : EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α_l v_f else v_f) Ω')
    (hland : Env.LandedForms D Δ Γ Ξ X Ω₁ Ω' π_l (if vis_l then .fakeMutLoan α_l v_f else v_f)) :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hrb
  have hO₁ := hO.toDead_moving hwf.variantsWf hrb hw₁ (by simp only [Value.toBC]) hv.2.1
  have hrl₁ := (hw₁.read_disjoint hdisj).mpr hrl
  have hto := subtypedValSequence.toBC_latest hseq
  refine hO₁.write_giveBack hrl₁ hw₂ (fun _ => ?_)
    (hw₁.variantsWf hwf.variantsWf (.of_leaf (fun _ _ _ _ _ => nofun)
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) hland
  cases vis_l with
  | true =>
      simp only [if_true, Value.toBC, hto]
      exact .reflOld rfl
  | false =>
      simp only [Bool.false_eq_true, if_false, Value.toBC, hto]
      exact .reflOld rfl

/-- **O1 across MutableBorrow-Cyclic**: the loan inside the borrow becomes a cyclic loan (its BC
    view lowers to the same or the empty current lifetime), and the borrow a cyclic borrow at the
    empty view (`&∅ ≤ &α`, `α ≤ α₀` dead), its content's BC view lowered (`Write.subtype_back_le`).
    The borrows below the new cyclic borrow are `hland` (K4e). -/
theorem Env.OuterViewKillStepsAt.mutBorrowCyclic {X : List Lifetime}
    (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω) (hwf : Env.WellFormed D Δ Ξ Ω true)
    (hΞ : Env.hctx Ξ Ω = Ξ) {π_b : Path} {π_l : PathElems} {vis_l : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c v'_c : Value}
    (hrb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hrl : EnvRead Ω (π_b ++ (PathElem.deref :: π_l)) (.mutLoan vis_l ℓ α₀ α_l τ_f τs))
    (hα₀ : BC.LftDead Ξ (some α₀))
    (hα' : (BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none))
    (hwc : Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c)
    (hw : EnvWrite Ω π_b
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) v'_c.toBC v'_c) Ω')
    (hland : Env.LandedForms D Δ Γ Ξ X Ω Ω' π_b
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) v'_c.toBC v'_c)) :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  have hle : BC.LftLe Ξ α (some α₀) := by
    obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hrb
    exact hv.1
  have hαd : BC.LftDead Ξ α := hα₀.leDead hle
  obtain ⟨m, hm, hmr⟩ := EnvRead.split (π₀ := π_b.projs) (pos := π_b.pos) hrl
  obtain rfl := EnvRead.det hm hrb
  obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc
  subst hc
  have hleaf : ∀ Α, BC.Subtype D Δ.toBC Ξ Α
      (Value.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs).toBC
      (Value.mutLoan vis_l ℓ α₀ α_l τ_f τs).toBC := by
    intro Α
    cases vis_l with
    | true =>
        simp only [Value.toBC]
        rcases hα' with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact .reflOld rfl
        · exact .mutLoan (α := none) (β := some α_l) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
    | false =>
        simp only [Value.toBC]
        exact .reflOld rfl
  have hcont := Write.subtype_back_le hwc hcr hleaf
    ((hwf.variantsWf _ _ hrb).child (e := .deref) rfl)
  exact hO.write_giveBack hrb hw
    (fun Α => by
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hαd) (.reflOld rfl) (hcont _)) hwf.variantsWf hland

/-- **O1 across PinnedMutableBorrow-Cyclic** (the stored view `τ_c` kept; the BC view lowers to
    the empty view). -/
theorem Env.OuterViewKillStepsAt.pinnedMutBorrowCyclic {X : List Lifetime}
    (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω) (hwf : Env.WellFormed D Δ Ξ Ω true)
    (hΞ : Env.hctx Ξ Ω = Ξ) {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {α₀ : Lifetime}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v_c v'_c : Value}
    (hrb : EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c))
    (hw : EnvWrite Ω π_b
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) τ_c v'_c) Ω')
    (hland : Env.LandedForms D Δ Γ Ξ X Ω Ω' π_b
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) τ_c v'_c)) :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hrb
  exact hO.write_giveBack hrb hw
    (fun _ => by
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl))
    hwf.variantsWf hland

/-- **O1 across CyclicReservedBorrow**: the cyclic reserved loan becomes a mutable loan with the
    same BC view, and the cyclic reserved borrow a mutable borrow whose content's BC view is its
    latest promise (`subtypedValSequence.toBC_latest`): both writes keep the BC view. -/
theorem Env.OuterViewKillStepsAt.cyclicResBorrow {X : List Lifetime}
    (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω) (hvw : Env.VariantsWf D Δ Ω) {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime} {τ_f τ_b_0 τ_b τ_p : BC.Ty}
    {τs τs' : List BC.Ty} {v_c v_p : Value} {Ω₁ : Env} {Α_b : BC.LftSet} {Λ : Finset LoanId}
    (hrl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c))
    (hrb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs'))
    (hdisj : Path.Disjoint π_l π_b)
    (hseq : subtypedValSequence D Δ Ξ Α_b Λ v_c (τ_p :: τs') v_p)
    (hw₁ : EnvWrite Ω π_l (.mutLoan vis ℓ β₀ β τ_f τs) Ω₁)
    (hw₂ : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) Ω')
    (hland : Env.LandedForms D Δ Γ Ξ X Ω₁ Ω' π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p)) :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  have hO₁ : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω₁ := by
    refine hO.write_giveBack hrl hw₁ (fun _ => ?_) hvw Value.NoViewMB.mutLoan.landedForms
    cases vis with
    | true =>
        simp only [Value.toBC]
        exact .reflOld rfl
    | false =>
        simp only [Value.toBC]
        exact .reflOld rfl
  have hrb₁ := (hw₁.read_disjoint hdisj).mpr hrb
  have hto := subtypedValSequence.toBC_latest hseq
  exact hO₁.write_giveBack hrb₁ hw₂
    (fun _ => by
      simp only [Value.toBC, hto]
      exact .reflOld rfl) (hw₁.variantsWf hvw Value.VariantsWf.mutLoan) hland

/-- **O1 across CyclicReservedBorrow-MutReturn**: the cyclic reserved loan is given back the
    value written as `FML(end(β_l), v_f)` (or `v_f` at a hidden loan); `end(β_l)` is `β_l` or `∅`. -/
theorem Env.OuterViewKillStepsAt.cyclicResBorrowMutReturn {X : List Lifetime}
    (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω) (hvw : Env.VariantsWf D Δ Ω) {π_l : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β_l : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_p v_f : Value} {Α_l : BC.LftSet} {Λ : Finset LoanId}
    (hrl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c))
    (hseq : subtypedValSequence D Δ Ξ Α_l Λ v_p (τ_f :: τs) v_f)
    (hw : EnvWrite Ω π_l (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f) Ω')
    (hland : Env.LandedForms D Δ Γ Ξ X Ω Ω' π_l
      (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f)) :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  have hend : Ξ.endLft (some β_l) = some β_l ∨ Ξ.endLft (some β_l) = none := by
    unfold BC.LftCtx.endLft
    by_cases hd : BC.LftDead Ξ (some β_l)
    · exact .inr (if_pos hd)
    · exact .inl (if_neg hd)
  exact hO.write_giveBack hrl hw
    (giveBack_le_moving (subtypedValSequence.toBC_latest hseq)
      cyclicResLoan_toBC_moving hend) hvw hland

/-- **O1 across ReservedBorrow-Activate**: the reserved loan is rewritten with the same BC view
    (an activated reserved loan shows its header; a non-reserved loan its mutable loan type at
    the same lifetime, or the latest future), and the reserved borrow becomes an activated
    reserved borrow with the same header, or a mutable borrow whose content's BC view is its latest
    promise. The new borrow and its content are `hland`. -/
theorem Env.OuterViewKillStepsAt.resBorrowActivate {X : List Lifetime}
    (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω) (hvw : Env.VariantsWf D Δ Ω) {π_l π_b : Path} {res_l res_b vis : Bool}
    {ℓ : LoanId} {α₀ α_b β₀ : Lifetime} {α_l β_b β_l : Option Lifetime}
    {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_l τ_s_b : List BC.Ty}
    {v_c v_p : Value} {Ω₁ : Env} {Α_b : BC.LftSet} {Λ : Finset LoanId}
    (hrl : EnvRead Ω π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l))
    (hrb : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hseq : subtypedValSequence D Δ Ξ Α_b Λ v_c (τ_p_b :: τ_s_b) v_p)
    (hw₁ : EnvWrite Ω π_l
      (if res_l then .activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
        else
          (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)) Ω₁)
    (hw₂ : EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p) Ω')
    (hland : Env.LandedForms D Δ Γ Ξ X Ω₁ Ω' π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)) :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  have hnoL : (if vis && β_l.isNone then
      Value.fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
    else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l).NoViewMB := by
    by_cases hc : (vis && β_l.isNone) = true
    · rw [if_pos hc]
      exact Value.NoViewMB.mutLoan.fakeMutLoan
    · rw [if_neg hc]
      exact Value.NoViewMB.mutLoan
  have hno : (if res_l then
      Value.activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l)
        (if vis && β_l.isNone then
          .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
        else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else (if vis && β_l.isNone then
          .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
        else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)).NoViewMB := by
    cases res_l with
    | true => exact hnoL.activatedResLoan
    | false => exact hnoL
  have heqL : (if res_l then
      Value.activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l)
        (if vis && β_l.isNone then
          .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
        else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else (if vis && β_l.isNone then
          .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
        else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)).toBC =
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC := by
    cases res_l with
    | true => simp [Value.toBC]
    | false =>
        cases vis with
        | false => simp [Value.toBC]
        | true =>
            cases β_l with
            | none => simp [Value.toBC]
            | some b => simp [Value.toBC]
  have hO₁ : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω₁ :=
    hO.write_giveBack hrl hw₁ (fun _ => .reflOld heqL) hvw hno.landedForms
  have hrb₁ := (hw₁.read_disjoint hdisj).mpr hrb
  have hto := subtypedValSequence.toBC_latest hseq
  refine hO₁.write_giveBack hrb₁ hw₂ (fun _ => .reflOld ?_)
    (hw₁.variantsWf hvw Value.resBorrowActivate_loan_variantsWf) hland
  cases res_b with
  | true => simp [Value.toBC]
  | false => simp [Value.toBC, hto]

/-- **O1 across ReservedBorrow-Cyclic**: the reserved borrow inside the loan's content becomes an
    activated or cyclic reserved borrow with the same BC view (`Write.toBC_congr`), and the loan a
    cyclic reserved loan with the same BC view. The borrows below the new loan are `hland` (K4e). -/
theorem Env.OuterViewKillStepsAt.resBorrowCyclic {X : List Lifetime}
    (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω) (hvw : Env.VariantsWf D Δ Ω) {π_l : Path} {Pi_b : PathElems}
    {res_l res_b vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α₀ α_b β₀ : Lifetime}
    {α_l β_b β_l : Option Lifetime} {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty}
    {τ_s_l τ_s_b : List BC.Ty} {v_c v'_c : Value}
    (hrl : EnvRead Ω π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l))
    (hrc : Read v_c Pi_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b))
    (hwc : Write v_c Pi_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
        else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b) v'_c)
    {nv : Value}
    (hnv : nv = (if res_l then
      Value.activatedResLoan α_l τ_p_l v'_c.toBC β_l (latestFuture τ_f_l τ_s_l)
        (if vis && β_l.isNone then
          .fakeMutLoan none
            (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
        else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
      else (if vis && β_l.isNone then
          .fakeMutLoan none
            (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
        else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)))
    (hw : EnvWrite Ω π_l nv Ω') (hland : Env.LandedForms D Δ Γ Ξ X Ω Ω' π_l nv) :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  have hc : v'_c.toBC = v_c.toBC := by
    refine Write.toBC_congr hwc hrc ?_
    cases res_b with
    | true => simp [Value.toBC]
    | false => simp [Value.toBC]
  refine hO.write_giveBack hrl hw (fun _ => .reflOld ?_) hvw hland
  subst hnv
  cases res_l with
  | true => simp [Value.toBC, hc]
  | false =>
      cases vis with
      | false => simp [Value.toBC]
      | true =>
          cases β_l with
          | none => simp [Value.toBC]
          | some b => simp [Value.toBC]

/-! ### Class twins of the give-backs into a mutable loan (round 55, Route K) -/

/-- A dead borrow written over a mutable borrow at a dead view: class kill-forms are kept (the
    dead borrow holds no mutable borrow). -/
theorem Env.ClassKillFormsH.toDead {C : Env → Path → Lifetime → Option Lifetime → Prop} {π : Path}
    (hO : Env.ClassKillFormsH D Δ Ξ H C Ω) (hvw : Env.VariantsWf D Δ Ω) {old : Value}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω')
    (hold : old.toBC = .mutBorrow β τ_p τ_c) (hd : BC.LftDead Ξ β)
    (hC : Env.ClassBackM231 C Ω Ω') : Env.ClassKillFormsH D Δ Ξ H C Ω' :=
  hO.write_giveBack hr hw
    (fun _ => by
      simp only [Value.toBC, hold]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)) hvw hC
    (fun S _ _ _ _ _ _ hrS => by
      exfalso
      cases S with
      | nil => cases Read.det hrS (.base rfl rfl)
      | cons e S =>
          obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hrS
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)

/-- **Class kill-forms across MutableBorrow-Kill**, given the landed members (`hland`). -/
theorem Env.ClassKillFormsH.mutBorrowKill {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hO : Env.ClassKillFormsH D Δ Ξ H C Ω) (hwf : Env.WellFormed D Δ Ξ Ω true)
    (hΞ : Env.hctx Ξ Ω = Ξ) {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {α α'_l : Option Lifetime} {τ_p_0 τ_p τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_f : Value} {Ω₁ : Env} {Α_l : BC.LftSet} {Λ : Finset LoanId}
    (hrb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hrl : EnvRead Ω π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs)) (hdisj : Path.Disjoint π_b π_l)
    (hα₀ : BC.LftDead Ξ (some α₀))
    (hα' : (BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none))
    (hw₁ : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC none) Ω₁)
    (hseq : subtypedValSequence D Δ Ξ Α_l Λ v_c (τ_f :: τs) v_f)
    (hw₂ : EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) Ω')
    (hC₁ : Env.ClassBackM231 C Ω Ω₁) (hC₂ : Env.ClassBackM231 C Ω₁ Ω')
    (hland : ∀ (S : PathElems) ℓ' β₀ β σ_0 σ w,
      Read (if vis_l then .fakeMutLoan α'_l v_f else v_f) S (.mutBorrow ℓ' β₀ β σ_0 σ w) →
      (¬ Ω'.VisiblePath (π_l ++ S) ∨ H β₀) → C Ω' (π_l ++ S) β₀ β → HasType D Δ (Ξ.killOpt β) ∅ w σ) :
    Env.ClassKillFormsH D Δ Ξ H C Ω' := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hrb
  have hO₁ := hO.toDead hwf.variantsWf hrb hw₁ (by simp only [Value.toBC]) (hα₀.leDead hv.1)
    hC₁
  have hrl₁ := (hw₁.read_disjoint hdisj).mpr hrl
  exact hO₁.write_giveBack hrl₁ hw₂
    (giveBack_le_moving (subtypedValSequence.toBC_latest hseq)
      mutLoan_toBC_moving (hα'.imp (fun h => h.2) (fun h => h.2)))
    (hw₁.variantsWf hwf.variantsWf (.of_leaf (fun _ _ _ _ _ => nofun)
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) hC₂ hland

/-- **Class kill-forms across PinnedMutableBorrow-Kill**, given the landed members. -/
theorem Env.ClassKillFormsH.pinnedMutBorrowKill
    {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hO : Env.ClassKillFormsH D Δ Ξ H C Ω) (hwf : Env.WellFormed D Δ Ξ Ω true)
    (hΞ : Env.hctx Ξ Ω = Ξ) {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {β α'_l : Option Lifetime} {τ_p_0 τ_p τ_c τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_f : Value} {Ω₁ : Env} {Α_l : BC.LftSet} {Λ : Finset LoanId}
    (hrb : EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c))
    (hrl : EnvRead Ω π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs)) (hdisj : Path.Disjoint π_b π_l)
    (hα' : (BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none))
    (hw₁ : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) τ_c none) Ω₁)
    (hseq : subtypedValSequence D Δ Ξ Α_l Λ v_c (τ_f :: τs) v_f)
    (hw₂ : EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) Ω')
    (hC₁ : Env.ClassBackM231 C Ω Ω₁) (hC₂ : Env.ClassBackM231 C Ω₁ Ω')
    (hland : ∀ (S : PathElems) ℓ' β₀ β' σ_0 σ w,
      Read (if vis_l then .fakeMutLoan α'_l v_f else v_f) S (.mutBorrow ℓ' β₀ β' σ_0 σ w) →
      (¬ Ω'.VisiblePath (π_l ++ S) ∨ H β₀) → C Ω' (π_l ++ S) β₀ β' → HasType D Δ (Ξ.killOpt β') ∅ w σ) :
    Env.ClassKillFormsH D Δ Ξ H C Ω' := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hrb
  have hO₁ := hO.toDead hwf.variantsWf hrb hw₁ (by simp only [Value.toBC]) hv.2.2.2.2.2.2 hC₁
  have hrl₁ := (hw₁.read_disjoint hdisj).mpr hrl
  exact hO₁.write_giveBack hrl₁ hw₂
    (giveBack_le_moving (subtypedValSequence.toBC_latest hseq)
      mutLoan_toBC_moving (hα'.imp (fun h => h.2) (fun h => h.2)))
    (hw₁.variantsWf hwf.variantsWf (.of_leaf (fun _ _ _ _ _ => nofun)
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) hC₂ hland

/-! ### Class twins of the other moving steps (round 56, Route K) -/

/-- Proof-only: `v` holds no mutable borrow. -/
def Value.NoMB (v : Value) : Prop :=
  ∀ (S : PathElems) ℓ α₀ α τ_p_0 τ_p w, ¬ Read v S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)

theorem Value.NoMB.mutLoan {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} : (Value.mutLoan vis ℓ α₀ α τ_f τs).NoMB := by
  intro S ℓ' β₀ β σ_0 σ w hr
  cases S with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e S =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

theorem Value.NoMB.fakeMutLoan {γ : Option Lifetime} {c : Value} (h : c.NoMB) :
    (Value.fakeMutLoan γ c).NoMB := by
  intro S ℓ' β₀ β σ_0 σ w hr
  cases S with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e S =>
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          exact h S ℓ' β₀ β σ_0 σ w hdr
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

theorem Value.NoMB.activatedResLoan {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty}
    {c : Value} (h : c.NoMB) : (Value.activatedResLoan α τ_p τ_c β τ_f c).NoMB := by
  intro S ℓ' β₀ β' σ_0 σ w hr
  cases S with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e S =>
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          exact h S ℓ' β₀ β' σ_0 σ w hdr
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

/-- **Class kill-forms across VirtualMutableLoan**, given the landed members. -/
theorem Env.ClassKillFormsH.virtualMutLoan {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hO : Env.ClassKillFormsH D Δ Ξ H C Ω) (hvw : Env.VariantsWf D Δ Ω) {π_l : Path}
    {α₀ α : Lifetime} {α' : Option Lifetime} {v v_f : Value} {τ_f : BC.Ty} {τs : List BC.Ty}
    {Α_l : BC.LftSet} {Λ : Finset LoanId}
    (hr : EnvRead Ω π_l (.virtualMutLoan α₀ α v τ_f τs))
    (hα' : (BC.LftLive Ξ α ∧ α' = some α) ∨ (BC.LftDead Ξ (some α) ∧ α' = none))
    (hseq : subtypedValSequence D Δ Ξ Α_l Λ v (τ_f :: τs) v_f)
    (hw : EnvWrite Ω π_l (.fakeMutLoan α' v_f) Ω') (hC : Env.ClassBackM231 C Ω Ω')
    (hland : ∀ (S : PathElems) ℓ' β₀ β σ_0 σ w,
      Read (.fakeMutLoan α' v_f) S (.mutBorrow ℓ' β₀ β σ_0 σ w) →
      (¬ Ω'.VisiblePath (π_l ++ S) ∨ H β₀) → C Ω' (π_l ++ S) β₀ β → HasType D Δ (Ξ.killOpt β) ∅ w σ) :
    Env.ClassKillFormsH D Δ Ξ H C Ω' := by
  have h := giveBack_le_moving (D := D) (Δ := Δ) (Ξ := Ξ) (vis := true) (α' := α') (α := α)
    (old := .virtualMutLoan α₀ α v τ_f τs) (subtypedValSequence.toBC_latest hseq)
    (by simp [Value.toBC]) (hα'.imp (fun h => h.2) (fun h => h.2))
  exact hO.write_giveBack hr hw (fun Α => by simpa only [if_true] using h Α) hvw hC hland

/-- **Class kill-forms across CyclicMutableBorrow**, given the landed members. -/
theorem Env.ClassKillFormsH.cyclicMutBorrow {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hO : Env.ClassKillFormsH D Δ Ξ H C Ω) (hwf : Env.WellFormed D Δ Ξ Ω true)
    (hΞ : Env.hctx Ξ Ω = Ξ) {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α_l β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_f : Value} {Ω₁ : Env} {Α_l : BC.LftSet} {Λ : Finset LoanId}
    (hrb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hrl : EnvRead Ω π_l (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs)) (hdisj : Path.Disjoint π_b π_l)
    (hw₁ : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hseq : subtypedValSequence D Δ Ξ Α_l Λ v_c (τ_f :: τs) v_f)
    (hw₂ : EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α_l v_f else v_f) Ω')
    (hC₁ : Env.ClassBackM231 C Ω Ω₁) (hC₂ : Env.ClassBackM231 C Ω₁ Ω')
    (hland : ∀ (S : PathElems) ℓ' β₀ β' σ_0 σ w,
      Read (if vis_l then .fakeMutLoan α_l v_f else v_f) S (.mutBorrow ℓ' β₀ β' σ_0 σ w) →
      (¬ Ω'.VisiblePath (π_l ++ S) ∨ H β₀) → C Ω' (π_l ++ S) β₀ β' → HasType D Δ (Ξ.killOpt β') ∅ w σ) :
    Env.ClassKillFormsH D Δ Ξ H C Ω' := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hrb
  have hO₁ := hO.toDead hwf.variantsWf hrb hw₁ (by simp only [Value.toBC]) hv.2.1 hC₁
  have hrl₁ := (hw₁.read_disjoint hdisj).mpr hrl
  have hto := subtypedValSequence.toBC_latest hseq
  refine hO₁.write_giveBack hrl₁ hw₂ (fun _ => ?_)
    (hw₁.variantsWf hwf.variantsWf (.of_leaf (fun _ _ _ _ _ => nofun)
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) hC₂ hland
  cases vis_l with
  | true =>
      simp only [if_true, Value.toBC, hto]
      exact .reflOld rfl
  | false =>
      simp only [Bool.false_eq_true, if_false, Value.toBC, hto]
      exact .reflOld rfl

/-- **Class kill-forms across MutableBorrow-Cyclic**, given the members of the new cyclic borrow
    (K4e). -/
theorem Env.ClassKillFormsH.mutBorrowCyclic {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hO : Env.ClassKillFormsH D Δ Ξ H C Ω) (hwf : Env.WellFormed D Δ Ξ Ω true)
    (hΞ : Env.hctx Ξ Ω = Ξ) {π_b : Path} {π_l : PathElems} {vis_l : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c v'_c : Value}
    (hrb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hrl : EnvRead Ω (π_b ++ (PathElem.deref :: π_l)) (.mutLoan vis_l ℓ α₀ α_l τ_f τs))
    (hα₀ : BC.LftDead Ξ (some α₀))
    (hα' : (BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none))
    (hwc : Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c)
    (hw : EnvWrite Ω π_b
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) v'_c.toBC v'_c) Ω')
    (hC : Env.ClassBackM231 C Ω Ω')
    (hland : ∀ (S : PathElems) ℓ' β₀ β σ_0 σ w,
      Read (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) v'_c.toBC v'_c) S
        (.mutBorrow ℓ' β₀ β σ_0 σ w) →
      (¬ Ω'.VisiblePath (π_b ++ S) ∨ H β₀) → C Ω' (π_b ++ S) β₀ β → HasType D Δ (Ξ.killOpt β) ∅ w σ) :
    Env.ClassKillFormsH D Δ Ξ H C Ω' := by
  have hle : BC.LftLe Ξ α (some α₀) := by
    obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hrb
    exact hv.1
  have hαd : BC.LftDead Ξ α := hα₀.leDead hle
  obtain ⟨m, hm, hmr⟩ := EnvRead.split (π₀ := π_b.projs) (pos := π_b.pos) hrl
  obtain rfl := EnvRead.det hm hrb
  obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc
  subst hc
  have hleaf : ∀ Α, BC.Subtype D Δ.toBC Ξ Α
      (Value.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs).toBC
      (Value.mutLoan vis_l ℓ α₀ α_l τ_f τs).toBC := by
    intro Α
    cases vis_l with
    | true =>
        simp only [Value.toBC]
        rcases hα' with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact .reflOld rfl
        · exact .mutLoan (α := none) (β := some α_l) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
    | false =>
        simp only [Value.toBC]
        exact .reflOld rfl
  have hcont := Write.subtype_back_le hwc hcr hleaf
    ((hwf.variantsWf _ _ hrb).child (e := .deref) rfl)
  exact hO.write_giveBack hrb hw
    (fun Α => by
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hαd) (.reflOld rfl) (hcont _)) hwf.variantsWf hC hland

/-- **Class kill-forms across PinnedMutableBorrow-Cyclic**, given the members of the new cyclic
    borrow. -/
theorem Env.ClassKillFormsH.pinnedMutBorrowCyclic
    {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hO : Env.ClassKillFormsH D Δ Ξ H C Ω) (hwf : Env.WellFormed D Δ Ξ Ω true)
    (hΞ : Env.hctx Ξ Ω = Ξ) {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {α₀ : Lifetime}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v_c v'_c : Value}
    (hrb : EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c))
    (hw : EnvWrite Ω π_b
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) τ_c v'_c) Ω')
    (hC : Env.ClassBackM231 C Ω Ω')
    (hland : ∀ (S : PathElems) ℓ' β₀ β' σ_0 σ w,
      Read (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) τ_c v'_c) S
        (.mutBorrow ℓ' β₀ β' σ_0 σ w) →
      (¬ Ω'.VisiblePath (π_b ++ S) ∨ H β₀) → C Ω' (π_b ++ S) β₀ β' → HasType D Δ (Ξ.killOpt β') ∅ w σ) :
    Env.ClassKillFormsH D Δ Ξ H C Ω' := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hrb
  exact hO.write_giveBack hrb hw
    (fun _ => by
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl))
    hwf.variantsWf hC hland

/-- **Class kill-forms across CyclicReservedBorrow**, given the new mutable borrow and its
    content (the first write, a mutable loan, holds no mutable borrow). -/
theorem Env.ClassKillFormsH.cyclicResBorrow {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hO : Env.ClassKillFormsH D Δ Ξ H C Ω) (hvw : Env.VariantsWf D Δ Ω) {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime} {τ_f τ_b_0 τ_b τ_p : BC.Ty}
    {τs τs' : List BC.Ty} {v_c v_p : Value} {Ω₁ : Env} {Α_b : BC.LftSet} {Λ : Finset LoanId}
    (hrl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c))
    (hrb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs'))
    (hdisj : Path.Disjoint π_l π_b)
    (hseq : subtypedValSequence D Δ Ξ Α_b Λ v_c (τ_p :: τs') v_p)
    (hw₁ : EnvWrite Ω π_l (.mutLoan vis ℓ β₀ β τ_f τs) Ω₁)
    (hw₂ : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) Ω')
    (hC₁ : Env.ClassBackM231 C Ω Ω₁) (hC₂ : Env.ClassBackM231 C Ω₁ Ω')
    (hland : ∀ (S : PathElems) ℓ' β₀' β' σ_0 σ w,
      Read (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) S (.mutBorrow ℓ' β₀' β' σ_0 σ w) →
      (¬ Ω'.VisiblePath (π_b ++ S) ∨ H β₀') → C Ω' (π_b ++ S) β₀' β' → HasType D Δ (Ξ.killOpt β') ∅ w σ) :
    Env.ClassKillFormsH D Δ Ξ H C Ω' := by
  have hO₁ : Env.ClassKillFormsH D Δ Ξ H C Ω₁ := by
    refine hO.write_giveBack hrl hw₁ (fun _ => ?_) hvw hC₁
      (fun S _ _ _ _ _ _ hrS => absurd hrS (Value.NoMB.mutLoan S _ _ _ _ _ _))
    cases vis with
    | true =>
        simp only [Value.toBC]
        exact .reflOld rfl
    | false =>
        simp only [Value.toBC]
        exact .reflOld rfl
  have hrb₁ := (hw₁.read_disjoint hdisj).mpr hrb
  have hto := subtypedValSequence.toBC_latest hseq
  exact hO₁.write_giveBack hrb₁ hw₂
    (fun _ => by
      simp only [Value.toBC, hto]
      exact .reflOld rfl) (hw₁.variantsWf hvw Value.VariantsWf.mutLoan) hC₂ hland

/-- **Class kill-forms across CyclicReservedBorrow-MutReturn**, given the landed members. -/
theorem Env.ClassKillFormsH.cyclicResBorrowMutReturn
    {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hO : Env.ClassKillFormsH D Δ Ξ H C Ω) (hvw : Env.VariantsWf D Δ Ω) {π_l : Path} {vis : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β_l : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_p v_f : Value} {Α_l : BC.LftSet} {Λ : Finset LoanId}
    (hrl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c))
    (hseq : subtypedValSequence D Δ Ξ Α_l Λ v_p (τ_f :: τs) v_f)
    (hw : EnvWrite Ω π_l (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f) Ω')
    (hC : Env.ClassBackM231 C Ω Ω')
    (hland : ∀ (S : PathElems) ℓ' β₀' β' σ_0 σ w,
      Read (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f) S
        (.mutBorrow ℓ' β₀' β' σ_0 σ w) →
      (¬ Ω'.VisiblePath (π_l ++ S) ∨ H β₀') → C Ω' (π_l ++ S) β₀' β' → HasType D Δ (Ξ.killOpt β') ∅ w σ) :
    Env.ClassKillFormsH D Δ Ξ H C Ω' := by
  have hend : Ξ.endLft (some β_l) = some β_l ∨ Ξ.endLft (some β_l) = none := by
    unfold BC.LftCtx.endLft
    by_cases hd : BC.LftDead Ξ (some β_l)
    · exact .inr (if_pos hd)
    · exact .inl (if_neg hd)
  exact hO.write_giveBack hrl hw
    (giveBack_le_moving (subtypedValSequence.toBC_latest hseq)
      cyclicResLoan_toBC_moving hend) hvw hC hland

/-- The loan written by ReservedBorrow-Activate holds no mutable borrow. -/
theorem Value.resBorrowActivate_loan_noMB {res_l vis : Bool} {ℓ : LoanId} {β₀ : Lifetime}
    {α_l β_l : Option Lifetime} {τ_p_l τ_f_l : BC.Ty} {τ_s_l : List BC.Ty} {v_c : Value} :
    (if res_l then
      Value.activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l)
        (if vis && β_l.isNone then
          .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
        else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else (if vis && β_l.isNone then
          .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
        else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)).NoMB := by
  have hnoL : (if vis && β_l.isNone then
      Value.fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
    else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l).NoMB := by
    by_cases hc : (vis && β_l.isNone) = true
    · rw [if_pos hc]
      exact Value.NoMB.mutLoan.fakeMutLoan
    · rw [if_neg hc]
      exact Value.NoMB.mutLoan
  cases res_l with
  | true => exact hnoL.activatedResLoan
  | false => exact hnoL

/-- The loan written by ReservedBorrow-Activate keeps the reserved loan's BC view. -/
theorem Value.resBorrowActivate_loan_toBC {res_l vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α_l β_l : Option Lifetime} {τ_p_l τ_f_l : BC.Ty} {τ_s_l : List BC.Ty} {v_c : Value} :
    (if res_l then
      Value.activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l)
        (if vis && β_l.isNone then
          .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
        else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else (if vis && β_l.isNone then
          .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
        else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)).toBC =
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC := by
  cases res_l with
  | true => simp [Value.toBC]
  | false =>
      cases vis with
      | false => simp [Value.toBC]
      | true =>
          cases β_l with
          | none => simp [Value.toBC]
          | some b => simp [Value.toBC]

/-- **Class kill-forms across ReservedBorrow-Activate**, given the new borrow and its content (the
    rewritten loan `nl` holds no mutable borrow and keeps the BC view,
    `Value.resBorrowActivate_loan_noMB`, `_toBC`). -/
theorem Env.ClassKillFormsH.resBorrowActivate {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hO : Env.ClassKillFormsH D Δ Ξ H C Ω) (hvw : Env.VariantsWf D Δ Ω) {π_l π_b : Path}
    {res_l res_b vis : Bool}
    {ℓ : LoanId} {α₀ α_b β₀ : Lifetime} {α_l β_b β_l : Option Lifetime}
    {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_l τ_s_b : List BC.Ty}
    {v_c v_p : Value} {Ω₁ : Env} {Α_b : BC.LftSet} {Λ : Finset LoanId} {nl : Value}
    (hrl : EnvRead Ω π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l))
    (hrb : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hseq : subtypedValSequence D Δ Ξ Α_b Λ v_c (τ_p_b :: τ_s_b) v_p)
    (hno : nl.NoMB) (hnlw : nl.VariantsWf D Δ.toBC)
    (heqL : nl.toBC = (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC)
    (hw₁ : EnvWrite Ω π_l nl Ω₁)
    (hw₂ : EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p) Ω')
    (hC₁ : Env.ClassBackM231 C Ω Ω₁) (hC₂ : Env.ClassBackM231 C Ω₁ Ω')
    (hland : ∀ (S : PathElems) ℓ' β₀' β' σ_0 σ w,
      Read (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p) S (.mutBorrow ℓ' β₀' β' σ_0 σ w) →
      (¬ Ω'.VisiblePath (π_b ++ S) ∨ H β₀') → C Ω' (π_b ++ S) β₀' β' → HasType D Δ (Ξ.killOpt β') ∅ w σ) :
    Env.ClassKillFormsH D Δ Ξ H C Ω' := by
  have hO₁ : Env.ClassKillFormsH D Δ Ξ H C Ω₁ :=
    hO.write_giveBack hrl hw₁ (fun _ => .reflOld heqL) hvw hC₁
      (fun S _ _ _ _ _ _ hrS => absurd hrS (hno S _ _ _ _ _ _))
  have hrb₁ := (hw₁.read_disjoint hdisj).mpr hrb
  have hto := subtypedValSequence.toBC_latest hseq
  refine hO₁.write_giveBack hrb₁ hw₂ (fun _ => .reflOld ?_) (hw₁.variantsWf hvw hnlw) hC₂ hland
  cases res_b with
  | true => simp [Value.toBC]
  | false => simp [Value.toBC, hto]

/-- The loan written by ReservedBorrow-Cyclic keeps the reserved loan's BC view. -/
theorem Value.resBorrowCyclic_loan_toBC {Pi_b : PathElems}
    {res_l res_b vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α₀ α_b β₀ : Lifetime}
    {α_l β_b β_l : Option Lifetime} {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty}
    {τ_s_l τ_s_b : List BC.Ty} {v_c v'_c : Value}
    (hrc : Read v_c Pi_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b))
    (hwc : Write v_c Pi_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
        else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b) v'_c)
    {nv : Value}
    (hnv : nv = (if res_l then
      Value.activatedResLoan α_l τ_p_l v'_c.toBC β_l (latestFuture τ_f_l τ_s_l)
        (if vis && β_l.isNone then
          .fakeMutLoan none
            (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
        else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
      else (if vis && β_l.isNone then
          .fakeMutLoan none
            (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
        else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c))) :
    nv.toBC = (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC := by
  have hc : v'_c.toBC = v_c.toBC := by
    refine Write.toBC_congr hwc hrc ?_
    cases res_b with
    | true => simp [Value.toBC]
    | false => simp [Value.toBC]
  subst hnv
  cases res_l with
  | true => simp [Value.toBC, hc]
  | false =>
      cases vis with
      | false => simp [Value.toBC]
      | true =>
          cases β_l with
          | none => simp [Value.toBC]
          | some b => simp [Value.toBC]

/-- **Class kill-forms across ReservedBorrow-Cyclic**, given the members of the new loan `nv`
    (K4e; its BC view is the reserved loan's, `Value.resBorrowCyclic_loan_toBC`). -/
theorem Env.ClassKillFormsH.resBorrowCyclic {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hO : Env.ClassKillFormsH D Δ Ξ H C Ω) (hvw : Env.VariantsWf D Δ Ω) {π_l : Path}
    {res_l vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α_l β_l : Option Lifetime} {τ_p_l τ_f_l : BC.Ty}
    {τ_s_l : List BC.Ty} {v_c : Value}
    (hrl : EnvRead Ω π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l))
    {nv : Value}
    (hnv : nv.toBC = (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC)
    (hw : EnvWrite Ω π_l nv Ω') (hC : Env.ClassBackM231 C Ω Ω')
    (hland : ∀ (S : PathElems) ℓ' β₀' β' σ_0 σ w, Read nv S (.mutBorrow ℓ' β₀' β' σ_0 σ w) →
      (¬ Ω'.VisiblePath (π_l ++ S) ∨ H β₀') → C Ω' (π_l ++ S) β₀' β' → HasType D Δ (Ξ.killOpt β') ∅ w σ) :
    Env.ClassKillFormsH D Δ Ξ H C Ω' :=
  hO.write_giveBack hrl hw (fun _ => .reflOld hnv) hvw hC hland

end BorrowCheck.LLBCA

end
