module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersSubst258
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Run
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetMB
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetMBTransfer
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetMBStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetMBSanitize
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceConditionalConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespacePermutation
public import BorrowCheck.BC.Proofs.SymbolsEnding
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Rename
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldSubtype
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Pin
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldHide
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RenameInv
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Unfold
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.UnfoldSubtype
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RevealFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RevealFit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LowerExposed
public import BorrowCheck.LLBCA.Proofs.WfCtxP3
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.HiddenCollapse
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RevealDrf310
public import BorrowCheck.BC.Proofs.ConservativeExt
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UpIsolated
public import BorrowCheck.LLBCA.Proofs.NoLifetimeValid
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

@[expose] public section

open scoped Classical

namespace BorrowCheck.LLBCA

theorem reorganization_substLifetimes_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    (hinjective : Function.Injective σ)
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω',
      Reorg D Δ Γ Ω (BC.LftCtx.substLifetimes σ Γ) Ω' ∧
      Env.SimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) [] Ω' ∧
      Ω'.toBC = BC.Env.substLifetimes σ Ω.toBC := by
  refine ⟨Ω.substLifetimes σ, Reorg.single ?_, ?_,
    Env.toBC_substLifetimes σ Ω⟩
  · exact DirectReorg.substLifetimes hinjective hfixes rfl rfl
  · exact hinv.substLifetimes_of_injective σ hinjective hfixes Env.exposedSubstBack_m258B (hp3f := fun _ =>
      Env.SimInvariant.outerSubstLoans_m98I σ (.of_injective hinjective) hinv (.of_injective hinjective _))
      (hplf := fun _ =>
        Env.SimInvariant.outerSubstPromise_m98I σ (.of_injective hinjective) hinv (.of_injective hinjective _))
      (hnff := fun _ => Env.SimInvariant.outerNFSynSubst_m354A σ (.of_injective hinjective) hinv)
      (hmbf := fun _ => Env.SimInvariant.outerMbSynSubst_m367B σ (.of_injective hinjective) hinv)

private theorem envSubtype_substSymbolicIds
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : BC.Env}
    (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ)
    (hc : ∀ p ∈ Ω.bindings, p.2.Closed)
    (hsub : BC.Env.Subtype D Δ Γ Ω Ω') :
    BC.Env.Subtype D Δ Γ (Ω.substSymbolicIds ρ) (Ω'.substSymbolicIds ρ) := by
  rw [BC.Env.Subtype.iff_forall₂] at hsub ⊢
  unfold BC.Env.substSymbolicIds
  generalize Ω.bindings = ps at *
  generalize Ω'.bindings = qs at *
  induction hsub with
  | nil => exact .nil
  | @cons p q ps qs hp hs ih =>
      exact .cons ⟨hp.1, hp.2.substSymbolicIds_of_compatRec hD
        (fun hw hl => hw.compat_substSymbolicIds hl ρ) (hw p (List.mem_cons_self ..))
        (hc p (List.mem_cons_self ..))
        ((hp.2.closed_iff hD).mp (hc p (List.mem_cons_self ..)))⟩
        (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
          (fun p hp => hc p (List.mem_cons_of_mem _ hp)))

private theorem bindings_toBC_wellFormed {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) :
    ∀ p ∈ Ω.toBC.bindings, p.2.WellFormedL D Δ.toBC := by
  intro p hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hp
  have hv := (hw.bindingsWf (b, v) (Env.mem_bindings_of_mem_curFrame hm)).toBC
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      exact he ▸ hv

/-- The targets of policy P's dead pins (`reports/bc3-hcs-design-v17.md` R27.16 §1): pin paths
    (`Value.PinAlong`) at which a dead mutable borrow is read only if the path is pinnable for its
    initial lifetime in `Ω` (L7.2 asks for pins only there). -/
def Env.PinnablePins (Ω : Env) (root : Value) (P : PathElems) : Prop :=
  root.PinAlong P ∧ ∀ (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (v_c : Value),
    Read root P (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) →
      root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P

/-- **Policy P's pins before a retargeting** (G1), by induction on the weight of the mutable
    borrows (`Env.mbWeight`). No dead mutable borrow with a hidden, unprotected initial lifetime
    sits at a pin path pinnable for that lifetime (`Env.PinnablePins`, design v17 R27.16 §1):
    L7.2 (`hidden_pinned`, conjunct 2) protects it (`reports/bc3-hcs-design-v17.md` R27.26 §4,
    R2b). While a live one can be lowered
    (`Env.LowerableLiveAt`), lower its current lifetime to `∅` inside its folded value
    (`Env.LowerableLiveAt.lowerLive`), then pin it. The BC view is unchanged. -/
theorem pin_hidden_dead_aux {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (n : Nat) (Ω : Env), Ω.mbWeight = n → Env.SimInvariant D Δ Γ [] Ω →
      ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
        Ω₁.HiddenDeadPinned Γ (Env.PinnablePins Ω₁) ∧ ¬ Ω₁.LowerableLive ∧
        Ω₁.upConstraints = Ω.upConstraints ∧ Ω₁.hidden = Ω.hidden ∧
        (∀ q, q ∈ Ω₁.anchors ↔ q ∈ Ω.anchors) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Ω hn hinv
  by_cases hdone : Ω.HiddenDeadPinned Γ (Env.PinnablePins Ω)
  · by_cases hlow : Ω.LowerableLive
    · obtain ⟨π, hπ⟩ := hlow
      obtain ⟨x, root, out, ℓ, α₀, τ_p_0, τ_p, v_c, hget, hm, hpa, hw, hlive, hr₁, hinv₁, hto₁,
        hhid₁⟩ := hπ.lowerLive hinv
      have hi : π.pos < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
      have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
      have hget₁ : (Ω.update π.pos out).bindings[π.pos]? = some (.named x, out) := by
        rw [Env.bindings_update Ω π.pos out hget, List.getElem?_set_self hi]
      have hl₁ : (Ω.update π.pos out).lookup π.pos = some out := by
        simp [Env.lookup, hget₁]
      have hm₁ : Read out π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := hw.readback
      obtain ⟨out₂, hw₂⟩ := read_write_exists hm₁
        (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c)
      have hew₂ : EnvWrite (Ω.update π.pos out) π
          (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c)
          ((Ω.update π.pos out).update π.pos out₂) := .base hl₁ hw₂ rfl
      have hloc₁ : π.pos < (Ω.update π.pos out).curFrame.bindings.length ∨
          ¬ out.VisibleAlong π.projs := by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          -, -, hnv, -, -⟩ := hπ
        refine .inr fun hv => hnv ⟨x, root, hget,
          (Write.visibleAlong_iff hw π.projs (fun e S he => ?_)).mp hv⟩
        have := congrArg List.length he
        simp at this
      obtain ⟨hr₂, hinv₂, hto₂⟩ := hinv₁.pinDeadMutBorrow hget₁ hm₁ (hw.pinAlong hpa)
        (by
          rw [(EnvWrite.hctx_eq (Γ := Γ) (.base hl hw rfl) (.base hl hm)
            (by simp [Value.folds]))]
          exact hlive) hew₂ hloc₁
      have hlt₁ : (Ω.update π.pos out).mbWeight < Ω.mbWeight :=
        Env.mbWeight_update_lt hget hm hw (by simp [Value.mbWeight])
      have hlt₂ : ((Ω.update π.pos out).update π.pos out₂).mbWeight <
          (Ω.update π.pos out).mbWeight :=
        Env.mbWeight_update_lt hget₁ hm₁ hw₂ (by simp [Value.mbWeight])
      have hup₁ : (Ω.update π.pos out).upConstraints = Ω.upConstraints :=
        Env.upConstraints_update ..
      have hanc₁ : ∀ q, q ∈ (Ω.update π.pos out).anchors ↔ q ∈ Ω.anchors :=
        EnvWrite.anchors_iff_of_folds (.base hl hw rfl) (.base hl hm) (by simp [Value.folds])
      have hup₂ : ((Ω.update π.pos out).update π.pos out₂).upConstraints =
          (Ω.update π.pos out).upConstraints := Env.upConstraints_update ..
      have hhid₂ : ((Ω.update π.pos out).update π.pos out₂).hidden =
          (Ω.update π.pos out).hidden :=
        EnvWrite.hidden_eq hew₂ (.base hl₁ hm₁) (by simp only [Value.hidden])
      have hanc₂ : ∀ q, q ∈ ((Ω.update π.pos out).update π.pos out₂).anchors ↔
          q ∈ (Ω.update π.pos out).anchors :=
        EnvWrite.anchors_iff_of_folds hew₂ (.base hl₁ hm₁) (by simp [Value.folds])
      obtain ⟨Ω₃, hr₃, hinv₃, hto₃, hp₃, hl₃, hup₃, hhid₃, hanc₃⟩ := ih _ (by omega) _ rfl hinv₂
      exact ⟨Ω₃, hr₁.trans (hr₂.trans hr₃), hinv₃, by rw [hto₃, hto₂, hto₁], hp₃, hl₃,
        hup₃.trans (hup₂.trans hup₁), hhid₃.trans (hhid₂.trans hhid₁),
        fun q => (hanc₃ q).trans ((hanc₂ q).trans (hanc₁ q))⟩
    · exact ⟨Ω, .refl, hinv, rfl, hdone, hlow, rfl, rfl, fun _ => Iff.rfl⟩
  · simp only [Env.HiddenDeadPinned, not_forall, not_not] at hdone
    obtain ⟨π, x, root, ℓ, α₀, τ_p_0, τ_p, v_c, hget, hrr, ⟨-, hal⟩, hnp, hα₀⟩ := hdone
    have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
    have hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := .base hl hrr
    -- L7.2: the dead borrow lies at a path pinnable for its hidden `α₀`, so `α₀` is protected
    exact absurd (hinv.hiddenPinned2.real π ℓ α₀ none τ_p_0 τ_p v_c hr
      ⟨x, root, hget, hal _ _ _ _ _ hrr⟩ hα₀) hnp

/-- **A retargeting as a reorganization**: policy P's pins (`pin_hidden_dead_aux`), then the
    retargeting of the pinned environment (`Env.exists_retargeted_subtype_pinned`). -/
theorem Env.exists_retargeted_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.Env.Subtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.ValidLifetimes Γ Ω_r')
    (hD : D.WellFormed)
    (hup_r' : ∀ c ∈ Ω.upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) →
      ∀ x τ, (x, τ) ∈ Ω_r'.bindings → β ∉ τ.lifetimes) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω_r' ∧
      (∀ Γ_bc, Env.UpIsolated Γ_bc Γ Ω → Env.UpIsolated Γ_bc Γ Ω') := by
  obtain ⟨Ω₁, hr₁, hinv₁, hto₁, hpin₁, hlow₁, hup₁, hhid₁, hanc₁⟩ :=
    pin_hidden_dead_aux _ Ω rfl hinv
  obtain ⟨Ω', -, hsubtype, hinv', hto⟩ :=
    Env.exists_retargeted_subtype_pinned hinv₁ hpin₁ (low := Ω₁.LowerableLiveAt)
      (fun ρ hρ => hlow₁ ⟨ρ, hρ⟩) (hto₁ ▸ hsub) hall hD (by rw [hup₁]; exact hup_r')
  exact ⟨Ω', hr₁.trans (.single (DirectReorg.subtype rfl hsubtype
    hinv'.core.wellFormedAndLive.allLive
    (Env.VariantsValid.of_hidden hinv'.core.wellFormedAndLive.allLive hinv'.hiddenWf.2.2.1))),
    hinv', hto,
    fun Γ_bc hiso => (hiso.of_anchors_hidden hup₁ (fun _ h => hhid₁ ▸ h)
      (fun _ h => (hanc₁ _).mp h)).envSubtype hsubtype⟩

/-- **Reorg-Subtype is simulated** (`Env.exists_retargeted_sim`). -/
theorem reorganization_subtype_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.Env.Subtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.ValidLifetimes Γ Ω_r')
    (hD : D.WellFormed)
    (hup_r' : ∀ c ∈ Ω.upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) →
      ∀ x τ, (x, τ) ∈ Ω_r'.bindings → β ∉ τ.lifetimes) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω_r' ∧
      (∀ Γ_bc, Env.UpIsolated Γ_bc Γ Ω → Env.UpIsolated Γ_bc Γ Ω') :=
  Env.exists_retargeted_sim hinv hsub hall hD hup_r'

private theorem bindings_toBC_closed {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hw : Env.WellFormedAndLive D Δ Γ Ω) :
    ∀ p ∈ Ω.toBC.bindings, p.2.Closed := by
  intro p hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hp
  have hmem := Env.mem_bindings_of_mem_curFrame hm
  have hv := ((hw.bindingsWf (b, v) hmem).weak hw.declsWf).toBC_closed
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      exact he ▸ hv

/-- The BC views of the current frame's named bindings are valid in `Γ`: they are valid in
    `Γ ∪ {hidden(Ω), ∅}` and avoid the hidden lifetimes (`hidden_wf`). -/
private theorem bindings_toBC_allValid {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hw : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) :
    BC.Env.ValidLifetimes Γ Ω.toBC := by
  intro y τ hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hp
  have hmem := Env.mem_bindings_of_mem_curFrame hm
  have hl := hw.allLive (b, v) hmem
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hσ := toBC_allLive ((hw.bindingsWf (_, v) hmem).weak hw.declsWf) hl rfl
      have hnh : ∀ a ∈ v.toBC.lifetimes, a ∉ Ω.hidden := hhw.not_mem_named hmem
      exact hσ.mono_on fun a ha hlive =>
        ((BC.LftCtx.extend_nil_live Γ Ω.hidden a).1
          (BC.LftLive.hctx_iff.mp hlive)).resolve_right (hnh a ha)

/-- P7. The hidden lifetimes of `Ω` are moved away from any finite set `X` of lifetimes,
    keeping `sim_inv` and the BC view (`reports/bc3-llbca-design.md` § 4, the steps whose output
    context or collapse mentions lifetimes that may be hidden). Reorg-SubstLifetimes applies the
    permutation `ρ` exchanging the hidden lifetimes of `X` with fresh ones: it is injective and
    fixes `lifetimes(Γ)` (disjoint from `hidden(Ω)` by `hidden_wf`), so the context is unchanged.
    It also fixes the lifetimes of the BC views of the named bindings outside their layout
    annotations, so the BC view only changes in its layout annotations, and Reorg-Subtype
    restores it (layout-equivalent types are subtypes of each other). -/
theorem reorganization_renameHiddenAway_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (X : Finset Lifetime)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ Ω' ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω.toBC ∧
      (∀ x ∈ X, x ∉ Ω'.hidden) ∧
      (∀ Γ_bc, (∀ a ∈ Γ_bc.lifetimes, a ∈ Γ.lifetimes) →
        Env.UpIsolated Γ_bc Γ Ω → Env.UpIsolated Γ_bc Γ Ω') := by
  classical
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hhw : Env.HiddenWf Γ Ω := hcons ▸ hinv.hiddenWf
  have hw : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hw.declsWf
  let H : List Lifetime := Ω.hidden.filter (· ∈ X)
  let V : Finset Lifetime := (Ω.toBC.bindings.flatMap fun p => p.2.lifetimes.toList).toFinset
  obtain ⟨H', hlen, hnd', hfresh⟩ :=
    BorrowCheck.BC.Lifetime.exists_fresh_list (X ∪ Γ.lifetimes ∪ Ω.hidden.toFinset ∪ V) H.length
  let ρ := BC.Lifetime.swapList H H'
  have hnd : H.Nodup := hhw.1.filter _
  have hHhid : ∀ h ∈ H, h ∈ Ω.hidden := fun h hh => (List.mem_filter.mp hh).1
  have hdisj : ∀ h ∈ H, h ∉ H' := fun h hh hh' =>
    hfresh h hh' (by simp [hHhid h hh])
  have hfix : ∀ a, a ∉ Ω.hidden → a ∉ H' → ρ a = a := fun a ha ha' =>
    BC.Lifetime.swapList_fix (fun hh => ha (hHhid a hh)) ha'
  have hΓfix : ∀ a ∈ Γ.lifetimes, ρ a = a := by
    intro a ha
    refine hfix a (fun hh => ?_) (fun hh => hfresh a hh (by simp [ha]))
    have hmem : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, ha⟩
    rw [hhw.2.1] at hmem
    exact Finset.notMem_empty a hmem
  have hfrozen : ∀ a ∈ Γ.frozen, ρ a = a := fun a ha =>
    hΓfix a (by simp [BC.LftCtx.lifetimes, ha])
  have hΓ : BC.LftCtx.substLifetimes ρ Γ = Γ := BC.LftCtx.substLifetimes_eq_self ρ hΓfix
  have hinv₁ := hinv.substLifetimes_of_injective ρ ρ.injective hfrozen Env.exposedSubstBack_m258B (hp3f := fun _ =>
    Env.SimInvariant.outerSubstLoans_m98I ρ (.of_injective ρ.injective) hinv (.of_injective ρ.injective _))
    (hplf := fun _ =>
      Env.SimInvariant.outerSubstPromise_m98I ρ (.of_injective ρ.injective) hinv (.of_injective ρ.injective _))
    (hnff := fun _ => Env.SimInvariant.outerNFSynSubst_m354A ρ (.of_injective ρ.injective) hinv)
    (hmbf := fun _ => Env.SimInvariant.outerMbSynSubst_m367B ρ (.of_injective ρ.injective) hinv)
  rw [hΓ] at hinv₁
  have hnamed : ∀ p ∈ Ω.toBC.bindings, ∀ a ∈ p.2.lifetimes, ρ a = a := by
    intro p hp a ha
    refine hfix a ?_ (fun hh => hfresh a hh (by
      simp only [Finset.mem_union]
      exact Or.inr (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨p, hp, by simpa using ha⟩))))
    obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hp
    cases b with
    | anon => simp at he
    | named x =>
        simp only [Option.some.injEq] at he
        subst p
        exact hhw.not_mem_named (Env.mem_bindings_of_mem_curFrame hm) a ha
  have hsub : BC.Env.Subtype D Δ.toBC Γ (Ω.substLifetimes ρ).toBC Ω.toBC := by
    rw [Env.toBC_substLifetimes, BC.Env.Subtype.iff_forall₂]
    unfold BC.Env.substLifetimes
    refine List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun p hp => ⟨rfl, ?_⟩)
    have hwf := bindings_toBC_wellFormed hw p hp
    have hcl := bindings_toBC_closed hw p hp
    have hle := BC.Ty.layoutEquivalent_mapOptLifetimes hD (k := Option.map ρ) rfl p.2 hwf
      hcl (fun x hx => by simp [hnamed p hp x hx])
    rw [← BC.Ty.substLifetimes_eq_mapOpt] at hle
    exact (hle.subtypeRecCS hD .regular Δ.toBC Γ ∅ hcl
      (BC.Ty.ClosedIn.substLifetimes ρ _ hcl) hwf
      (BC.Ty.WellFormedL.substLifetimes ρ hwf)).2
  have hup_r' : ∀ c ∈ (Ω.substLifetimes ρ).upConstraints, ∀ β,
      BC.LftLe Γ (some c.longer) (some β) →
      ∀ x τ, (x, τ) ∈ Ω.toBC.bindings → β ∉ τ.lifetimes := by
    intro c hc β hle x τ hmem hβ
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    have hup₀ : Env.UpWf Γ Ω := hcons ▸ hinv.upWf
    have hcl_fix : ρ c₀.longer = c₀.longer :=
      hΓfix c₀.longer (BC.LftCtx.live_sub_lifetimes Γ c₀.longer (hup₀.1 c₀ hc₀).2)
    change BC.LftLe Γ (some (ρ c₀.longer)) (some β) at hle
    rw [hcl_fix] at hle
    obtain ⟨⟨b, v⟩, hcur, he⟩ := List.mem_filterMap.mp hmem
    cases b with
    | anon => simp at he
    | named x' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact hup₀.2.1 c₀ hc₀ β hle x' v (Env.mem_bindings_of_mem_curFrame hcur) hβ
  obtain ⟨Ω₂, hret, hsubtype, hinv₂, hto⟩ :=
    Env.exists_retargeted_subtype hinv₁ hsub (bindings_toBC_allValid hw hhw) hD hup_r'
  have hhw₁ : Env.HiddenWf Γ (Ω.substLifetimes ρ) := by
    simpa [Env.consAnonList] using hinv₁.hiddenWf
  have hsubH := (hret.hiddenWf_selfref hhw₁).1
  refine ⟨Ω₂, (Reorg.single (DirectReorg.substLifetimes ρ.injective hfrozen hΓ rfl)).trans
    (Reorg.single (DirectReorg.subtype rfl hsubtype hinv₂.core.wellFormedAndLive.allLive
      (Env.VariantsValid.of_hidden hinv₂.core.wellFormedAndLive.allLive
        hinv₂.hiddenWf.2.2.1))),
    hinv₂, hto, ?_, fun Γ_bc hsubΓ hiso => ?_⟩
  · intro x hx hxH
    have hx₁ := hsubH x hxH
    rw [Env.hidden_substLifetimes] at hx₁
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx₁
    by_cases hH : h ∈ H
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hH
      have hρ : ρ H[i] = H'[i]'(hlen ▸ hi) :=
        BC.Lifetime.swapList_getElem hnd hnd' hdisj hlen.symm i hi
      rw [hρ] at hx
      exact hfresh _ (List.getElem_mem _)
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
    · have hh' : h ∉ H' := fun hh' => hfresh h hh' (by simp [hh])
      rw [show ρ h = h from BC.Lifetime.swapList_fix hH hh'] at hx
      exact hH (List.mem_filter.mpr ⟨hh, by simpa using hx⟩)
  · have hΓ_bc : Γ_bc.substLifetimes ρ = Γ_bc :=
      BC.LftCtx.substLifetimes_eq_self ρ fun a ha => hΓfix a (hsubΓ a ha)
    have hiso₁ := hiso.substLifetimes_inj ρ.injective
    rw [hΓ_bc, hΓ] at hiso₁
    exact hiso₁.envSubtype hsubtype

/-- Move all eliminated lifetimes and hidden lifetimes colliding with a finite set `X` (disjoint
    from `Γ_bc.live`) to fresh names, keeping `Γ_bc`, `Ω.toBC`, `ConservativeExt`,
    `Γ'_l.frozen = Γ_bc.frozen`, and `Env.UpIsolated`. -/
theorem reorganization_renameElimAway_sim {Δ : TyVarCtx}
    {Γ_bc Γ_l : BC.LftCtx} {Ω : Env} (X : Finset Lifetime)
    (hX_bc : ∀ x ∈ X, x ∉ Γ_bc.live)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hfrz : Γ_l.frozen = Γ_bc.frozen)
    (hiso : Env.UpIsolated Γ_bc Γ_l Ω)
    (hvalid_bc : BC.Env.ValidLifetimes Γ_bc Ω.toBC)
    (hinv : Env.SimInvariant D Δ Γ_l [] Ω) :
    ∃ Γ'_l Ω',
      Reorg D Δ Γ_l Ω Γ'_l Ω' ∧
      Env.SimInvariant D Δ Γ'_l [] Ω' ∧
      Ω'.toBC = Ω.toBC ∧
      BC.LftCtx.ConservativeExt Γ_bc Γ'_l ∧
      Γ'_l.frozen = Γ_bc.frozen ∧
      Env.UpIsolated Γ_bc Γ'_l Ω' ∧
      (∀ x ∈ X, x ∉ Γ'_l.lifetimes) ∧
      (∀ x ∈ X, x ∉ Ω'.hidden) := by
  classical
  have hcons0 : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hw : Env.WellFormedAndLive D Δ Γ_l Ω := hcons0 ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hw.declsWf
  let H : List Lifetime := (X ∩ (Γ_l.live ∪ Ω.hidden.toFinset)).toList
  obtain ⟨H', hlen, hnd', hfresh⟩ :=
    BorrowCheck.BC.Lifetime.exists_fresh_list
      (X ∪ Γ_l.lifetimes ∪ Ω.hidden.toFinset ∪ Γ_bc.lifetimes) H.length
  let ρ := BC.Lifetime.swapList H H'
  have hnd : H.Nodup := Finset.nodup_toList _
  have hHX : ∀ h ∈ H, h ∈ X := fun h hh => (Finset.mem_inter.mp (Finset.mem_toList.mp hh)).1
  have hdisj : ∀ h ∈ H, h ∉ H' := fun h hh hh' =>
    hfresh h hh' (by simp [hHX h hh])
  have hfix : ∀ a, a ∉ H → a ∉ H' → ρ a = a := fun a ha ha' =>
    BC.Lifetime.swapList_fix ha ha'
  have hΓ_bc_fix : ∀ a ∈ Γ_bc.lifetimes, ρ a = a := by
    intro a ha
    have hal : a ∈ Γ_bc.live := (BC.LftCtx.mem_lifetimes_iff_live Γ_bc).mp ha
    exact hfix a (fun hh => hX_bc a (hHX a hh) hal) (fun hh => hfresh a hh (by simp [ha]))
  have hΓ_bc_eq : Γ_bc.substLifetimes ρ = Γ_bc :=
    BC.LftCtx.substLifetimes_eq_self ρ hΓ_bc_fix
  have hfrozen_l : ∀ a ∈ Γ_l.frozen, ρ a = a := fun a ha =>
    hΓ_bc_fix a (BC.LftCtx.live_sub_lifetimes Γ_bc a (Γ_bc.frozenLive (hfrz ▸ ha)))
  let Γ'_l := Γ_l.substLifetimes ρ
  have hcons₁ : BC.LftCtx.ConservativeExt Γ_bc Γ'_l := by
    rw [← hΓ_bc_eq]
    exact hcons.substLifetimes_inj ρ.injective
  have hfrz₁ : Γ'_l.frozen = Γ_bc.frozen := by
    change Γ_l.frozen.image ρ = Γ_bc.frozen
    rw [Finset.image_congr (fun a ha => hfrozen_l a ha), Finset.image_id', hfrz]
  have hiso₁ : Env.UpIsolated Γ_bc Γ'_l (Ω.substLifetimes ρ) := by
    rw [← hΓ_bc_eq]
    exact hiso.substLifetimes_inj ρ.injective
  have hinv₁ : Env.SimInvariant D Δ Γ'_l [] (Ω.substLifetimes ρ) :=
    hinv.substLifetimes_of_injective ρ ρ.injective hfrozen_l Env.exposedSubstBack_m258B
      (hp3f := fun _ => Env.SimInvariant.outerSubstLoans_m98I ρ (.of_injective ρ.injective) hinv
        (.of_injective ρ.injective _))
      (hplf := fun _ => Env.SimInvariant.outerSubstPromise_m98I ρ (.of_injective ρ.injective) hinv
        (.of_injective ρ.injective _))
      (hnff := fun _ => Env.SimInvariant.outerNFSynSubst_m354A ρ (.of_injective ρ.injective) hinv)
      (hmbf := fun _ => Env.SimInvariant.outerMbSynSubst_m367B ρ (.of_injective ρ.injective) hinv)
  have hnamed : ∀ p ∈ Ω.toBC.bindings, ∀ a ∈ p.2.lifetimes, ρ a = a := fun p hp a ha =>
    hΓ_bc_fix a (BC.LftCtx.live_sub_lifetimes Γ_bc a
      (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalid_bc p.1 p.2 hp) a ha))
  have hsub : BC.Env.Subtype D Δ.toBC Γ'_l (Ω.substLifetimes ρ).toBC Ω.toBC := by
    rw [Env.toBC_substLifetimes, BC.Env.Subtype.iff_forall₂]
    unfold BC.Env.substLifetimes
    refine List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun p hp => ⟨rfl, ?_⟩)
    have hwf := bindings_toBC_wellFormed hw p hp
    have hcl := bindings_toBC_closed hw p hp
    have hle := BC.Ty.layoutEquivalent_mapOptLifetimes hD (k := Option.map ρ) rfl p.2 hwf
      hcl (fun x hx => by simp [hnamed p hp x hx])
    rw [← BC.Ty.substLifetimes_eq_mapOpt] at hle
    exact (hle.subtypeRecCS hD .regular Δ.toBC Γ'_l ∅ hcl
      (BC.Ty.ClosedIn.substLifetimes ρ _ hcl) hwf
      (BC.Ty.WellFormedL.substLifetimes ρ hwf)).2
  obtain ⟨Ω₂, hret, hsubtype, hinv₂, hto⟩ := Env.exists_retargeted_subtype hinv₁ hsub
    (hcons₁.validLifetimes_env hvalid_bc) hD (hiso₁.hup_r' hvalid_bc)
  have hhw₁ : Env.HiddenWf Γ'_l (Ω.substLifetimes ρ) := by
    simpa [Env.consAnonList] using hinv₁.hiddenWf
  have hsubH := (hret.hiddenWf_selfref hhw₁).1
  have hnot_map : ∀ y, (y ∈ Γ_l.live ∨ y ∈ Ω.hidden) → ρ y ∉ X := by
    intro y hy hρy
    by_cases hH : y ∈ H
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hH
      have hρ : ρ H[i] = H'[i]'(hlen ▸ hi) :=
        BC.Lifetime.swapList_getElem hnd hnd' hdisj hlen.symm i hi
      rw [hρ] at hρy
      exact hfresh _ (List.getElem_mem _)
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hρy)))
    · have hy' : y ∉ H' := fun hh' => hfresh y hh' (by
        rcases hy with hl | hh
        · simp [BC.LftCtx.live_sub_lifetimes Γ_l y hl]
        · simp [hh])
      rw [hfix y hH hy'] at hρy
      refine hH (Finset.mem_toList.mpr (Finset.mem_inter.mpr ⟨hρy, ?_⟩))
      rcases hy with hl | hh
      · exact Finset.mem_union_left _ hl
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hh)
  refine ⟨Γ'_l, Ω₂,
    (Reorg.single (DirectReorg.substLifetimes ρ.injective hfrozen_l rfl rfl)).trans
      (Reorg.single (DirectReorg.subtype rfl hsubtype hinv₂.core.wellFormedAndLive.allLive
        (Env.VariantsValid.of_hidden hinv₂.core.wellFormedAndLive.allLive
          hinv₂.hiddenWf.2.2.1))),
    hinv₂, hto, hcons₁, hfrz₁, hiso₁.envSubtype hsubtype, ?_, ?_⟩
  · intro x hx hxL
    have hx' : x ∈ Γ'_l.live := (BC.LftCtx.mem_lifetimes_iff_live Γ'_l).mp hxL
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    exact hnot_map y (.inl hy) hx
  · intro x hx hxH
    have hx₁ := hsubH x hxH
    rw [Env.hidden_substLifetimes] at hx₁
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx₁
    exact hnot_map y (.inr hy) hx

/-- `Reorg-CollapseLifetimes`. The hidden lifetimes are first moved away from
    `α` and `β` (`reorganization_renameHiddenAway_sim`); the witness is then the substituted
    environment, as for `Reorg-SubstLifetimes`, and the invariant transport is
    `Env.SimInvariant.substLifetimes_of_collapse`. The frozen guard
    `∀ α ∈ Γ.frozen, σ α = α` that `Reorg-SubstLifetimes` states as a premise is here a
    consequence of `α ∉ Γ.frozen`: every frozen lifetime differs from `α`, hence is fixed by
    `σ`. -/
theorem reorganization_collapseLifetimes_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {σ : Lifetime → Lifetime}
    {α β : Lifetime}
    (hσ : σ α = β)
    (heq : BC.LftEq Γ (some α) (some β))
    (hfrz : α ∉ Γ.frozen)
    (hfix : ∀ α' ≠ α, σ α' = α')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω',
      Reorg D Δ Γ Ω (BC.LftCtx.substLifetimes σ Γ) Ω' ∧
      Env.SimInvariant D Δ (BC.LftCtx.substLifetimes σ Γ) [] Ω' ∧
      Ω'.toBC = BC.Env.substLifetimes σ Ω.toBC := by
  have hfixes : ∀ γ ∈ Γ.frozen, σ γ = γ :=
    fun γ hγ => hfix γ (fun hγα => hfrz (hγα ▸ hγ))
  obtain ⟨Ω₁, hr₁, hinv₁, hbc₁, hX, -⟩ := reorganization_renameHiddenAway_sim {α, β} hinv
  have hαH : α ∉ Ω₁.hidden := hX α (by simp)
  have hβH : β ∉ Ω₁.hidden := hX β (by simp)
  refine ⟨Ω₁.substLifetimes σ, hr₁.trans (Reorg.single ?_), ?_, ?_⟩
  · exact DirectReorg.collapseLifetimes hσ heq hfrz hfix hαH hβH rfl rfl
  · have hH := collapse_fixesHidden (Ω := Ω₁) hσ hfix hαH hβH
    exact hinv₁.substLifetimes_of_collapse σ hσ heq hfix hfixes hαH hβH Env.exposedSubstBack_m258B (hp3f := fun _ =>
      Env.SimInvariant.outerSubstLoans_m98I σ (.of_collapse hσ heq hfix) hinv₁
        fun η hη y he => hH.2 η hη y (he.trans (hH.1 η hη)))
      (hplf := fun _ => Env.SimInvariant.outerSubstPromise_m98I σ (.of_collapse hσ heq hfix) hinv₁
        fun η hη y he => hH.2 η hη y (he.trans (hH.1 η hη)))
      (hnff := fun _ => Env.SimInvariant.outerNFSynSubst_m354A σ (.of_collapse hσ heq hfix) hinv₁)
      (hmbf := fun _ => Env.SimInvariant.outerMbSynSubst_m367B σ (.of_collapse hσ heq hfix) hinv₁)
  · rw [Env.toBC_substLifetimes, hbc₁]

private theorem bindings_toBCWithSymbolicIds_closed
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolicId → SymbolicId) :
    ∀ p ∈ (Ω.toBCWithSymbolicIds σ).bindings, p.2.Closed := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact BC.Ty.ClosedIn.substSymbolicIds σ (bindings_toBC_closed hw q hq)

private theorem bindings_toBCWithSymbolicIds_wellFormed
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hw : Env.WellFormedAndLive D Δ Γ Ω) (σ : SymbolicId → SymbolicId) :
    ∀ p ∈ (Ω.toBCWithSymbolicIds σ).bindings, p.2.WellFormedL D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (bindings_toBC_wellFormed hw q hq).substSymbolicIds
    (BC.Ty.ClosedIn.toLCv (bindings_toBC_closed hw q hq)) σ

theorem reorganization_subtype_simWithSymbolicIds {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {Ω_r' : BC.Env} {σ : SymbolicId → SymbolicId}
    (hinjective : Function.Injective σ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.Env.Subtype D Δ.toBC Γ (Ω.toBCWithSymbolicIds σ) Ω_r')
    (hall : BC.Env.ValidLifetimes Γ Ω_r') (hD : D.WellFormed)
    (hup_r' : ∀ c ∈ Ω.upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) →
      ∀ x τ, (x, τ) ∈ Ω_r'.bindings → β ∉ τ.lifetimes) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      (∀ Γ_bc, Env.UpIsolated Γ_bc Γ Ω → Env.UpIsolated Γ_bc Γ Ω') ∧
      ∃ σ', Function.Injective σ' ∧ Ω'.toBCWithSymbolicIds σ' = Ω_r' := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω.symbolicIds
  have hinput : Ω.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds σ :=
    Ω.toBCWithSymbolicIds_congr_of_symbolicIds hη
  rw [← hinput] at hsub
  have hw := bindings_toBCWithSymbolicIds_wellFormed hinv.core.wellFormedAndLive η
  have hsub₀ := envSubtype_substSymbolicIds η.symm hD hw
    (bindings_toBCWithSymbolicIds_closed hinv.core.wellFormedAndLive η) hsub
  rw [toBCWithSymbolicIds_perm_pullback] at hsub₀
  have hall₀ : BC.Env.ValidLifetimes Γ (Ω_r'.substSymbolicIds η.symm) := by
    intro x τ hp
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
    exact (allValidLifetimes_substSymbolicIds η.symm Γ q.2).mpr (hall q.1 q.2 hq)
  have hup₀ : ∀ c ∈ Ω.upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) →
      ∀ x τ, (x, τ) ∈ (Ω_r'.substSymbolicIds η.symm).bindings → β ∉ τ.lifetimes := by
    intro c hc β hle x τ hp hβ
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
    rw [BC.Ty.lifetimes_substSymbols] at hβ
    exact hup_r' c hc β hle q.1 q.2 hq hβ
  obtain ⟨Ω', hr, hi, he, hiso⟩ := reorganization_subtype_sim hinv hsub₀ hall₀ hD hup₀
  exact ⟨Ω', hr, hi, hiso, η, η.injective,
    (congrArg (BC.Env.substSymbolicIds η) he).trans (env_substSymbolicIds_perm_symm ..)⟩

/-- The regular End with symbols. Since round 27 it routes through the Call-path End lemma
    `Call.reorganization_endLifetimes_frameTransport` (no longer through `kitTODO`). -/
theorem reorganization_endLifetimes_simWithSymbolicIds {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env} {σ : SymbolicId → SymbolicId}
    (hinjective : Function.Injective σ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hall : BC.Env.Endable D Δ.toBC (Γ.kill Alpha) (Ω.toBCWithSymbolicIds σ))
    (hend : BC.Env.EndLifetimes D (Γ.kill Alpha) (Ω.toBCWithSymbolicIds σ) Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω', Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' ∧
      Ω'.upConstraints = Ω.upConstraints ∧
      (∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) ∧
      (∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) ∧
      ∃ σ', Function.Injective σ' ∧ Ω'.toBCWithSymbolicIds σ' = Ω_r' := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω.symbolicIds
  have hinput : Ω.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds σ :=
    Ω.toBCWithSymbolicIds_congr_of_symbolicIds hη
  rw [← hinput] at hall hend
  have hw := bindings_toBCWithSymbolicIds_wellFormed hinv.core.wellFormedAndLive η
  have hall₀ := hall.substSymbolicIdsRec hD hw
    (bindings_toBCWithSymbolicIds_closed hinv.core.wellFormedAndLive η) η.symm
  have hend₀ := hend.substSymbolicIds η.symm
  rw [toBCWithSymbolicIds_perm_pullback] at hall₀ hend₀
  have hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ := by
    have h := hinv.varFrozen
    simp only [Env.consAnonList_nil] at h
    exact h
  obtain ⟨Ω', hr, hi, he, -, -, -, -, hhid, -, -, hup, hanc⟩ :=
    Call.reorganization_endLifetimes_frameTransport (Γ₀ := Γ) (Φ := fun _ => Γ.frozen)
      subset_rfl hinv hgroup hup_live hall₀ hend₀ hvars
  exact ⟨Ω', hr, hi, hup, hhid, hanc, η, η.injective,
    (congrArg (BC.Env.substSymbolicIds η) he).trans (env_substSymbolicIds_perm_symm ..)⟩

/-- `hidden_wf` only reads the lifetimes of the context, which are its live lifetimes. -/
theorem Env.HiddenWf.of_live {Γ Γ' : BC.LftCtx} {Ω : Env} (h : Env.HiddenWf Γ Ω)
    (hl : ∀ a, a ∈ Γ'.live → a ∈ Γ.live) : Env.HiddenWf Γ' Ω := by
  obtain ⟨hnd, hdisj, hnamed, hanc⟩ := h
  refine ⟨hnd, ?_, hnamed, hanc⟩
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨hah, hal⟩ := Finset.mem_inter.mp ha
  have hmem : a ∈ Γ.lifetimes :=
    (BC.LftCtx.mem_lifetimes_iff_live Γ).mpr (hl a ((BC.LftCtx.mem_lifetimes_iff_live Γ').mp hal))
  exact Finset.notMem_empty a (hdisj ▸ Finset.mem_inter.mpr ⟨hah, hmem⟩)

/-- **The simulation invariant transports along a two-way lifetime-context
    inclusion.** Every component of `Env.SimInvariant` that mentions the
    lifetime context does so through `Γ ⊢ α`, `Γ ⊢ α ≤ β`, `Γ ⊢ dead(α)`, or
    `Γ.frozen`, and mutual `LftCtx.Le` equates all four: the live sets and the
    frozen sets are equal by double inclusion, and the derivable orderings are
    equal by the third component, hence so are the dead lifetimes. The transport
    is therefore `Env.SimInvariant.mono` applied in the forward direction, with
    the backward inclusion supplying the anti-monotone side conditions
    `hDeadBack`. Context validity is intrinsic. -/
theorem Env.SimInvariant.equiv {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω : Env}
    (hle : BC.LftCtx.Le Γ Γ') (hge : BC.LftCtx.Le Γ' Γ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ' [] Ω := by
  /- `LftCtx.frozenOnly` only reads `Γ.frozen` and the derivable orderings, so
     it too is preserved; the forgettability of the type-variable
     concretizations follows by `Forgettable.mono`. -/
  have hfrozenCtx : BC.Ctx.Le Γ.frozenOnly Γ'.frozenOnly := by
    constructor
    · intro c hc
      have hc := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
      exact BC.LftLe.assum
        (BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr
          ⟨hle.2.1 _ hc.1, hle.2.1 _ hc.2.1, hle.2.2 _ _ hc.2.2⟩)
    · intro x hx
      exact BC.LftDead.dead rfl (fun hfrozen => hx (hge.2.1 x hfrozen))
  refine hinv.mono (BC.Ctx.Le.of_lftCtxLe hle hge) hle.2.1
    (fun _ hdead => (BC.Ctx.Le.of_lftCtxLe hge hle).lftDead hdead)
    hle.1
    (fun hlookup =>
      BC.Ty.AllFrozen.mono hle.2.1
        (hinv.core.wellFormedAndLive.tyVarsWf.frozen hlookup))
    (fun hconstraint => ?_) (hinv.hiddenWf.of_live (fun a ha => hge.1 a ha))
    (hinv.upWf.of_equiv hle hge)
  obtain ⟨τ, hlookup, hforget⟩ :=
    hinv.core.wellFormedAndLive.tyVarsWf.forget hconstraint
  exact ⟨τ, hlookup, hforget.mono hfrozenCtx⟩

private theorem reorganization_freshLifetime_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {α : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hfresh : Γ.fresh α) :
    ∃ Ω',
      Reorg D Δ Γ Ω (Γ.addLive α) Ω' ∧
      Env.SimInvariant D Δ (Γ.addLive α) [] Ω' ∧
      Ω'.toBC = Ω.toBC := by
  obtain ⟨Ω₁, hr₁, hinv₁, hbc₁, hX, -⟩ := reorganization_renameHiddenAway_sim {α} hinv
  have hup₁ : ∀ c ∈ Ω₁.upConstraints, c.longer ≠ α := fun c hc he =>
    hfresh.1 (he ▸ (hinv₁.upWf.1 c hc).2)
  exact ⟨Ω₁, hr₁.trans (Reorg.single (DirectReorg.freshLifetime hfresh rfl rfl)),
    Env.SimInvariant.addLive hfresh (hX α (Finset.mem_singleton_self α)) hup₁ hinv₁, hbc₁⟩

/-- Adding a constraint between live lifetimes preserves the simulation
    invariant: it only adds orderings and never kills a lifetime. -/
theorem Env.SimInvariant.addConstraint {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hα : BC.LftLive Γ α) (hβ : BC.LftLive Γ β)
    (hguard : (∀ c ∈ Ω.upConstraints, ¬ BC.LftLe Γ (some c.longer) (some α)) ∨
      (∀ γ, BC.LftLe Γ (some β) (some γ) →
        ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → γ ∉ v.toBC.lifetimes)) :
    Env.SimInvariant D Δ (Γ.addConstraint ⟨α, β⟩) [] Ω := by
  let Γ' := Γ.addConstraint ⟨α, β⟩
  have hctx : BC.Ctx.Le Γ Γ' :=
    BC.Ctx.Le.addConstraint ⟨α, β⟩
  have hlive : ∀ γ, BC.LftLive Γ γ → BC.LftLive Γ' γ :=
    fun _ hγ => hγ
  have hfrozenCtx : BC.Ctx.Le Γ.frozenOnly Γ'.frozenOnly := by
    constructor
    · intro c hc
      have hc := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
      exact BC.LftLe.assum
        (BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr
          ⟨hc.1, hc.2.1, hctx.lftLe hc.2.2⟩)
    · intro γ hnot
      exact BC.LftDead.dead rfl (fun hlive => hnot (by
        simpa [Γ', BC.LftCtx.frozenOnly, BC.LftCtx.addConstraint,
          BC.LftLive] using hlive))
  /- Adding a constraint leaves the live set alone, so it can only *add*
     lifetime orderings, never kill a lifetime: in the well-formed extended
     context deadness is exactly non-liveness. -/
  have hDeadBack : ∀ γ : Option Lifetime,
      BC.LftDead Γ' γ → BC.LftDead Γ γ := by
    intro γ hdead
    cases γ with
    | none => exact (BC.LftDead.emptyDead rfl)
    | some x =>
        refine BC.LftDead.dead rfl (fun hlive => ?_)
        exact hdead.not_live
          (by simpa [Γ', BC.LftCtx.addConstraint, BC.LftLive] using hlive)
  exact hinv.mono hctx (fun _ hγ => hγ) hDeadBack hlive
    (fun hlookup => by
      exact BC.Ty.AllFrozen.mono (Γ := Γ) (Γ' := Γ') (fun _ hγ => hγ)
        (hinv.core.wellFormedAndLive.tyVarsWf.frozen hlookup))
    (fun hconstraint => by
      obtain ⟨τ, hlookup, hforget⟩ :=
        hinv.core.wellFormedAndLive.tyVarsWf.forget hconstraint
      exact ⟨τ, hlookup, hforget.mono hfrozenCtx⟩)
    (hinv.hiddenWf.of_live (fun _ ha => ha))
    (hinv.upWf.addConstraint hguard)

private theorem reorganization_addConstraint_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hα : BC.LftLive Γ α) (hβ : BC.LftLive Γ β)
    (hguard : (∀ c ∈ Ω.upConstraints, ¬ BC.LftLe Γ (some c.longer) (some α)) ∨
      (∀ γ, BC.LftLe Γ (some β) (some γ) →
        ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → γ ∉ v.toBC.lifetimes)) :
    ∃ Ω',
      Reorg D Δ Γ Ω (Γ.addConstraint ⟨α, β⟩) Ω' ∧
      Env.SimInvariant D Δ (Γ.addConstraint ⟨α, β⟩) [] Ω' ∧
      Ω'.toBC = Ω.toBC :=
  ⟨Ω, Reorg.single (DirectReorg.addConstraint hα hβ rfl rfl), hinv.addConstraint hα hβ hguard, rfl⟩

private theorem symbolicIds_lifetimes_commute (σ : SymbolicId → SymbolicId)
    (ρ : Lifetime → Lifetime) (v : BC.Ty) :
    (v.substLifetimes ρ).substSymbolicIds σ = (v.substSymbolicIds σ).substLifetimes ρ := by
  induction v using BC.Ty.induct with
  | lit | var | symbolic | bot =>
      simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, List.map_map, ih]
      congr 1
      exact List.map_congr_left ihs
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, ihp, ihc]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, ihp, ihc, ihf]
  | shrBorrow α v ih | mutLoan α v ih | shrLoan α v ih | box v ih =>
      simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, ih]
  | ifThenElse s t f iht ihf =>
      simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, iht, ihf]
  | tuple vs ih =>
      simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, List.map_map]
      congr 1
      exact List.map_congr_left ih
  | adt T αs vs ih =>
      simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, List.map_map]
      congr 1
      exact List.map_congr_left ih
  | cons T n ts vs iht ihv =>
      simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, List.map_map]
      congr 1
      exact List.map_congr_left ihv
  | variants T ts V iht ihV =>
      rw [BC.Ty.substLifetimes_variants, BC.Ty.substSymbolicIds_variants,
        BC.Ty.substSymbolicIds_variants, BC.Ty.substLifetimes_variants,
        BC.Variants.map_optMap_map, BC.Variants.map_optMap_map]
      congr 1
      exact BC.Variants.map_optMap_congr fun υs hυs =>
        List.map_congr_left fun υ hυ => ihV υs hυs υ hυ

private theorem env_symbolicIds_lifetimes_commute (σ : SymbolicId → SymbolicId)
    (ρ : Lifetime → Lifetime) (Ω : BC.Env) :
    (Ω.substLifetimes ρ).substSymbolicIds σ = (Ω.substSymbolicIds σ).substLifetimes ρ := by
  simp only [BC.Env.substLifetimes, BC.Env.substSymbolicIds, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (fun v => (p.1, v)) (symbolicIds_lifetimes_commute σ ρ p.2)

/-- **`Γ^Ω` reflection to `extendUp Γ γs U`** (`U = Ω.upConstraints.filter (·.shorter ∈ γs)`):
    the `extendUp` generalization of `BC.Subtype.hctx_reflect_extend`, discharging the upward
    constraints via `Env.UpWf` and `Env.UpHidShortcut`. -/
private theorem hctx_reflect_extendUp {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {γs : List Lifetime} (hD : D.WellFormed) (hnd : Ω.hidden.Nodup)
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hγh : ∀ a ∈ γs, a ∈ Ω.hidden)
    (hγ : ∀ c ∈ Env.hctxAnchors Γ Ω, c.longer ∉ γs)
    (hupWf : Env.UpWf Γ Ω) (hupHid : Env.UpHidShortcut Γ Ω)
    {τ₀ τ₁ : BC.Ty}
    (h₀ : ∀ x ∈ τ₀.lifetimes, x ∈ Ω.hidden → x ∈ γs)
    (h₁ : ∀ x ∈ τ₁.lifetimes, x ∈ Ω.hidden → x ∈ γs)
    (hw₀ : τ₀.WellFormed D Δ) (hw₁ : τ₁.WellFormed D Δ)
    (h : BC.Subtype D Δ (Env.hctx Γ Ω) ∅ τ₀ τ₁) :
    BC.Subtype D Δ (extendUp Γ γs (Ω.upConstraints.filter fun c => c.shorter ∈ γs.toFinset))
      ∅ τ₀ τ₁ := by
  let U := Ω.upConstraints.filter fun c => c.shorter ∈ γs.toFinset
  let Ξ' := extendUp Γ γs U
  have hU : ∀ c ∈ U, c.shorter ∈ γs.toFinset ∧ c.longer ∈ Γ.live := fun c hc => by
    obtain ⟨hcΩ, hcs⟩ := Finset.mem_filter.mp hc
    exact ⟨hcs, (hupWf.1 c hcΩ).2⟩
  have hliveΞ : Ξ'.live = Γ.live ∪ γs.toFinset := extendUp_live hU
  set x₀ := Env.freshOut Ξ'
  set ρ := Env.anchorRoot Γ Ω x₀
  have hfix : ∀ x, x ∉ Ω.hidden → ρ x = x := fun x hx =>
    HiddenCollapse.root_of_fixed (Env.anchorParent_fix hx)
  have hfixγ : ∀ x ∈ γs, ρ x = x := fun x hx =>
    HiddenCollapse.root_of_fixed (Env.anchorParent_of_not_longer fun c hc he => hγ c hc (he ▸ hx))
  have hedge : ∀ c ∈ Env.hctxAnchors Γ Ω, ρ c.shorter = ρ c.longer := fun c hc => by
    change HiddenCollapse.root _ _ _ = HiddenCollapse.root _ _ _
    rw [← Env.anchorParent_edge hnd hc, HiddenCollapse.root_edge]
  have hupM : ∀ c ∈ Env.hctxUp Γ Ω, BC.LftLe Ξ' (some (ρ c.shorter)) (some (ρ c.longer)) := by
    intro c hc
    obtain ⟨hcΩ, hsh_hid, hlg_live, hlg_nh⟩ := Env.mem_hctxUp.mp hc
    rw [hfix c.longer hlg_nh]
    by_cases hrl : ρ c.shorter ∈ Ξ'.live
    · have hne_x0 : ρ c.shorter ≠ x₀ := fun he =>
        Env.freshOut_not_mem Ξ' (show x₀ ∈ Ξ'.live from he ▸ hrl)
      have hex : ∃ k, Env.anchorParent Γ Ω ((Env.anchorParent Γ Ω)^[k] c.shorter) =
          (Env.anchorParent Γ Ω)^[k] c.shorter := by
        by_contra hno
        have hreq : ρ c.shorter = x₀ := by
          change HiddenCollapse.root (Env.anchorParent Γ Ω) x₀ c.shorter = x₀
          unfold HiddenCollapse.root
          rw [dif_neg hno]
        exact hne_x0 hreq
      have hroot_eq : ρ c.shorter = (Env.anchorParent Γ Ω)^[Classical.choose hex] c.shorter := by
        change HiddenCollapse.root (Env.anchorParent Γ Ω) x₀ c.shorter = _
        unfold HiddenCollapse.root
        rw [dif_pos hex]
      have hsubC : Γ.constraints ⊆ Ξ'.constraints :=
        fun d hd => (mem_extendUp_constraints hU).mpr (.inl hd)
      rcases Finset.mem_union.mp (hliveΞ ▸ hrl) with hrΓ | hrγ
      · have hreach : c.shorter ∈ Env.reach Ω {ρ c.shorter} := by
          rcases Env.anchorParent_iterate_mem_reach (Γ := Γ) (Ω := Ω)
              (Classical.choose hex) c.shorter with he | hr
          · rw [← hroot_eq] at he
            exact absurd (he ▸ hrΓ) (hX c.shorter hsh_hid)
          · rwa [← hroot_eq] at hr
        exact BC.LftLe.of_constraints_live hsubC
          (hupWf.2.2 (ρ c.shorter) hrΓ c hcΩ hreach) (ρ c.shorter) rfl hrΓ
      · rcases Env.anchorParent_iterate_mem_reach (Γ := Γ) (Ω := Ω)
            (Classical.choose hex) c.shorter with he | hr
        · rw [← hroot_eq] at he
          have hsh_γ : c.shorter ∈ γs.toFinset := he ▸ hrγ
          rw [he]
          exact .assum ((mem_extendUp_constraints hU).mpr
            (.inr (Finset.mem_filter.mpr ⟨hcΩ, hsh_γ⟩)))
        · rw [← hroot_eq] at hr
          have hr_hid : ρ c.shorter ∈ Ω.hidden := hγh _ (List.mem_toFinset.mp hrγ)
          obtain ⟨α, hαU, hαle⟩ := hupHid (ρ c.shorter) hr_hid c hcΩ hr
          have hα_live : α ∈ Γ.live := (hupWf.1 _ hαU).2
          exact .trans (.assum ((mem_extendUp_constraints hU).mpr
            (.inr (Finset.mem_filter.mpr ⟨hαU, hrγ⟩))))
            (BC.LftLe.of_constraints_live hsubC hαle α rfl hα_live)
    · exact .deadLe (.dead rfl hrl)
  have hm : BC.LftMorph (Option.map ρ) (Env.hctx Γ Ω) Ξ' :=
    Env.hctx_collapse_lftMorph ρ hX
      (fun k hk => (mem_extendUp_constraints hU).mpr (.inl hk))
      (fun x hxΓ hxH hl => by
        rcases Finset.mem_union.mp (hliveΞ ▸ hl) with h' | h'
        · exact hxΓ h'
        · exact hxH (hγh x (List.mem_toFinset.mp h')))
      hfix hedge hupM
  have hfix₀ : ∀ a ∈ τ₀.lifetimes, ρ a = id a := fun a ha => by
    by_cases hH : a ∈ Ω.hidden
    · exact hfixγ a (h₀ a ha hH)
    · exact hfix a hH
  have hfix₁ : ∀ a ∈ τ₁.lifetimes, ρ a = id a := fun a ha => by
    by_cases hH : a ∈ Ω.hidden
    · exact hfixγ a (h₁ a ha hH)
    · exact hfix a hH
  have hL₀ := BC.Ty.layoutEquivalent_substLifetimes_agree hD (τ₀.size + 1) τ₀
    (Nat.lt_succ_self _) hw₀.toLayout ρ id hfix₀
  have hL₁ := BC.Ty.layoutEquivalent_substLifetimes_agree hD (τ₁.size + 1) τ₁
    (Nat.lt_succ_self _) hw₁.toLayout ρ id hfix₁
  rw [BC.Ty.substLifetimes_id] at hL₀ hL₁
  have hρw₀ := hw₀.substLifetimes ρ
  have hρw₁ := hw₁.substLifetimes ρ
  have hc := h.collapse hm
  rw [Finset.image_empty] at hc
  have h₀' := (hL₀.subtypeRecCS hD .regular Δ Ξ' ∅ hρw₀.closed hw₀.closed
    hρw₀.toL hw₀.toL).2
  have h₁' := (hL₁.subtypeRecCS hD .regular Δ Ξ' ∅ hρw₁.closed hw₁.closed
    hρw₁.toL hw₁.toL).1
  exact BC.SubtypeM.trans h₀' (BC.SubtypeM.trans hc h₁')

/-- **The BC subtyping that ends a reveal.** After the normalization `ρ` (which fixes the
    lifetimes of `Γ`) and the plain unfold, the LLBCα view is a BC subtype of BC's Reorg-Unfold
    result in `extendUp Γ γs U`: elsewhere the two differ only in layout annotations renamed by
    `ρ`; at the place, the fields' views are subtypes of the declared field types (the field
    typing of the folded value, which only needs the lifetimes it mentions). -/
theorem unfold_bcEnvSubtype {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₀ Ω₁ : Env}
    {ρ : Lifetime → Lifetime} {η : Equiv.Perm SymbolicId} {p : BC.Place} {i_r i_l : Nat}
    {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty}
    {τs τs₁ : List BC.Ty} {υs : List Value} {γs : List Lifetime} {φ : Bool} {c : Nat}
    {Ω_r' : BC.Env} (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hinv₀ : Env.SimInvariantCore D Δ Γ Ω₀)
    (hup₀ : Env.UpWf Γ Ω₀)
    (hupHid : Env.UpHidShortcut Γ Ω₀)
    (hview : Ω₀.toBC = (Ω.substLifetimes ρ).toBC)
    (hρΓ : ∀ a ∈ Γ.lifetimes, ρ a = a)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p .mut
      (.adt T (αs.map BC.LftVar.ofOpt) τs) ⟨i_r, Pi⟩)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hwrite : BC.Env.Write (Ω.toBCWithSymbolicIds η) ⟨i_r, Pi⟩
      (.cons T c τs (T_d.fieldTypesExists c αs τs (γs.map some))) Ω_r')
    (hτ₁ : τs₁.map (BC.Ty.substSymbolicIds η) = τs.map (BC.Ty.substLifetimes ρ))
    (hpl₁ : Place Γ Ω₀ p .mut (.adt T c false (some (αs, θ₀)) τs₁ υs γs none φ)
      ⟨i_l, BC.PathElems.toLLBCA Pi⟩)
    (hm₁ : Ω₀.MutablePath ⟨i_l, BC.PathElems.toLLBCA Pi⟩
      (.adt T c false (some (αs, θ₀)) τs₁ υs γs none φ))
    (hu₁ : Ω₀.UnfoldedPath ⟨i_l, BC.PathElems.toLLBCA Pi⟩)
    (hγh : ∀ a ∈ γs, a ∈ Ω₀.hidden)
    (hH₁ : ∀ υ ∈ υs, ∀ a ∈ υ.toBC.lifetimes, a ∈ Ω₀.hidden → a ∈ γs)
    (hw₁ : EnvWrite Ω₀ ⟨i_l, BC.PathElems.toLLBCA Pi⟩
      (.adt T c true none τs₁ υs [] none false) Ω₁) :
    BC.Env.Subtype D Δ.toBC
      (extendUp Γ γs (Ω₀.upConstraints.filter fun c => c.shorter ∈ γs.toFinset))
      (Ω₁.toBCWithSymbolicIds η) Ω_r' := by
  have hcons : ∀ E : Env, Env.consAnonList [] E = E := fun _ => by simp [Env.consAnonList]
  have hw : Env.WellFormedAndLive D Δ Γ Ω := hcons Ω ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hcons Ω ▸ hinv.hiddenWf
  have hw₀ : Env.WellFormedAndLive D Δ Γ Ω₀ :=
    hcons Ω₀ ▸ hinv₀.core.wellFormedAndLive
  have hcc₀ : Ω₀.ClosedCycles :=
    hinv₀.closedCycles
  have hXwf : ∀ q ∈ (Ω.toBCWithSymbolicIds η).bindings, q.2.WellFormed D Δ.toBC := fun q hq =>
    BC.Ty.WellFormed.iff_closed_L.mpr
      ⟨bindings_toBCWithSymbolicIds_closed hw η q hq, bindings_toBCWithSymbolicIds_wellFormed hw η q hq⟩
  have hYwf : ∀ q ∈ (Ω₀.toBCWithSymbolicIds η).bindings,
      q.2.WellFormed D Δ.toBC := fun q hq =>
    BC.Ty.WellFormed.iff_closed_L.mpr
      ⟨bindings_toBCWithSymbolicIds_closed hw₀ η q hq, bindings_toBCWithSymbolicIds_wellFormed hw₀ η q hq⟩
  have hLEv : ∀ τ : BC.Ty, τ.WellFormed D Δ.toBC → τ.ValidLifetimes Γ →
      BC.Ty.LayoutEquivalent D (τ.substLifetimes ρ) τ := by
    intro τ hτw hτv
    have h := BC.Ty.layoutEquivalent_substLifetimes_agree hD (τ.size + 1) τ
      (Nat.lt_succ_self _) hτw.toLayout ρ id (fun a ha =>
        hρΓ a (BC.LftCtx.live_sub_lifetimes _ a (BC.Ty.lifetimes_allLive hτv a ha)))
    rwa [BC.Ty.substLifetimes_id] at h
  -- the normalized view is layout-equivalent to the view
  have hYX : BC.Env.LayoutEquivalent D (Ω₀.toBCWithSymbolicIds η)
      (Ω.toBCWithSymbolicIds η) := by
    have hYeq : Ω₀.toBCWithSymbolicIds η =
        (Ω.toBCWithSymbolicIds η).substLifetimes ρ := by
      simp only [Env.toBCWithSymbolicIds, hview, Env.toBC_substLifetimes]
      exact env_symbolicIds_lifetimes_commute (⇑η) ρ Ω.toBC
    rw [hYeq]
    unfold BC.Env.LayoutEquivalent
    simp only [BC.Env.substLifetimes]
    rw [List.forall₂_map_left_iff]
    refine List.forall₂_same.mpr fun q hq => ⟨rfl, hLEv q.2 (hXwf q hq) ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact (allValidLifetimes_substSymbolicIds η Γ r.2).mpr (bindings_toBC_allValid hw hhw r.1 r.2 hr)
  have hadtV : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedV D Δ.toBC :=
    Call.envAccess_wellFormed (fun q hq => (hXwf q hq).toV) hacc
  have hva := BC.Ty.ValidLifetimes_adt.mp (access_toBCWithSymbolicIds_valid η hw hhw hacc)
  obtain ⟨⟨U_d, hU, -, hτlen⟩, hargs, -⟩ := BC.Ty.WellFormedV.adt_iff.mp hadtV
  obtain rfl := hT.unique hU
  have hτwf : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC := fun τ hτ => (hargs τ hτ).toWF
  have hcompat := bcCons_adt_compat (n := c) (γs := γs.map some) hD hT hc hadtV
  obtain ⟨υ, haccY, hυLE⟩ := hYX.access hacc
  obtain ⟨W, hwW, hWLE⟩ := hYX.write (.refl rfl) hwrite
  obtain ⟨Z, hwZ⟩ := bcEnvWrite_exists
    ((Value.adt T c true none τs₁ υs [] none false).toBCWithSymbolicIds η) hwW
  have hZ : Ω₁.toBCWithSymbolicIds η = Z :=
    envWrite_toBC_of_namespace η.injective hpl₁ haccY hw₁ hwZ rfl hcc₀ hm₁ hu₁
  rw [hZ]
  refine bcEnvSubtype_trans (bcEnvSubtype_of_access_write_congr haccY hwZ hwW ?_) ?_
  · -- the folded value's field typing, in the normalized environment
    have hr₁ := place_envRead hpl₁
    obtain ⟨root, hlook, hrdroot⟩ : ∃ root, Ω₀.lookup i_l = some root ∧
        Read root (BC.PathElems.toLLBCA Pi) (.adt T c false (some (αs, θ₀)) τs₁ υs γs none φ) := by
      cases hr₁ with
      | base hl hrd => exact ⟨_, hl, hrd⟩
    obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
    have hfw := (hw₀.bindingsWf (b, root) hmem).mutRead (hm₁ root hlook)
    obtain ⟨T_d', hT', -, -, hτl₁, -, -, -, hlen, -, hty, hvs, hτs₁⟩ := hfw
    obtain rfl := hT.unique hT'
    simp only [Bool.false_eq_true, ↓reduceIte, forall_const] at hlen hty
    have hlenτ₁ : τs₁.length = τs.length := by
      simpa using congrArg List.length hτ₁
    have hτ₁get : ∀ j (hj : j < τs₁.length),
        τs₁[j].substSymbolicIds η = (τs[j]'(hlenτ₁ ▸ hj)).substLifetimes ρ := by
      intro j hj
      have h := congrArg (fun l => l[j]?) hτ₁
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem (hlenτ₁ ▸ hj), Option.map_some, Option.some.injEq] at h
      exact h
    -- the declared field types: those of the folded value, and BC's
    have hfT₁wf := BC.TypeDecl.fieldTypesExists_wellFormed_of_args (n := c) (αs := αs)
      (γs := γs.map some) hD hT hτl₁.symm hτs₁
    have hρτwf : ∀ v ∈ τs.map (BC.Ty.substLifetimes ρ), v.WellFormed D Δ.toBC := by
      intro v hv
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hv
      exact (hτwf τ hτ).substLifetimes ρ
    have hfTwf := BC.TypeDecl.fieldTypesExists_wellFormed_of_args (n := c) (αs := αs)
      (γs := γs.map some) hD hT hτlen hτwf
    have hok : BC.SubstWfOk D T_d Δ.toBC τs₁ (τs₁.map (BC.Ty.substSymbolicIds η)) := by
      refine ⟨hD, hτl₁.symm, by simpa only [List.length_map] using hτl₁.symm,
        fun v hv => (hτs₁ v hv).toL, ?_, ?_, fun v hv => (hτs₁ v hv).closed, ?_⟩
      · intro v hv
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        exact (hτs₁ u hu).toL.substSymbolicIds (BC.Ty.ClosedIn.toLCv (hτs₁ u hu).closed) η
      · rw [List.map_map]
        apply List.map_congr_left
        intro v hv
        exact ((hτs₁ v hv).toL.compat_substSymbolicIds
          (BC.Ty.ClosedIn.toLCv (hτs₁ v hv).closed) η).toShape
      · intro v hv
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        exact BC.Ty.ClosedIn.substSymbolicIds η (hτs₁ u hu).closed
    intro Α
    apply BC.Subtype.of_empty_alpha
    simp only [Value.toBCWithSymbolicIds, Value.toBC, BC.Ty.substSymbolicIds, List.map_map]
    refine .cons rfl rfl (by simp [hlenτ₁]) (fun j hj => ?_)
      (by simp [hlen, BC.TypeDecl.length_fieldTypesExists]) (fun k hk => ?_)
    · have h₁ := (hτs₁ _ (List.getElem_mem hj)).toL.compat_substSymbolicIds
        (BC.Ty.ClosedIn.toLCv (hτs₁ _ (List.getElem_mem hj)).closed) η
      rw [hτ₁get j hj] at h₁
      exact h₁.trans ((hτwf _ (List.getElem_mem _)).compat_substLifetimes ρ).symm
    · simp only [List.length_map] at hk
      simp only [List.getElem_map, Function.comp_apply]
      have hk₁ : k < (T_d.fieldTypesExists c αs τs₁ (γs.map some)).length := hlen ▸ hk
      have hk₂ : k < (T_d.fieldTypesExists c αs τs (γs.map some)).length := by
        simpa [BC.TypeDecl.length_fieldTypesExists] using hk₁
      have hυk := Values.WellFormed.getElem hvs k hk
      have h₁ := hty k hk hk₁
      simp only [BC.LftCtx.killOpt] at h₁
      -- move the field typing to `extendUp Γ γs U`
      have h₂ : BC.Subtype D Δ.toBC
          (extendUp Γ γs (Ω₀.upConstraints.filter fun c => c.shorter ∈ γs.toFinset)) ∅ υs[k].toBC
          (T_d.fieldTypesExists c αs τs₁ (γs.map some))[k] := by
        have hhw₀ : Env.HiddenWf Γ Ω₀ := hinv₀.hiddenWf
        -- the header of the folded value has its lifetimes live in `Γ`
        have hhdr : ∀ a ∈ (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs₁).lifetimes,
            a ∈ Γ.live := by
          have hall := BC.Ty.lifetimes_allLive (access_toBCWithSymbolicIds_valid η hw hhw hacc)
          intro a ha
          simp only [BC.Ty.lifetimes, Finset.mem_union, BC.Tys.mem_foldl_lifetimes_iff,
            Finset.notMem_empty, false_or] at ha
          rcases ha with ha | ⟨τ, hτ, ha⟩
          · exact hall a (by
              simp only [BC.Ty.lifetimes, Finset.mem_union]
              exact .inl ha)
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
            rw [← BC.Ty.lifetimes_substSymbols η, hτ₁get j hj] at ha
            obtain ⟨y, hy, rfl⟩ := BC.Ty.mem_lifetimes_substLifetimes _ ha
            have hyl : y ∈ Γ.live := hall y (by
              simp only [BC.Ty.lifetimes, Finset.mem_union, BC.Tys.mem_foldl_lifetimes_iff,
                Finset.notMem_empty, false_or]
              exact .inr ⟨_, List.getElem_mem _, hy⟩)
            rw [hρΓ y (BC.LftCtx.live_sub_lifetimes _ y hyl)]
            exact hyl
        have hfield : ∀ a ∈ (T_d.fieldTypesExists c αs τs₁ (γs.map some))[k].lifetimes,
            a ∈ Ω₀.hidden → a ∈ γs := by
          intro a ha hH
          by_contra hγ
          have hnot := BC.not_mem_fieldTypes_lifetimes (T := T) (T_d := T_d) (n := c)
            (αs := αs.map BC.LftVar.ofOpt) (τs := τs₁) (γs := γs.map some)
            (fun hm => hhw₀.not_live a hH (hhdr a hm))
            (by simpa using hγ)
          simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
            List.map_id'] at hnot
          exact hnot _ (List.getElem_mem _) ha
        exact hctx_reflect_extendUp hD hhw₀.1 hhw₀.not_live hγh
          (fun c hc hcγ => by
            obtain ⟨ηs, hf, hη⟩ := Env.mem_anchors.mp (Env.mem_hctxAnchors.mp hc).1
            have hfγ : (γs, (none : Option Lifetime)) ∈ Ω₀.folds :=
              Env.mem_folds_of_mem_bindings hmem ((hrdroot).folds_subset _ (by simp [Value.folds]))
            have := Env.fold_unique hhw₀.1 hf hfγ hη hcγ
            simp at this)
          hup₀ hupHid
          (fun a ha hH => hH₁ _ (List.getElem_mem _) a ha hH) hfield
          (BC.Ty.WellFormed.iff_closed_L.mpr ⟨hυk.toBC_closed, hυk.toBC⟩) (hfT₁wf k hk₁) h₁
      have h₃ := BC.Subtype.substSymbolicIds_of_compatRec hD
        (fun hw hl => hw.compat_substSymbolicIds hl η) h₂ hυk.toBC hυk.toBC_closed
        (hfT₁wf k hk₁).closed
      -- the declared field types of the folded value are BC's, up to layout
      have hLE₁ := BC.TypeDecl.fieldTypesExists_substSymbolicIds_layoutEquivalent η hok hT hc
        (αs := αs) (γs := γs.map some) k hk₁
      have hLE₂ := BC.TypeDecl.fieldTypes_layout_args (n := c) (αs := αs) (γs := γs.map some)
        (ts := τs₁.map (BC.Ty.substSymbolicIds η)) (us := τs) hD hT (by simpa using hτl₁.symm)
        (by simp [hlenτ₁])
        (fun v hv => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
          exact ((hτs₁ u hu).substSymbolicIds η).toV)
        (fun v hv => (hτwf v hv).toL) (fun i hi => by
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          rw [hτ₁get i hi]
          exact hLEv _ (hτwf _ (List.getElem_mem _)) (hva.2 _ (List.getElem_mem _)))
        k (by simpa [BC.TypeDecl.length_fieldTypesExists] using hk₁)
      have hLE := hLE₁.trans hLE₂
      exact BC.Subtype.trans h₃
        (hLE.subtype hD Δ.toBC _ ∅ ((hfT₁wf k hk₁).substSymbolicIds η) (hfTwf k hk₂)).1
  · have hRwf := Call.envWrite_wellFormed hD hwrite (Call.envAccess_read hacc)
      (fun q hq => (hXwf q hq).toV) hcompat
    have hυwf := (Call.envAccess_wellFormed (fun q hq => (hYwf q hq).toV) haccY).toWF
    have hWwf := Call.envWrite_wellFormed hD hwW (Call.envAccess_read haccY)
      (fun q hq => (hYwf q hq).toV) (hcompat.trans (hυLE.compat hυwf hadtV.toWF).symm)
    exact bcEnvSubtype_of_layoutEquivalent hD hWLE (fun q hq => (hWwf q hq).toWF)
      (fun q hq => (hRwf q hq).toWF)

private theorem upHidShortcut_substLifetimes_inj {Γ : BC.LftCtx} {Ω : Env}
    {σ : Lifetime → Lifetime} (hinj : Function.Injective σ)
    (hup : Env.UpWf Γ Ω) (hsh : Env.UpHidShortcut Γ Ω) :
    Env.UpHidShortcut (Γ.substLifetimes σ) (Ω.substLifetimes σ) := by
  obtain ⟨hhid, hanc⟩ := Env.hidden_anchors_substLifetimes σ Ω
  have hmap : ∀ {a b : Option Lifetime}, BC.LftLe Γ a b →
      ∀ x y, a = some x → b = some y → x ∈ Γ.live →
      BC.LftLe (Γ.substLifetimes σ) (some (σ x)) (some (σ y)) := by
    intro a b hle
    induction hle with
    | refl he =>
        intro x y hx hy _
        rw [hx, hy] at he; cases he; exact .reflOld rfl
    | assum hc =>
        intro x y hx hy _
        cases hx; cases hy; exact .assum (Finset.mem_image_of_mem _ hc)
    | trans h₁ _ ih₁ ih₂ =>
        intro x y hx hy hxl
        obtain ⟨z, hz, hzl⟩ := h₁.live_right x hx hxl
        exact .trans (ih₁ x z hx hz hxl) (ih₂ z y hz hy hzl)
    | deadLe hd =>
        intro x _ hx _ hxl
        subst hx; exact absurd hxl (BC.LftDead.not_live hd)
  intro γ' hγ' c' hc' hr'
  rw [hhid] at hγ'
  obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hγ'
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
  have hreq := Env.reach_map_injective hinj hhid hanc {γ}
  rw [Finset.image_singleton] at hreq
  change σ c.shorter ∈ (Ω.substLifetimes σ).reach {σ γ} at hr'
  rw [hreq] at hr'
  obtain ⟨η, hη, hηeq⟩ := Finset.mem_image.mp hr'
  obtain rfl := hinj hηeq
  obtain ⟨a, ha, hle⟩ := hsh γ hγ c hc hη
  exact ⟨σ a, Finset.mem_image.mpr ⟨⟨γ, a⟩, ha, rfl⟩,
    hmap hle a c.longer rfl rfl (hup.1 ⟨γ, a⟩ ha).2⟩

/-- **The simulation of a reveal** (Reorg-Unfold, Eval-Match-Adt) of the folded value read at a
    BC place reached with `mut`, at its constructor `n`, under BC's fresh names `γ⃗`:
    Reorg-SubstLifetimes renames the hidden lifetimes to `γ⃗` (`reveal_normalize`), policy P
    prepares the fields (`reveal_fit_prepare`, ending in `Env.SimInvariantFit`), the constructor
    application with the same fields is written at the same path (`unfold_plain_sim_fit` restores
    `sim_inv`, in `extendUp Γ γs U`), and the LLBCα
    view is a BC subtype of BC's result (`unfold_bcEnvSubtype`), whose lifetimes are valid. -/
theorem reveal_sim {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {η : Equiv.Perm SymbolicId}
    {p : BC.Place} {i_r i_l n : Nat} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {υs : List Value}
    {ηs γs : List Lifetime} {φ : Bool} {Ω_r' : BC.Env} (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hupHid : Env.UpHidShortcut Γ Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p .mut
      (.adt T (αs.map BC.LftVar.ofOpt) τs) ⟨i_r, Pi⟩)
    (hT : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hpl : Place Γ Ω p .mut
      (.adt T n false (some (αs, θ₀)) (τs.map (BC.Ty.substSymbolicIds η.symm)) υs ηs none φ)
      ⟨i_l, BC.PathElems.toLLBCA Pi⟩)
    (hm : Ω.MutablePath ⟨i_l, BC.PathElems.toLLBCA Pi⟩
      (.adt T n false (some (αs, θ₀)) (τs.map (BC.Ty.substSymbolicIds η.symm)) υs ηs none φ))
    (hu : Ω.UnfoldedPath ⟨i_l, BC.PathElems.toLLBCA Pi⟩)
    (hbot : PathElem.bot ∉ BC.PathElems.toLLBCA Pi) (hnd : ηs.Nodup)
    (hfresh : BC.Fresh ηs.length γs Γ.lifetimes)
    (hwrite : BC.Env.Write (Ω.toBCWithSymbolicIds η) ⟨i_r, Pi⟩
      (.cons T n τs (T_d.fieldTypesExists n αs τs (γs.map some))) Ω_r') :
    ∃ (Ω₀ Ω₁ : Env) (θ₁ : BC.Ty) (τs₁ : List BC.Ty) (υs₀ : List Value) (φ₀ : Bool),
      let U := Ω₀.upConstraints.filter fun c => c.shorter ∈ γs.toFinset
      let Γ_u := extendUp Γ γs U
      let Ω_u := Ω₁.withUp (Ω₀.upConstraints \ U)
      Reorg D Δ Γ Ω Γ Ω₀ ∧ Env.SimInvariantFit D Δ Γ Ω₀ ⟨i_l, BC.PathElems.toLLBCA Pi⟩ γs ∧
      Place Γ Ω₀ p .mut (.adt T n false (some (αs, θ₁)) τs₁ υs₀ γs none φ₀)
        ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      Ω₀.MutablePath ⟨i_l, BC.PathElems.toLLBCA Pi⟩
        (.adt T n false (some (αs, θ₁)) τs₁ υs₀ γs none φ₀) ∧
      Ω₀.UnfoldedPath ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      EnvWrite Ω₀ ⟨i_l, BC.PathElems.toLLBCA Pi⟩ (.adt T n true none τs₁ υs₀ [] none false) Ω₁ ∧
      Env.SimInvariant D Δ Γ_u [] Ω_u ∧
      BC.Env.Subtype D Δ.toBC Γ_u (Ω_u.toBCWithSymbolicIds η) Ω_r' ∧
      BC.Env.ValidLifetimes Γ_u Ω_r' ∧
      (∀ Γ₀ : BC.LftCtx, (∀ a ∈ Γ₀.frozen, a ∈ Γ.lifetimes) →
        (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ b ∈ Ω_u.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      (∃ ρ : Lifetime → Lifetime, Function.Injective ρ ∧ (∀ a ∈ Γ.lifetimes, ρ a = a) ∧
        Ω₀.upConstraints = (Ω.substLifetimes ρ).upConstraints ∧
        (∀ x ∈ Ω₀.hidden, x ∈ (Ω.substLifetimes ρ).hidden) ∧
        (∀ q ∈ Ω₀.anchors, q ∈ (Ω.substLifetimes ρ).anchors)) := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hw : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hcons ▸ hinv.hiddenWf
  have hva := BC.Ty.ValidLifetimes_adt.mp (access_toBCWithSymbolicIds_valid η hw hhw hacc)
  -- BC's result has valid lifetimes in `Γ ∪ {γ⃗, ∅}`
  have hall : BC.Env.ValidLifetimes (Γ.extend γs []) Ω_r' := by
    have hΓγ : ∀ a, BC.LftLive Γ a → BC.LftLive (Γ.extend γs []) a :=
      fun a ha => (BC.LftCtx.extend_nil_live _ _ a).mpr (.inl ha)
    have hroot : BC.Env.ValidLifetimes (Γ.extend γs []) (Ω.toBCWithSymbolicIds η) := by
      intro x τ hq
      obtain ⟨r, hr, he⟩ := List.mem_map.mp hq
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact BC.Ty.ValidLifetimes.monoLive hΓγ
        ((allValidLifetimes_substSymbolicIds η Γ r.2).mpr (bindings_toBC_allValid hw hhw r.1 r.2 hr))
    have hnew : (BC.Ty.cons T n τs
        (T_d.fieldTypesExists n αs τs (γs.map some))).ValidLifetimes (Γ.extend γs []) :=
      BC.Ty.ValidLifetimes_cons.mpr fun υ hυ =>
        BC.TypeDecl.fieldTypesExists_allLive
          (fun α hα => by
            have h := BC.LftValidV_ofOpt.mp (hva.1 _ (List.mem_map_of_mem hα))
            cases α with
            | none => exact Or.inl rfl
            | some a => exact BC.LftValid_some.mpr (hΓγ a (BC.LftValid_some.mp h)))
          (fun τ hτ => BC.Ty.ValidLifetimes.monoLive hΓγ (hva.2 τ hτ)) n
          (fun γ hγ => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hγ
            exact BC.LftValid_some.mpr ((BC.LftCtx.extend_nil_live _ _ a).mpr (.inr ha))) hυ
    exact bcEnvWrite_allValid hwrite hroot hnew
  -- the normalization
  obtain ⟨ρ, hinjρ, hρΓ, hΓρ, hmap, hr₁, hinvn, -⟩ :=
    reveal_normalize hinv (place_envRead hpl) hnd hfresh Env.exposedSubstBack_m258B
  have hupHid_n : Env.UpHidShortcut Γ (Ω.substLifetimes ρ) := by
    have h := upHidShortcut_substLifetimes_inj hinjρ (hcons ▸ hinv.upWf) hupHid
    rwa [hΓρ] at h
  have hpl₁ := Place.substLifetimes_of_injective ρ hinjρ hΓρ hpl
  simp only [Value.substLifetimes, Option.map_some, Option.map_none, hmap] at hpl₁
  have hm₁ := Env.mutablePath_substLifetimes ρ hm
  simp only [Value.substLifetimes, Option.map_some, Option.map_none, hmap] at hm₁
  have hu₁ := Env.unfoldedPath_substLifetimes ρ hu
  have hαρ : (αs.map fun α => α.map ρ) = αs := by
    conv_rhs => rw [← List.map_id αs]
    apply List.map_congr_left
    intro α hα
    have h := BC.LftValidV_ofOpt.mp (hva.1 _ (List.mem_map_of_mem hα))
    cases α with
    | none => rfl
    | some a => simp [hρΓ a (BC.LftCtx.live_sub_lifetimes _ a (BC.LftValid_some.mp h))]
  rw [hαρ] at hpl₁ hm₁
  have hτ₁ : ((τs.map (BC.Ty.substSymbolicIds η.symm)).map
      (BC.Ty.substLifetimes ρ)).map (BC.Ty.substSymbolicIds η) =
      τs.map (BC.Ty.substLifetimes ρ) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro τ _
    simp only [Function.comp_apply]
    rw [symbolicIds_lifetimes_commute, substSymbolicIds_perm_symm]
  have hcurn := Env.lt_curFrame_length_of_findVarPos
    (hpl₁.findVarPos_of_closed hinvn.closedCycles)
  obtain ⟨Ωd, hrund, -⟩ := Env.revealDrfU_maxRun_m310B (Φ := fun _ => Γ.frozen) hinvn
  obtain ⟨hrdf, hinvd, htod, hhidd, hancd, hcurd, hfrd, -, -, -⟩ :=
    Env.RevealDrfCarryF_m310B.ofRun hinvn hrund
  have hupd : Ωd.upConstraints = (Ω.substLifetimes ρ).upConstraints := hfrd.upConstraints_eq
  have hctxd : Env.hctx Γ Ωd = Env.hctx Γ (Ω.substLifetimes ρ) :=
    Env.hctx_congr (fun a => by rw [hhidd]) hancd hupd
  have hpld := hpl₁.congrCur_m306B hinvn.closedCycles hcurd hctxd
  have hmd := hm₁.congrCur_m306B hcurd hcurn
  have hud := hu₁.congrCur_m306B hcurd hcurn
  -- policy P
  obtain ⟨Ω₀, υs₀, φ₀, hr₀, hinv₀, hview₀, hpl₀, hm₀, hu₀, hH₁, hH₂, hout₀, hhid₀, hanc₀, hvars₀,
      hk₀, hdo₀, hdoK₀, hdoV₀, hdoH₀, -, hup₀_eq, hup_υ₀⟩ :=
    reveal_fit_prepare_kitO hinvd hpld hmd hud hbot
  have hup₀_n : Ω₀.upConstraints = (Ω.substLifetimes ρ).upConstraints := hup₀_eq.trans hupd
  have hhid₀_n : ∀ x ∈ Ω₀.hidden, x ∈ (Ω.substLifetimes ρ).hidden := fun x hx =>
    hhidd ▸ hhid₀ x hx
  have hanc₀_n : ∀ q ∈ Ω₀.anchors, q ∈ (Ω.substLifetimes ρ).anchors := fun q hq =>
    (hancd q).mp ((hanc₀ q).mp hq)
  have hupHid₀ : Env.UpHidShortcut Γ Ω₀ := fun β hβ c hc hr => by
    rw [hup₀_n] at hc ⊢
    exact hupHid_n β (hhid₀_n β hβ) c hc (Env.reach_mono_of_anchors subset_rfl hanc₀_n hr)
  -- the plain unfold
  obtain ⟨root, hl, hrd⟩ : ∃ root, Ω₀.lookup i_l = some root ∧
      Read root (BC.PathElems.toLLBCA Pi) (.adt T n false (some (αs, θ₀.substLifetimes ρ))
        ((τs.map (BC.Ty.substSymbolicIds η.symm)).map (BC.Ty.substLifetimes ρ)) υs₀ γs none
          φ₀) := by
    cases place_envRead hpl₀ with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨out, hwv⟩ := read_write_exists hrd (.adt T n true none
    ((τs.map (BC.Ty.substSymbolicIds η.symm)).map (BC.Ty.substLifetimes ρ)) υs₀ [] none false)
  have hw₁ : EnvWrite Ω₀ ⟨i_l, BC.PathElems.toLLBCA Pi⟩ (.adt T n true none
      ((τs.map (BC.Ty.substSymbolicIds η.symm)).map (BC.Ty.substLifetimes ρ)) υs₀ [] none false)
      (Ω₀.update i_l out) := .base hl hwv rfl
  have hγh : ∀ a ∈ γs, a ∈ Ω₀.hidden := fun a ha =>
    (place_envRead hpl₀).hidden_subset a (by simp [Value.hidden, ha])
  have hsub := unfold_bcEnvSubtype hD hinv hinv₀.core hinv₀.upWf hupHid₀ (hview₀.trans htod) hρΓ
    hacc hT hn hwrite hτ₁ hpl₀ hm₀ hu₀ hγh hH₁ hw₁
  have hU_valid : ∀ c ∈ Ω₀.upConstraints.filter (fun c => c.shorter ∈ γs.toFinset),
      c.shorter ∈ γs.toFinset ∧ c.longer ∈ Γ.live := fun c hc => by
    obtain ⟨hc₀, hcs⟩ := Finset.mem_filter.mp hc
    exact ⟨hcs, (hinv₀.upWf.1 c hc₀).2⟩
  have hall_u : BC.Env.ValidLifetimes
      (extendUp Γ γs (Ω₀.upConstraints.filter fun c => c.shorter ∈ γs.toFinset)) Ω_r' := by
    intro x τ hm
    exact BC.Ty.ValidLifetimes.monoLive (fun a ha => by
      change a ∈ (extendUp Γ γs _).live
      rw [extendUp_live hU_valid, Finset.mem_union, List.mem_toFinset]
      exact (BC.LftCtx.extend_nil_live Γ γs a).mp ha) (hall x τ hm)
  refine ⟨Ω₀, _, _, _, υs₀, φ₀, hr₁.trans (hrdf.trans hr₀), hinv₀, hpl₀, hm₀, hu₀, hw₁,
    unfold_plain_sim_fit hinv₀ hpl₀ hm₀ hu₀ hbot hw₁ hH₁ hH₂ hk₀ hdo₀ hdoK₀ hdoV₀ hdoH₀
      (hinvd.unfoldMembers_m252B hpld hout₀ hanc₀ (place_envRead hpl₀)
        (Env.lt_curFrame_length_of_findVarPos (hpl₀.findVarPos_of_closed hinv₀.core.closedCycles))
        hw₁)
      (hinvd.outerNFSyn_nil_m354A.of_outFramesHid_m354A (congrArg Env.bindings hout₀) subset_rfl
        (Env.frz_mono_of_anchors subset_rfl fun p hp => (hanc₀ p).mpr hp)
        fun _ _ h hη => Env.chain_of_hidden (fun p hp => (hanc₀ p).mpr hp)
          (fun y z hyz _ => Env.mem_hidden_of_mem_anchors ((hanc₀ (y, z)).mpr hyz)) h hη)
      (hinvd.outerMbSyn_nil_m367B.of_outFramesHid_m367B (congrArg Env.bindings hout₀) subset_rfl
        (Env.frz_mono_of_anchors subset_rfl fun p hp => (hanc₀ p).mpr hp)
        fun _ _ h hη => Env.chain_of_hidden (fun p hp => (hanc₀ p).mpr hp)
          (fun y z hyz _ => Env.mem_hidden_of_mem_anchors ((hanc₀ (y, z)).mpr hyz)) h hη)
      hinv₀.rbHiddenEq hupHid₀ (fun c hc => hup_υ₀ c (Finset.mem_sdiff.mp hc).1),
    hsub, hall_u, ?_, ⟨ρ, hinjρ, hρΓ, hup₀_n, hhid₀_n, hanc₀_n⟩⟩
  intro Γ₀ hΓ₀ hv
  exact show ∀ b ∈ (Ω₀.update i_l out).bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen Γ₀ from
    Env.varsFrozen_unfoldWrite (place_envRead hpl₀) hw₁
      (BC.PathElems.var_not_mem_toLLBCA Pi)
      (hvars₀ Γ₀ (hfrd.1 Γ₀
        (Env.varsFrozen_substLifetimes_perm ρ (fun a ha => hρΓ a (hΓ₀ a ha)) hv)))

private theorem env_validLifetimes_substLifetimes {Γ : BC.LftCtx} {Ω : BC.Env}
    (σ : Lifetime → Lifetime) (hv : BC.Env.ValidLifetimes Γ Ω) :
    BC.Env.ValidLifetimes (Γ.substLifetimes σ) (Ω.substLifetimes σ) := by
  intro x τ hm
  obtain ⟨⟨x₀, τ₀⟩, hm₀, heq⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  rw [BC.Ty.allValidLifetimes_iff_lifetimes]
  intro a ha
  obtain ⟨y, hy, rfl⟩ := BC.Ty.mem_lifetimes_substLifetimes _ ha
  exact Finset.mem_image_of_mem σ (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hv x₀ τ₀ hm₀) y hy)

private theorem env_validLifetimes_of_withSymbols {Γ : BC.LftCtx} {Ω : Env}
    {σ : SymbolicId → SymbolicId} (hv : BC.Env.ValidLifetimes Γ (Ω.toBCWithSymbolicIds σ)) :
    BC.Env.ValidLifetimes Γ Ω.toBC := by
  intro x τ hm
  have h := hv x (τ.substSymbolicIds σ) (List.mem_map.mpr ⟨(x, τ), hm, rfl⟩)
  exact (allValidLifetimes_substSymbolicIds σ Γ τ).mp h

private theorem env_validLifetimes_to_withSymbols {Γ : BC.LftCtx} {Ω : Env}
    {σ : SymbolicId → SymbolicId} (hv : BC.Env.ValidLifetimes Γ Ω.toBC) :
    BC.Env.ValidLifetimes Γ (Ω.toBCWithSymbolicIds σ) := by
  intro x τ hm
  obtain ⟨⟨x₀, τ₀⟩, hm₀, heq⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  exact (allValidLifetimes_substSymbolicIds σ Γ τ₀).mpr (hv x₀ τ₀ hm₀)

private theorem env_lifetimes_avoid_diff_of_valid {Γ_bc Γ_l : BC.LftCtx} {Ω : BC.Env}
    (hv : BC.Env.ValidLifetimes Γ_bc Ω) :
    ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ Ω.lifetimes := by
  intro z hz hm
  obtain ⟨⟨x, τ⟩, hmem, hzτ⟩ := BC.Env.mem_lifetimes_iff.mp hm
  exact (Finset.mem_sdiff.mp hz).2 (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hv x τ hmem) z hzτ)

private theorem bcEnv_endLifetimes_refl_of_valid {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω : BC.Env}
    (hD : D.WellFormed)
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (hv : BC.Env.ValidLifetimes Γ Ω) :
    BC.Env.EndLifetimes D Γ Ω Ω := by
  unfold BC.Env.EndLifetimes
  have aux : ∀ bs : List (String × BC.Ty),
      (∀ p ∈ bs, p.2.WellFormed D Δ) →
      (∀ p ∈ bs, p.2.ValidLifetimes Γ) →
      List.Forall₂ (fun p p' => p.1 = p'.1 ∧ BC.Ty.EndLifetimes D Γ p.2 p'.2) bs bs := by
    intro bs
    induction bs with
    | nil => intro _ _; exact .nil
    | cons p ps ih =>
        intro hw hv'
        have hwp := hw p List.mem_cons_self
        have hvp := hv' p List.mem_cons_self
        have hno := BC.Ty.ValidLifetimes.noLifetimeFor_of_closed p.2 hvp hwp.closed
        exact .cons ⟨rfl, BC.Ty.EndLifetimes.refl_of_noLifetime hD hno hwp⟩
          (ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
            (fun q hq => hv' q (List.mem_cons_of_mem _ hq)))
  exact aux Ω.bindings hwf (fun p hp => hv p.1 p.2 hp)

private theorem lftCtx_substLifetimes_eq_self {Γ : BC.LftCtx} (f : Lifetime → Lifetime)
    (hfix : ∀ a ∈ Γ.lifetimes, f a = a) : Γ.substLifetimes f = Γ := by
  have hlive : ∀ a ∈ Γ.live, f a = a := fun a ha => hfix a (BC.LftCtx.live_sub_lifetimes Γ a ha)
  apply BC.LftCtx.ext
  · change Γ.live.image f = Γ.live
    rw [Finset.image_congr hlive, Finset.image_id']
  · change Γ.frozen.image f = Γ.frozen
    rw [Finset.image_congr (fun a ha => hlive a (Γ.frozenLive ha)), Finset.image_id']
  · change Γ.constraints.image (BC.LftConstraint.substLifetimes f) = Γ.constraints
    rw [Finset.image_congr (g := id) (fun c hc => by
      cases c with
      | mk s l =>
          have hcm : (⟨s, l⟩ : BC.LftConstraint) ∈ Γ.constraints := Finset.mem_coe.mp hc
          simp only [BC.LftConstraint.substLifetimes, id]
          rw [hlive s (Γ.liveValid _ hcm).1, hlive l (Γ.liveValid _ hcm).2]),
      Finset.image_id]

private theorem bcTyRead_validLifetimes {Γ : BC.LftCtx} {τ τ' : BC.Ty} {Pi : BC.PathElems}
    (hr : BC.Ty.Read τ Pi τ') (hv : τ.ValidLifetimes Γ) : τ'.ValidLifetimes Γ := by
  induction hr with
  | empty _ heq => subst heq; exact hv
  | derefBox h _ _ ih => subst h; exact ih (BC.Ty.ValidLifetimes_box.mp hv)
  | mutBorrow h _ _ ih => subst h; exact ih (BC.Ty.ValidLifetimes_mutBorrow.mp hv).2.2
  | shrBorrow h _ _ ih => subst h; exact ih (BC.Ty.ValidLifetimes_shrBorrow.mp hv).2
  | mutLoan h _ _ ih => subst h; exact ih (BC.Ty.ValidLifetimes_mutLoan.mp hv).2
  | shrLoan h _ _ ih => subst h; exact ih (BC.Ty.ValidLifetimes_shrLoan.mp hv).2
  | resLoan h _ _ ih => subst h; exact ih (BC.Ty.ValidLifetimes_resLoan.mp hv).2.2.2.1
  | fieldTuple h hget _ _ ih =>
      subst h
      exact ih ((BC.Tys.allValid_iff.mp (BC.Ty.ValidLifetimes_tuple.mp hv)) _ (List.mem_of_getElem? hget))
  | fieldCons h hget _ _ ih =>
      subst h
      exact ih ((BC.Tys.allValid_iff.mp (BC.Ty.ValidLifetimes_cons.mp hv)) _ (List.mem_of_getElem? hget))

private theorem bcEnvRead_validLifetimes {Γ : BC.LftCtx} {Ω : BC.Env} {π : BC.Path} {τ : BC.Ty}
    (hr : BC.Env.Read Ω π τ) (hv : BC.Env.ValidLifetimes Γ Ω) : τ.ValidLifetimes Γ := by
  cases hr with
  | base hlook hty =>
      obtain ⟨⟨x, τ₀⟩, hget, he⟩ := Option.map_eq_some_iff.mp hlook
      cases he
      exact bcTyRead_validLifetimes hty (hv x τ₀ (List.mem_of_getElem? hget))

private theorem bcTyWrite_validLifetimes_new {Γ : BC.LftCtx} {τ τ_n out : BC.Ty} {Pi : BC.PathElems}
    (hw : BC.Ty.Write τ Pi τ_n out) (hv : out.ValidLifetimes Γ) : τ_n.ValidLifetimes Γ := by
  induction hw with
  | empty _ hout => subst hout; exact hv
  | derefBox h _ hout _ ih => subst h hout; exact ih (BC.Ty.ValidLifetimes_box.mp hv)
  | mutBorrow h _ hout _ ih => subst h hout; exact ih (BC.Ty.ValidLifetimes_mutBorrow.mp hv).2.2
  | shrBorrow h _ hout _ ih => subst h hout; exact ih (BC.Ty.ValidLifetimes_shrBorrow.mp hv).2
  | mutLoan h _ hout _ ih => subst h hout; exact ih (BC.Ty.ValidLifetimes_mutLoan.mp hv).2
  | shrLoan h _ hout _ ih => subst h hout; exact ih (BC.Ty.ValidLifetimes_shrLoan.mp hv).2
  | resLoan h _ hout _ ih => subst h hout; exact ih (BC.Ty.ValidLifetimes_resLoan.mp hv).2.2.2.1
  | fieldTuple h hget _ hout _ ih =>
      subst h hout
      exact ih ((BC.Tys.allValid_iff.mp (BC.Ty.ValidLifetimes_tuple.mp hv)) _
        (List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1)))
  | fieldCons h hget _ hout _ ih =>
      subst h hout
      exact ih ((BC.Tys.allValid_iff.mp (BC.Ty.ValidLifetimes_cons.mp hv)) _
        (List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1)))

private theorem bcEnvWrite_validLifetimes_new {Γ : BC.LftCtx} {Ω Ω' : BC.Env} {π : BC.Path}
    {τ_n : BC.Ty} (hw : BC.Env.Write Ω π τ_n Ω') (hv : BC.Env.ValidLifetimes Γ Ω') :
    τ_n.ValidLifetimes Γ := by
  cases hw with
  | base hlook hty hΩ' =>
      subst hΩ'
      rename_i τ_old τ_out
      obtain ⟨⟨x, τ₀⟩, hget, he⟩ := Option.map_eq_some_iff.mp hlook
      cases he
      have hmem : (x, τ_out) ∈ (Ω.update π.pos τ_out).bindings := by
        unfold BC.Env.update
        rw [hget]
        exact List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1)
      exact bcTyWrite_validLifetimes_new hty (hv x τ_out hmem)

private theorem bcEnvSubtype_forward {Δ : BC.TyVarCtx} {Γ_bc Γ_l : BC.LftCtx} {Ω Ω' : BC.Env}
    (hD : D.WellFormed) (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ ∧ p.2.Closed)
    (hsub : BC.Env.Subtype D Δ Γ_bc Ω Ω')
    (hv : BC.Env.ValidLifetimes Γ_bc Ω) (hv' : BC.Env.ValidLifetimes Γ_bc Ω') :
    BC.Env.Subtype D Δ Γ_l Ω Ω' := by
  rw [BC.Env.Subtype.iff_forall₂] at hsub ⊢
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hsub
  refine List.forall₂_iff_get.mpr ⟨hlen, fun i hi hi' => ?_⟩
  obtain ⟨hname, hty⟩ := hget i hi hi'
  have hw₀ := hw _ (List.getElem_mem hi)
  have hw₁L : Ω'.bindings[i].2.WellFormedL D Δ := (hty.wellFormedL_iff hD hw₀.2).mp hw₀.1
  have hw₁C : Ω'.bindings[i].2.Closed := (hty.closed_iff hD).mp hw₀.2
  refine ⟨hname, hcons.subtype_forward hD hw₀.1 hw₀.2 hw₁L hw₁C hty
    (fun z hz hm => (Finset.mem_sdiff.mp hz).2
      (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hv _ _ (List.getElem_mem hi)) z hm))
    (fun z hz hm => (Finset.mem_sdiff.mp hz).2
      (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hv' _ _ (List.getElem_mem hi')) z hm))
    (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)⟩

private theorem noOutliveFrozen_of_unconstrained {Γ : BC.LftCtx} {H : Finset Lifetime}
    (hH_frz : H ∩ Γ.frozen = ∅)
    (hH_unconstr : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H) :
    BC.NoOutliveFrozen Γ H := by
  intro α hα
  refine Finset.mem_filter.mpr ⟨Γ.frozenLive hα, ?_⟩
  rintro ⟨γ, hγH, hle⟩
  have key : ∀ {a b}, BC.LftLe Γ a b → ∀ g ∈ H, b = some g →
      a = some g ∨ BC.LftDead Γ a := by
    intro a b hle'
    induction hle' with
    | refl he => intro g _ hb; exact .inl (he.trans hb)
    | @assum a₁ b₁ hc =>
        intro g hg hb
        cases hb
        by_cases hne : a₁ = b₁
        · exact .inl (congrArg some hne)
        · exact absurd hg (hH_unconstr ⟨a₁, b₁⟩ hc hne).2
    | trans h₁ _ ih₁ ih₂ =>
        intro g hg hb
        rcases ih₂ g hg hb with hm | hd
        · exact ih₁ g hg hm
        · exact .inr (hd.leDead h₁)
    | deadLe hd => intro _ _ _; exact .inr hd
  rcases key hle γ hγH rfl with he | hd
  · cases he
    exact Finset.notMem_empty α (hH_frz ▸ Finset.mem_inter.mpr ⟨hγH, hα⟩)
  · exact absurd (Γ.frozenLive hα) (BC.LftDead.not_live hd)

private theorem leExcept_killOpt {Γ_bc Γ_l : BC.LftCtx}
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l) (β : Lifetime) :
    let Z := (Γ_l.killOpt (some β)).live \ (Γ_bc.killOpt (some β)).live
    BC.Ctx.LeExcept Z (Γ_bc.killOpt (some β)) (Γ_l.killOpt (some β)) ∧
      (∀ z ∈ Z, z ∉ Γ_bc.live) := by
  intro Z
  have hZ_not_bc : ∀ z ∈ Z, z ∉ Γ_bc.live := by
    intro z hz hzbc
    obtain ⟨hz_l, hz_nbc⟩ := Finset.mem_sdiff.mp hz
    have hle_bc : BC.LftLe Γ_bc (some z) (some β) := by
      by_contra hno
      apply hz_nbc
      exact Finset.mem_filter.mpr ⟨hzbc, by rintro ⟨g, hg, hle⟩; rw [Finset.mem_singleton.mp hg] at hle; exact hno hle⟩
    have hle_l : BC.LftLe Γ_l (some z) (some β) := hcons.lftLe_of_live hzbc hle_bc
    exact (Finset.mem_filter.mp hz_l).2 ⟨β, Finset.mem_singleton_self β, hle_l⟩
  refine ⟨⟨fun c hc => ?_, fun x hx hnl => .dead rfl fun hl => hx (Finset.mem_sdiff.mpr ⟨hl, hnl⟩)⟩,
    hZ_not_bc⟩
  have hc_bc : c ∈ Γ_bc.constraints := (Finset.mem_filter.mp hc).1
  have hle_l : BC.LftLe Γ_l (some c.shorter) (some c.longer) :=
    hcons.lftLe_of_live (Γ_bc.liveValid c hc_bc).1 (.assum hc_bc)
  exact hle_l.killSet_mono {β}

private theorem bcFold_leExcept {Δ : BC.TyVarCtx} {Γ₁ Γ₂ : BC.LftCtx} {Z : Finset Lifetime}
    (hD : D.WellFormed) (hle : BC.Ctx.LeExcept Z Γ₁ Γ₂) (hZ : ∀ z ∈ Z, z ∉ Γ₁.live)
    {γs : List Lifetime} {v₀ v₁ : BC.Ty}
    (hfold : BC.Fold D Δ Γ₁ γs v₀ v₁)
    (hw₀ : v₀.WellFormed D Δ) (hw₁ : v₁.WellFormed D Δ)
    (hv₀ : ∀ z ∈ Z, z ∉ v₀.lifetimes) (hv₁ : ∀ z ∈ Z, z ∉ v₁.lifetimes)
    (hγZ : ∀ z ∈ Z, z ∉ γs) :
    BC.Fold D Δ Γ₂ γs v₀ v₁ := by
  cases hfold with
  | @cons T T_d n αs' τs τs' υs τf hv0 hv1 hT hn hlenα hlenτ hcomp hγ hnd hτf hlenυ hsubs =>
      subst hv0 hv1 hτf
      have hw0' := BC.Ty.WellFormed.cons_iff.mp hw₀
      obtain ⟨⟨T_d', hT', -, hlenτ'⟩, hargs, -⟩ := BC.Ty.WellFormed.adt_iff.mp hw₁
      obtain rfl := hT.unique hT'
      have hτf_wf := BC.TypeDecl.fieldTypesExists_wellFormed_of_args (n := n) (αs := αs')
        (γs := γs.map some) hD hT hlenτ' hargs
      refine .cons rfl rfl hT hn hlenα hlenτ hcomp hγ hnd rfl hlenυ fun k hk => ?_
      have hk' : k < (T_d.fieldTypesExists n αs' τs' (γs.map some)).length := hlenυ ▸ hk
      have hυw := hw0'.2.2 υs[k] (List.getElem_mem hk)
      have hτfw := hτf_wf k hk'
      refine BC.subtype_leExcept_lifetimes hD hυw.toL hυw.closed hτfw.toL hτfw.closed
        (hsubs k hk) hle hZ (fun z hz hm => hv₀ z hz (by
          simp only [BC.Ty.lifetimes, BC.Tys.mem_foldl_lifetimes_iff, Finset.notMem_empty,
            false_or]
          exact ⟨υs[k], List.getElem_mem hk, hm⟩))
        (fun z hz hm => by
          have hnot := BC.not_mem_fieldTypes_lifetimes (T := T) (T_d := T_d) (n := n)
            (αs := αs'.map BC.LftVar.ofOpt) (τs := τs') (γs := γs.map some)
            (hv₁ z hz) (by simpa using hγZ z hz)
          simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
            List.map_id'] at hnot
          exact hnot _ (List.getElem_mem hk') hm)
        (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)

private theorem conservativeExt_extendConstraints_bc_live {Γ_bc Γ_l : BC.LftCtx}
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l) {C : Finset BC.LftConstraint}
    (hC : ∀ c ∈ C, c.shorter ∈ Γ_bc.live ∧ c.longer ∈ Γ_bc.live) :
    BC.LftCtx.ConservativeExt (Γ_bc.extendConstraints C) (Γ_l.extendConstraints C) := by
  classical
  have hlive_eq : ∀ (K : BC.LftCtx) (S : Finset BC.LftConstraint),
      (∀ c ∈ S, c.shorter ∈ K.live ∧ c.longer ∈ K.live) →
      (K.extendConstraints S).live = K.live := fun K S hS =>
    BC.LftCtx.extendConstraints_live hS
  have hfrz_eq : ∀ (K : BC.LftCtx) (S : Finset BC.LftConstraint),
      (∀ c ∈ S, c.shorter ∈ K.live ∧ c.longer ∈ K.live) →
      (K.extendConstraints S).frozen = K.frozen := by
    intro K S hS
    unfold BC.LftCtx.extendConstraints
    rw [BC.LftCtx.extend_eq_killSet]
    have hpre : (K.extendPre [] (S.toList.map fun c => ⟨some c.shorter, some c.longer⟩)).live =
        K.live := by
      ext x; simp [BC.LftCtx.mem_extendPre_live]
    have hk : K.extendKilled [] (S.toList.map fun c => ⟨some c.shorter, some c.longer⟩) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨_, c', hc', _, hd⟩ := BC.LftCtx.mem_extendKilled.mp hx
      obtain ⟨d, hdS, rfl⟩ := List.mem_map.mp hc'
      exact BC.LftDead.not_live hd (by change d.longer ∈ _; rw [hpre]; exact (hS d (Finset.mem_toList.mp hdS)).2)
    rw [hk, BC.LftCtx.killSet_empty]
    rfl
  have hstep : ∀ (K : BC.LftCtx) (c : BC.LftConstraint) (S : Finset BC.LftConstraint)
      (hc : c.shorter ∈ K.live ∧ c.longer ∈ K.live)
      (hS : ∀ d ∈ S, d.shorter ∈ K.live ∧ d.longer ∈ K.live),
      K.extendConstraints (insert c S) =
        (K.extendConstraints S).addConstraint c
          (by rw [hlive_eq K S hS]; exact hc.1)
          (by rw [hlive_eq K S hS]; exact hc.2) := by
    intro K c S hc hS
    have hS' : ∀ d ∈ insert c S, d.shorter ∈ K.live ∧ d.longer ∈ K.live := fun d hd => by
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact hc
      · exact hS d hd
    apply BC.LftCtx.ext
    · rw [hlive_eq K (insert c S) hS']; exact (hlive_eq K S hS).symm
    · rw [hfrz_eq K (insert c S) hS']; exact (hfrz_eq K S hS).symm
    · ext d
      rw [BC.LftCtx.mem_extendConstraints hS']
      simp only [BC.LftCtx.addConstraint, Finset.mem_insert, BC.LftCtx.mem_extendConstraints hS]
      tauto
  induction C using Finset.induction_on with
  | empty =>
      have hempty : ∀ K : BC.LftCtx, K.extendConstraints ∅ = K := fun K => by
        apply BC.LftCtx.ext
        · exact hlive_eq K ∅ (by simp)
        · exact hfrz_eq K ∅ (by simp)
        · ext d; rw [BC.LftCtx.mem_extendConstraints (by simp)]; simp
      rw [hempty, hempty]
      exact hcons
  | @insert c S _ ih =>
      have hc : c.shorter ∈ Γ_bc.live ∧ c.longer ∈ Γ_bc.live := hC c (Finset.mem_insert_self c S)
      have hS : ∀ d ∈ S, d.shorter ∈ Γ_bc.live ∧ d.longer ∈ Γ_bc.live :=
        fun d hd => hC d (Finset.mem_insert_of_mem hd)
      have hc_l : c.shorter ∈ Γ_l.live ∧ c.longer ∈ Γ_l.live :=
        ⟨hcons.live_sub hc.1, hcons.live_sub hc.2⟩
      have hS_l : ∀ d ∈ S, d.shorter ∈ Γ_l.live ∧ d.longer ∈ Γ_l.live :=
        fun d hd => ⟨hcons.live_sub (hS d hd).1, hcons.live_sub (hS d hd).2⟩
      rw [hstep Γ_bc c S hc hS, hstep Γ_l c S hc_l hS_l]
      exact (ih hS).addConstraint (by rw [hlive_eq Γ_bc S hS]; exact hc.1)
        (by rw [hlive_eq Γ_bc S hS]; exact hc.2)

private theorem named_toBC_lifetimes_in_bc {Δ : TyVarCtx} {Γ_bc Γ_l : BC.LftCtx} {Ω : Env}
    (hfrz : Γ_l.frozen = Γ_bc.frozen)
    (hvalid_bc : BC.Env.ValidLifetimes Γ_bc Ω.toBC)
    (hinv : Env.SimInvariant D Δ Γ_l [] Ω) :
    ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live := by
  intro x v hm a ha
  rw [Env.bindings_eq_curFrame_append, List.mem_append] at hm
  rcases hm with hcur | hout
  · have hmBC : (x, v.toBC) ∈ Ω.toBC.bindings :=
      List.mem_filterMap.mpr ⟨(BC.Binder.named x, v), hcur, rfl⟩
    exact BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalid_bc x v.toBC hmBC) a ha
  · have hcons0 : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hof : Env.OuterFrozen Γ_l Ω := hcons0 ▸ hinv.core.outerFrozen
    have hhw : Env.HiddenWf Γ_l Ω := hcons0 ▸ hinv.hiddenWf
    have hmem_out : (BC.Binder.named x, v) ∈ Ω.outFrames.bindings := by
      rwa [Env.outFrames_bindings]
    have hmem_all : (BC.Binder.named x, v) ∈ Ω.bindings := by
      rw [Env.bindings_eq_curFrame_append]; exact List.mem_append_right _ hout
    have haf := hof x v hmem_out (Finset.mem_union_left _ ha)
    rcases Finset.mem_union.mp haf with hf | hfrz_hid
    · exact Γ_bc.frozenLive (hfrz ▸ hf)
    · exact absurd (List.mem_toFinset.mp (Env.reach_subset_hidden Ω Γ_l.frozen hfrz_hid))
        (hhw.not_mem_named hmem_all a ha)

/-- Pre-Fold collapse loop: collapse every eliminated lifetime `e ∈ Γ_l.live \ Γ_bc.live` that is
    equivalent (`BC.LftEq`) to some `g ∈ H` onto `g`, preserving `Ω.toBC`, `ConservativeExt`,
    `Γ_l.frozen = Γ_bc.frozen`, and `Env.UpIsolated`. -/
private theorem preFold_collapse_elim_loop {Δ : TyVarCtx} {Γ_bc : BC.LftCtx} {H : Finset Lifetime}
    (hH_live : H ⊆ Γ_bc.live) (hD : D.WellFormed) :
    ∀ (k : Nat) (Γ_l : BC.LftCtx) (Ω : Env),
      (Γ_l.live \ Γ_bc.live).card = k →
      Env.SimInvariant D Δ Γ_l [] Ω →
      BC.LftCtx.ConservativeExt Γ_bc Γ_l →
      Γ_l.frozen = Γ_bc.frozen →
      Env.UpIsolated Γ_bc Γ_l Ω →
      BC.Env.ValidLifetimes Γ_bc Ω.toBC →
      ∃ Γ'_l Ω',
        Reorg D Δ Γ_l Ω Γ'_l Ω' ∧
        Env.SimInvariant D Δ Γ'_l [] Ω' ∧
        Ω'.toBC = Ω.toBC ∧
        BC.LftCtx.ConservativeExt Γ_bc Γ'_l ∧
        Γ'_l.frozen = Γ_bc.frozen ∧
        Env.UpIsolated Γ_bc Γ'_l Ω' ∧
        (∀ e ∈ Γ'_l.live \ Γ_bc.live, ∀ g ∈ H,
          BC.LftLe Γ'_l (some e) (some g) → ¬ BC.LftLe Γ'_l (some g) (some e)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro Γ_l Ω hk hinv hcons hfrz hiso hvalid_bc
  classical
  by_cases hex : ∃ e ∈ Γ_l.live \ Γ_bc.live, ∃ g ∈ H, BC.LftEq Γ_l (some e) (some g)
  · obtain ⟨e, he, g, hg, heq⟩ := hex
    have he_nbc : e ∉ Γ_bc.live := (Finset.mem_sdiff.mp he).2
    have hg_bc : g ∈ Γ_bc.live := hH_live hg
    have he_nfrz : e ∉ Γ_l.frozen := fun hf => he_nbc (Γ_bc.frozenLive (hfrz ▸ hf))
    have he_ne_g : e ≠ g := fun h' => he_nbc (h' ▸ hg_bc)
    let τ : Lifetime → Lifetime := fun x => if x = e then g else x
    have hτe : τ e = g := by simp [τ]
    have hτfix : ∀ x ≠ e, τ x = x := fun x hx => by simp [τ, hx]
    have hτfrz : ∀ x ∈ Γ_l.frozen, τ x = x := fun x hx => hτfix x fun h' => he_nfrz (h' ▸ hx)
    obtain ⟨Ω₁, hr₁, hinv₁, hbc₁, hX₁, hiso₁_fn⟩ := reorganization_renameHiddenAway_sim {e, g} hinv
    have hiso₁ : Env.UpIsolated Γ_bc Γ_l Ω₁ :=
      hiso₁_fn Γ_bc (fun a ha => BC.LftCtx.live_sub_lifetimes Γ_l a
        (hcons.live_sub ((BC.LftCtx.mem_lifetimes_iff_live Γ_bc).mp ha))) hiso
    have heH : e ∉ Ω₁.hidden := hX₁ e (by simp)
    have hgH : g ∉ Ω₁.hidden := hX₁ g (by simp)
    let Γ_l₂ := Γ_l.substLifetimes τ
    let Ω₂ := Ω₁.substLifetimes τ
    have hr₂ : DirectReorg D Δ Γ_l Ω₁ Γ_l₂ Ω₂ :=
      DirectReorg.collapseLifetimes hτe heq he_nfrz hτfix heH hgH rfl rfl
    have hH := collapse_fixesHidden (Ω := Ω₁) hτe hτfix heH hgH
    have hinv₂ : Env.SimInvariant D Δ Γ_l₂ [] Ω₂ :=
      hinv₁.substLifetimes_of_collapse τ hτe heq hτfix hτfrz heH hgH Env.exposedSubstBack_m258B
        (hp3f := fun _ => Env.SimInvariant.outerSubstLoans_m98I τ (.of_collapse hτe heq hτfix) hinv₁
          fun η hη y he' => hH.2 η hη y (he'.trans (hH.1 η hη)))
        (hplf := fun _ => Env.SimInvariant.outerSubstPromise_m98I τ (.of_collapse hτe heq hτfix) hinv₁
          fun η hη y he' => hH.2 η hη y (he'.trans (hH.1 η hη)))
        (hnff := fun _ => Env.SimInvariant.outerNFSynSubst_m354A τ (.of_collapse hτe heq hτfix) hinv₁)
        (hmbf := fun _ => Env.SimInvariant.outerMbSynSubst_m367B τ (.of_collapse hτe heq hτfix) hinv₁)
    have hcons₂ : BC.LftCtx.ConservativeExt Γ_bc Γ_l₂ :=
      hcons.collapse_elim_left he hg_bc heq he_nfrz hτe hτfix
    have hfrz₂ : Γ_l₂.frozen = Γ_bc.frozen := by
      change Γ_l.frozen.image τ = Γ_bc.frozen
      rw [Finset.image_congr (fun a ha => hτfrz a ha), Finset.image_id', hfrz]
    have hiso₂ : Env.UpIsolated Γ_bc Γ_l₂ Ω₂ :=
      hiso₁.collapse_elim_left hg_bc heq hτe hτfix heH hgH
    -- Restore `Ω.toBC` (differs from `Ω₂.toBC` only in layout annotations mentioning `e`)
    have hcons0 : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
    have hw₁ : Env.WellFormedAndLive D Δ Γ_l Ω₁ := hcons0 ▸ hinv₁.core.wellFormedAndLive
    have hsub₂ : BC.Env.Subtype D Δ.toBC Γ_l₂ Ω₂.toBC Ω.toBC := by
      rw [← hbc₁, Env.toBC_substLifetimes, BC.Env.Subtype.iff_forall₂]
      unfold BC.Env.substLifetimes
      refine List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun p hp => ⟨rfl, ?_⟩)
      have hwf := bindings_toBC_wellFormed hw₁ p hp
      have hcl := bindings_toBC_closed hw₁ p hp
      have hle := BC.Ty.layoutEquivalent_mapOptLifetimes hD (k := Option.map τ) rfl p.2 hwf hcl
        (fun x hx => by
          have hx_bc : x ∈ Γ_bc.live :=
            BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalid_bc p.1 p.2 (hbc₁ ▸ hp)) x hx
          simp [hτfix x (fun h' => he_nbc (h' ▸ hx_bc))])
      rw [← BC.Ty.substLifetimes_eq_mapOpt] at hle
      exact (hle.subtypeRecCS hD .regular Δ.toBC Γ_l₂ ∅ hcl
        (BC.Ty.ClosedIn.substLifetimes τ _ hcl) hwf
        (BC.Ty.WellFormedL.substLifetimes τ hwf)).2
    obtain ⟨Ω₃, hr₃, hinv₃, hbc₃, hiso₃_fn⟩ := reorganization_subtype_sim hinv₂ hsub₂
      (hcons₂.validLifetimes_env hvalid_bc) hD (hiso₂.hup_r' hvalid_bc)
    have hiso₃ : Env.UpIsolated Γ_bc Γ_l₂ Ω₃ := hiso₃_fn Γ_bc hiso₂
    have hlive₂ : Γ_l₂.live = Γ_l.live.erase e := by
      ext x
      simp only [Γ_l₂, BC.LftCtx.substLifetimes, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨y, hy, rfl⟩
        by_cases hye : y = e
        · subst hye; rw [hτe]; exact ⟨Ne.symm he_ne_g, hcons.live_sub hg_bc⟩
        · rw [hτfix y hye]; exact ⟨hye, hy⟩
      · rintro ⟨hxe, hx⟩
        exact ⟨x, hx, hτfix x hxe⟩
    have hdiff₂ : Γ_l₂.live \ Γ_bc.live = (Γ_l.live \ Γ_bc.live).erase e := by
      rw [hlive₂]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      tauto
    have hlt : (Γ_l₂.live \ Γ_bc.live).card < k := by
      rw [hdiff₂, ← hk]
      exact Finset.card_erase_lt_of_mem he
    obtain ⟨Γ'_l, Ω', hr', hinv', hbc', hcons', hfrz', hiso', hnoeq⟩ :=
      ih _ hlt Γ_l₂ Ω₃ rfl hinv₃ hcons₂ hfrz₂ hiso₃ (hbc₃ ▸ hvalid_bc)
    exact ⟨Γ'_l, Ω', (hr₁.tail hr₂).trans (hr₃.trans hr'), hinv', hbc'.trans hbc₃,
      hcons', hfrz', hiso', hnoeq⟩
  · push Not at hex
    exact ⟨Γ_l, Ω, .refl, hinv, rfl, hcons, hfrz, hiso,
      fun e he g hg heg hge => hex e he g hg ⟨heg, hge⟩⟩

/-- One BC reorganization step, simulated in LLBCα under conservative extension (`ConservativeExt`,
    `Γ_l.frozen = Γ_bc.frozen`, `Env.UpIsolated`, `BC.Env.ValidLifetimes`). -/
theorem reorganization_step_sim {Δ : TyVarCtx} {Γ_bc Γ'_bc Γ_l : BC.LftCtx} {Ω : Env}
    {Ω_r' : BC.Env} {σ : SymbolicId → SymbolicId}
    (hinjective : Function.Injective σ)
    (hinv : Env.SimInvariant D Δ Γ_l [] Ω)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hfrz : Γ_l.frozen = Γ_bc.frozen)
    (hiso : Env.UpIsolated Γ_bc Γ_l Ω)
    (hvalid_bc : BC.Env.ValidLifetimes Γ_bc (Ω.toBCWithSymbolicIds σ))
    (hbc : BC.DirectReorg D Δ.toBC Γ_bc (Ω.toBCWithSymbolicIds σ) Γ'_bc Ω_r')
    (hD : D.WellFormed) :
    ∃ Γ'_l Ω',
      Reorg D Δ Γ_l Ω Γ'_l Ω' ∧
      Env.SimInvariant D Δ Γ'_l [] Ω' ∧
      BC.LftCtx.ConservativeExt Γ'_bc Γ'_l ∧
      Γ'_l.frozen = Γ'_bc.frozen ∧
      Env.UpIsolated Γ'_bc Γ'_l Ω' ∧
      BC.Env.ValidLifetimes Γ'_bc Ω_r' ∧
      (∃ σ' : SymbolicId → SymbolicId, Function.Injective σ' ∧
        Ω'.toBCWithSymbolicIds σ' = Ω_r') := by
  have hcons0 : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hw_l : Env.WellFormedAndLive D Δ Γ_l Ω := hcons0 ▸ hinv.core.wellFormedAndLive
  have hvalid_toBC : BC.Env.ValidLifetimes Γ_bc Ω.toBC :=
    env_validLifetimes_of_withSymbols hvalid_bc
  cases hbc with
  | @eliminateLifetime α hα_frz hα_env hΓ' hcons_rem hΩ' =>
      subst hΓ' hΩ'
      exact ⟨Γ_l, Ω, .refl, hinv, hcons.remove hα_frz hcons_rem,
        hfrz.trans (BC.LftCtx.remove_frozen_of_not_mem hα_frz).symm,
        hiso.remove α, BC.Env.ValidLifetimes.remove_of_not_mem hvalid_bc hα_env,
        σ, hinjective, rfl⟩
  | @fold p π τ τ' γs hacc hfold hlive hfrzH hH_unconstr hend hwrite hΓ hvalid =>
      by_cases hγ : γs = []
      · subst hγ
        rw [hΓ, List.toFinset_nil, killSet_emptyset_eq] at hvalid ⊢
        obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω.symbolicIds
        have hinput : Ω.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds σ :=
          Ω.toBCWithSymbolicIds_congr_of_symbolicIds hη
        have haccη := hacc
        rw [← hinput] at haccη
        have haccη_l := (hcons.placeProj_env_forward haccη
          (env_lifetimes_avoid_diff_of_valid (hinput ▸ hvalid_bc))
          (fun _ hc => by cases hc)).1
        have hsub_bc := bcEnvSubtype_of_access_write hacc hwrite
          (bcFold_nil_subtype hfold (access_toBCWithSymbolicIds_wellFormed η hw_l haccη_l).arityOk)
        have hsub_l := bcEnvSubtype_forward hD hcons (fun q hq =>
          ⟨bindings_toBCWithSymbolicIds_wellFormed hw_l σ q hq,
           bindings_toBCWithSymbolicIds_closed hw_l σ q hq⟩) hsub_bc hvalid_bc hvalid
        obtain ⟨Ω', hr, hi, hiso_fn, σ', hσ', hto'⟩ :=
          reorganization_subtype_simWithSymbolicIds hinjective hinv hsub_l
            (hcons.validLifetimes_env hvalid) hD (hiso.hup_r' hvalid)
        exact ⟨Γ_l, Ω', hr, hi, hcons, hfrz, hiso_fn Γ_bc hiso, hvalid, σ', hσ', hto'⟩
      · subst hΓ
        -- Step 1: collapse eliminated lifetimes equal to any `g ∈ γs`
        obtain ⟨Γ_l₁, Ω₁, hr_c, hinv₁, hbc₁, hcons₁, hfrz₁, hiso₁, hno_eq⟩ :=
          preFold_collapse_elim_loop hlive hD _ Γ_l Ω rfl hinv hcons hfrz hiso hvalid_toBC
        have hσ₁ : Ω₁.toBCWithSymbolicIds σ = Ω.toBCWithSymbolicIds σ := by
          simp only [Env.toBCWithSymbolicIds, hbc₁]
        -- Step 2: kill `P(γs.toFinset)` on `Γ_l₁`
        let P := (Γ_l₁.live \ Γ_bc.live).filter
          (fun e => ∃ g ∈ γs.toFinset, BC.LftLe Γ_l₁ (some e) (some g))
        obtain ⟨hno_P, hcons₂, hnoIn_γ, hU_iso, hiso_keep⟩ :=
          hcons₁.preFold_kill hlive hfrzH hH_unconstr hno_eq
        let Γ_l₂ := Γ_l₁.kill P
        have hfrz₂ : Γ_l₂.frozen = Γ_bc.frozen := hno_P.killSet_frozen.trans hfrz₁
        have hiso₂_pre : Env.UpIsolated Γ_bc Γ_l₂ Ω₁ :=
          hiso₁.preFold_kill hcons₁ hlive hfrzH hH_unconstr hno_eq
        have hw₁ : Env.WellFormedAndLive D Δ Γ_l₁ Ω₁ := by
          simpa [Env.consAnonList] using hinv₁.core.wellFormedAndLive
        have hvalid_bc₁ : BC.Env.ValidLifetimes Γ_bc (Ω₁.toBCWithSymbolicIds σ) :=
          hσ₁.symm ▸ hvalid_bc
        have hall_P : BC.Env.Endable D Δ.toBC Γ_l₂ (Ω₁.toBCWithSymbolicIds σ) :=
          hcons₂.endable_env_forward hD
            (fun q hq =>
              ⟨bindings_toBCWithSymbolicIds_wellFormed hw₁ σ q hq,
               bindings_toBCWithSymbolicIds_closed hw₁ σ q hq⟩)
            (hσ₁.symm ▸ hend hγ) (env_lifetimes_avoid_diff_of_valid hvalid_bc₁)
        have hend_P : BC.Env.EndLifetimes D Γ_l₂ (Ω₁.toBCWithSymbolicIds σ)
            (Ω₁.toBCWithSymbolicIds σ) :=
          bcEnv_endLifetimes_refl_of_valid hD
            (fun q hq => BC.Ty.WellFormed.iff_closed_L.mpr
              ⟨bindings_toBCWithSymbolicIds_closed hw₁ σ q hq,
               bindings_toBCWithSymbolicIds_wellFormed hw₁ σ q hq⟩)
            (hcons₂.validLifetimes_env hvalid_bc₁)
        obtain ⟨Ω₂, hr_p, hinv₂, hup₂, hhid₂, hanc₂, σ₂, hσ₂, hto₂⟩ :=
          reorganization_endLifetimes_simWithSymbolicIds hinjective hinv₁ hno_P
            hiso₂_pre.hup_live hall_P hend_P hD
        change Reorg D Δ Γ_l₁ Ω₁ Γ_l₂ Ω₂ at hr_p
        change Env.SimInvariant D Δ Γ_l₂ [] Ω₂ at hinv₂
        have hiso₂ : Env.UpIsolated Γ_bc Γ_l₂ Ω₂ :=
          hiso₂_pre.of_anchors_hidden hup₂ (fun _ h => (hhid₂ _).mp h) hanc₂
        have hto₂' : Ω₂.toBCWithSymbolicIds σ₂ = Ω.toBCWithSymbolicIds σ := hto₂.trans hσ₁
        have hvalid_bc₂ : BC.Env.ValidLifetimes Γ_bc (Ω₂.toBCWithSymbolicIds σ₂) :=
          hto₂'.symm ▸ hvalid_bc
        -- Step 3: run `reorganization_fold_hide_sim` at `(Γ_l₂, Ω₂)`
        have hh : HideCtx Γ_l₂ γs :=
          ⟨hlive.trans hcons₂.live_sub, by rw [hfrz₂]; exact hfrzH, hnoIn_γ⟩
        have hacc₂ : BC.Env.PlaceProj Γ_l₂ (Ω₂.toBCWithSymbolicIds σ₂) p .mut τ π := by
          rw [hto₂']
          exact (hcons₂.placeProj_env_forward hacc (env_lifetimes_avoid_diff_of_valid hvalid_bc)
            (fun _ hc => by cases hc)).1
        have hw₂ : Env.WellFormedAndLive D Δ Γ_l₂ Ω₂ := by
          simpa only [Env.consAnonList_nil] using hinv₂.core.wellFormedAndLive
        obtain ⟨η₂, hη₂⟩ := exists_namespace_permutation hσ₂ Ω₂.symbolicIds
        have hη₂_eq : Ω₂.toBCWithSymbolicIds η₂ = Ω₂.toBCWithSymbolicIds σ₂ :=
          Ω₂.toBCWithSymbolicIds_congr_of_symbolicIds hη₂
        have hτ_wf : τ.WellFormed D Δ.toBC :=
          BC.Ty.WellFormed.iff_closed_L.mpr
            ⟨access_toBCWithSymbolicIds_closed η₂ hw₂ (hη₂_eq.symm ▸ hacc₂),
             access_toBCWithSymbolicIds_wellFormed η₂ hw₂ (hη₂_eq.symm ▸ hacc₂)⟩
        have hτ'_comp := Call.fold_compat hD hfold hτ_wf.toL hτ_wf.closed
        have hτ'_wf : τ'.WellFormed D Δ.toBC :=
          BC.Ty.WellFormed.iff_closed_L.mpr
            ⟨(BC.Compat.closed_iff hD hτ'_comp).mpr hτ_wf.closed,
             (BC.Compat.wellFormedL_iff hD hτ'_comp).mpr hτ_wf.toL⟩
        have hτ_val : ∀ z ∈ Γ_l₂.live \ Γ_bc.live, z ∉ τ.lifetimes := fun z hz hm =>
          env_lifetimes_avoid_diff_of_valid hvalid_bc z hz
            ((hcons₂.placeProj_env_forward hacc (env_lifetimes_avoid_diff_of_valid hvalid_bc)
              (fun _ hc => by cases hc)).2 hm)
        have hτ'_val : ∀ z ∈ Γ_l₂.live \ Γ_bc.live, z ∉ τ'.lifetimes := by
          intro z hz hm
          have hτ'_in : τ'.ValidLifetimes (Γ_bc.kill γs.toFinset) :=
            bcEnvWrite_validLifetimes_new hwrite hvalid
          exact (Finset.mem_sdiff.mp hz).2
            ((Finset.mem_filter.mp (BC.Ty.allValidLifetimes_iff_lifetimes.mp hτ'_in z hm)).1)
        have hfold₂ : BC.Fold D Δ.toBC Γ_l₂ γs τ τ' :=
          bcFold_leExcept hD hcons₂.leExcept (fun _ hz => (Finset.mem_sdiff.mp hz).2)
            hfold hτ_wf hτ'_wf hτ_val hτ'_val
            (fun z hz hγm => (Finset.mem_sdiff.mp hz).2 (hlive (List.mem_toFinset.mpr hγm)))
        have hend₂ : BC.Env.Endable D Δ.toBC Γ_l₂ (Ω₂.toBCWithSymbolicIds σ₂) := by
          rw [hto₂', ← hσ₁]; exact hall_P
        have hwrite₂ : BC.Env.Write (Ω₂.toBCWithSymbolicIds σ₂) π τ' Ω_r' := hto₂'.symm ▸ hwrite
        have hno_γ : BC.NoOutliveFrozen Γ_bc γs.toFinset :=
          noOutliveFrozen_of_unconstrained hfrzH hH_unconstr
        have hγ_filt : γs.toFinset.filter (· ∈ Γ_bc.live) = γs.toFinset :=
          Finset.filter_true_of_mem fun x hx => hlive hx
        have hcons_k : BC.LftCtx.ConservativeExt (Γ_bc.kill γs.toFinset) (Γ_l₂.kill γs.toFinset) := by
          have hk := hcons₂.kill hno_γ
          rwa [hγ_filt] at hk
        have hU_vis₂ : ∀ c ∈ HideCtx.upOut Γ_l₂ γs, ∀ β,
            BC.LftLe (hideBase Γ_l₂ γs) (some c.longer) (some β) →
            ∀ x v, (BC.Binder.named x, v) ∈ Ω₂.bindings → β ∉ v.toBC.lifetimes := by
          intro c hc β hle x v hm hβ
          obtain ⟨hcm, hcs, hne⟩ := Finset.mem_filter.mp hc
          have hβ_bc : β ∈ Γ_bc.live :=
            named_toBC_lifetimes_in_bc hfrz₂ (env_validLifetimes_of_withSymbols hvalid_bc₂) hinv₂
              x v hm β hβ
          exact (hU_iso c hcm hcs hne).2 β hβ_bc (hh.base_le.2.2 c.longer β hle)
        have hup_r'₂ : ∀ c ∈ Ω₂.upConstraints ∪ HideCtx.upOut Γ_l₂ γs, ∀ β,
            BC.LftLe (Γ_l₂.kill γs.toFinset) (some c.longer) (some β) →
            ∀ x τ₀, (x, τ₀) ∈ Ω_r'.bindings → β ∉ τ₀.lifetimes := by
          intro c hc β hle x τ₀ hm hβ
          have hβ_bc : β ∈ Γ_bc.live :=
            (Finset.mem_filter.mp (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalid x τ₀ hm) β hβ)).1
          rcases Finset.mem_union.mp hc with hΩ | hU
          · have hcl : c.longer ∈ (Γ_l₂.kill γs.toFinset).live :=
              hh.mem_kill_live.mpr ⟨hiso₂.target_live c hΩ,
                fun hγm => hiso₂.target_isolated c hΩ c.longer (hlive (List.mem_toFinset.mpr hγm)) .refl⟩
            exact hiso₂.target_isolated c hΩ β hβ_bc (BC.LftLe.killSet_live_inv hle hcl)
          · obtain ⟨hcm, hcs, hne⟩ := Finset.mem_filter.mp hU
            have hcl : c.longer ∈ (Γ_l₂.kill γs.toFinset).live := (hh.upOut_valid c hU).2
            exact (hU_iso c hcm hcs hne).2 β hβ_bc (BC.LftLe.killSet_live_inv hle hcl)
        obtain ⟨Ω', hr_f, hi_f, ⟨σ', hσ', hto'⟩, hhid_f, hanc_f, hup_f⟩ :=
          reorganization_fold_hide_sim hσ₂ hh (hinv₂.equiv hh.le_base hh.base_le) hacc₂ hfold₂
            hend₂ hwrite₂ (hcons_k.validLifetimes_env hvalid) (hiso₂.hupγ hlive) hU_vis₂ hup_r'₂
        have heq : DirectReorg D Δ Γ_l₂ Ω₂ (hideBase Γ_l₂ γs) Ω₂ :=
          .equiv hh.le_base hh.base_le rfl
        have hiso_f : Env.UpIsolated (Γ_bc.kill γs.toFinset) (Γ_l₂.kill γs.toFinset) Ω' := by
          have hup₂_wf : Env.UpWf Γ_l₂ Ω₂ := by
            simpa only [Env.consAnonList_nil] using hinv₂.upWf
          have hhw₂ : Env.HiddenWf Γ_l₂ Ω₂ := by
            simpa only [Env.consAnonList_nil] using hinv₂.hiddenWf
          have h := hiso₂.fold hcons₂ hup₂_wf hhw₂.not_live hlive hnoIn_γ
            (fun c hc hcs hne => (hU_iso c hc hcs hne).2) hhid_f hanc_f
          exact h.of_anchors_hidden (by
            rw [hup_f]; rfl) (fun _ hx => hx) (fun _ hp => hp)
        have hfrz_f : (Γ_l₂.kill γs.toFinset).frozen = (Γ_bc.kill γs.toFinset).frozen := by
          rw [hh.kill_frozen, hfrz₂, hno_γ.killSet_frozen]
        exact ⟨Γ_l₂.kill γs.toFinset, Ω',
          hr_c.trans (hr_p.trans ((Reorg.single heq).trans hr_f)),
          hi_f, hcons_k, hfrz_f, hiso_f, hvalid, σ', hσ', hto'⟩
  | @unfold p π T αs τs T_d γs hacc hT hone hfresh hΓ hwrite =>
      by_cases hex : T_d.ctorExists 0 = []
      · have hγ : γs = [] :=
          List.eq_nil_of_length_eq_zero (by rw [hfresh.1, hex, List.length_nil])
        subst hγ
        rw [hΓ, BC.LftCtx.extend_nil_nil]
        obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω.symbolicIds
        have hinput : Ω.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds σ :=
          Ω.toBCWithSymbolicIds_congr_of_symbolicIds hη
        have haccη := hacc
        rw [← hinput] at haccη
        have haccη_l := (hcons.placeProj_env_forward haccη
          (env_lifetimes_avoid_diff_of_valid (hinput ▸ hvalid_bc))
          (fun _ hc => by cases hc)).1
        have hwfa := access_toBCWithSymbolicIds_wellFormed η hw_l haccη_l
        simp only [BC.Ty.WellFormedL] at hwfa
        obtain ⟨⟨T_d', hT', hlenα, hlenτw⟩, -⟩ := hwfa
        obtain rfl := hT.unique hT'
        have hva := BC.Ty.ValidLifetimes_adt.mp
          (bcEnvRead_validLifetimes (Call.envAccess_read hacc) hvalid_bc)
        have hnew : (BC.Ty.cons T 0 τs
            (T_d.fieldTypesExists 0 αs τs (([] : List BC.Lifetime).map some))).ValidLifetimes Γ_bc :=
          BC.Ty.ValidLifetimes_cons.mpr fun υ hυ =>
            BC.TypeDecl.fieldTypesExists_allLive
              (fun α hα => BC.LftValidV_ofOpt.mp (hva.1 _ (List.mem_map_of_mem hα))) hva.2 0
              (by simp) hυ
        have hvalid' : BC.Env.ValidLifetimes Γ_bc Ω_r' :=
          bcEnvWrite_allValid hwrite hvalid_bc hnew
        have hsub_bc : BC.Env.Subtype D Δ.toBC Γ_bc (Ω.toBCWithSymbolicIds σ) Ω_r' :=
          bcEnvSubtype_of_access_write hacc hwrite
            (bcUnfold_nil_subtype hT hone hex (by simpa using hlenα.symm) hlenτw.symm)
        have hsub_l := bcEnvSubtype_forward hD hcons (fun q hq =>
          ⟨bindings_toBCWithSymbolicIds_wellFormed hw_l σ q hq,
           bindings_toBCWithSymbolicIds_closed hw_l σ q hq⟩) hsub_bc hvalid_bc hvalid'
        obtain ⟨Ω', hr, hi, hiso_fn, σ', hσ', hto'⟩ :=
          reorganization_subtype_simWithSymbolicIds hinjective hinv hsub_l
            (hcons.validLifetimes_env hvalid') hD (hiso.hup_r' hvalid')
        exact ⟨Γ_l, Ω', hr, hi, hcons, hfrz, hiso_fn Γ_bc hiso, hvalid', σ', hσ', hto'⟩
      · subst hΓ
        -- Move any eliminated/hidden lifetimes colliding with `γs` to fresh names first
        have hγ_not_bc : ∀ g ∈ γs.toFinset, g ∉ Γ_bc.live := fun g hg hl => by
          have hm : g ∈ γs.toFinset ∩ Γ_bc.lifetimes :=
            Finset.mem_inter.mpr ⟨hg, BC.LftCtx.live_sub_lifetimes Γ_bc g hl⟩
          rw [hfresh.2.2] at hm
          exact Finset.notMem_empty g hm
        obtain ⟨Γ_l₁, Ω₁, hr_ren, hinv₁, hbc₁, hcons₁, hfrz₁, hiso₁, hγ_nL, -⟩ :=
          reorganization_renameElimAway_sim γs.toFinset hγ_not_bc hcons hfrz hiso hvalid_toBC hinv
        have hσ₁ : Ω₁.toBCWithSymbolicIds σ = Ω.toBCWithSymbolicIds σ := by
          simp only [Env.toBCWithSymbolicIds, hbc₁]
        obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω₁.symbolicIds
        have hinput : Ω₁.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds σ :=
          (Ω₁.toBCWithSymbolicIds_congr_of_symbolicIds hη).trans hσ₁
        rw [← hinput] at hacc hwrite hvalid_bc
        obtain ⟨i_r, Pi⟩ := π
        have hacc_l : BC.Env.PlaceProj Γ_l₁ (Ω₁.toBCWithSymbolicIds η) p .mut
            (.adt T (αs.map BC.LftVar.ofOpt) τs) ⟨i_r, Pi⟩ :=
          (hcons₁.placeProj_env_forward hacc (env_lifetimes_avoid_diff_of_valid hvalid_bc)
            (fun _ hc => by cases hc)).1
        obtain ⟨i_l, c, θ₀, υs, ηs, φ, hc, hpl, hm, hu, hbot, hnd, hlenη⟩ :=
          unfold_transfer η hinv₁ hacc_l hT
        obtain rfl : c = 0 := by omega
        have hfresh_l : BC.Fresh (T_d.ctorExists 0).length γs Γ_l₁.lifetimes :=
          ⟨hfresh.1, hfresh.2.1, Finset.eq_empty_of_forall_notMem fun x hx =>
            hγ_nL x (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2⟩
        obtain ⟨Ω₀, Ω₁', θ₁, τs₁, υs₀, φ₀, hr₀, hinv₀, hpl₀, -, -, hw₁, hinv_u, hsub_u, hall_u,
            -, ⟨ρ, hinjρ, hρΓ, hup₀_n, hhid₀_n, hanc₀_n⟩⟩ :=
          reveal_sim hD hinv₁ hiso₁.hid_shortcut hacc_l hT hc hpl hm hu hbot hnd
            (hlenη ▸ hfresh_l) hwrite
        have hγΓ_l : ∀ γ ∈ γs, γ ∉ Γ_l₁.lifetimes := fun γ hγ =>
          hγ_nL γ (List.mem_toFinset.mpr hγ)
        have hγ_live_l : ∀ γ ∈ γs, γ ∉ Γ_l₁.live := fun γ hγ hl =>
          hγΓ_l γ hγ (BC.LftCtx.live_sub_lifetimes Γ_l₁ γ hl)
        have hun := unfold_step (Δ := Δ) hpl₀ hT hone hfresh.2.1 hγΓ_l hw₁
        let U := Ω₀.upConstraints.filter fun c => c.shorter ∈ γs.toFinset
        let Γ_u := extendUp Γ_l₁ γs U
        let Ω_u := Ω₁'.withUp (Ω₀.upConstraints \ U)
        -- Transport `UpIsolated` through `ρ` → `Ω₀` → `Ω_u`, and `ConservativeExt` via `extend_up`
        have hΓ_bc_ρ : Γ_bc.substLifetimes ρ = Γ_bc :=
          lftCtx_substLifetimes_eq_self ρ fun a ha =>
            hρΓ a (BC.LftCtx.live_sub_lifetimes Γ_l₁ a
              (hcons₁.live_sub ((BC.LftCtx.mem_lifetimes_iff_live Γ_bc).mp ha)))
        have hΓ_l₁_ρ : Γ_l₁.substLifetimes ρ = Γ_l₁ :=
          lftCtx_substLifetimes_eq_self ρ hρΓ
        have hiso₀ : Env.UpIsolated Γ_bc Γ_l₁ Ω₀ := by
          have h := hiso₁.substLifetimes_inj hinjρ
          rw [hΓ_bc_ρ, hΓ_l₁_ρ] at h
          exact h.of_anchors_hidden hup₀_n hhid₀_n hanc₀_n
        have hU_sh : ∀ c ∈ U, c.shorter ∈ γs := fun c hc =>
          List.mem_toFinset.mp (Finset.mem_filter.mp hc).2
        have hU_lg : ∀ c ∈ U, c.longer ∈ Γ_l₁.live ∧
            ∀ y ∈ Γ_bc.live, ¬ BC.LftLe Γ_l₁ (some c.longer) (some y) := fun c hc =>
          ⟨hiso₀.target_live c (Finset.mem_filter.mp hc).1,
           hiso₀.target_isolated c (Finset.mem_filter.mp hc).1⟩
        have hext := hcons₁.extend_up hγ_live_l hU_sh hU_lg
        have hcons_u : BC.LftCtx.ConservativeExt (Γ_bc.extend γs []) Γ_u := hext.2.2.1
        have hfrz_u : Γ_u.frozen = (Γ_bc.extend γs []).frozen := by
          rw [BC.LftCtx.extend_nil_frozen, ← hfrz₁]
          exact hext.2.1
        have hhr₀ := place_envRead hpl₀
        have hh_sub : ∀ x ∈ Ω₁'.hidden, x ∈ Ω₀.hidden := fun x hx => by
          have hp := hw₁.hidden_perm hhr₀
          have hmem : x ∈ Ω₁'.hidden ++ (Value.adt T 0 false (some (αs, θ₁)) τs₁ υs₀ γs none φ₀).hidden :=
            List.mem_append_left _ hx
          rw [hp.mem_iff, List.mem_append] at hmem
          rcases hmem with h1 | h2
          · exact h1
          · exact hhr₀.hidden_subset x (by
              simp only [Value.hidden] at h2 ⊢
              exact List.mem_append_right _ h2)
        have hγ_nh : ∀ γ ∈ γs, γ ∉ Ω₁'.hidden := fun γ hγ hmem => by
          have hlive_u : γ ∈ Γ_u.live := by
            change γ ∈ (Γ_l₁.extend γs _).live
            rw [hext.1]
            exact Finset.mem_union_right _ (List.mem_toFinset.mpr hγ)
          have hhw_u : Env.HiddenWf Γ_u Ω_u := by
            simpa only [Env.consAnonList_nil] using hinv_u.hiddenWf
          exact hhw_u.not_live γ hmem hlive_u
        have ha_sub : ∀ q ∈ Ω₁'.anchors, q ∈ Ω₀.anchors := fun q hq =>
          (hw₁.anchors_mem_iff hhr₀ (by simp [Value.anchorList, Value.folds, foldAnchors]) q).mp hq
        have hiso_u : Env.UpIsolated (Γ_bc.extend γs []) Γ_u Ω_u :=
          hiso₀.unfold hcons₁ hγ_live_l hh_sub hγ_nh ha_sub
        -- Valid lifetimes of `Ω_r'` in `Γ_bc.extend γs []`
        have hall_bc : BC.Env.ValidLifetimes (Γ_bc.extend γs []) Ω_r' := by
          have hΓγ : ∀ a, BC.LftLive Γ_bc a → BC.LftLive (Γ_bc.extend γs []) a :=
            fun a ha => (BC.LftCtx.extend_nil_live _ _ a).mpr (.inl ha)
          have hroot : BC.Env.ValidLifetimes (Γ_bc.extend γs []) (Ω₁.toBCWithSymbolicIds η) :=
            fun x τ hq => BC.Ty.ValidLifetimes.monoLive hΓγ (hvalid_bc x τ hq)
          have hva := BC.Ty.ValidLifetimes_adt.mp
            (bcEnvRead_validLifetimes (Call.envAccess_read hacc) hvalid_bc)
          have hnew : (BC.Ty.cons T 0 τs
              (T_d.fieldTypesExists 0 αs τs (γs.map some))).ValidLifetimes (Γ_bc.extend γs []) :=
            BC.Ty.ValidLifetimes_cons.mpr fun υ hυ =>
              BC.TypeDecl.fieldTypesExists_allLive
                (fun α hα => by
                  have h := BC.LftValidV_ofOpt.mp (hva.1 _ (List.mem_map_of_mem hα))
                  cases α with
                  | none => exact Or.inl rfl
                  | some a => exact BC.LftValid_some.mpr (hΓγ a (BC.LftValid_some.mp h)))
                (fun τ hτ => BC.Ty.ValidLifetimes.monoLive hΓγ (hva.2 τ hτ)) 0
                (fun γ hγ => by
                  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hγ
                  exact BC.LftValid_some.mpr ((BC.LftCtx.extend_nil_live _ _ a).mpr (.inr ha))) hυ
          exact bcEnvWrite_allValid hwrite hroot hnew
        obtain ⟨Ω₂, hr₂, hi₂, hiso₂_fn, σ', hσ', hto'⟩ :=
          reorganization_subtype_simWithSymbolicIds η.injective hinv_u hsub_u hall_u hD
            (hiso_u.hup_r' hall_bc)
        exact ⟨Γ_u, Ω₂, hr_ren.trans ((hr₀.tail hun).trans hr₂), hi₂, hcons_u, hfrz_u,
          hiso₂_fn (Γ_bc.extend γs []) hiso_u, hall_bc, σ', hσ', hto'⟩
  | @forgetMutBorrow p π β τ_p τ_c n Pis γss τs υs υs' H hacc hlenPi hlenγ hlenτ hlenυ hlenυ'
      h0 hH hsteps hnd hlive hfrzH hβ hH_unconstr hdisj hend hkill hforg hwrite hΓ hvalid =>
      by_cases hHe : H = ∅
      · subst hHe
        rw [hΓ, killSet_emptyset_eq] at hvalid ⊢
        obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω.symbolicIds
        have hinput : Ω.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds σ :=
          Ω.toBCWithSymbolicIds_congr_of_symbolicIds hη
        have haccη := hacc
        rw [← hinput] at haccη
        have haccη_l := (hcons.placeProj_env_forward haccη
          (env_lifetimes_avoid_diff_of_valid (hinput ▸ hvalid_bc))
          (fun _ hc => by cases hc)).1
        have hτc : τ_c.ArityOk D := by
          have h := (access_toBCWithSymbolicIds_wellFormed η hw_l haccη_l).arityOk
          simp only [BC.Ty.ArityOk] at h
          exact h.2
        have hsub_bc := bcForget_nil_envSubtype hacc hlenPi hlenγ hlenτ hlenυ hlenυ' h0 hH hsteps
          hkill hforg hwrite hD hτc
        have hsub_l := bcEnvSubtype_forward hD hcons (fun q hq =>
          ⟨bindings_toBCWithSymbolicIds_wellFormed hw_l σ q hq,
           bindings_toBCWithSymbolicIds_closed hw_l σ q hq⟩) hsub_bc hvalid_bc hvalid
        obtain ⟨Ω', hr, hi, hiso_fn, σ', hσ', hto'⟩ :=
          reorganization_subtype_simWithSymbolicIds hinjective hinv hsub_l
            (hcons.validLifetimes_env hvalid) hD (hiso.hup_r' hvalid)
        exact ⟨Γ_l, Ω', hr, hi, hcons, hfrz, hiso_fn Γ_bc hiso, hvalid, σ', hσ', hto'⟩
      · subst hH hΓ
        -- Step 1: collapse eliminated lifetimes equal to any `g ∈ γss.flatten`
        obtain ⟨Γ_l₁, Ω₁, hr_c, hinv₁, hbc₁, hcons₁, hfrz₁, hiso₁, hno_eq⟩ :=
          preFold_collapse_elim_loop hlive hD _ Γ_l Ω rfl hinv hcons hfrz hiso hvalid_toBC
        have hσ₁ : Ω₁.toBCWithSymbolicIds σ = Ω.toBCWithSymbolicIds σ := by
          simp only [Env.toBCWithSymbolicIds, hbc₁]
        -- Step 2: kill `P(γss.flatten.toFinset)` on `Γ_l₁`
        let Hset := γss.flatten.toFinset
        let P := (Γ_l₁.live \ Γ_bc.live).filter
          (fun e => ∃ g ∈ Hset, BC.LftLe Γ_l₁ (some e) (some g))
        obtain ⟨hno_P, hcons₂, hnoIn_H, hU_iso, hiso_keep⟩ :=
          hcons₁.preFold_kill hlive hfrzH hH_unconstr hno_eq
        let Γ_l₂ := Γ_l₁.kill P
        have hfrz₂ : Γ_l₂.frozen = Γ_bc.frozen := hno_P.killSet_frozen.trans hfrz₁
        have hiso₂_pre : Env.UpIsolated Γ_bc Γ_l₂ Ω₁ :=
          hiso₁.preFold_kill hcons₁ hlive hfrzH hH_unconstr hno_eq
        have hw₁ : Env.WellFormedAndLive D Δ Γ_l₁ Ω₁ := by
          simpa [Env.consAnonList] using hinv₁.core.wellFormedAndLive
        have hvalid_bc₁ : BC.Env.ValidLifetimes Γ_bc (Ω₁.toBCWithSymbolicIds σ) :=
          hσ₁.symm ▸ hvalid_bc
        have hall_P : BC.Env.Endable D Δ.toBC Γ_l₂ (Ω₁.toBCWithSymbolicIds σ) :=
          hcons₂.endable_env_forward hD
            (fun q hq =>
              ⟨bindings_toBCWithSymbolicIds_wellFormed hw₁ σ q hq,
               bindings_toBCWithSymbolicIds_closed hw₁ σ q hq⟩)
            (hσ₁.symm ▸ hend hHe) (env_lifetimes_avoid_diff_of_valid hvalid_bc₁)
        have hend_P : BC.Env.EndLifetimes D Γ_l₂ (Ω₁.toBCWithSymbolicIds σ)
            (Ω₁.toBCWithSymbolicIds σ) :=
          bcEnv_endLifetimes_refl_of_valid hD
            (fun q hq => BC.Ty.WellFormed.iff_closed_L.mpr
              ⟨bindings_toBCWithSymbolicIds_closed hw₁ σ q hq,
               bindings_toBCWithSymbolicIds_wellFormed hw₁ σ q hq⟩)
            (hcons₂.validLifetimes_env hvalid_bc₁)
        obtain ⟨Ω₂, hr_p, hinv₂, hup₂, hhid₂, hanc₂, σ₂, hσ₂, hto₂⟩ :=
          reorganization_endLifetimes_simWithSymbolicIds hinjective hinv₁ hno_P
            hiso₂_pre.hup_live hall_P hend_P hD
        change Reorg D Δ Γ_l₁ Ω₁ Γ_l₂ Ω₂ at hr_p
        change Env.SimInvariant D Δ Γ_l₂ [] Ω₂ at hinv₂
        have hiso₂ : Env.UpIsolated Γ_bc Γ_l₂ Ω₂ :=
          hiso₂_pre.of_anchors_hidden hup₂ (fun _ h => (hhid₂ _).mp h) hanc₂
        have hto₂' : Ω₂.toBCWithSymbolicIds σ₂ = Ω.toBCWithSymbolicIds σ := hto₂.trans hσ₁
        have hvalid_bc₂ : BC.Env.ValidLifetimes Γ_bc (Ω₂.toBCWithSymbolicIds σ₂) :=
          hto₂'.symm ▸ hvalid_bc
        -- Step 3: sanitize BC's fold steps at `Γ_bc`, then forward them to `Γ_l₂`
        have hw₂ : Env.WellFormedAndLive D Δ Γ_l₂ Ω₂ := by
          simpa only [Env.consAnonList_nil] using hinv₂.core.wellFormedAndLive
        obtain ⟨η₀, hη₀⟩ := exists_namespace_permutation hσ₂ Ω₂.symbolicIds
        have hη₀_eq : Ω₂.toBCWithSymbolicIds η₀ = Ω.toBCWithSymbolicIds σ :=
          (Ω₂.toBCWithSymbolicIds_congr_of_symbolicIds hη₀).trans hto₂'
        have hacc_l₂ : BC.Env.PlaceProj Γ_l₂ (Ω₂.toBCWithSymbolicIds η₀) p .mut
            (.mutBorrow (some β) τ_p τ_c) π := by
          rw [hη₀_eq]
          exact (hcons₂.placeProj_env_forward hacc (env_lifetimes_avoid_diff_of_valid hvalid_bc)
            (fun _ hc => by cases hc)).1
        have hwa : (BC.Ty.mutBorrow (some β) τ_p τ_c).WellFormedV D Δ.toBC :=
          ⟨access_toBCWithSymbolicIds_closed η₀ hw₂ hacc_l₂,
           access_toBCWithSymbolicIds_wellFormed η₀ hw₂ hacc_l₂⟩
        obtain ⟨-, hwp, hwc, -⟩ := BC.Ty.WellFormedV.mutBorrow_iff.mp hwa
        have hvmb_bc := BC.Ty.ValidLifetimes_mutBorrow.mp
          (bcEnvRead_validLifetimes (Call.envAccess_read hacc) hvalid_bc)
        have hβ_bc : β ∈ Γ_bc.live := BC.LftValid_some.mp (BC.LftValidV_ofOpt.mp hvmb_bc.1)
        have hvp_bc : τ_p.ValidLifetimes Γ_bc := hvmb_bc.2.1
        have hvc_bc : τ_c.ValidLifetimes Γ_bc := hvmb_bc.2.2
        have hdead_bc : ∀ a, BC.LftDead Γ_bc a → BC.LftDead (Γ_bc.killOpt (some β)) a :=
          fun a ha => ha.kill_mono (some β)
        obtain ⟨hW, hυC, hsteps_bc⟩ := forget_steps_endDead (Γ := Γ_bc) hD hdead_bc hlenPi hlenγ
          hlenτ hlenυ hlenυ' hsteps (by rw [h0]; exact hwc)
        have hlenτ' : (τs.map (BC.Ty.endDeadLifetimes Γ_bc)).length = n + 1 := by simp [hlenτ]
        have hlenυ₁ : (υs.map (BC.Ty.endDeadLifetimes Γ_bc)).length = n := by simp [hlenυ]
        have hlenυ₂ : (υs'.map (BC.Ty.endDeadLifetimes Γ_bc)).length = n := by simp [hlenυ']
        have h0' : (τs.map (BC.Ty.endDeadLifetimes Γ_bc))[0]'(by omega) = τ_c := by
          simp only [List.getElem_map, h0]
          exact endDead_self_of_valid hvc_bc
        have hfolds_l₂ : ∀ k (hk : k < (υs'.map (BC.Ty.endDeadLifetimes Γ_bc)).length),
            (υs'.map (BC.Ty.endDeadLifetimes Γ_bc))[k].ValidLifetimes Γ_l₂ := fun k hk => by
          simp only [List.getElem_map]
          exact hcons₂.validLifetimes_ty (BC.Ty.allValid_endDeadLifetimes (hυC k (by omega)) Γ_bc)
        obtain ⟨hle_k, hZ_nbc⟩ := leExcept_killOpt hcons₂ β
        have hZ_nk : ∀ z ∈ (Γ_l₂.killOpt (some β)).live \ (Γ_bc.killOpt (some β)).live,
            z ∉ (Γ_bc.killOpt (some β)).live := fun z hz => (Finset.mem_sdiff.mp hz).2
        have hsteps_l₂ : ∀ k (hk : k < n),
            BC.NoBorrowLoanPath ((τs.map (BC.Ty.endDeadLifetimes Γ_bc))[k]'(by simp [hlenτ]; omega))
              Pis[k] ∧
            BC.Ty.Read ((τs.map (BC.Ty.endDeadLifetimes Γ_bc))[k]'(by simp [hlenτ]; omega)) Pis[k]
              ((υs.map (BC.Ty.endDeadLifetimes Γ_bc))[k]'(by simp [hlenυ]; omega)) ∧
            BC.Fold D Δ.toBC (Γ_l₂.killOpt (some β)) γss[k]
              ((υs.map (BC.Ty.endDeadLifetimes Γ_bc))[k]'(by simp [hlenυ]; omega))
              ((υs'.map (BC.Ty.endDeadLifetimes Γ_bc))[k]'(by simp [hlenυ']; omega)) ∧
            BC.Ty.Write ((τs.map (BC.Ty.endDeadLifetimes Γ_bc))[k]'(by simp [hlenτ]; omega)) Pis[k]
              ((υs'.map (BC.Ty.endDeadLifetimes Γ_bc))[k]'(by simp [hlenυ']; omega))
              ((τs.map (BC.Ty.endDeadLifetimes Γ_bc))[k + 1]'(by simp [hlenτ]; omega)) := by
          intro k hk
          obtain ⟨hfp, hrd, hfld, hwr⟩ := hsteps_bc k hk
          have hτk_wf : (τs[k]'(by omega)).WellFormedV D Δ.toBC := hW k (by omega)
          have hυk_wf : (υs[k]'(by omega)).WellFormedV D Δ.toBC :=
            Call.read_wellFormed (hsteps k hk).2.1 hτk_wf
          have hυk'_cl : (υs'[k]'(by omega)).Closed := hυC k hk
          have hυk_ed_wf : ((υs.map (BC.Ty.endDeadLifetimes Γ_bc))[k]'(by simp [hlenυ]; omega)).WellFormed
              D Δ.toBC := by
            simp only [List.getElem_map]
            have hle_ed := (BC.SubtypeM.endDeadLifetimes (D := D) (Δ := Δ.toBC) (Γ := Γ_bc)
              (Ξ := Γ_bc) (fun _ h => h) (υs[k]'(by omega)) hυk_wf.1 hυk_wf.2 ∅ .regular).2
            have hcl' := (hle_ed.closed_iff hD).mpr hυk_wf.1
            exact BC.Ty.WellFormed.iff_closed_L.mpr
              ⟨hcl', (hle_ed.wellFormedL_iff hD hcl').mpr hυk_wf.2⟩
          have hυk'_ed_wf : ((υs'.map (BC.Ty.endDeadLifetimes Γ_bc))[k]'(by simp [hlenυ']; omega)).WellFormed
              D Δ.toBC := by
            have hcomp := Call.fold_compat hD hfld hυk_ed_wf.toL hυk_ed_wf.closed
            exact BC.Ty.WellFormed.iff_closed_L.mpr
              ⟨(BC.Compat.closed_iff hD hcomp).mpr hυk_ed_wf.closed,
               (BC.Compat.wellFormedL_iff hD hcomp).mpr hυk_ed_wf.toL⟩
          have hγk_bc : ∀ g ∈ γss[k], g ∈ Γ_bc.live := fun g hg =>
            hlive (List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨γss[k], List.getElem_mem _, hg⟩))
          refine ⟨hfp, hrd, bcFold_leExcept hD hle_k hZ_nk hfld hυk_ed_wf hυk'_ed_wf
            (fun z hz hm => by
              simp only [List.getElem_map] at hm
              exact hZ_nbc z hz (BC.Ty.allValidLifetimes_iff_lifetimes.mp
                (BC.Ty.allValid_endDeadLifetimes hυk_wf.1 Γ_bc) z hm))
            (fun z hz hm => by
              simp only [List.getElem_map] at hm
              exact hZ_nbc z hz (BC.Ty.allValidLifetimes_iff_lifetimes.mp
                (BC.Ty.allValid_endDeadLifetimes hυk'_cl Γ_bc) z hm))
            (fun z hz hgm => hZ_nbc z hz (hγk_bc z hgm)), hwr⟩
        have hkill_bc : BC.Subtype D Δ.toBC (Γ_bc.killOpt (some β)) ∅
            ((τs.map (BC.Ty.endDeadLifetimes Γ_bc))[n]'(by omega)) τ_p := by
          simp only [List.getElem_map]
          have hn_wf := hW n (by omega)
          exact .trans (BC.SubtypeM.endDeadLifetimes hdead_bc _ hn_wf.1 hn_wf.2 ∅ .regular).2 hkill
        have hτn_ed_wf : ((τs.map (BC.Ty.endDeadLifetimes Γ_bc))[n]'(by omega)).WellFormed D Δ.toBC := by
          simp only [List.getElem_map]
          have hn_wf := hW n (by omega)
          have hle_ed := (BC.SubtypeM.endDeadLifetimes (D := D) (Δ := Δ.toBC) (Γ := Γ_bc)
            (Ξ := Γ_bc) (fun _ h => h) (τs[n]'(by omega)) hn_wf.1 hn_wf.2 ∅ .regular).2
          have hcl' := (hle_ed.closed_iff hD).mpr hn_wf.1
          exact BC.Ty.WellFormed.iff_closed_L.mpr
            ⟨hcl', (hle_ed.wellFormedL_iff hD hcl').mpr hn_wf.2⟩
        have hkill_l₂ : BC.Subtype D Δ.toBC (Γ_l₂.killOpt (some β)) ∅
            ((τs.map (BC.Ty.endDeadLifetimes Γ_bc))[n]'(by omega)) τ_p :=
          BC.subtype_leExcept_lifetimes hD hτn_ed_wf.toL hτn_ed_wf.closed hwp.2 hwp.1 hkill_bc
            hle_k hZ_nk
            (fun z hz hm => by
              simp only [List.getElem_map] at hm
              exact hZ_nbc z hz (BC.Ty.allValidLifetimes_iff_lifetimes.mp
                (BC.Ty.allValid_endDeadLifetimes (hW n (by omega)).1 Γ_bc) z hm))
            (fun z hz hm => hZ_nbc z hz (BC.Ty.allValidLifetimes_iff_lifetimes.mp hvp_bc z hm))
            (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)
        let C_β := Hset.image fun γ => (⟨β, γ⟩ : BC.LftConstraint)
        have hC_β_bc : ∀ c ∈ C_β, c.shorter ∈ Γ_bc.live ∧ c.longer ∈ Γ_bc.live := fun c hc => by
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hc
          exact ⟨hβ_bc, hlive hγ⟩
        have hC_β_l₂ : ∀ c ∈ C_β, c.shorter ∈ Γ_l₂.live ∧ c.longer ∈ Γ_l₂.live := fun c hc =>
          ⟨hcons₂.live_sub (hC_β_bc c hc).1, hcons₂.live_sub (hC_β_bc c hc).2⟩
        have hcons_Cβ := conservativeExt_extendConstraints_bc_live hcons₂ hC_β_bc
        have hforg_l₂ : BC.Forgettable D Δ.toBC (Γ_l₂.extendConstraints C_β) ∅ true τ_c :=
          hcons_Cβ.forgettable_forward hD hwc.2 hwc.1 hforg
            (fun z hz hm => by
              rw [BC.LftCtx.extendConstraints_live hC_β_l₂,
                BC.LftCtx.extendConstraints_live hC_β_bc] at hz
              exact (Finset.mem_sdiff.mp hz).2
                (BC.Ty.allValidLifetimes_iff_lifetimes.mp hvc_bc z hm))
            (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)
        -- Step 4: Policy P's pins (`fold_hide_pinsA`), then `reorganization_forget_hide_core`,
        -- then `reorganization_subtype_sim`
        have hh : HideCtx Γ_l₂ γss.flatten :=
          ⟨hlive.trans hcons₂.live_sub, by rw [hfrz₂]; exact hfrzH, hnoIn_H⟩
        have heq : DirectReorg D Δ Γ_l₂ Ω₂ (hideBase Γ_l₂ γss.flatten) Ω₂ :=
          .equiv hh.le_base hh.base_le rfl
        have hend_l₂ : BC.Env.Endable D Δ.toBC Γ_l₂ (Ω₂.toBCWithSymbolicIds σ₂) := by
          rw [hto₂', ← hσ₁]; exact hall_P
        obtain ⟨Ω₃, hr_pins, hinv₃, hto₃, hdvp₃, hhid₃, hanc₃, hfr₃, hout₃⟩ :=
          fold_hide_pinsA hσ₂ hh (hinv₂.equiv hh.le_base hh.base_le) hend_l₂ (· ∈ γss.flatten)
        have hσ₃ : Ω₃.toBCWithSymbolicIds σ₂ = Ω.toBCWithSymbolicIds σ := by
          simp only [Env.toBCWithSymbolicIds, hto₃]; exact hto₂'
        obtain ⟨η, hη⟩ := exists_namespace_permutation hσ₂ Ω₃.symbolicIds
        have hη₃ : Ω₃.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds σ :=
          (Ω₃.toBCWithSymbolicIds_congr_of_symbolicIds hη).trans hσ₃
        have hiso₃_base : Env.UpIsolated Γ_bc Γ_l₂ Ω₃ :=
          hiso₂.of_anchors_hidden hfr₃.upConstraints_eq (fun _ h => hhid₃ ▸ h)
            (fun _ h => (hanc₃ _).mp h)
        have hU_vis₃ : ∀ c ∈ HideCtx.upOut Γ_l₂ γss.flatten, ∀ α,
            BC.LftLe (hideBase Γ_l₂ γss.flatten) (some c.longer) (some α) →
            ∀ x v, (BC.Binder.named x, v) ∈ Ω₃.bindings → α ∉ v.toBC.lifetimes := by
          intro c hc α hle x v hm hα
          obtain ⟨hcm, hcs, hne⟩ := Finset.mem_filter.mp hc
          have hfrz₃ : (hideBase Γ_l₂ γss.flatten).frozen = Γ_bc.frozen :=
            hh.base_frozen.trans hfrz₂
          have hα_bc : α ∈ Γ_bc.live :=
            named_toBC_lifetimes_in_bc hfrz₃
              (hto₃.symm ▸ env_validLifetimes_of_withSymbols hvalid_bc₂) hinv₃ x v hm α hα
          exact (hU_iso c hcm hcs hne).2 α hα_bc (hh.base_le.2.2 c.longer α hle)
        obtain ⟨Ω_f, hr_f, hinv_f, hsub_f, hhid_f, hanc_f, hup_f⟩ :=
          reorganization_forget_hide_core η hh hinv₃ hdvp₃ (by
            rw [hη₃]; exact hη₀_eq ▸ hacc_l₂)
            hlenPi hlenγ hlenτ' hlenυ₁ hlenυ₂ h0' hsteps_l₂ hfolds_l₂ hnd hβ hkill_l₂ hforg_l₂
            (hη₃.symm ▸ hwrite)
            (by
              have hno_H : BC.NoOutliveFrozen Γ_bc Hset :=
                noOutliveFrozen_of_unconstrained hfrzH hH_unconstr
              have hH_filt : Hset.filter (· ∈ Γ_bc.live) = Hset :=
                Finset.filter_true_of_mem fun x hx => hlive hx
              have hcons_k : BC.LftCtx.ConservativeExt (Γ_bc.kill Hset) (Γ_l₂.kill Hset) := by
                have hk := hcons₂.kill hno_H
                rwa [hH_filt] at hk
              exact hcons_k.validLifetimes_env hvalid)
            (hiso₃_base.hupγ hlive) hU_vis₃
        let U := HideCtx.upOut Γ_l₂ γss.flatten
        let C_f := U.image fun c => (⟨β, c.longer⟩ : BC.LftConstraint)
        let Γ_f := (Γ_l₂.kill Hset).extendConstraints C_f
        have hno_H : BC.NoOutliveFrozen Γ_bc Hset :=
          noOutliveFrozen_of_unconstrained hfrzH hH_unconstr
        have hH_filt : Hset.filter (· ∈ Γ_bc.live) = Hset :=
          Finset.filter_true_of_mem fun x hx => hlive hx
        have hcons_k : BC.LftCtx.ConservativeExt (Γ_bc.kill Hset) (Γ_l₂.kill Hset) := by
          have hk := hcons₂.kill hno_H
          rwa [hH_filt] at hk
        have hCf_live : ∀ c ∈ C_f, c.shorter ∈ (Γ_l₂.kill Hset).live ∧
            c.longer ∈ (Γ_l₂.kill Hset).live := by
          intro c hc
          obtain ⟨d, hdU, rfl⟩ := Finset.mem_image.mp hc
          exact ⟨hh.mem_kill_live.mpr ⟨hcons₂.live_sub hβ_bc, fun hm => hβ (List.mem_toFinset.mpr hm)⟩,
            (hh.upOut_valid d hdU).2⟩
        have hCf_iso : ∀ c ∈ C_f, ∀ y ∈ (Γ_bc.kill Hset).live,
            ¬ BC.LftLe (Γ_l₂.kill Hset) (some c.longer) (some y) := by
          intro c hc y hy hle
          obtain ⟨d, hdU, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨hcm, hcs, hne⟩ := Finset.mem_filter.mp hdU
          exact (hU_iso d hcm hcs hne).2 y (Finset.mem_filter.mp hy).1
            (BC.LftLe.killSet_live_inv hle (hh.upOut_valid d hdU).2)
        have hext_f := hcons_k.extendConstraints_isolated hCf_live hCf_iso
        have hcons_f : BC.LftCtx.ConservativeExt (Γ_bc.kill Hset) Γ_f := hext_f.2.2.1
        have hfrz_f : Γ_f.frozen = (Γ_bc.kill Hset).frozen := by
          rw [hext_f.2.1, hh.kill_frozen, hfrz₂, hno_H.killSet_frozen]
        have hiso_f : Env.UpIsolated (Γ_bc.kill Hset) Γ_f Ω_f := by
          have hup₃_base : Env.UpWf (hideBase Γ_l₂ γss.flatten) Ω₃ := by
            simpa only [Env.consAnonList_nil] using hinv₃.upWf
          have hup₃ : Env.UpWf Γ_l₂ Ω₃ := hup₃_base.of_equiv hh.base_le hh.le_base
          have hhw₃ : Env.HiddenWf (hideBase Γ_l₂ γss.flatten) Ω₃ := by
            simpa only [Env.consAnonList_nil] using hinv₃.hiddenWf
          have hX₃ : ∀ x ∈ Ω₃.hidden, x ∉ Γ_l₂.live := fun x hx hl =>
            hhw₃.not_live x hx (hh.base_live.mpr hl)
          have h := hiso₃_base.forgetMutBorrow hcons₂ hup₃ hX₃ hlive hfrzH hH_unconstr
            (hcons₂.live_sub hβ_bc) hβ hnoIn_H (fun c hc hcs hne => (hU_iso c hc hcs hne).2)
            (fun x => by rw [hhid_f]; simp [List.mem_toFinset])
            (fun q hq => (hanc_f q hq).imp_right fun ⟨h1, h2⟩ => ⟨h1, List.mem_toFinset.mpr h2⟩)
          exact h.of_anchors_hidden hup_f (fun _ hx => hx) (fun _ hp => hp)
        have hall_sub_bc : BC.Env.ValidLifetimes (Γ_bc.kill Hset)
            (Ω_r'.substSymbolicIds η.symm) := by
          intro x τ hq
          obtain ⟨q', hq', he⟩ := List.mem_map.mp hq
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact (allValidLifetimes_substSymbolicIds η.symm _ q'.2).mpr (hvalid q'.1 q'.2 hq')
        obtain ⟨Ω₄, hr₄, hinv₄, hto₄, hiso₄_fn⟩ := reorganization_subtype_sim hinv_f hsub_f
          (hcons_f.validLifetimes_env hall_sub_bc) hD (hiso_f.hup_r' hall_sub_bc)
        exact ⟨Γ_f, Ω₄, hr_c.trans (hr_p.trans ((Reorg.single heq).trans
            (hr_pins.trans (hr_f.trans hr₄)))),
          hinv₄, hcons_f, hfrz_f, hiso₄_fn (Γ_bc.kill Hset) hiso_f, hvalid, η, η.injective,
          (congrArg (BC.Env.substSymbolicIds η) hto₄).trans (env_substSymbolicIds_perm_symm ..)⟩
  | freshSymbolic hfresh hplace hwrite hΓ =>
      rcases hΓ.symm with rfl
      have hplace_l := (hcons.placeProj_env_forward hplace
        (env_lifetimes_avoid_diff_of_valid hvalid_bc) (fun _ hc => by cases hc)).1
      obtain ⟨Ω', hr, hi, hup, hhid, hanc, σ', hσ', hto'⟩ :=
        freshSymbolic_simWithSymbolicIds_up hinv hinjective hplace_l hfresh hwrite
      have hvalid' : BC.Env.ValidLifetimes Γ_bc Ω_r' :=
        bcEnvWrite_allValid hwrite hvalid_bc (BC.Ty.ValidLifetimes_symbolic.mpr trivial)
      exact ⟨Γ_l, Ω', hr, hi, hcons, hfrz, hiso.of_anchors_hidden hup hhid hanc, hvalid',
        σ', hσ', hto'⟩
  | addIfThenElseTrue hflag hplace hcompat hlive hwf hwrite hΓ =>
      rcases hΓ.symm with rfl
      have hflag_l := (hcons.placeProj_env_forward hflag
        (env_lifetimes_avoid_diff_of_valid hvalid_bc) (fun _ hc => by cases hc)).1
      have hplace_l := (hcons.placeProj_env_forward hplace
        (env_lifetimes_avoid_diff_of_valid hvalid_bc) (fun _ hc => by cases hc)).1
      have hτUp : ∀ c ∈ Ω.upConstraints, ∀ β, BC.LftLe Γ_l (some c.longer) (some β) →
          β ∉ _ := fun c hc β hle hβ =>
        hiso.target_isolated c hc β (BC.Ty.allValidLifetimes_iff_lifetimes.mp hlive β hβ) hle
      obtain ⟨Ω', hr, hi, hup, hhid, hanc, σ', hσ', hto'⟩ :=
        addIfThenElse_simWithSymbolicIds_up hinjective true hinv hflag_l hplace_l hcompat
          (hcons.validLifetimes_ty hlive) hwf hτUp hwrite
      have hvalid' : BC.Env.ValidLifetimes Γ_bc Ω_r' :=
        bcEnvWrite_allValid hwrite hvalid_bc (BC.Ty.ValidLifetimes_ifThenElse.mpr
          ⟨bcEnvRead_validLifetimes (Call.envAccess_read hplace) hvalid_bc, hlive⟩)
      exact ⟨Γ_l, Ω', hr, hi, hcons, hfrz, hiso.of_anchors_hidden hup hhid hanc, hvalid',
        σ', hσ', hto'⟩
  | addIfThenElseFalse hflag hplace hcompat hlive hwf hwrite hΓ =>
      rcases hΓ.symm with rfl
      have hflag_l := (hcons.placeProj_env_forward hflag
        (env_lifetimes_avoid_diff_of_valid hvalid_bc) (fun _ hc => by cases hc)).1
      have hplace_l := (hcons.placeProj_env_forward hplace
        (env_lifetimes_avoid_diff_of_valid hvalid_bc) (fun _ hc => by cases hc)).1
      have hτUp : ∀ c ∈ Ω.upConstraints, ∀ β, BC.LftLe Γ_l (some c.longer) (some β) →
          β ∉ _ := fun c hc β hle hβ =>
        hiso.target_isolated c hc β (BC.Ty.allValidLifetimes_iff_lifetimes.mp hlive β hβ) hle
      obtain ⟨Ω', hr, hi, hup, hhid, hanc, σ', hσ', hto'⟩ :=
        addIfThenElse_simWithSymbolicIds_up hinjective false hinv hflag_l hplace_l hcompat
          (hcons.validLifetimes_ty hlive) hwf hτUp hwrite
      have hvalid' : BC.Env.ValidLifetimes Γ_bc Ω_r' :=
        bcEnvWrite_allValid hwrite hvalid_bc (BC.Ty.ValidLifetimes_ifThenElse.mpr
          ⟨hlive, bcEnvRead_validLifetimes (Call.envAccess_read hplace) hvalid_bc⟩)
      exact ⟨Γ_l, Ω', hr, hi, hcons, hfrz, hiso.of_anchors_hidden hup hhid hanc, hvalid',
        σ', hσ', hto'⟩
  | subtype hΓ hsub hall =>
      rcases hΓ.symm with rfl
      have hsub_l := bcEnvSubtype_forward hD hcons (fun q hq =>
        ⟨bindings_toBCWithSymbolicIds_wellFormed hw_l σ q hq,
         bindings_toBCWithSymbolicIds_closed hw_l σ q hq⟩) hsub hvalid_bc hall
      obtain ⟨Ω', hr, hi, hiso_fn, σ', hσ', hto'⟩ :=
        reorganization_subtype_simWithSymbolicIds hinjective hinv hsub_l
          (hcons.validLifetimes_env hall) hD (hiso.hup_r' hall)
      exact ⟨Γ_l, Ω', hr, hi, hcons, hfrz, hiso_fn Γ_bc hiso, hall, σ', hσ', hto'⟩
  | equiv hle hge hΩ =>
      subst hΩ
      have hfrz' : Γ_l.frozen = Γ'_bc.frozen :=
        hfrz.trans (Finset.Subset.antisymm hle.2.1 hge.2.1)
      have hvalid' : BC.Env.ValidLifetimes Γ'_bc (Ω.toBCWithSymbolicIds σ) :=
        fun x τ hm => BC.Ty.ValidLifetimes.monoLive (fun a ha => hle.1 a ha) (hvalid_bc x τ hm)
      have hle_refl : Γ_l.Le Γ_l := ⟨fun _ h => h, fun _ h => h, fun _ _ h => h⟩
      exact ⟨Γ_l, Ω, .refl, hinv, hcons.equiv hle hge, hfrz',
        hiso.equiv hge hle_refl hle_refl, hvalid', σ, hinjective, rfl⟩
  | @freshLifetime α hfresh hΓ hΩ =>
      subst hΓ hΩ
      have hα_nbc : α ∉ Γ_bc.live := hfresh.1
      obtain ⟨Γ_l₁, Ω₁, hr₁, hinv₁, hbc₁, hcons₁, hfrz₁, hiso₁, hα_nL, hα_nH⟩ :=
        reorganization_renameElimAway_sim {α} (fun x hx => by
          rw [Finset.mem_singleton.mp hx]; exact hα_nbc) hcons hfrz hiso hvalid_toBC hinv
      have hα_nlive : α ∉ Γ_l₁.live := fun hl =>
        hα_nL α (Finset.mem_singleton_self α) (BC.LftCtx.live_sub_lifetimes Γ_l₁ α hl)
      have hfresh_l : Γ_l₁.fresh α := BC.LftCtx.fresh_iff.mpr hα_nlive
      have hup₁ : ∀ c ∈ Ω₁.upConstraints, c.longer ≠ α := fun c hc he =>
        hα_nlive (he ▸ hiso₁.target_live c hc)
      have hinv₂ := Env.SimInvariant.addLive hfresh_l (hα_nH α (Finset.mem_singleton_self α))
        hup₁ hinv₁
      have hvalid' : BC.Env.ValidLifetimes (Γ_bc.addLive α) (Ω.toBCWithSymbolicIds σ) :=
        fun x τ hm => BC.Ty.ValidLifetimes.monoLive
          (fun a ha => Finset.mem_insert_of_mem ha) (hvalid_bc x τ hm)
      exact ⟨Γ_l₁.addLive α, Ω₁,
        hr₁.trans (Reorg.single (DirectReorg.freshLifetime hfresh_l rfl rfl)),
        hinv₂, hcons₁.addLive hα_nlive, hfrz₁, hiso₁.addLive hα_nlive, hvalid',
        σ, hinjective, congrArg (BC.Env.substSymbolicIds σ) hbc₁⟩
  | @addConstraint α β hα hβ hΓ hΩ =>
      subst hΓ hΩ
      have hα_l : BC.LftLive Γ_l α := hcons.live_sub hα
      have hβ_l : BC.LftLive Γ_l β := hcons.live_sub hβ
      exact ⟨Γ_l.addConstraint ⟨α, β⟩ hα_l hβ_l, Ω,
        Reorg.single (DirectReorg.addConstraint hα_l hβ_l rfl rfl),
        hinv.addConstraint hα_l hβ_l (.inl (hiso.hup_add hα)),
        hcons.addConstraint hα hβ, hfrz,
        hiso.addConstraint hcons hα hβ, hvalid_bc, σ, hinjective, rfl⟩
  | @collapseLifetimes τ α β hτ heq hfrz_α hfix hΓ hΩ =>
      subst hΓ hΩ
      by_cases hα_live : α ∈ Γ_bc.live
      · have hβ_live : β ∈ Γ_bc.live := heq.1.live hα_live
        have heq_l : BC.LftEq Γ_l (some α) (some β) :=
          ⟨hcons.lftLe_of_live hα_live heq.1, hcons.lftLe_of_live hβ_live heq.2⟩
        have hfrz_l : α ∉ Γ_l.frozen := by rwa [hfrz]
        have hfixes_l : ∀ γ ∈ Γ_l.frozen, τ γ = γ :=
          fun γ hγ => hfix γ fun h' => hfrz_l (h' ▸ hγ)
        obtain ⟨Ω₁, hr₁, hinv₁, hbc₁, hX, hiso₁_fn⟩ :=
          reorganization_renameHiddenAway_sim {α, β} hinv
        have hiso₁ : Env.UpIsolated Γ_bc Γ_l Ω₁ :=
          hiso₁_fn Γ_bc (fun a ha => BC.LftCtx.live_sub_lifetimes Γ_l a
            (hcons.live_sub ((BC.LftCtx.mem_lifetimes_iff_live Γ_bc).mp ha))) hiso
        have hαH : α ∉ Ω₁.hidden := hX α (by simp)
        have hβH : β ∉ Ω₁.hidden := hX β (by simp)
        have hH := collapse_fixesHidden (Ω := Ω₁) hτ hfix hαH hβH
        have hinv₂ := hinv₁.substLifetimes_of_collapse τ hτ heq_l hfix hfixes_l hαH hβH
          Env.exposedSubstBack_m258B
          (hp3f := fun _ => Env.SimInvariant.outerSubstLoans_m98I τ (.of_collapse hτ heq_l hfix) hinv₁
            fun η hη y he => hH.2 η hη y (he.trans (hH.1 η hη)))
          (hplf := fun _ => Env.SimInvariant.outerSubstPromise_m98I τ (.of_collapse hτ heq_l hfix) hinv₁
            fun η hη y he => hH.2 η hη y (he.trans (hH.1 η hη)))
          (hnff := fun _ => Env.SimInvariant.outerNFSynSubst_m354A τ (.of_collapse hτ heq_l hfix) hinv₁)
          (hmbf := fun _ => Env.SimInvariant.outerMbSynSubst_m367B τ (.of_collapse hτ heq_l hfix) hinv₁)
        have hfrz' : (Γ_l.substLifetimes τ).frozen = (Γ_bc.substLifetimes τ).frozen := by
          change Γ_l.frozen.image τ = Γ_bc.frozen.image τ
          rw [hfrz]
        exact ⟨Γ_l.substLifetimes τ, Ω₁.substLifetimes τ,
          hr₁.trans (Reorg.single (DirectReorg.collapseLifetimes hτ heq_l hfrz_l hfix hαH hβH rfl rfl)),
          hinv₂, hcons.collapseLifetimes hα_live hβ_live heq hfrz_α hτ hfix, hfrz',
          hiso₁.collapseLifetimes hcons hα_live hβ_live heq hτ hfix hαH hβH,
          env_validLifetimes_substLifetimes τ hvalid_bc,
          σ, hinjective, by
            rw [Env.toBCWithSymbolicIds, Env.toBC_substLifetimes, hbc₁,
              env_symbolicIds_lifetimes_commute]; rfl⟩
      · -- `α` is dead in `Γ_bc`: `Γ_bc` is fixed, and `Ω_r'` differs only in layout annotations
        have hΓ_bc_eq : Γ_bc.substLifetimes τ = Γ_bc :=
          lftCtx_substLifetimes_eq_self τ fun a ha =>
            hfix a fun h' => hα_live (h' ▸ (BC.LftCtx.mem_lifetimes_iff_live Γ_bc).mp ha)
        have hvalid' : BC.Env.ValidLifetimes (Γ_bc.substLifetimes τ)
            (BC.Env.substLifetimes τ (Ω.toBCWithSymbolicIds σ)) :=
          env_validLifetimes_substLifetimes τ hvalid_bc
        have hsub_l : BC.Env.Subtype D Δ.toBC Γ_l (Ω.toBCWithSymbolicIds σ)
            (BC.Env.substLifetimes τ (Ω.toBCWithSymbolicIds σ)) := by
          rw [BC.Env.Subtype.iff_forall₂]
          unfold BC.Env.substLifetimes
          refine List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun p hp => ⟨rfl, ?_⟩)
          have hwf := bindings_toBCWithSymbolicIds_wellFormed hw_l σ p hp
          have hcl := bindings_toBCWithSymbolicIds_closed hw_l σ p hp
          have hle := BC.Ty.layoutEquivalent_mapOptLifetimes hD (k := Option.map τ) rfl p.2 hwf hcl
            (fun x hx => by
              have hx_bc : x ∈ Γ_bc.live :=
                BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalid_bc p.1 p.2 hp) x hx
              simp [hfix x (fun h' => hα_live (h' ▸ hx_bc))])
          rw [← BC.Ty.substLifetimes_eq_mapOpt] at hle
          exact (hle.subtypeRecCS hD .regular Δ.toBC Γ_l ∅ hcl
            (BC.Ty.ClosedIn.substLifetimes τ _ hcl) hwf
            (BC.Ty.WellFormedL.substLifetimes τ hwf)).1
        obtain ⟨Ω', hr, hi, hiso_fn, σ', hσ', hto'⟩ :=
          reorganization_subtype_simWithSymbolicIds hinjective hinv hsub_l
            (hcons.validLifetimes_env (hΓ_bc_eq ▸ hvalid')) hD (hiso.hup_r' (hΓ_bc_eq ▸ hvalid'))
        exact ⟨Γ_l, Ω', hr, hi, hΓ_bc_eq.symm ▸ hcons, hΓ_bc_eq.symm ▸ hfrz,
          hΓ_bc_eq.symm ▸ hiso_fn Γ_bc hiso, hvalid', σ', hσ', hto'⟩
  | @substLifetimes τ hinjLft hfixes hΓ hΩ =>
      subst hΓ hΩ
      have hfixes_l : ∀ α ∈ Γ_l.frozen, τ α = α := fun α hα => hfixes α (hfrz ▸ hα)
      have hinv' : Env.SimInvariant D Δ (Γ_l.substLifetimes τ) [] (Ω.substLifetimes τ) :=
        hinv.substLifetimes_of_injective τ hinjLft hfixes_l Env.exposedSubstBack_m258B
          (hp3f := fun _ => Env.SimInvariant.outerSubstLoans_m98I τ (.of_injective hinjLft) hinv
            (.of_injective hinjLft _))
          (hplf := fun _ => Env.SimInvariant.outerSubstPromise_m98I τ (.of_injective hinjLft) hinv
            (.of_injective hinjLft _))
          (hnff := fun _ => Env.SimInvariant.outerNFSynSubst_m354A τ (.of_injective hinjLft) hinv)
          (hmbf := fun _ => Env.SimInvariant.outerMbSynSubst_m367B τ (.of_injective hinjLft) hinv)
      have hfrz' : (Γ_l.substLifetimes τ).frozen = (Γ_bc.substLifetimes τ).frozen := by
        change Γ_l.frozen.image τ = Γ_bc.frozen.image τ
        rw [hfrz]
      exact ⟨Γ_l.substLifetimes τ, Ω.substLifetimes τ,
        Reorg.single (DirectReorg.substLifetimes hinjLft hfixes_l rfl rfl), hinv',
        hcons.substLifetimes_inj hinjLft, hfrz', hiso.substLifetimes_inj hinjLft,
        env_validLifetimes_substLifetimes τ hvalid_bc, σ, hinjective,
        (congrArg (BC.Env.substSymbolicIds σ) (Env.toBC_substLifetimes τ Ω)).trans
          (env_symbolicIds_lifetimes_commute _ _ _)⟩
  | @endLifetimes Alpha hgroup hall hend hΓ =>
      subst hΓ
      let Α' := Alpha.filter (· ∈ Γ_bc.live)
      have hgroup_l : BC.NoOutliveFrozen Γ_l Α' := hcons.noOutliveFrozen hgroup
      have hcons' : BC.LftCtx.ConservativeExt (Γ_bc.kill Alpha) (Γ_l.kill Α') :=
        hcons.kill hgroup
      have hfrz' : (Γ_l.kill Α').frozen = (Γ_bc.kill Alpha).frozen := by
        rw [hgroup_l.killSet_frozen, hgroup.killSet_frozen, hfrz]
      have hiso_pre : Env.UpIsolated (Γ_bc.kill Alpha) (Γ_l.kill Α') Ω := hiso.kill Alpha
      have hnot_diff : ∀ z ∈ (Γ_l.kill Α').live \ (Γ_bc.kill Alpha).live,
          z ∉ (Ω.toBCWithSymbolicIds σ).lifetimes := by
        intro z hz hm
        obtain ⟨⟨x, τ⟩, hmem, hzτ⟩ := BC.Env.mem_lifetimes_iff.mp hm
        have hz_bc : z ∈ Γ_bc.live :=
          BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalid_bc x τ hmem) z hzτ
        obtain ⟨hz_l, hz_nk⟩ := Finset.mem_sdiff.mp hz
        have hex : ∃ a ∈ Alpha, BC.LftLe Γ_bc (some z) (some a) := by
          by_contra hno
          exact hz_nk (Finset.mem_filter.mpr ⟨hz_bc, hno⟩)
        obtain ⟨a, ha, hle_bc⟩ := hex
        have ha_bc : a ∈ Γ_bc.live := hle_bc.live hz_bc
        exact (Finset.mem_filter.mp hz_l).2 ⟨a, Finset.mem_filter.mpr ⟨ha, ha_bc⟩,
          hcons.lftLe_of_live hz_bc hle_bc⟩
      have hall_l : BC.Env.Endable D Δ.toBC (Γ_l.kill Α') (Ω.toBCWithSymbolicIds σ) :=
        hcons'.endable_env_forward hD
          (fun q hq =>
            ⟨bindings_toBCWithSymbolicIds_wellFormed hw_l σ q hq,
             bindings_toBCWithSymbolicIds_closed hw_l σ q hq⟩)
          hall hnot_diff
      have hend_l : BC.Env.EndLifetimes D (Γ_l.kill Α') (Ω.toBCWithSymbolicIds σ) Ω_r' :=
        hcons'.endLifetimes_env_forward hD
          (fun q hq => (bindings_toBCWithSymbolicIds_wellFormed hw_l σ q hq).toLayout
            (bindings_toBCWithSymbolicIds_closed hw_l σ q hq))
          hend hnot_diff
      obtain ⟨Ω', hr, hi, hup, hhid, hanc, σ', hσ', hto'⟩ :=
        reorganization_endLifetimes_simWithSymbolicIds hinjective hinv hgroup_l
          hiso_pre.hup_live hall_l hend_l hD
      have hvalid' : BC.Env.ValidLifetimes (Γ_bc.kill Alpha) Ω_r' := by
        intro x τ hm
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
        obtain ⟨hlen, hrel⟩ := List.forall₂_iff_get.mp hend
        have hrel_i := hrel i (hlen ▸ hi) hi
        simp only [List.get_eq_getElem, hget] at hrel_i
        exact hrel_i.2.allValid_right
      exact ⟨Γ_l.endLifetimes Α', Ω', hr, hi, hcons', hfrz',
        hiso_pre.of_anchors_hidden hup (fun _ h => (hhid _).mp h) hanc,
        hvalid', σ', hσ', hto'⟩

/-- Closure threads the selected namespace and decoupled runtime context from each actual
    reorganization step into the next. -/
private theorem reorganization_with_symbolicIds {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_bc Γ'_bc Γ_l : BC.LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId} {Ω_r' : BC.Env}
    (hD : D.WellFormed) (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ_l [] Ω)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hfrz : Γ_l.frozen = Γ_bc.frozen)
    (hiso : Env.UpIsolated Γ_bc Γ_l Ω)
    (hvalid_bc : BC.Env.ValidLifetimes Γ_bc (Ω.toBCWithSymbolicIds ν))
    (hbc : BC.Reorg D Δ.toBC Γ_bc (Ω.toBCWithSymbolicIds ν) Γ'_bc Ω_r') :
    ∃ Γ'_l Ω' ν', Reorg D Δ Γ_l Ω Γ'_l Ω' ∧ Env.SimInvariant D Δ Γ'_l [] Ω' ∧
      BC.LftCtx.ConservativeExt Γ'_bc Γ'_l ∧ Γ'_l.frozen = Γ'_bc.frozen ∧
      Env.UpIsolated Γ'_bc Γ'_l Ω' ∧ BC.Env.ValidLifetimes Γ'_bc Ω_r' ∧
      Function.Injective ν' ∧ Ω'.toBCWithSymbolicIds ν' = Ω_r' := by
  have key : ∀ {a b : BC.LftCtx × BC.Env},
      Relation.ReflTransGen
        (fun a b : BC.LftCtx × BC.Env => BC.DirectReorg D Δ.toBC a.1 a.2 b.1 b.2) a b →
      ∀ {Γ_l : BC.LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId}, Function.Injective ν →
        Env.SimInvariant D Δ Γ_l [] Ω →
        BC.LftCtx.ConservativeExt a.1 Γ_l → Γ_l.frozen = a.1.frozen →
        Env.UpIsolated a.1 Γ_l Ω → BC.Env.ValidLifetimes a.1 a.2 →
        Ω.toBCWithSymbolicIds ν = a.2 →
        ∃ Γ'_l Ω' ν', Reorg D Δ Γ_l Ω Γ'_l Ω' ∧ Env.SimInvariant D Δ Γ'_l [] Ω' ∧
          BC.LftCtx.ConservativeExt b.1 Γ'_l ∧ Γ'_l.frozen = b.1.frozen ∧
          Env.UpIsolated b.1 Γ'_l Ω' ∧ BC.Env.ValidLifetimes b.1 b.2 ∧
          Function.Injective ν' ∧ Ω'.toBCWithSymbolicIds ν' = b.2 := by
    intro a b hr
    induction hr using Relation.ReflTransGen.trans_induction_on with
    | refl a =>
        intro Γ_l Ω ν hi hs hc hf his hv he
        exact ⟨Γ_l, Ω, ν, Reorg.refl, hs, hc, hf, his, hv, hi, he⟩
    | single hr =>
        intro Γ_l Ω ν hi hs hc hf his hv he
        rw [← he] at hr hv
        obtain ⟨Γ'_l, Ω', hr', hs', hc', hf', his', hv', ν', hi', he'⟩ :=
          reorganization_step_sim hi hs hc hf his hv hr hD
        exact ⟨Γ'_l, Ω', ν', hr', hs', hc', hf', his', hv', hi', he'⟩
    | trans h₀ h₁ ih₀ ih₁ =>
        intro Γ_l Ω ν hi hs hc hf his hv he
        obtain ⟨Γ₁_l, Ω₁, ν₁, hr₁, hs₁, hc₁, hf₁, his₁, hv₁, hi₁, he₁⟩ :=
          ih₀ hi hs hc hf his hv he
        obtain ⟨Γ₂_l, Ω₂, ν₂, hr₂, hs₂, hc₂, hf₂, his₂, hv₂, hi₂, he₂⟩ :=
          ih₁ hi₁ hs₁ hc₁ hf₁ his₁ hv₁ he₁
        exact ⟨Γ₂_l, Ω₂, ν₂, Reorg.trans hr₁ hr₂, hs₂, hc₂, hf₂, his₂, hv₂, hi₂, he₂⟩
  exact key hbc.toRTG hinj hinv hcons hfrz hiso hvalid_bc rfl

/-- Reorganization closure with arbitrary injective input and output namespaces. -/
alias reorganization_steps_simWithSymbolicIds := reorganization_with_symbolicIds

/-- Raw input erasure specializes the namespace closure at the identity;
the output retains the injective namespace selected by the actual steps. -/
theorem reorganization_steps_sim {Δ : TyVarCtx} {Γ_bc Γ'_bc Γ_l : BC.LftCtx}
    {Ω : Env} {Ω_r Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ_l [] Ω)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hfrz : Γ_l.frozen = Γ_bc.frozen)
    (hiso : Env.UpIsolated Γ_bc Γ_l Ω)
    (hvalid_bc : BC.Env.ValidLifetimes Γ_bc Ω_r)
    (hto : Ω.toBC = Ω_r)
    (hbc : BC.Reorg D Δ.toBC Γ_bc Ω_r Γ'_bc Ω_r')
    (hD : D.WellFormed) :
    ∃ Γ'_l Ω',
      Reorg D Δ Γ_l Ω Γ'_l Ω' ∧
      Env.SimInvariant D Δ Γ'_l [] Ω' ∧
      BC.LftCtx.ConservativeExt Γ'_bc Γ'_l ∧
      Γ'_l.frozen = Γ'_bc.frozen ∧
      Env.UpIsolated Γ'_bc Γ'_l Ω' ∧
      BC.Env.ValidLifetimes Γ'_bc Ω_r' ∧
      (∃ ν : SymbolicId → SymbolicId, Function.Injective ν ∧
        Ω'.toBCWithSymbolicIds ν = Ω_r') := by
  have hbcId : BC.Reorg D Δ.toBC Γ_bc (Ω.toBCWithSymbolicIds id) Γ'_bc Ω_r' := by
    simpa only [Env.toBCWithSymbolicIds_id, hto] using hbc
  have hvalidId : BC.Env.ValidLifetimes Γ_bc (Ω.toBCWithSymbolicIds id) := by
    simpa only [Env.toBCWithSymbolicIds_id, hto] using hvalid_bc
  obtain ⟨Γ'_l, Ω', ν, hr, hi, hc, hf, his, hv, hn, he⟩ :=
    reorganization_steps_simWithSymbolicIds hD Function.injective_id hinv hcons hfrz hiso
      hvalidId hbcId
  exact ⟨Γ'_l, Ω', hr, hi, hc, hf, his, hv, ν, hn, he⟩

end BorrowCheck.LLBCA

end
