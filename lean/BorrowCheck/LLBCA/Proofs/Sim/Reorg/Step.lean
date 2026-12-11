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
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

@[expose] public section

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
        Ω₁.HiddenDeadPinned Γ (Env.PinnablePins Ω₁) ∧ ¬ Ω₁.LowerableLive := by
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
          have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
          rw [(EnvWrite.hctx_eq (Γ := Γ) (.base hl hw rfl) (.base hl hm)
            (by simp [Value.folds]))]
          exact hlive) hew₂ hloc₁
      have hlt₁ : (Ω.update π.pos out).mbWeight < Ω.mbWeight :=
        Env.mbWeight_update_lt hget hm hw (by simp [Value.mbWeight])
      have hlt₂ : ((Ω.update π.pos out).update π.pos out₂).mbWeight <
          (Ω.update π.pos out).mbWeight :=
        Env.mbWeight_update_lt hget₁ hm₁ hw₂ (by simp [Value.mbWeight])
      obtain ⟨Ω₃, hr₃, hinv₃, hto₃, hp₃, hl₃⟩ := ih _ (by omega) _ rfl hinv₂
      exact ⟨Ω₃, hr₁.trans (hr₂.trans hr₃), hinv₃, by rw [hto₃, hto₂, hto₁], hp₃, hl₃⟩
    · exact ⟨Ω, .refl, hinv, rfl, hdone, hlow⟩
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
    (hD : D.WellFormed) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  obtain ⟨Ω₁, hr₁, hinv₁, hto₁, hpin₁, hlow₁⟩ := pin_hidden_dead_aux _ Ω rfl hinv
  obtain ⟨Ω', -, hsubtype, hinv', hto⟩ :=
    Env.exists_retargeted_subtype_pinned hinv₁ hpin₁ (low := Ω₁.LowerableLiveAt)
      (fun ρ hρ => hlow₁ ⟨ρ, hρ⟩) (hto₁ ▸ hsub) hall hD
  exact ⟨Ω', hr₁.trans (.single (DirectReorg.subtype rfl hsubtype
    hinv'.core.wellFormedAndLive.allLive
    (Env.VariantsValid.of_hidden hinv'.core.wellFormedAndLive.allLive hinv'.hiddenWf.2.2.1))),
    hinv', hto⟩

/-- **Reorg-Subtype is simulated** (`Env.exists_retargeted_sim`). -/
theorem reorganization_subtype_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hsub : BC.Env.Subtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hall : BC.Env.ValidLifetimes Γ Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω_r' :=
  Env.exists_retargeted_sim hinv hsub hall hD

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
      ∀ x ∈ X, x ∉ Ω'.hidden := by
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
  obtain ⟨Ω₂, hret, hsubtype, hinv₂, hto⟩ :=
    Env.exists_retargeted_subtype hinv₁ hsub (bindings_toBC_allValid hw hhw) hD
  have hhw₁ : Env.HiddenWf Γ (Ω.substLifetimes ρ) := by
    simpa [Env.consAnonList] using hinv₁.hiddenWf
  have hsubH := (hret.hiddenWf_selfref hhw₁).1
  refine ⟨Ω₂, (Reorg.single (DirectReorg.substLifetimes ρ.injective hfrozen hΓ rfl)).trans
    (Reorg.single (DirectReorg.subtype rfl hsubtype hinv₂.core.wellFormedAndLive.allLive
      (Env.VariantsValid.of_hidden hinv₂.core.wellFormedAndLive.allLive
        hinv₂.hiddenWf.2.2.1))),
    hinv₂, hto, ?_⟩
  intro x hx hxH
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
  obtain ⟨Ω₁, hr₁, hinv₁, hbc₁, hX⟩ := reorganization_renameHiddenAway_sim {α, β} hinv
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
    (hall : BC.Env.ValidLifetimes Γ Ω_r') (hD : D.WellFormed) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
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
  obtain ⟨Ω', hr, hi, he⟩ := reorganization_subtype_sim hinv hsub₀ hall₀ hD
  exact ⟨Ω', hr, hi, η, η.injective,
    (congrArg (BC.Env.substSymbolicIds η) he).trans (env_substSymbolicIds_perm_symm ..)⟩

/-- The regular End with symbols. Since round 27 it routes through the Call-path End lemma
    `Call.reorganization_endLifetimes_frameTransport` (no longer through `kitTODO`). -/
theorem reorganization_endLifetimes_simWithSymbolicIds {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r' : BC.Env} {σ : SymbolicId → SymbolicId}
    (hinjective : Function.Injective σ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hall : BC.Env.Endable D Δ.toBC (Γ.kill Alpha) (Ω.toBCWithSymbolicIds σ))
    (hend : BC.Env.EndLifetimes D (Γ.kill Alpha) (Ω.toBCWithSymbolicIds σ) Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω', Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' ∧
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
  obtain ⟨Ω', hr, hi, he, -, -, -⟩ :=
    Call.reorganization_endLifetimes_frameTransport (Γ₀ := Γ) (Φ := fun _ => Γ.frozen)
      subset_rfl hinv hgroup hall₀ hend₀ hvars
  exact ⟨Ω', hr, hi, η, η.injective,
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
  obtain ⟨τ, hlookup, hforget⟩ :=
    hinv.core.wellFormedAndLive.tyVarsWf.forget hconstraint
  exact ⟨τ, hlookup, hforget.mono hfrozenCtx⟩

/-- `Reorg-Equiv`. The environment is untouched, so the LLBCα witness is `Ω`
    itself and `Ω.toBC = Ω_r'` holds by reflexivity; the whole content of the
    case is `Env.SimInvariant.equiv`. -/
private theorem reorganization_equiv_sim {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hle : BC.LftCtx.Le Γ Γ') (hge : BC.LftCtx.Le Γ' Γ) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
      Ω'.toBC = Ω.toBC :=
  ⟨Ω, Reorg.single (DirectReorg.equiv hle hge rfl),
    Env.SimInvariant.equiv hle hge hinv, rfl⟩

private theorem reorganization_freshLifetime_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {α : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hfresh : Γ.fresh α) :
    ∃ Ω',
      Reorg D Δ Γ Ω (Γ.addLive α) Ω' ∧
      Env.SimInvariant D Δ (Γ.addLive α) [] Ω' ∧
      Ω'.toBC = Ω.toBC := by
  obtain ⟨Ω₁, hr₁, hinv₁, hbc₁, hX⟩ := reorganization_renameHiddenAway_sim {α} hinv
  exact ⟨Ω₁, hr₁.trans (Reorg.single (DirectReorg.freshLifetime hfresh rfl rfl)),
    Env.SimInvariant.addLive hfresh (hX α (Finset.mem_singleton_self α)) hinv₁, hbc₁⟩

/-- Adding a constraint between live lifetimes preserves the simulation
    invariant: it only adds orderings and never kills a lifetime. -/
theorem Env.SimInvariant.addConstraint {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hα : BC.LftLive Γ α) (hβ : BC.LftLive Γ β) :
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

private theorem reorganization_addConstraint_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hα : BC.LftLive Γ α) (hβ : BC.LftLive Γ β) :
    ∃ Ω',
      Reorg D Δ Γ Ω (Γ.addConstraint ⟨α, β⟩) Ω' ∧
      Env.SimInvariant D Δ (Γ.addConstraint ⟨α, β⟩) [] Ω' ∧
      Ω'.toBC = Ω.toBC :=
  ⟨Ω, Reorg.single (DirectReorg.addConstraint hα hβ rfl rfl), hinv.addConstraint hα hβ, rfl⟩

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

/-- **The BC subtyping that ends a reveal.** After the normalization `ρ` (which fixes the
    lifetimes of `Γ`) and the plain unfold, the LLBCα view is a BC subtype of BC's Reorg-Unfold
    result in `Γ ∪ {γ⃗, ∅}`: elsewhere the two differ only in layout annotations renamed by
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
    BC.Env.Subtype D Δ.toBC (Γ.extend γs []) (Ω₁.toBCWithSymbolicIds η) Ω_r' := by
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
      -- move the field typing to `Γ ∪ {γ⃗, ∅}`
      have h₂ : BC.Subtype D Δ.toBC (Γ.extend γs []) ∅ υs[k].toBC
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
        exact BC.Subtype.hctx_reflect_extend hD hhw₀.1 hhw₀.not_live hγh
          (fun c hc hcγ => by
            obtain ⟨ηs, hf, hη⟩ := Env.mem_anchors.mp (Env.mem_hctxAnchors.mp hc).1
            have hfγ : (γs, (none : Option Lifetime)) ∈ Ω₀.folds :=
              Env.mem_folds_of_mem_bindings hmem ((hrdroot).folds_subset _ (by simp [Value.folds]))
            have := Env.fold_unique hhw₀.1 hf hfγ hη hcγ
            simp at this)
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

/-- **The simulation of a reveal** (Reorg-Unfold, Eval-Match-Adt) of the folded value read at a
    BC place reached with `mut`, at its constructor `n`, under BC's fresh names `γ⃗`:
    Reorg-SubstLifetimes renames the hidden lifetimes to `γ⃗` (`reveal_normalize`), policy P
    prepares the fields (`reveal_fit_prepare`, ending in `Env.SimInvariantFit`), the constructor
    application with the same fields is written at the same path (`unfold_plain_sim_fit` restores
    `sim_inv`, in `Γ ∪ {γ⃗, ∅}`), and the LLBCα
    view is a BC subtype of BC's result (`unfold_bcEnvSubtype`), whose lifetimes are valid. -/
theorem reveal_sim {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {η : Equiv.Perm SymbolicId}
    {p : BC.Place} {i_r i_l n : Nat} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {υs : List Value}
    {ηs γs : List Lifetime} {φ : Bool} {Ω_r' : BC.Env} (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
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
      Reorg D Δ Γ Ω Γ Ω₀ ∧ Env.SimInvariantFit D Δ Γ Ω₀ ⟨i_l, BC.PathElems.toLLBCA Pi⟩ γs ∧
      Place Γ Ω₀ p .mut (.adt T n false (some (αs, θ₁)) τs₁ υs₀ γs none φ₀)
        ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      Ω₀.MutablePath ⟨i_l, BC.PathElems.toLLBCA Pi⟩
        (.adt T n false (some (αs, θ₁)) τs₁ υs₀ γs none φ₀) ∧
      Ω₀.UnfoldedPath ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      EnvWrite Ω₀ ⟨i_l, BC.PathElems.toLLBCA Pi⟩ (.adt T n true none τs₁ υs₀ [] none false) Ω₁ ∧
      Env.SimInvariant D Δ (Γ.extend γs []) [] Ω₁ ∧
      BC.Env.Subtype D Δ.toBC (Γ.extend γs []) (Ω₁.toBCWithSymbolicIds η) Ω_r' ∧
      BC.Env.ValidLifetimes (Γ.extend γs []) Ω_r' ∧
      (∀ Γ₀ : BC.LftCtx, (∀ a ∈ Γ₀.frozen, a ∈ Γ.lifetimes) →
        (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ b ∈ Ω₁.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) := by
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
  /- round m306B (DRF-R, `reports/bc3-wI-m299.md`): DEAD-RIGHT-F at the reveal — a maximal run
     of guarded outer DEAD-RIGHT-F steps, keeping `sim_inv`, the view, the hidden lifetimes, the
     anchor pairs and the current frame (so the place); round m310B: the run also takes the
     RELAXED steps whose crossed hard initial lifetimes are frozen (`Env.revealDrfU_maxRun_m310B`
     at the family `fun _ => Γ.frozen`; no caller-frame carry is concluded here) -/
  have hcurn := Env.lt_curFrame_length_of_findVarPos
    (hpl₁.findVarPos_of_closed hinvn.closedCycles)
  obtain ⟨Ωd, hrund, -⟩ := Env.revealDrfU_maxRun_m310B (Φ := fun _ => Γ.frozen) hinvn
  obtain ⟨hrdf, hinvd, htod, hhidd, hancd, hcurd, hfrd, -, -, -⟩ :=
    Env.RevealDrfCarryF_m310B.ofRun hinvn hrund
  have hctxd : Env.hctx Γ Ωd = Env.hctx Γ (Ω.substLifetimes ρ) :=
    Env.hctx_congr (fun a => by rw [hhidd]) hancd
  have hpld := hpl₁.congrCur_m306B hinvn.closedCycles hcurd hctxd
  have hmd := hm₁.congrCur_m306B hcurd hcurn
  have hud := hu₁.congrCur_m306B hcurd hcurn
  -- policy P
  obtain ⟨Ω₀, υs₀, φ₀, hr₀, hinv₀, hview₀, hpl₀, hm₀, hu₀, hH₁, hH₂, hout₀, -, hanc₀, hvars₀, hk₀,
      hdo₀, hdoK₀, hdoV₀, hdoH₀, -⟩ :=
    reveal_fit_prepare_kitO hinvd hpld hmd hud hbot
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
  have hsub := unfold_bcEnvSubtype hD hinv hinv₀.core (hview₀.trans htod) hρΓ hacc hT hn hwrite
    hτ₁ hpl₀ hm₀ hu₀ hγh hH₁ hw₁
  refine ⟨Ω₀, _, _, _, υs₀, φ₀, hr₁.trans (hrdf.trans hr₀), hinv₀, hpl₀, hm₀, hu₀, hw₁,
    unfold_plain_sim_fit hinv₀ hpl₀ hm₀ hu₀ hbot hw₁ hH₁ hH₂ hk₀ hdo₀ hdoK₀ hdoV₀ hdoH₀
      /- round m252B: `outer_unexposed` after the reveal, from `sim_inv` at the normalized state
         (round m306B: after its DEAD-RIGHT-F run) -/
      (hinvd.unfoldMembers_m252B hpld hout₀ hanc₀ (place_envRead hpl₀)
        (Env.lt_curFrame_length_of_findVarPos (hpl₀.findVarPos_of_closed hinv₀.core.closedCycles))
        hw₁)
      /- round m354A: `outer_nf_syn` at the fit state, from the normalized state's (policy P keeps
         the frames below and the anchor pairs; anchor-pair targets are hidden) -/
      (hinvd.outerNFSyn_nil_m354A.of_outFramesHid_m354A (congrArg Env.bindings hout₀) subset_rfl
        fun _ _ h hη => Env.chain_of_hidden (fun p hp => (hanc₀ p).mpr hp)
          (fun y z hyz _ => Env.mem_hidden_of_mem_anchors ((hanc₀ (y, z)).mpr hyz)) h hη)
      /- round m367B: `outer_mb_syn` likewise (`frz` kept with the anchor pairs) -/
      (hinvd.outerMbSyn_nil_m367B.of_outFramesHid_m367B (congrArg Env.bindings hout₀) subset_rfl
        (Env.frz_mono_of_anchors subset_rfl fun p hp => (hanc₀ p).mpr hp)
        fun _ _ h hη => Env.chain_of_hidden (fun p hp => (hanc₀ p).mpr hp)
          (fun y z hyz _ => Env.mem_hidden_of_mem_anchors ((hanc₀ (y, z)).mpr hyz)) h hη)
      /- round m418B: `rb_hidden_eq` at the fit state (stored in the fit) -/
      hinv₀.rbHiddenEq, hsub, hall,
    ?_⟩
  intro Γ₀ hΓ₀ hv
  exact Env.varsFrozen_unfoldWrite (place_envRead hpl₀) hw₁
    (BC.PathElems.var_not_mem_toLLBCA Pi)
    (hvars₀ Γ₀ (hfrd.1 Γ₀
      (Env.varsFrozen_substLifetimes_perm ρ (fun a ha => hρΓ a (hΓ₀ a ha)) hv)))

/-- One BC reorganization step, simulated in LLBCα. -/
theorem reorganization_step_sim {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω : Env}
    {Ω_r' : BC.Env} {σ : SymbolicId → SymbolicId}
    (hinjective : Function.Injective σ)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbc : BC.DirectReorg D Δ.toBC Γ (Ω.toBCWithSymbolicIds σ) Γ' Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧
      (∃ σ' : SymbolicId → SymbolicId, Function.Injective σ' ∧
        Ω'.toBCWithSymbolicIds σ' = Ω_r') := by
  cases hbc with
  | @fold p π τ τ' γs hacc hfold hlive hfrz hcons hend hwrite hΓ hvalid =>
      by_cases hγ : γs = []
      · /- A fold hiding no lifetime is Subtype-Cons-Adt at a place reached with `mut`, i.e. a
           BC Reorg-Subtype step. -/
        subst hγ
        rw [hΓ, List.toFinset_nil, killSet_emptyset_eq] at hvalid ⊢
        have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
        have hw : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
        obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω.symbolicIds
        have hinput : Ω.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds σ :=
          Ω.toBCWithSymbolicIds_congr_of_symbolicIds hη
        have haccη := hacc
        rw [← hinput] at haccη
        exact reorganization_subtype_simWithSymbolicIds hinjective hinv
          (bcEnvSubtype_of_access_write hacc hwrite
            (bcFold_nil_subtype hfold (access_toBCWithSymbolicIds_wellFormed η hw haccη).arityOk))
          hvalid hD
      · have hh : HideCtx Γ γs := ⟨hlive, hfrz, hcons⟩
        subst hΓ
        obtain ⟨Ω', hr, hi, hs⟩ := reorganization_fold_hide_sim hinjective hh
          (hinv.equiv hh.le_base hh.base_le) hacc hfold (hend hγ) hwrite hvalid
        have heq : DirectReorg D Δ Γ Ω (hideBase Γ γs) Ω := .equiv hh.le_base hh.base_le rfl
        exact ⟨Ω', (Reorg.single heq).trans hr, hi, hs⟩
  | @unfold p π T αs τs T_d γs hacc hT hone hfresh hΓ hwrite =>
      by_cases hex : T_d.ctorExists 0 = []
      · /- Unfolding a structure without existential lifetimes reveals nothing: it is
           Subtype-Adt-Struct at a place reached with `mut`, i.e. a BC Reorg-Subtype step. -/
        have hγ : γs = [] :=
          List.eq_nil_of_length_eq_zero (by rw [hfresh.1, hex, List.length_nil])
        subst hγ
        rw [hΓ, BC.LftCtx.extend_nil_nil]
        have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
        have hw : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
        have hhw : Env.HiddenWf Γ Ω := hcons ▸ hinv.hiddenWf
        obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω.symbolicIds
        have hinput : Ω.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds σ :=
          Ω.toBCWithSymbolicIds_congr_of_symbolicIds hη
        have haccη := hacc
        rw [← hinput] at haccη
        have hwfa := access_toBCWithSymbolicIds_wellFormed η hw haccη
        simp only [BC.Ty.WellFormedL] at hwfa
        obtain ⟨⟨T_d', hT', hlenα, hlenτw⟩, -⟩ := hwfa
        obtain rfl := hT.unique hT'
        have hva := BC.Ty.ValidLifetimes_adt.mp (access_toBCWithSymbolicIds_valid η hw hhw haccη)
        have hroot : BC.Env.ValidLifetimes Γ (Ω.toBCWithSymbolicIds σ) := by
          intro x τ hq
          obtain ⟨r, hr, he⟩ := List.mem_map.mp hq
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact (allValidLifetimes_substSymbolicIds σ Γ r.2).mpr (bindings_toBC_allValid hw hhw r.1 r.2 hr)
        have hnew : (BC.Ty.cons T 0 τs
            (T_d.fieldTypesExists 0 αs τs (([] : List BC.Lifetime).map some))).ValidLifetimes Γ :=
          BC.Ty.ValidLifetimes_cons.mpr fun υ hυ =>
            BC.TypeDecl.fieldTypesExists_allLive
              (fun α hα => BC.LftValidV_ofOpt.mp (hva.1 _ (List.mem_map_of_mem hα))) hva.2 0
              (by simp) hυ
        exact reorganization_subtype_simWithSymbolicIds hinjective hinv
          (bcEnvSubtype_of_access_write hacc hwrite
            (bcUnfold_nil_subtype hT hone hex (by simpa using hlenα.symm) hlenτw.symm))
          (bcEnvWrite_allValid hwrite hroot hnew) hD
      · /- A reveal (`reveal_sim`), followed by Reorg-Subtype to BC's field types. -/
        subst hΓ
        obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω.symbolicIds
        have hinput : Ω.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds σ :=
          Ω.toBCWithSymbolicIds_congr_of_symbolicIds hη
        rw [← hinput] at hacc hwrite
        obtain ⟨i_r, Pi⟩ := π
        obtain ⟨i_l, c, θ₀, υs, ηs, φ, hc, hpl, hm, hu, hbot, hnd, hlenη⟩ :=
          unfold_transfer η hinv hacc hT
        obtain rfl : c = 0 := by omega
        obtain ⟨Ω₀, Ω₁, θ₁, τs₁, υs₀, φ₀, hr₀, -, hpl₀, -, -, hw₁, hinv₁, hsub, hall, -⟩ :=
          reveal_sim hD hinv hacc hT hc hpl hm hu hbot hnd (hlenη ▸ hfresh) hwrite
        have hγΓ : ∀ γ ∈ γs, γ ∉ Γ.lifetimes := by
          intro γ hγ hΓm
          have hm' : γ ∈ γs.toFinset ∩ Γ.lifetimes :=
            Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hΓm⟩
          rw [hfresh.2.2] at hm'
          exact Finset.notMem_empty γ hm'
        have hun := unfold_step (Δ := Δ) hpl₀ hT hone hfresh.2.1 hγΓ hw₁
        obtain ⟨Ω₂, hr₂, hi₂, hs₂⟩ :=
          reorganization_subtype_simWithSymbolicIds η.injective hinv₁ hsub hall hD
        exact ⟨Ω₂, (hr₀.tail hun).trans hr₂, hi₂, hs₂⟩
  | @forgetMutBorrow p π β τ_p τ_c n Pis γss τs υs υs' H hacc hlenPi hlenγ hlenτ hlenυ hlenυ'
      h0 hH hsteps hnd hlive hfrz hβ hcons hdisj hend hkill hforg hwrite hΓ hvalid =>
      by_cases hHe : H = ∅
      · /- Forgetting a borrow hiding no lifetime: its folds hide nothing, so they are
           Subtype-Cons-Adt along borrow-free paths, and the forget is Subtype-Bot at a place
           reached with `mut`, i.e. a BC Reorg-Subtype step. -/
        subst hHe
        rw [hΓ, killSet_emptyset_eq] at hvalid ⊢
        have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
        have hw : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
        obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω.symbolicIds
        have hinput : Ω.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds σ :=
          Ω.toBCWithSymbolicIds_congr_of_symbolicIds hη
        have haccη := hacc
        rw [← hinput] at haccη
        have hτc : τ_c.ArityOk D := by
          have h := (access_toBCWithSymbolicIds_wellFormed η hw haccη).arityOk
          simp only [BC.Ty.ArityOk] at h
          exact h.2
        exact reorganization_subtype_simWithSymbolicIds hinjective hinv
          (bcForget_nil_envSubtype hacc hlenPi hlenγ hlenτ hlenυ hlenυ' h0 hH hsteps hkill hforg
            hwrite hD hτc) hvalid hD
      · /- BC's folds may pick header lifetimes or type arguments that are not live (Fold has no
           validity premise on them, Lft-Dead-Le). The kill-step sequence with every lifetime dead
           in `Γ` replaced by `∅` (`forget_steps_endDead`) is one of the same rule, starts at the
           same `τ_c` (valid), ends at a subtype of BC's last type, and has valid headers. -/
        obtain ⟨η₀, hη₀⟩ := exists_namespace_permutation hinjective Ω.symbolicIds
        have hinput₀ : Ω.toBCWithSymbolicIds η₀ = Ω.toBCWithSymbolicIds σ :=
          Ω.toBCWithSymbolicIds_congr_of_symbolicIds hη₀
        have hacc₀ := hacc
        rw [← hinput₀] at hacc₀
        have hwf₀ : Env.WellFormedAndLive D Δ Γ Ω := by
          simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
        have hhw₀ : Env.HiddenWf Γ Ω := by
          simpa [Env.consAnonList] using hinv.hiddenWf
        have hwa : (BC.Ty.mutBorrow (some β) τ_p τ_c).WellFormedV D Δ.toBC :=
          ⟨access_toBCWithSymbolicIds_closed η₀ hwf₀ hacc₀,
            access_toBCWithSymbolicIds_wellFormed η₀ hwf₀ hacc₀⟩
        obtain ⟨-, -, hwc, -⟩ := BC.Ty.WellFormedV.mutBorrow_iff.mp hwa
        have hvc := (BC.Ty.ValidLifetimes_mutBorrow.mp
          (access_toBCWithSymbolicIds_valid η₀ hwf₀ hhw₀ hacc₀)).2.2
        have hdead : ∀ a, BC.LftDead Γ a → BC.LftDead (Γ.killOpt (some β)) a :=
          fun a ha => ha.kill_mono (some β)
        obtain ⟨hW, hυC, hsteps'⟩ := forget_steps_endDead (Γ := Γ) hD hdead hlenPi hlenγ
          hlenτ hlenυ hlenυ' hsteps (by rw [h0]; exact hwc)
        have hlenτ' : (τs.map (BC.Ty.endDeadLifetimes Γ)).length = n + 1 := by simp [hlenτ]
        have hlenυ₁ : (υs.map (BC.Ty.endDeadLifetimes Γ)).length = n := by simp [hlenυ]
        have hlenυ₂ : (υs'.map (BC.Ty.endDeadLifetimes Γ)).length = n := by simp [hlenυ']
        have h0' : (τs.map (BC.Ty.endDeadLifetimes Γ))[0]'(by omega) = τ_c := by
          simp only [List.getElem_map, h0]
          exact endDead_self_of_valid hvc
        have hfolds : ∀ k (hk : k < (υs'.map (BC.Ty.endDeadLifetimes Γ)).length),
            (υs'.map (BC.Ty.endDeadLifetimes Γ))[k].ValidLifetimes Γ := by
          intro k hk
          simp only [List.getElem_map]
          exact BC.Ty.allValid_endDeadLifetimes (hυC k (by omega)) Γ
        have hkill' : BC.Subtype D Δ.toBC (Γ.killOpt (some β)) ∅
            ((τs.map (BC.Ty.endDeadLifetimes Γ))[n]'(by omega)) τ_p := by
          simp only [List.getElem_map]
          have hn := hW n (by omega)
          exact .trans (BC.SubtypeM.endDeadLifetimes hdead _ hn.1 hn.2 ∅ .regular).2 hkill
        -- the hidden lifetimes satisfy the side conditions of a hide: move to the base context
        -- and apply the pins of policy P, as for Reorg-Fold
        have hh : HideCtx Γ γss.flatten :=
          ⟨by rw [← hH]; exact hlive, by rw [← hH]; exact hfrz, by rw [← hH]; exact hcons⟩
        obtain ⟨Ω₁, hr₁, hinv₁, hto₁, hdvp₁⟩ :=
          fold_hide_pins hinjective hh (hinv.equiv hh.le_base hh.base_le) (hend hHe)
        have heq : DirectReorg D Δ Γ Ω (hideBase Γ γss.flatten) Ω :=
          .equiv hh.le_base hh.base_le rfl
        -- LLBCα Reorg-Forget-MutableBorrow (`reorganization_forget_hide_core`), then a BC
        -- Reorg-Subtype of the new bottom's annotation to BC's namespace
        have hσ₁ : Ω₁.toBCWithSymbolicIds σ = Ω.toBCWithSymbolicIds σ := by
          simp only [Env.toBCWithSymbolicIds, hto₁]
        obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω₁.symbolicIds
        have hη₁ : Ω₁.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds σ :=
          (Ω₁.toBCWithSymbolicIds_congr_of_symbolicIds hη).trans hσ₁
        rw [← hη₁] at hacc hwrite hend
        subst hH hΓ
        obtain ⟨Ω₂, hr₂, hinv₂, hsub₂⟩ := reorganization_forget_hide_core η hh hinv₁ hdvp₁ hacc
          hlenPi hlenγ hlenτ' hlenυ₁ hlenυ₂ h0' hsteps' hfolds hnd hβ hkill' hforg hwrite hvalid
        have hall₂ : BC.Env.ValidLifetimes (Γ.kill γss.flatten.toFinset)
            (Ω_r'.substSymbolicIds η.symm) := by
          intro x τ hq
          obtain ⟨q', hq', he⟩ := List.mem_map.mp hq
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact (allValidLifetimes_substSymbolicIds η.symm _ q'.2).mpr (hvalid q'.1 q'.2 hq')
        obtain ⟨Ω₃, hr₃, hinv₃, hto₃⟩ := reorganization_subtype_sim hinv₂ hsub₂ hall₂ hD
        exact ⟨Ω₃, (Reorg.single heq).trans (hr₁.trans (hr₂.trans hr₃)), hinv₃, η, η.injective,
          (congrArg (BC.Env.substSymbolicIds η) hto₃).trans (env_substSymbolicIds_perm_symm ..)⟩
  | freshSymbolic hfresh hplace hwrite hΓ =>
      subst hΓ
      exact freshSymbolic_simWithSymbolicIds hinv hinjective hplace hfresh hwrite
  | addIfThenElseTrue hflag hplace hcompat hlive hwf hwrite hΓ =>
      subst hΓ
      exact addIfThenElse_simWithSymbolicIds hinjective true hinv
        hflag hplace hcompat hlive hwf hwrite
  | addIfThenElseFalse hflag hplace hcompat hlive hwf hwrite hΓ =>
      subst hΓ
      exact addIfThenElse_simWithSymbolicIds hinjective false hinv
        hflag hplace hcompat hlive hwf hwrite
  | subtype hΓ hsub hall =>
      subst hΓ
      exact reorganization_subtype_simWithSymbolicIds hinjective hinv hsub hall hD
  | equiv hle hge hΩ =>
      subst hΩ
      obtain ⟨Ω', hr, hi, he⟩ := reorganization_equiv_sim hinv hle hge
      exact ⟨Ω', hr, hi, σ, hinjective, congrArg (BC.Env.substSymbolicIds σ) he⟩
  | freshLifetime hfresh hΓ hΩ =>
      subst hΓ
      subst hΩ
      obtain ⟨Ω', hr, hi, he⟩ := reorganization_freshLifetime_sim hinv hfresh
      exact ⟨Ω', hr, hi, σ, hinjective, congrArg (BC.Env.substSymbolicIds σ) he⟩
  | addConstraint hα hβ hΓ hΩ =>
      subst hΓ
      subst hΩ
      obtain ⟨Ω', hr, hi, he⟩ := reorganization_addConstraint_sim hinv hα hβ
      exact ⟨Ω', hr, hi, σ, hinjective, congrArg (BC.Env.substSymbolicIds σ) he⟩
  | collapseLifetimes hσ heq hfrz hfix hΓ hΩ =>
      subst hΓ
      subst hΩ
      obtain ⟨Ω', hr, hi, he⟩ := reorganization_collapseLifetimes_sim
        hσ heq hfrz hfix hinv
      exact ⟨Ω', hr, hi, σ, hinjective,
        (congrArg (BC.Env.substSymbolicIds σ) he).trans (env_symbolicIds_lifetimes_commute _ _ _)⟩
  | substLifetimes hinjLft hfixes hΓ hΩ =>
      subst hΓ
      subst hΩ
      obtain ⟨Ω', hr, hi, he⟩ := reorganization_substLifetimes_sim _ hinjLft hfixes hinv
      exact ⟨Ω', hr, hi, σ, hinjective,
        (congrArg (BC.Env.substSymbolicIds σ) he).trans (env_symbolicIds_lifetimes_commute _ _ _)⟩
  | endLifetimes hgroup hall hend hΓ =>
      subst hΓ
      exact reorganization_endLifetimes_simWithSymbolicIds hinjective hinv hgroup hall hend hD

/-- Closure threads the selected namespace from each actual reorganization
step into the next; it does not require an identity output image. -/
private theorem reorganization_with_symbolicIds {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId} {Ω_r' : BC.Env}
    (hD : D.WellFormed) (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbc : BC.Reorg D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) Γ' Ω_r') :
    ∃ Ω' ν', Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
      Function.Injective ν' ∧ Ω'.toBCWithSymbolicIds ν' = Ω_r' := by
  have key : ∀ {a b : BC.LftCtx × BC.Env},
      Relation.ReflTransGen
        (fun a b : BC.LftCtx × BC.Env => BC.DirectReorg D Δ.toBC a.1 a.2 b.1 b.2) a b →
      ∀ {Ω : Env} {ν : SymbolicId → SymbolicId}, Function.Injective ν →
        Env.SimInvariant D Δ a.1 [] Ω → Ω.toBCWithSymbolicIds ν = a.2 →
        ∃ Ω' ν', Reorg D Δ a.1 Ω b.1 Ω' ∧ Env.SimInvariant D Δ b.1 [] Ω' ∧
          Function.Injective ν' ∧ Ω'.toBCWithSymbolicIds ν' = b.2 := by
    intro a b hr
    induction hr using Relation.ReflTransGen.trans_induction_on with
    | refl a =>
        intro Ω ν hi hs he
        exact ⟨Ω, ν, Reorg.refl, hs, hi, he⟩
    | single hr =>
        intro Ω ν hi hs he
        rw [← he] at hr
        obtain ⟨Ω', hr', hs', ν', hi', he'⟩ := reorganization_step_sim hi hs hr hD
        exact ⟨Ω', ν', hr', hs', hi', he'⟩
    | trans h₀ h₁ ih₀ ih₁ =>
        intro Ω ν hi hs he
        obtain ⟨Ω₁, ν₁, hr₁, hs₁, hi₁, he₁⟩ := ih₀ hi hs he
        obtain ⟨Ω₂, ν₂, hr₂, hs₂, hi₂, he₂⟩ := ih₁ hi₁ hs₁ he₁
        exact ⟨Ω₂, ν₂, Reorg.trans hr₁ hr₂, hs₂, hi₂, he₂⟩
  exact key hbc.toRTG hinj hinv rfl

/-- Reorganization closure with arbitrary injective input and output namespaces. -/
alias reorganization_steps_simWithSymbolicIds := reorganization_with_symbolicIds

/-- Raw input erasure specializes the namespace closure at the identity;
the output retains the injective namespace selected by the actual steps. -/
theorem reorganization_steps_sim {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω : Env} {Ω_r Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hto : Ω.toBC = Ω_r)
    (hbc : BC.Reorg D Δ.toBC Γ Ω_r Γ' Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω',
      Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧
      (∃ ν : SymbolicId → SymbolicId, Function.Injective ν ∧
        Ω'.toBCWithSymbolicIds ν = Ω_r') := by
  have hbcId : BC.Reorg D Δ.toBC Γ (Ω.toBCWithSymbolicIds id) Γ' Ω_r' := by
    simpa only [Env.toBCWithSymbolicIds_id, hto] using hbc
  obtain ⟨Ω', ν, hr, hi, hn, he⟩ :=
    reorganization_steps_simWithSymbolicIds hD Function.injective_id hinv hbcId
  exact ⟨Ω', hr, hi, ν, hn, he⟩

end BorrowCheck.LLBCA

end
