module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.SimInvariantRes
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.KillStepsOuter
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWalkEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.R3Forall2
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDSame
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndLandShape
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DrCrossGoodHeader

/-!
# `sim_inv` across a Reorg-Subtype at one binding

The common `sim_inv` step of NORM and WRAP (`reports/bc3-hcs-design-v17.md` §3.0): a retargeting
that rewrites one named binding, in any frame, keeping its BC view, the hidden lifetimes and the
unreserved loans, keeps `sim_inv`.

R10.4 split: each step lemma first produces `Env.RetargetFacts` from the FKS-free part of the source
(`Env.SimInvariantCore`); `Env.RetargetFacts.simInvariantCore` (core part, no FKS) and
`Env.RetargetFacts.simInvariantKept` (full FKS) then conclude. In an outer frame the latter needs
the outer-class kill-steps of the rewritten binding: the pass steps give their write path, the
borrows off it are kept (`Env.update_keptFrom_pass`), and the positions it crosses are the residue
`Env.RetargetFacts.passCrossed_TODO` (`reports/bc3-w1-r3.md` tasks 2′, 2″).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The data of a one-binding retarget** that `sim_inv` and its FKS-free part
    (`Env.SimInvariantCore`) need across it (`reports/bc3-hcs-design-v17.md` R10.4): the retargeted
    bindings, the kept hidden lifetimes, `hidden_wf`, the outer bindings' lifetimes,
    `outer_revealed_covered`, and the kept unreserved loans. WRAP and NORM produce it from the
    FKS-free part of the source alone (`Env.RetargetFacts.wrapAtDepthF_outer`,
    `Env.RetargetFacts.normStepAtDepthF`). Proof-side. -/
structure Env.RetargetFacts (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop where
  bindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings
  hidden : Ω'.hidden = Ω.hidden
  hiddenWf : Env.HiddenWf Γ Ω'
  out : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.outFrames.bindings →
    ∃ v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings ∧
      v'.toBC.lifetimes ∪ v'.initLfts ⊆ v.toBC.lifetimes ∪ v.initLfts
  curLen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length
  orc : Env.OuterRevealedCovered D Δ Γ Ω'
  res : BindingsResKept Ω.bindings Ω'.bindings
  one : ∃ i : Nat, ∀ j : Nat, j ≠ i → Ω'.bindings[j]? = Ω.bindings[j]?
  /-- The target is a one-binding update of the source (so it has the source's frame structure). -/
  upd : ∃ (k : Nat) (v : Value), Ω' = Ω.update k v

/-- **The FKS-free part of `sim_inv` across a retarget** (R10.4, core part): it needs only the
    FKS-free part of the source. -/
theorem Env.RetargetFacts.simInvariantCore {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.RetargetFacts D Δ Γ Ω Ω') (hinv : Env.SimInvariantCore D Δ Γ Ω) :
    Env.SimInvariantCore D Δ Γ Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden := fun a ha => h.hidden ▸ ha
  obtain ⟨-, hval, -⟩ := RetargetedBindings.hiddenWf_selfref hinv.hiddenWf h.bindings
  obtain ⟨hfrozen, houter⟩ := hinv.hiddenPinnedPending.outerPinned.outerFacts
    (by simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen) hinv.hiddenWf hhid
    (fun p hp => by rw [h.bindings.anchors_eq]; exact hp) h.out
  have hdrop : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω := by
    intro b v hm
    exact hinv.core.anonDroppable (by simpa [Env.consAnonList] using hm)
  obtain ⟨hcore, hclosed', hacyc', hhidden''⟩ := h.bindings.coreFacts_of_shrink hD
    hwf.mono_allowDead hdrop hinv.closedCycles hinv.borrowDepAcyclic hval h.hiddenWf hfrozen
  have hwal' : Env.WellFormedAndLive D Δ Γ Ω' := by
    simpa only [Env.consAnonList_nil] using hcore.wellFormedAndLive
  exact ⟨hcore, hclosed', hacyc', hhidden'', Env.HiddenPinnedPending.of_wf hwal' hhidden'' houter,
    h.bindings.pinnedLinks hD hwf.mono_allowDead hinv.pinnedLinks, h.orc,
    h.bindings.anchorsContained hhid (by simpa only [Env.consAnonList_nil] using hinv.hiddenWf.2.2.2)
      hinv.anchorsContained, h.bindings.varFrozen hinv.varFrozen,
    hinv.anchorsAcyclic.of_anchors_eq h.bindings.anchors_eq⟩

/-- **`sim_inv` across a retarget re-deriving one binding `i`, given the outer-class kill-steps
    of `i` and `outer_prot_forms` of the target** (`reports/bc3-hcs-design-v17.md` R24.2): the residual kill-steps are
    `RetargetedBindings.residualKillStepsOnFH` on `S = {i}`, with the G-7 discharge
    `RetargetedBindings.forgetContextKillSteps'`. -/
theorem Env.RetargetFacts.simInvariantOn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.RetargetFacts D Δ Γ Ω Ω') (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {i : Nat} (hrest : ∀ j, j ≠ i → Ω'.bindings[j]? = Ω.bindings[j]?)
    (houtcls : RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω Ω' {i})
    (hdo : Env.OuterProtForms D Δ Γ Ω')
    (hp3f : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.LoansLandedOuter D Γ (Env.consAnonList [] Ω') :=
      fun _ => (h.bindings.simKits_m16 hinv h.curLen).1)
    (hksf : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.SimKitKS D Δ Γ [] Ω' :=
      fun _ => h.bindings.simKitKS_m16 hinv h.curLen)
    (hplf : Env.CoreSimInvariant D Δ Γ [] Ω' →
        Env.PromiseLandedOuter D Γ (Env.consAnonList [] Ω') :=
      fun _ => (h.bindings.simKits_m16 hinv h.curLen).2) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨-, hval, -⟩ := RetargetedBindings.hiddenWf_selfref
    (show Env.HiddenWf Γ Ω from hinv.hiddenWf) h.bindings
  have hrest' : ∀ j ∉ ({i} : Finset Nat), Ω'.bindings[j]? = Ω.bindings[j]? :=
    fun j hj => hrest j fun he => hj (Finset.mem_singleton.mpr he)
  have hresS : ∀ j ∈ ({i} : Finset Nat), ∀ q q', Ω.bindings[j]? = some q →
      Ω'.bindings[j]? = some q' → q.2.ResKept q'.2 :=
    fun _ _ _ _ hq hq' => List.Forall₂.rel_of_getElem? h.res hq hq'
  exact h.bindings.simInvariant_of_sim_resCoreO hD hinv (fun a ha => h.hidden ▸ ha) hval
    h.hiddenWf h.out h.curLen h.orc h.res
    (h.bindings.residualKillStepsOnFH {i} hinv h.curLen hrest' hresS houtcls
      (RetargetedBindings.forgetContextKillSteps' hD h.bindings hinv)) hdo hp3f hksf hplf

/-- `Env.RetargetFacts.simInvariantOn` without the P3D and outer kill-step fields (F6″ D6): no
    bridge. -/
theorem Env.RetargetFacts.simInvariantOnNoP3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.RetargetFacts D Δ Γ Ω Ω') (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω)
    {i : Nat} (hrest : ∀ j, j ≠ i → Ω'.bindings[j]? = Ω.bindings[j]?)
    (houtcls : RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω Ω' {i})
    (hdo : Env.OuterProtForms D Δ Γ Ω') :
    Env.SimInvariantNoP3 D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨-, hval, -⟩ := RetargetedBindings.hiddenWf_selfref
    (show Env.HiddenWf Γ Ω from hinv.hiddenWf) h.bindings
  have hrest' : ∀ j ∉ ({i} : Finset Nat), Ω'.bindings[j]? = Ω.bindings[j]? :=
    fun j hj => hrest j fun he => hj (Finset.mem_singleton.mpr he)
  have hresS : ∀ j ∈ ({i} : Finset Nat), ∀ q q', Ω.bindings[j]? = some q →
      Ω'.bindings[j]? = some q' → q.2.ResKept q'.2 :=
    fun _ _ _ _ hq hq' => List.Forall₂.rel_of_getElem? h.res hq hq'
  exact h.bindings.simInvariant_of_sim_resCoreONoP3 hD hinv (fun a ha => h.hidden ▸ ha) hval
    h.hiddenWf h.out h.curLen h.orc h.res
    (h.bindings.residualKillStepsOnFH {i} hinv h.curLen hrest' hresS houtcls
      (RetargetedBindings.forgetContextKillSteps' hD h.bindings hinv)) hdo


/-- **`Env.KeptFrom` from environment-level facts**: a borrow of the target at `π'` stands for
    the source borrow at `π₀` (same binding) with the same content view, when `π₀` is invisible in
    the source, its folded ancestors hiding a lifetime are ancestors of `π'`, and the live-form
    clause at `π'` is one at `π₀`. -/
theorem Env.KeptFrom.of_env {Ω Ω' : Env} {π' π₀ : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {w : Value} (hpos : π₀.pos = π'.pos)
    (hb : ∃ b v v', Ω.bindings[π'.pos]? = some (b, v) ∧ Ω'.bindings[π'.pos]? = some (b, v'))
    (hr : EnvRead Ω π₀ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hnv : ¬ Ω.VisiblePath π₀)
    (hw : w.toBC = τ_c) (hH : ∀ a, Ω.InsideFoldedHiding π₀ a → Ω'.InsideFoldedHiding π' a)
    (hN : Ω'.InsideFoldedNotHiding π' α₀ → α = none ∨ Ω.InsideFoldedNotHiding π₀ α₀) :
    Env.KeptFrom Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, τ_c⟩ := by
  obtain ⟨b, v, v', hsrc, htgt⟩ := hb
  have hsrc₀ : Ω.bindings[π₀.pos]? = some (b, v) := by rw [hpos]; exact hsrc
  have hrP : Read v π₀.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd =>
        simp only [Env.lookup, hsrc₀, Option.map_some, Option.some.injEq] at hl
        subst hl
        exact hrd
  refine ⟨b, v, v', hsrc, htgt, π₀.projs, w, hrP, ?_, hw, fun a ha => ?_, fun hn => ?_⟩
  · cases b with
    | anon => exact .inl rfl
    | named x => exact .inr fun hv => hnv ⟨x, v, hsrc₀, hv⟩
  · obtain ⟨b', v'', h', ha'⟩ :=
      Env.insideFoldedHiding_iff_along.mp (hH a (Env.insideFoldedHiding_iff_along.mpr
        ⟨b, v, hsrc₀, ha⟩))
    rw [htgt, Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨-, rfl⟩ := h'
    exact ha'
  · rcases hN hn with h | h
    · exact .inl h
    · obtain ⟨x, v₀, h₀, hal⟩ := Env.insideFoldedNotHiding_iff_along.mp h
      rw [hsrc₀, Option.some.injEq, Prod.mk.injEq] at h₀
      obtain ⟨-, rfl⟩ := h₀
      exact .inr hal

/-- **Write-local `Env.KeptFrom`, off the write path** (`reports/bc3-w1-r3.md` task 2′): a borrow
    of the state a write at `π` reaches, at a position not strictly below `π` where the source has
    the same borrow, is kept from it: the write keeps the visibility, the folded ancestors hiding a
    lifetime and the live-form clause of every such position (`EnvWrite.visiblePath_iff`,
    `EnvWrite.insideFoldedHiding_iff`, `EnvWrite.insideFoldedNotHiding_iff`). -/
theorem EnvWrite.keptFrom_off {Ω Ω' : Env} {π q : Path} {nt : Value} (hw : EnvWrite Ω π nt Ω')
    (hq : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S))
    (hb : ∃ b v v', Ω.bindings[q.pos]? = some (b, v) ∧ Ω'.bindings[q.pos]? = some (b, v'))
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hnv : ¬ Ω'.VisiblePath q) :
    Env.KeptFrom Ω Ω' q ⟨ℓ, α₀, α, τ_p_0, τ_p, w.toBC⟩ :=
  Env.KeptFrom.of_env rfl hb hr (fun h => hnv ((hw.visiblePath_iff q hq).mpr h)) rfl
    (fun _ h => (hw.insideFoldedHiding_iff q hq).mpr h)
    (fun h => .inr ((hw.insideFoldedNotHiding_iff q hq).mp h))

/-- **Write-local `Env.KeptFrom`, strictly below the written node**: a borrow below the node
    written at `π` is the source's at the same position when the new node has the old node's
    children along the path (`hread`) and the write transports the folded ancestors hiding a
    lifetime (`hH`) and back-transports the live-form clause (`hN`) there; `hinvis` is the
    invisibility of the source position. Instances: `Value.SameShape` (NORM,
    `EnvWrite.keptFrom_belowSameShape`) and `Value.SameFold` (LOWER,
    `EnvWrite.keptFrom_belowSameFold`, `Reorg/R3LowerPass.lean`). -/
theorem EnvWrite.keptFrom_below {Ω Ω' : Env} {π : Path} {old nt : Value}
    (hr₀ : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω') {e : PathElem} {S : PathElems}
    (hread : ∀ {x : Value}, Read nt (e :: S) x → Read old (e :: S) x)
    (hH : ∀ a, Ω.InsideFoldedHiding (π ++ (e :: S)) a → Ω'.InsideFoldedHiding (π ++ (e :: S)) a)
    (hN : ∀ a, Ω'.InsideFoldedNotHiding (π ++ (e :: S)) a →
      Ω.InsideFoldedNotHiding (π ++ (e :: S)) a)
    (hb : ∃ b v v', Ω.bindings[π.pos]? = some (b, v) ∧ Ω'.bindings[π.pos]? = some (b, v'))
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω' (π ++ (e :: S)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hinvis : ¬ Ω.VisiblePath (π ++ (e :: S))) :
    Env.KeptFrom Ω Ω' (π ++ (e :: S)) ⟨ℓ, α₀, α, τ_p_0, τ_p, w.toBC⟩ := by
  obtain ⟨u, hu, hus⟩ := EnvRead.split hr
  obtain rfl := EnvRead.det hu hw.read_written
  exact Env.KeptFrom.of_env rfl hb (EnvRead.append hr₀ (hread hus)) hinvis rfl hH
    (fun h => .inr (hN α₀ h))

/-- `EnvWrite.keptFrom_below` for a node written with the same shape (NORM's node:
    `Value.SameShape`; `EnvWrite.insideFoldedHiding_below`,
    `EnvWrite.insideFoldedNotHiding_below`). -/
theorem EnvWrite.keptFrom_belowSameShape {Ω Ω' : Env} {π : Path} {old nt : Value}
    (hr₀ : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω') (hs : old.SameShape nt) {e : PathElem}
    {S : PathElems}
    (hb : ∃ b v v', Ω.bindings[π.pos]? = some (b, v) ∧ Ω'.bindings[π.pos]? = some (b, v'))
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω' (π ++ (e :: S)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hinvis : ¬ Ω.VisiblePath (π ++ (e :: S))) :
    Env.KeptFrom Ω Ω' (π ++ (e :: S)) ⟨ℓ, α₀, α, τ_p_0, τ_p, w.toBC⟩ :=
  EnvWrite.keptFrom_below hr₀ hw hs.read.mp
    (fun _ h => (hw.insideFoldedHiding_below hr₀ hs e S).mpr h)
    (fun _ h => hw.insideFoldedNotHiding_below hr₀ hs e S h) hb hr hinvis

/-- **Write-local `Env.KeptFrom`, below a ⊥ inserted over the written node** (WRAP's node): a
    borrow below the new `⊥` is the source's one `⊥` shallower, with its folded ancestors hiding a
    lifetime kept, and inside no folded value not hiding a lifetime
    (`EnvWrite.insertBot_back`). -/
theorem EnvWrite.keptFrom_insertBot {Ω Ω' : Env} {π : Path} {c : Value} {τ_b : BC.Ty}
    (hr₀ : EnvRead Ω π c) (hw : EnvWrite Ω π (.bot (some c) τ_b) Ω') {T' : PathElems}
    (hb : ∃ b v v', Ω.bindings[π.pos]? = some (b, v) ∧ Ω'.bindings[π.pos]? = some (b, v'))
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω (π ++ T') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hinvis : ¬ Ω.VisiblePath (π ++ T')) :
    Env.KeptFrom Ω Ω' (π ++ (PathElem.bot :: T')) ⟨ℓ, α₀, α, τ_p_0, τ_p, w.toBC⟩ :=
  Env.KeptFrom.of_env (π₀ := π ++ T') rfl hb hr hinvis rfl
    (fun _ h => Call.EnvWrite.insideFoldedHiding_insertBot hr₀ hw h)
    (fun h => absurd h (Call.EnvWrite.not_insideFoldedNotHiding_insertBot hw T' α₀))

/-- The first residue row of a one-binding update of the binding `i` at the positions `C`
    (`Env.RetargetFacts.simInvariantKept`'s `hres`, first conjunct): the outer-class kill-steps of
    the residual invisible borrows with a non-hidden initial lifetime (round 57). -/
def Env.PassRows1 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) (i : Nat)
    (C : PathElems → Prop) : Prop :=
  ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w' : Value), π'.pos = i → C π'.projs → Ω'.OutsideCurFrame π' →
    EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → ¬ Ω'.VisiblePath π' →
    α₀ ∉ Ω'.hidden.toFinset →
    Env.RetargetResidual D Δ Γ Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ →
    (α₀ ∉ Γ.frozen → (¬ Ω'.InsideFoldedHidingChain π' α₀) →
      (α = none ∨ Ω'.InsideFoldedNotHiding π' α₀ →
          HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) ∧
        (α ≠ none → HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w' τ_p)) ∧
    (∀ a, α = some a → (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
      HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p)

/-- The second residue row (`hres`, second conjunct): the form of `outer_prot_forms` of the
    residual dead borrows with a hidden, protected, not frozen-reached initial lifetime. -/
def Env.PassRows2 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) (i : Nat)
    (C : PathElems → Prop) : Prop :=
  ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
    π'.pos = i → C π'.projs → Ω'.OutsideCurFrame π' →
    EnvRead Ω' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') → ¬ Ω'.VisiblePath π' →
    ¬ Ω'.InsideFoldedHidingChain π' α₀ → α₀ ∈ Ω'.hidden.toFinset → α₀ ∈ Env.prot Γ Ω' →
    α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω' →
    Env.RetargetResidual D Δ Γ Ω Ω' π' ⟨ℓ, α₀, none, τ_p_0, τ_p, w'.toBC⟩ →
    HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p

/-- Both residue rows at the positions `C`. -/
def Env.PassRowsAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) (i : Nat)
    (C : PathElems → Prop) : Prop :=
  Env.PassRows1 D Δ Γ Ω Ω' i C ∧ Env.PassRows2 D Δ Γ Ω Ω' i C

/-- The residue rows at the union of two sets of positions. -/
theorem Env.PassRowsAt.union {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {i : Nat} {C C₁ C₂ : PathElems → Prop} (hC : ∀ q, C q → C₁ q ∨ C₂ q)
    (h₁ : Env.PassRowsAt D Δ Γ Ω Ω' i C₁) (h₂ : Env.PassRowsAt D Δ Γ Ω Ω' i C₂) :
    Env.PassRowsAt D Δ Γ Ω Ω' i C :=
  ⟨fun π' ℓ α₀ α τ_p_0 τ_p w' hp hc => (hC _ hc).elim (h₁.1 π' ℓ α₀ α τ_p_0 τ_p w' hp)
      (h₂.1 π' ℓ α₀ α τ_p_0 τ_p w' hp),
    fun π' ℓ α₀ τ_p_0 τ_p w' hp hc => (hC _ hc).elim (h₁.2 π' ℓ α₀ τ_p_0 τ_p w' hp)
      (h₂.2 π' ℓ α₀ τ_p_0 τ_p w' hp)⟩

/-- **`loans_landed` across a same-shape write at any binding** (round m12: NORM's view
    rewrite): a subject of the new binding is one of the old binding, whose landing carries over
    (`Value.LandSubjectAt.write_back_same_tuD`); the frame shape is kept. -/
theorem Env.LoansLanded.update_same_m12 {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out x n : Value} {W : PathElems} (h : Env.LoansLanded D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out) (hr : Read root W n)
    (hH₁ : Value.WalkHeadEqTuD n x) (hA₁ : Value.AnchorHeadEqTuD n x)
    (hH₂ : Value.WalkHeadEqTuD x n) (hA₂ : Value.AnchorHeadEqTuD x n)
    (hL : ∀ α₀, x.HardLoanAt [] α₀ → n.HardLoanAt [] α₀)
    (hS : ∀ α₀, x.SoftNode α₀ → n.SoftNode α₀)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLanded D Γ (Ω.update i out) := by
  have hC : Env.ChainSubTuD Ω (Ω.update i out) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i out
  intro j x' r P α₀ hb hl hc
  have hc₀ : α₀ ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ α₀ ∉ Γ.frozen) := by
    rcases hc with hc | ⟨hj, hf⟩
    · exact .inl ((hH α₀).mp hc)
    · exact .inr ⟨hcur ▸ hj, hf⟩
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    obtain ⟨hl₀, hlift⟩ := Value.LandSubjectAt.write_back_same_tuD (E := Ω.update j out) hw hr
      hH₁ hA₁ hH₂ hA₂ (hL α₀) (hS α₀) hl
    exact hlift ((h j x' root P α₀ hget hl₀ hc₀).of_chain_kst (hC α₀))
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hl hc₀).of_chain_kst (hC α₀)


/-- **The stored-clause twin of `Env.LoansLanded.update_same_m12`** (round m98I, LL-HS/EC: the same proof for the
    bindings below the current frame). -/
theorem Env.LoansLandedOuter.update_same_m98I {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out x n : Value} {W : PathElems} (h : Env.LoansLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out) (hr : Read root W n)
    (hH₁ : Value.WalkHeadEqTuD n x) (hA₁ : Value.AnchorHeadEqTuD n x)
    (hH₂ : Value.WalkHeadEqTuD x n) (hA₂ : Value.AnchorHeadEqTuD x n)
    (hL : ∀ α₀, x.HardLoanAt [] α₀ → n.HardLoanAt [] α₀)
    (hS : ∀ α₀, x.SoftNode α₀ → n.SoftNode α₀)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Ω.update i out) := by
  have hC : Env.ChainSubTuD Ω (Ω.update i out) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i out
  intro j x' r P α₀ hb hl hle hc
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have hc₀ : α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen := by
    rcases hc with hc | hf
    · exact .inl ((hH α₀).mp hc)
    · exact .inr hf
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    obtain ⟨hl₀, hlift⟩ := Value.LandSubjectAt.write_back_same_tuD (E := Ω.update j out) hw hr
      hH₁ hA₁ hH₂ hA₂ (hL α₀) (hS α₀) hl
    exact hlift ((h j x' root P α₀ hget hl₀ hle₀ hc₀).of_chain_kst (hC α₀))
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hl hle₀ hc₀).of_chain_kst (hC α₀)

/-- **`loans_landed` across the write of a dead end at any binding** (round m10: the DEAD-RIGHT-F
    wrap): a subject of the new binding is landed (off every folded spine below the dead end) or
    is the old binding's subject, whose landing carries over
    (`Value.LandSubjectAt.write_back_deadEnd_tuD`); the frame shape is kept. -/
theorem Env.LoansLanded.update_deadEnd_m10 {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out x : Value} {W : PathElems} (h : Env.LoansLanded D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ α, ¬ x.LoanAt [] α)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors)
    (hxs : ∀ α, ¬ x.SoftNode α := by intro _ h; simp [Value.SoftNode] at h) :
    Env.LoansLanded D Γ (Ω.update i out) := by
  obtain ⟨u, hr⟩ := Write.read_source_tuD hw
  have hC : Env.ChainSubTuD Ω (Ω.update i out) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i out
  intro j x' r P α₀ hb hl hc
  have hc₀ : α₀ ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ α₀ ∉ Γ.frozen) := by
    rcases hc with hc | ⟨hj, hf⟩
    · exact .inl ((hH α₀).mp hc)
    · exact .inr ⟨hcur ▸ hj, hf⟩
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rcases Value.LandSubjectAt.write_back_deadEnd_tuD (E := Ω.update j out) hw hr hxS hxL hxs hl
      with hL | ⟨hl₀, hlift⟩
    · exact hL
    · cases b with
      | anon => exact absurd hb (by simp [hbind, List.getElem?_set_self hlt])
      | named y =>
          exact hlift ((h j y root P α₀ hget hl₀ hc₀).of_chain_kst (hC α₀))
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hl hc₀).of_chain_kst (hC α₀)


/-- **The stored-clause twin of `Env.LoansLanded.update_deadEnd_m10`** (round m98I, LL-HS/EC: the same proof for the
    bindings below the current frame). -/
theorem Env.LoansLandedOuter.update_deadEnd_m98I {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out x : Value} {W : PathElems} (h : Env.LoansLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ α, ¬ x.LoanAt [] α)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors)
    (hxs : ∀ α, ¬ x.SoftNode α := by intro _ h; simp [Value.SoftNode] at h) :
    Env.LoansLandedOuter D Γ (Ω.update i out) := by
  obtain ⟨u, hr⟩ := Write.read_source_tuD hw
  have hC : Env.ChainSubTuD Ω (Ω.update i out) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i out
  intro j x' r P α₀ hb hl hle hc
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have hc₀ : α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen := by
    rcases hc with hc | hf
    · exact .inl ((hH α₀).mp hc)
    · exact .inr hf
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rcases Value.LandSubjectAt.write_back_deadEnd_tuD (E := Ω.update j out) hw hr hxS hxL hxs hl
      with hL | ⟨hl₀, hlift⟩
    · exact hL
    · cases b with
      | anon => exact absurd hb (by simp)
      | named y =>
          exact hlift ((h j y root P α₀ hget hl₀ hle₀ hc₀).of_chain_kst (hC α₀))
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hl hle₀ hc₀).of_chain_kst (hC α₀)

/-- **A landing subject after the write of a node no folded spine leaves** (round m14, the
    WRAP-V-F wrap): at the written position it is the written node's own subject; strictly below
    it, it is landed (off every folded spine); elsewhere it was a subject before, whose landing
    carries over. -/
theorem Value.LandSubjectAt.write_back_top_m14 {D : BC.DeclCtx} {E : Env}
    {root root' x u : Value} {W P : PathElems} {α₀ : Lifetime} (hw : Write root W x root')
    (hr : Read root W u) (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (h : root'.LandSubjectAt P α₀) :
    (P = W ∧ x.LandSubjectAt [] α₀) ∨ root'.LandedAt D E P α₀ ∨
      (root.LandSubjectAt P α₀ ∧ (root.LandedAt D E P α₀ → root'.LandedAt D E P α₀)) := by
  by_cases hWP : W <+: P
  · obtain ⟨T, rfl⟩ := hWP
    cases T with
    | nil =>
        obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD h
        rw [List.append_nil] at hrn ⊢
        obtain rfl := Read.det hrn hw.readback
        exact .inl ⟨rfl, hn⟩
    | cons e Y =>
        exact .inr (.inl (.inl fun hs => hxS e Y
          (((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2)))
  · exact .inr (.inr ⟨Value.LandSubjectAt.write_tuD h (Write.reverse_tuD hw hr) hWP,
      fun hl => hl.write_tuD hw hr hWP⟩)

/-- **`loans_landed` across the write of a node no folded spine leaves** (round m14, the WRAP-V-F
    wrap), at any binding: as `Env.LoansLanded.update_deadEnd_m10`, the written node's own
    subjects being landed by `hxW`. -/
theorem Env.LoansLanded.update_top_m14 {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out x : Value} {W : PathElems} (h : Env.LoansLanded D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxW : ∀ a, x.LandSubjectAt [] a →
      (a ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ i ∧ a ∉ Γ.frozen)) → out.LandedAt D Ω W a)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLanded D Γ (Ω.update i out) := by
  obtain ⟨u, hr⟩ := Write.read_source_tuD hw
  have hC : Env.ChainSubTuD Ω (Ω.update i out) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i out
  intro j x' r P α₀ hb hl hc
  have hc₀ : α₀ ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ α₀ ∉ Γ.frozen) := by
    rcases hc with hc | ⟨hj, hf⟩
    · exact .inl ((hH α₀).mp hc)
    · exact .inr ⟨hcur ▸ hj, hf⟩
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rcases Value.LandSubjectAt.write_back_top_m14 (D := D) (E := Ω.update j out) hw hr hxS hl
      with ⟨rfl, hx⟩ | hL | ⟨hl₀, hlift⟩
    · exact (hxW α₀ hx hc₀).of_chain_kst (hC α₀)
    · exact hL
    · cases b with
      | anon => exact absurd hb (by simp [hbind, List.getElem?_set_self hlt])
      | named y =>
          exact hlift ((h j y root P α₀ hget hl₀ hc₀).of_chain_kst (hC α₀))
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hl hc₀).of_chain_kst (hC α₀)


/-- **The stored-clause twin of `Env.LoansLanded.update_top_m14`** (round m98I, LL-HS/EC: the same proof for the
    bindings below the current frame). -/
theorem Env.LoansLandedOuter.update_top_m98I {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out x : Value} {W : PathElems} (h : Env.LoansLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxW : ∀ a, x.LandSubjectAt [] a → Ω.curFrame.bindings.length ≤ i →
      (a ∈ Ω.hidden ∨ a ∉ Γ.frozen) → out.LandedAt D Ω W a)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Ω.update i out) := by
  obtain ⟨u, hr⟩ := Write.read_source_tuD hw
  have hC : Env.ChainSubTuD Ω (Ω.update i out) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i out
  intro j x' r P α₀ hb hl hle hc
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have hc₀ : α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen := by
    rcases hc with hc | hf
    · exact .inl ((hH α₀).mp hc)
    · exact .inr hf
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rcases Value.LandSubjectAt.write_back_top_m14 (D := D) (E := Ω.update j out) hw hr hxS hl
      with ⟨rfl, hx⟩ | hL | ⟨hl₀, hlift⟩
    · exact (hxW α₀ hx hle₀ hc₀).of_chain_kst (hC α₀)
    · exact hL
    · cases b with
      | anon => exact absurd hb (by simp)
      | named y =>
          exact hlift ((h j y root P α₀ hget hl₀ hle₀ hc₀).of_chain_kst (hC α₀))
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hl hle₀ hc₀).of_chain_kst (hC α₀)

/-- A hiding-chain fold strictly above the written position survives the write (round m14). -/
theorem Value.InsideFoldedHidingChainAlong.write_at_m14 {E : Env} {root root' x : Value}
    {W : PathElems} {α₀ : Lifetime} (h : root.InsideFoldedHidingChainAlong E W α₀)
    (hw : Write root W x root') : root'.InsideFoldedHidingChainAlong E W α₀ := by
  obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hW, hr, hη⟩ := h
  have hW₀ : ¬ W <+: Q := fun h' => by
    have := h'.length_le
    rw [hW, List.length_append, List.length_cons] at this
    omega
  obtain ⟨u', hru', hu'⟩ := Write.read_not_below_tuD hw hr hW₀
  rcases hu' with rfl | ⟨Z, -, hZ, hwZ⟩
  · exact ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hW, hru', hη⟩
  · obtain ⟨υs', rfl⟩ := Write.adt_fwd_tuD hwZ hZ
    exact ⟨Q, e, S, T, n, αs, τs, υs', ηs, ζ, φ, hW, hru', hη⟩

/-- **`sim_inv` across a retarget re-deriving one binding `i`, the borrows of `i` off the
    positions `C` being kept** (`hkept`): the outer-class kill-steps of a kept borrow transport
    (`RetargetedBindings.outerClass_of_keptFrom1`), those at `C` are `hres` (for the pass steps, the
    residue `Env.RetargetFacts.passCrossed_TODO`); both are vacuous in the current frame.
    `outer_prot_forms` likewise: a kept subject has the source's form
    (`Env.OuterProtForms.form_of_keptFrom`), a residual one at `C` is the second half of `hres`. -/
theorem Env.RetargetFacts.simInvariantKept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.RetargetFacts D Δ Γ Ω Ω') (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {i : Nat} (hrest : ∀ j, j ≠ i → Ω'.bindings[j]? = Ω.bindings[j]?) (C : PathElems → Prop)
    (hkept : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value), π'.pos = i → ¬ C π'.projs →
      Ω'.OutsideCurFrame π' → EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      ¬ Ω'.VisiblePath π' → Env.KeptFrom Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩)
    (hres : Ω.curFrame.bindings.length ≤ i → Env.PassRowsAt D Δ Γ Ω Ω' i C)
    (hllf : Env.CoreSimInvariant D Δ Γ [] Ω' → Env.LoansLandedOuter D Γ (Env.consAnonList [] Ω') :=
      fun _ => (h.bindings.simKits_m16 hinv h.curLen).1) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hrest' : ∀ j ∉ ({i} : Finset Nat), Ω'.bindings[j]? = Ω.bindings[j]? :=
    fun j hj => hrest j fun he => hj (Finset.mem_singleton.mpr he)
  have hop : Env.OuterProtForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtForms
  have hA : Ω'.anchors = Ω.anchors := h.bindings.anchors_eq
  by_cases hi : i < Ω.curFrame.bindings.length
  · have hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]? :=
      fun j hj => hrest j fun he => by
        subst he
        omega
    have hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := fun a => by rw [h.hidden]
    have hA' : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hA]
    have hoF : Ω'.outFrames = Ω.outFrames := by
      obtain ⟨k, v, hk⟩ := h.upd
      subst hk
      exact Env.outFrames_update_of_rest_kst hi hrest
    /- `outer_prot_forms` and the kill-step kit: the outer bindings are unchanged -/
    exact h.simInvariantOn hinv hrest (.of_curFrame h.curLen fun j hj =>
      (Finset.mem_singleton.mp hj) ▸ hi) (hop.of_outerSame h.curLen hout hH hA')
      (hp3f := hllf)
      (hksf := fun _ => Env.SimKitKS.of_outerSame hinv h.curLen hout hH hA')
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω') := by
    rw [h.bindings.hctx_eq]
    exact BC.Ctx.Le.refl _
  /- `outer_prot_forms`: a kept subject has the source's form, a residual one at `C` is the second
    half of `hres` -/
  have hdo : Env.OuterProtForms D Δ Γ Ω' :=
    h.bindings.outerProtForms_of_residualOn hD
      (fun p hp => UnfoldedClean.of_wellFormed hD (hwf.bindingsWf p hp))
      hinv.core.anonDroppable hop (fun a ha => h.hidden ▸ ha) h.curLen {i} hrest'
      fun π' ℓ α₀ τ_p_0 τ_p w' hpos hr hex hout hnv hh hp hfz hkres => by
        have hpi : π'.pos = i := Finset.mem_singleton.mp hpos
        by_cases hC : C π'.projs
        · exact (hres (Nat.le_of_not_lt hi)).2 π' ℓ α₀ τ_p_0 τ_p w' hpi hC hout hr hnv hex hh hp
            hfz hkres
        · exact hop.form_of_keptFrom (fun a ha => h.hidden ▸ ha) hA hle h.curLen hex hout hh hp
            hfz (hkept π' ℓ α₀ none τ_p_0 τ_p w' hpi hC hout hr hnv)
  refine h.simInvariantOn hinv hrest
    (fun π' ℓ α₀ α τ_p_0 τ_p w' hpos hout hr hnv hα₀ hkres => ?_) hdo
    (hp3f := hllf)
  have hpi : π'.pos = i := Finset.mem_singleton.mp hpos
  by_cases hC : C π'.projs
  · exact (hres (Nat.le_of_not_lt hi)).1 π' ℓ α₀ α τ_p_0 τ_p w' hpi hC hout hr hnv hα₀ hkres
  · exact RetargetedBindings.outerClass_of_keptFrom1 h.bindings hinv h.curLen hout hα₀
      (hkept π' ℓ α₀ α τ_p_0 τ_p w' hpi hC hout hr hnv)

/-- **`Env.RetargetFacts.simInvariantKept` without the P3D and outer kill-step fields** (F6″ D6,
    `reports/bc3-design-f6b.md` §9.1): the state of the landing realization pass; no bridge. -/
theorem Env.RetargetFacts.simInvariantKeptNoP3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.RetargetFacts D Δ Γ Ω Ω') (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω)
    {i : Nat} (hrest : ∀ j, j ≠ i → Ω'.bindings[j]? = Ω.bindings[j]?) (C : PathElems → Prop)
    (hkept : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value), π'.pos = i → ¬ C π'.projs →
      Ω'.OutsideCurFrame π' → EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      ¬ Ω'.VisiblePath π' → Env.KeptFrom Ω Ω' π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩)
    (hres : Ω.curFrame.bindings.length ≤ i → Env.PassRowsAt D Δ Γ Ω Ω' i C) :
    Env.SimInvariantNoP3 D Δ Γ [] Ω' := by
  have hrest' : ∀ j ∉ ({i} : Finset Nat), Ω'.bindings[j]? = Ω.bindings[j]? :=
    fun j hj => hrest j fun he => hj (Finset.mem_singleton.mpr he)
  have hop : Env.OuterProtForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtForms
  have hA : Ω'.anchors = Ω.anchors := h.bindings.anchors_eq
  by_cases hi : i < Ω.curFrame.bindings.length
  · have hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]? :=
      fun j hj => hrest j fun he => by
        subst he
        omega
    have hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := fun a => by rw [h.hidden]
    have hA' : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hA]
    /- `outer_prot_forms`: the outer bindings are unchanged -/
    exact h.simInvariantOnNoP3 hinv hrest (.of_curFrame h.curLen fun j hj =>
      (Finset.mem_singleton.mp hj) ▸ hi) (hop.of_outerSame h.curLen hout hH hA')
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω') := by
    rw [h.bindings.hctx_eq]
    exact BC.Ctx.Le.refl _
  /- `outer_prot_forms`: a kept subject has the source's form, a residual one at `C` is the second
    half of `hres` -/
  have hdo : Env.OuterProtForms D Δ Γ Ω' :=
    h.bindings.outerProtForms_of_residualOn hD
      (fun p hp => UnfoldedClean.of_wellFormed hD (hwf.bindingsWf p hp))
      hinv.core.anonDroppable hop (fun a ha => h.hidden ▸ ha) h.curLen {i} hrest'
      fun π' ℓ α₀ τ_p_0 τ_p w' hpos hr hex hout hnv hh hp hfz hkres => by
        have hpi : π'.pos = i := Finset.mem_singleton.mp hpos
        by_cases hC : C π'.projs
        · exact (hres (Nat.le_of_not_lt hi)).2 π' ℓ α₀ τ_p_0 τ_p w' hpi hC hout hr hnv hex hh hp
            hfz hkres
        · exact hop.form_of_keptFrom (fun a ha => h.hidden ▸ ha) hA hle h.curLen hex hout hh hp
            hfz (hkept π' ℓ α₀ none τ_p_0 τ_p w' hpi hC hout hr hnv)
  refine h.simInvariantOnNoP3 hinv hrest
    (fun π' ℓ α₀ α τ_p_0 τ_p w' hpos hout hr hnv hα₀ hkres => ?_) hdo
  have hpi : π'.pos = i := Finset.mem_singleton.mp hpos
  by_cases hC : C π'.projs
  · exact (hres (Nat.le_of_not_lt hi)).1 π' ℓ α₀ α τ_p_0 τ_p w' hpi hC hout hr hnv hα₀ hkres
  · exact RetargetedBindings.outerClass_of_keptFrom1 h.bindings hinv h.curLen hout hα₀
      (hkept π' ℓ α₀ α τ_p_0 τ_p w' hpi hC hout hr hnv)


/-- The positions crossed by a write at `Pw`, the written position included: `q` is a prefix of
    `Pw`. The residue of the pass steps (`Env.RetargetFacts.passCrossed_TODO`). -/
def Env.PassCrossedAt (Pw q : PathElems) : Prop := ∃ S, Pw = q ++ S

/-- A position crossed by a write (or below it) is strictly crossed, below, or the written node. -/
theorem Env.passCrossed_split {Pw : PathElems} {below : Bool} (q : PathElems)
    (h : Env.PassCrossedAt Pw q ∨ (below = true ∧ ∃ e S, q = Pw ++ e :: S)) :
    ((Env.PassCrossedAt Pw q ∧ q ≠ Pw) ∨ (below = true ∧ ∃ e S, q = Pw ++ e :: S)) ∨
      q = Pw := by
  by_cases hq : q = Pw
  · exact .inr hq
  · rcases h with h | h
    · exact .inl (.inl ⟨h, hq⟩)
    · exact .inl (.inr h)

/-- **The written node's rows are vacuous when it is not a mutable borrow** (WRAP's `⊥`, LOWER's
    folded value, the generic leaf's non-borrow node; round 57). -/
theorem Env.PassRowsAt.of_node {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {i : Nat} {Pw : PathElems} {u : Value} (hr : EnvRead Ω' ⟨i, Pw⟩ u)
    (hu : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.PassRowsAt D Δ Γ Ω Ω' i (· = Pw) := by
  constructor
  · rintro ⟨p, q⟩ ℓ α₀ α τ_p_0 τ_p w' hp hc - hr'
    simp only at hp hc
    subst hp hc
    exact absurd (EnvRead.det hr' hr).symm (hu _ _ _ _ _ _)
  · rintro ⟨p, q⟩ ℓ α₀ τ_p_0 τ_p w' hp hc - hr'
    simp only at hp hc
    subst hp hc
    exact absurd (EnvRead.det hr' hr).symm (hu _ _ _ _ _ _)

/-- A path strictly below the field `e₀` of a folded value read at `Q` is invisible. -/
theorem Env.not_visiblePath_below_folded {Ω : Env} {i : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) {Q : PathElems} {T : String} {n : Nat}
    {αs : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (hK : Read root Q (.adt T n false αs τs vs ηs ζ φ))
    (e₀ : PathElem) (R : PathElems) : ¬ Ω.VisiblePath ⟨i, Q ++ e₀ :: R⟩ := by
  rintro ⟨y, v, hv, hvis⟩
  change Ω.bindings[i]? = _ at hv
  rw [hget, Option.some.injEq, Prod.mk.injEq] at hv
  obtain ⟨-, rfl⟩ := hv
  exact Value.VisibleAlong.not_cross_folded hvis hK

/-- The binding of a one-binding update keeps its binder. -/
theorem Env.update_sameBinder {Ω : Env} {i : Nat} {b : BC.Binder} {root : Value}
    (hget : Ω.bindings[i]? = some (b, root)) (out : Value) :
    ∃ b v v', Ω.bindings[i]? = some (b, v) ∧ (Ω.update i out).bindings[i]? = some (b, v') :=
  ⟨b, root, out, hget, by
    rw [Env.bindings_update Ω i out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1⟩

/-- The bindings other than `i` of a one-binding update are unchanged. -/
theorem Env.update_rest {Ω : Env} {i : Nat} {b : BC.Binder} {root : Value}
    (hget : Ω.bindings[i]? = some (b, root)) (out : Value) :
    ∀ j, j ≠ i → (Ω.update i out).bindings[j]? = Ω.bindings[j]? := fun j hj => by
  rw [Env.bindings_update Ω i out hget]
  exact List.getElem?_set_ne fun h => hj h.symm

/-- **The kept borrows of a one-binding pass write** (`reports/bc3-w1-r3.md` task 2′): the
    binding `i` of `Ω` is rewritten by a write at `Pw` (the node `u` becomes `u'`). Every borrow of
    `i` in the target at a position not crossed by `Pw` (`Env.PassCrossedAt`) is kept from the
    source: off the write path by `EnvWrite.keptFrom_off`, strictly below the written node by
    `hbelow`, which may instead leave the position to the residue `Cb`. -/
theorem Env.update_keptFrom_pass {Ω : Env} {i : Nat} {x : String} {root out : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) {Pw : PathElems} {u' : Value}
    (hw : Write root Pw u' out) (Cb : PathElems → Prop)
    (hbelow : ∀ (e : PathElem) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value), ¬ Cb (Pw ++ e :: S) →
      EnvRead (Ω.update i out) ⟨i, Pw ++ e :: S⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      Env.KeptFrom Ω (Ω.update i out) ⟨i, Pw ++ e :: S⟩ ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩) :
    ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w' : Value), π'.pos = i → ¬ (Env.PassCrossedAt Pw π'.projs ∨ Cb π'.projs) →
      (Ω.update i out).OutsideCurFrame π' →
      EnvRead (Ω.update i out) π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      ¬ (Ω.update i out).VisiblePath π' →
      Env.KeptFrom Ω (Ω.update i out) π' ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ := by
  intro π' ℓ α₀ α τ_p_0 τ_p w' hpi hC _ hr hnv
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hew : EnvWrite Ω ⟨i, Pw⟩ u' (Ω.update i out) := .base hl hw rfl
  obtain ⟨p, q⟩ := π'
  change p = i at hpi
  subst hpi
  have hb := Env.update_sameBinder hget out
  rcases EnvWrite.read_cases hew hr with ⟨hd, hrsrc⟩ | ⟨S, hS, hrS⟩ | ⟨S, hS, -, -⟩
  · refine EnvWrite.keptFrom_off hew (fun e S he => hd.1 ?_) hb hrsrc hnv
    rw [he]
    exact ⟨rfl, List.prefix_append _ _⟩
  · cases S with
    | nil =>
        refine absurd (.inl ⟨[], ?_⟩) hC
        have h' : q = Pw ++ [] := congrArg Path.projs hS
        simp [h']
    | cons e S =>
        have h' : q = Pw ++ e :: S := congrArg Path.projs hS
        subst h'
        exact hbelow e S ℓ α₀ α τ_p_0 τ_p w' (fun h => hC (.inr h)) hr
  · exact absurd (.inl ⟨S, congrArg Path.projs hS⟩) hC

/-- NORM's node keeps its shape: a mutable borrow whose current lifetime changes. -/
theorem Value.SameShape.mutBorrowView (ℓ : LoanId) (α₀ : Lifetime) (α β : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) :
    (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).SameShape (.mutBorrow ℓ α₀ β τ_p_0 τ_p w) where
  child e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  visible e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  upToFolded e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  notFolded _ _ _ _ _ _ _ _ := ⟨Value.noConfusion, Value.noConfusion⟩

/-- Proof-only (round m14): `x` keeps what a typing anchor reads at `n` **up to the landing shape
    of its field types**: a folded value's type arguments and hidden list (its header lifetimes
    and type arguments may change, the latter keeping their landing shapes); an activated reserved borrow's or loan's future type
    (`Value.AnchorHeadEqTuD` with the folded header's lifetimes free). -/
def Value.AnchorHeadShapeM14 (n x : Value) : Prop :=
  (∀ T k αs θ₀ τs vs ηs ζ φ, n = .adt T k false (some (αs, θ₀)) τs vs ηs ζ φ →
    ∃ αs' θ₀' τs' ζ' φ', x = .adt T k false (some (αs', θ₀')) τs' vs ηs ζ' φ' ∧
      τs'.map BC.Ty.landShape = τs.map BC.Ty.landShape) ∧
  (∀ α τ_p β τ_f c, n = .activatedResBorrow α τ_p β τ_f c →
    ∃ α' β', x = .activatedResBorrow α' τ_p β' τ_f c) ∧
  (∀ α τ_p τ_c β τ_f c, n = .activatedResLoan α τ_p τ_c β τ_f c →
    ∃ α' τ_p' τ_c' β', x = .activatedResLoan α' τ_p' τ_c' β' τ_f c)

/-- Proof-only (round m15): **the leaf-landing condition** of a one-node rewrite `n ↦ x` keeping
    the children (`Value.LeafLandM14`, `Reorg/LeafLanding.lean`): the header-shape heads (both
    walk heads, the anchor heads up to landing shape: a same-shape rewrite or a header retyping),
    the spine cut (no folded spine leaves `x`, no live reservation, `n`'s walk head), or, for a
    retyping changing the landing shapes, the landing itself carried forward by the rewrite at any
    position (with the same children); and `x`'s own landing subjects were `n`'s. -/
def Value.LeafLandM14 (n x : Value) : Prop :=
  ((Value.WalkHeadEqTuD n x ∧ Value.WalkHeadEqTuD x n ∧ Value.AnchorHeadShapeM14 n x) ∨
    ((∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) ∧ Value.HeadKeptTuD true n x ∧
      ¬ x.HoldsLiveRes) ∨
    ((∀ e, x.childAt e = n.childAt e) ∧
      ∀ (D : BC.DeclCtx) (E : Env) (root root' : Value) (W P : PathElems) (a : Lifetime),
        Write root W x root' → Read root W n → root.LandedAt D E P a →
          root'.LandedAt D E P a)) ∧
  ∀ a, x.LandSubjectAt [] a → n.LandSubjectAt [] a

/-- Proof-only (round m22): **the good-header gate of an outer DEAD-RIGHT-F step at a crossed
    borrow** (the pass twin of w3's `Env.DrStepGated_m20w3`): the mutable borrow read at `P₁` of the
    field `k` of the folded value read at `Q`, whose content the step rewrites (`f'` the new field),
    is in the good case (`Value.DrCrossGood_m19w3`) in every context `G ≥ Γ^Ω` where its old
    content is typed at its promise. -/
def Env.DrCrossGoodAt_m22 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (τs : List BC.Ty)
    (vs : List Value) (ηs : List Lifetime) (k : Nat) (f' : Value) (P₁ : PathElems) : Prop :=
  ∀ (c : Value) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w w' : Value), vs[k]? = some c → Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
    ∀ G : BC.LftCtx, BC.Ctx.Le (Env.hctx Γ Ω) G → HasType D Δ G ∅ w τ_p →
    ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        Value.DrCrossGood_m19w3 D Δ (Env.hctx Γ Ω) G (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₁ α

/-- Proof-only: **the header data of a P-RELAX** from `T<αs, τs>` to `T<αs', τs'>` (the existentials
    `ηs`, at index `Α` of `Γ`): BC Subtype-Adt's premises (variances), or a structure round trip
    (header subtyping and field-wise subtyping of the field types). (Moved here from
    `Reorg/FoldRelax.lean` in round m54C, for `Env.FoldPassOpen.relaxLanding`.) -/
def Env.RelaxHeaderData (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (T : String) (T_d : BC.TypeDecl) (n : Nat) (αs αs' : List (Option Lifetime))
    (τs τs' : List BC.Ty) (ηs : List Lifetime) : Prop :=
  (∃ (hlen : αs.length = αs'.length) (hlenτ : τs.length = τs'.length),
    (∀ j (hj : j < αs.length), BC.LftComp Γ (T_d.lftVariance j) αs[j] (αs'[j]'(hlen ▸ hj))) ∧
    (∀ j (hj : j < τs.length), BC.SubtypeMV D Δ.toBC Γ (T_d.adtMode j .regular)
      (T_d.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
    (∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
    (∀ v ∈ τs', v.WellFormed D Δ.toBC)) ∨
  (∃ (hlen : αs.length = αs'.length) (hlenτ : τs.length = τs'.length),
    (∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
    (∀ v ∈ τs', v.WellFormed D Δ.toBC) ∧
    BC.Subtype D Δ.toBC Γ Α (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs'.map BC.LftVar.ofOpt) τs') ∧
    ∀ k (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      BC.Subtype D Δ.toBC Γ Α (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
        ((T_d.fieldTypesExists n αs' τs' (ηs.map some))[k]'(by
          simpa only [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] using hk)))

/-- Proof-only (round m54C): **the bad-header class at a crossing of an outer DEAD-RIGHT-F step**
    (START_HERE §4: a crossed borrow with `Cc ≰ P`): the mutable borrow read at `P₁` of the old
    field `c = vs[k]` (content `w`) and of the new field `f'`, whose old content is typed at its
    promise in some `G ≥ Γ^Ω`, sits in `K`'s field type at a mutable-borrow node `&β mut(Pt | Cc)`
    whose header is bad in `G` (`G ⊬ Cc ≤ Pt`). -/
def Env.DrCrossBadHeader_m54C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (vs : List Value) (ηs : List Lifetime) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (τs : List BC.Ty) (k : Nat) (f' : Value) (P₁ : PathElems) : Prop :=
  ∃ (c : Value) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w w' : Value), vs[k]? = some c ∧ Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
    ∃ G : BC.LftCtx, BC.Ctx.Le (Env.hctx Γ Ω) G ∧ HasType D Δ G ∅ w τ_p ∧
    ∃ T_d, D.HasTypeDecl T T_d ∧
    ∃ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
      (β : Option Lifetime) (Pt Cc : BC.Ty),
      BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P₁)
        (.mutBorrow β Pt Cc) ∧ ¬ BC.Subtype D Δ.toBC G ∅ Cc Pt

/-- Proof-only (round m14): **the open obligations of the fold-pass steps**, each constructor a
    residue whose verdict is in its docstring; all are discharged by the single
    `Env.FoldPassOpen.residue_TODO`. -/
inductive Env.FoldPassOpen : Prop → Prop where
  /-- G-1, the outer residue of the pass steps: `Env.RetargetFacts.passCrossed_TODO` (verdict
      UNKNOWN, see there). -/
  | passCrossed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {x : String} {root out : Value}
    (h : Env.RetargetFacts D Δ Γ Ω (Ω.update i out)) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hi : Ω.curFrame.bindings.length ≤ i)
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {u' f' : Value}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwP : Write vs[k] P u' f')
    (hre : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (below : Bool) :
      Env.FoldPassOpen (Env.PassRowsAt D Δ Γ Ω (Ω.update i out) i (fun q =>
      (Env.PassCrossedAt (Q ++ .field k :: P) q ∧ q ≠ Q ++ .field k :: P) ∨
        (below = true ∧ ∃ e S, q = (Q ++ .field k :: P) ++ e :: S)) ∧
    ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Read vs[k] P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → u' = .mutBorrow ℓ α₀ none τ_p_0 τ_p w →
      Env.PassRows1 D Δ Γ Ω (Ω.update i out) i (· = Q ++ .field k :: P) ∧
      ((∀ a, α = some a → ¬ BC.LftDead (Env.hctx Γ Ω) (some a)) →
        Env.PassRows2 D Δ Γ Ω (Ω.update i out) i (· = Q ++ .field k :: P)))
  /-- **The bad-header crossings of an outer DEAD-RIGHT-F step** (round m22; the DR slice of
      `passCrossed`, narrowed): the residual outer-class rows (`Env.PassRowsAt`) at the borrows
      crossed strictly above the dead borrow written inside the field `k` of the folded value read
      at `Q` (producer `fold_pass_deadRightF_outer`), at the crossings where the good-header gate
      `Env.DrCrossGoodAt_m22` fails. The good crossings are proved (`Env.passRowsCrossGood_m22`,
      `Value.DrCrossGood_m19w3.hasType`). Round m54C: restricted to the **bad-header class**
      proper (`Env.DrCrossBadHeader_m54C`: at some admissible `G`, the field type's mutable-borrow
      node `&β mut(Pt | Cc)` at the crossing has `G ⊬ Cc ≤ Pt`); the other failures of the gate
      are the row `drCrossOther`. Verdict: UNKNOWN, the accepted bad-header residue (START_HERE
      §4) — at a bad header the new content of the crossed borrow need not be typed at its
      promise (w3's kernel-checked outer-class witness, `reports/bc3-w3-m20.md` §2: `old_typed`,
      `new_untyped`); whether the pass reaches such a crossing is the reachability question of
      w3's `Env.ProgressOpen.deadRightUngated`. -/
  | drCrossBad {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {x : String} {root out : Value}
    (h : Env.RetargetFacts D Δ Γ Ω (Ω.update i out)) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hi : Ω.curFrame.bindings.length ≤ i)
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {u' f' : Value}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out)
    (hwP : Write vs[k] P u' f') :
      Env.FoldPassOpen (Env.PassRowsAt D Δ Γ Ω (Ω.update i out) i (fun q =>
        ∃ P₁ R, P = P₁ ++ R ∧ R ≠ [] ∧ q = Q ++ .field k :: P₁ ∧
          ¬ Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁ ∧
          Env.DrCrossBadHeader_m54C D Δ Γ Ω vs ηs T n αs τs k f' P₁))
  /-- **The non-bad-header failures of DEAD-RIGHT-F's good-header gate** (round m54C, split off
      `drCrossBad`): the crossings where `Env.DrCrossGoodAt_m22` fails although no admissible `G`
      makes the field type's mutable-borrow header bad (`¬ Env.DrCrossBadHeader_m54C`). Then, for
      some admissible `G`, one of the other conjuncts of `Value.DrCrossGood_m19w3` fails: (a) `f'`
      is not structural down to `P₁`; (b′) the field type has no structural mutable-borrow node at
      `P₁`; (c) the new field's typing has a Dead-Right crossing at or above `P₁ ++ [deref]`; (d) a
      member of the index tracked to the crossed borrow's content is not dead in `G`. This is
      **not** the bad-header class. Verdict: UNKNOWN. (a) is reachable: `Env.FoldDeadRightAt`'s
      path is a loan spine (`LoanSpineAlong false`), which may pass fake mutable / shared loans
      above `P₁`; (b′), (c), (d) need the inversion of the field re-check `hre` along `P₁` (not
      done). -/
  | drCrossOther {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {x : String} {root out : Value}
    (h : Env.RetargetFacts D Δ Γ Ω (Ω.update i out)) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hi : Ω.curFrame.bindings.length ≤ i)
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {u' f' : Value}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out)
    (hwP : Write vs[k] P u' f') :
      Env.FoldPassOpen (Env.PassRowsAt D Δ Γ Ω (Ω.update i out) i (fun q =>
        ∃ P₁ R, P = P₁ ++ R ∧ R ≠ [] ∧ q = Q ++ .field k :: P₁ ∧
          ¬ Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁ ∧
          ¬ Env.DrCrossBadHeader_m54C D Δ Γ Ω vs ηs T n αs τs k f' P₁))
  /-- **The scope of WRAP-V-F's new virtual loan, kill-typed producer** (round m14; restated in
      round m54C): the `VML(ρ, ρ, N, τ_N, [])` written at `Q ++ .field k :: P` inside the field `k`
      of the folded value `K` read at `Q` (of hidden lifetimes `ηs`, `ρ ∉ ηs`) is a hard landing
      subject of `ρ`; when `ρ` is hidden it is landed only through
      `Value.InsideFoldedHidingChainAlong`, i.e. `ρ` must be a hidden lifetime (or reach one by the
      anchor chain) of a fold enclosing it. Owed: that implication, when `ρ` is the region of a
      `mut_loan` of `K`'s field type at `P` (`hτk`) and `K` is reached along a folded spine that is
      not structural (`hQs`; the structural case is `Env.foldWrapV_scope_struct_m14`).
      Verdict: TRUE-argued: the field type's lifetimes are `K`'s header lifetimes or `ηs`
      (`BC.TypeDecl.fieldTypesExists_allLive`), so a hidden `ρ ∉ ηs` is in `K`'s header; a header
      lifetime of a `K` reached through loans only is in the binding's BC view, hidden-free
      (`hidden_wf`); one of a `K` inside a further fold `K₀` is hidden by `K₀` when `K₀` hides
      it. Gap in the argument: a lifetime hidden by Forget-MB, or by a fold not enclosing `K`, is
      not excluded from a nested folded header. UNKNOWN as mechanizable: no invariant scopes the
      hidden lifetimes of a nested folded header (`HiddenWf` only excludes them from the BC view of
      a named binding, which does not see below a borrow's content or into a fold).
      Round m54C: before, the only hypotheses were `hrK` and `hη`, and the row was FALSE as stated
      (`ρ` any hidden lifetime, `K` the root with `ηs = []`). -/
  | vmlScope {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String}
      {root : Value} {Q P : PathElems} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {ρ : Lifetime}
      {τ_N : BC.Ty} {T_d : BC.TypeDecl}
      (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
      (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
      (hQs : ¬ root.StructAlong Q)
      (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) (hT : D.HasTypeDecl T T_d)
      (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
      (hτk : BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
        (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N)) (hη : ρ ∉ ηs) :
      Env.FoldPassOpen
        (ρ ∈ Ω.hidden → root.InsideFoldedHidingChainAlong Ω (Q ++ .field k :: P) ρ)
  /-- **The scope of WRAP-V-F's new virtual loan, self-typed producers** (round m54C, split off
      `vmlScope`): as `vmlScope`, for `Env.FoldWrapVStepM.of_selfTyped`, whose data relate `ρ` to
      `K`'s field type only through the re-check of the new field (`hreb`: the field with the
      `VML(ρ, ρ, N, toBC N, [])` written at `P` is a subtype of `K`'s field type), `ρ` live (`hρ`).
      Verdict: UNKNOWN. TRUE-argued at the producers (`fold_pass_residual`'s `hwvL` / `hwvT` /
      `hwvD` branches, `Env.FoldWrapVStep.of_fieldDesc`, `FoldWrapVLoan`), where `ρ` is the region
      of the `mut_loan` of the field type met by the field descent (then the argument of
      `vmlScope`, with its gap), but that origin is not recorded in `hreb`: a re-check through
      Subtype-MutableLoan-RightForget leaves `ρ` unconstrained by the field type, so this row may
      be FALSE in unreachable well-formed states. Closing it needs the producers to pass the
      descent's `mut_loan ρ` node, then `vmlScope`. -/
  | vmlScopeSelf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
      {x : String} {root : Value} {Q P : PathElems} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {φ : Bool} {k : Nat} {N : Value} {ρ : Lifetime}
      (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
      (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
      (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
      (hrN : Read vs[k] P N) (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
      (hreb : ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (f' : Value),
          Write vs[k] P (.virtualMutLoan ρ ρ N N.toBC []) f' →
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
      (hη : ρ ∉ ηs) :
      Env.FoldPassOpen
        (ρ ∈ Ω.hidden → root.InsideFoldedHidingChainAlong Ω (Q ++ .field k :: P) ρ)

  /-- **P-RELAX's leaf landing when the type arguments change landing shape** (round m15):
      the relaxed fold `adt(αs, τs) ↦ adt(αs', τs')` (`Env.RelaxHeaderData`: `Compat` type
      arguments, so equal `BC.Ty.shape`s, but `τs'.map landShape ≠ τs.map landShape`: a type-level
      loan layer or a `⊥` added or forgotten in an argument). Owed: the leaf-landing condition, in
      its third form (the landing walk from an anchor at a field of the fold still reaches a `⊥`).
      Verdict: UNKNOWN (TRUE-leaning: the walk enters only covariant positions of the field types
      — boxes, tuples, ADT arguments, mutable-borrow contents —, where a relax only adds `⊥`s or
      forgets loan layers, keeping a walk to a `⊥`; the invariant-mode and borrow-content
      positions are not mechanized).
      Round m54C: the relax data (`hT`, `hd`: `Env.RelaxHeaderData`, the P-RELAX premises the
      argument uses) is now carried. Before, the only hypothesis was `hne`, with `τs'` unrelated
      to `τs`, and the row was FALSE as stated: a field typed by a type parameter instantiated by
      `⊥(·)` in `τs` and by a non-`⊥` type in `τs'` loses `Value.BelowBotD` at a folded-spine
      position outside every hiding fold (`reports/bc3-wC-m54.md` checkpoint 1). -/
  | relaxLanding {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
      {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs αs' : List (Option Lifetime)} {θ : BC.Ty}
      {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
      (hT : D.HasTypeDecl T T_d) (hd : Env.RelaxHeaderData D Δ Γ Α T T_d n αs αs' τs τs' ηs)
      (hne : τs'.map BC.Ty.landShape ≠ τs.map BC.Ty.landShape) :
      Env.FoldPassOpen (Value.LeafLandM14 (.adt T n false (some (αs, θ)) τs vs ηs none φ)
        (.adt T n false (some (αs', θ)) τs' vs ηs none φ))

/-- **The fold-pass residues** (`Env.FoldPassOpen`; the constructors' verdicts in their
    docstrings: `passCrossed` UNKNOWN, `drCrossBad` UNKNOWN (the accepted bad-header class),
    `drCrossOther` UNKNOWN, `vmlScope` TRUE-argued / UNKNOWN as mechanizable, `vmlScopeSelf`
    UNKNOWN, `relaxLanding` UNKNOWN). -/
theorem Env.FoldPassOpen.residue_TODO {p : Prop} (h : Env.FoldPassOpen p) : p := by
  -- TODO(selfref): the constructors of `Env.FoldPassOpen`, verdicts in the docstrings.
  sorry

/-- TODO(selfref) G-1 outer residue of the pass steps (`reports/bc3-w1-r3.md` tasks 2′, 2″;
    `reports/bc3-migrate-P2.md` Round 66 §1–2). A pass step rewrites the outer named binding `i`
    (`hi`) by a write at `Pw = Q ++ .field k :: P` inside the field `k` of a folded value `K` read
    at `Q` (the new field `f'`), the new field re-checking against `K`'s field type (`hre`). The
    borrows of `i` off `Pw`, and below the written node for the WRAP/NORM/LOWER nodes, are kept
    (`Env.update_keptFrom_pass`); this residue is the outer-class kill-steps
    (`RetargetedBindings.OuterClassKillStepsOn`: FKS v1's outer clause and FKS v2's outer view) of
    the residual invisible borrows with a non-hidden initial lifetime at the positions crossed by
    `Pw` (`Env.PassCrossedAt`: the borrows `M_a` crossed strictly above the written node, whose
    content's view changes, and the written node itself, a borrow only for NORM), and, when
    `below`, strictly below the written node (the generic leaf step, which does not record the
    fold and visibility data of its node).
    Verdict: UNKNOWN. Neither a proof nor a counterexample is known. The kill-step of a dead
    crossed `M_a` asks `Γ^Ω ⊢ w'_a : τ_p` of its new content, and the source only gives it for the
    old content. A ⊥ written below `M_a` (WRAP) is below `τ_p` only where `τ_p` has a ⊥, and an
    `∅` current lifetime (NORM) only where `τ_p`'s lifetime is dead. The re-check `hre` types the
    new field against `K`'s declared field type, in `kill(Γ^Ω, ζ)`, which may constrain the promises
    on the path but is not known to give either. Instances: `Env.SimInvariant.wrapAtDepthF_outer`,
    `Env.NormStepAtDepthF.simInvariant_outer` (this file), `Env.LeafStepAtDepthF.simInvariant_outer`
    (`Reorg/FoldLeafStep.lean`, `below = true`), `Env.LowerStepAtDepthF.simInvariant_outer`
    (`Reorg/R3LowerPass.lean`).
    Second conjunct (round 21, `reports/bc3-w2-r21.md` Part 3): the same residual borrows when dead
    with a hidden and protected initial lifetime, not frozen-reached, owe the form of
    `outer_prot_forms`, `Γ^Ω ⊢ w' : τ_p`. Verdict: UNKNOWN, for the same reason (the new content of
    a crossed `M_a` is typed only through `hre`).
    Round 57 (`reports/bc3-w1-r57.md`): the written node is split off. The first part covers the
    positions strictly crossed (and below, when `below`); at the written node, WRAP's `⊥`, LOWER's
    folded value and the leaf's node are not borrows (`Env.PassRowsAt.of_node`). The second part
    is NORM's normed borrow `MB(ℓ, α₀, ∅, …)` (source view `α`): the first row (a non-hidden
    `α₀`), and the second row when the source view is not dead (a dead view is P2-K, proved in
    `Env.NormStepAtDepthF.simInvariant_outer`). The latter is `Env.NormNewForm`'s obligation, whose
    one-sided and reflexive rows are proved downstream (`Env.NormNewFormLive.of_residue`) from the
    pass's data, not in scope here. -/
theorem Env.RetargetFacts.passCrossed_TODO {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {x : String} {root out : Value}
    (h : Env.RetargetFacts D Δ Γ Ω (Ω.update i out)) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hi : Ω.curFrame.bindings.length ≤ i)
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {u' f' : Value}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwP : Write vs[k] P u' f')
    (hre : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (below : Bool) :
    Env.PassRowsAt D Δ Γ Ω (Ω.update i out) i (fun q =>
      (Env.PassCrossedAt (Q ++ .field k :: P) q ∧ q ≠ Q ++ .field k :: P) ∨
        (below = true ∧ ∃ e S, q = (Q ++ .field k :: P) ++ e :: S)) ∧
    ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Read vs[k] P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → u' = .mutBorrow ℓ α₀ none τ_p_0 τ_p w →
      Env.PassRows1 D Δ Γ Ω (Ω.update i out) i (· = Q ++ .field k :: P) ∧
      ((∀ a, α = some a → ¬ BC.LftDead (Env.hctx Γ Ω) (some a)) →
        Env.PassRows2 D Δ Γ Ω (Ω.update i out) i (· = Q ++ .field k :: P)) :=
  Env.FoldPassOpen.residue_TODO (.passCrossed h hinv hget hi hk hrK hwK hwP hre below)

/-- `Env.RetargetFacts` of a one-binding update keeping the BC view of the binding, from its
    outer-binding and `outer_revealed_covered` parts. -/
theorem Env.RetargetFacts.update {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out : Value} (hhw : Env.HiddenWf Γ Ω)
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hb : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hto : out.toBC = root.toBC)
    (hres : root.ResKept out)
    (hout : ∀ y v', (BC.Binder.named y, v') ∈ (Ω.update i out).outFrames.bindings →
      ∃ v, (BC.Binder.named y, v) ∈ Ω.outFrames.bindings ∧
        v'.toBC.lifetimes ∪ v'.initLfts ⊆ v.toBC.lifetimes ∪ v.initLfts)
    (horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out)) :
    Env.RetargetFacts D Δ Γ Ω (Ω.update i out) := by
  refine ⟨hb, hhid, ?_, hout, Env.curFrame_bindings_length_update Ω i out, horc,
    BindingsResKept.update hget hres, ⟨i, fun j hj => by
      rw [Env.bindings_update Ω i out hget]
      exact List.getElem?_set_ne fun h => hj h.symm⟩, ⟨i, out, rfl⟩⟩
  refine (hb.hiddenWf_selfref hhw).2.2 fun y v' hm a hav hah => ?_
  rw [Env.bindings_update Ω i out hget] at hm
  rcases List.mem_or_eq_of_mem_set hm with hm | hm
  · exact (Finset.eq_empty_iff_forall_notMem.mp (hhw.2.2.1 y v' hm) a)
      (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, hav⟩)
  · simp only [Prod.mk.injEq] at hm
    obtain ⟨-, rfl⟩ := hm
    rw [hto] at hav
    exact (Finset.eq_empty_iff_forall_notMem.mp
      (hhw.2.2.1 x root (List.mem_of_getElem? hget)) a)
      (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, hav⟩)

/-- `Env.RetargetFacts` of a one-binding update of the current frame: the outer frames, hence
    `outer_revealed_covered`, are untouched. -/
theorem Env.RetargetFacts.updateCur {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out : Value} (hhw : Env.HiddenWf Γ Ω)
    (horc : Env.OuterRevealedCovered D Δ Γ Ω)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
    (hb : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hto : out.toBC = root.toBC)
    (hres : root.ResKept out) :
    Env.RetargetFacts D Δ Γ Ω (Ω.update i out) := by
  have houtEq := Env.outFrames_update_of_lt Ω i out hi
  refine Env.RetargetFacts.update hhw hget hb hhid hto hres (fun y v' hm => ?_) ?_
  · rw [houtEq] at hm
    exact ⟨v', hm, subset_rfl⟩
  · unfold Env.OuterRevealedCovered at horc ⊢
    rw [houtEq, hhid, hb.hctx_eq]
    exact horc

/-- `Env.RetargetFacts` of a one-binding update at any frame whose new value keeps the BC view
    and the initial lifetimes, from `outer_revealed_covered` of the target. -/
theorem Env.RetargetFacts.updateAny {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out : Value} (hhw : Env.HiddenWf Γ Ω)
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hb : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hto : out.toBC = root.toBC)
    (hin : out.initLfts = root.initLfts) (hres : root.ResKept out)
    (horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out)) :
    Env.RetargetFacts D Δ Γ Ω (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  refine Env.RetargetFacts.update hhw hget hb hhid hto hres (fun y v' hm => ?_) horc
  rcases Env.mem_outFrames_bindings_update Ω i out _ hm with hm | ⟨hv, w, hmw, hlw⟩
  · exact ⟨v', hm, subset_rfl⟩
  · have hw₀ : w = root := Option.some.inj (hlw.symm.trans hl)
    subst hw₀
    simp only at hv
    subst hv
    exact ⟨w, hmw, by rw [hto, hin]⟩

/-- **The FKS-free part of `sim_inv` across a one-binding retarget of the current frame**
    (R10.4, core part). -/
theorem Env.SimInvariantCore.updateCur_retarget {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String} {root out : Value}
    (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
    (hb : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hto : out.toBC = root.toBC)
    (hres : root.ResKept out) :
    Env.SimInvariantCore D Δ Γ (Ω.update i out) :=
  (Env.RetargetFacts.updateCur hinv.hiddenWf hinv.outerRevealedCovered hget hi hb hhid hto
    hres).simInvariantCore hinv

/-- **WRAP at a binding of the current frame, retarget data** (R6.2, R10.4): a depth wrap below
    folded values (`Env.WrapStepAtDepthF`) is a Reorg-Subtype keeping the BC view and the anchor
    pairs, with `Env.RetargetFacts` from the FKS-free part of the source, given that the wrap path
    crosses no dead mutable borrow of the declared field type (`Env.WrapStepPathLive`). -/
theorem Env.WrapStepAtDepthF.retargetFacts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (h : Env.WrapStepAtDepthF D Δ Γ Ω Ω')
    (hlive : Env.WrapStepPathLive D Γ Ω Ω')
    (hcur : ∀ i x root out, Ω.bindings[i]? = some (.named x, root) → Ω' = Ω.update i out →
      i < Ω.curFrame.bindings.length) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RetargetFacts D Δ Γ Ω Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ := h.reorg
    (by simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive)
    hinv.borrowDepAcyclic hinv.closedCycles hlive
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
    hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, hΩ'⟩ := h
  have hi := hcur i x root out hget hΩ'
  subst hΩ'
  have htoK : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC := Value.toBC_wrapFoldedField k _
  exact ⟨hr, Env.RetargetFacts.updateCur hinv.hiddenWf hinv.outerRevealedCovered hget hi hb hh
    (hwK.toBC_congr hrK htoK) (Write.resKept_wrapAtDepth hk hrK hwK hrc hwP), hto, ha⟩

/-- **WRAP keeps the FKS-free part of `sim_inv`** (R10.4, core part): a depth wrap below folded
    values (`Env.WrapStepAtDepthF`) at a binding of the current frame, given
    `Env.WrapStepPathLive`. -/
theorem Env.WrapStepAtDepthF.simInvariantCore {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (h : Env.WrapStepAtDepthF D Δ Γ Ω Ω')
    (hlive : Env.WrapStepPathLive D Γ Ω Ω')
    (hcur : ∀ i x root out, Ω.bindings[i]? = some (.named x, root) → Ω' = Ω.update i out →
      i < Ω.curFrame.bindings.length) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := h.retargetFacts hinv hlive hcur
  exact ⟨hr, hf.simInvariantCore hinv, hto, hf.hidden, ha⟩

/-- A NORM inside the field `k` of a folded value read at `Q` keeps the unreserved loans. -/
theorem Write.resKept_normAtDepth {root out f' w : Value} {Q P : PathElems} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (hk : k < vs.length)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hrc : Read vs[k] P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hwP : Write vs[k] P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) f') : root.ResKept out := by
  have hget : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hwK' : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl hget rfl rfl hwP
  have hrK' : Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .fieldAdt rfl hget rfl hrc
  exact hwK.resKept_of fun r hr => by
    obtain rfl := hr.det hrK
    exact hwK'.resKept_of fun r' hr' x hx => by
      obtain rfl := hr'.det hrK'
      simpa [Value.resFalseLoans] using hx

/-- Boxes keep their walk shape. -/
theorem Value.walkShape_box (w w' : Value) : (Value.box w).WalkShape (.box w') where
  child e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := by simp [Value.hardInitLfts]
  ctor := rfl
  fold := rfl
  init := rfl

/-- Mutable borrows keep their walk shape. -/
theorem Value.walkShape_mutBorrow (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w w' : Value) :
    (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).WalkShape (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') where
  child e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := by simp [Value.hardInitLfts]
  ctor := rfl
  fold := rfl
  init := rfl

/-- Tuples keep their walk shape across a component update. -/
theorem Value.walkShape_tuple {vs : List Value} {i : Nat} (hi : i < vs.length) (u : Value) :
    (Value.tuple vs).WalkShape (.tuple (vs.set i u)) where
  child e := by
    cases e with
    | field j =>
        simp only [Value.childAt]
        by_cases hji : j = i
        · subst hji
          simp [hi]
        · simp [List.getElem?_set_ne (Ne.symm hji)]
    | _ => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := by simp [Value.hardInitLfts]
  ctor := rfl
  fold := rfl
  init := rfl

/-- Constructed ADT values keep their walk shape across a field update. -/
theorem Value.walkShape_adt {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {i : Nat}
    (hi : i < vs.length) (u : Value) :
    (Value.adt T n true h τs vs ηs ζ φ).WalkShape (.adt T n true h τs (vs.set i u) ηs ζ φ) where
  child e := by
    cases e with
    | field j =>
        simp only [Value.childAt]
        by_cases hji : j = i
        · subst hji
          simp [hi]
        · simp [List.getElem?_set_ne (Ne.symm hji)]
    | _ => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := by simp [Value.hardInitLfts]
  ctor := rfl
  fold := rfl
  init := rfl

theorem Value.childAt_box_eq {w c : Value} {e : PathElem}
    (h : (Value.box w).childAt e = some c) : e = .deref ∧ c = w := by
  cases e with
  | deref => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
  | _ => simp [Value.childAt] at h

theorem Value.childAt_mutBorrow_eq {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w c : Value} {e : PathElem}
    (h : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).childAt e = some c) : e = .deref ∧ c = w := by
  cases e with
  | deref => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
  | _ => simp [Value.childAt] at h

theorem Value.childAt_tuple_eq {vs : List Value} {c : Value} {e : PathElem}
    (h : (Value.tuple vs).childAt e = some c) : ∃ j, e = .field j ∧ vs[j]? = some c := by
  cases e with
  | field j => exact ⟨j, rfl, h⟩
  | _ => simp [Value.childAt] at h

/-- The crossed-node property of a walk below a wrap at `P`: every crossed node has no hard
    initial lifetime, except the wrapped node itself (at `P`). -/
def Value.WalkTree.WrapGood {v v' : Value} (P : PathElems) (t : Value.WalkTree v v') : Prop :=
  ∀ P' x, t.Crossed P' → Read v P' x → x.hardInitLfts = ∅ ∨ P' = P

theorem Value.WalkTree.wrapGood_same {v : Value} {P : PathElems} :
    (Value.WalkTree.same v).WrapGood P :=
  fun _ _ hcr _ => nomatch hcr

/-- **The walk of a write at depth crosses only its spine and the written node**: along a
    structural path the crossed nodes have no hard initial lifetime; at the endpoint, the walk of
    the node `c` to the new node `nv` is given (`Value.walkTree_wrapAt`, with the crossed nodes
    tracked). -/
theorem Value.walkTree_writeAt_crossed {c nv : Value}
    (hleaf : Nonempty {t : Value.WalkTree c nv // t.WrapGood []}) :
    ∀ (P : PathElems) {v v' : Value}, v.StructAlong P → Read v P c → Write v P nv v' →
      Nonempty {t : Value.WalkTree v v' // t.WrapGood P}
  | [], v, v', _, hr, hw => by
      obtain rfl := Read.det hr (.base rfl rfl)
      cases hw with
      | base _ ho =>
          subst ho
          exact hleaf
      | _ => simp_all
  | e :: P, v, v', hP, hr, hw => by
      cases v with
      | box w =>
          cases e with
          | deref =>
              simp only [Value.StructAlong] at hP
              cases hw with
              | derefBox hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  obtain ⟨-, rfl⟩ := Value.childAt_box_eq hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_crossed hleaf P hP hdr hin
                  refine ⟨⟨.node (Value.walkShape_box _ _) (fun e c c' _ hc hc' => by
                      rw [(Value.childAt_box_eq hc).2, (Value.childAt_box_eq hc').2]
                      exact t), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node => cases Read.det hx (.base rfl rfl); exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨rfl, rfl⟩ := Value.childAt_box_eq hc₁
                      obtain ⟨-, rfl⟩ := Value.childAt_box_eq hc₁'
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      obtain ⟨-, rfl⟩ := Value.childAt_box_eq hd
                      exact (ht P₁ x hcr₁ hdx).imp_right (congrArg _)
              | _ => simp_all
          | _ => exact hP.elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e with
          | deref =>
              simp only [Value.StructAlong] at hP
              cases hw with
              | derefMutBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_crossed hleaf P hP hdr hin
                  refine ⟨⟨.node (Value.walkShape_mutBorrow _ _ _ _ _ _ _)
                    (fun e c c' _ hc hc' => by
                      rw [(Value.childAt_mutBorrow_eq hc).2, (Value.childAt_mutBorrow_eq hc').2]
                      exact t), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node => cases Read.det hx (.base rfl rfl); exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨rfl, rfl⟩ := Value.childAt_mutBorrow_eq hc₁
                      obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hc₁'
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hd
                      exact (ht P₁ x hcr₁ hdx).imp_right (congrArg _)
              | _ => simp_all
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨u, hu, hPu⟩ := hP
              cases hw with
              | fieldTuple hv hget hp ho hin =>
                  cases hv; cases hp; subst ho
                  rw [hu] at hget
                  cases hget
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hu, Option.some.injEq] at hd
                  subst hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_crossed hleaf P hPu hdr hin
                  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hu).1
                  rename_i vi
                  refine ⟨⟨.node (Value.walkShape_tuple hi _) (fun e c c' _ hc hc' => by
                    cases e with
                    | field j =>
                        have hc2 : vs[j]? = some c := hc
                        exact if hj : j = i then
                          have h1 : u = c := Option.some.inj (hu.symm.trans (hj ▸ hc2))
                          have hc3 : (vs.set i vi)[j]? = some c' := hc'
                          have h2 : vi = c' := Option.some.inj
                            ((List.getElem?_set_self hi).symm.trans (hj ▸ hc3))
                          h1 ▸ h2 ▸ t
                        else
                          have hc3 : (vs.set i vi)[j]? = some c' := hc'
                          have h3 : c = c' := Option.some.inj (hc2.symm.trans
                            ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                          h3 ▸ .same c
                    | _ => exact absurd hc (by simp [Value.childAt])), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node => cases Read.det hx (.base rfl rfl); exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
                      subst hdc
                      cases e₁ with
                      | field j =>
                          have hc2 : vs[j]? = some c₁ := hc₁
                          dsimp only at hcr₁
                          by_cases hj : j = i
                          · subst hj
                            have e1 : u = c₁ := Option.some.inj (hu.symm.trans hc2)
                            have hc3 : (vs.set j vi)[j]? = some c₁' := hc₁'
                            have e2 : vi = c₁' := Option.some.inj
                              ((List.getElem?_set_self hi).symm.trans hc3)
                            subst e1 e2
                            rw [dif_pos rfl] at hcr₁
                            exact (ht P₁ x hcr₁ hdx).imp_right (congrArg _)
                          · rw [dif_neg hj] at hcr₁
                            have hc3 : (vs.set i vi)[j]? = some c₁' := hc₁'
                            have e3 : c₁ = c₁' := Option.some.inj (hc2.symm.trans
                              ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                            subst e3
                            exact .inl ((Value.WalkTree.wrapGood_same (P := P₁ ++ [.bot]) P₁ x hcr₁ hdx).resolve_right
                              (by simp))
                      | _ => exact absurd hc₁ (by simp [Value.childAt])
              | _ => simp_all
          | _ => exact hP.elim
      | adt T n cons h τs vs ηs ζ φ =>
          cases e with
          | field i =>
              cases cons with
              | false => exact hP.elim
              | true =>
                  obtain ⟨u, hu, hPu⟩ := hP
                  cases hw with
                  | fieldAdt hv hget hp ho hin =>
                      cases hv; cases hp; subst ho
                      rw [hu] at hget
                      cases hget
                      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, hu, Option.some.injEq] at hd
                      subst hd
                      obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_crossed hleaf P hPu hdr hin
                      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hu).1
                      rename_i vi
                      refine ⟨⟨.node (Value.walkShape_adt hi _) (fun e c c' _ hc hc' => by
                        cases e with
                        | field j =>
                            have hc2 : vs[j]? = some c := hc
                            exact if hj : j = i then
                              have h1 : u = c := Option.some.inj (hu.symm.trans (hj ▸ hc2))
                              have hc3 : (vs.set i vi)[j]? = some c' := hc'
                              have h2 : vi = c' := Option.some.inj
                                ((List.getElem?_set_self hi).symm.trans (hj ▸ hc3))
                              h1 ▸ h2 ▸ t
                            else
                              have hc3 : (vs.set i vi)[j]? = some c' := hc'
                              have h3 : c = c' := Option.some.inj (hc2.symm.trans
                                ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                              h3 ▸ .same c
                        | _ => exact absurd hc (by simp [Value.childAt])), fun P' x hcr hx => ?_⟩⟩
                      cases hcr with
                      | node => cases Read.det hx (.base rfl rfl); exact .inl (by simp [Value.hardInitLfts])
                      | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                          obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                          have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
                          subst hdc
                          cases e₁ with
                          | field j =>
                              have hc2 : vs[j]? = some c₁ := hc₁
                              dsimp only at hcr₁
                              by_cases hj : j = i
                              · subst hj
                                have e1 : u = c₁ := Option.some.inj (hu.symm.trans hc2)
                                have hc3 : (vs.set j vi)[j]? = some c₁' := hc₁'
                                have e2 : vi = c₁' := Option.some.inj
                                  ((List.getElem?_set_self hi).symm.trans hc3)
                                subst e1 e2
                                rw [dif_pos rfl] at hcr₁
                                exact (ht P₁ x hcr₁ hdx).imp_right (congrArg _)
                              · rw [dif_neg hj] at hcr₁
                                have hc3 : (vs.set i vi)[j]? = some c₁' := hc₁'
                                have e3 : c₁ = c₁' := Option.some.inj (hc2.symm.trans
                                  ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                                subst e3
                                exact .inl ((Value.WalkTree.wrapGood_same (P := P₁ ++ [.bot]) P₁ x hcr₁ hdx).resolve_right
                                  (by simp))
                          | _ => exact absurd hc₁ (by simp [Value.childAt])
                  | _ => simp_all
          | _ => exact hP.elim
      | _ =>
          cases e with
          | _ => exact hP.elim

/-- The crossed-node property of a walk along a spine `P`: every crossed node has no hard
    initial lifetime or lies on `P`. -/
def Value.WalkTree.SpineGood {v v' : Value} (P : PathElems) (t : Value.WalkTree v v') : Prop :=
  ∀ P' x, t.Crossed P' → Read v P' x → x.hardInitLfts = ∅ ∨ ∃ S, P = P' ++ S

theorem Value.WalkTree.WrapGood.spineGood {v v' : Value} {t : Value.WalkTree v v'}
    (h : t.WrapGood []) : t.SpineGood [] := fun P' x hcr hx =>
  (h P' x hcr hx).imp_right fun h' => ⟨[], by rw [h']; rfl⟩

/-- Fake mutable loans keep their walk shape. -/
theorem Value.walkShape_fakeMutLoan (α : Option Lifetime) (w w' : Value) :
    (Value.fakeMutLoan α w).WalkShape (.fakeMutLoan α w') where
  child e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := subset_rfl
  ctor := rfl
  fold := rfl
  init := rfl

/-- Shared loans keep their walk shape. -/
theorem Value.walkShape_shrLoan (vis : Bool) (ℓ : LoanId) (α : Option Lifetime) (w w' : Value) :
    (Value.shrLoan vis ℓ α w).WalkShape (.shrLoan vis ℓ α w') where
  child e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := subset_rfl
  ctor := rfl
  fold := rfl
  init := rfl

/-- Reserved loans (`res = true`) keep their walk shape. -/
theorem Value.walkShape_resLoan (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p : BC.Ty) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
    (τs : List BC.Ty) (w w' : Value) :
    (Value.resLoan true ℓ α₀ α τ_p w vis β₀ β τ_f τs).WalkShape
      (.resLoan true ℓ α₀ α τ_p w' vis β₀ β τ_f τs) where
  child e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := subset_rfl
  ctor := rfl
  fold := rfl
  init := rfl

/-- Conditionals keep their walk shape. -/
theorem Value.walkShape_ifThenElse (s : SymbolicId) (b : Bool) (τ_i_0 τ : BC.Ty)
    (w w' : Value) :
    (Value.ifThenElse s b w τ_i_0 τ).WalkShape (.ifThenElse s b w' τ_i_0 τ) where
  child e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := subset_rfl
  ctor := rfl
  fold := rfl
  init := rfl

/-- Activated reserved borrows keep their walk shape. -/
theorem Value.walkShape_activatedResBorrow (α : Option Lifetime) (τ_p : BC.Ty)
    (β : Option Lifetime) (τ_f : BC.Ty) (w w' : Value) :
    (Value.activatedResBorrow α τ_p β τ_f w).WalkShape (.activatedResBorrow α τ_p β τ_f w') where
  child e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := subset_rfl
  ctor := rfl
  fold := rfl
  init := rfl

/-- Activated reserved loans keep their walk shape. -/
theorem Value.walkShape_activatedResLoan (α : Option Lifetime) (τ_p τ_c : BC.Ty)
    (β : Option Lifetime) (τ_f : BC.Ty) (w w' : Value) :
    (Value.activatedResLoan α τ_p τ_c β τ_f w).WalkShape
      (.activatedResLoan α τ_p τ_c β τ_f w') where
  child e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := subset_rfl
  ctor := rfl
  fold := rfl
  init := rfl

/-- The walk through a node with a single child `w` at `e`, kept in shape. -/
theorem Value.walkTree_single {v v' w w' : Value} {e : PathElem} {P : PathElems}
    (hs : v.WalkShape v') (hc : ∀ e' c, v.childAt e' = some c → e' = e ∧ c = w)
    (hc' : ∀ e' c, v'.childAt e' = some c → e' = e ∧ c = w')
    (t : {t : Value.WalkTree w w' // t.SpineGood P}) :
    Nonempty {t : Value.WalkTree v v' // t.SpineGood (e :: P)} := by
  obtain ⟨t, ht⟩ := t
  refine ⟨⟨.node hs (fun e₁ c c' _ h1 h2 => by
      rw [(hc e₁ c h1).2, (hc' e₁ c' h2).2]
      exact t), fun P' x hcr hx => ?_⟩⟩
  cases hcr with
  | node => exact .inr ⟨e :: P, rfl⟩
  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
      obtain ⟨rfl, rfl⟩ := hc e₁ c₁ hc₁
      obtain ⟨-, rfl⟩ := hc' _ c₁' hc₁'
      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
      obtain ⟨-, rfl⟩ := hc _ d hd
      exact (ht P₁ x hcr₁ hdx).imp_right fun ⟨S, hS⟩ => ⟨S, by rw [hS]; rfl⟩

/-- **The walk of a write along a loan spine** (`Value.LoanSpineAlong`): as
    `Value.walkTree_writeAt_crossed`; every crossed node has no hard initial lifetime or lies on
    the spine (a reserved loan crossed keeps its hard initial lifetimes). -/

theorem Value.walkTree_writeAt_spine {c nv : Value} {act : Bool}
    (hleaf : Nonempty {t : Value.WalkTree c nv // t.SpineGood []}) :
    ∀ (P : PathElems) {v v' : Value}, v.LoanSpineAlong act P → Read v P c → Write v P nv v' →
      Nonempty {t : Value.WalkTree v v' // t.SpineGood P}
  | [], v, v', _, hr, hw => by
      obtain rfl := Read.det hr (.base rfl rfl)
      cases hw with
      | base _ ho =>
          subst ho
          exact hleaf
      | _ => simp_all
  | e :: P, v, v', hP, hr, hw => by
      cases v with
      | box w =>
          cases e with
          | deref =>
              simp only [Value.LoanSpineAlong] at hP
              cases hw with
              | derefBox hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  obtain ⟨-, rfl⟩ := Value.childAt_box_eq hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine hleaf P hP hdr hin
                  refine ⟨⟨.node (Value.walkShape_box _ _) (fun e c c' _ hc hc' => by
                      rw [(Value.childAt_box_eq hc).2, (Value.childAt_box_eq hc').2]
                      exact t), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node => cases Read.det hx (.base rfl rfl); exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨rfl, rfl⟩ := Value.childAt_box_eq hc₁
                      obtain ⟨-, rfl⟩ := Value.childAt_box_eq hc₁'
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      obtain ⟨-, rfl⟩ := Value.childAt_box_eq hd
                      exact (ht P₁ x hcr₁ hdx).imp_right
                        fun ⟨S, hS⟩ => ⟨S, by rw [hS]; rfl⟩
              | _ => simp_all
          | _ => exact hP.elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e with
          | deref =>
              simp only [Value.LoanSpineAlong] at hP
              cases hw with
              | derefMutBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine hleaf P hP hdr hin
                  refine ⟨⟨.node (Value.walkShape_mutBorrow _ _ _ _ _ _ _)
                    (fun e c c' _ hc hc' => by
                      rw [(Value.childAt_mutBorrow_eq hc).2, (Value.childAt_mutBorrow_eq hc').2]
                      exact t), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node => cases Read.det hx (.base rfl rfl); exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨rfl, rfl⟩ := Value.childAt_mutBorrow_eq hc₁
                      obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hc₁'
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      obtain ⟨-, rfl⟩ := Value.childAt_mutBorrow_eq hd
                      exact (ht P₁ x hcr₁ hdx).imp_right
                        fun ⟨S, hS⟩ => ⟨S, by rw [hS]; rfl⟩
              | _ => simp_all
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨u, hu, hPu⟩ := hP
              cases hw with
              | fieldTuple hv hget hp ho hin =>
                  cases hv; cases hp; subst ho
                  rw [hu] at hget
                  cases hget
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hu, Option.some.injEq] at hd
                  subst hd
                  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine hleaf P hPu hdr hin
                  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hu).1
                  rename_i vi
                  refine ⟨⟨.node (Value.walkShape_tuple hi _) (fun e c c' _ hc hc' => by
                    cases e with
                    | field j =>
                        have hc2 : vs[j]? = some c := hc
                        exact if hj : j = i then
                          have h1 : u = c := Option.some.inj (hu.symm.trans (hj ▸ hc2))
                          have hc3 : (vs.set i vi)[j]? = some c' := hc'
                          have h2 : vi = c' := Option.some.inj
                            ((List.getElem?_set_self hi).symm.trans (hj ▸ hc3))
                          h1 ▸ h2 ▸ t
                        else
                          have hc3 : (vs.set i vi)[j]? = some c' := hc'
                          have h3 : c = c' := Option.some.inj (hc2.symm.trans
                            ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                          h3 ▸ .same c
                    | _ => exact absurd hc (by simp [Value.childAt])), fun P' x hcr hx => ?_⟩⟩
                  cases hcr with
                  | node => cases Read.det hx (.base rfl rfl); exact .inl (by simp [Value.hardInitLfts])
                  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                      have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
                      subst hdc
                      cases e₁ with
                      | field j =>
                          have hc2 : vs[j]? = some c₁ := hc₁
                          dsimp only at hcr₁
                          by_cases hj : j = i
                          · subst hj
                            have e1 : u = c₁ := Option.some.inj (hu.symm.trans hc2)
                            have hc3 : (vs.set j vi)[j]? = some c₁' := hc₁'
                            have e2 : vi = c₁' := Option.some.inj
                              ((List.getElem?_set_self hi).symm.trans hc3)
                            subst e1 e2
                            rw [dif_pos rfl] at hcr₁
                            exact (ht P₁ x hcr₁ hdx).imp_right
                              fun ⟨S, hS⟩ => ⟨S, by rw [hS]; rfl⟩
                          · rw [dif_neg hj] at hcr₁
                            have hc3 : (vs.set i vi)[j]? = some c₁' := hc₁'
                            have e3 : c₁ = c₁' := Option.some.inj (hc2.symm.trans
                              ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                            subst e3
                            exact .inl ((Value.WalkTree.wrapGood_same (P := P₁ ++ [.bot]) P₁ x hcr₁ hdx).resolve_right
                              (by simp))
                      | _ => exact absurd hc₁ (by simp [Value.childAt])
              | _ => simp_all
          | _ => exact hP.elim
      | adt T n cons h τs vs ηs ζ φ =>
          cases e with
          | field i =>
              cases cons with
              | false => exact hP.elim
              | true =>
                  obtain ⟨u, hu, hPu⟩ := hP
                  cases hw with
                  | fieldAdt hv hget hp ho hin =>
                      cases hv; cases hp; subst ho
                      rw [hu] at hget
                      cases hget
                      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, hu, Option.some.injEq] at hd
                      subst hd
                      obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine hleaf P hPu hdr hin
                      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hu).1
                      rename_i vi
                      refine ⟨⟨.node (Value.walkShape_adt hi _) (fun e c c' _ hc hc' => by
                        cases e with
                        | field j =>
                            have hc2 : vs[j]? = some c := hc
                            exact if hj : j = i then
                              have h1 : u = c := Option.some.inj (hu.symm.trans (hj ▸ hc2))
                              have hc3 : (vs.set i vi)[j]? = some c' := hc'
                              have h2 : vi = c' := Option.some.inj
                                ((List.getElem?_set_self hi).symm.trans (hj ▸ hc3))
                              h1 ▸ h2 ▸ t
                            else
                              have hc3 : (vs.set i vi)[j]? = some c' := hc'
                              have h3 : c = c' := Option.some.inj (hc2.symm.trans
                                ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                              h3 ▸ .same c
                        | _ => exact absurd hc (by simp [Value.childAt])), fun P' x hcr hx => ?_⟩⟩
                      cases hcr with
                      | node => cases Read.det hx (.base rfl rfl); exact .inl (by simp [Value.hardInitLfts])
                      | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
                          obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
                          have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
                          subst hdc
                          cases e₁ with
                          | field j =>
                              have hc2 : vs[j]? = some c₁ := hc₁
                              dsimp only at hcr₁
                              by_cases hj : j = i
                              · subst hj
                                have e1 : u = c₁ := Option.some.inj (hu.symm.trans hc2)
                                have hc3 : (vs.set j vi)[j]? = some c₁' := hc₁'
                                have e2 : vi = c₁' := Option.some.inj
                                  ((List.getElem?_set_self hi).symm.trans hc3)
                                subst e1 e2
                                rw [dif_pos rfl] at hcr₁
                                exact (ht P₁ x hcr₁ hdx).imp_right
                                  fun ⟨S, hS⟩ => ⟨S, by rw [hS]; rfl⟩
                              · rw [dif_neg hj] at hcr₁
                                have hc3 : (vs.set i vi)[j]? = some c₁' := hc₁'
                                have e3 : c₁ = c₁' := Option.some.inj (hc2.symm.trans
                                  ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
                                subst e3
                                exact .inl ((Value.WalkTree.wrapGood_same (P := P₁ ++ [.bot]) P₁ x hcr₁ hdx).resolve_right
                                  (by simp))
                          | _ => exact absurd hc₁ (by simp [Value.childAt])
                  | _ => simp_all
          | _ => exact hP.elim
      | fakeMutLoan α w =>
          cases e with
          | loan =>
              cases hw with
              | fakeMutLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spine hleaf P hP hdr hin
                  exact Value.walkTree_single (Value.walkShape_fakeMutLoan α _ _) (fun e' c h => by
                      cases e' with
                      | loan => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h)
                    (fun e' c h => by
                      cases e' with
                      | loan => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h) t
              | _ => simp_all
          | _ => exact hP.elim
      | shrLoan vis ℓ α w =>
          cases e with
          | loan =>
              cases hw with
              | shrLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spine hleaf P hP hdr hin
                  exact Value.walkTree_single (Value.walkShape_shrLoan vis ℓ α _ _) (fun e' c h => by
                      cases e' with
                      | loan => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h)
                    (fun e' c h => by
                      cases e' with
                      | loan => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h) t
              | _ => simp_all
          | _ => exact hP.elim
      | ifThenElse s b w τ_i_0 τ =>
          cases e with
          | ifThenElse =>
              cases hw with
              | ifThenElse hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spine hleaf P hP hdr hin
                  exact Value.walkTree_single (Value.walkShape_ifThenElse s b τ_i_0 τ _ _) (fun e' c h => by
                      cases e' with
                      | ifThenElse => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h)
                    (fun e' c h => by
                      cases e' with
                      | ifThenElse => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h) t
              | _ => simp_all
          | _ => exact hP.elim
      | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
          cases res with
          | false =>
              cases e with
              | _ => exact hP.elim
          | true =>
              cases e with
              | loan =>
                  cases hw with
                  | resLoan hv hp ho hin =>
                      cases hv; cases hp; subst ho
                      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                      obtain ⟨t⟩ := Value.walkTree_writeAt_spine hleaf P hP hdr hin
                      exact Value.walkTree_single
                        (Value.walkShape_resLoan ℓ α₀ α τ_p vis β₀ β τ_f τs _ _) (fun e' c h => by
                          cases e' with
                          | loan =>
                              simp only [Value.childAt, Option.some.injEq] at h
                              exact ⟨rfl, h.symm⟩
                          | _ => simp [Value.childAt] at h)
                        (fun e' c h => by
                          cases e' with
                          | loan =>
                              simp only [Value.childAt, Option.some.injEq] at h
                              exact ⟨rfl, h.symm⟩
                          | _ => simp [Value.childAt] at h) t
                  | _ => simp_all
              | _ => exact hP.elim
      | activatedResBorrow α τ_p β τ_f w =>
          cases e with
          | loan =>
              obtain ⟨-, hPv⟩ := hP
              cases hw with
              | activatedResBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spine hleaf P hPv hdr hin
                  exact Value.walkTree_single (Value.walkShape_activatedResBorrow α τ_p β τ_f _ _) (fun e' c h => by
                      cases e' with
                      | loan => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h)
                    (fun e' c h => by
                      cases e' with
                      | loan => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h) t
              | _ => simp_all
          | _ => exact hP.elim
      | activatedResLoan α τ_p τ_c β τ_f w =>
          cases e with
          | loan =>
              obtain ⟨-, hPv⟩ := hP
              cases hw with
              | activatedResLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hd; subst hd
                  obtain ⟨t⟩ := Value.walkTree_writeAt_spine hleaf P hPv hdr hin
                  exact Value.walkTree_single (Value.walkShape_activatedResLoan α τ_p τ_c β τ_f _ _) (fun e' c h => by
                      cases e' with
                      | loan => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h)
                    (fun e' c h => by
                      cases e' with
                      | loan => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
                      | _ => simp [Value.childAt] at h) t
              | _ => simp_all
          | _ => exact hP.elim
      | _ =>
          cases e with
          | _ => exact hP.elim

/-- **The walk of a wrap at depth crosses only its spine and the wrapped node** (the wrap
    instance of `Value.walkTree_writeAt_crossed`). -/
theorem Value.walkTree_wrapAt_crossed (τ_b : BC.Ty) (P : PathElems) {v c v' : Value}
    (hP : v.StructAlong P) (hr : Read v P c) (hw : Write v P (.bot (some c) τ_b) v') :
    Nonempty {t : Value.WalkTree v v' // t.WrapGood P} :=
  Value.walkTree_writeAt_crossed ⟨⟨.wrapBot τ_b (.same _), fun P' x hcr hx => by
    cases hcr with
    | wrapBot hcr' => exact Value.WalkTree.wrapGood_same P' x hcr' hx
    | wrapBotSelf => exact .inr rfl⟩⟩ P hP hr hw

/-- **Outer WRAP, retarget data, given the field retyping** (`reports/bc3-hcs-design-v17.md` R6.2,
    R10.4, any frame): a depth
    wrap below folded values (`Env.WrapStepAtDepthF`, its data given explicitly) at a named binding
    of any frame, outer frames included, is a Reorg-Subtype keeping the BC view and the anchor
    pairs, with `Env.RetargetFacts` from the FKS-free part of the source. `outer_revealed_covered`
    is carried by `Env.OuterRevealedCovered.walk` along the wrap's walk, whose crossed nodes other
    than the wrapped node `c` have no hard initial lifetime (`Value.walkTree_wrapAt_crossed`); for
    `c` itself P37 (b) is the hypothesis `hP37`. The retyping of the wrapped field against its
    declared type at the folded value's index is the premise `hrt`. -/
theorem Env.RetargetFacts.wrapAtDepthF_outerRt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {c : Value} {τ_b : BC.Ty} {f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].StructAlong P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hrt : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] →
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
    (hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c)
    (hcomp : CompatType D c τ_b) (hτb : BC.Ty.WellFormed D Δ.toBC τ_b)
    (hP37 : vs[k].ForgetFreeAlong P → ∀ a ∈ c.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.RetargetFacts D Δ Γ Ω (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC ∧ (Ω.update i out).anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ := Env.wrapAtDepthF_reorg hwf hinv.borrowDepAcyclic
    hinv.closedCycles hk hget hQ hrK hwK hwfK hP hrc hwP hcwf hforg hcomp hτb hrt
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hin' : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq (by simp [Value.IsContentContainer])])
  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_wrapAt_crossed τ_b P hP hrc hwP
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
    refine Env.OuterRevealedCovered.walk hinv.outerRevealedCovered hwf hinv.hiddenWf hl hrK
      hctK hKc hwe t (fun P' y hcr hy hff a ha' => ?_) (fun a => by rw [hh]) hb.hctx_eq
    rcases ht P' y hcr hy with h0 | rfl
    · rw [h0] at ha'
      exact absurd ha' (Finset.notMem_empty a)
    · cases Read.det hy hrc
      exact hP37 hff a ha'
  exact ⟨hr, Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin'
    (Write.resKept_wrapAtDepth hk hrK hwK hrc hwP) horc, hto, ha⟩

/-- **Outer WRAP, retarget data** (`reports/bc3-hcs-design-v17.md` R6.2, R10.4, any frame): a depth
    wrap below folded values (`Env.WrapStepAtDepthF`, its data given explicitly) at a named binding
    of any frame, outer frames included, is a Reorg-Subtype keeping the BC view and the anchor
    pairs, with `Env.RetargetFacts` from the FKS-free part of the source. `outer_revealed_covered`
    is carried by `Env.OuterRevealedCovered.walk` along the wrap's walk, whose crossed nodes other
    than the wrapped node `c` have no hard initial lifetime (`Value.walkTree_wrapAt_crossed`); for
    `c` itself P37 (b) is the hypothesis `hP37`. The field retyping (`BC.Subtype.replace_botAt`)
    needs the wrap path to cross no dead mutable borrow of the declared field type in its context
    (`hlive`). -/
theorem Env.RetargetFacts.wrapAtDepthF_outer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {c : Value} {τ_b A : BC.Ty} {f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].StructAlong P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hbot : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
          (.bot A) ∧
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC)
    (hlive : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.PathLive ((Env.hctx Γ Ω).killOpt ζ) (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
          (PathElems.toBCBB P))
    (hcA : BC.Compat D A (.bot τ_b))
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
    (hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c)
    (hcomp : CompatType D c τ_b) (hτb : BC.Ty.WellFormed D Δ.toBC τ_b)
    (hP37 : vs[k].ForgetFreeAlong P → ∀ a ∈ c.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.RetargetFacts D Δ Γ Ω (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC ∧ (Ω.update i out).anchors = Ω.anchors := by
  have hD : D.WellFormed := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive.declsWf
  refine Env.RetargetFacts.wrapAtDepthF_outerRt hinv hk hget hQ hrK hwK hwfK hP hrc hwP ?_ hcwf
    hforg hcomp hτb hP37
  intro T_d hT hk' htf
  obtain ⟨hst, hwfτ⟩ := hbot T_d hT hk'
  have hl := hlive T_d hT hk'
  rw [PathElems.toBCBB_eq_toBCS] at hl
  exact BC.Subtype.replace_botAt hD htf (((hwfK.foldedField hk).1.weak hD).toBCWF) hwfτ
    (by simpa only [Value.toBC] using Write.toBC_replaceAt_struct P hP hrc hwP) hst hcA hl

/-- **Outer WRAP keeps `sim_inv`, given the field retyping** (`hrt`):
    `Env.RetargetFacts.wrapAtDepthF_outerRt` with the full FKS wrapper. -/
theorem Env.SimInvariant.wrapAtDepthF_outerRt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {c : Value} {τ_b : BC.Ty} {f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].StructAlong P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hrt : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] →
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
    (hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c)
    (hcomp : CompatType D c τ_b) (hτb : BC.Ty.WellFormed D Δ.toBC τ_b)
    (hP37 : vs[k].ForgetFreeAlong P → ∀ a ∈ c.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.SimInvariant D Δ Γ [] (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC ∧ (Ω.update i out).hidden = Ω.hidden ∧
      (Ω.update i out).anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.wrapAtDepthF_outerRt hinv.toCore hk hget hQ hrK hwK hwfK hP hrc hwP
    hrt hcwf hforg hcomp hτb hP37
  /- the write path `Q ++ .field k :: P` (`reports/bc3-w1-r3.md` task 2′): the borrows off it
     and below the new `⊥` are kept; the residue is at the crossed positions -/
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwAll : Write root (Q ++ .field k :: P) (.bot (some c) τ_b) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hr₀ : EnvRead Ω ⟨i, Q ++ .field k :: P⟩ c :=
    .base hl (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc))
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.bot (some c) τ_b) (Ω.update i out) :=
    .base hl hwAll rfl
  refine ⟨hr, hf.simInvariantKept hinv (Env.update_rest hget out)
    (fun q => Env.PassCrossedAt (Q ++ .field k :: P) q ∨
      (false = true ∧ ∃ e S, q = (Q ++ .field k :: P) ++ e :: S))
    (Env.update_keptFrom_pass hget hwAll
      (fun q => false = true ∧ ∃ e S, q = (Q ++ .field k :: P) ++ e :: S)
      fun e S _ _ _ _ _ _ _ hrd => ?_)
    (fun hi => Env.PassRowsAt.union Env.passCrossed_split
      (hf.passCrossed_TODO hinv hget hi hk hrK hwK hwP
        (fun T_d hT hk' => hrt T_d hT hk' ((hwfK.foldedField hk).2 T_d hT hk').2) false).1
      (Env.PassRowsAt.of_node hew.read_written fun _ _ _ _ _ _ h => by cases h))
    (hllf := fun _ => by
      simpa [Env.consAnonList] using Env.LoansLandedOuter.update_deadEnd_m98I
        (by simpa [Env.consAnonList] using hinv.loansLandedOuter) hget hwAll
        (fun e Y hs => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
        (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
          (fun _ _ _ _ _ he => by cases he))
        (fun a => by rw [hf.hidden]) (fun p => by rw [hf.bindings.anchors_eq])),
    hto, hf.hidden, ha⟩
  obtain ⟨u, hu, hus⟩ := EnvRead.split hrd
  obtain rfl := EnvRead.det hu hew.read_written
  obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hus
  cases e with
  | bot =>
      simp only [Value.childAt, Option.some.injEq] at hd
      subst hd
      refine EnvWrite.keptFrom_insertBot hr₀ hew (Env.update_sameBinder hget out)
        (EnvRead.append hr₀ hdS) ?_
      have hn := Env.not_visiblePath_below_folded hget hrK (.field k) (P ++ S)
      change ¬ Ω.VisiblePath ⟨i, (Q ++ .field k :: P) ++ S⟩
      simpa only [List.append_assoc, List.cons_append] using hn
  | var | deref | loan | cycle | field _ | ifThenElse => simp [Value.childAt] at hd

/-- **Outer WRAP keeps `sim_inv`** (`reports/bc3-hcs-design-v17.md` R6.2, any frame):
    `Env.RetargetFacts.wrapAtDepthF_outer` with the full FKS wrapper. -/
theorem Env.SimInvariant.wrapAtDepthF_outer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {c : Value} {τ_b A : BC.Ty} {f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].StructAlong P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hbot : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
          (.bot A) ∧
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC)
    (hlive : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.PathLive ((Env.hctx Γ Ω).killOpt ζ) (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
          (PathElems.toBCBB P))
    (hcA : BC.Compat D A (.bot τ_b))
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
    (hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c)
    (hcomp : CompatType D c τ_b) (hτb : BC.Ty.WellFormed D Δ.toBC τ_b)
    (hP37 : vs[k].ForgetFreeAlong P → ∀ a ∈ c.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.SimInvariant D Δ Γ [] (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC ∧ (Ω.update i out).hidden = Ω.hidden ∧
      (Ω.update i out).anchors = Ω.anchors := by
  have hD : D.WellFormed := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive.declsWf
  refine Env.SimInvariant.wrapAtDepthF_outerRt hinv hk hget hQ hrK hwK hwfK hP hrc hwP ?_ hcwf
    hforg hcomp hτb hP37
  intro T_d hT hk' htf
  obtain ⟨hst, hwfτ⟩ := hbot T_d hT hk'
  have hl := hlive T_d hT hk'
  rw [PathElems.toBCBB_eq_toBCS] at hl
  exact BC.Subtype.replace_botAt hD htf (((hwfK.foldedField hk).1.weak hD).toBCWF) hwfτ
    (by simpa only [Value.toBC] using Write.toBC_replaceAt_struct P hP hrc hwP) hst hcA hl

/-- **Outer WRAP keeps the FKS-free part of `sim_inv`** (R10.4, core part of
    `Env.SimInvariant.wrapAtDepthF_outer`). -/
theorem Env.SimInvariantCore.wrapAtDepthF_outer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {c : Value} {τ_b A : BC.Ty} {f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].StructAlong P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hbot : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
          (.bot A) ∧
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC)
    (hlive : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.PathLive ((Env.hctx Γ Ω).killOpt ζ) (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
          (PathElems.toBCBB P))
    (hcA : BC.Compat D A (.bot τ_b))
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
    (hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c)
    (hcomp : CompatType D c τ_b) (hτb : BC.Ty.WellFormed D Δ.toBC τ_b)
    (hP37 : vs[k].ForgetFreeAlong P → ∀ a ∈ c.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.SimInvariantCore D Δ Γ (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC ∧ (Ω.update i out).hidden = Ω.hidden ∧
      (Ω.update i out).anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.wrapAtDepthF_outer hinv hk hget hQ hrK hwK hwfK hP hrc hwP hbot hlive hcA hcwf hforg hcomp hτb hP37
  exact ⟨hr, hf.simInvariantCore hinv, hto, hf.hidden, ha⟩

/-- Mutable borrows keep their walk shape across a change of the current lifetime. -/
theorem Value.walkShape_mutBorrow_view (ℓ : LoanId) (α₀ : Lifetime) (α β : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) :
    (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).WalkShape (.mutBorrow ℓ α₀ β τ_p_0 τ_p w) where
  child e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := by simp [Value.hardInitLfts]
  ctor := rfl
  fold := rfl
  init := rfl

/-- The walk of NORM's leaf: the borrow node is crossed (it has no hard initial lifetime), its
    content is kept. -/
theorem Value.walkTree_norm (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) :
    Nonempty {t : Value.WalkTree (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) // t.WrapGood []} := by
  refine ⟨⟨.node (Value.walkShape_mutBorrow_view ℓ α₀ α none τ_p_0 τ_p w)
    (fun e c c' _ hc hc' =>
      have h : c = c' :=
        Option.some.inj (hc.symm.trans ((Value.childAt_mutBorrow_view e).symm.trans hc'))
      h ▸ .same c), fun P' x hcr hx => ?_⟩⟩
  cases hcr with
  | node => exact .inr rfl
  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
      have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
      subst hdc
      have e3 : c₁ = c₁' :=
        Option.some.inj (hc₁.symm.trans ((Value.childAt_mutBorrow_view e₁).symm.trans hc₁'))
      subst e3
      exact .inl ((Value.WalkTree.wrapGood_same (P := P₁ ++ [.bot]) P₁ x hcr₁ hdx).resolve_right
        (by simp))

/-- **NORM in any frame, retarget data** (`reports/bc3-hcs-design-v17.md` §3.0, R6.3, R10.4): as
    `Env.RetargetFacts.wrapAtDepthF_outer`; the walk of the NORM crosses the loan spine and the
    borrow node; those with a hard initial lifetime (reserved loans) have it frozen or hidden
    (the step's premise). -/
theorem Env.RetargetFacts.normStepAtDepthF {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.NormStepAtDepthF D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RetargetFacts D Δ Γ Ω Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ := h.reorg hwf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
    f', act, hget, -, hrK, hwK, -, hP, -, hrc, hwP, hP37, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hin' : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq (by simp [Value.IsContentContainer])])
  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine
    (let ⟨⟨t₀, ht₀⟩⟩ := Value.walkTree_norm ℓ α₀ α τ_p_0 τ_p w; ⟨⟨t₀, ht₀.spineGood⟩⟩)
    P hP hrc hwP
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
    by_cases hcur : i < Ω.curFrame.bindings.length
    · exact hinv.outerRevealedCovered.of_outFrames_hctx
        (fun p hp => by rwa [Env.outFrames_update_of_lt Ω i out hcur] at hp)
        (fun a => by rw [hh]) hb.hctx_eq
    refine Env.OuterRevealedCovered.walk hinv.outerRevealedCovered hwf hinv.hiddenWf hl hrK
      hctK hKc hwe t (fun P' y hcr hy hff a ha' => ?_) (fun a => by rw [hh]) hb.hctx_eq
    rcases ht P' y hcr hy with h0 | ⟨S, hS⟩
    · rw [h0] at ha'
      exact absurd ha' (Finset.notMem_empty a)
    · exact hP37 (Nat.le_of_not_lt hcur) P' S y hS hy hff a ha'
  exact ⟨hr, Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin'
    (Write.resKept_normAtDepth hk hrK hwK hrc hwP) horc, hto, ha⟩

/-- **NORM keeps `sim_inv` in any frame** (`reports/bc3-hcs-design-v17.md` §3.0, R6.3):
    `Env.RetargetFacts.normStepAtDepthF` with the full FKS wrapper. -/
theorem Env.NormStepAtDepthF.simInvariant_outer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : Env.NormStepAtDepthF D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.normStepAtDepthF hinv.toCore h
  /- the write path `Q ++ .field k :: P` (`reports/bc3-w1-r3.md` task 2′): the borrows off it
     and below the normalised borrow are kept; the residue is at the crossed positions and at
     the normalised borrow itself -/
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
    f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, hre, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwAll : Write root (Q ++ .field k :: P) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hr₀ : EnvRead Ω ⟨i, Q ++ .field k :: P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    .base hl (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc))
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
      (Ω.update i out) := .base hl hwAll rfl
  /- the normed borrow itself (round 57): its rows at a dead source view are P2-K's kill-step
     (`fksViewKillProt`; killing a dead view changes nothing); the rest is the residue's third
     part -/
  have hnode : Ω.curFrame.bindings.length ≤ i →
      Env.PassRowsAt D Δ Γ Ω (Ω.update i out) i (· = Q ++ .field k :: P) := fun hi => by
    have hT := (hf.passCrossed_TODO hinv hget hi hk hrK hwK hwP hre false).2 ℓ α₀ α τ_p_0 τ_p w
      hrc rfl
    refine ⟨hT.1, ?_⟩
    by_cases hd : ∃ a, α = some a ∧ BC.LftDead (Env.hctx Γ Ω) (some a)
    swap
    · exact hT.2 fun a ha hda => hd ⟨a, ha, hda⟩
    obtain ⟨a, rfl, hda⟩ := hd
    rintro ⟨p, q⟩ ℓ' α₀' τ_p_0' τ_p' w' hp hc - hr' - - hhid hprot - -
    simp only at hp hc
    subst p q
    have he := EnvRead.det hew.read_written hr'
    simp only [Value.mutBorrow.injEq] at he
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl⟩ := he
    have hfk : Env.FksViewKillProt D Δ Γ Ω := by
      simpa [Env.consAnonList] using hinv.fksViewKillProt
    have hnv : ¬ Ω.VisiblePath ⟨i, Q ++ .field k :: P⟩ :=
      Env.not_visiblePath_below_folded hget hrK (.field k) P
    have hlive : a ∉ (Env.hctx Γ Ω).live := BC.LftDead.not_live hda
    have hah : a ∉ Ω.hidden := fun h => hlive ((Env.hctx_live_mem_iff Γ Ω a).2 (.inr h))
    have haΓ : a ∉ Γ.live := fun h => hlive ((Env.hctx_live_mem_iff Γ Ω a).2 (.inl h))
    have haf : a ∉ Γ.frozen := fun h => haΓ (Γ.frozenLive h)
    have hsub : Γ.live ⊆ (Γ.kill {a}).live := by
      intro y hy
      simp only [BC.LftCtx.kill, Finset.mem_filter]
      refine ⟨hy, ?_⟩
      rintro ⟨b, hb, hle⟩
      rw [Finset.mem_singleton] at hb
      subst hb
      exact BC.LftDead.not_live (BC.LftDead.leDead (.dead rfl haΓ) hle) hy
    have hprot' : α₀ ∈ Env.prot Γ Ω := by
      rwa [Env.prot_congr_perm (Γ' := Γ) (Ω' := Ω) rfl (fun p => by rw [ha])] at hprot
    have hhid' : α₀ ∈ Ω.hidden.toFinset := by rwa [hf.hidden] at hhid
    have hks := hfk _ _ _ a _ _ _ hr₀ hnv hi hhid' (Env.prot_mono Ω hsub hprot')
      (fun h => hah (List.mem_toFinset.mp h)) haf
    rw [BC.LftCtx.kill_eq_of_dead hda] at hks
    rwa [Env.hctx_congr (Γ := Γ) (Ω₁ := Ω.update i out) (Ω₂ := Ω) (fun x => by rw [hf.hidden])
      (fun p => by rw [ha])]
  refine ⟨hr, hf.simInvariantKept hinv (Env.update_rest hget out)
    (fun q => Env.PassCrossedAt (Q ++ .field k :: P) q ∨
      (false = true ∧ ∃ e S, q = (Q ++ .field k :: P) ++ e :: S))
    (Env.update_keptFrom_pass hget hwAll
      (fun q => false = true ∧ ∃ e S, q = (Q ++ .field k :: P) ++ e :: S)
      fun e S _ _ _ _ _ _ _ hrd => ?_)
    (fun hi => Env.PassRowsAt.union Env.passCrossed_split
      (hf.passCrossed_TODO hinv hget hi hk hrK hwK hwP hre false).1 (hnode hi))
    (hllf := fun _ => by
      simpa [Env.consAnonList] using Env.LoansLandedOuter.update_same_m98I
        (by simpa [Env.consAnonList] using hinv.loansLandedOuter) hget hwAll
        (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc))
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        (fun _ hl => absurd hl (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) _))
        (fun _ h => by simp [Value.SoftNode] at h)
        (fun a => by rw [hf.hidden]) (fun p => by rw [ha])), hto, hf.hidden,
    ha⟩
  refine EnvWrite.keptFrom_belowSameShape hr₀ hew
    (Value.SameShape.mutBorrowView ℓ α₀ α none τ_p_0 τ_p w) (Env.update_sameBinder hget out) hrd ?_
  have hn := Env.not_visiblePath_below_folded hget hrK (.field k) (P ++ e :: S)
  change ¬ Ω.VisiblePath ⟨i, (Q ++ .field k :: P) ++ e :: S⟩
  simpa only [List.append_assoc, List.cons_append] using hn

/-- **NORM keeps the FKS-free part of `sim_inv` in any frame** (R10.4, core part of
    `Env.NormStepAtDepthF.simInvariant_outer`). -/
theorem Env.NormStepAtDepthF.simInvariantCore_outer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.NormStepAtDepthF D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.normStepAtDepthF hinv h
  exact ⟨hr, hf.simInvariantCore hinv, hto, hf.hidden, ha⟩

end BorrowCheck.LLBCA

end
