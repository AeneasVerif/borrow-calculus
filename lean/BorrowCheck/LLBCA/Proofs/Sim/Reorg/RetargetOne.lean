module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.SimInvariantRes
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.KillStepsOuter
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWalkEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWrap

/-!
# `sim_inv` across a Reorg-Subtype at one binding of the current frame

The common `sim_inv` step of NORM and WRAP (`reports/bc3-hcs-design-v17.md` §3.0): a retargeting
that rewrites one named binding of the current frame, keeping its BC view, the hidden lifetimes and
the unreserved loans, keeps `sim_inv` (`RetargetedBindings.simInvariant_of_sim_hiddenEq_res`; the
outer frames, hence `outer_revealed_covered`, are untouched).

R10.4 split: each step lemma first produces `Env.RetargetFacts` from the FKS-free part of the source
(`Env.SimInvariantCore`); `Env.RetargetFacts.simInvariantCore` (core part, no FKS) and
`Env.RetargetFacts.simInvariant` (full FKS wrapper) then conclude.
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

/-- **`sim_inv` across a retarget** (R10.4, full FKS wrapper):
    `RetargetedBindings.simInvariant_of_sim_hiddenEq_res`. -/
theorem Env.RetargetFacts.simInvariant {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.RetargetFacts D Δ Γ Ω Ω') (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  exact RetargetedBindings.simInvariant_of_sim_hiddenEq_res hwf.declsWf hinv
    (fun a => by rw [h.hidden]) h.hiddenWf h.out h.curLen h.orc h.bindings h.res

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
    BindingsResKept.update hget hres⟩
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
  child e := by cases e with | _ => simp [Value.childAt]
  source e := by cases e with | _ => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | _ => simp [Value.forgetSourceAt] at h
  hard := by simp [Value.hardInitLfts]
  ctor := rfl
  fold := rfl
  init := rfl

/-- Mutable borrows keep their walk shape. -/
theorem Value.walkShape_mutBorrow (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w w' : Value) :
    (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).WalkShape (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') where
  child e := by cases e with | _ => simp [Value.childAt]
  source e := by cases e with | _ => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | _ => simp [Value.forgetSourceAt] at h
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
  source e := by cases e with | _ => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | _ => simp [Value.forgetSourceAt] at h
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
  source e := by cases e with | _ => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | _ => simp [Value.forgetSourceAt] at h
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
  child e := by cases e with | _ => simp [Value.childAt]
  source e := by cases e with | _ => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | _ => simp [Value.forgetSourceAt] at h
  hard := subset_rfl
  ctor := rfl
  fold := rfl
  init := rfl

/-- Shared loans keep their walk shape. -/
theorem Value.walkShape_shrLoan (vis : Bool) (ℓ : LoanId) (α : Option Lifetime) (w w' : Value) :
    (Value.shrLoan vis ℓ α w).WalkShape (.shrLoan vis ℓ α w') where
  child e := by cases e with | _ => simp [Value.childAt]
  source e := by cases e with | _ => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | _ => simp [Value.forgetSourceAt] at h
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
  child e := by cases e with | _ => simp [Value.childAt]
  source e := by cases e with | _ => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | _ => simp [Value.forgetSourceAt] at h
  hard := subset_rfl
  ctor := rfl
  fold := rfl
  init := rfl

/-- Conditionals keep their walk shape. -/
theorem Value.walkShape_ifThenElse (s : SymbolicId) (b : Bool) (τ_i_0 τ : BC.Ty)
    (w w' : Value) :
    (Value.ifThenElse s b w τ_i_0 τ).WalkShape (.ifThenElse s b w' τ_i_0 τ) where
  child e := by cases e with | _ => simp [Value.childAt]
  source e := by cases e with | _ => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | _ => simp [Value.forgetSourceAt] at h
  hard := subset_rfl
  ctor := rfl
  fold := rfl
  init := rfl

/-- Activated reserved borrows keep their walk shape. -/
theorem Value.walkShape_activatedResBorrow (α : Option Lifetime) (τ_p : BC.Ty)
    (β : Option Lifetime) (τ_f : BC.Ty) (w w' : Value) :
    (Value.activatedResBorrow α τ_p β τ_f w).WalkShape (.activatedResBorrow α τ_p β τ_f w') where
  child e := by cases e with | _ => simp [Value.childAt]
  source e := by cases e with | _ => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | _ => simp [Value.forgetSourceAt] at h
  hard := subset_rfl
  ctor := rfl
  fold := rfl
  init := rfl

/-- Activated reserved loans keep their walk shape. -/
theorem Value.walkShape_activatedResLoan (α : Option Lifetime) (τ_p τ_c : BC.Ty)
    (β : Option Lifetime) (τ_f : BC.Ty) (w w' : Value) :
    (Value.activatedResLoan α τ_p τ_c β τ_f w).WalkShape
      (.activatedResLoan α τ_p τ_c β τ_f w') where
  child e := by cases e with | _ => simp [Value.childAt]
  source e := by cases e with | _ => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | _ => simp [Value.forgetSourceAt] at h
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
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.wrapAtDepthF_outer hinv.toCore hk hget hQ hrK hwK hwfK hP hrc hwP hbot hlive hcA hcwf hforg hcomp hτb hP37
  exact ⟨hr, hf.simInvariant hinv, hto, hf.hidden, ha⟩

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
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.wrapAtDepthF_outerRt hinv.toCore hk hget hQ hrK
    hwK hwfK hP hrc hwP hrt hcwf hforg hcomp hτb hP37
  exact ⟨hr, hf.simInvariant hinv, hto, hf.hidden, ha⟩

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
  child e := by cases e with | _ => simp [Value.childAt]
  source e := by cases e with | _ => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | _ => simp [Value.forgetSourceAt] at h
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
    refine Env.OuterRevealedCovered.walk hinv.outerRevealedCovered hwf hinv.hiddenWf hl hrK
      hctK hKc hwe t (fun P' y hcr hy hff a ha' => ?_) (fun a => by rw [hh]) hb.hctx_eq
    rcases ht P' y hcr hy with h0 | ⟨S, hS⟩
    · rw [h0] at ha'
      exact absurd ha' (Finset.notMem_empty a)
    · exact hP37 P' S y hS hy hff a ha'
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
  exact ⟨hr, hf.simInvariant hinv, hto, hf.hidden, ha⟩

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
