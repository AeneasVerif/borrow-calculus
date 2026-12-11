module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Pin
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPins
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.KillStepsOuter
public import BorrowCheck.LLBCA.Proofs.WfCtxP3
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HiddenPinned2Pending

/-!
# Policy P's pins after Reorg-EndLifetimes

A give-back of the lifetime-ending phase may lower to `∅` the current lifetime of a mutable
borrow whose initial lifetime is hidden, and write it at a visible position of a named binding
(CE-A2-MB, `reports/bc3-cea2mb.md`). After the phase, while a visible dead mutable borrow of the
current frame has a hidden, unprotected initial lifetime, it is pinned
(Reorg-PinDeadMutableBorrow). The premises of the pins (`Env.EndPinPremises`) are kept by each pin. At the regular entry they are
the dead clause of BC's `endable(kill(Γ, Α), Ω')` at the borrow, where `Ω'` is the ended BC
environment (`BC.Endable.endLifetimes`), read along its visible path; the pins terminate because
each one replaces a dead mutable borrow by a pinned one.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The premise of a post-phase pin, from its root**: a dead mutable borrow at a visible path of a
    well-formed named root whose BC view is endable in `Γ` and avoids the hidden lifetimes has its
    content typed at its promise in `Γ ∪ {hidden(Ω), ∅}`, by the dead clause of `endable`. -/
theorem Env.endPinPremise_of_root {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hD : D.WellFormed) {root : Value} {Α : BC.LftSet} {allowDead : Bool}
    (hwfr : root.WellFormed D Δ (Env.hctx Γ Ω) Α allowDead)
    (hdisj : Ω.hidden.toFinset ∩ root.toBC.lifetimes = ∅)
    (hendr : root.toBC.Endable D Δ.toBC Γ)
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hrr : Read root P (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c)) (hva : root.VisibleAlong P) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_p := by
  have hsubΓ := Value.endable_deadMutBorrow hva hrr hendr
  obtain ⟨-, -, -, hcw, hτ⟩ := hwfr.read_at hrr hD
  have hlts := hrr.toBC_lifetimes_subset hva
  have hnot : ∀ τ : BC.Ty,
      τ.lifetimes ⊆ (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).toBC.lifetimes →
      ∀ a ∈ Ω.hidden, a ∉ τ.lifetimes := by
    intro τ hτs a ha hat
    have h : a ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hlts (hτs hat)⟩
    rw [hdisj] at h
    simp at h
  exact BC.Subtype.hctx_hidden hD
    (hnot _ (fun a ha => by simp [Value.toBC, BC.Ty.lifetimes, ha]))
    (hnot _ (fun a ha => by simp [Value.toBC, BC.Ty.lifetimes, ha]))
    (hcw.weak hD).toBCWF.toL (hcw.weak hD).toBC_closed hτ.closed hsubΓ

/-- **The premise of a post-phase pin**: a dead mutable borrow at a visible path of the current
    frame has its content typed at its promise in `Γ ∪ {hidden(Ω), ∅}`, from the dead clause of
    BC's `endable(Γ, Ω)`. -/
theorem Env.SimInvariantPending.endPinPremise {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) (hend : BC.Env.Endable D Δ.toBC Γ Ω.toBC)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c)) (hvis : Ω.VisiblePath π)
    (hcur : ¬ Ω.OutsideCurFrame π) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_p := by
  obtain ⟨x, root, hget, hva⟩ := hvis
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hrr : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := by
    cases hr with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hlt : π.pos < Ω.curFrame.bindings.length := by
    unfold Env.OutsideCurFrame at hcur
    omega
  have hcurget : Ω.curFrame.bindings[π.pos]? = some (.named x, root) := by
    rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_left hlt] at hget
    exact hget
  have hendr : root.toBC.Endable D Δ.toBC Γ := by
    apply hend x root.toBC
    simp only [Env.toBC, bindingsToBC]
    exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hcurget, rfl⟩
  exact Env.endPinPremise_of_root hD (hwf.bindingsWf _ hmem) (hinv.hiddenWf.2.2.1 x root hmem)
    hendr hrr hva

/-- **The premises of policy P's post-phase pins** (P-NP, design v17.1 §3.4): every dead mutable
    borrow at a visible path of the current frame with a hidden, unprotected (`Env.prot`) initial
    lifetime has its content typed at its promise in `Γ ∪ {hidden(Ω), ∅}` (the premise of
    Reorg-PinDeadMutableBorrow). A protected initial lifetime needs no pin (`hidden_pinned` allows
    it), so its borrow needs no premise. -/
def Env.EndPinPremises (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ ⦃π : Path⦄ ⦃ℓ : LoanId⦄ ⦃α₀ : Lifetime⦄ ⦃τ_p_0 τ_p : BC.Ty⦄ ⦃v_c : Value⦄,
    EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) → Ω.VisiblePath π →
      ¬ Ω.OutsideCurFrame π → α₀ ∈ Ω.hidden → α₀ ∉ Env.prot Γ Ω →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_p

/-- At the regular entry, the pin premises are the dead clauses of BC's `endable`. -/
theorem Env.SimInvariantPending.endPinPremises {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) (hend : BC.Env.Endable D Δ.toBC Γ Ω.toBC) :
    Env.EndPinPremises D Δ Γ Ω :=
  fun _ _ _ _ _ _ hr hvis hcur _ _ => hinv.endPinPremise hend hr hvis hcur

/-- **The premise of an invisible exit pin** (P-NP, design v17.1 §3.4, including D2's dead
    mutable borrow at a `⊥` region): an invisible dead mutable borrow with a hidden, unprotected
    initial lifetime, not inside a folded value hiding its initial lifetime or a lifetime of its
    chain, is a subject of `frozen_kill_steps` at a `∅` view, whose live form is the premise of
    Reorg-PinDeadMutableBorrow, whatever its region. The pin passes target only pinnable borrows
    (`reports/bc3-hcs-design-v17.md` R27.16 §1), which lie inside no such folded value
    (`Env.PinnablePath.not_insideFoldedHidingChain`). -/
theorem Env.SimInvariantPending.pinPremise_invisibleDead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c)) (hnv : ¬ Ω.VisiblePath π)
    (hh : α₀ ∈ Ω.hidden) (hnp : α₀ ∉ Env.prot Γ Ω) (hf : ¬ Ω.InsideFoldedHidingChain π α₀) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_p :=
  (hinv.frozenKillSteps π ℓ α₀ none τ_p_0 τ_p v_c
    ⟨hr, hnv, .inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hh, hnp⟩), hf⟩).1 (.inl rfl)

/-- **A pin keeps the pin premises**: a dead mutable borrow BC sees after the pin is one it saw
    before, or a strict ancestor of the pinned one, whose content keeps its BC view. -/
theorem Env.EndPinPremises.pin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hpre : Env.EndPinPremises D Δ Γ Ω)
    (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hm : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hpa : root.PinAlong π.projs)
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) Ω') :
    Env.EndPinPremises D Δ Γ Ω' := by
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := .base hl hm
  have hc := pin_childAt (ℓ := ℓ) (α₀ := α₀) (τ_p_0 := τ_p_0) (τ_p := τ_p) (v_c := v_c)
  have hhid : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have hvis : ∀ ρ : Path, (∀ (e : PathElem) (S : PathElems), ρ ≠ π ++ (e :: S)) →
      (Ω'.VisiblePath ρ ↔ Ω.VisiblePath ρ) :=
    fun ρ hρ => hw.visiblePath_iff ρ hρ
  have hrnew : EnvRead Ω' π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) := hw.read_written
  have hancestor : ∀ {ρ : Path} {e : PathElem} {S : PathElems},
      π.projs = ρ.projs ++ e :: S → ∀ (e' : PathElem) (S' : PathElems), ρ ≠ π ++ (e' :: S') := by
    intro ρ e S hS e' S' he'
    have h := congrArg Path.projs he'
    simp only [Path.append_projs] at h
    rw [h] at hS
    have := congrArg List.length hS
    simp at this
  have hout' : ∀ ρ : Path, (Ω'.OutsideCurFrame ρ ↔ Ω.OutsideCurFrame ρ) := by
    obtain ⟨hl', -, hΩ'⟩ := hw
    subst hΩ'
    intro ρ
    unfold Env.OutsideCurFrame
    rw [Env.curFrame_bindings_length_update]
  have hanc : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors := by
    have h := hw.anchors_perm hr
    have he : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).anchorList =
        (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c).anchorList := by
      simp [Value.anchorList, Value.folds]
    rw [he] at h
    exact fun q => ((List.perm_append_right_iff _).mp h).mem_iff
  have hW : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    id (Env.hctx_congr (fun a => by rw [hhid]) hanc)
  have hprot : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  intro ρ ℓ' a₀ p₀ p w hx hvisρ hcurρ ha hnp
  rw [hhid] at ha
  rw [hprot] at hnp
  rw [hW]
  rcases EnvWrite.keepPin_read_back hl hm hpa hw hc hx with ⟨_, he⟩ | hx₀ |
    ⟨e, S, y, hpos, hS, hy, hwy, -⟩
  · cases he
  · by_cases hbelow : ∃ (e : PathElem) (S : PathElems), ρ = π ++ (e :: S)
    · exfalso
      obtain ⟨e, S, rfl⟩ := hbelow
      have h := ((hrnew.visiblePath_append (e :: S)).mp hvisρ).2
      obtain ⟨c, hce, -⟩ := Value.visibleAlong_cons.mp h
      simp [Value.visibleChildAt] at hce
    · simp only [not_exists] at hbelow
      exact hpre hx₀ ((hvis ρ hbelow).mp hvisρ) (fun h => hcurρ ((hout' ρ).mpr h)) ha hnp
  · obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
    have hread₀ : Read w₀ S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := by
      cases hy with
      | base hly hry =>
          rw [hpos, hl] at hly
          cases hly
          have h := hm
          rw [hS] at h
          obtain ⟨m, hm₁, hm₂⟩ := h.split
          have := hm₁.det hry
          subst this
          obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hm₂
          simp only [Value.childAt, Option.some.injEq] at hce
          subst hce
          exact hcs
    have hto₀ : w.toBC = w₀.toBC := hw₀.toBC_congr hread₀ (by simp [Value.toBC])
    rw [hto₀]
    exact hpre hy ((hvis ρ (hancestor hS)).mp hvisρ) (fun h => hcurρ ((hout' ρ).mpr h)) ha hnp

/-- P-NP's dead pins are done (design v17.1 §3.4): every unpinned dead mutable borrow of the
    current frame at a pin path (`Value.PinAlong`) of a named binding, visible or pinnable for its
    initial lifetime (`reports/bc3-hcs-design-v17.md` R27.16 §1: L7.2 asks for pins only at
    pinnable positions), with a hidden initial lifetime has it protected. -/
def Env.ExitDeadPinned (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (v_c : Value), Ω.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) → root.PinAlong π.projs →
    (root.VisibleAlong π.projs ∨
      root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs) →
    ¬ Ω.OutsideCurFrame π → α₀ ∈ Ω.hidden → α₀ ∈ Env.prot Γ Ω

/-- The outer dead pins are done (R15.1): every invisible unpinned dead mutable borrow of an outer
    frame at a pin path of a named binding, pinnable for its initial lifetime (R27.16 §1), with a
    hidden initial lifetime has it protected. -/
def Env.ExitOuterDeadPinned (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (v_c : Value), Ω.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) → root.PinAlong π.projs →
    root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs → ¬ root.VisibleAlong π.projs → Ω.OutsideCurFrame π → α₀ ∈ Ω.hidden → α₀ ∈ Env.prot Γ Ω

/-- The outer dead pins stay done across a write in the current frame that keeps the hidden
    lifetimes and the anchor pairs: the outer bindings are untouched. -/
theorem Env.ExitOuterDeadPinned.write_cur {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {nt : Value}
    (h : Env.ExitOuterDeadPinned Γ Ω) (hw : EnvWrite Ω π nt Ω')
    (hcur : π.pos < Ω.curFrame.bindings.length)
    (hh : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (ha : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.ExitOuterDeadPinned Γ Ω' := by
  have hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    obtain ⟨-, -, hΩ'⟩ := hw
    subst hΩ'
    rw [Env.curFrame_bindings_length_update]
  have hprot : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl ha
  have hch : ∀ a, Env.chain Ω' a = Env.chain Ω a := Env.chain_congr_perm hh ha
  intro ρ x root ℓ α₀ τ_p_0 τ_p v_c hget hrr hpa hal hnv hout hhid
  rw [hch] at hal
  have hout₀ : Ω.OutsideCurFrame ρ := by
    unfold Env.OutsideCurFrame at hout ⊢
    omega
  have hne : ρ.pos ≠ π.pos := by
    unfold Env.OutsideCurFrame at hout₀
    omega
  rw [hw.bindings_getElem?_ne hne] at hget
  rw [hprot]
  exact h ρ x root ℓ α₀ τ_p_0 τ_p v_c hget hrr hpa hal hnv hout₀ ((hh α₀).mp hhid)

/-- A property of environments kept by every pin of policy P (Reorg-PinDeadMutableBorrow of a
    dead mutable borrow at a pin path of a named binding), from a state satisfying `hidden_wf`:
    the pin passes keep it (the End-exit kit, `Env.ExitKit.pinStable`). -/
def Env.PinStable (Γ : BC.LftCtx) (K : Env → Prop) : Prop :=
  ∀ {Ω Ω' : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v_c : Value}, Env.HiddenWf Γ Ω →
    Ω.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) → root.PinAlong π.projs →
    EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) Ω' → K Ω → K Ω'

/-- **P-NP's dead pins after Reorg-EndLifetimes** (design v17.1 §3.4), by induction on the number
    of dead mutable borrows: while a dead mutable borrow of the current frame at a pin path has a
    hidden, unprotected initial lifetime, pin it, with the premise `Env.EndPinPremises` if it is
    visible and the live form of `frozen_kill_steps` otherwise (including D2's dead borrow at a
    `⊥` region, `Env.SimInvariantPending.pinPremise_invisibleDead`); then no pin of a visible borrow
    is pending, `sim_inv` holds, and the dead pins are done (`Env.ExitDeadPinned`). The pins write
    in the current frame only and keep the hidden lifetimes and the opaque payloads. -/
theorem end_pins_dead_pending {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (n : Nat) (Ω : Env), Ω.deadMbCount = n →
      Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω →
      ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariantPending D Δ Γ Ω₁ ∧
        Env.EndPinPremises D Δ Γ Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
        Ω₁.outFrames = Ω.outFrames ∧ Ω₁.hidden = Ω.hidden ∧ Ω₁.anchors.Perm Ω.anchors ∧
        (∀ {ρ : Path} {name : String} {w : Value},
          EnvRead Ω₁ ρ (.var name w) → EnvRead Ω ρ (.var name w)) ∧
        Env.ExitDeadPinned Γ Ω₁ ∧
        (Env.HiddenPinned2Pending Γ Ω → Env.HiddenPinned2Pending Γ Ω₁) ∧
        Ω₁.openMbCount ≤ Ω.openMbCount ∧
        (Env.ExitOuterDeadPinned Γ Ω → Env.ExitOuterDeadPinned Γ Ω₁) ∧
        ∀ K : Env → Prop, Env.PinStable Γ K → K Ω → K Ω₁ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Ω hn hinv hpre
  by_cases hdone : Env.ExitDeadPinned Γ Ω
  · exact ⟨Ω, .refl, hinv, hpre, rfl, rfl, rfl, .refl _, id, hdone, id, le_rfl, id,
      fun _ _ => id⟩
  · simp only [Env.ExitDeadPinned, not_forall] at hdone
    obtain ⟨π, x, root, ℓ, α₀, τ_p_0, τ_p, v_c, hget, hrr, hpa, hvp, hcur, hα₀, hnp⟩ := hdone
    have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
    have hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := .base hl hrr
    have hsub : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_p := by
      by_cases hvis : Ω.VisiblePath π
      · exact hpre hr hvis hcur hα₀ hnp
      · have hal : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs :=
          hvp.resolve_left fun hva => hvis ⟨x, root, hget, hva⟩
        exact hinv.pinPremise_invisibleDead hr hvis hα₀ hnp
          (Env.PinnablePath.not_insideFoldedHidingChain ⟨x, root, hget, hal⟩)
    obtain ⟨out, hwv⟩ := read_write_exists hrr (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c)
    have hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c)
        (Ω.update π.pos out) := .base hl hwv rfl
    have hlt : π.pos < Ω.curFrame.bindings.length := by
      unfold Env.OutsideCurFrame at hcur
      omega
    obtain ⟨hr₁, hinv₁, hto₁⟩ :=
      hinv.pinDeadMutBorrow hget hrr hpa hsub hw (.inl hlt)
        (fun π_b ℓ' a₀ p₀ p w hrb hvb ha hnp => by
          obtain ⟨hcb, -⟩ := hinv.hiddenPinnedPending π_b _ hrb hvb a₀
            (by simp [Value.ownInitLfts]) ha hnp
          exact hpre hrb hvb hcb ha hnp)
    have hlt' := EnvWrite.deadMbCount_pin hget hrr hw
    obtain ⟨Ω₁, hr₂, hinv₂, hpre₂, hto₂, hout₂, hhid₂, hanc₂, hvar₂, hdone₂, hp2₂, hom₂, hod₂,
      hk₂⟩ := ih _ (hn ▸ hlt') _ rfl hinv₁ (hpre.pin hget hrr hpa hw)
    have hom₁ := EnvWrite.openMbCount_pin hget hrr hpa hw
    have hout₁ : (Ω.update π.pos out).outFrames = Ω.outFrames :=
      Env.outFrames_update_of_lt Ω π.pos out hlt
    have hhid₁ : (Ω.update π.pos out).hidden = Ω.hidden :=
      EnvWrite.hidden_eq hw (.base hl hrr) (by simp only [Value.hidden])
    have hanc₁ : (Ω.update π.pos out).anchors.Perm Ω.anchors :=
      EnvWrite.anchors_perm_of_anchorList_eq hw (.base hl hrr)
        (by simp only [Value.anchorList, Value.folds])
    refine ⟨Ω₁, hr₁.trans hr₂, hinv₂, hpre₂, hto₂.trans hto₁, hout₂.trans hout₁,
      hhid₂.trans hhid₁, hanc₂.trans hanc₁, fun hx => ?_, hdone₂, fun hp2 =>
        hp2₂ (hp2.write_cur hw hlt (fun a => by rw [hhid₁]) (fun q => hanc₁.mem_iff)), by omega,
      fun hod => hod₂ (hod.write_cur hw hlt (fun a => by rw [hhid₁]) (fun q => hanc₁.mem_iff)),
      fun K hK hk => hk₂ K hK (hK hinv.hiddenWf hget hrr hpa hw hk)⟩
    rcases EnvWrite.keepPin_read_back hl hrr hpa hw pin_childAt (hvar₂ hx) with ⟨_, he⟩ | hx₀ |
      ⟨e, S, y, -, -, -, hwy, hy⟩
    · cases he
    · exact hx₀
    · rw [hwy.pinSpineHead_eq (by simp)] at hy
      simp [Value.pinSpineHead] at hy

/-- **`hidden_pinned` once P-NP's dead pins are done**: a visible dead mutable borrow of the current
    frame is at a pin path (`Value.PinAlong.of_visibleAlong`). -/
theorem Env.SimInvariantPending.hiddenPinned_of_exitDead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω)
    (hdone : Env.ExitDeadPinned Γ Ω) : Ω.HiddenPinned Γ := by
  refine hinv.hiddenPinnedPending.hiddenPinnedW ?_
  intro π ℓ α₀ τ_p_0 τ_p v_c hr hvis hcur hα₀
  obtain ⟨x, root, hget, hva⟩ := hvis
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hrr : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := by
    cases hr with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  exact hdone π x root ℓ α₀ τ_p_0 τ_p v_c hget hrr (.of_visibleAlong hva) (.inl hva) hcur hα₀

/-- P-NP's live pins are done (design v17.1 §3.4, the `α ≠ ∅` rows: LOWER/NORM then PIN, or WRAP
    at a `⊥` region): every unpinned live mutable borrow of the current frame at a pin path of a
    named binding, pinnable for its hidden initial lifetime, has it protected. Pinnability is
    needed: a live borrow inside a folded value hiding its initial lifetime (a self-referential
    value) is legitimately unpinned and unprotected. -/
def Env.ExitLivePinned (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Ω.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) → root.PinAlong π.projs →
    root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs →
    ¬ Ω.OutsideCurFrame π → α₀ ∈ Ω.hidden → α₀ ∈ Env.prot Γ Ω

/-- **L7.2 once P-NP's pins are done** (design v17.1 §3.4, lemma 23): from L7.2 up to the pending
    exit pins, a current-frame borrow at a position pinnable for its hidden initial lifetime is at
    a pin path (a hidden lifetime is not frozen, so the path enters no variable payload,
    `var_frozen`), where the dead and live pins are done. -/
theorem Env.HiddenPinned2Pending.hiddenPinned2_exit {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.HiddenPinned2Pending Γ Ω) (hvf : Env.VarPayloadsFrozen Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hdead : Env.ExitDeadPinned Γ Ω) (hlive : Env.ExitLivePinned Γ Ω) :
    Env.HiddenPinned2 Γ Ω := by
  refine h.hiddenPinned2 fun π ℓ α₀ α τ_p_0 τ_p w hr hp hh hcur => ?_
  obtain ⟨x, root, hget, hal⟩ := hp
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hrr : Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  have hnf : α₀ ∉ Γ.frozen := fun hf => by
    have h' : α₀ ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, by simp [BC.LftCtx.lifetimes, hf]⟩
    rw [hhw.2.1] at h'
    simp at h'
  have hvar : PathElem.var ∉ π.projs := hvf.envRead_no_var hr (fun hfz => hnf hfz.1)
  have hpa : root.PinAlong π.projs := Value.PinnableAlong.pinAlong hrr hal hvar
  cases α with
  | none => exact hdead π x root ℓ α₀ τ_p_0 τ_p w hget hrr hpa (.inr hal) hcur hh
  | some a => exact hlive π x root ℓ α₀ a τ_p_0 τ_p w hget hrr hpa hal hcur hh

/-- P-NP extended to every frame (the outer route of `reports/bc3-migrate-P3.md` Round 71,
    Checkpoint 3): every unpinned mutable borrow at a pin path of a named binding with a hidden
    initial lifetime has it protected, whatever its view and frame. -/
def Env.ExitPinnedAll (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value), Ω.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → root.PinAlong π.projs →
    α₀ ∈ Ω.hidden → α₀ ∈ Env.prot Γ Ω

/-- **L7.2 once the pins are done in every frame**: a position pinnable for a hidden initial
    lifetime is a pin path (`var_frozen`: a hidden lifetime is not frozen). No pending form of L7.2
    is needed on this route. -/
theorem Env.ExitPinnedAll.hiddenPinned2 {Γ : BC.LftCtx} {Ω : Env} (h : Env.ExitPinnedAll Γ Ω)
    (hvf : Env.VarPayloadsFrozen Γ Ω) (hhw : Env.HiddenWf Γ Ω) : Env.HiddenPinned2 Γ Ω := by
  intro π ℓ α₀ α τ_p_0 τ_p w hr hp hh
  obtain ⟨x, root, hget, hal⟩ := hp
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hrr : Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  have hnf : α₀ ∉ Γ.frozen := fun hf => by
    have h' : α₀ ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, by simp [BC.LftCtx.lifetimes, hf]⟩
    rw [hhw.2.1] at h'
    simp at h'
  have hvar : PathElem.var ∉ π.projs := hvf.envRead_no_var hr (fun hfz => hnf hfz.1)
  exact h π x root ℓ α₀ α τ_p_0 τ_p w hget hrr (Value.PinnableAlong.pinAlong hrr hal hvar) hh

/-- Proof-only (round m200B, port of m196C's `Env.EndKit_m196C`, `reports/bc3-wC-m196.md` cp. 6,
    plan E1): **the carried kit of an End run** — the four conjuncts of `Env.SimInvariant` that
    `Env.SimInvariantPending` drops and the End exit must recreate (`Env.LoansLandedOuter`,
    `Env.PromiseLandedOuter`, the kill-step kit `Env.SimKitKS`, F‴ₕ
    `Env.FksViewHidUnprot_m112D`), at one state in one context. A proof-side record threaded next
    to `Env.ExitKit`; NOT a change of `Env.SimInvariant` or `Env.SimInvariantPending`. -/
structure Env.EndKit_m196C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop where
  loansLandedOuter : Env.LoansLandedOuter D Γ Ω
  promiseLandedOuter : Env.PromiseLandedOuter D Γ Ω
  simKitKS : Env.SimKitKS D Δ Γ [] Ω
  fksViewHidUnprot : Env.FksViewHidUnprot_m112D D Δ Γ Ω

/-- The full invariant gives the End kit (the entry of an End run, m196C). -/
theorem Env.SimInvariant.endKit_m196C {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) : Env.EndKit_m196C D Δ Γ Ω :=
  ⟨by simpa only [Env.consAnonList_nil] using h.loansLandedOuter,
    by simpa only [Env.consAnonList_nil] using h.promiseLandedOuter,
    ⟨h.outerProtKillForms, h.fksViewKillProt, h.outerProtKillFormsH⟩,
    by simpa only [Env.consAnonList_nil] using h.fksViewHidUnprot⟩

/-- **The End kit from the row `Env.SimKitOpen.bridge`** (formerly also `Env.SimKitOpen.fksVA`,
    deleted in round m309A; round m200B,
    plan E1 of `reports/bc3-wC-m196.md`): the place on the End side where these rows are read.
    Before round m200B the four facts were the default arguments of
    `Env.SimInvariantPending.toSimInvariant_exit` (so even a call passing all four showed the rows
    in its axioms, through that lemma's type). Round m200B read the kit at the END of the exit
    pass; **round m216A reads it at its START** (`end_pins_exit_carry_of`) and carries it along the
    pass (`Env.ExitLiveStepCarryE_m115I`, `EndKitCarry.lean`, `EndKitExit216.lean`); since round
    m233A no step kind reads the rows at its target any more (the last residues, F‴ₕ at NORM,
    ActNORM, ActLOWER and the current-frame activated WRAP, are proved from the steps' (CF) clause;
    the Core-state twin `Env.SimInvariantCore.endKitBridge_m216A` is deleted). Round m294A
    (END-KS): the landing half (`hlo`, B8's walk carry of `Env.LoansLandedOuter`, rounds
    m285I–m289A) and the kill-step half (`hks`, `Env.SimKitKS.postWalk_m294A` from
    `ReorgEnd.simKitKS_walkStart_m294A`) are arguments. Round m309A (END-FVH-WIRE): F‴ₕ too
    (`hfv`, B8's walk carry `Env.FksViewHidUnprot_m112D.postWalkStep_m303I` from
    `ReorgEnd.fksVH_walkStart_m303I`; the row `fksVA` is deleted). Round m321A (EL-5): the
    promise half too (`hplo`, B8's walk carry of TCP-S at `(H₀, Γ.frozen)`,
    `Env.TrackedCrossPromise.postWalkStep_m321A` from `Env.TrackedCrossPromise.walkStart_m316A`,
    converted at the walk's exit by `Env.PromiseLandedOuter.ofWalkTcp_m321A`): the row `bridge`
    (`Env.CoreSimInvariant.promiseLandedOuterTODO`) is no longer read here, and the lemma reads
    no row at all (its former argument `hinv`, the pending invariant the row was applied to, is
    dropped). -/
theorem Env.SimInvariantPending.endKit_bridge_m200B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hlo : Env.LoansLandedOuter D Γ Ω) (hplo : Env.PromiseLandedOuter D Γ Ω)
    (hks : Env.SimKitKS D Δ Γ [] Ω) (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω) :
    Env.EndKit_m196C D Δ Γ Ω :=
  ⟨hlo, by simpa only [Env.consAnonList_nil] using hplo, hks,
    by simpa only [Env.consAnonList_nil] using hfv⟩

/-- **`sim_inv` once P-NP's pins are done, with L7.2 on its real body** (lemma 23): at
    the exit of the pins, from L7.2 up to the pending exit pins, the stored half of the invariant
    kit (`Env.SimKitB`, `hk`; the End-phase producers supply `Env.ExitKit.toSimKit`), and the
    dead-form conjuncts of the kit (`hkh`; the End exit supplies `Env.ExitKit.toSimKitH_of_outerForms`).
    Round m200B (plan E1 of `reports/bc3-wC-m196.md`): the four conjuncts that
    `Env.SimInvariantPending` drops (`hlo`, `hks`, `hplo`, `hfva`) are explicit arguments, no
    longer defaulted to the rows `Env.SimKitOpen.bridge` / `fksVA`; the End exit passes them from
    the End kit (`Env.SimInvariantPending.toSimInvariant_exit_m196C`). Round m244B: the field
    `outerUnexposed` (`outer_unexposed`) is the argument `hou` (no default since round m268B, when
    the temporary row `outerUnexposed_m238I` was deleted; the End exit supplies it, round m252B). -/
theorem Env.SimInvariantPending.toSimInvariant_exit {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω)
    (hp2 : Env.HiddenPinned2Pending Γ Ω) (hdead : Env.ExitDeadPinned Γ Ω)
    (hlive : Env.ExitLivePinned Γ Ω)
    (hk : Env.SimKitB D Δ Γ Ω) (hkh : Env.SimKitH D Δ Γ [] Ω)
    (hlo : Env.LoansLandedOuter D Γ (Env.consAnonList [] Ω))
    (hks : Env.SimKitKS D Δ Γ [] Ω)
    (hplo : Env.PromiseLandedOuter D Γ (Env.consAnonList [] Ω))
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [] Ω))
    (hou : Env.MembersUnexposed_m210C D Γ (Env.consAnonList [] Ω))
    (hnf : Env.OuterNFSyn_m349I Γ (Env.consAnonList [] Ω))
    (hmb : Env.OuterMbSyn_m353I Γ (Env.consAnonList [] Ω))
    (hrb : Env.RbHiddenEq (Env.consAnonList [] Ω)) :
    Env.SimInvariant D Δ Γ [] Ω := by
  have hL72 := hp2.hiddenPinned2_exit hinv.varFrozen hinv.hiddenWf hdead hlive
  refine ⟨hinv.core, hinv.closedCycles, hinv.borrowDepAcyclic, hinv.hiddenWf,
    hinv.hiddenPinnedPending.hiddenPinnedW ?_, hinv.pinnedLinks,
    Env.frozenKillStepsHeld_zero.mpr hinv.frozenKillSteps, hinv.outerRevealedCovered,
    hinv.anchorsContained, hinv.varFrozen, Env.HiddenPinned2W.ofReal hL72, hinv.anchorsAcyclic,
    hinv.frozenKillSteps2, hk.pmbAnchorsHidden, hk.phiFoldExists,
    hkh.outerProtForms,
    hinv.frozenKillSteps2.toH, Env.HeldHiddenWf.nil _, hplo, hlo,
    hks.outerProtKillForms, hks.fksViewKillProt, hks.outerProtKillFormsH, ⟨⟩, ⟨⟩,
    hfva, hou, hnf, hmb, hrb⟩
  intro π ℓ α₀ τ_p_0 τ_p v_c hr hvis hcur hα₀
  obtain ⟨x, root, hget, hva⟩ := hvis
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hrr : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := by
    cases hr with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  exact hdead π x root ℓ α₀ τ_p_0 τ_p v_c hget hrr (.of_visibleAlong hva) (.inl hva) hcur hα₀

/-- **The End exit from the End kit** (round m200B, port of m196C's kernel-checked
    `Env.SimInvariantPending.toSimInvariant_exit_m196C`): `toSimInvariant_exit` with the four
    dropped conjuncts read off `Env.EndKit_m196C`. No `Env.SimKitOpen` row is read here. Round
    m252B (m238I's R4): the field `outerUnexposed` from the member fact `hou` carried from the
    End's entry across the End run, the post-phase walk and the exit pass (no longer the
    temporary row `outerUnexposed_m238I`, deleted round m268B). Round m360A
    (`reports/bc3-wA-m360.md`): the field `outerNFSyn` (`outer_nf_syn`) from the fact `hnf` carried
    from the End's entry across the End run, the metadata End, the closing drop, the post-phase walk
    and the exit pass (as `hou`'s); the temporary row `Env.P3DTransportOpen.outerNFSyn_m352A` is no
    longer read here. Round m367B (`reports/bc3-wB-m367.md`): the field `outerMbSyn`
    (`outer_mb_syn`) from the fact `hmb` at the exit state (carried across the exit pass by its step
    contract; supplied at the pass's entry by B8); no default, no row. -/
theorem Env.SimInvariantPending.toSimInvariant_exit_m196C {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω)
    (hp2 : Env.HiddenPinned2Pending Γ Ω) (hdead : Env.ExitDeadPinned Γ Ω)
    (hlive : Env.ExitLivePinned Γ Ω) (hk : Env.SimKitB D Δ Γ Ω) (hkh : Env.SimKitH D Δ Γ [] Ω)
    (hkit : Env.EndKit_m196C D Δ Γ Ω) (hou : Env.MembersUnexposed_m210C D Γ Ω)
    (hnf : Env.OuterNFSyn_m349I Γ Ω) (hmb : Env.OuterMbSyn_m353I Γ Ω)
    (hrb : Env.RbHiddenEq Ω) :
    Env.SimInvariant D Δ Γ [] Ω :=
  hinv.toSimInvariant_exit hp2 hdead hlive hk hkh
    (by simpa only [Env.consAnonList_nil] using hkit.loansLandedOuter) hkit.simKitKS
    (by simpa only [Env.consAnonList_nil] using hkit.promiseLandedOuter)
    (by simpa only [Env.consAnonList_nil] using hkit.fksViewHidUnprot)
    (by simpa only [Env.consAnonList_nil] using hou)
    (by simpa only [Env.consAnonList_nil] using hnf)
    (by simpa only [Env.consAnonList_nil] using hmb)
    (by simpa only [Env.consAnonList_nil] using hrb)

/-! ### Protection from a live lower bound (design v17 R16.1) -/

/-- **The lower bounds of a hidden lifetime in `Γ^Ω`** (design v17 R16.1): a chain in `Γ^Ω` from
    `a` up to a hidden `η` is dead at `a`, or enters an anchor pair with a live shorter end (then
    `η ∈ reach(Γ.live)`), or consists of anchor pairs among hidden lifetimes only. The constraints
    of `Γ` mention no hidden name (`hidden_wf`), so they never reach a hidden lifetime. -/
theorem Env.liveLe_hidden_cases {Γ : BC.LftCtx} {Ω : Env} {a : Option Lifetime} {η : Lifetime}
    (hhw : Env.HiddenWf Γ Ω) (hη : η ∈ Ω.hidden)
    (hle : BC.LftLe (Env.hctx Γ Ω) a (some η)) :
    BC.LftDead (Env.hctx Γ Ω) a ∨ η ∈ Env.prot Γ Ω ∨
      ∃ ζ, a = some ζ ∧ ζ ∈ Ω.hidden ∧ Relation.ReflTransGen (Env.AnchorStep Ω) ζ η := by
  have hnh : ∀ ζ ∈ Γ.lifetimes, ζ ∉ Ω.hidden := fun ζ hζ hh => by
    have h' : ζ ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, hζ⟩
    rw [hhw.2.1] at h'
    simp at h'
  let P : Option Lifetime → Prop := fun a =>
    BC.LftDead (Env.hctx Γ Ω) a ∨ η ∈ Env.prot Γ Ω ∨
      ∃ ζ, a = some ζ ∧ ζ ∈ Ω.hidden ∧ Relation.ReflTransGen (Env.AnchorStep Ω) ζ η
  have key : ∀ {a b : Option Lifetime}, BC.LftLe (Env.hctx Γ Ω) a b → P b → P a := by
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
          · exact absurd hζh (hnh _ (Finset.mem_union_left _ (Γ.liveValid _ hc).2))
          · simp only [Env.hctxAnchors, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hc
            obtain ⟨⟨p, hp, hpe⟩, hs⟩ := hc
            have hanc : (c₁, c₂) ∈ Ω.anchors := by
              have := (List.mem_filter.mp hp).1
              cases hpe
              exact this
            have hst : Env.AnchorStep Ω c₁ c₂ := ⟨hanc, hζh⟩
            rcases hs with hs | hs
            · exact .inr (.inl (Env.mem_reach.mpr ⟨c₁, hs, Relation.TransGen.head' hst hr⟩))
            · exact .inr (.inr ⟨c₁, rfl, hs, .head hst hr⟩)
    | trans _ _ ih₁ ih₂ => exact fun hb => ih₁ (ih₂ hb)
    | deadLe hd => exact fun _ => .inl hd
  exact key hle (.inr (.inr ⟨η, rfl, hη, .refl⟩))

/-- **A hidden lifetime above a live lifetime is protected** (design v17 R16.1, `prot_of_liveLe`):
    in `Γ^Ω` a chain from a live `γ` up to a hidden `η` runs through constraints of `Γ` among
    lifetimes of `Γ` (`hidden_wf`: they mention no hidden name), then through anchor pairs. The
    first anchor pair it enters has a live shorter end, so `η ∈ reach(Γ.live)`; a dead step would
    make `γ` dead. -/
theorem Env.prot_of_liveLe {Γ : BC.LftCtx} {Ω : Env} {γ η : Lifetime} (hhw : Env.HiddenWf Γ Ω)
    (hγ : γ ∈ Γ.live) (hη : η ∈ Ω.hidden)
    (hle : BC.LftLe (Env.hctx Γ Ω) (some γ) (some η)) : η ∈ Env.prot Γ Ω := by
  rcases Env.liveLe_hidden_cases hhw hη hle with hd | hp | ⟨ζ, hζ, hζh, -⟩
  · cases hd with
    | dead he hn =>
        cases he
        exact absurd (Finset.mem_union_left _ hγ) hn
    | emptyDead he => cases he
  · exact hp
  · cases hζ
    have h' : γ ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hζh, BC.LftCtx.live_sub_lifetimes _ _ hγ⟩
    rw [hhw.2.1] at h'
    simp at h'

/-- **Protection is closed upwards in `Γ^Ω`** (design v17 R16.1, corollary of `prot_of_liveLe`):
    a hidden lifetime above a protected lifetime is protected. -/
theorem Env.prot_of_protLe {Γ : BC.LftCtx} {Ω : Env} {α η : Lifetime} (hhw : Env.HiddenWf Γ Ω)
    (hα : α ∈ Env.prot Γ Ω) (hη : η ∈ Ω.hidden)
    (hle : BC.LftLe (Env.hctx Γ Ω) (some α) (some η)) : η ∈ Env.prot Γ Ω := by
  rcases Env.liveLe_hidden_cases hhw hη hle with hd | hp | ⟨ζ, hζ, -, hr⟩
  · cases hd with
    | dead he hn =>
        cases he
        exact absurd (Finset.mem_union_right _ (Env.reach_subset_hidden Ω _ hα)) hn
    | emptyDead he => cases he
  · exact hp
  · cases hζ
    obtain ⟨z, hz, hzα⟩ := Env.mem_reach.mp hα
    exact Env.mem_reach.mpr ⟨z, hz, Relation.TransGen.trans_left hzα hr⟩

/-- **The hidden lower bounds of a hidden lifetime lie in its anchor chain** (design v17 R16.5,
    `Env.hidden_le_chain`): in `Γ^Ω` a chain from a hidden `x` up to `α₀` never uses a constraint
    of `Γ` (`hidden_wf`: they mention no hidden name) nor Lft-Dead-Le (`x` is live in `Γ^Ω`), so it
    is a run of anchor pairs whose shorter ends are hidden: backward chain steps
    (`Env.ChainStep`). -/
theorem Env.hidden_le_chain {Γ : BC.LftCtx} {Ω : Env} {x α₀ : Lifetime} (hhw : Env.HiddenWf Γ Ω)
    (hx : x ∈ Ω.hidden) (hle : BC.LftLe (Env.hctx Γ Ω) (some x) (some α₀)) :
    x = α₀ ∨ x ∈ Ω.chain α₀ := by
  have hnh : ∀ ζ ∈ Γ.lifetimes, ζ ∉ Ω.hidden := fun ζ hζ hh => by
    have h' : ζ ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, hζ⟩
    rw [hhw.2.1] at h'
    simp at h'
  have key : ∀ {a b : Option Lifetime}, BC.LftLe (Env.hctx Γ Ω) a b →
      ∀ ζ, a = some ζ → ζ ∈ Ω.hidden →
        ∃ η, b = some η ∧ η ∈ Ω.hidden ∧ Relation.ReflTransGen (Env.ChainStep Ω) ζ η := by
    intro a b h
    induction h with
    | refl he =>
        intro ζ hζ hζh
        exact ⟨ζ, he ▸ hζ, hζh, .refl⟩
    | @assum c₁ c₂ hc =>
        intro ζ hζ hζh
        cases hζ
        rcases Finset.mem_union.mp hc with hc | hc
        · exact absurd hζh (hnh _ (Finset.mem_union_left _ (Γ.liveValid _ hc).1))
        · simp only [Env.hctxAnchors, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hc
          obtain ⟨⟨p, hp, hpe⟩, -⟩ := hc
          have hanc : (c₁, c₂) ∈ Ω.anchors := by
            have := (List.mem_filter.mp hp).1
            cases hpe
            exact this
          exact ⟨c₂, rfl, Env.mem_hidden_of_mem_anchors hanc, .single ⟨hanc, hζh⟩⟩
    | trans _ _ ih₁ ih₂ =>
        intro ζ hζ hζh
        obtain ⟨η, hη, hηh, hr⟩ := ih₁ ζ hζ hζh
        obtain ⟨θ, hθ, hθh, hr'⟩ := ih₂ η hη hηh
        exact ⟨θ, hθ, hθh, hr.trans hr'⟩
    | deadLe hd =>
        intro ζ hζ hζh
        subst hζ
        cases hd with
        | dead he hn =>
            cases he
            exact absurd ((Env.hctx_live_mem_iff Γ Ω ζ).mpr (.inr hζh)) hn
        | emptyDead he => cases he
  obtain ⟨η, hη, -, hr⟩ := key hle x rfl hx
  cases hη
  rcases Relation.ReflTransGen.cases_head hr with h | ⟨c, hc, hcr⟩
  · exact .inl h
  · exact .inr (Env.mem_chain.mpr (Relation.TransGen.head' hc hcr))

/-- **A fold hiding a hidden lower bound of `α₀` blocks pinning for `α₀`** (design v17 R16.5,
    consequence of `Env.hidden_le_chain`): R16.1's caveat "and `α₀` is in its chain" is automatic.
    A path entering a folded value that hides some `x` with `Γ^Ω ⊢ x ≤ α₀` is not pinnable for
    `α₀`. -/
theorem Value.PinnableAlong.not_hiding_le {Γ : BC.LftCtx} {Ω : Env} {α₀ x : Lifetime}
    (hhw : Env.HiddenWf Γ Ω) {root : Value} {P P₁ P₂ : PathElems} {e : PathElem}
    (hpin : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P) (hP : P = P₁ ++ e :: P₂)
    {T : String} {n : Nat} {cons : Bool} {h : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hr : Read root P₁ (.adt T n cons h τs vs ηs ζ φ)) (hxη : x ∈ ηs) (hx : x ∈ Ω.hidden)
    (hle : BC.LftLe (Env.hctx Γ Ω) (some x) (some α₀)) : False := by
  apply hpin P₁ e P₂ _ hP hr
  simp only [Value.PinBlocks, Value.ownHidden, Value.foldInfo]
  exact ⟨x, hxη, Env.hidden_le_chain hhw hx hle⟩

/-- The hidden, unprotected views of `exitLivePinned_cur` (design v17 R16.1 (★)): every unpinned
    live mutable borrow of the current frame at a pin path of a named binding with a hidden
    initial lifetime and a hidden, unprotected view has its initial lifetime protected. R16.1
    splits it into the dead-or-`∅` region case (NORM then PIN) and the residue R16-H (G-2's
    hidden-region core). -/
def Env.ExitLiveHiddenView (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value), Ω.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) → root.PinAlong π.projs →
    root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs →
    ¬ Ω.OutsideCurFrame π → α₀ ∈ Ω.hidden → α ∈ Ω.hidden → α ∉ Env.prot Γ Ω →
    α₀ ∈ Env.prot Γ Ω

/-- **`exitLivePinned_cur` up to the hidden, unprotected views** (design v17 R16.1, the case split
    at the exit). A live mutable borrow `MB(ℓ, α₀, some α, …)` with a hidden `α₀` has
    `Γ^Ω ⊢ α ≤ α₀` (local well-formedness) and a live view. If the view is visible, it is live in
    `Γ` and `prot_of_liveLe` protects `α₀`; if it is hidden and protected, so is `α₀`
    (`prot_of_protLe`). What remains is the hidden, unprotected view (R16.1 (★)): `hstar`. -/
theorem Env.exitLivePinned_of_hiddenView {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    (hwf : ∀ (π : Path) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) →
      BC.LftLe (Env.hctx Γ Ω) (some α) (some α₀) ∧ α ∈ (Env.hctx Γ Ω).live)
    (hstar : Env.ExitLiveHiddenView Γ Ω) :
    Env.ExitLivePinned Γ Ω := by
  intro π x root ℓ α₀ α τ_p_0 τ_p w hget hrr hpa hal hcur hh
  have hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) :=
    .base (by simp [Env.lookup, hget]) hrr
  obtain ⟨hle, hlive⟩ := hwf π ℓ α₀ α τ_p_0 τ_p w hr
  by_cases hαh : α ∈ Ω.hidden
  · by_cases hαp : α ∈ Env.prot Γ Ω
    · exact Env.prot_of_protLe hhw hαp hh hle
    · exact hstar π x root ℓ α₀ α τ_p_0 τ_p w hget hrr hpa hal hcur hh hαh hαp
  · rcases Finset.mem_union.mp hlive with hl | hl
    · exact Env.prot_of_liveLe hhw hl hh hle
    · exact absurd (List.mem_toFinset.mp hl) hαh

/-- The local well-formedness facts of `Env.exitLivePinned_of_hiddenView` in `sim_inv` with pins
    pending: a live mutable borrow read in `Ω` has `Γ^Ω ⊢ α ≤ α₀` and a live view. -/
theorem Env.SimInvariantPending.liveView_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) {π : Path} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)) :
    BC.LftLe (Env.hctx Γ Ω) (some α) (some α₀) ∧ α ∈ (Env.hctx Γ Ω).live := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  have hlv := (hwf.allLive_read_hctx hr).2.1
  cases hr with
  | base hl hrr =>
      unfold Env.lookup at hl
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hl
      obtain ⟨Α', hwr⟩ := (hwf.bindingsWf q (List.mem_of_getElem? hq)).read hrr hD
      exact ⟨hwr.1, BC.LftValid_some.mp hlv⟩

/-- **`exitLivePinned_cur` in `sim_inv` with pins pending, up to the hidden, unprotected views**
    (design v17 R16.1). -/
theorem Env.SimInvariantPending.exitLivePinned {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) (hstar : Env.ExitLiveHiddenView Γ Ω) :
    Env.ExitLivePinned Γ Ω :=
  Env.exitLivePinned_of_hiddenView hinv.hiddenWf (fun _ _ _ _ _ _ _ hr => hinv.liveView_le hr)
    hstar

end BorrowCheck.LLBCA

end
