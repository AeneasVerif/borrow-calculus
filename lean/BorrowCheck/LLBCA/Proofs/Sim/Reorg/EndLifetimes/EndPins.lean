module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Pin
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPins
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.KillStepsOuter
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

/-!
# Policy P's pins after Reorg-EndLifetimes

A give-back of the lifetime-ending phase may lower to `∅` the current lifetime of a mutable
borrow whose initial lifetime is hidden, and write it at a visible position of a named binding
(CE-A2-MB, `reports/bc3-cea2mb.md`). After the phase, while a visible dead mutable borrow of the
current frame has a hidden initial lifetime, it is pinned (Reorg-PinDeadMutableBorrow). The
premises of the pins (`Env.EndPinPremises`) are kept by each pin. At the regular entry they are
the dead clause of BC's `endable(kill(Γ, Α), Ω')` at the borrow, where `Ω'` is the ended BC
environment (`BC.Endable.endLifetimes`), read along its visible path; the pins terminate because
each one replaces a dead mutable borrow by a pinned one.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The premise of a post-phase pin**: a dead mutable borrow at a visible path of the current
    frame has its content typed at its promise in `Γ ∪ {hidden(Ω), ∅}`, from the dead clause of
    BC's `endable(Γ, Ω)`. -/
theorem Env.SimInvariantPending.endPinPremise {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) (hend : BC.Endable D Δ.toBC Γ Ω.toBC)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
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
    apply hend (x, root.toBC)
    simp only [Env.toBC, bindingsToBC]
    exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hcurget, rfl⟩
  have hsubΓ := Value.endable_deadMutBorrow hva hrr hendr
  obtain ⟨-, -, -, hcw, hτ⟩ := (hwf.bindingsWf _ hmem).read_at hrr hD
  have hlts := hrr.toBC_lifetimes_subset hva
  have hdisj := hinv.hiddenWf.2.2.1 x root hmem
  have hnot : ∀ τ : BC.Value,
      τ.lifetimes ⊆ (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).toBC.lifetimes →
      ∀ a ∈ Ω.hidden, a ∉ τ.lifetimes := by
    intro τ hτs a ha hat
    have h : a ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hlts (hτs hat)⟩
    rw [hdisj] at h
    simp at h
  exact BC.Subtype.hctx_hidden hD
    (hnot _ (fun a ha => by simp [Value.toBC, BC.Value.lifetimes, ha]))
    (hnot _ (fun a ha => by simp [Value.toBC, BC.Value.lifetimes, ha]))
    (hcw.weak hD).toBCWF.toL (hcw.weak hD).toBC_closed hτ.closed hsubΓ

/-- **The premises of policy P's post-phase pins**: every dead mutable borrow at a visible path
    of the current frame with a hidden initial lifetime has its content typed at its promise in
    `Γ ∪ {hidden(Ω), ∅}` (the premise of Reorg-PinDeadMutableBorrow). -/
def Env.EndPinPremises (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ ⦃π : Path⦄ ⦃ℓ : LoanId⦄ ⦃α₀ : Lifetime⦄ ⦃τ_p_0 τ_p : BC.Value⦄ ⦃v_c : Value⦄,
    EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) → Ω.VisiblePath π →
      ¬ Ω.OutsideCurFrame π → α₀ ∈ Ω.hidden →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_p

/-- At the regular entry, the pin premises are the dead clauses of BC's `endable`. -/
theorem Env.SimInvariantPending.endPinPremises {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) (hend : BC.Endable D Δ.toBC Γ Ω.toBC) :
    Env.EndPinPremises D Δ Γ Ω :=
  fun _ _ _ _ _ _ hr hvis hcur _ => hinv.endPinPremise hend hr hvis hcur

/-- **A pin keeps the pin premises**: a dead mutable borrow BC sees after the pin is one it saw
    before, or a strict ancestor of the pinned one, whose content keeps its BC view. -/
theorem Env.EndPinPremises.pin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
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
  intro ρ ℓ' a₀ p₀ p w hx hvisρ hcurρ ha
  rw [hhid] at ha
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
      exact hpre hx₀ ((hvis ρ hbelow).mp hvisρ) (fun h => hcurρ ((hout' ρ).mpr h)) ha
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
    exact hpre hy ((hvis ρ (hancestor hS)).mp hvisρ) (fun h => hcurρ ((hout' ρ).mpr h)) ha

/-- **Policy P's pins after Reorg-EndLifetimes**, by induction on the number of dead mutable
    borrows: while a visible dead mutable borrow of the current frame has a hidden initial
    lifetime, pin it; then no pin is pending and `sim_inv` holds. The pins write in the current
    frame only and keep the hidden lifetimes and the opaque payloads. -/
theorem end_pins_aux {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (n : Nat) (Ω : Env), Ω.deadMbCount = n →
      Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω →
      ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
        Ω₁.outFrames = Ω.outFrames ∧ Ω₁.hidden = Ω.hidden ∧ Ω₁.anchors.Perm Ω.anchors ∧
        ∀ {ρ : Path} {name : String} {w : Value},
          EnvRead Ω₁ ρ (.var name w) → EnvRead Ω ρ (.var name w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Ω hn hinv hpre
  by_cases hdone : Env.DeadVisiblePinned Ω.hidden Ω
  · exact ⟨Ω, .refl, hinv.toSimInvariant (hinv.hiddenPinnedPending.hiddenPinned hdone), rfl, rfl,
      rfl, .refl _, id⟩
  · simp only [Env.DeadVisiblePinned, not_forall, not_not] at hdone
    obtain ⟨π, ℓ, α₀, τ_p_0, τ_p, v_c, hr, hvis, hcur, hα₀⟩ := hdone
    have hsub := hpre hr hvis hcur hα₀
    obtain ⟨x, root, hget, hva⟩ := hvis
    have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
    have hrr : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := by
      cases hr with
      | base hl' hr' =>
          rw [hl] at hl'
          cases hl'
          exact hr'
    obtain ⟨out, hwv⟩ := read_write_exists hrr (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c)
    have hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c)
        (Ω.update π.pos out) := .base hl hwv rfl
    obtain ⟨hr₁, hinv₁, hto₁⟩ :=
      hinv.pinDeadMutBorrow hget hrr (.of_visibleAlong hva) hsub hw
        (.inl (by unfold Env.OutsideCurFrame at hcur; omega))
        (fun π_b ℓ' a₀ p₀ p w hrb hvb ha hnp => by
          obtain ⟨hcb, -⟩ := hinv.hiddenPinnedPending π_b _ hrb hvb a₀
            (by simp [Value.ownInitLfts]) ha hnp
          exact hpre hrb hvb hcb ha)
    have hlt' := EnvWrite.deadMbCount_pin hget hrr hw
    have hpa : root.PinAlong π.projs := .of_visibleAlong hva
    obtain ⟨Ω₁, hr₂, hinv₂, hto₂, hout₂, hhid₂, hanc₂, hvar₂⟩ :=
      ih _ (hn ▸ hlt') _ rfl hinv₁ (hpre.pin hget hrr hpa hw)
    have hlt : π.pos < Ω.curFrame.bindings.length := by
      unfold Env.OutsideCurFrame at hcur
      omega
    have hout₁ : (Ω.update π.pos out).outFrames = Ω.outFrames :=
      Env.outFrames_update_of_lt Ω π.pos out hlt
    have hhid₁ : (Ω.update π.pos out).hidden = Ω.hidden :=
      EnvWrite.hidden_eq hw (.base hl hrr) (by simp only [Value.hidden])
    have hanc₁ : (Ω.update π.pos out).anchors.Perm Ω.anchors :=
      EnvWrite.anchors_perm_of_anchorList_eq hw (.base hl hrr)
        (by simp only [Value.anchorList, Value.folds])
    refine ⟨Ω₁, hr₁.trans hr₂, hinv₂, hto₂.trans hto₁, hout₂.trans hout₁, hhid₂.trans hhid₁,
      hanc₂.trans hanc₁, fun hx => ?_⟩
    rcases EnvWrite.keepPin_read_back hl hrr hpa hw pin_childAt (hvar₂ hx) with ⟨_, he⟩ | hx₀ |
      ⟨e, S, y, -, -, -, hwy, hy⟩
    · cases he
    · exact hx₀
    · rw [hwy.pinSpineHead_eq (by simp)] at hy
      simp [Value.pinSpineHead] at hy

end BorrowCheck.LLBCA

end
